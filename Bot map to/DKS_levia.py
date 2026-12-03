# Bot Leviathan — Hành trình chinh phục đại dương (Python 3.12, chỉ dùng thư viện chuẩn)
# Tự động đọc biến môi trường: API_URL, GAME_ID, PLAYER_ID, PLAYER_TOKEN.

from collections import deque
import http.client
import json
import os
import time
import urllib.parse

API = os.environ["API_URL"].rstrip("/")
GAME = os.environ["GAME_ID"]
ME = os.environ["PLAYER_ID"]
TOKEN = os.environ["PLAYER_TOKEN"]

DIRS = ("up", "right", "down", "left")
DX = (0, 1, 0, -1)
DY = (-1, 0, 1, 0)
OPP = (2, 3, 0, 1)
DIR_TO_IDX = {"up": 0, "right": 1, "down": 2, "left": 3}
ITEM_SIZE = {"bomb": 1, "wing": 1, "hourglass": 1, "megabomb": 2, "saber": 2}
INF = 10**9


class FastHTTP:
    """HTTP/1.1 Keep-Alive chỉ dùng thư viện chuẩn để giảm độ trễ xuống < 1ms."""

    def __init__(self, base_url):
        p = urllib.parse.urlparse(base_url)
        self.scheme = p.scheme or "http"
        self.host = p.hostname or "127.0.0.1"
        self.port = p.port or (443 if self.scheme == "https" else 80)
        self.prefix = p.path.rstrip("/")
        self.conn = None

    def _connect(self):
        if self.conn is not None:
            try:
                self.conn.close()
            except Exception:
                pass
        if self.scheme == "https":
            self.conn = http.client.HTTPSConnection(self.host, self.port, timeout=4)
        else:
            self.conn = http.client.HTTPConnection(self.host, self.port, timeout=4)

    def request(self, method, path, body=None, headers=None):
        full_path = f"{self.prefix}{path}"
        hdrs = {"Connection": "keep-alive"}
        data = None
        if body is not None:
            data = json.dumps(body).encode("utf-8")
            hdrs["Content-Type"] = "application/json"
        if headers:
            hdrs.update(headers)
        for attempt in range(2):
            if self.conn is None:
                self._connect()
            try:
                self.conn.request(method, full_path, body=data, headers=hdrs)
                res = self.conn.getresponse()
                raw = res.read()
                return res.status, raw
            except Exception:
                self._connect()
                if attempt == 1:
                    raise
        return 500, b""


class LeviathanBot:
    def __init__(self):
        self.map_key = None
        self.w = 0
        self.h = 0
        self.n = 0
        self.blocked = bytearray()
        self.adj = []
        self.border_mask = bytearray()

    def _ensure_map(self, state):
        w, h = state["width"], state["height"]
        obs = state.get("obstacles") or []
        key = (w, h, len(obs), obs[0]["x"] if obs else -1, obs[0]["y"] if obs else -1)
        if key == self.map_key:
            return
        self.map_key = key
        self.w, self.h, self.n = w, h, w * h
        blocked = bytearray(self.n)
        for o in obs:
            ox, oy = o["x"], o["y"]
            ow, oh = o.get("w", 1), o.get("h", 1)
            for yy in range(oy, min(h, oy + oh)):
                row = yy * w
                for xx in range(ox, min(w, ox + ow)):
                    blocked[row + xx] = 1
        self.blocked = blocked

        adj = [[] for _ in range(self.n)]
        border = bytearray(self.n)
        for y in range(h):
            row = y * w
            for x in range(w):
                idx = row + x
                if x == 0 or x == w - 1 or y == 0 or y == h - 1:
                    border[idx] = 1
                if blocked[idx]:
                    continue
                lst = adj[idx]
                for d in range(4):
                    nx, ny = x + DX[d], y + DY[d]
                    if 0 <= nx < w and 0 <= ny < h:
                        ni = ny * w + nx
                        if not blocked[ni]:
                            lst.append((d, ni))
        self.adj = adj
        self.border_mask = border

    def _parse_grid(self, owner_rows):
        grid = [-1] * self.n
        w = self.w
        for y, row_str in enumerate(owner_rows):
            base = y * w
            for x, ch in enumerate(row_str):
                if ch != ".":
                    grid[base + x] = ord(ch) - 48
        return grid

    def _bfs_from_cell(self, start_idx, max_dist=INF):
        dist = [-1] * self.n
        dist[start_idx] = 0
        q = deque([start_idx])
        adj = self.adj
        while q:
            u = q.popleft()
            du = dist[u]
            if du >= max_dist:
                continue
            nd = du + 1
            for _, v in adj[u]:
                if dist[v] == -1:
                    dist[v] = nd
                    q.append(v)
        return dist

    def _steps_to_turns(self, steps, wing_turns):
        if steps <= 0:
            return 0
        if wing_turns <= 0:
            return steps
        fast_cells = wing_turns * 2
        if steps <= fast_cells:
            return (steps + 1) // 2
        return wing_turns + (steps - fast_cells)

    def _compute_enemy_arrival(self, others):
        arrival = [INF] * self.n
        for e in others:
            e_idx = e["y"] * self.w + e["x"]
            dist = self._bfs_from_cell(e_idx)
            wait = max(e["stun"], e["freeze"])
            ew = e["wing"]
            for i, d in enumerate(dist):
                if d < 0:
                    continue
                t = wait + self._steps_to_turns(d, ew)
                if t < arrival[i]:
                    arrival[i] = t
        return arrival

    def _bfs_home(self, start_idx, last_dir_idx, grid, my_idx, forbidden, enemy_heads,
                  avoid_cells=None, slash_row_turns=None, my_wing=0, max_steps=140):
        """Tìm đường ngắn nhất từ start_idx về bất kỳ ô lãnh thổ nào của mình."""
        if grid[start_idx] == my_idx:
            return 0, None, []
        w = self.w
        adj = self.adj
        parent = {}
        first_dir = {}
        q = deque()

        for d, ni in adj[start_idx]:
            if last_dir_idx is not None and d == OPP[last_dir_idx]:
                continue
            if ni in forbidden or ni in enemy_heads:
                continue
            if avoid_cells and ni in avoid_cells and grid[ni] != my_idx:
                continue
            if slash_row_turns and grid[ni] != my_idx:
                if slash_row_turns[ni // w] <= 2:
                    continue
            if grid[ni] == my_idx:
                return 1, d, [ni]
            parent[ni] = start_idx
            first_dir[ni] = d
            q.append((ni, 1))

        while q:
            u, dist = q.popleft()
            if dist >= max_steps:
                continue
            nd = dist + 1
            for _, ni in adj[u]:
                if ni in parent or ni == start_idx:
                    continue
                if ni in forbidden or ni in enemy_heads:
                    continue
                if avoid_cells and ni in avoid_cells and grid[ni] != my_idx:
                    continue
                if grid[ni] == my_idx:
                    # Truy vết đường đi
                    path = [ni]
                    cur = u
                    while cur != start_idx:
                        path.append(cur)
                        cur = parent[cur]
                    path.reverse()
                    return nd, first_dir[u], path
                parent[ni] = u
                first_dir[ni] = first_dir[u]
                q.append((ni, nd))
        return INF, None, []

    def _bfs_target(self, start_idx, last_dir_idx, is_goal, forbidden, enemy_heads,
                    avoid_cells=None, max_dist=32):
        """BFS ngắn nhất tới mục tiêu bất kỳ (item hoặc đường vẽ địch)."""
        adj = self.adj
        parent = {}
        first_dir = {}
        q = deque()

        for d, ni in adj[start_idx]:
            if last_dir_idx is not None and d == OPP[last_dir_idx]:
                continue
            if ni in forbidden or ni in enemy_heads:
                continue
            if avoid_cells and ni in avoid_cells:
                continue
            if is_goal(ni):
                return 1, d, [ni], ni
            parent[ni] = start_idx
            first_dir[ni] = d
            q.append((ni, 1))

        while q:
            u, dist = q.popleft()
            if dist >= max_dist:
                continue
            nd = dist + 1
            for _, ni in adj[u]:
                if ni in parent or ni == start_idx:
                    continue
                if ni in forbidden or ni in enemy_heads:
                    continue
                if avoid_cells and ni in avoid_cells:
                    continue
                if is_goal(ni):
                    path = [ni]
                    cur = u
                    while cur != start_idx:
                        path.append(cur)
                        cur = parent[cur]
                    path.reverse()
                    return nd, first_dir[u], path, ni
                parent[ni] = u
                first_dir[ni] = first_dir[u]
                q.append((ni, nd))
        return INF, None, [], -1

    def _estimate_capture_value(self, grid, my_idx, leader_idx, my_cells_bbox, extra_trail):
        """
        Tính chính xác giá trị vùng khép được bằng flood-fill trên khung bao mở rộng 1 ô.
        Hoàn toàn tương đương thuật toán vZ của server nhưng nhanh hơn nhiều lần.
        """
        w, h = self.w, self.h
        x0, y0, x1, y1 = my_cells_bbox
        for c in extra_trail:
            cx, cy = c % w, c // w
            if cx < x0:
                x0 = cx
            if cx > x1:
                x1 = cx
            if cy < y0:
                y0 = cy
            if cy > y1:
                y1 = cy
        bx0 = max(0, x0 - 1)
        by0 = max(0, y0 - 1)
        bx1 = min(w - 1, x1 + 1)
        by1 = min(h - 1, y1 + 1)
        bw = bx1 - bx0 + 1
        bh = by1 - by0 + 1
        bn = bw * bh

        wall = bytearray(bn)
        for y in range(by0, by1 + 1):
            grow = y * w
            brow = (y - by0) * bw
            for x in range(bx0, bx1 + 1):
                if grid[grow + x] == my_idx:
                    wall[brow + (x - bx0)] = 1
        for c in extra_trail:
            cx, cy = c % w, c // w
            if bx0 <= cx <= bx1 and by0 <= cy <= by1:
                wall[(cy - by0) * bw + (cx - bx0)] = 1

        outside = bytearray(bn)
        stack = []

        def seed(bi):
            if not wall[bi] and not outside[bi]:
                outside[bi] = 1
                stack.append(bi)

        for lx in range(bw):
            seed(lx)
            seed((bh - 1) * bw + lx)
        for ly in range(bh):
            seed(ly * bw)
            seed(ly * bw + bw - 1)

        while stack:
            u = stack.pop()
            lx = u % bw
            if lx > 0:
                v = u - 1
                if not wall[v] and not outside[v]:
                    outside[v] = 1
                    stack.append(v)
            if lx < bw - 1:
                v = u + 1
                if not wall[v] and not outside[v]:
                    outside[v] = 1
                    stack.append(v)
            if u >= bw:
                v = u - bw
                if not wall[v] and not outside[v]:
                    outside[v] = 1
                    stack.append(v)
            if u + bw < bn:
                v = u + bw
                if not wall[v] and not outside[v]:
                    outside[v] = 1
                    stack.append(v)

        val = 0.0
        cells = 0
        blocked = self.blocked
        for ly in range(bh):
            grow = (by0 + ly) * w + bx0
            brow = ly * bw
            for lx in range(bw):
                if not outside[brow + lx]:
                    gi = grow + lx
                    g = grid[gi]
                    if g != my_idx and not blocked[gi]:
                        cells += 1
                        if g == leader_idx:
                            val += 2.2
                        elif g >= 0:
                            val += 1.75
                        else:
                            val += 1.0
        return val, cells

    def _enemy_home_turns(self, enemy, grid):
        e_idx = enemy["index"]
        e_pos = enemy["y"] * self.w + enemy["x"]
        if grid[e_pos] == e_idx:
            return 0
        e_trail = {y * self.w + x for x, y in enemy["trail"]}
        ld = DIR_TO_IDX.get(enemy["lastDir"])
        dist, _, _ = self._bfs_home(e_pos, ld, grid, e_idx, e_trail, set(), max_steps=60)
        if dist >= INF:
            return INF
        return max(enemy["stun"], enemy["freeze"]) + self._steps_to_turns(dist, enemy["wing"])

    def _pick_single_step(self, ctx, me_pos, last_dir_idx, my_trail_list, my_wing,
                          is_second_wing_step=False):
        """Chọn 1 bước tốt nhất cho trạng thái hiện tại (hoặc trạng thái sau bước 1 của wing)."""
        w = self.w
        grid = ctx["grid"]
        my_idx = ctx["my_idx"]
        leader_idx = ctx["leader_idx"]
        enemy_arrival = ctx["enemy_arrival"]
        enemy_heads = ctx["enemy_heads"]
        danger_1 = ctx["danger_1"]
        enemy_trail_map = ctx["enemy_trail_map"]
        slash_row_turns = ctx["slash_row_turns"]
        turns_left = ctx["turns_left"]
        max_trail = ctx["max_trail"]
        my_bbox = ctx["my_bbox"]

        my_trail_set = set(my_trail_list)
        on_home = grid[me_pos] == my_idx
        trail_len = len(my_trail_list)

        # Sinh danh sách nước đi hợp lệ
        legal = []
        for d, ni in self.adj[me_pos]:
            if last_dir_idx is not None and d == OPP[last_dir_idx]:
                continue
            if ni in my_trail_set:
                continue
            legal.append((d, ni))
        if not legal:
            return None

        # Lọc nước an toàn (không đâm đầu địch, không nhảy vào ô địch sắp vào khi đang có đuôi)
        safe = []
        for d, ni in legal:
            if ni in enemy_heads:
                continue
            if trail_len > 0 and ni in danger_1 and grid[ni] != my_idx:
                continue
            if grid[ni] != my_idx and slash_row_turns[ni // w] <= 2:
                continue
            safe.append((d, ni))

        # 1. CẮT ĐUÔI NGAY LẬP TỨC (nếu kề sát đường vẽ địch và không đâm đầu)
        instant_cuts = []
        for d, ni in legal:
            if ni in enemy_heads:
                continue
            victim = enemy_trail_map.get(ni)
            if victim is not None:
                # Đảm bảo không tự nhốt mình vào ngõ cụt nếu đang mang đuôi dài
                score = victim["trail_len"] * 2 + (15 if victim["index"] == leader_idx else 0)
                if ni in danger_1 and trail_len > 6:
                    score -= 40
                instant_cuts.append((score, d, ni))
        if instant_cuts:
            instant_cuts.sort(reverse=True)
            best_score, best_d, best_ni = instant_cuts[0]
            if best_score > -10 or not safe:
                return best_d

        # Nếu không có nước "an toàn tuyệt đối", chọn nước né đâm đầu & về nhà nhanh nhất
        if not safe:
            candidates = [(d, ni) for d, ni in legal if ni not in enemy_heads] or legal
            for d, ni in candidates:
                if grid[ni] == my_idx:
                    return d
            return candidates[0][0]

        # Tính đường về nhà hiện tại
        avoid_now = danger_1 if trail_len > 0 else set()
        home_steps, home_dir, _ = self._bfs_home(
            me_pos, last_dir_idx, grid, my_idx, my_trail_set, enemy_heads,
            avoid_cells=avoid_now, slash_row_turns=slash_row_turns, my_wing=my_wing
        )
        if home_dir is None:
            home_steps, home_dir, _ = self._bfs_home(
                me_pos, last_dir_idx, grid, my_idx, my_trail_set, enemy_heads
            )
        home_turns = self._steps_to_turns(home_steps, my_wing)

        def go_home():
            if home_dir is not None:
                for d, _ in safe:
                    if d == home_dir:
                        return home_dir
                for d, _ in legal:
                    if d == home_dir:
                        return home_dir
            # Fallback: chọn nước giữ nhiều không gian nhất
            return safe[0][0]

        # 2. BẢO VỆ ĐUÔI KHẨN CẤP (hết giờ / laser địch sắp chém / địch sắp cắt đuôi / sắp chạm maxTrail)
        if trail_len > 0:
            min_threat = INF
            laser_urgent = False
            for c in my_trail_list:
                t = enemy_arrival[c]
                if t < min_threat:
                    min_threat = t
                if slash_row_turns[c // w] <= home_turns + 1:
                    laser_urgent = True

            # Margin an toàn động: có wing hoặc địch đều bị đóng băng thì margin nhỏ hơn
            margin = 1 if (my_wing > home_turns and not is_second_wing_step) else 2
            if turns_left <= home_turns + 1:
                return go_home()
            if laser_urgent:
                return go_home()
            if home_turns + margin >= min_threat:
                return go_home()
            if trail_len + home_steps >= max_trail - 3:
                return go_home()

        # Cuối trận: đang ở nhà và chỉ còn <= 2 lượt -> đứng yên hoặc chỉ ăn item sát bên
        if trail_len == 0 and on_home and turns_left <= 2:
            for d, ni in safe:
                if ni in ctx["live_items"]:
                    return d
            return None

        # 3. CHỜ ITEM SẮP XUẤT HIỆN NGAY DƯỚI CHÂN
        up_turn = ctx["upcoming_turn"].get(me_pos)
        if up_turn is not None and up_turn - ctx["turn"] <= 2:
            trail_threat = min((enemy_arrival[c] for c in my_trail_list), default=INF)
            if trail_threat > 3 and not is_second_wing_step:
                if slash_row_turns[me_pos // w] > 3:
                    return None  # Đứng yên hốt item

        # 4. ĐUA ITEM GIÁ TRỊ CAO (so sánh chính xác BFS của ta vs BFS địch)
        item_values = ctx["item_values"]
        if item_values and turns_left > 6:
            max_search = 26 if my_wing > 0 else 20
            avoid_item = set(danger_1)
            for y in range(self.h):
                if slash_row_turns[y] <= 4:
                    row = y * w
                    for x in range(w):
                        gi = row + x
                        if grid[gi] != my_idx:
                            avoid_item.add(gi)

            dist_i, dir_i, path_i, target_i = self._bfs_target(
                me_pos, last_dir_idx,
                lambda c: c in item_values,
                my_trail_set, enemy_heads, avoid_cells=avoid_item, max_dist=max_search
            )
            if dir_i is not None and any(d == dir_i for d, _ in safe):
                val_i = item_values[target_i]
                my_t = self._steps_to_turns(dist_i, my_wing)
                wait_spawn = max(0, ctx["upcoming_turn"].get(target_i, ctx["turn"] + 1) - ctx["turn"] - my_t)
                total_t = my_t + wait_spawn
                enemy_t = enemy_arrival[target_i]

                # Kiểm tra sau khi lấy item có về nhà an toàn không
                new_trail = [c for c in path_i if grid[c] != my_idx]
                if not new_trail and trail_len == 0:
                    safe_return = True
                    total_trip_len = 0
                else:
                    combined = my_trail_set | set(new_trail)
                    last_d_at_item = None
                    if len(path_i) >= 2:
                        diff = path_i[-1] - path_i[-2]
                        last_d_at_item = 1 if diff == 1 else (3 if diff == -1 else (2 if diff == w else 0))
                    elif len(path_i) == 1:
                        last_d_at_item = dir_i
                    ret_s, _, _ = self._bfs_home(
                        target_i, last_d_at_item, grid, my_idx, combined, enemy_heads,
                        max_steps=60
                    )
                    ret_t = self._steps_to_turns(ret_s, max(0, my_wing - total_t))
                    trip_threat = min((enemy_arrival[c] for c in combined), default=INF)
                    total_trip_len = trail_len + len(new_trail) + ret_s
                    safe_return = (total_t + ret_t + 2 < trip_threat) and (total_trip_len < max_trail - 4)

                can_win_race = (total_t < enemy_t) or (total_t == enemy_t and val_i >= 7.0)
                if can_win_race and safe_return and wait_spawn <= 2 and (val_i / (total_t + 1.0)) >= 0.42:
                    return dir_i

        # 5. SĂN ĐƯỜNG VẼ ĐỊCH CHỦ ĐỘNG (nếu ta chưa kéo đuôi quá dài)
        if enemy_trail_map and trail_len <= 6 and turns_left > 5:
            hunt_range = 20 if my_wing > 0 else 15
            dist_h, dir_h, path_h, target_h = self._bfs_target(
                me_pos, last_dir_idx,
                lambda c: c in enemy_trail_map,
                my_trail_set, enemy_heads,
                avoid_cells=(danger_1 if trail_len > 0 else None),
                max_dist=hunt_range
            )
            if dir_h is not None and any(d == dir_h for d, _ in safe):
                victim = enemy_trail_map[target_h]
                my_t = self._steps_to_turns(dist_h, my_wing)
                v_home_t = victim["home_turns"]
                # Chỉ đuổi nếu ta kịp cắt trước khi địch về nhà
                if my_t < v_home_t and (victim["trail_len"] >= 3 or dist_h <= 4):
                    added = [c for c in path_h if grid[c] != my_idx]
                    comb = my_trail_set | set(added)
                    if not comb:
                        return dir_h
                    ret_s, _, _ = self._bfs_home(target_h, None, grid, my_idx, comb, enemy_heads, max_steps=50)
                    ret_t = self._steps_to_turns(ret_s, max(0, my_wing - my_t))
                    threat = min((enemy_arrival[c] for c in comb), default=INF)
                    if my_t + ret_t + 2 < threat:
                        return dir_h

        # 6. ĐÂM CHẶN CHIẾN THUẬT (chỉ khi ta KHÔNG có đuôi và địch cạnh bên đang ôm đuôi khủng)
        if trail_len == 0 and on_home:
            for d, ni in legal:
                if ni in enemy_heads:
                    e = ctx["head_to_enemy"].get(ni)
                    if e and len(e["trail"]) >= 14 and e["stun"] == 0 and e["freeze"] == 0:
                        return d

        # 7. CHỌN ĐIỂM XUẤT PHÁT TỐT NHẤT KHI ĐANG Ở TRONG LÃNH THỔ
        if trail_len == 0:
            if not on_home:
                return go_home()
            best_d = None
            best_score = -1e18
            out_neighbors = [(d, ni) for d, ni in safe if grid[ni] != my_idx]
            if out_neighbors:
                for d, ni in out_neighbors:
                    nx, ny = ni % w, ni // w
                    local_val = 0.0
                    # Quét vùng tiềm năng 6x6 phía trước hướng đi
                    for dy in range(-5, 6):
                        yy = ny + dy
                        if yy < 0 or yy >= self.h:
                            continue
                        if slash_row_turns[yy] <= 6:
                            continue
                        row = yy * w
                        for dx in range(-5, 6):
                            xx = nx + dx
                            if xx < 0 or xx >= w:
                                continue
                            gi = row + xx
                            if self.blocked[gi]:
                                continue
                            g = grid[gi]
                            if g == my_idx:
                                continue
                            # Ưu tiên ô nằm cùng hướng tiến
                            align = 1.25 if (dx * DX[d] + dy * DY[d]) > 0 else 0.75
                            w_cell = 2.2 if g == leader_idx else (1.7 if g >= 0 else 1.0)
                            local_val += w_cell * align
                    # Thưởng bám biên bản đồ / sát tường (tốn ít đuôi hơn để khép vùng lớn)
                    edge_bonus = 6.0 if self.border_mask[ni] else 0.0
                    # Phạt nếu địch đứng quá sát cửa ra
                    threat_pen = 18.0 / max(1.0, float(enemy_arrival[ni]))
                    score = local_val + edge_bonus - threat_pen
                    if score > best_score:
                        best_score = score
                        best_d = d
                if best_d is not None:
                    return best_d

            # Đang ở sâu giữa lãnh thổ mình -> đi ngắn nhất ra mép biên có giá trị cao nhất
            dist_out, dir_out, _, _ = self._bfs_target(
                me_pos, last_dir_idx,
                lambda c: grid[c] != my_idx and slash_row_turns[c // w] > 4,
                set(), enemy_heads, max_dist=60
            )
            if dir_out is not None and any(d == dir_out for d, _ in safe):
                return dir_out
            return safe[0][0]

        # 8. MỞ RỘNG VÒNG KHÉP ĐA BƯỚC (Hạt nhân chiến thuật vượt trội hoàn toàn bot insane)
        # Tính giới hạn độ dài đuôi động theo mức độ an toàn của bản đồ
        all_enemies_disabled = all(max(e["stun"], e["freeze"]) >= 5 for e in ctx["others"])
        if all_enemies_disabled:
            dynamic_cap = min(max_trail - 5, 95)
        elif my_wing > 0:
            dynamic_cap = min(max_trail - 5, 72)
        else:
            dynamic_cap = min(max_trail - 5, 48)

        if trail_len + home_steps >= dynamic_cap:
            return go_home()

        best_d = None
        best_val = -1e18

        for d, ni in safe:
            if grid[ni] == my_idx:
                # Khép vùng ngay lập tức
                cap_val, cap_cells = self._estimate_capture_value(
                    grid, my_idx, leader_idx, my_bbox, my_trail_list
                )
                # Chỉ nên khép sớm nếu đã gom đủ diện tích khá hoặc hiệu suất cao
                turns_spent = max(1, self._steps_to_turns(trail_len + 1, my_wing))
                eff = cap_val / turns_spent
                # Nếu đang mang đuôi lớn mà diện tích thu về cực đậm -> thưởng thêm độ chắc chắn
                bank_bonus = 0.25 * (cap_cells ** 0.5) if cap_cells >= 25 else 0.0
                score = eff + bank_bonus
                if score > best_val:
                    best_val = score
                    best_d = d
                continue

            # Thử bước ra ni và tìm đường về an toàn
            ext_set = my_trail_set | {ni}
            b_steps, _, b_path = self._bfs_home(
                ni, d, grid, my_idx, ext_set, enemy_heads,
                avoid_cells=danger_1, slash_row_turns=slash_row_turns, my_wing=my_wing, max_steps=70
            )
            if b_steps >= INF:
                continue

            b_turns = self._steps_to_turns(b_steps, my_wing)
            if turns_left <= b_turns + 2:
                continue
            if trail_len + 1 + b_steps > dynamic_cap:
                continue

            # Kiểm tra an toàn toàn bộ đuôi + đường về
            worst_threat = enemy_arrival[ni]
            for c in my_trail_list:
                if enemy_arrival[c] < worst_threat:
                    worst_threat = enemy_arrival[c]
            margin = 1 if (my_wing > b_turns + 1) else 2
            if b_turns + margin + 1 >= worst_threat:
                continue

            # Kiểm tra laser trên đường về
            laser_hit = False
            for c in b_path:
                if grid[c] != my_idx and slash_row_turns[c // w] <= b_turns + 2:
                    laser_hit = True
                    break
            if laser_hit:
                continue

            # Tính giá trị khép hiện tại (nếu từ ni quay về ngay)
            proj_trail = my_trail_list + [ni] + [c for c in b_path if grid[c] != my_idx]
            cap_val, cap_cells = self._estimate_capture_value(
                grid, my_idx, leader_idx, my_bbox, proj_trail
            )
            total_turns = max(1, self._steps_to_turns(trail_len + 1 + b_steps, my_wing))
            eff = cap_val / total_turns

            # DỰ PHÓNG ĐA BƯỚC (Rollout 3 bước đi thẳng / bám biên) để phát hiện vòng lớn hình vuông
            if worst_threat > b_turns + 5 and trail_len + 4 + b_steps < dynamic_cap:
                cur = ni
                roll_added = [ni]
                roll_set = set(ext_set)
                cur_d = d
                for _ in range(3):
                    nxt_c = -1
                    for ad, ani in self.adj[cur]:
                        if ad == cur_d and ani not in roll_set and ani not in enemy_heads and grid[ani] != my_idx:
                            if ani not in danger_1 and slash_row_turns[ani // w] > b_turns + 4:
                                nxt_c = ani
                                break
                    if nxt_c < 0:
                        break
                    roll_added.append(nxt_c)
                    roll_set.add(nxt_c)
                    cur = nxt_c
                if len(roll_added) >= 3:
                    r_steps, _, r_path = self._bfs_home(
                        cur, cur_d, grid, my_idx, roll_set, enemy_heads,
                        avoid_cells=danger_1, slash_row_turns=slash_row_turns, my_wing=my_wing, max_steps=60
                    )
                    if r_steps < INF and trail_len + len(roll_added) + r_steps <= dynamic_cap:
                        r_turns = self._steps_to_turns(len(roll_added) + r_steps, my_wing)
                        r_threat = min(worst_threat, *(enemy_arrival[c] for c in roll_added))
                        if r_turns + 2 < r_threat:
                            r_proj = my_trail_list + roll_added + [c for c in r_path if grid[c] != my_idx]
                            r_val, _ = self._estimate_capture_value(
                                grid, my_idx, leader_idx, my_bbox, r_proj
                            )
                            r_eff = r_val / max(1, self._steps_to_turns(trail_len + len(roll_added) + r_steps, my_wing))
                            if r_eff > eff:
                                eff = 0.65 * r_eff + 0.35 * eff

            # Thưởng nhẹ giữ hướng thẳng (vẽ hình chữ nhật gọn, tránh zíc-zắc) và bám biên
            straight_bonus = 0.12 if (last_dir_idx is not None and d == last_dir_idx) else 0.0
            border_bonus = 0.15 if self.border_mask[ni] else 0.0
            steal_bonus = 0.18 if grid[ni] == leader_idx else (0.10 if grid[ni] >= 0 else 0.0)
            score = eff + straight_bonus + border_bonus + steal_bonus

            if score > best_val:
                best_val = score
                best_d = d

        return best_d if best_d is not None else go_home()

    def decide(self, state):
        self._ensure_map(state)
        players = state["players"]
        me = next((p for p in players if p["playerId"] == ME), None)
        if me is None or me["stun"] > 0 or me["freeze"] > 0:
            return None

        w, h = self.w, self.h
        turn = state.get("turn", 0)
        max_turns = (state.get("config") or {}).get("maxTurns", 600)
        turns_left = max(1, max_turns - turn)
        rules = state.get("rules") or {}
        max_trail = rules.get("maxTrail", 120)

        grid = self._parse_grid(state["owner"])
        my_idx = me["index"]
        others = [p for p in players if p["index"] != my_idx]

        # Xác định đối thủ dẫn đầu để ưu tiên cướp đất & cắt đuôi
        leader_idx = -1
        if others:
            leader = max(others, key=lambda p: (p["score"], p["area"]))
            leader_idx = leader["index"]

        # Khung bao lãnh thổ hiện tại của ta
        min_x, min_y, max_x, max_y = w - 1, h - 1, 0, 0
        for i, g in enumerate(grid):
            if g == my_idx:
                cx, cy = i % w, i // w
                if cx < min_x:
                    min_x = cx
                if cx > max_x:
                    max_x = cx
                if cy < min_y:
                    min_y = cy
                if cy > max_y:
                    max_y = cy
        if max_x < min_x:
            min_x = max_x = me["x"]
            min_y = max_y = me["y"]

        # Tính ma trận BFS khoảng cách đe dọa thực tế từ tất cả đối thủ
        enemy_arrival = self._compute_enemy_arrival(others)
        enemy_heads = set()
        head_to_enemy = {}
        danger_1 = set()
        enemy_trail_map = {}

        for e in others:
            e_pos = e["y"] * w + e["x"]
            enemy_heads.add(e_pos)
            head_to_enemy[e_pos] = e
            if e["stun"] == 0 and e["freeze"] == 0:
                danger_1.add(e_pos)
                for _, ni in self.adj[e_pos]:
                    danger_1.add(ni)
                    if e["wing"] > 0:
                        for _, ni2 in self.adj[ni]:
                            danger_1.add(ni2)
            if e["trail"]:
                e_home_t = self._enemy_home_turns(e, grid)
                info = {"index": e["index"], "trail_len": len(e["trail"]), "home_turns": e_home_t}
                for tx, ty in e["trail"]:
                    enemy_trail_map[ty * w + tx] = info

        # Chỉ né vệt laser của ĐỐI THỦ (laser của chính mình không cắt đuôi mình!)
        slash_row_turns = [INF] * h
        for sl in state.get("pendingSlashes") or []:
            if sl.get("by") == ME:
                continue
            left = sl["turn"] - turn
            if left <= 0:
                continue
            r0, r1 = sl["rows"][0], sl["rows"][1]
            for yy in range(max(0, r0), min(h, r1 + 1)):
                if left < slash_row_turns[yy]:
                    slash_row_turns[yy] = left

        # Định giá động tất cả item hiện có và sắp xuất hiện
        n_active_opps = sum(1 for e in others if e["freeze"] == 0)
        base_item_val = {
            "hourglass": 9.8 if (n_active_opps >= 2 and turns_left > 15) else 6.5,
            "saber": min(11.0, 5.5 + w * 0.11) if turns_left > 8 else 2.0,
            "megabomb": 7.8 if len(others) >= 2 else 5.5,
            "wing": (7.2 if w >= 40 else 6.0) if turns_left > 10 else 2.5,
            "bomb": 4.4,
        }
        item_values = {}
        live_items = set()
        upcoming_turn = {}

        for it in state.get("items") or []:
            sz = ITEM_SIZE.get(it["type"], 1)
            v = base_item_val.get(it["type"], 3.0)
            for dy in range(sz):
                for dx in range(sz):
                    ci = (it["y"] + dy) * w + (it["x"] + dx)
                    item_values[ci] = max(item_values.get(ci, 0.0), v)
                    live_items.add(ci)

        for up in state.get("upcomingItems") or []:
            sz = ITEM_SIZE.get(up["type"], 1)
            v = base_item_val.get(up["type"], 3.0) * 0.92
            for dy in range(sz):
                for dx in range(sz):
                    ci = (up["y"] + dy) * w + (up["x"] + dx)
                    if ci not in live_items:
                        item_values[ci] = max(item_values.get(ci, 0.0), v)
                        upcoming_turn[ci] = min(upcoming_turn.get(ci, INF), up["turn"])

        ctx = {
            "grid": grid,
            "my_idx": my_idx,
            "leader_idx": leader_idx,
            "others": others,
            "enemy_arrival": enemy_arrival,
            "enemy_heads": enemy_heads,
            "head_to_enemy": head_to_enemy,
            "danger_1": danger_1,
            "enemy_trail_map": enemy_trail_map,
            "slash_row_turns": slash_row_turns,
            "item_values": item_values,
            "live_items": live_items,
            "upcoming_turn": upcoming_turn,
            "turn": turn,
            "turns_left": turns_left,
            "max_trail": max_trail,
            "my_bbox": (min_x, min_y, max_x, max_y),
        }

        me_pos = me["y"] * w + me["x"]
        last_dir_idx = DIR_TO_IDX.get(me["lastDir"])
        my_trail_list = [ty * w + tx for tx, ty in me["trail"]]
        my_wing = me["wing"]

        d1 = self._pick_single_step(ctx, me_pos, last_dir_idx, my_trail_list, my_wing, False)
        if d1 is None:
            return None

        # Nếu có Giày cánh (wing > 0): tính đồng bộ bước thứ 2
        if my_wing > 0:
            p1 = (me["y"] + DY[d1]) * w + (me["x"] + DX[d1])
            # Nếu bước 1 đã đáp trúng item sắp xuất hiện ngay cuối lượt này -> dừng ở 1 bước để hốt luôn!
            if upcoming_turn.get(p1) == turn + 1:
                return {"direction": DIRS[d1]}

            # Mô phỏng trạng thái sau bước 1
            if grid[p1] == my_idx:
                sim_trail = []
            else:
                sim_trail = my_trail_list + [p1]

            d2 = self._pick_single_step(ctx, p1, d1, sim_trail, my_wing, True)
            if d2 is not None and d2 != OPP[d1]:
                return {"directions": [DIRS[d1], DIRS[d2]]}

        return {"direction": DIRS[d1]}


def main():
    http_client = FastHTTP(API)
    bot = LeviathanBot()
    auth_hdr = {"x-player-token": TOKEN}
    print(f"LeviathanBot ({ME}) sẵn sàng cho trận {GAME}", flush=True)

    last_turn = -1
    while True:
        try:
            code, raw = http_client.request("GET", f"/game/{GAME}/status")
            if code != 200:
                time.sleep(0.2)
                continue
            status = json.loads(raw.decode("utf-8"))
            if status["status"] == "finished":
                print(f"Trận kết thúc ở lượt {status['currentTurn']}", flush=True)
                return

            if status["status"] == "playing" and status["currentTurn"] != last_turn:
                last_turn = status["currentTurn"]
                sc, sraw = http_client.request("GET", f"/game/{GAME}/state")
                if sc == 200:
                    state = json.loads(sraw.decode("utf-8"))
                    payload = bot.decide(state)
                    if payload:
                        ac, araw = http_client.request(
                            "POST",
                            f"/game/{GAME}/player/{ME}/move",
                            body=payload,
                            headers=auth_hdr,
                        )
                        if ac != 200:
                            print(f"Lượt {last_turn + 1} bị từ chối ({ac}): {araw.decode('utf-8', 'ignore')}", flush=True)

            tick = status.get("tickInterval") or 500
            time.sleep(min(0.15, max(0.03, tick / 5000.0)))
        except Exception as err:
            print("Lỗi vòng lặp:", err, flush=True)
            time.sleep(0.5)


if __name__ == "__main__":
    main()
