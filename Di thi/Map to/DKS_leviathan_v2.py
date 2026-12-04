# Bot Leviathan — Hành trình chinh phục đại dương (Python 3.12, chỉ dùng thư viện chuẩn)
# Tự động đọc biến môi trường: API_URL, GAME_ID, PLAYER_ID, PLAYER_TOKEN.
# Tùy chọn tinh chỉnh: LEVIATHAN_WEIGHTS_JSON hoặc LEVIATHAN_WEIGHTS_FILE.

from collections import deque
import http.client
import json
import os
import time
import urllib.parse

API = os.environ.get("API_URL", "").rstrip("/")
GAME = os.environ.get("GAME_ID", "bench")
ME = os.environ.get("PLAYER_ID", "me")
TOKEN = os.environ.get("PLAYER_TOKEN", "bench")

DIRS = ("up", "right", "down", "left")
DX = (0, 1, 0, -1)
DY = (-1, 0, 1, 0)
OPP = (2, 3, 0, 1)
DIR_TO_IDX = {"up": 0, "right": 1, "down": 2, "left": 3}
ITEM_SIZE = {"bomb": 1, "wing": 1, "hourglass": 1, "megabomb": 2, "saber": 2}
INF = 10**9

# Bộ trọng số chiến thuật (có thể tinh chỉnh tự động qua tuner.py)
DEFAULT_WEIGHTS = {
    "leader_cell_mult": 2.20,      # Hệ số giá trị ô đất của đối thủ top 1
    "enemy_cell_mult": 1.75,       # Hệ số giá trị ô đất của đối thủ khác
    "rollout_weight": 0.65,        # Tỷ trọng điểm dự phóng đa bước vs khép ngay
    "rollout_steps": 3,            # Số bước dự phóng mở rộng vòng khép (2..5)
    "straight_bonus": 0.12,        # Thưởng đi thẳng tạo khối chữ nhật gọn
    "border_bonus": 0.15,          # Thưởng bám biên bản đồ
    "steal_leader_bonus": 0.18,    # Thưởng đè trực tiếp lên đất top 1
    "edge_out_bonus": 6.00,        # Thưởng xuất phát từ biên khi ở trong nhà
    "threat_out_pen": 25.00,       # Phạt xuất phát gần đối thủ
    "bank_bonus_mult": 0.25,       # Thưởng khép sớm khi đã gom vòng >= 25 ô
    "item_min_roi": 0.42,          # Ngưỡng hiệu suất tối thiểu để đua item
    "item_w_hourglass": 9.80,      # Trọng số Đồng hồ cát
    "item_w_saber": 5.50,          # Trọng số nền Kiếm laser
    "item_w_megabomb": 7.80,       # Trọng số Siêu bom
    "item_w_wing": 7.20,           # Trọng số Giày cánh
    "item_w_bomb": 4.40,           # Trọng số Bom
    "dynamic_cap_base": 48,        # Độ dài đuôi tối đa cơ sở (khi không có wing)
    "slash_avoid_turns": 3,        # Số lượt cảnh báo trước để né dải laser địch
}


def load_weights():
    w = dict(DEFAULT_WEIGHTS)
    raw_json = os.environ.get("LEVIATHAN_WEIGHTS_JSON")
    if raw_json:
        try:
            w.update(json.loads(raw_json))
        except Exception:
            pass
    w_file = os.environ.get("LEVIATHAN_WEIGHTS_FILE")
    if w_file and os.path.exists(w_file):
        try:
            with open(w_file, "r", encoding="utf-8") as f:
                w.update(json.load(f))
        except Exception:
            pass
    return w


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
    def __init__(self, weights=None):
        self.weights = weights or load_weights()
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
        slash_lim = self.weights["slash_avoid_turns"]

        for d, ni in adj[start_idx]:
            if last_dir_idx is not None and d == OPP[last_dir_idx]:
                continue
            if ni in forbidden or ni in enemy_heads:
                continue
            if avoid_cells and ni in avoid_cells and grid[ni] != my_idx:
                continue
            if slash_row_turns and grid[ni] != my_idx:
                if slash_row_turns[ni // w] <= slash_lim:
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
        """Tính chính xác giá trị vùng khép được bằng flood-fill trên khung bao mở rộng 1 ô."""
        w, h = self.w, self.h
        wt = self.weights
        leader_mult = wt["leader_cell_mult"]
        enemy_mult = wt["enemy_cell_mult"]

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
                            val += leader_mult
                        elif g >= 0:
                            val += enemy_mult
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
        w = self.w
        wt = self.weights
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
        slash_lim = wt["slash_avoid_turns"]

        legal = []
        for d, ni in self.adj[me_pos]:
            if last_dir_idx is not None and d == OPP[last_dir_idx]:
                continue
            if ni in my_trail_set:
                continue
            legal.append((d, ni))
        if not legal:
            return None

        safe = []
        for d, ni in legal:
            if ni in enemy_heads:
                continue
            if ni in danger_1 and grid[ni] != my_idx:
                continue
            if grid[ni] != my_idx and slash_row_turns[ni // w] <= slash_lim:
                continue
            safe.append((d, ni))

        # 1. CẮT ĐUÔI NGAY LẬP TỨC
        instant_cuts = []
        for d, ni in legal:
            if ni in enemy_heads:
                continue
            victim = enemy_trail_map.get(ni)
            if victim is not None:
                score = victim["trail_len"] * 2 + (15 if victim["index"] == leader_idx else 0)
                if ni in danger_1 and trail_len > 6:
                    score -= 40
                instant_cuts.append((score, d, ni))
        if instant_cuts:
            instant_cuts.sort(reverse=True)
            best_score, best_d, best_ni = instant_cuts[0]
            if best_score > -10 or not safe:
                return best_d

        if not safe:
            candidates = [(d, ni) for d, ni in legal if ni not in enemy_heads] or legal
            for d, ni in candidates:
                if grid[ni] == my_idx:
                    return d
            return candidates[0][0]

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
            return safe[0][0]

        # 2. BẢO VỆ ĐUÔI KHẨN CẤP
        if trail_len > 0:
            min_threat = INF
            laser_urgent = False
            for c in my_trail_list:
                t = enemy_arrival[c]
                if t < min_threat:
                    min_threat = t
                if slash_row_turns[c // w] <= home_turns + 1:
                    laser_urgent = True

            margin = 1 if (my_wing > home_turns and not is_second_wing_step) else 2
            if turns_left <= home_turns + 1:
                return go_home()
            if laser_urgent:
                return go_home()
            if home_turns + margin >= min_threat:
                return go_home()
            if trail_len + home_steps >= max_trail - 3:
                return go_home()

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
                    return None

        # 4. ĐUA ITEM GIÁ TRỊ CAO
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

                new_trail = [c for c in path_i if grid[c] != my_idx]
                if not new_trail and trail_len == 0:
                    safe_return = True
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
                if can_win_race and safe_return and wait_spawn <= 2 and (val_i / (total_t + 1.0)) >= wt["item_min_roi"]:
                    return dir_i

        # 5. SĂN ĐƯỜNG VẼ ĐỊCH CHỦ ĐỘNG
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

        # 6. ĐÂM CHẶN CHIẾN THUẬT
        if trail_len == 0 and on_home:
            for d, ni in legal:
                if ni in enemy_heads:
                    e = ctx["head_to_enemy"].get(ni)
                    if e and len(e["trail"]) >= 14 and e["stun"] == 0 and e["freeze"] == 0:
                        return d

        # 7. CHỌN ĐIỂM XUẤT PHÁT KHI ĐANG Ở TRONG LÃNH THỔ
        if trail_len == 0:
            if not on_home:
                return go_home()
            best_d = None
            best_score = -1e18
            out_neighbors = [(d, ni) for d, ni in safe if grid[ni] != my_idx]
            if out_neighbors:
                leader_mult = wt["leader_cell_mult"]
                enemy_mult = wt["enemy_cell_mult"]
                edge_w = wt["edge_out_bonus"]
                threat_w = wt["threat_out_pen"]
                for d, ni in out_neighbors:
                    nx, ny = ni % w, ni // w
                    local_val = 0.0
                    for dy in range(-5, 6):
                        yy = ny + dy
                        if yy < 0 or yy >= self.h or slash_row_turns[yy] <= 6:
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
                            align = 1.25 if (dx * DX[d] + dy * DY[d]) > 0 else 0.75
                            w_cell = leader_mult if g == leader_idx else (enemy_mult if g >= 0 else 1.0)
                            local_val += w_cell * align
                    edge_bonus = edge_w if self.border_mask[ni] else 0.0
                    threat_pen = threat_w / max(1.0, float(enemy_arrival[ni]))
                    score = local_val + edge_bonus - threat_pen
                    if score > best_score:
                        best_score = score
                        best_d = d
                if best_d is not None:
                    return best_d

            dist_out, dir_out, _, _ = self._bfs_target(
                me_pos, last_dir_idx,
                lambda c: grid[c] != my_idx and slash_row_turns[c // w] > 4,
                set(), enemy_heads, max_dist=60
            )
            if dir_out is not None and any(d == dir_out for d, _ in safe):
                return dir_out
            return safe[0][0]

        # 8. MỞ RỘNG VÒNG KHÉP ĐA BƯỚC
        cap_base = min(int(wt["dynamic_cap_base"]), max(14, int(min(self.w, self.h) * 0.90)))
        all_enemies_disabled = all(max(e["stun"], e["freeze"]) >= 5 for e in ctx["others"])
        if all_enemies_disabled:
            dynamic_cap = min(max_trail - 5, int(cap_base * 1.95))
        elif my_wing > 0:
            dynamic_cap = min(max_trail - 5, int(cap_base * 1.5))
        else:
            dynamic_cap = min(max_trail - 5, cap_base)

        if trail_len + home_steps >= dynamic_cap:
            return go_home()

        best_d = None
        best_val = -1e18
        roll_steps = max(1, int(round(wt["rollout_steps"])))
        roll_w = wt["rollout_weight"]

        for d, ni in safe:
            if grid[ni] == my_idx:
                cap_val, cap_cells = self._estimate_capture_value(
                    grid, my_idx, leader_idx, my_bbox, my_trail_list
                )
                turns_spent = max(1, self._steps_to_turns(trail_len + 1, my_wing))
                eff = cap_val / turns_spent
                bank_bonus = wt["bank_bonus_mult"] * (cap_cells ** 0.5) if cap_cells >= 25 else 0.0
                score = eff + bank_bonus
                if score > best_val:
                    best_val = score
                    best_d = d
                continue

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

            worst_threat = enemy_arrival[ni]
            for c in my_trail_list:
                if enemy_arrival[c] < worst_threat:
                    worst_threat = enemy_arrival[c]
            margin = 1 if (my_wing > b_turns + 1) else 2
            if b_turns + margin + 1 >= worst_threat:
                continue

            laser_hit = False
            for c in b_path:
                if grid[c] != my_idx and slash_row_turns[c // w] <= b_turns + 2:
                    laser_hit = True
                    break
            if laser_hit:
                continue

            proj_trail = my_trail_list + [ni] + [c for c in b_path if grid[c] != my_idx]
            cap_val, _ = self._estimate_capture_value(
                grid, my_idx, leader_idx, my_bbox, proj_trail
            )
            total_turns = max(1, self._steps_to_turns(trail_len + 1 + b_steps, my_wing))
            eff = cap_val / total_turns

            if worst_threat > b_turns + 5 and trail_len + roll_steps + 1 + b_steps < dynamic_cap:
                cur = ni
                roll_added = [ni]
                roll_set = set(ext_set)
                cur_d = d
                for _ in range(roll_steps):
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
                if len(roll_added) >= min(3, roll_steps):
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
                                eff = roll_w * r_eff + (1.0 - roll_w) * eff

            straight_bonus = wt["straight_bonus"] if (last_dir_idx is not None and d == last_dir_idx) else 0.0
            border_bonus = wt["border_bonus"] if self.border_mask[ni] else 0.0
            steal_bonus = wt["steal_leader_bonus"] if grid[ni] == leader_idx else (0.10 if grid[ni] >= 0 else 0.0)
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
        wt = self.weights
        turn = state.get("turn", 0)
        max_turns = (state.get("config") or {}).get("maxTurns", 600)
        turns_left = max(1, max_turns - turn)
        rules = state.get("rules") or {}
        max_trail = rules.get("maxTrail", 120)

        grid = self._parse_grid(state["owner"])
        my_idx = me["index"]
        others = [p for p in players if p["index"] != my_idx]

        leader_idx = -1
        if others:
            leader = max(others, key=lambda p: (p["score"], p["area"]))
            leader_idx = leader["index"]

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

        n_active_opps = sum(1 for e in others if e["freeze"] == 0)
        base_item_val = {
            "hourglass": wt["item_w_hourglass"] if (n_active_opps >= 2 and turns_left > 15) else wt["item_w_hourglass"] * 0.66,
            "saber": min(11.5, wt["item_w_saber"] + w * 0.11) if turns_left > 8 else 2.0,
            "megabomb": wt["item_w_megabomb"] if len(others) >= 2 else wt["item_w_megabomb"] * 0.70,
            "wing": (wt["item_w_wing"] if w >= 40 else wt["item_w_wing"] * 0.83) if turns_left > 10 else 2.5,
            "bomb": wt["item_w_bomb"],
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

        if my_wing > 0:
            p1 = (me["y"] + DY[d1]) * w + (me["x"] + DX[d1])
            if upcoming_turn.get(p1) == turn + 1:
                return {"direction": DIRS[d1]}

            sim_trail = [] if grid[p1] == my_idx else (my_trail_list + [p1])
            d2 = self._pick_single_step(ctx, p1, d1, sim_trail, my_wing, True)
            if d2 is not None and d2 != OPP[d1]:
                return {"directions": [DIRS[d1], DIRS[d2]]}

        return {"direction": DIRS[d1]}


def main():
    http_client = FastHTTP(API)
    bot = LeviathanBot()
    auth_hdr = {"x-player-token": TOKEN}

    last_turn = -1
    while True:
        try:
            code, raw = http_client.request("GET", f"/game/{GAME}/status")
            if code != 200:
                time.sleep(0.05)
                continue
            status = json.loads(raw.decode("utf-8"))
            if status["status"] == "finished":
                return

            if status["status"] == "playing" and status["currentTurn"] != last_turn:
                last_turn = status["currentTurn"]
                sc, sraw = http_client.request("GET", f"/game/{GAME}/state")
                if sc == 200:
                    state = json.loads(sraw.decode("utf-8"))
                    payload = bot.decide(state)
                    if payload:
                        http_client.request(
                            "POST",
                            f"/game/{GAME}/player/{ME}/move",
                            body=payload,
                            headers=auth_hdr,
                        )

            tick = status.get("tickInterval") or 300
            time.sleep(min(0.08, max(0.005, tick / 8000.0)))
        except Exception:
            time.sleep(0.1)


def bench_main():
    global ME
    bot = LeviathanBot()
    for line in __import__("sys").stdin:
        try:
            msg = json.loads(line)
            if msg.get("cmd") == "reset":
                ME = msg.get("playerId", "me")
                bot = LeviathanBot()
                result = {"ok": True}
            else:
                ME = msg.get("playerId", "me")
                result = bot.decide(msg.get("state", {}))
            print(json.dumps(result, separators=(",", ":")), flush=True)
        except Exception as exc:
            print(json.dumps({"error": str(exc)}), flush=True)


if __name__ == "__main__":
    if "--bench" in __import__("sys").argv:
        bench_main()
    else:
        main()
