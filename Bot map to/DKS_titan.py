#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""ABYSSAL TITAN 1.0 (Python) — bot chiếm lãnh thổ cho bộ luyện tập VMU.

Chỉ dùng thư viện chuẩn Python 3. Không cần pip install.
Giao thức: API_URL, GAME_ID, PLAYER_ID, PLAYER_TOKEN.
"""

import json
import math
import os
import time
import urllib.error
import urllib.request
from collections import deque

DIRS = ("up", "right", "down", "left")
DELTA = {"up": (0, -1), "right": (1, 0), "down": (0, 1), "left": (-1, 0)}
OPP = {"up": "down", "right": "left", "down": "up", "left": "right"}
ITEM_VALUE = {"saber": 7, "megabomb": 6, "hourglass": 5, "wing": 4, "bomb": 3}
ITEM_SIZE = {"bomb": 1, "megabomb": 2, "wing": 1, "hourglass": 1, "saber": 2}

# Tham số riêng của hai biến thể bot.
ITEM_SEARCH_DEPTH = 18
ITEM_MAX_TRAIL = 80
ITEM_EQUAL_ETA_ALLOWED = True
ITEM_SAFETY_MARGIN = 1
TRAIL_MAX_NORMAL = 85
TRAIL_MAX_WING = 100
TRAIL_ENEMY_MARGIN = 1
AREA_ENEMY_MARGIN = 1


def grid_from_owner(state):
    """Đổi bản đồ owner (chủ sở hữu) dạng chuỗi thành mảng số."""
    w, h = int(state["width"]), int(state["height"])
    grid = [-1] * (w * h)
    owner = state.get("owner") or []
    for y in range(h):
        row = owner[y] if y < len(owner) else ""
        for x in range(min(w, len(row))):
            ch = row[x]
            if "0" <= ch <= "9":
                grid[y * w + x] = ord(ch) - ord("0")
    return grid


def make_context(state, player_id, turn, max_turns):
    players = state.get("players") or []
    me = next((p for p in players if p.get("playerId") == player_id), None)
    if me is None:
        return None

    w, h = int(state["width"]), int(state["height"])
    grid = grid_from_owner(state)
    blocked = [False] * (w * h)
    for obstacle in state.get("obstacles") or []:
        ox, oy = int(obstacle.get("x", 0)), int(obstacle.get("y", 0))
        ow, oh = int(obstacle.get("w") or 1), int(obstacle.get("h") or 1)
        for y in range(oy, oy + oh):
            for x in range(ox, ox + ow):
                if 0 <= x < w and 0 <= y < h:
                    blocked[y * w + x] = True

    others = [p for p in players if p.get("playerId") != player_id]
    my_trail = {int(y) * w + int(x) for x, y in (me.get("trail") or [])}
    enemy_trail = {}
    for player in others:
        for x, y in (player.get("trail") or []):
            enemy_trail[int(y) * w + int(x)] = player

    return {
        "state": state, "me": me, "others": others, "w": w, "h": h,
        "grid": grid, "blocked": blocked, "my_trail": my_trail,
        "enemy_trail": enemy_trail, "turn": int(turn), "max_turns": int(max_turns),
        "rules": state.get("rules") or {},
    }


def idx(ctx, x, y):
    return y * ctx["w"] + x


def pos(ctx, index):
    return index % ctx["w"], index // ctx["w"]


def dist_manhattan(ctx, index, player):
    x, y = pos(ctx, index)
    return abs(x - int(player["x"])) + abs(y - int(player["y"]))


def step_index(ctx, index, direction):
    x, y = pos(ctx, index)
    dx, dy = DELTA[direction]
    nx, ny = x + dx, y + dy
    if nx < 0 or ny < 0 or nx >= ctx["w"] or ny >= ctx["h"]:
        return -1
    ni = idx(ctx, nx, ny)
    return -1 if ctx["blocked"][ni] else ni


def occupied_head(ctx, index):
    return any(idx(ctx, int(p["x"]), int(p["y"])) == index for p in ctx["others"])


def enemy_near(ctx, index):
    x, y = pos(ctx, index)
    for enemy in ctx["others"]:
        if int(enemy.get("stun", 0) or 0) == 0 and int(enemy.get("freeze", 0) or 0) == 0:
            radius = 2 if int(enemy.get("wing", 0) or 0) > 0 else 1
            if abs(x - int(enemy["x"])) + abs(y - int(enemy["y"])) <= radius:
                return True
    return False


def legal_directions(ctx):
    me = ctx["me"]
    here = idx(ctx, int(me["x"]), int(me["y"]))
    last_dir = me.get("lastDir")
    result = []
    for direction in DIRS:
        if last_dir and OPP.get(direction) == last_dir:
            continue
        ni = step_index(ctx, here, direction)
        if ni >= 0 and ni not in ctx["my_trail"] and not occupied_head(ctx, ni):
            result.append(direction)
    return result


def enemy_eta(ctx, cells):
    if not cells:
        return math.inf
    best = math.inf
    for enemy in ctx["others"]:
        distance = min(dist_manhattan(ctx, cell, enemy) for cell in cells)
        speed = 2 if int(enemy.get("wing", 0) or 0) > 0 else 1
        eta = math.ceil(distance / speed) + max(
            int(enemy.get("stun", 0) or 0), int(enemy.get("freeze", 0) or 0)
        )
        best = min(best, eta)
    return best


def slash_threat(ctx, index, horizon):
    y = index // ctx["w"]
    slashes = ctx["state"].get("pendingSlashes") or ctx["state"].get("slashes") or []
    for slash in slashes:
        rows = slash.get("rows") or [0, -1]
        left = int(slash.get("turn", 10**9)) - ctx["turn"] + 1
        if left <= horizon and int(rows[0]) <= y <= int(rows[1]):
            return True
    return False


def bfs(ctx, start, last_dir, is_goal, can_enter, max_distance=math.inf):
    """BFS (tìm kiếm theo chiều rộng) trả đường đi ngắn nhất tới mục tiêu."""
    total = ctx["w"] * ctx["h"]
    prev = [-2] * total
    first = [None] * total
    distance = [-1] * total
    queue = deque([start])
    prev[start] = -1
    distance[start] = 0

    while queue:
        at = queue.popleft()
        depth = distance[at]
        if depth >= max_distance:
            continue
        for direction in DIRS:
            if depth == 0 and last_dir and OPP.get(direction) == last_dir:
                continue
            nxt = step_index(ctx, at, direction)
            if nxt < 0 or prev[nxt] != -2 or not can_enter(nxt):
                continue
            prev[nxt] = at
            distance[nxt] = depth + 1
            first[nxt] = direction if depth == 0 else first[at]
            if is_goal(nxt):
                path = []
                p = at
                while p != start and p >= 0:
                    path.insert(0, p)
                    p = prev[p]
                return {"first_dir": first[nxt], "dist": depth + 1, "path": path, "target": nxt}
            queue.append(nxt)
    return None


def bfs_home(ctx, start, last_dir, extra_blocked=None, safe=False, max_distance=math.inf):
    extra_blocked = extra_blocked or set()
    me_index = int(ctx["me"]["index"])
    return bfs(
        ctx, start, last_dir,
        lambda cell: ctx["grid"][cell] == me_index,
        lambda cell: cell not in ctx["my_trail"] and cell not in extra_blocked
        and not occupied_head(ctx, cell) and (not safe or not enemy_near(ctx, cell)),
        max_distance,
    )


def area_potential(ctx, extra_path):
    """Ước lượng diện tích có thể khép vòng để chiếm thêm."""
    total = ctx["w"] * ctx["h"]
    me_index = int(ctx["me"]["index"])
    barrier = [False] * total
    outside = [False] * total
    for i in range(total):
        if ctx["grid"][i] == me_index:
            barrier[i] = True
    for i in ctx["my_trail"]:
        barrier[i] = True
    for i in extra_path:
        barrier[i] = True

    queue = deque()

    def push(cell):
        if not barrier[cell] and not outside[cell]:
            outside[cell] = True
            queue.append(cell)

    w, h = ctx["w"], ctx["h"]
    for x in range(w):
        push(x)
        push((h - 1) * w + x)
    for y in range(h):
        push(y * w)
        push(y * w + w - 1)

    while queue:
        cell = queue.popleft()
        x, y = pos(ctx, cell)
        if x > 0:
            push(cell - 1)
        if x + 1 < w:
            push(cell + 1)
        if y > 0:
            push(cell - w)
        if y + 1 < h:
            push(cell + w)

    score = 0.0
    for i in range(total):
        if not outside[i] and ctx["grid"][i] != me_index and not ctx["blocked"][i]:
            score += 1.5 if ctx["grid"][i] >= 0 else 1.0
    return score


def item_plan(ctx, current, legal):
    """Tìm item (vật phẩm) gần, nhưng phải tính được đường quay về."""
    me = ctx["me"]
    speed = 2 if int(me.get("wing", 0) or 0) > 0 else 1
    cells, waits = {}, {}

    def add_item(item, upcoming):
        item_type = item.get("type", "")
        size = ITEM_SIZE.get(item_type, 1)
        base = ITEM_VALUE.get(item_type, 2)
        x0, y0 = int(item.get("x", -999)), int(item.get("y", -999))
        for dy in range(size):
            for dx in range(size):
                x, y = x0 + dx, y0 + dy
                if 0 <= x < ctx["w"] and 0 <= y < ctx["h"]:
                    cell = idx(ctx, x, y)
                    cells[cell] = base * (0.9 if upcoming else 1.0)
                    if upcoming:
                        waits[cell] = int(item.get("turn", ctx["turn"]))

    for item in ctx["state"].get("items") or []:
        add_item(item, False)
    for item in (ctx["state"].get("upcomingItems") or ctx["state"].get("upcoming") or []):
        add_item(item, True)
    if not cells:
        return None

    total = ctx["w"] * ctx["h"]
    prev = [-2] * total
    first = [None] * total
    distance = [-1] * total
    queue = deque([current])
    prev[current] = -1
    distance[current] = 0
    me_index = int(me["index"])

    while queue:
        at = queue.popleft()
        depth = distance[at]
        if depth >= ITEM_SEARCH_DEPTH:
            continue
        for direction in DIRS:
            if depth == 0 and me.get("lastDir") and OPP.get(direction) == me.get("lastDir"):
                continue
            nxt = step_index(ctx, at, direction)
            if nxt < 0 or prev[nxt] != -2 or nxt in ctx["my_trail"]:
                continue
            if occupied_head(ctx, nxt) or enemy_near(ctx, nxt):
                continue
            if ctx["grid"][nxt] != me_index and slash_threat(ctx, nxt, 8):
                continue
            prev[nxt] = at
            distance[nxt] = depth + 1
            first[nxt] = direction if depth == 0 else first[at]
            queue.append(nxt)

    best = None
    for target, value in cells.items():
        route_dist = distance[target]
        if route_dist <= 0 or first[target] not in legal:
            continue
        route = []
        p = target
        while p != current and p >= 0:
            route.insert(0, p)
            p = prev[p]
        outbound = [cell for cell in route if ctx["grid"][cell] != me_index]
        blocked_path = set(route)
        home_dist = 0
        if ctx["grid"][target] != me_index:
            home = bfs(
                ctx, target, None,
                lambda cell: ctx["grid"][cell] == me_index,
                lambda cell: cell not in ctx["my_trail"] and cell not in blocked_path
                and not occupied_head(ctx, cell),
            )
            if not home:
                continue
            home_dist = home["dist"]

        projected_trail = len(me.get("trail") or []) + len(outbound) + home_dist
        max_trail = min(int(ctx["rules"].get("maxTrail") or 120) - 5, ITEM_MAX_TRAIL)
        if projected_trail >= max_trail:
            continue

        time_to_item = math.ceil(route_dist / speed)
        eta_target = enemy_eta(ctx, [target])
        if ITEM_EQUAL_ETA_ALLOWED:
            if time_to_item > eta_target:
                continue
        elif time_to_item >= eta_target:
            continue
        warn_turn = waits.get(target)
        wait = max(0, warn_turn - ctx["turn"] + 1) if warn_turn is not None else 0
        extra_wait = max(0, wait - time_to_item)
        total_time = math.ceil((route_dist + home_dist) / speed) + extra_wait
        safe = not outbound or total_time + ITEM_SAFETY_MARGIN < enemy_eta(ctx, list(ctx["my_trail"]) + outbound)
        if not safe or extra_wait > 3:
            continue
        if value / (route_dist + extra_wait + 1) < 0.35:
            continue
        score = value / (route_dist + extra_wait + 1)
        if best is None or score > best["score"]:
            best = {"dir": first[target], "score": score, "item": True}
    return best


def choose_base_move(ctx):
    me, state = ctx["me"], ctx["state"]
    here = idx(ctx, int(me["x"]), int(me["y"]))
    remaining = ctx["max_turns"] - ctx["turn"]
    speed = 2 if int(me.get("wing", 0) or 0) > 0 else 1

    slashes = []
    for slash in (state.get("pendingSlashes") or state.get("slashes") or []):
        rows = slash.get("rows") or [0, -1]
        slashes.append({"y0": int(rows[0]), "y1": int(rows[1]),
                        "left": int(slash.get("turn", 10**9)) - ctx["turn"] + 1})

    def laser_soon(cell, horizon):
        y = cell // ctx["w"]
        return any(s["left"] <= horizon and s["y0"] <= y <= s["y1"] for s in slashes)

    legal = []
    for direction in DIRS:
        if me.get("lastDir") and OPP.get(direction) == me.get("lastDir"):
            continue
        nxt = step_index(ctx, here, direction)
        if nxt < 0 or nxt in ctx["my_trail"] or occupied_head(ctx, nxt) or enemy_near(ctx, nxt):
            continue
        if ctx["grid"][nxt] != int(me["index"]) and laser_soon(nxt, 8):
            continue
        legal.append(direction)
    if not legal:
        return None

    safe_home = bfs_home(ctx, here, me.get("lastDir"), safe=True)
    any_home = safe_home or bfs_home(ctx, here, me.get("lastDir"), safe=False)
    return_dir = any_home["first_dir"] if any_home and any_home["first_dir"] in legal else legal[0]

    def return_choice():
        return return_dir

    if not me.get("trail") and remaining <= 4:
        return None
    if me.get("trail") and remaining <= math.ceil((any_home["dist"] if any_home else 0) / speed) + 3:
        return return_choice()
    if me.get("trail"):
        home_time = math.ceil((any_home["dist"] if any_home else 99) / speed)
        if any(laser_soon(cell, home_time + 2) for cell in ctx["my_trail"]):
            return return_choice()

    # Ưu tiên cắt đuôi đối thủ nếu ô kế tiếp an toàn.
    cut_options = []
    for direction in legal:
        victim = ctx["enemy_trail"].get(step_index(ctx, here, direction))
        if victim:
            cut_options.append((len(victim.get("trail") or []), direction))
    if cut_options:
        cut_options.sort(reverse=True)
        return cut_options[0][1]

    # Ưu tiên nhặt item khi vẫn có đường quay về đủ an toàn.
    item = item_plan(ctx, here, legal)
    if item:
        return item["dir"]

    if len(me.get("trail") or []) <= 2:
        # Chặn đuôi đối thủ đang lộ nếu có thể tiếp cận nhanh.
        target = None
        for enemy in ctx["others"]:
            if len(enemy.get("trail") or []) >= 5:
                path = bfs(
                    ctx, here, me.get("lastDir"),
                    lambda cell: cell in ctx["enemy_trail"],
                    lambda cell: cell not in ctx["my_trail"] and not occupied_head(ctx, cell)
                    and not enemy_near(ctx, cell), 12,
                )
                if path and path["first_dir"] in legal and math.ceil(path["dist"] / speed) < max(2, len(enemy.get("trail") or []) - 1):
                    if target is None or path["dist"] < target["dist"]:
                        target = path
        if target:
            return target["first_dir"]

    if not me.get("trail"):
        if ctx["grid"][here] != int(me["index"]):
            return return_choice()
        scored = []
        for direction in legal:
            ni = step_index(ctx, here, direction)
            if ctx["grid"][ni] == int(me["index"]):
                continue
            x, y = pos(ctx, ni)
            local = 0.0
            for yy in range(max(0, y - 5), min(ctx["h"] - 1, y + 5) + 1):
                for xx in range(max(0, x - 5), min(ctx["w"] - 1, x + 5) + 1):
                    cell = idx(ctx, xx, yy)
                    owner = ctx["grid"][cell]
                    if owner != int(me["index"]) and not ctx["blocked"][cell] and not laser_soon(cell, 8):
                        local += 1.5 if owner >= 0 else 1.0
            score = local - 8 / max(1, enemy_eta(ctx, [ni]))
            if ni in ctx["enemy_trail"]:
                score += 20
            scored.append((score, direction))
        scored.sort(reverse=True)
        if scored and scored[0][0] > 0:
            return scored[0][1]
        frontier = bfs(
            ctx, here, me.get("lastDir"),
            lambda cell: ctx["grid"][cell] != int(me["index"]),
            lambda cell: not occupied_head(ctx, cell) and cell not in ctx["my_trail"],
        )
        return frontier["first_dir"] if frontier else legal[0]

    enemy_time = enemy_eta(ctx, list(ctx["my_trail"]))
    max_trail = min(int(ctx["rules"].get("maxTrail") or 120) - 5,
                    TRAIL_MAX_WING if int(me.get("wing", 0) or 0) > 0 else TRAIL_MAX_NORMAL)
    if (not any_home or math.ceil(any_home["dist"] / speed) + TRAIL_ENEMY_MARGIN >= enemy_time
            or len(me.get("trail") or []) + any_home["dist"] >= max_trail):
        return return_choice()

    # Chấm điểm mỗi hướng theo diện tích khép vòng / độ dài đường đi.
    best = None
    for direction in legal:
        ni = step_index(ctx, here, direction)
        if ctx["grid"][ni] == int(me["index"]):
            score = area_potential(ctx, []) / max(1, len(me.get("trail") or []))
        else:
            home = bfs_home(ctx, ni, direction, extra_blocked={ni}, safe=True)
            if not home:
                continue
            if any(ctx["grid"][cell] != int(me["index"])
                   and laser_soon(cell, math.ceil(home["dist"] / speed) + AREA_ENEMY_MARGIN)
                   for cell in home["path"]):
                continue
            cells = [ni] + home["path"]
            enemy = enemy_eta(ctx, list(ctx["my_trail"]) + [ni])
            if math.ceil(home["dist"] / speed) + AREA_ENEMY_MARGIN >= enemy:
                continue
            if len(me.get("trail") or []) + 1 + home["dist"] > max_trail:
                continue
            score = area_potential(ctx, cells) / (len(me.get("trail") or []) + 1 + home["dist"])
        # Jitter (nhiễu nhỏ, ổn định) giúp tránh thiên lệch một hướng cố định.
        jitter_seed = (ctx["turn"] * 7919 + int(me["index"]) * 104729 + ni * 17) & 0xFFFFFFFF
        score += (jitter_seed % 997) / 99700.0
        if best is None or score > best["score"]:
            best = {"dir": direction, "score": score}
    return best["dir"] if best else return_choice()


def decide(state, player_id, turn=None, max_turns=None):
    """Trả về hướng đi, hai hướng khi có wing, hoặc None nếu đứng yên."""
    if turn is None:
        turn = int(state.get("turn", 0) or 0)
    if max_turns is None:
        max_turns = int((state.get("config") or {}).get("maxTurns", 600) or 600)
    ctx = make_context(state, player_id, turn, max_turns)
    if ctx is None:
        return None
    me = ctx["me"]
    if int(me.get("stun", 0) or 0) > 0 or int(me.get("freeze", 0) or 0) > 0:
        return None

    first = choose_base_move(ctx)
    if not first or int(me.get("wing", 0) or 0) <= 0:
        return first

    # Wing (tăng tốc bằng cánh): mô phỏng bước đầu rồi chỉ gửi bước hai nếu an toàn.
    here = idx(ctx, int(me["x"]), int(me["y"]))
    nxt = step_index(ctx, here, first)
    if nxt < 0:
        return first
    x, y = pos(ctx, nxt)
    fake = dict(me)
    fake["x"], fake["y"], fake["lastDir"] = x, y, first
    fake["trail"] = [] if ctx["grid"][nxt] == int(me["index"]) else list(me.get("trail") or []) + [[x, y]]
    copied_state = dict(state)
    copied_state["players"] = [fake if p.get("playerId") == player_id else p for p in state.get("players", [])]
    second_ctx = make_context(copied_state, player_id, turn, max_turns)
    second = choose_base_move(second_ctx)
    return [first, second] if second else first


def api_get(base, game, path):
    request = urllib.request.Request(f"{base}/game/{game}{path}", method="GET")
    with urllib.request.urlopen(request, timeout=5) as response:
        return json.loads(response.read().decode("utf-8"))


def api_move(base, game, player, token, direction):
    payload = {"directions": direction} if isinstance(direction, list) else {"direction": direction}
    request = urllib.request.Request(
        f"{base}/game/{game}/player/{player}/move",
        data=json.dumps(payload).encode("utf-8"),
        headers={"Content-Type": "application/json", "x-player-token": token},
        method="POST",
    )
    try:
        with urllib.request.urlopen(request, timeout=5) as response:
            response.read()
    except urllib.error.HTTPError as err:
        detail = err.read().decode("utf-8", errors="replace")
        raise RuntimeError(f"MOVE: {err.code} {detail}") from err


def main():
    api = os.environ.get("API_URL")
    game = os.environ.get("GAME_ID")
    me = os.environ.get("PLAYER_ID")
    token = os.environ.get("PLAYER_TOKEN")
    if not all((api, game, me, token)):
        raise RuntimeError("Thiếu API_URL/GAME_ID/PLAYER_ID/PLAYER_TOKEN")

    print(f"{BOT_LABEL} ({me}) bắt đầu trận {game}", flush=True)
    last_turn = -1
    while True:
        try:
            status = api_get(api, game, "/status")
            if status.get("status") == "finished":
                print("Trận đã kết thúc ở lượt", status.get("currentTurn"), flush=True)
                return
            if status.get("status") == "playing" and status.get("currentTurn") != last_turn:
                last_turn = status["currentTurn"]
                state = api_get(api, game, "/state")
                max_turns = status.get("maxTurns") or (state.get("config") or {}).get("maxTurns") or 600
                move = decide(state, me, int(last_turn) + 1, int(max_turns))
                if move:
                    api_move(api, game, me, token, move)
                    print("Lượt", int(last_turn) + 1, "đi", ", ".join(move) if isinstance(move, list) else move, flush=True)
            time.sleep(min(0.1, max(0.025, (status.get("tickInterval") or 500) / 5000)))
        except Exception as err:
            print(f"Lỗi {BOT_LABEL}: {err}", flush=True)
            time.sleep(0.5)


BOT_LABEL = "ABYSSAL TITAN 1.0 (Python)"

if __name__ == "__main__":
    main()
