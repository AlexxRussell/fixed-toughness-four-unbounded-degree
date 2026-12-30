#!/usr/bin/env python3
"""Standalone clean-room verifier for minimally 4-tough graphs F_m.

Verifies the explicit finite constructions and inequalities for the negative
answer to Hasanvand's Problem 4.2 at fixed toughness t = 4:
  - exact graph H(m) (order 10m, (2m+5)-regular) and automorphism phi,
  - sharp cut S_0 (|S_0| = 8m-1 = 4(2m-1)+3, c = 2m-1) containing U,
  - exact toughness-4 attaining cut S_0 \\ U in J(m) = H(m) - U (order 10m-3),
  - Choice I / Choice II cross-edge deletion witnesses leaving a unique edge e
    in 2m retained vertices (ratio (8m-3)/(2m) < 4),
  - minimum cross degree m - 3 in J(m),
  - exact cut-accounting inequalities for all odd m in [301, 2001],
  - exhaustive small-parameter check of constrained-pair and palette rules.

Dual-mode safe: contains zero bare assert statements, so running with
python3 -B and python3 -B -O produces byte-identical output.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path
from signal import alarm


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def build_h(m: int):
    require(m % 2 == 1 and m >= 5, f"m must be odd >= 5, got {m}")
    n = 10 * m
    adj = [0] * n

    def vid(side: int, pos: int, col: int) -> int:
        return 5 * (side * m + (pos % m)) + (col % 5)

    def join(u: int, v: int) -> None:
        require(u != v, "self-loop detected")
        adj[u] |= 1 << v
        adj[v] |= 1 << u

    for side in range(2):
        for i in range(m):
            for x in range(5):
                for y in range(x + 1, 5):
                    join(vid(side, i, x), vid(side, i, y))
                join(vid(side, i, x), vid(side, i + 1, x))
                shift = 2 if side == 0 else -2
                for step in range(1, m, 2):
                    join(vid(side, i, x), vid(side, i + step, x + shift))
    for i in range(m):
        for j in range(m):
            for x in range(5):
                join(vid(0, i, x), vid(1, j, x))
    return adj, vid


def component_sizes(adj, mask: int) -> list[int]:
    rem = mask
    sizes = []
    while rem:
        lsb = rem & -rem
        rem ^= lsb
        stack = [lsb.bit_length() - 1]
        sz = 1
        while stack:
            u = stack.pop()
            nbrs = adj[u] & rem
            while nbrs:
                b = nbrs & -nbrs
                nbrs ^= b
                rem ^= b
                stack.append(b.bit_length() - 1)
                sz += 1
        sizes.append(sz)
    return sorted(sizes)


def check_local_palette_rules() -> dict:
    # 1. Any 3 colours in Z/5 contain a constrained pair (diff +-2 mod 5).
    triples_ok = 0
    for a in range(5):
        for b in range(a + 1, 5):
            for c in range(b + 1, 5):
                cols = [a, b, c]
                has_c = any((x - y) % 5 in (2, 3) for x in cols for y in cols)
                require(has_c, f"triple {cols} lacks constrained pair")
                triples_ok += 1

    # 2. Single {x, x+1} on A allows only x+2 on left and x+4 on right.
    for x in range(5):
        pal = {x, (x + 1) % 5}
        left_ok = [
            y for y in range(5)
            if y not in pal and (y + 2) % 5 not in pal
        ]
        right_ok = [
            y for y in range(5)
            if y not in pal and (y - 2) % 5 not in pal
        ]
        require(left_ok == [(x + 2) % 5], f"bad left_ok for {x}: {left_ok}")
        require(right_ok == [(x + 4) % 5], f"bad right_ok for {x}: {right_ok}")

        # On B (shift -2 forward): left allows x+4, right allows x+2.
        b_left_ok = [
            y for y in range(5)
            if y not in pal and (y - 2) % 5 not in pal
        ]
        b_right_ok = [
            y for y in range(5)
            if y not in pal and (y + 2) % 5 not in pal
        ]
        require(b_left_ok == [(x + 4) % 5], f"bad b_left_ok for {x}")
        require(b_right_ok == [(x + 2) % 5], f"bad b_right_ok for {x}")

    # 3. Flanked position on B between singles of colour x allows only {x-1, x+1}.
    for x in range(5):
        ok = [
            y for y in range(5)
            if y != x and (x - 2) % 5 != y and (y - 2) % 5 != x
        ]
        require(sorted(ok) == sorted([(x - 1) % 5, (x + 1) % 5]), f"flank {x}")
        require((ok[1] - ok[0]) % 5 in (2, 3), f"flank pair not constrained {ok}")

    # 4. In any 3-element subset C_A of Z/5, a pair {u, v} whose complement w is
    # unconstrained with both u and v is the unique constrained pair in C_A.
    unique_count = 0
    for a in range(5):
        for b in range(a + 1, 5):
            for c in range(b + 1, 5):
                ca = {a, b, c}
                pairs = [(a, b), (a, c), (b, c)]
                good = []
                for u, v in pairs:
                    w = next(t for t in ca if t not in (u, v))
                    if (w - u) % 5 in (1, 4) and (w - v) % 5 in (1, 4):
                        good.append((u, v))
                        require((u - v) % 5 in (2, 3), "exceptional pair not constrained")
                require(len(good) <= 1, f"multiple exceptional pairs in {ca}")
                unique_count += len(good)

    return {
        "triples_checked": triples_ok,
        "exceptional_3set_pairs": unique_count,
    }


def verify_instance(m: int, all_b_positions: bool) -> dict:
    adj, vid = build_h(m)
    n = 10 * m
    full = (1 << n) - 1

    degs = sorted({row.bit_count() for row in adj})
    require(degs == [2 * m + 5], f"expected regular degree {2*m+5}, got {degs}")

    # Verify involution phi(side, i, x) = (1-side, i, -x) is an automorphism.
    perm = [0] * n
    for side in range(2):
        for i in range(m):
            for x in range(5):
                perm[vid(side, i, x)] = vid(1 - side, i, (-x) % 5)
    check_verts = range(n) if m <= 9 else range(0, n, 19)
    for u in check_verts:
        mapped = 0
        rem = adj[u]
        while rem:
            b = rem & -rem
            rem ^= b
            mapped |= 1 << perm[b.bit_length() - 1]
        require(mapped == adj[perm[u]], f"automorphism mismatch at m={m}, u={u}")

    # Sharp cut S_0 and deleted triple U.
    u_mask = (1 << vid(0, 0, 3)) | (1 << vid(0, 1, 3)) | (1 << vid(0, 2, 3))
    keep = [vid(0, 0, 0), vid(0, 0, 2), vid(0, 1, 1), vid(0, 2, 2)]
    for i in range(3, m):
        keep.append(vid(0, i, 0 if i % 2 == 1 else 1))
    for i in range(m):
        keep.append(vid(1, i, 3 if i % 2 == 0 else 4))
    kmask = 0
    for v in keep:
        require((kmask & (1 << v)) == 0, "duplicate vertex in S_0 complement")
        kmask |= 1 << v
    require((kmask & u_mask) == 0, "U not contained in S_0")
    require(kmask.bit_count() == 2 * m + 1, "unexpected retained size for S_0")
    for i in range(m):
        require((kmask & (1 << vid(0, i, 3))) == 0, "colour 3 on A not in S_0")

    csizes = component_sizes(adj, kmask)
    expected_sizes = [1] * (2 * m - 3) + [2, 2]
    require(csizes == expected_sizes, f"unexpected H-S_0 components: {csizes}")
    c0 = len(csizes)
    s0 = n - kmask.bit_count()
    require(c0 == 2 * m - 1 and s0 == 4 * c0 + 3, "S_0 size/component mismatch")

    # Verify J = H - U attains toughness <= 4 at S_0 \ U.
    live = full ^ u_mask
    s0_j = s0 - 3
    require(s0_j == 4 * c0, "S_0 \\ U does not give exact ratio 4")

    # Cross-degree check in J.
    side_a = (1 << (5 * m)) - 1
    side_b = side_a << (5 * m)
    cross_degs = [
        (adj[v] & (side_b if v < 5 * m else side_a) & live).bit_count()
        for v in range(n) if live & (1 << v)
    ]
    require(min(cross_degs) == m - 3 and max(cross_degs) == m, "bad cross degrees")
    cross_edge_count = sum(cross_degs) // 2
    require(cross_edge_count == m * (5 * m - 3), "bad cross edge count")

    # Cross-edge witness check (Choice I / Choice II).
    b_indices = range(m) if all_b_positions else [0]
    choices_used = [0, 0]
    witnesses_checked = 0
    for i in range(m):
        for x in range(5):
            a_v = vid(0, i, x)
            if u_mask & (1 << a_v):
                continue
            for j in b_indices:
                b_v = vid(1, j, x)
                found = False
                use_second = (3 - x) % 5 in (1, 2)
                order = (2, 1) if use_second else (1, 2)
                for choice in order:
                    if choice == 1:
                        ao, ae, bo, be = (x + 1) % 5, (x + 2) % 5, (x - 1) % 5, (x - 2) % 5
                    else:
                        ao, ae, bo, be = (x - 2) % 5, (x - 1) % 5, (x + 2) % 5, (x + 1) % 5
                    rm = (1 << a_v) | (1 << b_v)
                    blocked = False
                    for s in range(1, m):
                        va = vid(0, i + s, ao if s % 2 == 1 else ae)
                        vb = vid(1, j + s, bo if s % 2 == 1 else be)
                        if u_mask & (1 << va):
                            blocked = True
                            break
                        rm |= (1 << va) | (1 << vb)
                    if blocked:
                        continue
                    require(rm.bit_count() == 2 * m, "witness size != 2m")
                    require((adj[a_v] & rm) == (1 << b_v), "extra edge at A endpoint")
                    require((adj[b_v] & rm) == (1 << a_v), "extra edge at B endpoint")
                    rest = rm ^ ((1 << a_v) | (1 << b_v))
                    while rest:
                        b = rest & -rest
                        rest ^= b
                        y = b.bit_length() - 1
                        require((adj[y] & rm) == 0, "extra edge at non-endpoint")
                    require(live.bit_count() - 2 * m == 8 * m - 3, "witness cut size")
                    require(8 * m - 3 < 4 * (2 * m), "witness ratio not < 4")
                    choices_used[choice - 1] += 1
                    found = True
                    break
                require(found, f"no valid witness choice at m={m}, i={i}, x={x}, j={j}")
                witnesses_checked += 1

    # Negative control: in H(m) itself, check exact S_0 ratio > 4.
    require(s0 > 4 * c0, "H(m) sharp cut should exceed 4")

    return {
        "m": m,
        "order_H": n,
        "order_J": live.bit_count(),
        "degree_H": 2 * m + 5,
        "c_S0": c0,
        "size_S0": s0,
        "size_S0_minus_U": s0_j,
        "cross_edges_J": cross_edge_count,
        "min_cross_degree_J": min(cross_degs),
        "max_cross_degree_J": max(cross_degs),
        "all_b_positions_checked": all_b_positions,
        "witnesses_checked": witnesses_checked,
        "choices_used": choices_used,
        "witness_cut": 8 * m - 3,
        "witness_components": 2 * m,
    }


def check_inequalities() -> dict:
    min_1a = 10**9
    min_1b = 10**9
    min_2b_num = 10**9
    for m in range(301, 2002, 2):
        # Case 1a: D >= m - 4*31 > 3
        v1a = m - 124
        require(v1a > 3, f"Case 1a failed at m={m}")
        if v1a < min_1a:
            min_1a = v1a
        # Case 1b: D >= m - u + max(0, 3u - m) - floor(m/2) - 40 >= 3
        for u in range(m + 1):
            v1b = m - u + max(0, 3 * u - m) - (m // 2) - 40
            require(v1b >= 3, f"Case 1b failed at m={m}, u={u}")
            if v1b < min_1b:
                min_1b = v1b
        # Case 2b: 2m/9 - 1 > 2  <=>  2m - 9 > 18
        v2b = 2 * m - 9
        require(v2b > 18, f"Case 2b failed at m={m}")
        if v2b < min_2b_num:
            min_2b_num = v2b
    return {
        "m_range": [301, 2001],
        "odd_m_count": len(range(301, 2002, 2)),
        "min_case_1a": min_1a,
        "min_case_1b": min_1b,
        "min_case_2b_times_9": min_2b_num,
    }


def main() -> int:
    alarm(60)
    palette = check_local_palette_rules()
    instances = [
        verify_instance(5, all_b_positions=True),
        verify_instance(7, all_b_positions=True),
        verify_instance(9, all_b_positions=True),
        verify_instance(301, all_b_positions=False),
        verify_instance(303, all_b_positions=False),
        verify_instance(305, all_b_positions=False),
    ]
    ineqs = check_inequalities()
    alarm(0)
    report = {
        "status": "PASS",
        "palette_rules": palette,
        "instances": instances,
        "inequalities": ineqs,
    }
    out_path = Path(__file__).with_name("report.json")
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
