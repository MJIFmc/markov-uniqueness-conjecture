#!/usr/bin/env python3
"""实验 7：与 Vieta 树无关的“判别式扫描”交叉验证。

对给定的候选最大数 a，直接解二次方程
    y^2 - 3xa*y + (x^2 + a^2) = 0,   x = 1 .. X(a),
其中 X(a) = floor((1 + sqrt(1+12a))/6)（由下降不等式 a >= (3x-1)x 得到），
判别式 D = 9x^2a^2 - 4(x^2+a^2) 必须是完全平方数，取小根 y = (3xa - sqrt(D))/2
（另一根 >= 2a > a，不可能不超过 a），再直接代入方程核验。
这样得到的 (x,y) 是所有以 a 为最大数的解，不依赖树结构。

两种模式：
  --maxima N   候选 a 取自树枚举（max<=N）；验证“每个 a 恰有一个 (x,y)”。
  --all M      候选 a 取 1..M 全部整数（完全不看树）；验证“只有 Markov 数出现解，
               且每个恰出现一次”。

用法： python3 independent_check.py --maxima 10**15 [--procs 24]
       python3 independent_check.py --all 1000000
"""
from __future__ import annotations

import argparse
import multiprocessing as mp
import time
from math import isqrt

from markov_lib import max_bound_for_smallest, parse_bound, tree_bestfirst


def scan(a: int):
    X = max_bound_for_smallest(a)
    out = []
    for x in range(1, X + 1):
        s = 3 * x * a
        D = s * s - 4 * (x * x + a * a)
        r = isqrt(D)
        if r * r != D or (s - r) & 1:
            continue
        y = (s - r) // 2
        if x <= y <= a and x * x + y * y + a * a == 3 * x * a * y:
            out.append((x, y))
    return a, out


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--maxima", default=None)
    ap.add_argument("--all", default=None)
    ap.add_argument("--procs", type=int, default=24)
    a = ap.parse_args()
    if a.maxima:
        N = parse_bound(a.maxima)
        cands = [t[2] for t, _ in tree_bestfirst(N)]
        label = f"tree maxima <= {N}"
    else:
        M = parse_bound(a.all)
        cands = list(range(1, M + 1))
        label = f"all integers 1..{M}"
    t0 = time.time()
    found = {}
    with mp.Pool(a.procs) as pool:
        for m, out in pool.imap_unordered(scan, cands, chunksize=max(1, len(cands) // (a.procs * 8))):
            if out:
                found[m] = out
    dt = time.time() - t0
    multi = {m: v for m, v in found.items() if len(v) > 1}
    print(f"candidates: {label} ({len(cands)} values); time {dt:.1f}s; procs {a.procs}")
    print(f"a with a solution: {len(found)}; a with >1 solution (duplicate max): {len(multi)}")
    if multi:
        for m, v in sorted(multi.items())[:10]:
            print(f"COUNTEREXAMPLE max={m} pairs={v}")
    if a.maxima:
        missing = [m for m in cands if m not in found]
        print(f"tree maxima with no solution found by scan: {len(missing)} {missing[:10]}")
        assert not missing and not multi
        print("OK: every tree maximum has exactly one (x,y) by direct discriminant scan")
    else:
        print(f"first 15 a with solutions: {sorted(found)[:15]}")
        print(f"largest a with a solution: {max(found)}; solutions {found[max(found)]}")


if __name__ == "__main__":
    main()
