#!/usr/bin/env python3
"""实验 2：唯一性数值验证。

按最大元素递增枚举所有 max<=N 的有序 Markov 三元组，检查每个最大元素只出现一次。

用法：
    python3 uniqueness.py --N 10**15                 # 单个界
    python3 uniqueness.py --N 10**6 10**9 10**12 10**15 10**18 10**20 10**30
输出（每个 N 一行）：三元组个数、不同最大数个数、重复个数、最大 Markov 数、
第二元素是否唯一、耗时、峰值内存。
若发现重复（反例），以 "COUNTEREXAMPLE" 行给出全部三元组。
"""
from __future__ import annotations

import argparse
import resource
import time
from collections import defaultdict

from markov_lib import parse_bound, tree_bestfirst


def check(N: int) -> bool:
    t0 = time.time()
    by_max = defaultdict(list)
    by_mid = defaultdict(list)
    by_depth = defaultdict(list)
    by_mid_depth = defaultdict(list)
    n = 0
    last = None
    for t, d in tree_bestfirst(N):
        n += 1
        last = t
        by_max[t[2]].append(t)
        by_mid[t[1]].append(t)
        by_depth[d].append(t)
        by_mid_depth[(t[1], d)].append(t)
    dups = {m: v for m, v in by_max.items() if len(v) > 1}
    mid_dups = {m: v for m, v in by_mid.items() if len(v) > 1}
    md_dups = {m: v for m, v in by_mid_depth.items() if len(v) > 1}
    dt = time.time() - t0
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss  # KB on Linux
    print(f"N={N} "
          f"triples={n} distinct_max={len(by_max)} duplicate_max={len(dups)} "
          f"largest={last[2]} distinct_middle={len(by_mid)} middle_collision={len(mid_dups)} "
          f"(mid,depth)_collision={len(md_dups)} time={dt:.3f}s peak_rss={rss/1024:.1f}MB")
    for m, v in sorted(dups.items()):
        print(f"COUNTEREXAMPLE max={m} triples={v}")
    if mid_dups:
        k = min(mid_dups)
        print(f"  smallest middle-element collision: middle={k} triples={sorted(mid_dups[k])}")
    if md_dups:
        k = min(md_dups)
        print(f"  smallest (middle,depth) collision: key={k} triples={sorted(md_dups[k])}")
    return not dups


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--N", nargs="+", default=["10**15"])
    a = ap.parse_args()
    ok = True
    for s in a.N:
        ok &= check(parse_bound(s))
    print("ALL_UNIQUE" if ok else "DUPLICATE_FOUND")


if __name__ == "__main__":
    main()
