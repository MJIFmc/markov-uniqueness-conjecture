#!/usr/bin/env python3
"""实验 1：树枚举 vs 暴力枚举的一致性检查。

用法：
    python3 cross_check.py --M 2000 3000            # 不引用任何引理的暴力枚举（O(M^2)）
    python3 cross_check.py --window 100000 1000000  # 只引用下降不等式的枚举
    python3 cross_check.py --dfs 1000000000         # 堆式 best-first 与 DFS 的交叉检查
输出：每个 M 下两种方法得到的解的个数、是否完全一致、不一致时的差集。
"""
from __future__ import annotations

import argparse
import time

from markov_lib import brute_force, brute_force_window, parse_bound, tree_bestfirst, tree_dfs


def run(M: int, mode: str) -> None:
    t0 = time.time()
    tree = sorted(t for t, _ in tree_bestfirst(M))
    t1 = time.time()
    if mode == "full":
        bf = sorted(brute_force(M))
    elif mode == "window":
        bf = sorted(brute_force_window(M))
    else:  # dfs
        bf = sorted(tree_dfs(M))
    t2 = time.time()
    ok = tree == bf
    print(f"M={M} mode={mode} tree={len(tree)} other={len(bf)} identical={ok} "
          f"tree_time={t1-t0:.3f}s other_time={t2-t1:.3f}s")
    if not ok:
        print("  only_in_tree:", sorted(set(tree) - set(bf))[:10])
        print("  only_in_other:", sorted(set(bf) - set(tree))[:10])
    print(f"  largest triple: {tree[-1]}")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--M", nargs="*", default=[], help="不引用任何引理的 O(M^2) 暴力枚举")
    ap.add_argument("--window", nargs="*", default=[], help="只引用下降不等式的枚举")
    ap.add_argument("--dfs", nargs="*", default=[], help="堆式 best-first 与迭代 DFS 互查")
    a = ap.parse_args()
    for s in a.M:
        run(parse_bound(s), "full")
    for s in a.window:
        run(parse_bound(s), "window")
    for s in a.dfs:
        run(parse_bound(s), "dfs")


if __name__ == "__main__":
    main()
