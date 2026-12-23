#!/usr/bin/env python3
"""实验 8：模 p 筛 —— 用“Markov 树模 p 的像”筛掉伪反例。

思路：整数 Markov 三元组在 Vieta 变换与置换下生成 (1,1,1) 的轨道（Markov 定理）。
因此任何整数解模 p 必落在 (1,1,1) 在 F_p^3 中的 Vieta 轨道 Orb(p) 里。
于是“同最大数的第二个三元组 (a,b',c')”必须对每个素数 p 满足
    (a mod p, b' mod p, c' mod p) ∈ Orb(p)。
本脚本：
  (E1) 对每个素数 p<=P 计算 Orb(p)（无序三元组集合）与坐标集合 Co(p)；
       与 Markov 数模 p 的实际分布对照（哪些剩余类根本不会出现）。
  (E2) 对实验 4 中所有“伪候选” (a,b',c')（已满足符号同余 + 窗口 + 互素，但不满足方程），
       逐个用 p<=P 的 Orb(p) 筛；报告被筛掉的个数、每个伪候选的最小筛掉素数、
       以及筛不掉的幸存者。真实三元组必须全部通过（一致性检查）。

用法： python3 modp_sieve.py --N 10**12 --P 200
"""
from __future__ import annotations

import argparse
import time
from collections import Counter

import sympy

from markov_lib import parse_bound, tree_bestfirst
from pseudo import candidates, classify


def orbit(p: int):
    """(1,1,1) 在 F_p^3 中经 Vieta 变换与置换生成的轨道（用有序三元组代表无序三元组）。"""
    start = (1 % p, 1 % p, 1 % p)
    seen = {start}
    stack = [start]
    while stack:
        x, y, z = stack.pop()
        for t in ((x, y, (3 * x * y - z) % p), (x, (3 * x * z - y) % p, z), ((3 * y * z - x) % p, y, z)):
            t = tuple(sorted(t))
            if t not in seen:
                seen.add(t)
                stack.append(t)
    for x, y, z in seen:
        assert (x * x + y * y + z * z - 3 * x * y * z) % p == 0, (p, x, y, z)
    return seen


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--N", default="10**12")
    ap.add_argument("--P", type=int, default=200)
    ap.add_argument("--relaxed", action="store_true", help="用放宽窗口 W2 代替 W（伪候选更多）")
    a = ap.parse_args()
    N = parse_bound(a.N)
    P = a.P
    primes = list(sympy.primerange(2, P + 1))
    t0 = time.time()
    orbs = {p: orbit(p) for p in primes}
    print(f"# orbits computed for {len(primes)} primes <= {P} in {time.time()-t0:.1f}s")
    triples = [t for t, _ in tree_bestfirst(N)]
    nums = [t[2] for t in triples]
    print("E1 p, |Orb(p)|, coordinate classes attained by the orbit vs by Markov numbers <= N")
    for p in primes[:16]:
        co = sorted({v for t in orbs[p] for v in t})
        obs = sorted({m % p for m in nums})
        miss = [r for r in range(p) if r not in obs]
        print(f"  p={p:>3}: |Orb|={len(orbs[p]):>6}  Co(p) size {len(co):>3}  "
              f"observed classes {len(obs):>3}  never observed among {len(nums)} Markov numbers: {miss}")

    # E2
    true_killed = 0
    n_true = 0
    pseudo = []
    for (x, y, z) in triples:
        if z < 2:
            continue
        _, cand = candidates(z, 3, 2, 1) if a.relaxed else candidates(z, 3, 1, 1)
        true, ps, _ = classify(z, x, y, cand)
        n_true += 1
        for (b, c) in true:
            for p in primes:
                if tuple(sorted((z % p, b % p, c % p))) not in orbs[p]:
                    true_killed += 1
                    break
        for (b, c, same) in ps:
            pseudo.append((z, b, c, same))
    print(f"E2 window: {'relaxed W2' if a.relaxed else 'strict W'}")
    print(f"   true triples: {n_true}; killed by some p<={P} (must be 0): {true_killed}")
    print(f"   pseudo candidates: {len(pseudo)}")
    for bound in (7, 13, 31, 61, 101, 199):
        if bound > P:
            continue
        killed = 0
        for (z, b, c, same) in pseudo:
            for p in primes:
                if p > bound:
                    break
                if tuple(sorted((z % p, b % p, c % p))) not in orbs[p]:
                    killed += 1
                    break
        print(f"   killed by some prime p <= {bound}: {killed}/{len(pseudo)}")
    first = Counter()
    survivors = []
    for (z, b, c, same) in pseudo:
        kp = None
        for p in primes:
            if tuple(sorted((z % p, b % p, c % p))) not in orbs[p]:
                kp = p
                break
        if kp is None:
            survivors.append((z, b, c, same))
        else:
            first[kp] += 1
    print(f"   smallest killing prime distribution: {dict(sorted(first.items()))}")
    print(f"   survivors (not killed by any p <= {P}): {len(survivors)}: {survivors[:20]}")


if __name__ == "__main__":
    main()
