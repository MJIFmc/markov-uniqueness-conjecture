#!/usr/bin/env python3
"""实验 5：模 p 分布、素因子分布、以及“模 p 可区分性”的可行与不可行。

(A) Markov 数模小素数 p 的分布（看哪些剩余类被结构性排除）。
(B) 固定 a mod p（a ≠ 0），方程 b^2+c^2+a^2 = 3abc 在 F_p 上的解 (b,c) 的个数：
    猜想/预期 = p - (-1/p)（光滑圆锥曲线：射影 p+1 点，减去无穷远点）。
    含义：p 不整除 a 时，模 p 的信息无法把三元组“钉死”（解数 >= 4），
    所以模方法只能用 p | a 的素因子（符号向量）。
(C) 素因子统计：omega(a) 分布、最小素因子分布、素数幂 Markov 数。
(D) 对真实三元组 (a,b,c)：a 的每个素因子 p 处，c/b mod p 是 -1 的平方根；
    统计“符号向量”在各素因子处的取值分布（±ι_p 是否均匀）。

用法： python3 modstats.py --N 10**12 --primes 2 3 5 7 11 13 17 19 23 29 31 37 41 43 47
"""
from __future__ import annotations

import argparse
from collections import Counter

import sympy

from markov_lib import parse_bound, tree_bestfirst


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--N", default="10**12")
    ap.add_argument("--primes", type=int, nargs="*",
                    default=[2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47])
    a = ap.parse_args()
    N = parse_bound(a.N)
    triples = [t for t, _ in tree_bestfirst(N)]
    nums = [t[2] for t in triples]
    print(f"# Markov numbers (as maxima) <= {N}: {len(nums)}")

    # (A)
    print("A residues of Markov numbers mod p: [class:count ...] (missing classes listed)")
    for p in a.primes:
        c = Counter(m % p for m in nums)
        missing = [r for r in range(p) if r not in c]
        print(f"  p={p:>2}: " + " ".join(f"{r}:{c.get(r, 0)}" for r in range(p)) + f" | missing {missing}")

    # (B)
    print("B number of (b,c) in F_p^2 solving b^2+c^2+a^2 = 3abc, for each a != 0 mod p")
    print("  (fixed-a curve is a plane CUBIC, not a conic; 'degenerate' = 3a = +-2 mod p)")
    for p in a.primes:
        if p == 2:
            continue
        mn = 10 ** 9
        mx = -1
        deg = []
        for av in range(1, p):
            cnt = sum(1 for b in range(p) for c in range(p)
                      if (b * b + c * c + av * av - 3 * av * b * c) % p == 0)
            if (3 * av - 2) % p == 0 or (3 * av + 2) % p == 0:
                deg.append((av, cnt))
                continue
            mn = min(mn, cnt)
            mx = max(mx, cnt)
        print(f"  p={p:>2} ({'p≡1' if p % 4 == 1 else 'p≡3'} mod 4): non-degenerate a: min {mn}, max {mx} "
              f"(min == p-1: {mn == p - 1}); degenerate (a, #solutions) {deg}")

    # (C)
    omega = Counter()
    spf = Counter()
    pp = []
    for m in nums:
        if m == 1:
            omega[0] += 1
            continue
        f = sympy.factorint(m)
        omega[len(f)] += 1
        spf[min(f)] += 1
        if len(f) == 1 and (m == 2 or next(iter(f.values())) >= 2):
            pp.append(m)
    print(f"C omega(a) distribution: {dict(sorted(omega.items()))}; "
          f"omega=1 (prime or prime power): {omega[1]}, omega>=2: {sum(v for k, v in omega.items() if k >= 2)}")
    print(f"  prime-power Markov numbers (incl. 2): {pp}")
    print(f"  smallest-prime-factor distribution (top 15): {spf.most_common(15)}")

    # (D) 符号向量
    same = 0
    total = 0
    for x, y, z in triples:
        if z < 2:
            continue
        for p, k in sympy.factorint(z).items():
            if p == 2:
                continue
            q = p ** k
            iota = (y * pow(x, -1, q)) % q
            r = sympy.sqrt_mod(-1, q)
            total += 1
            same += iota == r  # sympy 取“较小”的那个根
    print(f"D sign vectors: over {total} odd prime powers p^k || a, c/b mod p^k equals the canonical root "
          f"{same} times and its negative {total - same} times")


if __name__ == "__main__":
    main()
