#!/usr/bin/env python3
"""实验 4：“同最大数两个三元组”的必要条件 —— 紧度量化与伪反例搜索。

自行推导的必要条件（推导见 notes/computation.md；每条都在本脚本里对真实三元组核验）：
设 (a,b,c) 是解，a 为最大数（b<=c<=a，a>=2）。则
  (N1) b^2 + c^2 ≡ 0 (mod a)，且 gcd(a,b)=gcd(a,c)=1（两两互素）；
  (N2) 下降给出窗口 (3b-1)c <= a < 3bc；
  (N3) 记 a 的奇素因子个数为 w(a)，-1 mod a 恰有 2^w(a) 个平方根 ι，
       (N1)+互素 等价于 c ≡ ι b (mod a) 对某个 ι 成立（“符号向量”）。
若 (a,b,c) 与 (a,b',c') 是同最大数的两个不同三元组，则 (b',c') 必须落在
  W(a) = {(b',c'): 1<=b'<=c', (3b'-1)c' <= a < 3b'c'}
中、满足 gcd(b',a)=1、且对某个 ι 有 c' ≡ ι b' (mod a)。

本脚本对每个 Markov 数 a<=N：
  (A) 枚举 W(a) 中满足符号同余与互素的对 (b',c')，数其中真正满足方程的个数
      （应恰为 1，即真实三元组）与“伪候选”个数；
  (B) 把窗口放宽为 W2(a) = {(b',c'): (3b'-1)c' <= 2a < 6b'c'}（W(a) 的超集），
      看同余条件单独有多紧；
  (C) 链实验：对每个坐标值 x（Markov 数），沿“含 x 的三元组”链取前 K 个节点，
      统计节点对满足各同余条件的比例 —— 这些条件对“共享一个坐标”的真实配置
      是否成立（检验任务书中提到的 y ≡ ±y' (mod x) 之类条件是否真有必要性）。

用法： python3 pseudo.py --N 10**12 --chainN 10**6 --K 8
"""
from __future__ import annotations

import argparse
import math
import time

import numpy as np
from sympy.ntheory.residue_ntheory import sqrt_mod

from markov_lib import max_bound_for_smallest, parse_bound, tree_bestfirst


def candidates(a: int, m3: int, lo: int, hi: int):
    """窗口 {(b,c): 1<=b<=c, (m3*b-1)*c <= lo*a, hi*a < m3*b*c} 中满足
    c ≡ ι b (mod a)（ι 遍历 -1 mod a 的全部平方根）的 (b, c, ι)。

    (m3, lo, hi) = (3, 1, 1) 是真实窗口 W(a)；(3, 2, 1) 是放宽窗口 W2(a) ⊇ W(a)。
    """
    if m3 == 3 and lo == 1:
        B = max_bound_for_smallest(a)          # b(3b-1) <= a
    else:
        B = (1 + math.isqrt(1 + 4 * m3 * lo * a)) // (2 * m3)  # b(m3*b-1) <= lo*a
    roots = sqrt_mod(-1, a, all_roots=True)
    out = []
    if a * B * m3 < 2 ** 62:  # int64 安全
        bb = np.arange(1, B + 1, dtype=np.int64)
        for iota in roots:
            cc = (int(iota) * bb) % a
            m = (cc >= bb) & ((m3 * bb - 1) * cc <= lo * a) & (hi * a < m3 * bb * cc)
            for b, c in zip(bb[m].tolist(), cc[m].tolist()):
                out.append((b, c, int(iota)))
    else:  # 纯 Python 大整数回退
        for iota in roots:
            iota = int(iota)
            for b in range(1, B + 1):
                c = (iota * b) % a
                if c >= b and (m3 * b - 1) * c <= lo * a and hi * a < m3 * b * c:
                    out.append((b, c, iota))
    return roots, out


def classify(a: int, x: int, y: int, cand):
    """把候选分成 (真三元组, 伪候选[互素], 伪候选[不互素])，去重，并标注符号是否与真实三元组相同。

    符号：把三元组写成 (a, b, c) 形式，ι = c * b^{-1} mod a（-1 的平方根）。
    真实三元组的符号 ι_N = y * x^{-1} mod a。
    """
    seen = set()
    true = []
    pseudo = []   # (b, c, same_sign)
    noncop = []
    iota_true = (y * pow(x, -1, a)) % a
    for b, c, iota in cand:
        if (b, c) in seen:
            continue
        seen.add((b, c))
        if a * a + b * b + c * c == 3 * a * b * c:
            true.append((b, c))
        elif math.gcd(b, a) == 1:
            pseudo.append((b, c, iota == iota_true))
        else:
            noncop.append((b, c))
    assert (x, y) in true, (a, x, y, true)
    return true, pseudo, noncop


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--N", default="10**12", help="(A)(B) 的上界")
    ap.add_argument("--chainN", default="10**6", help="(C) 的上界")
    ap.add_argument("--K", type=int, default=8, help="(C) 每条链取的节点数")
    a = ap.parse_args()
    N = parse_bound(a.N)
    CN = parse_bound(a.chainN)
    K = a.K

    triples = [t for t, _ in tree_bestfirst(N)]
    print(f"# (A)(B): Markov numbers a <= {N}: {len(triples)} (a=1 跳过)")
    t0 = time.time()
    rows = []
    tot = dict(strict_true=0, strict_pseudo=0, strict_noncop=0, relax_true=0, relax_pseudo=0, relax_noncop=0)
    max_pseudo = (0, None)
    pseudo_examples = []
    relax_examples = []
    c1_hits = 0
    n_same = n_opp = n_same2 = n_opp2 = 0
    for (x, y, z) in triples:
        if z < 2:
            continue
        roots, cand = candidates(z, 3, 1, 1)
        true, pseudo, noncop = classify(z, x, y, cand)
        _, cand2 = candidates(z, 3, 2, 1)
        true2, pseudo2, noncop2 = classify(z, x, y, cand2)
        tot["strict_true"] += len(true)
        tot["strict_pseudo"] += len(pseudo)
        tot["strict_noncop"] += len(noncop)
        tot["relax_true"] += len(true2)
        tot["relax_pseudo"] += len(pseudo2)
        tot["relax_noncop"] += len(noncop2)
        if len(pseudo) > max_pseudo[0]:
            max_pseudo = (len(pseudo), z)
        for p in pseudo:
            pseudo_examples.append((z, (x, y), p[:2], "same" if p[2] else "opp"))
            if (p[0] - x) % z == 0 or (p[0] + x) % z == 0:
                c1_hits += 1
        n_same += sum(1 for p in pseudo if p[2])
        n_opp += sum(1 for p in pseudo if not p[2])
        n_same2 += sum(1 for p in pseudo2 if p[2])
        n_opp2 += sum(1 for p in pseudo2 if not p[2])
        for p in pseudo2:
            relax_examples.append((z, (x, y), p[:2], "same" if p[2] else "opp"))
        rows.append((z, len(roots), len(pseudo), len(noncop), len(pseudo2), len(noncop2)))
    dt = time.time() - t0
    n_a = len(rows)
    print(f"A strict window W(a) + sign congruence + coprimality, over {n_a} values of a: "
          f"true {tot['strict_true']} (must be {n_a}), pseudo {tot['strict_pseudo']}, "
          f"non-coprime pseudo {tot['strict_noncop']}; max pseudo per a = {max_pseudo[0]} (a={max_pseudo[1]}); "
          f"time {dt:.1f}s")
    print(f"  sign of pseudo candidates: same as true triple {n_same}, opposite {n_opp}")
    print(f"  rows (a, #roots, #pseudo, #noncop, #pseudo_W2, #noncop_W2), first 20: {rows[:20]}")
    print(f"  pseudo-candidate examples (a, true (b,c), pseudo (b',c'), sign): {pseudo_examples[:15]}")
    print(f"  pseudo candidates with b' ≡ ±b (mod a): {c1_hits}/{len(pseudo_examples)} "
          f"(即任务书中的 y≡±y' (mod x) 并非由方程推出)")
    print(f"B relaxed window W2(a): true {tot['relax_true']} (must be {n_a}), pseudo {tot['relax_pseudo']}, "
          f"non-coprime pseudo {tot['relax_noncop']}")
    print(f"  sign of relaxed pseudo candidates: same {n_same2}, opposite {n_opp2}")
    print(f"  relaxed pseudo examples (a, true (b,c), pseudo (b',c'), sign): {relax_examples[:15]}")
    print(f"  max over a of (#pseudo in W2) = {max(r[4] for r in rows)}")

    # (C) 链实验
    tri_c = {t[2]: t for t, _ in tree_bestfirst(CN)}
    names = ("C0 y^2+z^2 ≡ 0 (mod x) [单节点]", "C1 y≡±y' (mod x)", "C2 z≡±z' (mod x)",
             "C3 x | (yz'-y'z)(yz'+y'z)", "C4 x | yz'-y'z 或 x | yz'+y'z",
             "C5 两个节点都满足窗口 (x 为共同最大数)")
    pair_cnt = {k: 0 for k in names}
    x_cnt = {k: 0 for k in names}
    npairs = 0
    nx = 0
    big_pairs = big_cnt = 0
    first_fail_c1 = None
    for m, (x, y, z) in sorted(tri_c.items()):
        if m < 2:
            continue
        chain = [(x, y)]  # (m,x,y)：m 是最大数
        b, c = x, y
        for _ in range(K - 1):
            b, c = c, 3 * m * c - b
            chain.append((b, c))
        nx += 1
        hit = {k: False for k in names}
        for i in range(len(chain)):
            b1, c1_ = chain[i]
            if (b1 * b1 + c1_ * c1_) % m:
                pass
            else:
                hit[names[0]] = True
            for j in range(i + 1, len(chain)):
                b2, c2 = chain[j]
                npairs += 1
                big = m > 10 ** 4
                big_pairs += big
                if (b1 - b2) % m == 0 or (b1 + b2) % m == 0:
                    pair_cnt[names[1]] += 1
                    hit[names[1]] = True
                    big_cnt += big
                elif first_fail_c1 is None:
                    first_fail_c1 = (m, (b1, c1_), (b2, c2))
                if (c1_ - c2) % m == 0 or (c1_ + c2) % m == 0:
                    pair_cnt[names[2]] += 1
                    hit[names[2]] = True
                d1, d2 = b1 * c2 - b2 * c1_, b1 * c2 + b2 * c1_
                if d1 * d2 % m == 0:
                    pair_cnt[names[3]] += 1
                    hit[names[3]] = True
                if d1 % m == 0 or d2 % m == 0:
                    pair_cnt[names[4]] += 1
                    hit[names[4]] = True
                w1 = (3 * b1 - 1) * c1_ <= m < 3 * b1 * c1_
                w2 = (3 * b2 - 1) * c2 <= m < 3 * b2 * c2
                if w1 and w2:
                    pair_cnt[names[5]] += 1
                    hit[names[5]] = True
        for k in names:
            x_cnt[k] += hit[k]
    print(f"# (C) chains: {nx} Markov numbers x <= {CN}, K={K} nodes each, {npairs} node pairs")
    for k in names:
        print(f"  {k}: pairs {pair_cnt[k]}/{npairs}; x with >=1 such pair {x_cnt[k]}/{nx}")
    print(f"  C1 restricted to x > 10^4: pairs {big_cnt}/{big_pairs}")
    print(f"  first chain pair failing C1: {first_fail_c1}")


if __name__ == "__main__":
    main()
