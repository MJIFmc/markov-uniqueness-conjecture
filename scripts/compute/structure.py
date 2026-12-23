#!/usr/bin/env python3
"""实验 3：结构数据与恒等式/不等式的逐条检验。

用法：
    python3 structure.py --N 10**12 --table 25 --factor 10**15
输出：
  (a) 前若干个 Markov 数与前若干个三元组的结构表
      (x, y, z, y mod x, z mod x, 父最大数 z'=3xy-z, 另一子最大数 3yz-x, 深度)
  (b) 断言 S1..S11 的检验结果（每条给范围与违例数）
"""
from __future__ import annotations

import argparse
import math
from collections import Counter

import sympy

from markov_lib import children, is_markov, parse_bound, tree_bestfirst


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--N", default="10**12")
    ap.add_argument("--table", type=int, default=25)
    ap.add_argument("--factor", default="10**15", help="对这个界以下的 Markov 数做素因子结构检验")
    a = ap.parse_args()
    N = parse_bound(a.N)
    F = parse_bound(a.factor)

    triples = list(tree_bestfirst(N))
    print(f"# triples with max <= {N}: {len(triples)}")
    print("# first Markov numbers (as maxima, increasing):")
    print("  " + ", ".join(str(t[2]) for t, _ in triples[:40]))
    print("# structure table: x y z | y%x z%x | z'=3xy-z | 3yz-x | depth")
    for t, d in triples[: a.table]:
        x, y, z = t
        print(f"  {x:>6} {y:>6} {z:>9} | {y % x:>4} {z % x:>4} | {3*x*y - z:>6} | {3*y*z - x:>9} | {d}")

    n = len(triples)
    maxset = {t[2] for t, _ in triples}

    # S1 方程本身
    bad = [t for t, _ in triples if not is_markov(t)]
    print(f"S1 equation x^2+y^2+z^2=3xyz: checked {n}, violations {len(bad)}")

    # S2 下降：0 < z' <= y，等号仅 (1,1,2)；任务书里的严格不等式在 (1,1,2) 处不成立
    bad_pos = [t for t, _ in triples if not (0 < 3 * t[0] * t[1] - t[2])]
    bad_le = [t for t, _ in triples if not (3 * t[0] * t[1] - t[2] <= t[1])]
    eq = [t for t, _ in triples if 3 * t[0] * t[1] - t[2] == t[1]]
    strict_bad = [t for t, _ in triples if t != (1, 1, 1) and not (3 * t[0] * t[1] - t[2] < t[1])]
    print(f"S2 descent 0 < 3xy-z <= y: checked {n}, violations(>0) {len(bad_pos)}, violations(<=y) {len(bad_le)}, "
          f"equality cases {eq}")
    print(f"S2' strict form '0 < 3xy-z < y for every triple != (1,1,1)': violations {len(strict_bad)}: {strict_bad[:5]}"
          f"  -> 该严格形式在 (1,1,2) 处不成立（3xy-z = 1 = y）")

    # S3 互整除：z | x^2+y^2, y | x^2+z^2, x | y^2+z^2
    b1 = [t for t, _ in triples if (t[0] ** 2 + t[1] ** 2) % t[2]]
    b2 = [t for t, _ in triples if (t[0] ** 2 + t[2] ** 2) % t[1]]
    b3 = [t for t, _ in triples if (t[1] ** 2 + t[2] ** 2) % t[0]]
    print(f"S3 divisibility z|x^2+y^2, y|x^2+z^2, x|y^2+z^2: checked {n}, violations {len(b1)}/{len(b2)}/{len(b3)}")

    # S4 两两互素
    b = [t for t, _ in triples if math.gcd(t[0], t[1]) != 1 or math.gcd(t[1], t[2]) != 1 or math.gcd(t[0], t[2]) != 1]
    print(f"S4 pairwise coprime: checked {n}, violations {len(b)}")

    # S5 子节点：都是解，最大元素严格增大；x<y 时两个子节点不同
    b = []
    bdistinct = []
    for t, _ in triples:
        cs = children(t)
        if not all(is_markov(c) and c[2] > t[2] for c in cs):
            b.append(t)
        if (len(cs) == 2) != (t[0] < t[1]):
            bdistinct.append(t)
    print(f"S5 children are solutions with strictly larger max: checked {n}, violations {len(b)}")
    print(f"S5' two distinct children iff x<y: violations {len(bdistinct)}; "
          f"x=y triples: {[t for t, _ in triples if t[0] == t[1]]}")

    # S6 z*z' = x^2+y^2
    b = [t for t, _ in triples if t[2] * (3 * t[0] * t[1] - t[2]) != t[0] ** 2 + t[1] ** 2]
    print(f"S6 z(3xy-z) = x^2+y^2: checked {n}, violations {len(b)}")

    # S7 父最大数与兄弟最大数都是（已枚举的）Markov 数
    b = [t for t, _ in triples if t != (1, 1, 1) and (3 * t[0] * t[1] - t[2]) not in maxset]
    b2 = [t for t, _ in triples if (3 * t[1] * t[2] - t[0]) <= t[2] or (3 * t[0] * t[2] - t[1]) <= t[2]]
    print(f"S7 parent max 3xy-z is a Markov number: checked {n-1}, violations {len(b)}")
    print(f"S7' child maxima 3yz-x, 3xz-y both > z: checked {n}, violations {len(b2)}")

    # S12 “含某个坐标值 v 的子节点个数”：v 是最大元素时两个子节点都含 v，否则恰有一个
    bad = []
    for t, _ in triples:
        cs = children(t)
        for v in set(t):
            k = sum(1 for c in cs if v in c)
            if not ((v == t[2] and k == len(cs)) or (v != t[2] and k == 1)):
                bad.append((t, v, k))
    print(f"S12 children containing a given coordinate value: 2 (all children) if it is the max, "
          f"exactly 1 otherwise: checked {n}, violations {len(bad)} {bad[:5]}")

    # S8 y mod x, z mod x 的分布（x>=2）
    c1 = sum(1 for t, _ in triples if t[0] >= 2 and (t[2] % t[0] in (1, t[0] - 1)))
    c2 = sum(1 for t, _ in triples if t[0] >= 2 and (t[1] % t[0] in (1, t[0] - 1)))
    nx2 = sum(1 for t, _ in triples if t[0] >= 2)
    print(f"S8 among {nx2} triples with x>=2: z ≡ ±1 (mod x) in {c1}; y ≡ ±1 (mod x) in {c2}  "
          f"(一般并不成立，见表中 y%x, z%x 列)")

    # S9 素因子结构（只对 max <= F）
    sub = [t for t, _ in triples if t[2] <= F]
    omega = Counter()
    bad3 = []
    bad2 = []
    pp = []
    for t in sub:
        m = t[2]
        f = sympy.factorint(m)
        omega[len(f)] += 1
        if any(p != 2 and p % 4 != 1 for p in f):
            bad3.append(m)
        if m % 2 == 0 and m % 4 != 2:
            bad2.append(m)
        if len(f) == 1 and (m == 2 or list(f.values())[0] >= 2):
            pp.append(m)
    print(f"S9 prime structure for {len(sub)} Markov numbers with max <= {F}: "
          f"omega distribution {dict(sorted(omega.items()))}")
    print(f"S9' every odd prime factor ≡ 1 (mod 4): violations {len(bad3)}; "
          f"even => ≡ 2 (mod 4): violations {len(bad2)}")
    print(f"S9'' prime-power Markov numbers (p^k, k>=2, and 2): {pp}")


if __name__ == "__main__":
    main()
