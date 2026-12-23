#!/usr/bin/env python3
"""实验 6：独立核验 arXiv:2611.01007 使用的“加性缺陷”引理。

对有序 Markov 三元组 a<=b<=c，令 f(t) = arcosh(3t/2) = ln((3t + sqrt(9t^2-4))/2)。
断言 (L)：0 < f(a) + f(b) - f(c) < 2/c^2。

本脚本做三件事：
  (1) 高精度数值：对所有 max<=N 的三元组检验 (L)，并报告 c^2*(f(a)+f(b)-f(c)) 的上下确界；
  (2) 更强的界 (L')：D < 1/(sinh A sinh B sinh C) = 8/(sqrt(9a^2-4)sqrt(9b^2-4)sqrt(9c^2-4))；
  (3) 符号核验：把 3a=2cosh A, 3b=2cosh B, 3c=2cosh C 代入，
      z = 2cosh A cosh B + 2*sqrt(sinh^2 A sinh^2 B - 1) 满足 z^2 - (3a)(3b) z + (3a)^2 + (3b)^2 = 0，
      从而 3c 是“比 2cosh(A+B) 略小”的根 —— 这是 (L) 的来源。

用法： python3 defect.py --N 10**12 [--digits 60]
"""
from __future__ import annotations

import argparse

import mpmath as mp
import sympy as sp

from markov_lib import parse_bound, tree_bestfirst


def f(t):
    return mp.acosh(mp.mpf(3) * t / 2)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--N", default="10**12")
    ap.add_argument("--digits", type=int, default=60)
    a = ap.parse_args()
    mp.mp.dps = a.digits
    N = parse_bound(a.N)

    n = 0
    bad_lo = 0
    bad_hi = 0
    bad_sharp = 0
    lo = mp.inf
    hi = -mp.inf
    hi_at = None
    lo_at = None
    sharp_ratio = -mp.inf
    sharp_at = None
    hi2, hi2_at = -mp.inf, None
    lo2, lo2_at = mp.inf, None
    for (x, y, z), _ in tree_bestfirst(N):
        n += 1
        D = f(x) + f(y) - f(z)
        r = D * z * z
        if D <= 0:
            bad_lo += 1
        if not (D < mp.mpf(2) / (z * z)):
            bad_hi += 1
        # L' 只对“c 是较大根”的三元组成立；(1,1,1) 的 c 是较小根（另一个根是 c=2），单列。
        if (x, y, z) != (1, 1, 1):
            s = mp.sqrt(9 * x * x - 4) * mp.sqrt(9 * y * y - 4) * mp.sqrt(9 * z * z - 4) / 8
            if not (D < 1 / s):
                bad_sharp += 1
            if D * s > sharp_ratio:
                sharp_ratio, sharp_at = D * s, (x, y, z)
            if r > hi2:
                hi2, hi2_at = r, (x, y, z)
            if r < lo2:
                lo2, lo2_at = r, (x, y, z)
        if r < lo:
            lo, lo_at = r, (x, y, z)
        if r > hi:
            hi, hi_at = r, (x, y, z)
    print(f"# triples checked (max <= {N}): {n}, digits={a.digits}")
    print(f"L  lower bound 0 < D          : violations {bad_lo}")
    print(f"L  upper bound D < 2/c^2      : violations {bad_hi}")
    print(f"L' sharp bound D < 1/(sinhA sinhB sinhC) for triples != (1,1,1): violations {bad_sharp}")
    print(f"c^2*D range (all): min {mp.nstr(lo, 12)} at {lo_at}; max {mp.nstr(hi, 12)} at {hi_at}")
    print(f"c^2*D range (!= (1,1,1)): min {mp.nstr(lo2, 12)} at {lo2_at}; max {mp.nstr(hi2, 12)} at {hi2_at}")
    print(f"D*sinhA*sinhB*sinhC max (!= (1,1,1)): {mp.nstr(sharp_ratio, 12)} at {sharp_at} (must be < 1)")
    print(f"(1,1,1) is exceptional: c is the smaller root there (other root c=2), D = f(1) = {mp.nstr(f(1), 12)}")

    # (3) 符号核验
    u, v, w = sp.symbols("u v w", positive=True)
    s2 = (u ** 2 - 1) * (v ** 2 - 1)          # sinh^2 A sinh^2 B
    Z = 2 * u * v + 2 * w                       # z = 2coshA coshB + 2*sqrt(sinh^2A sinh^2B - 1)
    resid = sp.expand(Z ** 2 - (2 * u) * (2 * v) * Z + (2 * u) ** 2 + (2 * v) ** 2)
    resid_sub = sp.expand(resid.subs(w ** 2, s2 - 1))
    print(f"symbolic: z^2-(3a)(3b)z+(3a)^2+(3b)^2 with w^2=sinh^2A sinh^2B-1  ->  {resid_sub}")
    # 2cosh(A+B) - z = 2(sinhA sinhB - w) = 2/(sinhA sinhB + w) > 0
    diff = sp.simplify((2 * u * v + 2 * sp.sqrt(s2)) - Z)
    print(f"symbolic: 2cosh(A+B) - z = {diff}  (positive when sinhA sinhB >= 1)")
    s1 = sp.sqrt(sp.Rational(5)) / 2            # sinh(f(1)) = sqrt(5)/2
    print(f"sinh(f(1)) = sqrt(5)/2 = {float(s1):.6f} > 1, so sinhA sinhB >= 5/4 > 1 for all a,b >= 1")


if __name__ == "__main__":
    main()
