#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""certify_collision.py — Markov 唯一性猜想：碰撞必要条件的自动检验器（纯标准库）。

用法
----
  python3 certify_collision.py --markov 20000000          # 扫描 max<=2e7 的全部 Markov 数
  python3 certify_collision.py --markov 1e12 --quiet      # 只报告未排除者
  python3 certify_collision.py --z 1441889 2423525        # 指定 z（须为 Markov 数才有意义）
  python3 certify_collision.py --range 1 1000000          # 任意 z（先过 Markov 同余筛）
  python3 certify_collision.py --z 1441889 --baragar      # 额外跑 Baragar 型条件（见下）

对每个 z：
  zt = oddPart2(z)（z 偶时 z/2）。枚举 u^2 ≡ -1 (mod zt) 的全部根，取落在 char root 区间
      ((3-√5)/2, √2-1)·z 内的根（区间用精确整数不等式 (3z-2u)^2 < 5z^2, (u+z)^2 < 2z^2）。
  对每对根 (u1,u2)：R = gcd(zt,|u1-u2|), S = gcd(zt,u1+u2)。
  依次检验
   [C1] mod-48/96 界（已机检引理 MarkovUnicity.theorem1_unitary_collision_bounds）：
        奇 z: min(R,S)^4 >= 27z+82（z%48∈{1,5,17,37} 时 72z+73；{25,41} 时 63z+58）
        偶 z: min(R,S)^4 >= 18z+13（且 z ≡ 2 mod 32）
   [C2] 范数方程 F^4 = X^2 + 3 z r X + r^2 (X,r>=1) 对 F=R 与 F=S（等价于本原解
        U^2 - 3zUW + W^2 = F^4；见 notes/attack-split.md §1）。只搜约化解 X<=r，
        X <= F^2/sqrt(3z+2)。
   [C2']（默认）带符号向量的范数方程：X ≡ -Ω r 或 -(3z-Ω) r (mod F^4)，Ω 为
        x^2-3zx+1 ≡ 0 (mod F^4) 且 Ω ≡ -u1 (mod F) 的根（等价于"理想 𝔞_F^4 主"）；
        --plain-norm 退回 [C2]。
   [C4] 平方条件：λ^2 ε ω^K (X1+ωr1)(X2+ωr2) 是 𝒪 中的平方（等价于 𝔞1^2 𝔞2^2 主）。
   [C3] （--baragar）Baragar 型条件（notes/attack-split.md §2）：存在平方自由 d1,d2 | Δ=9z^2-4，
        使 (d_i/q)=1 对所有 q|Δ, q∤d_i 成立（主属条件），且
        R^2 d1, S^2 d2, d1 d2, d1 d2/gcd(d1,d2)^2 各自是 𝒪=Z[ω] 的范数（|N(c+ωe)|=M 有解）。
        范数搜索有上限，超限时报告 inconclusive。
  输出：EXCLUDED / NOT-EXCLUDED / INCONCLUSIVE 及原因。

依赖条件（务必注意）：
  * [C1] 的常数来自上游 AI 生成、已由 lead 移植并 lake build + #print axioms 核验的
    UnitaryBounds.lean（theorem1_unitary_collision_bounds）。
  * char root 区间界：文献结果 + 数值验证（notes/attack-number-theory.md N2），
    现已由 attack-interval 给出证明（notes/attack-interval.md，未形式化）；
    本脚本把它当过滤器；用 --lo/--hi 可放宽（--lo 0 --hi 0.5 即不过滤）。
  * [C2']、[C4]、[C3] 的理想论推导见 notes/attack-split.md §1.4/§1.5/§2，尚未形式化；
    [C2']、[C4] 已在真实三元组的单轨道情形上数值核验。
"""
from __future__ import annotations

import argparse
import sys
from math import gcd, isqrt

# --------------------------------------------------------------------------
# 1. Markov 树枚举（Vieta 下降保证完备：每个 max<=N 的三元组的父结点 max 更小）
# --------------------------------------------------------------------------

def markov_triples(limit: int):
    seen = {(1, 1, 1)}
    stack = [(1, 1, 1)]
    out = []
    while stack:
        t = stack.pop()
        out.append(t)
        x, y, z = t
        for a, b, c in ((x, z, y), (y, z, x)):
            n = 3 * a * b - c
            if n <= 0:
                continue
            s = tuple(sorted((a, b, n)))
            if s[2] <= limit and s not in seen:
                seen.add(s)
                stack.append(s)
    out.sort()
    return out


def markov_numbers(limit: int):
    """返回 {z: [三元组,...]}（z 为最大元素）。"""
    d = {}
    for t in markov_triples(limit):
        d.setdefault(t[2], []).append(t)
    return d


# --------------------------------------------------------------------------
# 2. 整数分解（Pollard–Brent + Miller–Rabin），纯标准库
# --------------------------------------------------------------------------

_MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in _MR_BASES:
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True  # n < 3.3e24 时确定性；更大时为强伪素数


def _pollard(n: int) -> int:
    if n % 2 == 0:
        return 2
    for c in range(1, 64):
        y, r, q = 2, 1, 1
        g = 1
        x = y
        while g == 1:
            x = y
            for _ in range(r):
                y = (y * y + c) % n
            k = 0
            while k < r and g == 1:
                ys = y
                for _ in range(min(128, r - k)):
                    y = (y * y + c) % n
                    q = q * abs(x - y) % n
                g = gcd(q, n)
                k += 128
            r *= 2
        if g == n:
            g = 1
            while g == 1:
                ys = (ys * ys + c) % n
                g = gcd(abs(x - ys), n)
        if 1 < g < n:
            return g
    raise RuntimeError("pollard failed on %d" % n)


def factor(n: int):
    """返回 {p: e}。"""
    fac = {}
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
              73, 79, 83, 89, 97):
        while n % p == 0:
            fac[p] = fac.get(p, 0) + 1
            n //= p
    stack = [n] if n > 1 else []
    while stack:
        m = stack.pop()
        if m == 1:
            continue
        if is_prime(m):
            fac[m] = fac.get(m, 0) + 1
        else:
            g = _pollard(m)
            stack.append(g)
            stack.append(m // g)
    return dict(sorted(fac.items()))


# --------------------------------------------------------------------------
# 3. u^2 ≡ -1 (mod n) 的全部根（n 的每个素因子须 ≡ 1 mod 4）
# --------------------------------------------------------------------------

def _sqrt_mod_prime(a: int, p: int) -> int:
    """Tonelli–Shanks：a 模 p 的平方根（p 奇素数，a 为二次剩余）。"""
    a %= p
    if a == 0:
        return 0
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, t2 = 0, t
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, b * b % p, t * b * b % p, r * b % p
    return r


def roots_of_minus_one(n: int):
    """返回 (根列表, 素因子分解)。n 须为奇数且每个素因子 ≡ 1 mod 4，否则返回 ([], fac)。"""
    fac = factor(n)
    mods, choices = [], []
    for p, e in fac.items():
        if p == 2 or p % 4 != 1:
            return [], fac
        pe = p ** e
        r = _sqrt_mod_prime(p - 1, p)
        for k in range(1, e):  # Hensel 提升
            mod = p ** k
            val = ((r * r + 1) // mod) % p
            t = (-val * pow(2 * r, -1, p)) % p
            r += t * mod
        r %= pe
        mods.append(pe)
        choices.append((r, (-r) % pe))
    # CRT
    cur_mod, cur_roots = 1, [0]
    for m, ch in zip(mods, choices):
        nxt = []
        for a in cur_roots:
            for c in ch:
                # x ≡ a (mod cur_mod), x ≡ c (mod m)
                inv = pow(cur_mod, -1, m)
                k = ((c - a) % m) * inv % m
                nxt.append(a + cur_mod * k)
        cur_mod *= m
        cur_roots = [x % cur_mod for x in nxt]
    return sorted(cur_roots), fac


# --------------------------------------------------------------------------
# 4. char root 区间与必要条件
# --------------------------------------------------------------------------

def in_interval(u: int, z: int, lo: float, hi: float) -> bool:
    """默认 lo=(3-√5)/2, hi=√2-1，用精确整数比较；其它取值用浮点。"""
    if lo == 0.3819660112501051 and hi == 0.41421356237309515:
        return (3 * z - 2 * u) ** 2 < 5 * z * z and (u + z) ** 2 < 2 * z * z
    return lo * z < u < hi * z


def markov_congruence_ok(z: int) -> bool:
    """Markov 数的同余必要条件：奇 z ≡ 1 mod 4；偶 z ≡ 2 mod 32；3 ∤ z。"""
    if z % 3 == 0 or z < 1:
        return False
    return z % 4 == 1 if z % 2 == 1 else z % 32 == 2


def mod48_bound(z: int):
    """返回 (A, B, 描述)：min(R,S)^4 >= A z + B；z 不在 Markov 剩余类时返回 None。"""
    if z % 2 == 1:
        r = z % 48
        if r in (1, 5, 17, 37):
            return (72, 73, "z%%48=%d" % r)
        if r in (25, 41):
            return (63, 58, "z%%48=%d" % r)
        if r in (13, 29):
            return (27, 82, "z%%48=%d" % r)
        return None
    if z % 96 in (2, 34):
        return (18, 13, "z%%96=%d" % (z % 96))
    return None


def norm_equation(z: int, F: int, cap: int | None = None):
    """F^4 = X^2 + 3 z r X + r^2, X,r >= 1 有解？返回 (X, r) 或 None。

    等价于本原 (U,W) ≠ 0 满足 U^2 - 3zUW + W^2 = F^4（见 notes/attack-split.md §1.3）。
    利用对称性设 X <= r，则 (3z+2) X^2 <= F^4；r = (-3zX + sqrt((9z^2-4)X^2 + 4F^4))/2。
    """
    D = 9 * z * z - 4
    F4 = F ** 4
    xmax = isqrt(F4 // (3 * z + 2))
    while (xmax + 1) ** 2 * (3 * z + 2) <= F4:
        xmax += 1
    while xmax * xmax * (3 * z + 2) > F4:
        xmax -= 1
    if cap is not None and xmax > cap:
        return "cap"
    for X in range(1, xmax + 1):
        T2 = D * X * X + 4 * F4
        T = isqrt(T2)
        if T * T == T2:
            num = T - 3 * z * X
            if num > 0 and num % 2 == 0:
                r = num // 2
                if r >= X:
                    return (X, r)
    return None


def sign_vector(z: int, u1: int, F: int) -> int:
    """Ω mod F^4：对每个 p^e ‖ F，ρ ≡ -u1 (mod p^e) 是 x^2 - 3zx + 1 ≡ 0 (mod p^e) 的根
    （因为 u1^2 ≡ -1 mod p^e 且 3z ≡ 0 mod p^e），Hensel 提升到 mod p^{4e}，再 CRT。

    含义：𝒪 = Z[ω]（ω^2 - 3zω + 1 = 0）中，𝔞_F := ∏_{p^e‖F} 𝔮_p^e（𝔮_p 是满足 ω ≡ -u1 mod 𝔮_p
    的素理想）的四次幂 𝔞_F^4 的生成元 X + ω r 满足 X ≡ -Ω r (mod F^4)；其共轭理想
    ā_F^4 的生成元满足 X ≡ -(3z - Ω) r (mod F^4)（因为 ω̄ = 3z - ω）。
    见 notes/attack-split.md §1.4（定理 NE-sign）。
    """
    fac = factor(F)
    M, x = 1, 0
    for p, e in fac.items():
        pe = p ** e
        m = p ** (4 * e)
        rho = (-u1) % pe
        k = pe
        while k < m:
            t = (-((rho * rho - 3 * z * rho + 1) // k) * pow(2 * rho - 3 * z, -1, p)) % p
            rho += t * k
            k *= p
        rho %= m
        kk = ((rho - x) % m) * pow(M, -1, m) % m
        x += M * kk
        M *= m
    return x % M


def norm_equation_sign(z: int, F: int, u1: int, cap: int | None = None):
    """带符号向量的范数方程（比 norm_equation 严格更强）：
        F^4 = X^2 + 3 z r X + r^2,  X, r >= 1,
        X ≡ -Ω r (mod F^4)  或  X ≡ -(3z - Ω) r (mod F^4),  Ω = sign_vector(z, u1, F).
    等价于"理想 𝔞_F^4 是主理想"（碰撞的必要条件）。返回 (X, r) / None / 'cap'。
    """
    Om = sign_vector(z, u1, F)
    F4 = F ** 4
    invs = [pow(o % F4, -1, F4) for o in (Om, 3 * z - Om)]
    xmax = isqrt(F4 // (3 * z + 2))
    while (xmax + 1) ** 2 * (3 * z + 2) <= F4:
        xmax += 1
    while xmax * xmax * (3 * z + 2) > F4:
        xmax -= 1
    if cap is not None and xmax > cap:
        return "cap"
    for X in range(1, xmax + 1):
        for inv in invs:
            r = (-X * inv) % F4
            if r >= X and X * X + 3 * z * r * X + r * r == F4:
                return (X, r)
    return None


def is_norm(z: int, M: int, cap: int):
    """M = |c^2 + 3zce + e^2| 是否有解（c,e ∈ Z, 不全为 0）。返回 True/False/'cap'。

    约化（notes/attack-split.md §2.2 引理 L）：正范数的约化代表满足 0<=c<=e，
    故 M=e^2 或 (3z+2)c^2 <= M；负范数的约化代表满足 0<c<=e<=3zc/2，
    M = 3zce - c^2 - e^2 >= (3z-2)/2 * c^2。
    注意：本函数检验"是范数"，比应用中需要的"本原非单位生成元"更弱，故作必要条件是安全的。
    对本原非单位元 (c,e)（c,e≠0, gcd(c,e)=1）有 |N| >= (3z-2)/2（引理 L 的推论）。
    """
    if M < 1:
        return False
    t = isqrt(M)
    if t * t == M:  # c = 0, e = sqrt(M)
        return True
    D = 9 * z * z - 4
    # 正范数：M = c^2 + 3zce + e^2, 1<=c<=e  =>  (3z+2) c^2 <= M
    cmax = isqrt(M // (3 * z + 2))
    if cmax > cap:
        return "cap"
    for c in range(1, cmax + 1):
        T2 = D * c * c + 4 * M
        T = isqrt(T2)
        if T * T == T2:
            num = T - 3 * z * c
            if num > 0 and num % 2 == 0:
                e = num // 2
                if e >= c and c * c + 3 * z * c * e + e * e == M:
                    return True
    # 负范数：M = 3zce - c^2 - e^2, c<=e<=3zc/2  =>  (3z-2)/2 c^2 <= M
    cmax = isqrt(2 * M // (3 * z - 2))
    if cmax > cap:
        return "cap"
    for c in range(1, cmax + 1):
        T2 = D * c * c - 4 * M
        if T2 < 0:
            continue
        T = isqrt(T2)
        if T * T == T2:
            num = 3 * z * c - T
            if num > 0 and num % 2 == 0:
                e = num // 2
                if c <= e <= 3 * z * c - e and 3 * z * c * e - c * c - e * e == M:
                    return True
    return False


def _mul_omega(z: int, A: int, B: int):
    """ω(A + ωB) = −B + ω(A + 3zB)"""
    return -B, A + 3 * z * B


def _mul_omega_bar(z: int, A: int, B: int):
    """ω̄(A + ωB) = (3zA − B) − ωA"""
    return 3 * z * A - B, -A


def is_square_in_order(z: int, A: int, B: int) -> bool:
    """A + ωB 是否为 𝒪 = ℤ[ω] 中的平方。

    (x + ωy)² = (x² − y²) + ω(2xy + 3zy²)；令 t = y²，消去 x 得
    (9z² − 4) t² − (4A + 6zB) t + B² = 0，再检查 t 为完全平方且 x 整除。
    """
    D = 9 * z * z - 4
    if D <= 0:
        return False
    c = 4 * A + 6 * z * B
    disc = c * c - 4 * D * B * B
    if disc < 0:
        return False
    s = isqrt(disc)
    if s * s != disc:
        return False
    for num in (c + s, c - s):
        den = 2 * D
        if num % den:
            continue
        t = num // den
        if t < 0:
            continue
        y = isqrt(t)
        if y * y != t:
            continue
        if y == 0:
            if A >= 0 and isqrt(A) ** 2 == A:
                return True
            continue
        numx = B - 3 * z * t
        if numx % (2 * y):
            continue
        x = numx // (2 * y)
        if x * x - t == A and 2 * x * y + 3 * z * t == B:
            return True
    return False


def square_condition(z: int, X1: int, r1: int, X2: int, r2: int) -> bool:
    """[C4] 碰撞 ⟹ ∃ K ∈ ℤ, ε = ±1：λ² ε ω^K (X₁+ωr₁)(X₂+ωr₂) 是 𝒪 中的平方
    （λ = 1 奇 / 2 偶）。即 β₁² = λ² ε ω^K α₁ α₂（notes/attack-split.md §1.5）。

    K 的范围：第一嵌入 q₁² = ω^K α₁,₁ α₂,₁，q₁ = a₁ − b₁/ω ∈ (5/6, z/2]，故
    ω^K ∈ (25/36, z²/4] / (α₁,₁ α₂,₁)，只有 2–3 个整数 K（两端各放宽 1）。
    """
    import math
    lam = 2 if z % 2 == 0 else 1
    A = X1 * X2 - r1 * r2
    B = X1 * r2 + X2 * r1 + 3 * z * r1 * r2
    w = (3 * z + math.sqrt(9 * z * z - 4)) / 2
    val = (X1 + w * r1) * (X2 + w * r2)
    lw = math.log(w)
    K = math.floor(math.log((25 / 36) / val) / lw) - 1
    Kmax = math.ceil(math.log((z * z / 4) / val) / lw) + 1
    while K <= Kmax:
        AK, BK = A, B
        for _ in range(abs(K)):
            AK, BK = _mul_omega(z, AK, BK) if K > 0 else _mul_omega_bar(z, AK, BK)
        f = lam * lam
        if (is_square_in_order(z, f * AK, f * BK) or
                is_square_in_order(z, -f * AK, -f * BK)):
            return True
        K += 1
    return False


def baragar_check(z: int, R: int, S: int, cap: int = 200000):
    """Baragar 型条件（奇 z）。返回 (status, detail)。"""
    if z % 2 == 0:
        return "skip", "偶数情形需换序 R'=Z+αZ（Baragar §3），本脚本未实现"
    Delta = 9 * z * z - 4
    fac = factor(Delta)
    primes = list(fac.keys())
    if any(p % 4 != 1 for p in primes):
        return "fail", "Δ 有素因子 ≠1 mod 4：%s" % fac

    def legendre(a, p):
        a %= p
        if a == 0:
            return 0
        return 1 if pow(a, (p - 1) // 2, p) == 1 else -1

    def principal_genus(d):
        dd = prod(d)
        return all(legendre(dd, q) == 1 for q in primes if q not in d)

    # 平方自由因子 d（素因子集合）
    divs = [frozenset()]
    for q in primes:
        divs += [s | {q} for s in divs]

    def prod(s):
        r = 1
        for q in s:
            r *= q
        return r

    G = [s for s in divs if principal_genus(s)]
    half = (3 * z - 1) // 2  # (3z-2)/2 的上取整
    ok = []
    for s1 in G:
        d1 = prod(s1)
        if R * R * d1 < half:
            continue
        for s2 in G:
            d2 = prod(s2)
            if S * S * d2 < half:
                continue
            if d1 * d2 < half:
                continue
            g = prod(s1 & s2)
            if d1 * d2 < half * g * g:
                continue
            ok.append((d1, d2, g))
    if not ok:
        return "fail", "无 (d1,d2) 通过主属+大小条件"
    inconclusive = False
    for d1, d2, g in ok:
        res = []
        for M in (R * R * d1, S * S * d2, d1 * d2, d1 * d2 // (g * g)):
            v = is_norm(z, M, cap)
            if v == "cap":
                inconclusive = True
            res.append(v)
        if all(v is True for v in res):
            return "pass", "d1=%d d2=%d" % (d1, d2)
    return ("inconclusive" if inconclusive else "fail"), \
        "候选对 %d 个，范数方程未全部可解或超搜索上限" % len(ok)


# --------------------------------------------------------------------------
# 5. 主检验
# --------------------------------------------------------------------------

def certify(z: int, triples=None, lo=0.3819660112501051, hi=0.41421356237309515,
            do_baragar=False, norm_cap=3_000_000, plain=False, verbose=True):
    """返回 dict(status=..., reason=..., pairs=[...])。status ∈ excluded / not-excluded / inconclusive。"""
    out = {"z": z, "pairs": [], "status": "excluded", "reason": ""}
    if not markov_congruence_ok(z):
        out["reason"] = "z 不满足 Markov 数的同余条件（非 Markov 数）"
        return out
    zt = z // 2 if z % 2 == 0 else z
    roots, fac = roots_of_minus_one(zt)
    if not roots:
        out["reason"] = "u^2≡-1 (mod %d) 无解：%s" % (zt, fac)
        return out
    if z % 2 == 0:  # 提升到 mod z：唯一奇代表
        roots = sorted(r if r % 2 == 1 else r + zt for r in roots)
    in_iv = [u for u in roots if in_interval(u, z, lo, hi)]
    if triples is not None and len(triples) >= 2:
        out["status"] = "not-excluded"
        out["reason"] = "!!! 发现两个同最大元素的三元组 %s —— 猜想反例" % (triples,)
        return out
    if len(in_iv) < 2:
        out["reason"] = "区间内根数 %d < 2（根 %s）" % (len(in_iv), in_iv)
        return out
    bnd = mod48_bound(z)
    if bnd is None:
        out["reason"] = "z 不在 mod-48/96 容许剩余类"
        return out
    A, B, cls = bnd
    surv = []
    for i in range(len(in_iv)):
        for j in range(i + 1, len(in_iv)):
            u1, u2 = in_iv[i], in_iv[j]
            R = gcd(zt, abs(u1 - u2))
            S = gcd(zt, u1 + u2)
            rec = {"u": (u1, u2), "R": R, "S": S, "checks": {}}
            out["pairs"].append(rec)
            if R * S != zt or gcd(R, S) != 1 or R <= 1 or S <= 1:
                rec["checks"]["split"] = "fail"
                continue
            m = min(R, S)
            ok1 = m ** 4 >= A * z + B
            rec["checks"]["mod48"] = ok1
            if not ok1:
                continue
            # C2 带符号向量的范数方程（等价于 𝔞^4 主理想）；先查小因子（X 上限 <= sqrt(z/3)）
            fn = norm_equation if plain else norm_equation_sign
            small, big = (R, S) if R <= S else (S, R)
            nsmall = fn(z, small, u1, norm_cap) if not plain else norm_equation(z, small, norm_cap)
            rec["checks"]["norm_min"] = nsmall
            if nsmall is None:
                continue
            nbig = fn(z, big, u1, norm_cap) if not plain else norm_equation(z, big, norm_cap)
            rec["checks"]["norm_max"] = nbig
            if nbig is None:
                continue
            if nsmall == "cap" or nbig == "cap":
                if out["status"] != "not-excluded":
                    out["status"] = "inconclusive"
                    out["reason"] = "范数方程搜索超上限（X 上限 > %s）" % norm_cap
                surv.append(rec)
                continue
            # [C4] 平方条件：λ² ε ω^K α₁ α₂ 须为 𝒪 中的平方（𝔞₁²𝔞₂² 主）
            sq = square_condition(z, nsmall[0], nsmall[1], nbig[0], nbig[1])
            rec["checks"]["square"] = sq
            if not sq:
                continue
            if do_baragar:
                st, det = baragar_check(z, R, S)
                rec["checks"]["baragar"] = (st, det)
                if st == "fail":
                    continue
                if st == "inconclusive":
                    out["status"] = "inconclusive"
                    surv.append(rec)
                    continue
            rec["survives"] = True
            surv.append(rec)
            out["status"] = "not-excluded"
            out["reason"] = "根对 %s 通过全部已检验条件" % ((u1, u2),)
    if verbose:
        print("z=%d  zt=%d  fac=%s  roots_in_interval=%s  [%s: min^4>=%dz+%d]"
              % (z, zt, fac, in_iv, cls, A, B))
        for rec in out["pairs"]:
            print("   u=%s R=%d S=%d  %s" % (rec["u"], rec["R"], rec["S"], rec["checks"]))
        print("   => %s  %s" % (out["status"].upper(), out["reason"]))
    return out


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--markov", type=float, default=None, help="扫描 max<=N 的全部 Markov 数")
    ap.add_argument("--z", type=int, nargs="*", default=None, help="指定 z")
    ap.add_argument("--range", type=int, nargs=2, default=None, metavar=("A", "B"), help="扫描 z∈[A,B]")
    ap.add_argument("--baragar", action="store_true", help="额外检验 Baragar 型条件")
    ap.add_argument("--norm-cap", type=int, default=None, help="范数方程搜索 X 的上限")
    ap.add_argument("--plain-norm", action="store_true",
                    help="用不带符号向量的范数方程（较弱，仅用于对照）")
    ap.add_argument("--lo", type=float, default=0.3819660112501051)
    ap.add_argument("--hi", type=float, default=0.41421356237309515)
    ap.add_argument("--quiet", action="store_true", help="只输出未排除/未决的 z")
    args = ap.parse_args(argv)

    results = []
    if args.markov is not None:
        N = int(args.markov)
        table = markov_numbers(N)
        for z in sorted(table):
            r = certify(z, table[z], args.lo, args.hi, args.baragar, args.norm_cap,
                        args.plain_norm, verbose=not args.quiet)
            results.append(r)
    if args.z:
        for z in args.z:
            r = certify(z, None, args.lo, args.hi, args.baragar, args.norm_cap,
                        args.plain_norm, verbose=not args.quiet)
            results.append(r)
    if args.range:
        a, b = args.range
        for z in range(a, b + 1):
            if not markov_congruence_ok(z):
                continue
            r = certify(z, None, args.lo, args.hi, args.baragar, args.norm_cap,
                        args.plain_norm, verbose=not args.quiet)
            if r["status"] != "excluded":
                results.append(r)
                print("z=%d => %s %s" % (z, r["status"], r["reason"]))
    n = len(results)
    bad = [r for r in results if r["status"] == "not-excluded"]
    inc = [r for r in results if r["status"] == "inconclusive"]
    multi = [r for r in results if len(r["pairs"]) >= 1]
    print("== 汇总: 检验 %d 个 z；区间内出现根对的 %d 个；未排除 %d 个；未决 %d 个"
          % (n, len(multi), len(bad), len(inc)))
    for r in bad + inc:
        print("   z=%d  %s  %s" % (r["z"], r["status"], r["reason"]))
        for rec in r["pairs"]:
            if rec.get("survives") or r["status"] == "inconclusive":
                print("      u=%s R=%d S=%d %s" % (rec["u"], rec["R"], rec["S"], rec["checks"]))
    return 0


if __name__ == "__main__":
    sys.exit(main())
