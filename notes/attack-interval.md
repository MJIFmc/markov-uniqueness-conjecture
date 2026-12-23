# notes/attack-interval.md — char root 区间界（task-14, attack-interval）

> 记号：有序 Markov 三元组 `T = (s, m, y)` 指 `0 < s ≤ m ≤ y`、`s²+m²+y² = 3smy`。
> **char root**（沿用 `MarkovUnicity/Basic.lean` 的 `IsCharRoot`）：`0 < 2u < y`、`u² ≡ −1 (mod y)`、
> 且 `s ≡ u·m (mod y)` 或 `m ≡ u·s (mod y)`。记 `α := (3−√5)/2 = 0.3819660112501051…`、
> `β := √2−1 = 0.4142135623730950…`。

## 0. 结论摘要

| 编号 | 断言 | 等级 |
| --- | --- | --- |
| I1 | 对每个有序 Markov 三元组 `(x,y,z)`（`z ≥ 5`），char root `u` 满足 `(3−√5)/2 < u/z < √2−1` | **[定理]**（本文 §2 给出完整初等证明；未做 Lean 形式化） |
| I2 | 界最佳：闭包恰为 `[α, β]`；Fibonacci 分支 `(1,F_{2n−1},F_{2n+1})` 上 `u/z ↓ α`，Pell 分支 `(2,J_n,J_{n+1})`（`J = 5,29,169,985,…`）上 `u/z ↑ β` | [定理]（§2.7） |
| I3 | 出处：E. Bombieri, *Continued fractions and the Markoff tree*, Expo. Math. **25**(3) (2007), 187–213，Appendix B, Lemma B.1（逐字陈述见 §1） | [已核实-原文片段]（ScienceDirect 全文检索片段） |
| I4 | 仓库 Lean（`UnitaryBounds.lean`、`CompanionWidth.lean`、`Basic.lean`、README）里**没有** char root 区间界；`CompanionWidth` 的 "strict half-interval bounds" 是 `companionD/S` 的界，与 `u/z` 无关 | [已验证]（grep，§1） |
| I5 | 证明中每条引理在 `max ≤ 10²¹` 的 439 个有序三元组上数值复核（50 位精度），失败 0 次 | [已验证]（`python3 /tmp/markov-attack-interval/gen.py 1000000000000000000000`，§3） |
| I6 | 碰撞 `(x₁,y₁,z) ≠ (x₂,y₂,z)` ⟹ `R = gcd(z̃,|u₁−u₂|) < (β−α)z = 0.0322476·z`，`S = gcd(z̃,u₁+u₂) ≥ 32`（奇 `z`）/ `≥ 16`（偶 `z`） | [定理]（I1 + N3 的 `R·S = z̃`，§4） |
| I7 | 区间 `(αz, βz)` 内 `−1` 的平方根个数：`z ≤ 10⁹` 的 86 个 Markov 数中 78 个为 1、8 个为 2、无 ≥3；`= 1` 为假 | [已验证]（`roots_in_interval.py 1000000000`）；一般情形「≤ 2」为 [猜想] |
| I8 | `notes/attack-number-theory.md` N1′ 的证明有错（`z′ := 3xy − z ≤ x` 不成立，如 `(1,5,13)`：`z′ = 2 > 1 = x`），但其结论 `y ≤ z/2` 正确（本文 §2.1 另给证明） | [已验证] |

---

## 1. 出处

### 1.1 仓库内检索（[已验证]）

命令：`grep -rn "sqrt\|interval\|3 - \|√5\|√2" /tmp/markov-lead/markov-unicity/`
（`UnitaryBounds.lean`、`CompanionWidth.lean`、`README.md`、`Basic.lean`）。

- 没有任何关于 `u/z`（char root 比例）的区间陈述；仓库里没有 `Real.sqrt`。
- `CompanionWidth.lean:221` 的 “**Theorem 2(1):** Companion identities and strict half-interval bounds”
  是 `0 < 2·companionD < 3z−2`、`0 < 2·companionS < 3z+2`，与 char root 无关。
- `Basic.lean:57` 的 `IsCharRoot` 只含 `0 < 2u < z`（半区间），不含 `(α, β)` 界。

### 1.2 文献（[已核实-原文片段]）

**E. Bombieri, “Continued fractions and the Markoff tree”, *Expositiones Mathematicae* 25 (2007), no. 3, 187–213.**
DOI 10.1016/j.exmath.2006.10.002（DOI 取自引用该文的参考文献条目，未直接核对）；
ScienceDirect PII `S0723086906000417`。
链接：<https://www.sciencedirect.com/science/article/pii/S0723086906000417>
（全文 PDF 抓取返回 403；以下逐字内容来自搜索引擎返回的该 PDF 片段）。

> **Appendix B. The uniqueness problem.** … We present here some additional remarks about the uniqueness problem.
> **Lemma B.1.** Let `(p,q,r) = (1/3) tr(M,N,MN)` be a solution of the Markoff equation and let `r′` be the
> solution `0 < r′ < r` of the congruence `p + q r′ ≡ 0 (mod r)`. Then `(r′)² ≡ −1 (mod r)` and
> `(2−√2) r < r′ < ((√5−1)/2) r`.
> *Proof.* The congruence `(r′)² ≡ −1 (mod r)` is immediate from Theorem 23(d) and the fact that `MN` has
> determinant 1, hence the top-right entry of `MN` is the integer `3r′ − ((r′)²+1)/r`. By Theorem 23(d)
> and (A.4) we see that `r` and `r′` are the denominators of the last and next-to-last convergents of the
> finite continued fraction `[Π] = [2 2 … 1 1]`, associated to t…

> **Corollary B.2.** The multiplicity of the Markoff number `r` does not exceed the number of solutions of
> [x² ≡ −1 (mod r) in that interval].

与本任务命题的对应：`r′ ≡ −p·q⁻¹ (mod r)` 是 `−1` 模 `r` 的两个根之一（由他的矩阵约定 `(M,N)` 决定），
他断言 `r′ ∈ ((2−√2) r, ((√5−1)/2) r) = (1−β, 1−α)·r`，即 `(α, β)·r` 的**镜像区间**。两个根 `r′, r − r′`
一个在镜像区间、另一个在 `(α, β)·r ⊂ (0, r/2)`，故后者就是 char root，**I1 与 Bombieri Lemma B.1 等价**。
（我未能核对 `(p,q)` 的排序约定：对 `(1,2,5)`，若取 `(p,q,r) = (1,2,5)` 则 `r′ ≡ −1·2⁻¹ ≡ 2 (mod 5)`，
`2 ∉ (2.93, 3.09)`，所以他的约定不是任意排序。）
Bombieri 的证明走连分数（`r, r′` 是有限连分数 `[2,2,…,1,1]` 的最后两个渐近分数的分母）；
**本文 §2 的证明是独立的**（Markov 树归纳 + 左射线极限），不依赖连分数。

> 更正：`notes/attack-number-theory.md` §3.1 把该文记为 “J. Number Theory … S0723086906000417”。
> PII 前缀 `S0723-0869` 是 *Expositiones Mathematicae* 的 ISSN，**该文不在 J. Number Theory**。

### 1.3 其他文献

Zhang 2007、Button 1998/2001、Baragar 1996、Aigner 2013、Gaster (arXiv:2107.13499)、Banaian 等：
**未找到出处**（我没有逐篇核对原文，只在检索中没有发现该区间界；Bombieri 2007 是唯一找到的出处）。

---

## 2. 定理与证明

### 2.1 记号与 Markov 树

设 `T = (s, m, y)` 为有序 Markov 三元组。

**(a) Vieta 下降。** `y′ := 3sm − y = (s²+m²)/y > 0`。当 `y ≥ 5` 时 `y′ < m`：
`f(X) = X² − 3smX + s²+m²` 的两根是 `y, y′`，`f(0) > 0`，`f(m) = s² − m²(3s−2) ≤ 0`
（等号仅 `s = m = 1`），故 `0 < y′ ≤ m`；`y ≥ 5` 时 `(s,m) ≠ (1,1)`，故 `y′ < m`。于是
**父节点** `T′ := sort(s, m, y′)` 是最大元为 `m < y` 的有序三元组。
**子节点**：左 `T_a := (s, y, w_a)`，`w_a := 3sy − m`；右 `T_b := (m, y, w_b)`，`w_b := 3my − s`。
两者都是有序三元组且最大元 `> y`（`w_a ≥ 3y − m ≥ 2y > y`；`w_b ≥ m(3y−1) > y`）。
`T` 是 `T′` 的左子节点当且仅当 `s ≤ y′`，右子节点当且仅当 `s > y′`。
每个 `y ≥ 5` 的有序三元组都是 `(1,2,5)` 的后代（对最大元归纳；仓库已形式化 `markov_vieta_descend`）。

**(b) 两个初等界。** `y < 3sm`（即 `y′ > 0`）；`y > 2m`（`y ≥ 5`）：
`y = (3sm + √(9s²m² − 4s² − 4m²))/2`，`s ≥ 2` 时 `3sm ≥ 6m > 4m`；`s = 1` 时
`√(5m²−4) ≥ m`（等号仅 `m = 1`，即 `(1,1,2)`）。

**(c) 有向根。** 三元组两两互素（仓库 `markov_pairwise_coprime`），`s² + m² ≡ 0 (mod y)`，
故 `ρ(T) :=` 满足 `0 < ρ < y`、`s ≡ ρ m (mod y)` 的唯一整数存在（`ρ ≡ s·m⁻¹`），且 `ρ² ≡ −1 (mod y)`。
记 `τ(T) := ρ(T)/y ∈ (0,1)`。

**(d) char root。** `u(T) := min(ρ, y − ρ)`。它满足 `IsCharRoot`：`u² ≡ −1`；若 `u = ρ` 则 `s ≡ u m`，
若 `u = y − ρ ≡ −ρ` 则由 `ρ s ≡ ρ² m ≡ −m` 得 `m ≡ u s`。由仓库的 `markov_charRoot_unique`，它就是 char root。
`y ≥ 5` 时 `τ ≠ 1/2`（`ρ = y/2` 会推出 `y | 4`）。定义

```
ε(T) := +1 (τ < 1/2) 或 −1 (τ > 1/2),      t(T) := min(τ, 1−τ) = u(T)/y.
```

> 条件 `z ≥ 5` 不可去掉：`(1,1,2)` 的 char root 是 `u = 1`，`u/z = 1/2 ∉ (α, β)`；`z ∈ {3,4}` 不是 Markov 数
> （仓库 `markov_not_three`、`markov_not_four`）。所以 `z ≥ 5` 是唯一的例外条件。

### 2.2 引理 1（有向根的下降递推）

> 设 `T = (s,m,y)`，`y ≥ 5`，`y′ = 3sm − y`，父节点 `T′ = sort(s,m,y′)`。则
> `τ(T) = τ(T′) + s/(my)`（若 `s ≤ y′`）；`τ(T) = 1 − τ(T′) + s/(my)`（若 `s > y′`）。

**证明。** 令 `ρ = ρ(T)`，`k := (ρ m − s)/y ∈ ℤ`。`ρ m ≥ m ≥ s` 给出 `k ≥ 0`；`ρ < y` 给出 `k < m`。
模 `m`：`k y ≡ −s`，又 `y ≡ −y′ (mod m)`（`y + y′ = 3sm`），故 `k y′ ≡ s (mod m)`。
设父节点 `T′ = (s′, m′, m)`，`ρ′ = ρ(T′)`，即 `s′ ≡ ρ′ m′ (mod m)`，`0 < ρ′ < m`。

- `s ≤ y′`（`s′ = s, m′ = y′`）：`(k − ρ′) y′ ≡ 0 (mod m)`，`gcd(y′,m) = 1` ⟹ `k ≡ ρ′ (mod m)`，故 `k = ρ′`，
  `ρ = (ρ′ y + s)/m`，即 `τ(T) = τ(T′) + s/(my)`。
- `s > y′`（`s′ = y′, m′ = s`）：`k ρ′ s ≡ s (mod m)` ⟹ `k ρ′ ≡ 1` ⟹ `k ≡ ρ′⁻¹ ≡ −ρ′ (mod m)`
  （`ρ′² ≡ −1`），故 `k = m − ρ′`，`ρ = ((m − ρ′) y + s)/m`，即 `τ(T) = 1 − τ(T′) + s/(my)`。∎

> 这正是 `attack-number-theory.md` N10（父根关系）的精确版本：N10 断言 `k` 是父三元组的 char root，
> 两种情形下都对，但必须分 `s ≤ y′` / `s > y′`（父三元组是 `sort(x,y,z′)`，未必是 `(z′,x,y)`）。

### 2.3 引理 2（子节点处的变换）

把引理 1 用于 `T_a`（其父为 `T`，`y′` 换成 `m ≥ s`）与 `T_b`（其父为 `T`，`y′` 换成 `s < m`）：

```
τ(T_a) = τ(T) + s/(y w_a),          τ(T_b) = 1 − τ(T) + m/(y w_b).                    (2.1)
```

若 `t(T) + δ < 1/2`（`δ = s/(y w_a)` 或 `m/(y w_b)`），则

```
ε(T_a) = ε(T),   t(T_a) = t(T) + ε(T)·s/(y w_a);
ε(T_b) = −ε(T),  t(T_b) = t(T) − ε(T)·m/(y w_b).                                      (2.2)
```

**非交叉条件的验证**（`y ≥ 5`，并假设已知 `t(T) < β < 0.42`）：
`w_a = 3sy − m > 3sy − y/2 ≥ 2.5y`，故 `s/(y w_a) < 1/(5y) ≤ 1/25`；
`w_b = 3my − s ≥ m(3y−1) ≥ 14m`，故 `m/(y w_b) ≤ 1/(14y) ≤ 1/70`。
于是 `t + δ < 0.42 + 0.04 = 0.46 < 1/2`。∎

### 2.4 引理 3（实数量的恒等式）

令 `μ_n := (3n − √(9n²−4))/2 ∈ (0,1)`（`X² − 3nX + 1 = 0` 的小根，`μ_1 = α`），`h(n) := μ_n/n`。定义

```
A(T) := (1/s)(m/y − μ_s),   B(T) := (1/m)(s/y − μ_m),   κ(T) := A(T) + B(T),   L(T) := t(T) + ε(T)·A(T).
```

> **(i)** `A(T) > 0`，`B(T) > 0`。
> **(ii)** `A(T) = A(T_a) + s/(y w_a)`。
> **(iii)** `B(T) = A(T_b) + m/(y w_b)`。
> **(iv)** `L(T_a) = L(T)`；`L(T_b) = L(T) − ε(T)·κ(T)`。
> **(v)** `κ(T) − κ(T_a) = s/(my) + h(y) − h(m)`；`κ(T) − κ(T_b) = m/(sy) + h(s) − h(y)`。
> **(vi)** 闭式：`A(T) = 2s / (y·(y√(9s²−4) + 3sy − 2m))`，
> `κ(T) = A(T) + 2m / (y·(y√(9m²−4) + 3my − 2s))`。

**证明。**
(i) `y/m = (3s + √(9s² − 4 − 4s²/m²))/2 < (3s + √(9s²−4))/2 = 1/μ_s`，故 `m/y > μ_s`。同理
`y/s = (3m + √(9m² − 4 − 4m²/s²))/2 < 1/μ_m`，故 `s/y > μ_m`。
(ii) `A(T) − A(T_a) = (m w_a − y²)/(s y w_a)`，`m w_a − y² = 3smy − m² − y² = s²`。
(iii) `B(T) − A(T_b) = (s w_b − y²)/(m y w_b)`，`s w_b − y² = 3smy − s² − y² = m²`。
(iv) 由 (2.2) 与 (ii)(iii)：`L(T_a) = t + ε s/(y w_a) + ε(A − s/(y w_a)) = L(T)`；
`L(T_b) = t − ε m/(y w_b) − ε(B − m/(y w_b)) = t − εB = L(T) − εκ(T)`。
(v) `κ(T) − κ(T_a) = [A(T) − A(T_a)] + [B(T) − B(T_a)] = s/(y w_a) + s/(my) − μ_m/m − s/(y w_a) + μ_y/y`；
`κ(T) − κ(T_b) = A(T) + m/(y w_b) − B(T_b) = m/(sy) − μ_s/s + m/(y w_b) − m/(y w_b) + μ_y/y`。
(vi) 有理化：`m/y − μ_s = (√(9s²−4) − (3sy − 2m)/y)/2`，而
`9s²y² − 4y² − (3sy − 2m)² = 4(w_a m − y²) = 4s²`。∎

（符号复核由 `sym_check.py` / `sym_check2.py` 完成，见 §3。）

### 2.5 引理 4（`κ` 沿树严格递减）

> `κ(T) > κ(T_a)` 且 `κ(T) > κ(T_b)`。特别地 `κ(T) > A(T_b)`。

**证明。** 记 `R_n := √(9 − 4/n²) = 3 − 2h(n)`。

`κ(T) − κ(T_b) = m/(sy) + h(s) − h(y) > 0`：`h` 严格递减（`h(n) = (3 − √(9−4/n²))/2`），`s ≤ y`。

`κ(T) − κ(T_a) = s/(my) − (h(m) − h(y))`。由
`h(m) − h(y) = (R_y − R_m)/2 = 2(y² − m²)/(m²y²(R_y + R_m))`，得

```
κ(T) − κ(T_a) = 2·(2m² + s² − s·y·μ_m − s·m·μ_y) / (m²y²(R_y + R_m)),               (2.3)
```

（用 `y² − m² = 3smy − 2m² − s²`）。只需证 `s y μ_m + s m μ_y < 2m² + s²`。由 `μ_n = 2/(3n + √(9n²−4))`：

- `√(9m²−4) > 2` 给出 `μ_m < 2/(3m+2)`；`y < 3sm` 给出
  `s y μ_m < 6s²m/(3m + √(9m²−4)) = s²·3m/(3m − μ_m) ≤ s²·(9m²+6m)/(9m²+6m−2) ≤ s² + (2/13)m²`
  （`3m/(3m−μ_m) = 1/(1 − μ_m/(3m))`，`μ_m/(3m) < 2/(3m(3m+2)) ≤ 2/15`）。
- `μ_y < 2/(3y)`，`y > 2m` 给出 `s m μ_y < 2sm/(3y) < s/3 ≤ m/3`。

故 `s y μ_m + s m μ_y < s² + (2/13)m² + m/3 < s² + 2m²`。∎

> 说明：我最初误以为 `n ↦ μ_n/n` 递增（实际严格递减），导致 (v) 的一个「一行证明」有洞；
> 上面的估计是补上的严格论证，且 (2.3) 与估计链在 439 个三元组上数值复核（§3）。

### 2.6 归纳

**断言 (S′)。** 对每个最大元 `y ≥ 5` 的有序三元组 `T`：

```
ε(T) = +1  ⟹  α + κ(T) ≤ L(T) ≤ β   且   t(T) > α;
ε(T) = −1  ⟹  α ≤ L(T) ≤ β − κ(T)   且   t(T) < β.
```

**基例** `T₀ = (1,2,5)`：`ρ = 3`（`1 ≡ 3·2`），`ε = −1`，`t = 2/5`。
`A(T₀) = 2/5 − μ_1`，`L(T₀) = 2/5 − (2/5 − μ_1) = μ_1 = α`；
`κ(T₀) = (2/5 − μ_1) + (1/2)(1/5 − μ_2) = (√5 + 2√2 − 5)/2 = β − α`。
故 `α = L(T₀) = β − κ(T₀)`，且 `2/5 < β`。

**归纳步。** 设 `T` 满足 (S′)。

*左子节点*：`L(T_a) = L(T)`，`ε(T_a) = ε(T)`，`κ(T_a) < κ(T)`。
若 `ε = +1`：`α + κ(T_a) < α + κ(T) ≤ L(T_a) = L(T) ≤ β`，`t(T_a) = t(T) + s/(y w_a) > α`；
若 `ε = −1`：`L(T_a) = L(T) ≤ β − κ(T) < β − κ(T_a)`，`t(T_a) = t(T) − s/(y w_a) < β`。

*右子节点*：`ε(T_b) = −ε(T)`，`L(T_b) = L(T) − ε κ(T)`，`t(T_b) = L(T_b) − ε(T_b) A(T_b)`，
且由 (iii) `κ(T) − A(T_b) = A(T) + m/(y w_b) > 0`。

- `ε = +1`（`ε(T_b) = −1`）：`L(T_b) = L(T) − κ(T) ≥ α`；
  `L(T_b) ≤ β − κ(T) ≤ β − κ(T_b)`（引理 4）；
  `t(T_b) = L(T_b) + A(T_b) = L(T) − (κ(T) − A(T_b)) < L(T) ≤ β`。
- `ε = −1`（`ε(T_b) = +1`）：`L(T_b) = L(T) + κ(T) ≥ α + κ(T) ≥ α + κ(T_b)`；
  `L(T_b) ≤ β − κ(T) + κ(T) = β`；
  `t(T_b) = L(T_b) − A(T_b) = L(T) + (κ(T) − A(T_b)) > α`。

每一步的非交叉条件由 `t(T) ∈ (α, β) ⊂ (0, 0.42)` 与引理 2 的界保证。∎

**定理 I1。** 由 (S′)：`ε = +1` 时 `t = L − A < L ≤ β` 且 `t > α`；`ε = −1` 时 `t = L + A > L ≥ α`
且 `t < β`。故 `α < t(T) = u/y < β`。∎

### 2.7 锐性（I2）

`L` 沿左子节点不变，`κ` 沿树严格递减（引理 4）。设从 `T₀` 到 `T` 的路径上依次在 `T₁,…,T_k` 处右转，
则 `L(T) = α + κ(T₁) − κ(T₂) + … + (−1)^{k+1}κ(T_k)`（对 (iv) 迭代；数值复核见 §3）。
由 `κ(T₀) > κ(T₁) > … > 0` 得 `L(T) ∈ [α, β]`，`L(T) = α` 当且仅当路径上没有右转
（Fibonacci 射线 `(1,F_{2n−1},F_{2n+1})`），`L(T) = β` 当且仅当恰在 `T₀` 处右转一次
（Pell 射线 `(2, J_n, J_{n+1})`，`J = 5, 29, 169, 985, …`，`J_{n+1} = 6J_n − J_{n−1}`，即 Pell 数的奇数下标项）。沿左射线 `A(T_n) = (1/s)(J_n/J_{n+1} − μ_s) → 0`
（`J_{n+1} = 3sJ_n − J_{n−1}`，`J_n/J_{n+1} ↓ μ_s`），而 `t = L − εA`，故两条射线上 `t` 分别单调趋于
`α` 与 `β`。区间不可改进。∎

### 2.8 推论：整条证明只用到什么

初等 Vieta 下降、两两互素、`μ_n` 的显式界与 (ii)–(vi) 的代数恒等式；不依赖连分数、不依赖 Bombieri 的
Theorem 23(d)/(A.4)，也不依赖唯一性猜想。

---

## 3. 数值验证（[已验证]；数值验证不是证明，仅用于复核每条引理）

脚本目录 `/tmp/markov-attack-interval/`：

```
python3 /tmp/markov-attack-interval/gen.py 1000000000            # 86 个三元组
python3 /tmp/markov-attack-interval/gen.py 1000000000000000000000   # 439 个三元组
python3 /tmp/markov-attack-interval/sym_check.py                  # sympy 符号恒等式
python3 /tmp/markov-attack-interval/sym_check2.py                 # sympy 精确代数数实例
python3 /tmp/markov-attack-interval/roots_in_interval.py 1000000000
```

`gen.py` 对每个有序三元组检查（容差 `10⁻³⁵`，`mpmath` 50 位）：引理 1 的递推、(2.1)(2.2)、
`A,B,κ > 0`、`κ = g(s)+g(m) − y/(sm)`、`A(T)−A(T_a) = s/(y w_a)`、`B(T)−A(T_b) = m/(y w_b)`、
`L(T_a) = L(T)`、`L(T_b) = L(T) − εκ(T)`、引理 4 的两个差值公式与符号、`κ` 的闭式 (vi)、
非交叉、路径公式 `L(T) = α + Σ(−1)^j κ(T_j)`、断言 (S′)、引理 4 证明中的估计链、
`y > 2m`、`y < 3sm`、以及主结论 `α < t < β`。

`gen.py 1000000000` 输出：

```
# sorted Markov triples with max <= 1000000000: 86
# failed checks: 0
# failed (S')/K1a-chain checks: 0
# min t = 0.381966011250105154 at (1, 165580141, 433494437)
# max t = 0.414213562373095042 at (2, 38613965, 225058681)
# alpha = 0.381966011250105152   beta = 0.414213562373095049
# distinct max elements: 86
# min distance of t to boundary: 2.37984e-18
```

`gen.py 1000000000000000000000` 输出（439 个三元组，max ≤ 10²¹）：

```
# sorted Markov triples with max <= 1000000000000000000000: 439
# failed checks: 0
# min t = 0.381966011250105152 at (1, 218922995834555169026, 573147844013817084101)
# max t = 0.414213562373095049 at (2, 68480406462161287469, 399133058537705128729)
# min distance of t to boundary: 1.36139e-42
```

`sym_check.py`（符号，无 `μ_y` 的三条恒等式）与 `sym_check2.py`（10 个实例上用精确代数数检查全部恒等式、
基例 `L(T₀) = α`、`κ(T₀) = β − α`、`1/(β−α) = 2/(√5+2√2−5)`）全部 residual = 0
（`sym_check.py` 中含 `μ_y` 的两条因 sympy 多项式约化不支持根式而报错，改在 `sym_check2.py` 用实例核对）。

`roots_in_interval.py 1000000000`：

```
# Markov numbers (max element of a sorted triple) <= 1000000000: 86
# histogram {roots in interval: #z}: {1: 78, 2: 8}
# 2 roots: [(1441889, [562781, 596067]), (2423525, [925943, 940857]), (24157817, [9227465, 9999732]),
#           (38613965, [15628852, 15994428]), (43484701, [16610303, 16839467]), (48928105, [18915767, 20226717]),
#           (78442645, [30015427, 31967122]), (576298801, [234193003, 238710779])]
```

---

## 4. 推论

**[定理]（碰撞时的酉分解，I6）。** 设 `(x₁,y₁,z)`、`(x₂,y₂,z)` 是同一最大元 `z` 的两个不同有序三元组，
char root 为 `u₁ ≠ u₂`（仓库 `markov_triple_unique_of_charRoot`），`z̃ = oddPart2 z`，
`R = gcd(z̃, |u₁−u₂|)`，`S = gcd(z̃, u₁+u₂)`。由 I1：

```
0 < |u₁−u₂| < (β − α)·z = ((√5 + 2√2 − 5)/2)·z = 0.0322475511…·z,
2α z < u₁+u₂ < 2β z = 0.8284271247…·z,
R ≤ |u₁−u₂| < (β−α) z,   S ≤ u₁+u₂ < 2β z,   R·S = z̃ (仓库 N3 / markov_collision_unitary_split).
```

故 `S = z̃/R > z̃/((β−α) z)`：`z` 奇时 `S > 1/(β−α) = 31.0101…`，即 `S ≥ 32`；
`z` 偶时 `z̃ = z/2`，`S > 15.505…`，即 `S ≥ 16`。特别地 (S′) 还给出每个 char root 的**精确射线极限** `L(T)`，
以及 `κ(T) = L(右子) − L(T)`，这是比区间界更细的树上的不变量。

**[定理]（与仓库 mod-48/96 界联立）。** 奇 `z`：`min(R,S)⁴ ≥ 27z+82`（仓库 `theorem1_unitary_collision_bounds`）
且 `R < (β−α)z`。若 `R ≤ S`，则 `(β−α)⁴ z⁴ > 27z + 82`，即 `z ≥ 294`；若 `S < R`，则 `S ≥ 32` 给出
`z ≤ (32⁴ − 82)/27 < 38834`。即碰撞只可能发生在 `z ≥ 294`，且 `S < R` 的情形只可能发生在 `294 ≤ z ≤ 38832`。

**[已验证]/[猜想]（区间内根数，I7）。** 由 I1，重数 `≤ #{x ∈ (αz, βz) : x² ≡ −1 (mod z)}`
（这正是 Bombieri Corollary B.2）。`z ≤ 10⁹` 的 86 个 Markov 数里该数为 1 的有 78 个、为 2 的有 8 个
（上表），**没有 ≥ 3**；`= 1` 已被 `z = 1441889` 否定。因此：

- 区间界本身**不能**推出唯一性（`z = 1441889` 区间内有两个根，但该 `z` 只有一个三元组）。
- 「对所有 Markov 数，区间内根数 ≤ 2」是 [猜想]；「≤ 1」是**假**的。
- 证明「对每个 Markov 数区间内根数 ≤ 1」等价于唯一性猜想（由 I1 与 `markov_triple_unique_of_charRoot`）。

---

## 5. Lean 友好陈述

```lean
/-- char root 的有理界（不含实数）：3819/10000 < u/z < 4143/10000。 -/
theorem markov_charRoot_rational_bounds {x y z u : ℕ} (h : IsMarkovTriple x y z) (hz : 5 ≤ z)
    (hu : IsCharRoot x y z u) :
    3819 * z < 10000 * u ∧ 10000 * u < 4143 * z

/-- char root 区间界（Bombieri 2007, Lemma B.1；本文 §2 给出独立的初等证明）。 -/
theorem markov_charRoot_interval {x y z u : ℕ} (h : IsMarkovTriple x y z) (hz : 5 ≤ z)
    (hu : IsCharRoot x y z u) :
    (3 - Real.sqrt 5) / 2 * (z : ℝ) < (u : ℝ) ∧ (u : ℝ) < (Real.sqrt 2 - 1) * (z : ℝ)
```

（`3819/10000 = 0.3819 < α`，`4143/10000 = 0.4143 > β`；更锐的有理界 `38196/100000 < u/z < 41422/100000`。）

**形式化路线与难度（中等偏高，估计 500–900 行）。**

1. 有向根：`def rhoOriented (s m y : ℕ) : ℕ := (s * m⁻¹) % y`（或用 `∃! ρ, 0 < ρ ∧ ρ < y ∧ y ∣ ρ*m − s ∧ y ∣ ρ^2 + 1`），
   `u = min ρ (y − ρ)`。需 `Nat.ModEq`、`Nat.gcd_eq_gcd_ab`/`Nat.Coprime`；仓库已有 `markov_pairwise_coprime`。
2. 引理 1：`Int.modEq_iff_dvd` + `Nat.Coprime.dvd_of_dvd_mul_left`；仓库已有 `markov_vieta_descend`、`markov_strict_of_ge_five`。
3. 实数量：`noncomputable def muR (n : ℕ) : ℝ := (3 * n - Real.sqrt (9 * n ^ 2 - 4)) / 2`，
   `A, B, kappa, L`（`Real.sqrt`、`field_simp`、`ring`、`Real.sq_sqrt`）。引理 3 的 (ii)–(vi) 是
   「多项式恒等式 + `Real.sq_sqrt`」，可由 `linear_combination` / `nlinarith` 关闭。
4. 引理 4：需要 `μ_n < 2/(3n+2)`、`μ_n < 2/(3n)`、`h` 递减（`Real.sqrt` 单调）；(2.3) 是有理化恒等式。
5. 归纳：对最大元 `z` 用 `Nat.strong_induction_on`（父节点最大元 `y < z`），分 `x ≤ z′` / `x > z′` 两种情形。
6. 非交叉：需要 `z > 2y`（本文 §2.1(b) 的初等证明）与 `β < 42/100`。
7. 最后把实数结论转成 `3819 * z < 10000 * u`（`norm_num` + `linarith`）。

仓库里**已有**可直接复用的：`IsMarkovTriple`、`IsCharRoot`、`markov_pos`、`markov_pairwise_coprime`、
`markov_vieta_descend`、`markov_strict_of_ge_five`、`markov_exists_charRoot`、`markov_charRoot_unique`、
`markov_collision_unitary_split`、`theorem1_unitary_collision_bounds`（mod-48/96 界）。

---

## 6. 失败路线与未解决问题

1. **「`u/z` 沿树单调、被两条极端分支夹住」**：不成立。有向比 `τ` 在左子节点处增加、在右子节点处先反射
   （`τ ↦ 1 − τ`）再增加；`t = min(τ,1−τ)` 在左射线（固定最小元 `s`）上才单调。真正的不变量是
   **左射线极限** `L(T)`（沿左子节点不变）与 `κ(T) = |L(右子) − L(T)|`。
2. **直接不等式（把 `u` 用 `x,y,z` 表出）**：`u = (k y + x)/m` 中的 `k` 是父节点的根，没有只含 `x,y,z`
   的简单闭式；估计 `k` 等价于做同一个递推。
3. **连分数**：`u/z` 的连分数以 `[0;2,…]` 开头，端点是 `[0;2,1,1,…] = α` 与 `[0;2,2,2,…] = β`；
   但我没能把部分商与树的左右转直接对应（这正是 Bombieri 的证明路线：有限连分数 `[2,2,…,1,1]` 的
   最后两个渐近分数的分母）。本笔记的证明绕开了它。
4. **单调性方向弄反**：`n ↦ μ_n/n` 是**递减**而非递增，导致 `κ(T) > κ(T_a)` 的「一行证明」有洞；
   已用 (2.3) + 估计链补上（§2.5）。
5. **区间内根数 = 1**：假（`z = 1441889`）。要由此推进唯一性，需要证明「对 Markov 数区间内根数 ≤ 1」，
   而这与唯一性猜想等价。
6. **未解决**：(a) 「区间内根数 ≤ 2 对所有 Markov 数成立」；(b) `κ(T)` 的算术意义（它是否与
   `R, S` 或范数方程条件产生新的约束）；(c) Bombieri Lemma B.1 的原文页码与完整证明（PDF 抓取 403）。
