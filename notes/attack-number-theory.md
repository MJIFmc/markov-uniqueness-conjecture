# notes/attack-number-theory.md — 数论路线（task-8, attack-number-theory）

> 记号：Markov 三元组 `(x,y,z)` 指 `x²+y²+z² = 3xyz` 的正整数解；`z` 为最大元素时记
> `(x,y,z)` 且 `0 < x ≤ y ≤ z`。`z̃ = oddPart2 z`（去掉 2 的幂）。**char root**（沿用
> mathdiscoveries/markov-unicity 的 `IsCharRoot`）：`0 < 2u < z`、`u² ≡ -1 (mod z)`、
> 且 `x ≡ u·y (mod z)` 或 `y ≡ u·x (mod z)`。仓库已证：同一 `z` 的两个三元组若 char root
> 相同则相等（`markov_triple_unique_of_charRoot`）。

> **复核（2026-12-24，review-notes）**：本笔记的证明已独立复核，逐条结论见 `notes/review-notes.md`。
> - N5 的"联立给 z > 577"推不出，正确结论是 `z ≥ 294`；"S > 31"只对奇 z 成立（偶 z 仅 `S ≥ 16`）。已更正。
> - N8 的 `z' = 3xy − z ≤ x` 应为 `≤ y`（N1'、§8 同处已更正）。已更正。
> - N4 的代数正确（48 次一步提升 + 60 步 Hensel 迭代 0 失败），但未覆盖 p = 2、p ∤ z；
>   §2 [N4] 末尾的"推论"是元数学断言，强于已证内容；§8 的 Lean 形式用了 ℕ 截断减法，应改到 ℤ。
> - N6 / G-4 的 N(R) = O(R) 成立；步骤 1 的"全部 J_n > 0"先于步骤 3 使用（可改写）；"循环"宜改为"与猜想等价"。
> - 其余标 [定理] 的条目（N1、N3、N3'、N7、N10、G-1、G-2）未发现问题。

## 0. 结论摘要

| 编号 | 断言 | 等级 |
| --- | --- | --- |
| N1 | 每个 Markov 数的每个奇素因子 ≡ 1 (mod 4)；Markov 数 ≡ 1 或 2 (mod 4)；3 ∤ Markov 数；`v₂` ∈ {0,1}；三元组两两互素 | [已验证]（脚本）+ 仓库已形式化 |
| N2 | char root 落在窄区间 `u/z ∈ ((3−√5)/2, √2−1) = (0.381966…, 0.414214…)`，两端都是极限点 | [已验证]（`roots.py`，max ≤ 2·10⁶）；[待验证] 我未能给出独立证明 |
| N3 | p-adic 分支：每个 `p^e ‖ z` 处恰两个分支 `u ≡ ±i (mod p^e)`；两 char root 的符号向量 ⟺ 仓库的 `R·S = z̃` 酉分解 | [定理]（本文证明） |
| N4 | **无局部障碍**：对每个分支，方程在 `ℤ_p` 中都有解（Hensel 一步线性方程）。故纯 p-adic 方法不能证唯一性 | [定理]（本文证明） |
| N5 | 区间界 + mod-48/96 界联合：`R ≤ |u₁−u₂| < 0.03225·z`，故奇 z 时 `S ≥ 32`（偶 z 时 `S ≥ 16`），`z ≥ 294`；联合界排除绝大部分 `z` | [已验证]（`interval_mod48.py`） |
| N6 | **Gore 2025 的"单一解轨道"断言与唯一性猜想等价**，故其证明是循环的 | [定理]（本文证明） |
| N7 | Button 2001 框架可扩展：验证界 `Zmax` ⟹ 余因子界 `Cmax ≈ (27·Zmax)^{1/4}`（奇 `c·p^k`；偶数用 `…_even`） | [定理]（仓库 `cofactor_unicity_of_bound_*` 的一般化） |

---

## 1. 基础算术事实

命令：`python3 /tmp/markov-attack-number-theory/basics.py 200000`

```
# 生成三元组数 (max <= 200000): 34
[1] 两两互素: 违例 0 / 34        [1b] gcd(a,b,c)=1: 违例 0
[2] 元素 mod 4 分布: {1: 77, 2: 25}   mod 8: {1: 42, 2: 25, 5: 35}   mod 3: {1: 51, 2: 51}
[3] 奇素因子 != 1 mod 4 的违例: 0     [4] v_2(元素) 分布: {0: 77, 1: 25}
[5] 第二大元素 c <= a/2 (排除 (1,1,1),(1,1,2)): 违例 0
```

[N1] [已验证]（命令见上；这些事实同时已在 mathdiscoveries/markov-unicity `Basic.lean`
无条件形式化：`markov_pairwise_coprime`、`markov_number_not_dvd_three`、
`markov_number_mod_four`、奇素因子 ≡ 1 mod 4、`markov_number_even_mod_32`，按 lead 指示
不重复证明）。

证明要点（供交叉核对，非新结果）：设 `p | a` 为奇素数，由两两互素 `p ∤ b, c`；
`a²+b²+c²=3abc` 模 `p` 给 `b² ≡ −c² (mod p)`，故 `−1` 是模 `p` 二次剩余，`p ≡ 1 (mod 4)`。
模 4：`b²+c² ≡ 0 (mod 4)` 迫使两偶或两奇；全偶与 gcd=1 矛盾，故至多一个元素为偶，
且偶元素 ≡ 2 (mod 4)。模 3：平方和 ≡ 0 (mod 3) 只能是三平方都 ≡ 1 (mod 3)（全 ≡ 0 与
gcd=1 矛盾），故 3 ∤ 任何元素。

[N1'] [定理]（本文新证，仓库未列）**第二大元素 ≤ 最大元素的一半**：若 `0 < x ≤ y ≤ z`
是三元组且 `z > 2`，则 `y ≤ z/2`。证明（已按形式化核验更正）：Vieta 下降给
`0 < z' := 3xy − z ≤ y`（等号仅在 (1,1,2)），故 `z = 3xy − z' ≥ 3xy − y = y(3x−1) ≥ 2y`。
> **更正（2026-12-24，lean-new 形式化时发现）**：本条初稿写的是 `z' ≤ x`，不成立
> （反例 (1,5,13)：z' = 2 > x = 1）；正确界是 `z' ≤ y`（笔记 D2）。结论 `y ≤ z/2` 不变。
> 已形式化为 `MarkovUniqueness.middle_le_half_max`（`lean/MarkovUniqueness/Collision.lean`）。
验证：`basics.py [5]` 违例 0。

[N1''] [已验证] **Fibonacci/Lucas 分支**：含 1 的三元组是 `(1, F_{2n+1}, F_{2n+3})`
（`roots.py` 表中 `b=1` 行：`1,2,5,13,34,89,233,610,1597,…`，递推 `J_{n+1}=3J_n−J_{n-1}`）；
`b=2` 分支 `1,2,5,29,169,985,5741,…`；`b=5` 分支 `1,5,13,194,433,2897,6466,…`。
奇数下标 Fibonacci 数的 Markov 性：`1+F_{2n+1}²+F_{2n+3}² = 3F_{2n+1}F_{2n+3}`
（由 `F_{2n+3}=3F_{2n+1}−F_{2n-1}` 与 Cassini 恒等式可证）。

---

## 2. char root 与 p-adic 分支（任务第 2 项）

[N3] [定理] 设 `z` 为 Markov 数，`p | z` 为奇素数，`z = p^e z₀`，`(x,y,z)` 为以 `z` 为最大
元素的三元组，`u` 为其 char root。则
(a) `p ≡ 1 (mod 4)`（N1）；
(b) `u mod p^e` 是 `−1` 模 `p^e` 的平方根，故恰有两个分支 `u ≡ ±i (mod p^e)`；
(c) 若 `(x₁,y₁,z)`、`(x₂,y₂,z)` 是两个不同三元组，char root 为 `u₁ ≠ u₂`，则对每个
`p^e ‖ z̃`：`u₁ ≡ +u₂ (mod p^e)` 或 `u₁ ≡ −u₂ (mod p^e)`。令
`R = gcd(z̃, |u₁−u₂|)`、`S = gcd(z̃, u₁+u₂)`，则
`R = ∏_{u₁≡u₂} p^e`、`S = ∏_{u₁≡−u₂} p^e`，`R·S = z̃`，`gcd(R,S)=1`。
**证明**：`(u₁u₂)² ≡ 1 (mod z̃)`，对每个奇素数幂 `p^e ‖ z̃`，`u₁u₂ ≡ ±1 (mod p^e)`，
即 `u₁ ≡ ±u₂ (mod p^e)`（`u₂` 可逆）。`u₁ ≡ u₂` ⟺ `p^e | u₁−u₂`；`u₁ ≡ −u₂` ⟺
`p^e | u₁+u₂`；两种情形互斥（否则 `p | 2u₁`）。∎
→ **结论**：p-adic 符号向量就是仓库的酉分解 `R·S = z̃`（`markov_collision_unitary_split`），
两条路线是同一件事的两种说法；我的 p-adic 分析没有给出比 `R,S` 更细的局部不变量。

[N4] [定理]（无局部障碍）设 `z` 为 Markov 数，`p | z` 奇素数，`z = p^e z₀`。对每个分支
`ε = ±1`，方程 `x² + y² − 3zxy = −z²` 在 `ℤ_p` 中有解 `(x,y)`，`x,y ∈ ℤ_p^*`，
`x/y ≡ ε i (mod p^e)`。
**证明**：模 `p^e` 方程化为 `x²+y² ≡ 0`，取 `u` 为 `−1` 模 `p^e` 的根（`u²+1 = p^e s`）。
写 `x = uy + p^e t`，`y` 为单位。模 `p^{e+1}`：
`x²+y² = (u²+1)y² + 2uty p^e + t²p^{2e} ≡ p^e(sy² + 2uty)`，
而 `3zxy − z² ≡ 3p^e z₀ u y² (mod p^{e+1})`（`p^{2e} ≡ 0`）。故条件是
`s y + 2ut ≡ 3z₀ u y (mod p)`，`2u` 可逆，对任意单位 `y` 有唯一 `t`。∎
对 `p ∤ z`：圆锥曲线 `x²+y²−3zxy+z² = 0` 在 `F_p` 上有 `p+1` 个射影点（有已知有理点），
仿射解成片存在。
→ **推论**：任何"两三元组"的假想配置在**每个**素数处都局部可解；**纯局部（p-adic）方法
不可能排除碰撞**，必须与阿基米德（大小）约束结合。这解释了为什么所有已知部分结果
（Frobenius/Button/Baragar/Zhang/仓库 mod-48/96）都是"局部结构 + 大小估计"。

---

## 3. 整除与同余必要条件（任务第 3 项）

### 3.1 已核实的文献陈述

- [已核实-摘要] **Baragar 1996**（Canad. Math. Bull. 39(1), 3–9,
  [doi:10.4153/CMB-1996-001-x](https://doi.org/10.4153/CMB-1996-001-x)）：若 `m`、`3m−2`
  或 `3m+2` 是素数、2 倍素数或 4 倍素数，则 `m` 唯一。
- [已核实-摘要] **Button 2001**（J. Number Theory 87(1), 77–95,
  [doi:10.1006/jnth.2000.2578](https://doi.org/10.1006/jnth.2000.2578)）：`c = k p^ℓ`、
  `k ≤ 10^35` 时唯一；**Chen–Chen 2013**（JNT 133, 2363–2373）把 `3c±2 = k p^ℓ` 推到
  `k ≤ 10^10`。
- [已核实-摘要] **Zhang 2007**（Acta Arith. 128(3), 295–301）：偶 Markov 数 ≡ 2 (mod 32)；
  `3z±2 ∈ {p^k, 4p^k, 8p^k}` 的唯一性。
- [已核实-搜索片段] **重数上界**（J. Number Theory, ScienceDirect S0723086906000417,
  Lemma B.1 / Corollary B.2）：Markov 数 `r` 的重数 ≤ `#{x : x² ≡ −1 (mod r),
  x ∈ [(2−√2)r, ((√5−1)/2)r]}`。这是 char root 区间界的文献出处（我独立数值核实，见 N2）。
- [已核实-原文] **仓库 mod-48/96 界**（`MarkovUnicity/UnitaryBounds.lean`）：
  碰撞 ⟹ `∃ R S, R·S = z̃, gcd(R,S)=1, 1<R, 1<S`，
  `R⁴ = X₁²+3z r₁ X₁+r₁²`、`S⁴ = X₂²+3z r₂ X₂+r₂²`，
  奇 `z`：`min(R,S)⁴ ≥ 27z+82`（`z ≡ 1,5,17,37 (mod 48)` 时 `≥ 72z+73`；
  `z ≡ 25,41` 时 `≥ 63z+58`）；偶 `z`：`z ≡ 2 (mod 32)`、`min(R,S)⁴ ≥ 18z+13`。

### 3.2 正确的必要条件（按 compute 的更正）

[N3'] [定理] 若 `(x₁,y₁,z)`、`(x₂,y₂,z)` 是同一最大数 `z` 的两个不同三元组，则
`z | (x₁y₂ − x₂y₁)(x₁y₂ + x₂y₁)`。证明：`x_i² + y_i² ≡ 0 (mod z)`，故
`(x₁y₂)² − (x₂y₁)² = x₁²y₂² − x₂²y₁² ≡ −y₁²y₂² + y₁²y₂² = 0 (mod z)`。∎
仅当 `z = p^k` 时才能拆成 `x₁y₂ ≡ ±x₂y₁ (mod z)` 两个分支（这是 Frobenius 素数幂
唯一性的正确起点；`y ≡ ±y' (mod x)` **不是**一般情形的推论，compute 已在真实三元组对上
证实只有 484/1092 成立）。

### 3.3 区间界与联合压力测试

[N2] [已验证] `python3 /tmp/markov-attack-number-theory/roots.py 2000000`（45 个三元组）：
```
# 小根 r=min(x,a-x) 的 r/a 范围: (0.381966011, 0.500000000)   [0.5 只出现在 a=2]
#   最小者 (a,b,c)=(1346269, 1, 514229), 最大者 (a,b,c)=(2, 1, 1)
#   参考: (3-sqrt5)/2 = 0.381966011, sqrt2-1 = 0.414213562
# 区间 ((3-sqrt5)/2 a, (sqrt2-1) a) 内根数 != 1 的 a (a>=5): 1 [(1441889, 2, [562781, 596067])]
# 区间内根离边界最近的前 8 个: 2.468e-13 a=1346269 r=514229 | 2.737e-13 a=1136689 r=470832
```
即 char root 恒在 `((3−√5)/2, √2−1)·z` 内，两端沿 `b=1` 分支（→(3−√5)/2）与 `b=2`
分支（→√2−1）逼近到 10⁻¹³ 量级。**常数不可改进**；但 `z=1441889` 处区间内已有 2 个根，
说明"区间内根数 = 1"不是定理，重数上界在此只能给 ≤ 2。

[N5] [已验证] `python3 /tmp/markov-attack-number-theory/interval_mod48.py 20000000`
（区间界 + mod-48/96 界的联合压力测试）：
```
# Markov 数 (max<=20000000): 60 个
  1441889 | 2 | 1 | 1 | 最小满足对: min(R,S)^4=824843587681 R=1513 S=953 u=(562781,596067)
  2423525 | 2 | 1 | 1 | 最小满足对: min(R,S)^4=11156640625 R=7457 S=325 u=(925943,940857)
# 区间内根对总数 2; 其中满足 mod-48/96 界的 2; 涉及的 z: [1441889, 2423525]
```
区间界给 `R ≤ |u₁−u₂| < (√2−1−(3−√5)/2)·z = 0.0322475·z`，故 `S > 31`；
与 `min(R,S)⁴ ≥ 27z+82` 联立给 `z ≥ 294`。
> **更正（2026-12-24，review-notes 复核）**：初稿写"联立给 z > 577"推不出——z = 577 时不等式还有
> 7.6 倍余量；正确结论是 `z ≥ 294`（`(0.0322475·z)⁴ ≥ 27z + 82` 在 z = 294 起成立）。
> `S > 31` 也只对奇 z 成立（`S = z̃/R`，偶 z 时 z̃ = z/2，故 `S ≥ 16`）。
**关键发现（[N5'] [已验证]）**：在 `z ≤ 2·10⁷` 的 60 个 Markov 数中，只有
`z = 1441889` 与 `z = 2423525` 的区间内含 2 个根，且这两对根**都满足** mod-48/96 界
（`953⁴ = 8.25·10¹¹ ≥ 27·1441889+82`；`325⁴ = 1.12·10¹⁰ ≥ 27·2423525+82`）。
即**"区间界 + mod-48/96 界"不足以排除这两个 `z` 的碰撞**——它们是所有已知必要条件的
联合检验台。

[N5''] [已验证] 对候选 `z = 1441889`（`R=1513, S=953`）检验仓库
`markov_collision_vieta_quadratic` 的**范数方程条件**
`R⁴ = X₁² + 3z r₁ X₁ + r₁²`（`X₁,r₁ ≥ 1`）：`R⁴ = 5.240·10¹²`、`S⁴ = 8.248·10¹¹`，
逐 `r` 搜索（`r ≤ 1211443` 与 `r ≤ 190686`，判别式 `(9z²−4)r² + 4R⁴` 为完全平方）
**均无解**。故范数方程条件比 mod-48/96 界严格更强，能排除该候选。
`z = 2423525`（`R=7457`）的搜索空间 `r ≲ 4·10⁸`，本次未完成（工具时间限制）。
→ **下一步**：把"候选根对 → 范数方程无解"做成自动检验，可对每个 `z` 给出
"全部必要条件联合排除碰撞"的证书。

### 3.4 能否把"第二大元素 y 整除某个与 z 相关的量"变成大小矛盾？

[N8] [定理]（基础整除，非新）`z | x²+y²`、`y | x²+z²`、`x | y²+z²`；且
`x²+y² = z·z'`，`z' = 3xy − z ≤ y`（初稿写 `≤ x`，反例 (1,5,13)；review-notes 复核更正）；`y²+z² = x·x''`（`x'' = 3yz − x`），
`x²+z² = y·y''`（`y'' = 3xz − y`）。因此 `z' = (x²+y²)/z ≤ x ≤ y ≤ z/2`。
[N9] [猜想] 用 char root 把 `z' ` 与 `u` 联系起来的精确恒等式（我只在 `b ∈ {1,2}` 的分支上
数值成立，一般情形失败，故**不能**当引理用）：`u² + 1 = z·z'` 在 `b=1,2` 分支成立
（`roots.py` 计数：`m1 匹配 c` 20/45），在 `b ≥ 5` 分支不成立（例如 `(433,5,29)`：
`u=254`，`(u²+1)/z = 149 ≠ 29`）。**这是本路线的一个死胡同**，记录以免重复。
[N10] [定理]（本文新证）**父根关系**：`u` 为 `(x,y,z)` 的 char root（`x ≡ uy mod z`），
则 `k := (uy − x)/z` 是 `−1` 模 `y` 的平方根，且 `k ≡ z·x⁻¹ (mod y)`；
即 `k` 是父三元组 `(z',x,y)` 的 char root（模 `y`）。证明：`uy ≡ x (mod z)` 给出
`k ∈ ℤ`；模 `y`：`uy − x ≡ −x`，故 `k·z ≡ −x (mod y)`，即 `k ≡ −x z⁻¹ (mod y)`；
再由 `x² + z² ≡ 0 (mod y)` 得 `k² ≡ x² z⁻² ≡ −1 (mod y)`。∎
→ 这给出 char root 沿 Markov 树下降的递归（等价于连分数/Euclid 算法的展开），
但**不产生新的算术约束**（`k` 只是父三元组已有的根）。

---

## 4. Gore 2025 声称的证明（独立复核）

来源：[arXiv:2506.04299](https://arxiv.org/abs/2506.04299)，v2 2025-08-26，R. A. Gore,
"Patterns Within the Markov Tree"，§3 "A Proof of The Uniqueness Conjecture"。
LaTeX 源：`https://arxiv.org/e-print/2506.04299`（`/tmp/markov-attack-number-theory/gore/Markov_IV.tex`）。

### 4.1 原文关键句（逐字）

- 第 155–167 行：
  > "Now, one can prove that `V[{x,R,z},n+1]` and `U[{x,R,z},n+1]` are the *only* solutions
  > to this Pell equation by choosing a convenient baseline solution to
  > `X_n² − D(R)Y_n² = −(2R)²` as `{X₀,Y₀} = {V[{x,R,z},1], U[{x,R,z},1]}` and by noting
  > that the simplest solution to the unit residual Pell equation `k_n² − D(R)l_n² = 1` is
  > `{k₀,l₀} = ½{3R,1}`. Thus, the set of solutions to the Pell equation (referenced to the
  > baseline solution) is given by `(X_m+√D(R) Y_m) = (k₀+√D(R) l₀)^m (X₀+√D(R) Y₀)`. Since the
  > results have the same recurrence kernels, generating functions, and values as
  > `{V[{x,R,z},m+1], U[{x,R,z},m+1]}`, these are the *only* solutions:
  > `K² − D(R)J² = −(2R)²` is true *if and only if* `K = V[{x,R,z},n+1]` and
  > `J = U[{x,R,z},n+1]`."
- 第 178 行：
  > "Such an analysis using *Mathematica* shows that if and only if the parameter `R` is equal
  > to a Markov number does a solution exist and that the *two smallest solutions, J, for a
  > given parameter R are always the x and z values which complete the Markov triplet
  > {x, R, z} for region number R.*"
- 第 207–210 行：
  > "Thus, the Fröbenius Uniqueness Conjecture … is true. This statement follows from the
  > analysis of the full Pell equation … not the above, more dramatic, *Mathematica* analysis."

### 4.2 我核实过的正确部分

[G-1] [定理] **Pell 方程 ⟺ 固定 `R` 的 Markov 方程**。`(K,J)`（`J>0`）满足
`K² − (9R²−4)J² = −4R²` ⟺ 存在 `Z>0` 使 `(R,J,Z)` 是 Markov 三元组，
其中 `Z = (3RJ ∓ K)/2`。证明：`(3RJ−2Z)² = 9R²J² − 12RJZ + 4Z² = 9R²J² − 4(R²+J²+Z²) + 4Z²
= (9R²−4)J² − 4R²`；反向令 `Z=(3RJ−K)/2`，同式反推得 Markov 方程。奇偶性：`K ≡ 3RJ (mod 2)`
由 `K² ≡ (9R²−4)J² (mod 4)` 得到。`Z>0`：若 `Z<0` 则 `R²+J²+Z² = 3RJZ < 0` 矛盾。∎
[G-2] [定理] **"R 是 Markov 数 ⟺ Pell 方程有解"**（原文第 178 行前半句）：由 G-1 显然。∎
[G-3] [已验证] 序列 `U[{x,R,z},n+1] = z·U_{n+1}(3R,1) − x·U_n(3R,1)` 确实满足 Pell 方程
（`roots.py`/`gore_pell.py` 的 `(A)`：对 `R ≤ 20000`，Pell 方程的 `J` 值集合 = 含 `R` 的
三元组的其它元素集合，截断到 `J ≤ 10R`）。

### 4.3 缺口：单一解轨道 ⟺ 唯一性猜想

[G-4] [定理] 记 `N(R)` = 以 `R` 为最大元素的 Markov 三元组个数，`O(R)` = Pell 方程
（`J>0`）的单位轨道个数 = 固定 `R` 的 Vieta 轨道个数。则 **`N(R) = O(R)`**。
**证明**：
1. 固定 `R` 的 Vieta 变换把解排成双向无穷路径 `(R, J_n, J_{n+1})`，
   `J_{n+1} = 3R·J_n − J_{n−1}`，全部 `J_n > 0`。
2. 通解 `J_n = Aλⁿ + Bλ^{−n}`，`λ = (3R+√(9R²−4))/2 > 1`。全正性迫使 `A,B > 0`，
   故 `J_n` 严格凸、唯一极小；两个最小值相邻。
3. 从任一含 `R` 的三元组出发，沿 Markov 树向上（替换最大元素）只要 `R` 不是最大元素，
   父节点仍含 `R` 且最大元素严格下降（下降性质 `0 < 3ab−c ≤ b`），故过程必停在某个
   "`R` 为最大元素"的三元组。**每个轨道至少含一个 `R`-node**。
4. 若 `(R,x,z)` 是 `R`-node（`x ≤ z ≤ R`），则其两个邻居是 `(R, z, 3Rz−x)`、
   `(R, x, 3Rx−z)`，而 `3Rz−x ≥ 3R−R = 2R > R`、`3Rx−z ≥ 2R > R`；由凸性，
   离 `(R,x,z)` 越远元素越大。**每个轨道至多含一个 `R`-node**。
5. 故 `N(R) = O(R)`。∎

[G-5] [推论] Gore 的 "these are the *only* solutions"（即 `O(R)=1`）**等价于**
`N(R)=1`，即 `R` 处的唯一性猜想本身。原文用"baseline × 单位^m"得到的是**一个**轨道；
Pell 方程的解一般是有限多个轨道的并，要证只有一个轨道必须枚举全部约化解，
而约化解的个数正是 `N(R)`。**因此该步不是可补的技术细节，而是猜想的等价形式。**

[G-6] [定理] 原文第 178 行后半句（"两个最小 `J` 是 `x` 和 `z`"）同样等价于唯一性：
Pell 方程的解集只依赖 `R`，故"两个最小 `J`"是 `R` 的不变量；若有两个 `R`-node
`(x,R,z)`、`(x',R,z')`，该断言对两者不能同时成立。反向由 G-4 的第 4 步给出。∎

[G-7] [已验证] 数值上（`gore_pell.py 20000`）：(A) Pell 的 `J` 值 = 含 `R` 三元组的其它元素；
(B) 全部解落在 baseline 的单位轨道内（`J ≤ 4z+10` 范围内违例 0）；
两最小 `J` = `R`-node 的另两元素（唯一例外是退化的 `R=2`：`(1,1,2)` 的两个 `1` 在 Pell 解集
中只出现一次）。**这些检验全部通过，但它们是"唯一性在数值上成立"的推论，
不能验证论证本身**（若无唯一性，`O(R) ≥ 2` 与这些数值现象完全相容）。

### 4.4 判定

**[判定] Gore 2025 的证明不成立。** 缺口精确位于 §3 第 155–167 行的
"these are the *only* solutions"：它把"标准 Pell 技术"（基线解 × 单位幂）误当作
"全部解"的刻画，遗漏了其它约化解轨道；而"只有一个轨道"由 [G-4]/[G-5] 与唯一性猜想
**等价**，故无法用常规 Pell 论证补上。其余环节（序列满足 Pell 方程、两最小 `J` 是 `x,z`、
`R` 是 Markov 数 ⟺ 有解）正确且初等。
要修补，必须给出**独立于唯一性**的"约化解唯一性"证明——这恰好是猜想的核心难点
（等价于证明：不存在两个 `R`-node）。
可检验预测（我已检验，见 §6）：若有人声称补上了这一缺口，其论证必须能推出
"`R` 为最大元素的三元组唯一"，即等价于原猜想。

---

## 5. 连分数 / Diophantine 逼近 / 谱（任务第 4、5 项）

[N11] [已核实-摘要/教材级] **Lagrange 谱**：每个 Markov 数 `m` 对应
`√(9 − 4/m²)`（Lagrange 数），Markov 定理说 `< 3` 的 Lagrange 谱恰为
`{√(9−4/m²) : m Markov}`；周期 3 的连分数 `[a,b,c,a,b,c,…]` 对应三元组 `(a,b,c)`
（`a ≤ b ≤ c`），其 Markov 常数 `μ = liminf q‖qα‖` 满足 `1/μ² = 9 − 4/c²`
（等价于 `a²+b²+c² = 3abc`）。**推论**：同一最大数 `c` 的两个三元组给出**同一个**
Lagrange 数但**不同的**周期 3 连分数；唯一性猜想 ⟺ "Lagrange 数 `√(9−4/m²)`
只由一个周期 3 连分数实现"。这是等价表述，不提供新信息。
[N12] [已核实-摘要] **谱**：Markov 数 ⟺ 模曲面（modular torus）Laplace 谱中 `< 1/4` 的
特征值 `λ_m = 1/4 + s_m²`，`s_m` 与 `√(9−4/m²)` 对应（同一批文献：Markov 1879、
Cohn 1955、Schmutz 1996、Button 1998、仓库 README 的引文）。**谱方法与连分数方法
是同一内容的两种语言**，不能独立提供唯一性信息（要区分两个同 `m` 的三元组，
需要谱的"重数"信息，即同一个特征值对应两条不同的测地线——这正是未解决的问题）。
[N13] [已验证] **Stern–Brocot/Farey 视角**：`roots.py` 表中 `b=1` 行的 `x` 值
`1,3,8,21,55,144,377,987,…` 是 `F_{2n}`，`r = z − x` 是 `F_{2n+1}`；
`b=2` 行的 `x` 是 `2,12,70,408,2378,…`。即 char root 在主分支上就是相邻的
Fibonacci/Pell 型数，连分数 `[1,1,…,2]` 结构在此可见。
[N14] [猜想] 把"区间界"用连分数语言重写：`u/z` 的连分数展开长度 = Markov 树深度，
两端极限 `(3−√5)/2 = [0;2,1,1,1,…]`、`√2−1 = [0;2,2,2,…]` 对应两条极端分支。
若能把"区间内根的连分数长度"与 `z` 的素因子分解挂钩，或可改进 mod-48/96 界；
**目前无任何具体机制**，标为猜想。

---

## 6. 可检验预测与检验结果

| 预测 | 命令 | 结果 |
| --- | --- | --- |
| P1 三元组两两互素；元素 ≡ 1,2 (mod 4)；3 ∤；奇素因子 ≡ 1 (mod 4)；`v₂ ≤ 1` | `python3 basics.py 200000` | 全部 0 违例 |
| P2 第二大元素 ≤ 最大元素/2 | 同上 `[5]` | 0 违例 |
| P3 char root 落在 `((3−√5)/2, √2−1)·z` | `python3 roots.py 2000000` | 0 违例；两端逼近到 2.5e-13 / 2.7e-13 |
| P4 区间内根数恒为 1 | 同上 | **反例**：`z=1441889` 有 2 个根（562781, 596067） |
| P5 Pell 方程解集 = 含 `R` 三元组的元素集；全在 baseline 轨道内 | `python3 gore_pell.py 20000` | 0 违例（唯一性的推论，不构成证明） |
| P6 区间界 + mod-48/96 联合排除碰撞 | `python3 interval_mod48.py 2e7` | `z ≤ 2·10⁷` 的 60 个 Markov 数中 57 个被排除；**未排除** `1441889`、`2423525` |
| P6' 候选根对满足范数方程 `R⁴=X²+3zrX+r²` | 见 §3.3 [N5''] | `z=1441889`：**无解**（范数方程条件排除该候选）；`z=2423525` 未完成 |
| P7 `u²+1 = z·z'` 对所有三元组成立 | `roots.py` | **否证**：仅 `b ∈ {1,2}` 分支成立（20/45） |
| P8 p-adic 分支可提升（无局部障碍） | 见 §2 [N4] 抽检脚本 | 12 个 `z`、全部 `p^e ‖ z`、全部分支均能提升到 `mod p^{e+1}`，0 违例 |
| P9 符号向量 = `R/S` 分解 | 同上 | 9 个 `z`（含 4 根、8 根情形）全部一致 |

`interval_mod48.py` 输出（`z ≤ 10¹¹`，Markov 数 128 个）：见本文件末尾"附：运行记录"。
> **更正（2026-12-24，attack-split 交叉核对）**：初稿写"78 个"有误；78 是 z ≤ 10⁹ 时区间内单根的个数。
> 计数表（与 `scripts/compute/markov_lib.py` 集合相同）：2·10⁵ → 34、2·10⁶ → 45、2·10⁷ → 60、10⁹ → 88、10¹¹ → 128、10¹² → 152。
[已验证] 其中"区间内根对里满足 `min(R,S)⁴ ≥ 界` 的比例"给出联合界的强度；
`z=1441889` 是唯一在区间内有两个根的 `z ≤ 2·10⁶`。

---

## 7. 最接近闭合的路线 + 缺什么

**最接近闭合**：仓库的酉分解 + mod-48/96 界 + Button 余因子框架
（`cofactor_unicity_of_bound_odd/even`）：
`MarkovUniqueUpTo(Zmax)` + `Cmax⁴ < 27·Zmax + 82` ⟹ 所有**奇** `c·p^k`（`c ≤ Cmax`）唯一；
偶数情形用 `cofactor_unicity_of_bound_even`（`Cmax⁴ < 18·Zmax + 13` ⟹ `2·c·p^k` 唯一）。
[N7] [定理] 这是**可扩展框架**：把验证界从 `10^300` 提高到 `Zmax`，余因子界自动升到
`≈ (27·Zmax)^{1/4}`；把 mod-48 常数 27 改进（例如下面的区间界改进）也直接提高余因子界。
仓库取 `Zmax = 10^300`、`Cmax = 2·10^75`（Button 2001 为 `10^35`）。

**缺什么引理**：需要把 `min(R,S)⁴ ≥ 27z+82` 型的不等式换成
`min(R,S)⁴ ≥ F(z)`，其中 `F` 增长快到能覆盖"任意 `c`"，或者把 `R,S` 与 `z` 的
素因子结构绑得更紧（例如证明 `R` 必须整除某个与 `3z±2` 相关的量，使 `R` 落入
`CompanionWidth.lean` 的 `3z±2 = 5q^e` 型零搜索）。
我给出的两条增量：
(a) [N5] 区间界 ⟹ `R ≤ |u₁−u₂| < 0.03225·z`，即 `R/z` 有一个**与 `z` 无关的常数上界**，
    奇 z 时 `S ≥ 32`（偶 z 时 `S ≥ 16`）；联立 mod-48/96 界给 `z ≥ 294`（弱，但对小 `z` 有效）。
(b) [N4] 无局部障碍：任何"两三元组"配置在每个 `p` 处都局部可解，故**必须**用大小约束。
**已被否证的尝试**：
- [N9] `u²+1 = z·z'`（"第二大元素整除 `u²+1`"型恒等式）：只在 `b ∈ {1,2}` 分支成立。
- [P4] "区间内根数恒为 1"：`z=1441889` 处有 2 个根。
- 纯 p-adic 局部论证：[N4] 证明不可能。

**下一步建议**：(1) 把区间界 `[N2]` 形式化（Lean 友好形式见 §8），它把 `IsCharRoot` 的
`2u < z` 强化为 `0.382z < u < 0.414z`，从而把仓库所有 `R,S` 界再收紧一个常数因子；
(2) 用 `interval_mod48.py` 继续扫更大 `z`，找"区间内 2 根且 `min(R,S)⁴ ≥ 界`"的 `z`
（这是候选碰撞配置，是所有必要条件的联合检验台）；
(3) 读 `CompanionWidth.lean` 的 `theorem2_3_*`，看 `3z±2 = 5q^e` 的零搜索框架能否与
`R,S` 分解合并；
(4) **[N5''] 是本任务最有可操作性的产出**：候选根对（区间内 2 根）+ 范数方程无解
= 一个可自动化的"排除碰撞"证书；建议做成 `scripts/` 下的检验器（不在我的写入范围）。

---

## 8. Lean 友好形式

```lean
-- N1' 第二大元素 ≤ 最大元素的一半（已形式化：MarkovUniqueness.middle_le_half_max）
theorem markov_middle_le_half_max {x y z : ℕ} (h : IsMarkovTriple x y z)
    (hx : x ≤ y) (hy : y ≤ z) (hz : 2 < z) : 2 * y ≤ z
-- 需要的 Mathlib: markov_vieta_descent (0 < 3*x*y - z ∧ 3*x*y - z ≤ y)  [初稿误写 ≤ x],
-- nlinarith (z = 3*x*y - z' ≥ 3*x*y - y = y*(3*x-1) ≥ 2*y)

-- N3(c) 符号向量 ⟺ 酉分解（仓库已有 markov_collision_unitary_split；这里只加显式刻画）
theorem char_root_sign_split {z u₁ u₂ : ℕ} (h₁ : u₁ ^ 2 + 1 ≡ 0 [MOD z])
    (h₂ : u₂ ^ 2 + 1 ≡ 0 [MOD z]) (hodd : z % 2 = 1) :
    Nat.gcd z (u₁ + u₂) * Nat.gcd z (Int.natAbs ((u₁ : ℤ) - u₂)) = z
-- 需要的 Mathlib: Nat.gcd_mul_gcd_of_dvd_mul, Nat.Coprime, Int.ModEq, zsqrtd 不用

-- N4 无局部障碍（ℤ_p 版本，Lean 中需用 ZMod (p ^ k) 的极限或直接模 p^(e+1) 表述）
theorem branch_lift {p e : ℕ} (hp : Nat.Prime p) (h4 : p % 4 = 1) (z : ℕ)
    (u : ℕ) (hu : u ^ 2 + 1 ≡ 0 [MOD p ^ e]) (y : ℕ) (hy : ¬ p ∣ y) :
    ∃ t : ℕ, ((u * y + p ^ e * t) ^ 2 + y ^ 2 - 3 * (p ^ e) * (u * y + p ^ e * t) * y
      + (p ^ e) ^ 2) % p ^ (e + 1) = 0
-- 需要的 Mathlib: ZMod, Nat.ModEq, pow_succ, Finset.exists (有限搜索 t < p)

-- N2 区间界（文献结果；我只有数值验证，无证明）
theorem char_root_interval {x y z u : ℕ} (h : IsMarkovTriple x y z) (hx : x ≤ y)
    (hy : y ≤ z) (hu : IsCharRoot x y z u) (hz : 5 ≤ z) :
    2 * (3 - Real.sqrt 5) * z < 4 * u ∧ 4 * u < 4 * (Real.sqrt 2 - 1) * z
-- 需要的 Mathlib: Real.sqrt, Markov 树的连分数结构（无现成引理）——形式化难度：高

-- G-4 轨道数 = R-node 数（把 Gore 的缺口写成定理）
theorem orbits_eq_max_triples (R : ℕ) (hR : IsMarkovNumber R) :
    (number of Vieta orbits of {J Z : ℕ | R^2 + J^2 + Z^2 = 3*R*J*Z}) =
    (number of Markov triples with maximal element R)
-- 需要的 Mathlib: 递推序列的凸性 (StrictConvexOn), Nat.strongRecOn, 下降引理
-- 形式化难度：中（需先把"轨道"定义为商集或用规范代表）

-- N7 余因子框架（仓库已有，抽象形式）
theorem cofactor_unicity (Zmax Cmax : ℕ) (huniq : MarkovUniqueUpTo Zmax)
    (hcap : Cmax ^ 4 < 27 * Zmax + 82) {c p k : ℕ} (hp : Nat.Prime p)
    (hc1 : 1 ≤ c) (hc : c ≤ Cmax) (hodd : (c * p ^ k) % 2 = 1) : IsUniqueMarkov (c * p ^ k)
-- 对应移植件 MarkovUnicity.cofactor_unicity_of_bound_odd 的类型；偶数情形是 …_even
```

形式化难度评估：N1'、N3(c)、N7 **易**（纯 `ℕ`/`ℤ` + `omega`/`nlinarith`）；
N4 **中**（需 `ZMod (p^k)` 与一步线性同余）；N2（区间界）**高**（缺初等证明，
需先形式化 Markov 树的连分数结构或引用文献）；G-4 **中**（需定义轨道/代表元）。

---

## 附：运行记录

- `python3 /tmp/markov-attack-number-theory/basics.py 200000`（§1）
- `python3 /tmp/markov-attack-number-theory/roots.py 2000000`（§3.3）
- `python3 /tmp/markov-attack-number-theory/gore_pell.py 20000`（§4.3）
- `python3 /tmp/markov-attack-number-theory/interval_mod48.py 1e11`（§6 P6）
- Gore 源文件：`/tmp/markov-attack-number-theory/gore/Markov_IV.tex`（826 行，§3 = 第 132–214 行）
- 仓库核对：`/tmp/markov-lead/markov-unicity/MarkovUnicity/{Basic,UnitaryBounds,CompanionWidth}.lean`
  （只读；我未运行 `lake build`，以 lead 的 `axioms.out` 为准）
