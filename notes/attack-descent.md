# notes/attack-descent.md —— Vieta 下降与模方法（任务板 task-6）

> 负责人：attack-descent　日期：2026-12-24　状态：本轮收尾
> 断言分级：[定理] / [已验证(附命令)] / [待验证] / [猜想]；Lean 只认 `lake build` 实际输出，本文件不含任何 Lean 结论。

> **复核（2026-12-24，review-notes）**：本笔记的证明已独立复核，逐条结论见 `notes/review-notes.md`。
> - **D5e / D5f（p^e、2p^e 唯一）的证明无效**（陈述为真）；正确替代证明见 `notes/review-notes.md` §A，
>   形式化请直接引用移植件 `markov_unique_prime_pow` / `markov_unique_two_mul_prime_pow`。
> - D5d 的不等式链在 k = −n 情形有误（结论不变；已形式化为 `MarkovUniqueness.eq_of_dvd_cross`）。
> - E4 的措辞自相矛盾（应为"符号向量混合"）；D3f 的 `(x²+m²)/w < x` 为假（反例 (1,5,13)，结论不变）；
>   §9.2 应降为启发式（ε、δ 随 c' 递增，阈值约 0.778c，`|g'|>3` 为假）。
> - 其余标 [定理] 的条目（D1、D2、D3a–e、D4、D5.0、D5a、D5b、D5b'、D5c、E1–E3、§9.1）未发现问题。

## 0. 摘要

| 编号 | 内容 | 等级 |
| --- | --- | --- |
| D1 | Vieta 变换：另一根 `c* = 3ab − c`，`c + c* = 3ab`，`c·c* = a²+b²`，`(a,b,c*)` 仍是解 | [定理] |
| D2 | 下降：有序 `(x,y,z) ≠ (1,1,1)` ⇒ `0 < 3xy − z ≤ y < z`；`3xy − z = y` 仅在 `(1,1,2)` | [定理] |
| D3 | Markov 定理 + 二叉树（父节点唯一、子节点恰两个、坐标两两不同） | [定理]（AxiomMath/ClusterAlgebras 已形式化，待本仓库移植核验） |
| D4 | 模 x 结构：`x ∣ y²+z²`；两两互素；x 的奇素因子全 ≡ 1 (mod 4)，`v₂(x) ≤ 1` | [定理] |
| D5a | 同最大元碰撞的排序约束：`x' < x` ⇒ `y' > y` 且 `−y < 3(x'y' − xy) < y'` | [定理]（本文件新证） |
| D5b | `m ∣ (xy'−x'y)(xy'+x'y)`；逐素数幂 `xy' ≡ ±x'y (mod q)` | [定理] |
| D5c | 主恒等式 (I1)(I2)(C)(C') | [定理] + [已验证] |
| D5d | 同 char root（`xy' ≡ x'y mod m`）⇒ 两三元组相等 | [定理] |
| D5e | `m = p^e ≥ 5` 唯一 | [定理]（独立初等证明；已知：Button 1998、Zhang 2006） |
| D5f | `m = 2p^e`（p 奇素数）唯一 | [定理]（独立初等证明；已知：UNLV 学位论文 Theorem 22，待核） |
| §9 | 缺陷不等式 `0 < f(a)+f(b)−f(c) < 2/c²`（`f = arcosh(3t/2)`） | [定理]（独立证明，与 arXiv:2611.01007 Lemma 2.1 一致） |
| §10 | 缺口：m 的奇数部分有 ≥2 个不同素因子时的混合符号情形 | 精确陈述见 §10 |

**没有证明猜想。** 本文件只交付引理链、可证的特例族（`m = p^e`、`m = 2p^e`、"同 char root 必相等"）与精确缺口。

## 1. 记号

- Markov 方程 `E(x,y,z): x²+y²+z² = 3xyz`，`x,y,z ∈ ℤ_{>0}`；"有序"指 `x ≤ y ≤ z`。
- Vieta 变换 `ν_z(x,y,z) = (x,y,3xy−z)`，同理 `ν_x, ν_y`。
- 全文 `(x,y,m)`、`(x',y',m)` 表示两个有序 Markov 三元组，公用最大元 `m ≥ 5`；记父坐标 `z := 3xy − m = (x²+y²)/m`，`z' := 3x'y' − m`。
- `q ‖ m` 表示 `q = p^e` 是 m 的精确素数幂因子。

## 2. D1 —— Vieta / 二次根

[定理 D1] 设 `a,b,c ∈ ℤ_{>0}`，`a²+b²+c² = 3abc`，`c* := 3ab − c`。则
(i) `c + c* = 3ab`；(ii) `c·c* = a²+b²`；(iii) `a²+b²+(c*)² = 3ab·c*`。

证明：(i) 定义。(ii) `c·c* = 3abc − c² = a²+b²`（移项即得）。(iii) `(c*)² − 3ab·c* + a² + b² = (3ab−c)² − 3ab(3ab−c) + a²+b² = c² − 3abc + a²+b² = 0`。∎

[已验证] `verify_identity`（math-rigor）：`(3*a*b-c)**2 + a**2 + b**2 - 3*a*b*(3*a*b-c)` 与 `c**2 + a**2 + b**2 - 3*a*b*c` → `proven`（差由 simplify 化为 0，纯多项式恒等式，不需要假设）。

## 3. D2 —— 下降

[定理 D2] 设 `1 ≤ x ≤ y ≤ z`，`E(x,y,z)`，`(x,y,z) ≠ (1,1,1)`，`z* := 3xy − z`。则
`0 < z* ≤ y < z`，且 `z* = y` 当且仅当 `(x,y,z) = (1,1,2)`。

证明：
1. `z·z* = x²+y² > 0`（D1(ii)），故 `z* > 0`。
2. 令 `P(t) = t² − 3xyt + x² + y²`。`P(0) > 0`，`P(y) = x² + (2−3x)y² ≤ x² − y² ≤ 0`（`x ≥ 1`）。`P` 的两根是 `z, z*`，故 `y` 落在两根之间（含端点）：`z* ≤ y ≤ z`。等号 `z* = y` 需 `P(y)=0`，即 `x = y = 1`，此时 `z ∈ {1,2}`，排除 `(1,1,1)` 后仅 `(1,1,2)`。
3. 若 `y = z`，则 `z* = 3xy − y = y(3x−1) ≥ 2y > y`，与 `z* ≤ y` 矛盾。故 `y < z`。∎

注（对任务书的更正）：任务书写的严格不等式 `3xy − z < y` 在 `(1,1,2)` 处不成立（`3·1·1−2 = 1 = y`）；`z ≥ 5` 时严格版成立。`compute` 与本文件独立发现同一点。

[已验证] `verify_forall`（math-rigor，z3 反驳否定式，范围为全体整数）：

```
forall x in Z: forall y in Z: forall z in Z:
 (x > 0 and y > 0 and z > 0 and x <= y and y <= z and x*x + y*y + z*z = 3*x*y*z
  and not (x = 1 and y = 1 and z = 1)) -> (3*x*y - z > 0 and 3*x*y - z <= y and y < z)
```

→ `proven`。另 `python3 /tmp/markov-attack-descent/attack.py 1000000`：max ≤ 10⁶ 的 40 个有序三元组 0 违例，等号情形集合 `{(1,1,2)}`。

## 4. D3 —— Markov 定理与树结构

[定理 D3a（父节点）] 对有序 `(x,y,z) ≠ (1,1,1)`，`sort(x, y, 3xy−z)` 是有序 Markov 三元组，且其最大元 `= y < z`。

证明：D2 给出 `0 < 3xy−z ≤ y < z`，D1 给出它是解。∎

[定理 D3b（Markov 定理）] 每个正整数解都可由 `(1,1,1)` 经有限次 Vieta 变换与置换得到。

证明：对有序三元组的最大元 `z` 作强归纳。`z = 1` 时只有 `(1,1,1)`。`z ≥ 2` 时由 D3a 得父节点，其最大元 `< z`；由归纳假设父节点可由 `(1,1,1)` 到达，再做一次 Vieta 变换（`ν` 是对合：`ν_z(x,y,z*) = (x,y,z)`）并重排即得原三元组。∎

[定理 D3c（二叉树）] 根 `(1,1,1)`，其唯一子节点 `(1,1,2)`，再下一层 `(1,2,5)`；对 `x < y < z` 的有序三元组，恰有两个子节点
`L = (x, z, 3xz − y)`，`R = (y, z, 3yz − x)`，二者都是有序三元组且以原三元组为父节点；每个 `≠ (1,1,1)` 的有序三元组恰是一个有序三元组的子节点。

证明：子节点有序性：`3xz − y ≥ 3xz − z = z(3x−1) > z`，`3yz − x ≥ 3yz − z = z(3y−1) > z`。`L` 的父坐标为 `3xz − (3xz − y) = y < z`，故父节点是 `(x,y,z)`；`R` 同理。唯一性：若有序 `(u,v,w)` 的父节点是 `(x,y,z)`，则 `{u, v, 3uv−w} = {x,y,z}`，而 `3uv − w ≤ v < w`（D2），故 `v = z`，`{u, 3uv−w} = {x,y}`，即 `(u,v,w) = L` 或 `R`。∎

[定理 D3d（坐标两两不同）] 有序三元组中 `x = y` 仅发生在 `(1,1,1)`、`(1,1,2)`；`y = z` 仅发生在 `(1,1,1)`。故 `m ≥ 5` 时 `x < y < m`。

证明：`x = y` 时 `2x² + z² = 3x²z`，故 `x² ∣ z²`，`x ∣ z`；写 `z = xk` 得 `k² + 2 = 3xk`，于是 `k ∣ 2`，`k ∈ {1,2}`，均得 `x = 1`。`y = z` 已在 D2 证明 3 中排除。∎

[定理 D3e（子树最小元单调）] 若 `T'` 是 `T` 的后代，则 `min T' ≥ min T`。
证明：`T = (x,y,z)` 的两个子节点的最小元分别是 `x` 与 `y ≥ x`；沿路径归纳。∎

[定理 D3f（中间元计数）] 对 Markov 数 `m > 2`，记 `L(m)` = 以 m 为最大元的有序三元组数，`M(m)` = 以 m 为中间元的有序三元组数。则 `M(m) = 2L(m)`。
证明：每个 `m`-最大三元组的两个子节点都是 `m`-中间元三元组；反之 `(x,m,w)`（`x < m < w`）的父节点是 `(3xm − w, x, m)`（`3xm − w = (x²+m²)/w < x`），即一个 `m`-最大三元组，且子节点映射是单射（D3c 父节点唯一）。∎

Lean 现状（lead 转达）：`IsMarkovTriple (a : Fin 3 → ℕ)`、`markovMove (a : Fin 3 → ℚ) (k : Fin 3) := Function.update a k ((a (k+1)^2 + a (k+2)^2)/a k)`、`IsMarkovTriple.markovMove`、`isMarkovTriple_markovMoveSeq_one`、`IsMarkovTriple.exists_markovMoveSeq_eq` 已在 AxiomMath/ClusterAlgebras（Apache-2.0）形式化。**本文件的 D1–D3 不需要重新形式化**；D3c–D3f 是树结构的补充陈述，尚未见对应形式化。

## 5. D4 —— 模 x 结构

[定理 D4a] 若 `E(x,y,z)`，则 `x ∣ y²+z²`，`y ∣ x²+z²`，`z ∣ x²+y²`。
证明：移项。∎

[定理 D4b（两两互素）] Markov 三元组两两互素。
证明：`gcd(x, 3xz − y) = gcd(x, y)`，`gcd(x, 3xy − z) = gcd(x, z)`，故两两 gcd 在 Vieta 变换与置换下不变；由 D3b 下降到 `(1,1,1)`（两两 gcd = 1）即得。∎
（`mathdiscoveries/markov-unicity` 已有 `markov_pairwise_coprime`，待核验。）

[定理 D4c] 设 `E(x,y,z)`，则 x 的每个奇素因子 `p` 满足 `p ≡ 1 (mod 4)`，且 `v₂(x) ≤ 1`；特别地 `x ≡ 1 (mod 4)`（x 奇）或 `x ≡ 2 (mod 8)`（x 偶）。
证明：`p ∣ x` ⇒ `y² ≡ −z² (mod p)`；由 D4b，`p ∤ z`，故 `(y z⁻¹)² ≡ −1 (mod p)`，`−1` 是模 p 二次剩余，`p ≡ 1 (mod 4)`。若 `4 ∣ x`，则 `y²+z² ≡ 0 (mod 4)` 迫使 y、z 同偶，与 D4b 矛盾。∎

[定理 D4d（经典，待文献核实）] 每个 Markov 数都是两个平方之和。
证明：D4c + Fermat 两平方和定理（n 是两平方和 ⟺ 每个 `p ≡ 3 (mod 4)` 的素因子指数为偶）。∎
（Zhang 2007 进一步证明每个偶 Markov 数 `≡ 2 (mod 32)`，见 §14。）

## 6. D5 —— 同最大元两三元组的必要条件

设定：`E(x,y,m)`、`E(x',y',m)`，`x ≤ y ≤ m`，`x' ≤ y' ≤ m`，`m ≥ 5`，`(x,y) ≠ (x',y')`。由 D3d，`x < y < m`，`x' < y' < m`。

[定理 D5.0] `x ≠ x'`，`y ≠ y'`。
证明：若 `x = x'`，则 y、y' 是 `t² − 3xmt + (x²+m²) = 0` 的两根且都 `≤ m`，但两根之和 `3xm > 2m`，矛盾；故 y = y'，与三元组不同矛盾。`y = y'` 同理。∎

### D5a —— 排序约束（本文件新证）

[定理 D5a] 在设定下，若 `x' < x`，则 `y' > y`，且 `−y < 3(x'y' − xy) < y'`。

证明：记 `z = 3xy − m`，`z' = 3x'y' − m`。由 D2，`0 < z ≤ y`，`0 < z' ≤ y'`。又 `z' − z = 3(x'y' − xy)`。
若 `y ≥ y'`，则 `x'y' − xy ≤ y(x' − x) ≤ −y`，故 `z' − z ≤ −3y`；但 `z' − z > −z ≥ −y`，得 `−3y < −y`，矛盾。所以 `y' > y`。于是 `3(x'y' − xy) = z' − z < z' ≤ y'`，且 `> −z ≥ −y`。∎

注：初稿曾写 `z < x`；这是错的（例：`(1,5,13)` 的 `z = 2 > x = 1`，`(2,29,169)` 的 `z = 5 > x = 2`）。正确界是 `z ≤ y`。

### D5b —— 模 m 的符号结构

[定理 D5b] 在设定下，`m ∣ (xy' − x'y)(xy' + x'y)`。对每个奇素数幂 `q ‖ m`，存在 `ε_q ∈ {±1}` 使 `xy' ≡ ε_q x'y (mod q)`。

证明：`m ∣ x²+y²`、`m ∣ x'²+y'²`（D4a），故 `(xy')² ≡ (x'y)² (mod m)`。对 `q = p^e ‖ m`（p 奇）：`p ∤ x, y, x', y'`（D4b），故 `p ∤ gcd(xy'−x'y, xy'+x'y)`（它整除 `2xy'` 与 `2x'y`），于是 `q` 整除其中一个因子。∎

[定理 D5b'（char root 分裂）] 设 `u₁, u₂` 是 `−1` 模 m 的两个根（m 奇），`u₁ ≢ ±u₂ (mod m)`。令 `R = gcd(m, |u₁−u₂|)`，`S = gcd(m, u₁+u₂)`，则 `RS = m`，`gcd(R,S) = 1`。
证明：`m ∣ (u₁−u₂)(u₁+u₂)`，`gcd(u₁−u₂, u₁+u₂) ∣ 2u₁`，而 `gcd(m, 2u₁) = 1`，故 m 的每个素数幂整除恰好一个因子。∎
（这与 lead 转述的 `markov_collision_unitary_split` 的 `R·S = oddPart2(z)`、`gcd(R,S) = 1` 一致；我无法访问该仓库，未核对其源码。）

### D5c —— 主恒等式

[定理 D5c] 在设定下：
- (I1) `(xx' + yy')² + (xy' − x'y)² = (x²+y²)(x'²+y'²) = m² z z'`。
- (I2) `(xx' − yy')(xy' − x'y) = m²(xy − x'y')`。
- (C) 若整数 `ε ∈ {±1}`、`k` 满足 `xy' = ε x'y + km`，则
  `3x'²xy(1 − ε) + 2ε x'y k + m(k² − x'² − 3xx'k + x²) = 0`。
- (C') 若整数 `σ, k, c₀` 满足 `xy' = σ x'y + km`、`m c₀ = σ² − 1`，则
  `3x'²xy(1 − σ) + c₀ x'²y² + 2σ x'y k + m(k² − x'² − 3xx'k + x²) = 0`。

证明：(I1) 展开。(I2)：`(xx'−yy')(xy'−x'y) − m²(xy − x'y')` 在理想 `⟨x²+y²+m²−3xym, x'²+y'²+m²−3x'y'm⟩` 中（sympy Gröbner 归约余式为 0），或直接展开验证。(C)(C')：由
`x²(x'²+y'²) − x'²(x²+y²) = (xy')² − (x'y)²` 与 `x z' = 3x'(xy') − xm`、`z = 3xy − m` 代入 `xy' = σx'y + km` 整理；显式证书（ε 情形）：
`−m·(C) = x'²·P₁ − x²·P₂ + R·(R + 2εx'y + 2km − 3mxx') + (ε²−1)x'²y²`，其中 `P₁ = x²+y²+m²−3xym`，`P₂ = x'²+y'²+m²−3x'y'm`，`R = xy' − εx'y − km`。∎

[已验证]
- `verify_identity`（math-rigor）：`(x*x1 + y*y1)**2 + (x*y1 - x1*y)**2` = `(x**2 + y**2)*(x1**2 + y1**2)` → `proven`。
- `verify_forall`（math-rigor，z3）：对所有正整数 `x,y,z,x1,y1`，若两三元组是 Markov 三元组且 `z` 为共同最大元，则 (I1)、(I2) 同时成立 → `proven`（`elapsed_ms: 3152`）。
- `python3 /tmp/markov-attack-descent/symcheck.py`：sympy Gröbner 理想成员检验（`QQ`，`grevlex`），(I2) `True`；(C) 在 `⟨P₁,P₂,xy'−εx'y−km,ε²−1,mw−1⟩` 中 `True`；显式证书 `True`；(C') 在 `⟨P₁,P₂,xy'−σx'y−km,mc₀−(σ²−1),mw−1⟩` 中 `True`。（`mw−1` 是局部化 `m ≠ 0`，对 Markov 三元组 `m ≥ 1` 合法。）

### D5d —— 同 char root 必相等

[定理 D5d] 在设定下，若 `xy' ≡ x'y (mod m)`，则 `(x,y) = (x',y')`。

证明：写 `xy' = x'y + km`，`k ∈ ℤ`，`|k| < m`（因 `xy', x'y < m²`）。(C) 取 `ε = 1`：
`2x'y k + m(k² − x'² − 3xx'k + x²) = 0`。
- m 奇：`gcd(m, 2x'y) = 1`（D4b），故 `m ∣ k`，`k = 0`。
- m = 2n（n 奇）：`n ∣ k`，`|k| < 2n`，故 `k ∈ {0, ±n}`。由 D2，`x² + y² = 2nz ≤ 2ny`，故 `x² ≤ y(2n−y) ≤ n²`，`x ≤ n`（`x = n` 会迫使 `y = n = x`，与 D3d 矛盾，故 `x < n`）。`k = n` 给出 `xy' > 2n²`，与 `xy' < 2nx` 及 `x < n` 矛盾；`k = −n` 给出 `x'y > 2n²`，但 `x'y < xy ≤ (x²+y²)/2 = nz ≤ ny < 2n²`，矛盾。故 `k = 0`。
于是 `xy' = x'y`，(C) 化为 `m(x² − x'²) = 0`，`x = x'`，进而 `y = y'`。∎

（这与 lead 转述的 `markov_triple_unique_of_charRoot` 是同一陈述；我未核对其证明。）

### D5e —— 素数幂

[定理 D5e] 若 `m = p^e ≥ 5`（p 素数），则 m 是至多一个有序 Markov 三元组的最大元。

证明：由 D5b，`xy' = ε x'y + km`，`ε ∈ {±1}`。
- `ε = −1`：`xy' + x'y = km`，`0 < k < 2m`。(C) 取 `ε = −1`，模 m：`2x'y(3x'y − k) ≡ 0 (mod m)`；`gcd(m, 2x'y) = 1`，故 `m ∣ 3x'y − k`，于是 `xy' + x'y = km ≡ 0 (mod m²)`。而 `0 < xy' + x'y < 2m²`，故 `xy' + x'y = m²`，`k = m`，从而 `m ∣ 3x'y`，`m ∣ 3`，与 `m ≥ 5` 矛盾。
- `ε = +1`：`m ∣ 2x'y k`，故 `m ∣ k`；`|k| < m`，故 `k = 0`；由 (C)，`x = x'`，进而 `y = y'`。∎

注：素数情形是 Button (1998) 的定理；素数幂情形由 Baragar、Button、Schmutz 独立证明，Zhang (2006, arXiv:math/0606283) 给出初等证明（用 SL₂(ℕ) 的 Markov 矩阵与 Farey 和）。上面的证明是本会话独立推导的另一初等证明，**不主张原创性**。

### D5f —— 2 乘奇素数幂

[定理 D5f] 若 `m = 2n`，`n = p^e` 为奇素数幂，`m ≥ 10`，则 m 是至多一个有序 Markov 三元组的最大元。

证明：m 偶，故 `x, y, x', y'` 皆奇（`x²+y²` 偶 ⇒ x、y 同奇偶；同偶与 D4b 矛盾）。由 D5b，`xy' ≡ ε x'y (mod n)`。
- `ε = +1`：`xy' − x'y` 为偶数且被 n 整除，故 `xy' ≡ x'y (mod 2n)`，由 D5d 得两三元组相等。
- `ε = −1`：`xy' + x'y = 2nk`，`k > 0`。(C) 取 `ε = −1`、`m = 2n`，模 n：`2x'y(3x'y − k) ≡ 0 (mod n)`；`gcd(n, 2x'y) = 1`，故 `k = 3x'y − tn`。代入 (C) 整理得
  (E'') `2n[t²n² − 3tnx'(2y − x) + x'yt − x'² + x²] + 6x'²y(y − x)(3n − 1) = 0`。
  模 n：`n ∣ 6x'²y(y − x)(3n − 1)`。`gcd(n, 6x'²y(3n−1)) = 1`（D4b，`gcd(n, 3n−1) = 1`），故 `n ∣ y − x`。又 `0 < y − x < y' < 2n`，故 `y = x + n`。代入 `x² + y² + 4n² = 6nxy`：
  `5n² = 2(3n − 1)x(x + n)`。
  于是 `3n − 1 ∣ 5n²`，而 `gcd(3n−1, n) = 1`，故 `3n − 1 ∣ 5`，`n ≤ 2`，与 `n ≥ 5` 矛盾。∎

[已验证] `python3 /tmp/markov-attack-descent/sym_even.py`：`(C)`（ε=−1, m=2n, `k = 3x'y − tn`）与 (E'') 之差恒为 0（多项式恒等式），且 `n·(E'')` 属于理想 `⟨P₁[2n], P₂[2n], xy' − (6n−1)x'y + 2tn²⟩`。

推论：若 m 的奇数部分至多含一个素因子（`m = p^e` 或 `m = 2p^e`），则唯一性成立。这与 UNLV 学位论文的 Theorem 22（"odd prime power or two times an odd prime power"）一致（该文我未能打开，403）。

## 7. D6 —— 等价表述

[定理 E1] GOAL 的陈述 ⟺ 有序 Markov 三元组上的"最大元"映射是单射。（定义。）

[定理 E2] 对每个 Markov 数 `m > 2`：`L(m) = 1` ⟺ `M(m) = 2` ⟺ `L(m) + M(m) = 3`。（D3f。）

[定理 E3] 猜想 ⟺ 对每个 Markov 数 `m ≥ 5`，`−1` 模 m 的 `2^{ω(m)}` 对平方根 `±u` 中，**恰有一对**被某个有序三元组 `(x,y,m)` 实现（`x y⁻¹ ≡ u (mod m)`）。
证明：(⇒) 存在性由 D3b；唯一性由 D5d（不同三元组给出不同的根对）。(⇐) 若每个 m 只实现一对根，则由 D5d，同一根对的两个三元组相等。∎

[定理 E4] 猜想 ⟺ 对任意两个共用最大元 m 的不同有序三元组，其 char root 在每个素数幂 `q ‖ m` 上符号相反（即 D5b 中至少有一个 `ε_q = −1` 且至少有一个 `ε_q = +1`）。等价地：**反例的 m 的奇数部分必须含有 ≥ 2 个不同素因子**。（D5b + D5d + D5e + D5f。）∎

[猜想 E5（Frobenius 原始形式）] 每个 Markov 数恰好是唯一一个 Markov 三元组（不计置换）的最大元。与 E1 等价（给定 D3b）。出处待 `lit-classical` 核实。

## 8. 可证的特例

- [定理] `m = 1`：只有 `(1,1,1)`；`m = 2`：只有 `(1,1,2)`。（`x,y ≤ 2` 直接代入。）
- [定理] `m = p^e ≥ 5`（D5e）。范围内实例（≤ 10⁶）：2, 5, 13, 29, 89, 169, 233, 433, 1597, 2897, 5741, 7561, 28657, 33461, 43261, 96557, 426389, 514229。
- [定理] `m = 2p^e`（p 奇素数）（D5f）。范围内实例（≤ 10⁶）：34, 194, 646018。
- [定理] 含 1 的三元组 `(1, F_{2k−1}, F_{2k+1})`：若 `F_{2k+1}` 是素数幂，则它是唯一以 `F_{2k+1}` 为最大元的三元组（D5e 的直接推论）。**一般 `F_{2k+1}`（非素数幂）的唯一性未证**。
- [已验证] `python3 /tmp/markov-attack-descent/attack.py 1000000`：max ≤ 10⁶ 的 40 个有序三元组，最大元互不相同（0 个最大元对应多于一个三元组）；`compute` 另有更大范围的机检。

## 9. 缺陷不等式（lead 转达的 arXiv:2611.01007 Lemma 2.1）

[定理 9.1] 设 `f(t) = arcosh(3t/2)`（`t ≥ 1`）。对任意有序 Markov 三元组 `(a,b,c)`，
`0 < f(a) + f(b) − f(c) < 2/c²`。更精确地，`c ≥ 2` 时 `f(a)+f(b)−f(c) < 4/(3√2 · c²) < 2/c²`。

证明（独立推导，与 arXiv:2611.01007 的证明一致）：
1. 记 `α = f(a), β = f(b), γ = f(c)`，`c' = 3ab − c`。`cosh γ = 3c/2`，`sinh γ = √(9c²−4)/2`。
2. `2cosh(α+β) = 2(cosh α cosh β + sinh α sinh β) = (9ab + √((9a²−4)(9b²−4)))/2`。由 `c + c' = 3ab`、`cc' = a²+b²`（D1），`(c−c')² = 9a²b² − 4(a²+b²)`，故 `(9a²−4)(9b²−4) = 9(c−c')² + 16`。于是
   `2cosh(α+β) − 3c = (√(9(c−c')²+16) − 3(c−c'))/2 = 8/(√(9(c−c')²+16) + 3(c−c')) =: ε > 0`。
   所以 `cosh(α+β) > cosh γ`，`α + β > γ`，下界成立。
3. `c' ≤ b`（D2），且 `c = 3ab − c' ≥ 3ab − b = b(3a−1) ≥ 2b`，故 `c − c' ≥ c/2`，`ε < 8/(6(c−c')) ≤ 8/(3c)`。
4. `cosh(α+β) − cosh γ = 2 sinh((α+β+γ)/2) sinh((α+β−γ)/2)`，且 `sinh((α+β+γ)/2) ≥ sinh γ`（因 `α+β > γ`）。故
   `sinh((α+β−γ)/2) = ε/(4 sinh((α+β+γ)/2)) ≤ ε/(4 sinh γ) < 4/(3c√(9c²−4)) ≤ 2/(3√2 c²)`（`c ≥ 2`）。
   又 `δ := α+β−γ > 0` 满足 `δ < 2 sinh(δ/2)`，故 `δ < 4/(3√2 c²) ≈ 0.943/c² < 2/c²`。
5. `c = 1`：`(1,1,1)`，`δ = f(1) = arcosh(3/2) < 2`。∎

[已验证]
 - 60 位有效数字（mpmath）下，`cosh(f(a)+f(b)) − 3c/2 = 4/(√(9(c−c')²+16) + 3(c−c'))` 在 max ≤ 10¹² 的 151 个三元组上最大残差 `3.2e-48`；同范围 `0 < δ < 2/c²` 全部成立，`max c²·δ = 0.6484`（理论上界 `4/(3√2) = 0.9428`）。
- `compute` 独立核验：328 个三元组 0 违例，`c²·D ∈ [0.4444, 0.9624]`。

注：`compute` 的 `c²·D` 上界 0.9624 略大于本证明的 `4/(3√2) = 0.9428`。本证明的界是对 `c ≥ 2` 的严格上界，故该机检值应来自 `c = 1`（`(1,1,1)`：`c²δ = 0.9624`），`c = 1` 时第 5 步单独处理（`δ = f(1) < 2`）。arXiv:2611.01007 用中值定理得到 `4/(3c²)`，与本证明一致。

### 9.2 缺陷不等式能否推出唯一性？

[定理 9.2] 不能。理由如下（精确）：
1. 固定最大元 `c`，缺陷 `δ(a,b,c) = f(a)+f(b)−f(c)` 由父坐标 `c' = 3ab − c` 唯一决定：`2cosh(f(a)+f(b)) = 3c + ε(c')`，`ε(c') = 8/(√(9(c−c')²+16) + 3(c−c'))`。`ε` 是 `c' ∈ [1, c/2]` 的严格递减函数，故 `c' ↦ δ` 严格递减。
2. `c'` 决定 `{a,b}`：`a+b` 与 `ab` 由 `ab = (c+c')/3`、`a²+b² = cc'` 确定。故对同最大元的两个不同三元组，`c' ≠ c''`，从而 `δ ≠ δ'`。
3. 因此 `0 < δ < 2/c²` 等价于（至多差一个常数因子）`1 ≤ c' ≤ c/2`，即 D2 的内容；**它不是独立于下降结构的新约束**。两个不同三元组的缺陷可以相差 `≥ 6|c'−c''|/(49c³)`（由 `|g'| > 3` 与中值定理），而 `(0, 2/c²)` 的宽度是 `2/c²`，完全容得下。
4. 要用它推出矛盾，需要一条独立关系强迫 `δ = δ'`（由 1、2 这立即给出 `c' = c''`，即两三元组相等）。目前没有这样的关系：模条件（D5b）只给出 `xy' ≡ ±x'y (mod q)`，与 `δ` 的精确值不挂钩。

## 10. 缺口

**要完成一般情形，还缺**：对 `m` 的奇数部分含 ≥ 2 个不同素因子的情形，排除 (C') 中"混合符号"的 `σ`（`σ ≢ ±1 (mod m)`，`σ² ≡ 1`）。

- 已知：D5b（逐素数幂符号）、D5d（同号必相等）、D5e（单素数幂时负号导致 `m ∣ 3`）、D5f（`2p^e` 时负号导致 `n ∣ y − x`，进而 `3n − 1 ∣ 5`）。
- 未知：混合符号时 (C') `3x'²xy(1−σ) + c₀x'²y² + 2σx'yk + m(k² − x'² − 3xx'k + x²) = 0`（`xy' = σx'y + km`，`mc₀ = σ²−1`）与大小界 `|k| < m`、D5a 的排序约束联立是否无解。
- 为什么现有模/整除条件不够：见下表的"紧度阶梯"机检——在 `z ≤ 5000` 内，L2（整除条件）已经强到不存在"不同 char root 的两个 L2 配置"，所以找不到满足全部已知必要条件但不是真实三元组的伪碰撞；但这是有限范围的计算观察，不是证明。理论上，(C') 的混合符号解没有被排除。

[已验证] `python3 /tmp/markov-attack-descent/ladder2.py 5000`（只统计 `z` 的奇数部分含 ≥2 个不同素因子、`v₂(z) ≤ 1` 的 z）：
- L1（char root 配置 `z ∣ x²+y²` + 互素）配置数 1 633 877；
- L2–L5（依次加整除条件、`(x²+y²)/z ≤ y`、两平方和型、缺陷不等式）中，**不同 char root 的配置对数均为 0**（加不加 D5a 排序约束都是 0）；
- 通过 L5 的配置里有 7 个是真实 Markov 三元组。
另 `python3 /tmp/markov-attack-descent/pseudo.py 10000`：0 个伪碰撞，0 个真实双三元组。

## 11. 失败路线

1. **把 `z = 3xy − m` 当成父三元组的最小元**（初稿错误）。反例：`(1,5,13)` 的 `z = 2 > x = 1`。已改为只使用 D2 的 `z ≤ y`；D5a、D5d 的界因此从 `x` 放宽为 `y`，素数幂证明不受影响。
2. **2p^e 的 σ=−1 情形**：先后用错了两条中间恒等式（(D)：把 `6x'²xy − 2x'yj` 误写成 `2x'y(3x'y − j)`；随后"修正"为 `9x'²y(x−y)` 仍错）。sympy 检验发现后得到 (E'')，再对其取模 n 得到 `n ∣ y − x`，从而完成证明（D5f）。教训：这一类恒等式必须由 sympy 逐条核验，不能靠手算"修正"。
3. **用缺陷不等式推出唯一性**：不可行（定理 9.2）：缺陷是父坐标 `c'` 的严格单调函数，不等式等价于 D2。
4. **`y ≡ ±y' (mod x)` 型条件**：不是方程的推论（lead 转达的 compute 数据：484/1092）。本文件未使用任何此类条件。
5. **素数幂证明中"m | k 对两种符号都成立"**（初稿错误）：ε=−1 时 `k = (xy'+x'y)/m` 不一定被 m 整除；正确的排除方式是 (C) 模 m 给出 `m ∣ 3x'y − k`，进而 `xy'+x'y = m²`，`m ∣ 3`。
6. **math-rigor 的 `verify_identity` 判 "refuted"**（缺陷恒等式，`a=b=c=1/2`）：样本不满足假设（`a²+b²+c² = 3abc`），工具忽略 assumptions，故该判定不适用；改用 sympy 精确代数 + 60 位 mpmath 核验。

## 12. 工具核验记录（math-rigor MCP）

| 工具 | 输入 | 输出 |
| --- | --- | --- |
| `verify_identity` | `(3*a*b-c)**2 + a**2 + b**2 - 3*a*b*(3*a*b-c)` vs `c**2 + a**2 + b**2 - 3*a*b*c` | `proven`（simplify） |
| `verify_forall` | D2（见 §3） | `proven`（z3 反驳否定式） |
| `verify_identity` | `(x*x1 + y*y1)**2 + (x*y1 - x1*y)**2` vs `(x**2+y**2)*(x1**2+y1**2)` | `proven` |
| `verify_forall` | (I1)+(I2) 对两个共用最大元的 Markov 三元组 | `proven`（z3） |
| `verify_identity` | `cosh(acosh(3*a/2)+acosh(3*b/2)) - 3*c/2` vs `4/(sqrt(9*(2*c-3*a*b)**2+16)+3*(2*c-3*a*b))` | `refuted`（样本 `a=b=c=1/2` 不满足假设；**判定不适用**） |

"工具 proven" 只说明该工具在其模型下判定了命题，不等于数学证明；上表只用于交叉核对。

## 13. Lean 友好形式（与 AxiomMath 的 `Fin 3 → ℕ` / `ℚ` 上 `markovMove` 形态对齐）

```lean
-- D1（ℕ 版）：Vieta 变换在 ℕ 中就是 markovMove 的分子除以分母
theorem dvd_vieta {a b c : ℕ} (h : a^2 + b^2 + c^2 = 3*a*b*c) : a ∣ b^2 + c^2
theorem vieta_eq {a b c : ℕ} (h : a^2 + b^2 + c^2 = 3*a*b*c) :
    (b^2 + c^2) / a = 3*b*c - a            -- 难度：易（`Nat.mul_div_cancel` + `omega`）

-- D2
theorem vieta_descent {x y z : ℕ} (h : x^2+y^2+z^2 = 3*x*y*z) (hx : 0 < x) (hxy : x ≤ y)
    (hyz : y ≤ z) (hne : ¬(x = 1 ∧ y = 1 ∧ z = 1)) :
    0 < 3*x*y - z ∧ 3*x*y - z ≤ y ∧ y < z     -- 难度：中（`nlinarith`；与 markov_sq_add_sq_lt_sq 同一技巧）

-- D4
theorem markov_dvd {x y z : ℕ} (h : x^2+y^2+z^2 = 3*x*y*z) : x ∣ y^2+z^2
theorem markov_coprime {x y z : ℕ} (h : ...) : Nat.Coprime x y ∧ Nat.Coprime y z ∧ Nat.Coprime x z
theorem markov_odd_prime {x y z p : ℕ} (h : ...) (hp : p.Prime) (hd : p ∣ x) (hp2 : p ≠ 2) :
    p % 4 = 1        -- 难度：中；需 `-1` 是模 p 二次剩余 ⇒ p ≡ 1 (mod 4)（Mathlib 候选：
                     -- `ZMod.exists_sq_eq_neg_one_iff` / `legendreSym`，名称待核）

-- D5a
theorem collision_order {x y m x' y' : ℕ} (h1 h2 : ...) (hm : 5 ≤ m)
    (hord : x ≤ y ∧ y ≤ m ∧ x' ≤ y' ∧ y' ≤ m) (hlt : x' < x) :
    y < y' ∧ -(y : ℤ) < 3*((x' : ℤ)*y' - x*y) ∧ 3*((x' : ℤ)*y' - x*y) < y'   -- 难度：中（`omega`/`nlinarith`）

-- D5c（C）
theorem collision_identity {x y m x' y' : ℕ} (h1 h2 : ...) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    {k : ℤ} (hk : (x : ℤ)*y' = ε*x'*y + k*m) :
    3*x'^2*x*y*(1-ε) + 2*ε*x'*y*k + m*(k^2 - x'^2 - 3*x*x'*k + x^2) = 0   -- 难度：中（`ring`/`nlinarith` + `linarith`）

-- D5d
theorem unique_of_charRoot {x y m x' y' : ℕ} (h1 h2 : ...) (hm : 5 ≤ m)
    (hord : x ≤ y ∧ y ≤ m ∧ x' ≤ y' ∧ y' ≤ m) (hc : (x : ℤ)*y' ≡ x'*y [ZMOD m]) :
    x = x' ∧ y = y'         -- 难度：中（奇偶分情形；偶数情形需 `x ≤ n` 的界）

-- D5e
theorem markov_unique_prime_pow {p e : ℕ} (hp : p.Prime) (he : 0 < e) (hm : 5 ≤ p^e)
    (a b c b' c' : ℕ) (h1 h2 : ...) (hmax1 : b ≤ p^e ∧ c ≤ p^e) (hmax2 : b' ≤ p^e ∧ c' ≤ p^e) :
    b = b' ∧ c = c'         -- 难度：中–难（`Nat.Prime` 素数幂整除拆分：`Nat.dvd_prime_pow`）

-- D5f
theorem markov_unique_two_mul_prime_pow {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (he : 0 < e)
    (a b c b' c' : ℕ) (h1 h2 : ...) (hmax1 : b ≤ 2*p^e ∧ c ≤ 2*p^e) (hmax2 : b' ≤ 2*p^e ∧ c' ≤ 2*p^e) :
    b = b' ∧ c = c'         -- 难度：中–难（奇偶分情形 + (C) 的模 n 化简 + `omega`）

-- 缺陷不等式（实分析，Mathlib 需 `Real.arcosh`）
theorem markov_defect {a b c : ℕ} (h : ...) (hord : a ≤ b ∧ b ≤ c) (hc : 2 ≤ c) :
    0 < Real.arcosh (3*a/2) + Real.arcosh (3*b/2) - Real.arcosh (3*c/2) ∧
    Real.arcosh (3*a/2) + Real.arcosh (3*b/2) - Real.arcosh (3*c/2) < 2/(c:ℝ)^2   -- 难度：难
```

以上均为**未形式化的陈述草案**；Mathlib 引理名待 `lean` 任务核对。

## 14. 文献

- [已核实-原文] Hu Tan, Ying Zhang, *A Computational Verification of the Markov Uniqueness Conjecture for z ≤ 10^500000*, arXiv:2611.01007（2026-10-31），<https://arxiv.org/abs/2611.01007>。Lemma 2.1（加性缺陷）与 §2.1（树结构）已读 HTML 全文；它只做计算验证，**不是证明**。
- [已核实-摘要] Ying Zhang, *An Elementary Proof of Markoff Conjecture for Prime Powers*, arXiv:math/0606283, <https://arxiv.org/abs/math/0606283>。Theorem 1：最大元为素数幂时唯一；文中称该定理由 Baragar、Button、Schmutz 独立证明。
- [已核实-摘要] Ying Zhang, *Congruence and Uniqueness of Certain Markoff Numbers*, arXiv:math/0612620（Acta Arith. 128 (2007), 295–301）：每个偶 Markov 数 ≡ 2 (mod 32)；`3c−2` 或 `3c+2` 为素数幂、4 倍素数幂或 8 倍素数幂时唯一。
- [待核] J. O. Button, *The Uniqueness of the Prime Markoff Numbers*, J. London Math. Soc. 58 (1998)。
- [待核] A. Baragar, *The Markoff equation and XSL geometry*, Experiment. Math. 5 (1996)；*On the unicity conjecture for Markoff numbers* (2006)。
- [待核] M. Aigner, *Markov's Theorem and 100 Years of the Uniqueness Conjecture*, Springer 2013。
- [未核对] `mathdiscoveries/markov-unicity`（lead 转述）：`IsCharRoot`、`markov_triple_unique_of_charRoot`、`markov_collision_unitary_split`、`markov_unique_prime_pow`、`markov_unique_two_mul_prime_pow`。我在 `/mnt/mldata/math`、`/tmp`、仓库目录均未找到该仓库的本地副本，**未能读源码**。

## 15. 产物

- 脚本（`/tmp/markov-attack-descent/`）：`attack.py`（树生成 + D1/D2/D4/缺陷机检）、`symcheck.py`（(I1)(I2)(C)(C') 的 sympy 理想成员检验）、`sym_even.py`（(E'') 检验）、`pseudo.py`、`ladder.py`、`ladder2.py`（伪碰撞/紧度阶梯）、`extra.py`（60 位精度缺陷恒等式）。
- 输出：同目录 `out1.txt`、`out_sym.txt`、`out_pseudo_10000.txt`、`out_ladder2_5000.txt`、`out_sym_even.txt`。
