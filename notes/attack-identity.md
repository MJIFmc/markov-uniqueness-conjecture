# notes/attack-identity.md —— Frobenius 恒等式与交叉结构（任务板 task-20）

> 负责人：attack-identity　日期：2026-12-24　状态：本轮收尾
> 断言分级：[定理] / [已验证(附命令)] / [待验证] / [猜想]；Lean 只认 `lake build` 实际输出，本文件不含任何 Lean 结论。
> **没有证明猜想。** 本文件交付：碰撞的符号型（单一符号组合）、平方整除条件、显式范数方程、Pell 坐标下的比值非整性，以及这些条件在伪候选上的紧度检验。

## 0. 摘要

| 编号 | 内容 | 等级 |
| --- | --- | --- |
| R1 | 符号型：碰撞下 `x'<x` ⇒ `y'>y` 且 **`x'y'>xy`**（等价于父坐标 `z'>z`）；`y'≥y+2`；恒等式化为三个正因子之积 | [定理]（新） |
| R2 | **平方整除**：`R²∣xy'−x'y`、`S²∣yy'−xx'`、`S²∣3mxx'−xy'−x'y`、`S²∣3myy'−xy'−x'y`、`R²∣xx'+yy'−3mxy'`（`R,S` 为 `m̃` 的酉分解） | [定理]（新，比 D5b 强一阶） |
| R3 | 恒等式族：(I2) Frobenius、(I4)(I4′) Pell 型、(I5)(I9) 范数型、(I8)、(I10) | [定理]（(I4)(I4′)(I8)(I10) 新；(I2)(I5)(I9) 已知） |
| R4 | 显式范数方程：`R⁴=a²+3mac+c²`，`a=(yy'−xx')/S²`，`c=(3mxx'−xy'−x'y)/S²`；`S⁴=X₂²−3mX₂b+b²`，`X₂=(3mxy'−xx'−yy')/R²`，`b=(xy'−x'y)/R²` | [定理]（显式公式新；范数方程本身见 attack-split） |
| R5 | **比值非整**：`β₁/β₂ = −(a''+bε)/S²`，`gcd(a'',S)=1` ⇒ `β₁/β₂∉ℤ[ε]`；"单位轨道"论证在碰撞下不成立 | [定理]（新，否定任务方向 2 的设想） |
| R6 | 大小约束：`m̃ < y·y'`，`m̃² ≤ (yy'−xx')(xy'−x'y)`，`R²<xy'`，`S²<yy'` | [定理]（新，弱） |
| R7 | 同一条 m-线上 char root 只变号（`u↦−u`），故**混合符号必须来自两条不同 Vieta 轨道** | [定理]（新） |
| §5 | 紧度：431 个伪候选（`m≤10¹²`）被 c1–c5 **全部**排除；L1 池（`m≤5000`）843 984 个跨根对只剩 2 个，加 c0 后为 0 | [已验证] |

## 1. 记号与设定

- Markov 方程 `E(x,y,z): x²+y²+z²=3xyz`，正整数解。"有序"指 `x≤y≤z`。
- **碰撞设定**：`(x,y,m)`、`(x',y',m)` 是两个不同的有序三元组，公用最大元 `m≥5`。由 D5.0，`x≠x'`、`y≠y'`；不妨 `x'<x`（否则交换）。
- `B := xy'−x'y`，`B₊ := xy'+x'y`，`A' := yy'−xx'`，`A'' := xx'+yy'−3mxy'`，`P := 3mxx'−B₊`，`P' := 3myy'−B₊`，`C' := x'y'−xy`。
- `m̃` = `m` 的奇部；`R := gcd(m̃,|B|)`，`S := gcd(m̃,B₊)`。由 D5b′，`R·S=m̃`、`gcd(R,S)=1`，且 `R` 恰是 `ε_q=+1` 的素数幂之积、`S` 是 `ε_q=−1` 的素数幂之积（`ε_q` 为 D5b 中 `xy'≡ε_q x'y (mod q)` 的符号）。
- 父坐标 `z:=3xy−m=(x²+y²)/m`，`z':=3x'y'−m=(x'²+y'²)/m`（D2：`0<z≤y`，`0<z'≤y'`）。
- Pell 字典（audit-gore §5 G1）：`D=9m²−4`，`ε=(3m+√D)/2`（`ε²−3mε+1=0`，范数 1），`β := xε−y ∈ ℤ[ε]`，`N(β)=x²−3mxy+y²=−m²`；`K=3mx−2y`，`K+x√D = 2β`。`β'` 同理。

## 2. R1 —— 符号型：只有一个符号组合

[定理 R1] 在碰撞设定下（`x'<x`）：
1. `y'>y`（D5a）；`B=xy'−x'y = x(y'−y)+y(x−x') > 0`；
2. `A'=yy'−xx' > 0`（因 `x'≤x≤y<y'`）；
3. 由 Frobenius 恒等式 (I2) `A'·B=m²·C'` 得 **`C'=x'y'−xy>0`**，即 `x'y'>xy`；等价地 `z'>z`（`C'=(z'−z)/3`）；
4. 合并 D5a 的 `3C'<y'`：`0 < x'y'−xy < y'/3`；
5. `y'≥y+2`：由 `C'=x'(y'−y)−y(x−x')>0` 得 `x'(y'−y)>y(x−x')≥y`，故 `y'−y>y/x'≥1`。

**意义**：任务方向 1 问"哪些符号组合被排除、哪些剩下"。答案是：**一个都不剩**——在交叉配置 `x'<x≤y<y'` 下，(I2) 左边两因子与右边因子**全为正**，不存在需要分类的符号分支。混合符号（`σ≢±1 (mod m)`）只体现在 `R,S` 的分解上，不体现在 (I2) 的符号上。`x'y'>xy` 是新的必要条件（D5a 只给 `x'y'−xy>−y/3`）。

[定理 R1′（对照）] 同一条 m-线上的两解（同一 Vieta 轨道，`m` 不必是最大元）若 `x'<x` 则 `y'<y` 且 `x'y'<xy`（沿路径 `(a_n)` 单调）。故碰撞的符号型与单轨道情形**正好相反**：碰撞是两条轨道的"交叉"。

## 3. R2 —— 平方整除（本文件的主要新条件）

[定理 R2] 设 `(x,y,m)`、`(x',y',m)` 是 Markov 方程的两个不同正整数解（**只要求第三坐标同为 `m`，不要求 `m` 是最大元**）。则
`R·S=m̃`，`gcd(R,S)=1`，且

| 条件 | 陈述 | 记号 |
| --- | --- | --- |
| c1 | `R² ∣ B` | `B=xy'−x'y` |
| c2 | `S² ∣ A'` | `A'=yy'−xx'` |
| c3 | `S² ∣ P` | `P=3mxx'−xy'−x'y` |
| c4 | `R² ∣ A''` | `A''=xx'+yy'−3mxy'` |
| c5 | `S² ∣ P'` | `P'=3myy'−xy'−x'y` |

在碰撞设定（两者都以 `m` 为最大元、`m≥5`）下还有 `R>1` 且 `S>1`。

**证明**。设 `q=p^e‖m̃`（`p` 奇素数）。由两两互素（D4b），`x,y,x',y'` 都是模 `q` 的单位；`x²≡−y²`、`x'²≡−y'² (mod q)`。
由 D5b，`q` 恰整除 `B`、`B₊` 之一（`p∤gcd(B,B₊)`，因 `gcd(B,B₊)∣2xy'`）。

- 若 `q∣B`（`ε_q=+1`）：`xy'≡x'y (mod q)`，乘 `y·x⁻¹` 得 `yy'≡x'y²x⁻¹`，故
  `A'x = (yy'−xx')x ≡ x'(y²−x²) ≡ 2x'y² (mod q)`，是模 `q` 的单位 ⇒ `v_p(A')=0`。
  (I2) `A'B=m²C'` 给出 `v_p(B)=v_p(m²)+v_p(C')−v_p(A') ≥ 2e` ⇒ **c1**。
  再由 `A''y' = x'B−ym²−3mBy'`（用 `P₂`）与 `B=qt`、`q∣t`（c1）：`A''y' ≡ −ym² ≡ 0 (mod q²)`，而 `p∤y'` ⇒ **c4**。
- 若 `q∣B₊`（`ε_q=−1`）：`xy'≡−x'y (mod q)` ⇒ `A'x ≡ −x'(y²+x²) ≡ 0 (mod q)`，`B ≡ −2x'y (mod q)`（单位）⇒ `v_p(A')≥e`、`v_p(B)=0`。
  (I2) 给出 `v_p(A')≥2e` ⇒ **c2**；(I4) `BP=m²(x²−x'²)` 给出 `v_p(P)≥2e` ⇒ **c3**；(I4′) `BP'=m²(y'²−y²)` ⇒ **c5**。

`R>1`、`S>1`：由 N1′（`y,y'≤m/2`），`S²≤A'<yy'≤m²/4` 与 `R²≤B<xy'≤m²/4`；若 `R=1` 则 `S=m̃` 与 `S²<m²/4`（`m` 奇）或 `S²<m̃²`（`m` 偶）矛盾；`S=1` 同理。∎

[已验证] `python3 /tmp/markov-attack-identity/sym.py`：同余推导逐步用 Gröbner 理想成员检验（`ZZ`，`grevlex`），全部 True：
`A'x−2x'y² ∈ ⟨q,m,xy'−x'y−qt,x²+y²⟩`；`A'x ∈ ⟨q,m,xy'+x'y−qt,x²+y²⟩`；`B+2x'y ∈ ⟨q,m,xy'+x'y−qt,x²+y²⟩`；
`A''y'−2yy'² ∈ ⟨q,m,xy'+x'y−qt,x²+y²,P₂⟩`；`A''y'−(x'B−ym²−3mBy') ∈ ⟨P₁,P₂⟩`；代入 `B=qt`、`m=q·mm` 后 `A''y'=q(t(x'−3my')−ym²/q)` 为 True。
（初版有两条因写法报 False：`B*x+2x'y` 漏乘 `x`（改为 `B+2x'y` 后 True）、`subs` 对乘积 `x*y1` 不生效（改为由已核验恒等式代入后 True）；`B*P'` 的右端符号原写成 `m²(y²−y'²)`，应为 `m²(y'²−y²)`（`sym.py` 已更正，理想成员检验 True）。）

[已验证] `python3 /tmp/markov-attack-identity/mline_check.py` 与 `mixed.py 20000`：`m≤20000` 的 21 条 m-线、704 个真实解对，(I2)(I4)(I4′)(I5)(I9)(I8)(I10) 与 c1–c5 **0 违例**。注意这些真实解对都落在单一轨道上（`R=1` 或 `S=1`），c1–c5 的**非平凡（混合符号）内容无法用真实解检验**，只能靠伪候选（§5）。

## 4. R3–R5 —— 恒等式族、显式范数方程、比值非整

[定理 R3] 在"两个解、第三坐标同为 `m`"的设定下（全部经 `sym.py` 检验为理想 `⟨P₁,P₂⟩` 的成员）：

- (I2) `A'·B = m²·C'`（Frobenius，literature/classical.md §4.1）；
- (I4) `B·P = m²(x²−x'²)`； (I4′) `B·P' = m²(y'²−y²)`；
  （Pell 坐标：`K₁J₂−K₂J₁=−2B`、`K₁J₂+K₂J₁=2P`、`(K₁J₂−K₂J₁)(K₁J₂+K₂J₁)=4m²(J₁²−J₂²)`，`J₁=x'`、`J₂=x`；任务方向 2 问的"整除性"答案：`2R²∣K₁J₂−K₂J₁`、`2S²∣K₁J₂+K₂J₁`。）
- (I5) `A'²+3mA'P+P² = m⁴`（`ββ'=A'+Pε` 的范数）； (I9) `A''²+3mA''B+B² = m⁴`（`β·conj(β')=A''+Bε` 的范数）；
- (I8) `P·C' = A'·(x²−x'²)`（由 (I2)(I4) 相除；`m` 只通过 `3mxx'` 出现）；
- (I10) `B² = u²+3muv+v²`，`u=x²−x'²`、`v=C'`。

[定理 R3′] (I10) 在 `(x,y,m)` 是 Markov 三元组时**等价于** `(x²−x'²)·(x'²+y'²+m²−3mx'y')=0`。证明：`(B−v)(B+v)=(x−x')(y+y')(x+x')(y'−y)=u·(y'²−y²)`，故 (I10) ⟺ `u(y'²−y²−u−3mv)=0`，而括号内 `= x'²+y'²+m²−3mx'y'`（用 `x²+y²=3mxy−m²`）。**所以 (I10) 不是新约束，它就是第二个三元组的 Markov 方程乘以 `x²−x'²`**（见 §6 失败路线 F1）。

[定理 R4（显式范数方程）] 在碰撞设定下：
- `m` 奇：`R⁴ = a²+3mac+c²`，`a=A'/S²=(yy'−xx')/S² ≥1`，`c=P/S²=(3mxx'−xy'−x'y)/S² ≥1`；
  `S⁴ = X₂²−3mX₂b+b²`，`X₂=−A''/R²=(3mxy'−xx'−yy')/R² ≥1`，`b=B/R²=(xy'−x'y)/R² ≥1`，且 `X₂>ε·b`。
- `m` 偶：把 `R⁴`、`S⁴` 换成 `16R⁴`、`16S⁴`（因 `m/S=2R`）。
- 显式公式与 attack-split 的单轨道公式一致：`β²=(y²−x²)+x(3mx−2y)ε`，即 `(X,r)=(x(3mx−2y), y²−x²)`；本文件给出**双轨道**的显式 `(X₁,r₁)=(c,a)`、`(X₂,r₂)=(X₂,−b)`（注意第二式在自然符号下 `X₂` 与 `r₂` **异号**）。

[定理 R5（比值非整）] 在碰撞设定下，`β₁=xε−y`、`β₂=x'ε−y'`：
`β₁/β₂ = β₁·conj(β₂)/N(β₂) = −(A''+Bε)/m² = −(a''+bε)/S²`（`m` 奇；`m` 偶时为 `−(a''+bε)/(4S²)` 且 `a'',b` 为偶数），其中 `a''=A''/R²`、`b=B/R²`，且 **`gcd(a'',S)=1`**（`q‖S` 时 `A''y'≡2yy'² (mod q)` 是单位）。
故 `β₁/β₂ ∉ ℤ[ε]=ℤ[(3m+√D)/2]`，且乘任何单位 `εᵏ` 仍不整（`ε` 是单位）。**"两个范数 `−m²` 的元素之比是单位"这一设想在碰撞下为假**，任务方向 2 的"单位论证"路线被否定。正确的不变量是**乘积**：`β₁β₂ = S²(a+cε)`，`N(a+cε)=R⁴`（`m` 奇），即 `S²` 整除乘积的系数（c2、c3），商是范数 `R⁴` 的整元。

[定理 R6（大小约束，弱）] 碰撞设定下 `R²≤B<xy'≤yy'`，`S²≤A'<yy'`，故 `m̃²=R²S²<(yy')²`，即 **`m̃<y·y'`**；更精确 `m̃²≤A'B=m²C'<m²y'/3`，`y'≥y+2`。这些界远弱于 `min(R,S)⁴≥27m+82`，未改进 `min(R,S)>√m̃` 的目标（见 §6 F2）。

[定理 R7] 沿 m-线的 Vieta 变换 `(x,y)↦(3my−x,y)` 与 `(x,y)↦(x,3mx−y)` 都把 char root `u=xy⁻¹ mod m` 变成 `−u`。故同一条 m-线（同一 Vieta 轨道）上的任意两解满足 `u≡±u' (mod m)`，即 `R=m̃` 或 `S=m̃`；**混合符号（`R,S>1`）只可能出现在两条不同的 Vieta 轨道之间**（由 G-4，即两个不同的 `R`-node）。这解释了 §3 中真实解对无法检验 c1–c5 的非平凡情形。

## 5. 紧度检验（伪候选与 L1 池）

条件代号：`c0` = R1 符号型（定向后 `x'<x` ⇒ `y'>y` 且 `x'y'>xy`）；`c1`–`c5` 见 R2；`c6` = R4 范数方程；`c7` = (I10)。

[已验证] `python3 /tmp/markov-attack-identity/filter.py 1000000000000 0`（伪候选池 = 严格窗口 `W(m)` + 符号同余 + 互素，按 notes/computation.md §5 构造）：

```
== (A) 伪候选池（严格窗口 + 符号同余 + 互素），m <= 10^12: 431 个伪候选 ==
  c0: 343/431   c1: 202/431   c2: 97/431   c3: 97/431   c4: 202/431   c5: 97/431
  c6: 0/431     c7: 18/431    c1..c5: 0/431    c0&c1..c5: 0/431
```

- 池大小 431 与 notes/computation.md §5.2 (A) 的记录**完全一致**（实现交叉核对通过）。
- **c1–c5 联合排除全部 431 个伪候选**（旧条件 D5b 的 `R∣B`、`S∣B₊` 对伪候选恒成立，是构造的一部分，故无区分力）。
- c7 的 18 个例外全部是 `x=x'`（`u=0`）的退化情形，已被 c0 排除（`x≠x'` 是 D5.0）。

[已验证] `python3 /tmp/markov-attack-identity/filter.py 1 5000`（L1 池：char root 配置 `1≤x≤y≤m/2`、互素、`m∣x²+y²`，只取 `ω(m̃)≥2` 的 Markov 数 `m∈{610,985,1325,4181}`）：

```
  configs 1901, cross-root pairs 843984
  single-condition survivors: c1=18726 c2=18924 c3=18638 c4=18846 c5=18638 c1&c2=262 c1..c4=2
  survive c1..c5: 2   survive c0&c1..c5: 0
    [surv c1..c5 but not c0] m=1325 (514,527) (13,34) R=25 S=53   （及其对称对）
```

- 仅剩的 2 个是 `m=1325` 的 `(13,34)`（真三元组）与 `(514,527)`（char root 配置，`1325∣514²+527²`），`R=25`、`S=53`；它们被符号型 c0 排除（`x'=13<x=514` 但 `y'=34<y=527`）。
- 与 attack-descent 的 ladder2（`z≤5000` 加整除条件后跨根对为 0）方向一致，但**池不同**（本文件只取 Markov 数并加 `y≤m/2`），不作直接对比。

[已验证] `python3 /tmp/markov-attack-identity/mixed.py 20000`：`m≤20000` 的 21 条 m-线、704 个真实解对，(I2)(I4)(I4′)(I5)(I9)(I8)(I10)、c1–c5、范数方程、`gcd(a'',S)=1` **0 违例**；混合符号对 0 个（R7 的数值印证）；每条 m-线的 char root（模 `m̃`）恰一对 `±u₀`。
[已验证] 同目录一次性脚本（`mline_bfs` + 定向 `x'<x`）：683 个 `x'≠x` 的真实 m-线解对，R1′（`y'<y` 且 `x'y'<xy`）**0 违例**。

## 6. 失败路线（试过什么、卡在哪、什么能重新打开）

- **F1 用精确恒等式 (I10) 当过滤器**：卡在 (I10) 恒等于"第二个三元组的 Markov 方程 × `(x²−x'²)`"（R3′），不含新信息；它能排除全部 `x≠x'` 的伪候选，但这是"方程本身"的排除力，不是新必要条件。**重新打开**：需要把 (I10) 换成不含 `m` 的恒等式（I8 只含 `3mxx'`，仍需进一步消元）。
- **F2 由 `R²≤B`、`S²≤A'` 推大小矛盾**：只得到 `m̃<yy'`、`y'≥y+2`、`y'>3(m̃/m)²`（R6），远弱于 `min(R,S)⁴≥27m+82`，无法触及 `min(R,S)>√m̃`。**重新打开**：需要 `B` 或 `A'` 的**下界**（目前只有 `B≥y'+x'`、`A'≥y'+x`），或 c1–c5 与 attack-interval 的区间界 `R<0.03225m` 联立后对 `b=B/R²` 的上界。
- **F3 "单位论证"（任务方向 2）**：比值 `β₁/β₂` 范数为 1 但**可证不整**（R5）；`ε` 的整数倍也不整。**重新打开**：只能走乘积 `β₁β₂/S²=a+cε`（范数 `R⁴`）或 attack-split 的 NE-sign 条件；单位群本身不含两条链的耦合。
- **F4 由第二范数方程 `X₂/b>ε` 推大小约束**：得到 `3mx'y>xx'+yy'`，在 `y,y'≤m/2`、`xy≈m/3` 下恒成立（`m²y/y'>yy'+m²/(9yy')`），无信息。
- **F5 用真实解检验 c1–c5 的混合符号情形**：不可行（R7：单一轨道上 `R=1` 或 `S=1`；真实碰撞不存在）。只能用伪候选检验，这正是 §5 的做法；**重新打开**：若 attack-split 的检验器能给出"满足全部已知必要条件"的候选根对，可用 c1–c5 追加一层排除（需要把根对 `(u₁,u₂)` 反解成 `(x,y,x',y')`，尚未做）。
- **F6 符号分类**：任务方向 1 设想"逐项定符号、分类讨论"，实际 (I2) 在交叉配置下只有一种符号组合（R1），无需分类；混合符号只影响 `R,S`，不产生新的符号分支。

## 7. Lean 友好陈述（草案，均未形式化）

```lean
-- 公共前提（沿用 lean/MarkovUniqueness/Collision.lean 的记号习惯）
-- h1 : x^2 + y^2 + m^2 = 3*x*y*m,  h2 : x'^2 + y'^2 + m^2 = 3*x'*y'*m,  hm : 5 ≤ m
-- hord : x ≤ y ∧ y ≤ m ∧ x' ≤ y' ∧ y' ≤ m

-- R1 符号型（难度：中）
theorem collision_sign {x y m x' y' : ℕ} (h1 h2 : ...) (hm : 5 ≤ m) (hord : ...) (hlt : x' < x) :
    y < y' ∧ x*y < x'*y' ∧ y + 2 ≤ y'
-- 依赖：collision_order（D5a，已在 Collision.lean）、(I2) 的多项式恒等式、nlinarith/omega

-- R3 (I4)（难度：易；ring / linear_combination）
theorem collision_pell_identity {x y m x' y' : ℤ} (h1 h2 : ...) :
    (x*y' - x'*y) * (3*m*x*x' - x*y' - x'*y) = m^2 * (x^2 - x'^2)

-- R2 平方整除（难度：中–难）
theorem collision_sq_dvd {x y m x' y' : ℕ} (h1 h2 : ...) {R S : ℕ}
    (hR : R = Nat.gcd (oddPart m) (Int.natAbs ((x : ℤ)*y' - x'*y)))
    (hS : S = Nat.gcd (oddPart m) ((x : ℤ)*y' + x'*y)) :
    R^2 ∣ (x*y' - x'*y) ∧ S^2 ∣ (y*y' - x*x')
      ∧ S^2 ∣ (3*m*x*x' - x*y' - x'*y) ∧ R^2 ∣ (x*x' + y*y' - 3*m*x*y')
-- 依赖：(I2)(I4)、markov_pairwise_coprime、Nat.dvd_prime_pow / Int.ModEq、
--       Nat.gcd_mul_gcd_of_dvd_mul、Nat.Coprime.dvd_of_dvd_mul_left；逐素数幂赋值是主要工作量

-- R4 显式范数方程（难度：中；R2 之后是 ring）
theorem collision_norm_eq {x y m x' y' R S : ℕ} (h1 h2 : ...) (hodd : m % 2 = 1)
    (hS2 : S^2 ∣ y*y' - x*x') (hS3 : S^2 ∣ 3*m*x*x' - x*y' - x'*y) :
    let a := (y*y' - x*x') / S^2; let c := (3*m*x*x' - x*y' - x'*y) / S^2
    a^2 + 3*m*a*c + c^2 = R^4

-- R5 比值非整（用坐标表述，避免 zsqrtd；难度：中）
theorem collision_ratio_not_integral {x y m x' y' R S : ℕ} (h1 h2 : ...) (hRS : R*S = oddPart m)
    (hR2 : R^2 ∣ x*x' + y*y' - 3*m*x*y') (hS1 : 1 < S) (hcop : S ∣ ... ) :
    ¬ (S ∣ (x*x' + y*y' - 3*m*x*y') / R^2)      -- 即 gcd(a'',S)=1 的形式
-- 依赖：q‖S 时 A''y' ≡ 2*y*y'^2 (mod q) 的同余计算

-- R6 大小约束（难度：中；R2 + N1′ + omega）
theorem collision_size {x y m x' y' : ℕ} (h1 h2 : ...) (hm : 5 ≤ m) (hord : ...) (hlt : x' < x) :
    oddPart m < y * y'
```

## 8. 产物

- `/tmp/markov-attack-identity/sym.py`：恒等式族与平方整除同余推导的 Gröbner 理想成员检验。
- `/tmp/markov-attack-identity/mline_check.py`、`mixed.py`：真实 m-线解对上的恒等式/整除/范数方程/char root 检验。
- `/tmp/markov-attack-identity/filter.py`：伪候选池（431）与 L1 池（843 984 跨根对）上的 c0–c7 紧度检验。
- 输出：`out_pseudo_1e12.txt`（伪候选 `m≤10¹²`）、`filter.py 1 5000` 的终端输出（L1 池）。

## 9. 与其他笔记的接口

- 依赖：attack-descent（D2、D4b、D5a、D5b、D5b′、(I2)/(C')）、attack-number-theory（N1′、char root 记号）、audit-gore（G1 Pell 字典、G-4）、attack-interval（区间界 `R<0.03225m`）、attack-split（范数方程 `R⁴=X²+3mrX+r²`、NE-sign、检验器）。
- 未做：把 c1–c5 接入 `scripts/certify/certify_collision.py`（不在写入范围）；把根对 `(u₁,u₂)` 反解成 `(x,y,x',y')` 以对 attack-split 的候选 `z` 追加 c1–c5 检验。
