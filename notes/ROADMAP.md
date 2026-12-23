# 马尔可夫唯一性猜想：路线图与现状（2026-12-24）

> 本文件是 lead 的综合记录，供后续会话与子代理快速定位现状。断言分级沿用仓库约定：
> **[定理]** / **[已验证（附命令）]** / **[待验证]** / **[猜想]**。
> **猜想本身仍未解决**；本仓库不声称证明它。

## 1. 命题与规范陈述

- 方程：$x^2+y^2+z^2=3xyz$，正整数解。
- 规范陈述（`lean/MarkovUniqueness/Conjecture.lean`）：设 $(a,b,c)$、$(a,b',c')$ 都是正整数解，
  且按 $c\le b\le a$、$c'\le b'\le a$ 排序（$a$ 为最大数），则 $b=b'\wedge c=c'$。
- 等价的无序形式 $\{b,c\}=\{b',c'\}$ 已机检（`markov_uniqueness_unordered_iff`）。
- **字面有序对版本为假**（机检 `not_literal_ordered_statement`，反例 $(5,1,2)$ 与 $(5,2,1)$）。
- 现状：自 Markov（1879/1880）起未解决；2026 年的综述（Silverman，Notices AMS）仍列为 open。

## 2. 复现命令

```bash
bash scripts/build.sh                 # 构建五个库（v4.36.0 + mathlib fc4f59e…，预编译）
bash scripts/build.sh axioms          # 62 条根定理的 #print axioms + 禁止记号扫描 → evidence/axioms-<date>.txt
bash scripts/build.sh module <目标>…  # 多代理并行时只构建指定目标
python3 scripts/certify/certify_collision.py --markov 1e12   # 碰撞排除证书检验器
```

## 3. 已机检（Lean，`lake build` 退出码 0，公理仅 `propext` / `Classical.choice` / `Quot.sound`）

| 库 | 来源 | 关键定理 |
| --- | --- | --- |
| `MarkovUniqueness.Conjecture` | 本仓库 | 规范陈述、无序等价、字面版本反驳 |
| `MarkovUniqueness.Collision` | 本仓库（笔记 D2/D4/D5a/D5d/N1'） | `descent`、`descent_eq_iff`、`middle_le_half_max`、`collision_cross`、`eq_of_dvd_cross`、`pairwise_coprime`、`odd_prime_dvd_mod_four` |
| `MarkovUniqueness.PellDictionary` | 本仓库（Gore 审计的字典 G1/G1′） | `pellSol_iff_markov`、`pellStep_spec`、`maxTriple_iff_small_pell`、`collision_iff_two_small_pell`、`isUniqueMarkov_iff_small_pell_unique`、**`markovUniquenessConjecture_iff_small_pell_unique`** |
| `MarkovUniqueness.Identity` | 本仓库（笔记 R1、间隙关系、窗口整数形式） | `gap_relation`、`gap_gt`、`small_window_int`、`frobenius_identity`、`no_mixed_sign`、`sq_dvd_cross` |
| `MarkovUniqueness.Gap` | 本仓库（笔记 G3、G9′） | `gap_core_identity`、`gap_bound`、`window_three`、`gap_sq_bound`、`gap_ge_two`、`window_defect_bound` |
| `MarkovUniqueness.CharRoot` | 本仓库（笔记区间界） | `existsUnique_isCharRoot'`、`charRoot_left_child`、`charRoot_right_child`、`quadForm_child_reflected`、**`isCharRoot'_lower_poly`**（区间界**下界**）、`isCharRoot'_lower_rational` |
| `MarkovUniqueness.CharRootUpper` | 本仓库（笔记区间界上界） | `quadFormH_child_reflected`、`charRoot_upper_aux`、**`isCharRoot'_upper_poly`**、**`charRootIntervalBound`**（区间界完整）、`charRootRationalBound` |
| `MarkovUniqueness.CollisionBound` | 本仓库（区间界的碰撞推论） | `collision_R_lt`（$10^6R<32248z$）、`collision_S_ge`（奇 $32\le S$、偶 $16\le S$）、`collision_minR_ge`、`collision_z_ge_320` |
| `ClusterAlgebras` | AxiomMath（Apache-2.0） | Vieta 变换、最大坐标下降、Markov 定理 |
| `MarkovUnicity` | mathdiscoveries/markov-unicity（Apache-2.0，**AI 生成、未经人类审稿**） | `markov_unique_prime_pow`、`markov_unique_two_mul_prime_pow`、`markov_triple_unique_of_charRoot`、`markov_collision_unitary_split`、`theorem1_unitary_collision_bounds`、桥接 `frobeniusMarkovUnicity_iff` |
| `TauCeti` | TauCetiProject（Apache-2.0） | `markoffGraph_connected`、`markoffGraph_isTree` |
| `PaperLib` | google-deepmind/formal-papers（Apache-2.0） | `Markoff.MarkovUniquenessConjecture`、`isMarkovUniqueAt_iff_ordered`、桥接 `markovUniquenessConjecture_iff_markovUniqueness` |

陈述语义审计（`evidence/statement-audit.md`）：规范陈述与用户目标对齐，两座桥接双向、排序方向正确，
无隐藏 `variable`/`instance`，无 `sorryAx`。

**两处必须记住的限制**

- `corollary1_1_odd/even` 以 `MarkovUniqueUpTo10Pow300` 为前提：它是 `def`（命题）而非 `axiom`，
  **未在 Lean 内证明**，只由 `scripts/compute/uniqueness.py` 的 $10^{300}$ 枚举支持。属条件结果。
- 所有"碰撞"定理的前提等价于"猜想为假"（机检收据 `markov_collision_conditional_receipt`）；猜想为真时真空。

## 4. agent 证明、尚未形式化（引用时须带此标签）

| 结论 | 出处 | 复核状态 |
| --- | --- | --- |
| 特征根区间界 $(3-\sqrt5)/2<u/z<\sqrt2-1$（最佳） | `notes/attack-interval.md`（Bombieri 2007，Expo. Math. 25(3)，App. B Lemma B.1；独立证明） | 逐行复核 + 数值核验：**成立、无循环**；**已完整形式化**（`isCharRoot'_lower_poly` + `isCharRoot'_upper_poly`，全程整数运算） |
| 推论：碰撞 $\Rightarrow R<0.03225z$、$S\ge32$（奇）/ $\ge16$（偶） | 同上；已形式化 `MarkovUniqueness.CollisionBound` | 机检 |
| N3：p-adic 符号向量 = 酉分解 | `notes/attack-number-theory.md` | 未发现问题 |
| N4：无局部障碍（纯 p-adic 不可能证唯一性） | 同上 | 代数正确；**未覆盖 p=2、p∤z**；"推论"是元数学断言 |
| 碰撞的理想论刻画（奇 $z$）：$(\beta_1)=\mathfrak a_1^2\mathfrak a_2^2\cdot(\lambda)$，$\lambda=2$；范数方程 $R^4=X^2+3zrX+r^2$ | `notes/attack-split.md` §1.2–§1.3 | 主体正确；初稿漏 $(\lambda)$ 因子；偶 $z$ 需限定可逆理想 |
| NE-sign：$X_1\equiv-\Omega_R r_1\pmod{R^4}$ | 同上 §1.4 | 手算核对成立（奇 $z$） |
| R1：交叉配置下 Frobenius 恒等式无混合符号分支；$x'y'>xy$，$y'\ge y+2$ | `notes/attack-identity.md`；已形式化 `MarkovUniqueness.no_mixed_sign` | 笔记未复核；形式化陈述已机检 |
| R2：平方整除 $R^2\mid xy'-x'y$、$S^2\mid yy'-xx'$ 等 | 同上；奇除数部分已形式化 `MarkovUniqueness.sq_dvd_cross` | 笔记未复核 |
| R4：显式双轨道范数方程 | 同上 | 未复核 |
| R5：$\beta_1/\beta_2$ 非整（"单位轨道"论证被否定） | 同上 | 未复核 |
| 间隙核心恒等式与 G3：$\gamma(3ma+2b)=S_J(b^2-a^2)$，$b^2-a^2\ge\frac{3\sqrt3}{2}a\sqrt m$；$b\ge a+2$；G9′；$(a+b)\mid\gamma(3m-2)$ | `notes/attack-gap.md`；已形式化 `MarkovUniqueness.Gap` | 笔记未复核；形式化陈述已机检 |
| N6/G-1：Gore 的"只有一条链"等价于猜想 | `notes/audit-gore.md` §5 | $N(R)=O(R)$ 独立枚举成立；步骤顺序可改写 |
| $p^e$、$2p^e$ 唯一（笔记 D5e/D5f） | `notes/attack-descent.md` | **笔记里的证明无效**；陈述为真（移植件已机检），替代证明见 `notes/review-notes.md` §A |
| 缺陷不等式 $0<f(a)+f(b)-f(c)<2/c^2$ | `notes/attack-descent.md` | 证明成立；与下降性质等价，**不能推出唯一性**；§9.2 应降为启发式 |

## 5. 已否定 / 已证伪

- **Gore，arXiv:2506.04299v2**：缺口在 §2 "these are the only solutions"（PDF p.6 第 166–167 行）；
  只证了"一条轨道 ⊂ 解集"。两份独立审计结论一致（`notes/audit-gore.md`、`notes/attack-number-theory.md` §4）。
- **Riedel，arXiv:1208.4032v12**：缺口在 Lemma 7.2（`main.tex` 6362–6371）；奇数情形下该引理等价于猜想
  （`notes/audit-riedel.md`）。前身 arXiv:0709.1499 v7 已撤回。
- "$\beta_1/\beta_2$ 是单位"的论证（R5 否定）。
- `attack-split.md` §2.2 引理 L 按原文为假（反例 $\gamma=\omega^2=-1+3z\omega$，$|N|=1$）。
- 失败路线清单：`attack-split.md` §6（F1–F4）、`attack-identity.md`（(I10)）、`attack-number-theory.md` §7、
  `attack-descent.md` §11、`attack-geometric.md` §8。

## 6. 精确缺口（两种等价形式）

**形式 A（碰撞分裂）**：若最大数 $m$ 处有碰撞，则 $\tilde m=R\cdot S$、$\gcd(R,S)=1$、$R,S>1$，
且 $\min(R,S)^4\ge27m+82$（奇；偶为 $18m+13$，已机检）。分解本身给出 $\min(R,S)\le\sqrt{\tilde m}$。
所以猜想等价于证明"碰撞 $\Rightarrow\min(R,S)>\sqrt{\tilde m}$"（矛盾）。注意 `R≠S`（由 gcd(R,S)=1、R,S>1）
已给**严格**的 $\min(R,S)<\sqrt{\tilde m}$，所以这个界本身**等价于猜想**，不是更弱的中间步骤（attack-stack S0/S0′）。
现有下界只有 $\sim m^{1/4}$，**缺口在指数 $1/4$ 与 $1/2$ 之间**；任何 $\min(R,S)\ge m^{1/2+\varepsilon}$ 的界都足够。

**形式 B（有限判据，已机检）**：猜想 $\iff$ 对每个 $R>0$，方程
$K^2-(9R^2-4)J^2=-4R^2$（$K\equiv3RJ\pmod2$）在 $0<J$、$J^2(3R-2)\le R^2$ 内至多一解。
碰撞 $\iff$ 有两条小解 $J_1<J_2$，对应三元组 $(J_i,y_i,m)$，$J_1<J_2\le y_2<y_1\le m/2$，
$3mJ_iy_i=m^2+J_i^2+y_i^2$。

**间隙关系**（lead 推导，形式 B 的直接推论）：记 $a=J_2-J_1$、$b=y_1-y_2$、$S_J=J_1+J_2$、$S_y=y_1+y_2$，则
$$S_J(3mb+2a)=S_y(3ma+2b),$$
故 $b>a$（用到 $J_2\le y_2$；已形式化 `MarkovUniqueness.gap_relation` / `gap_gt`）；窗口的整数形式 $3J_2^2\le m$（$m\ge3$）。

**核心间隙恒等式**（`notes/attack-gap.md`，agent 证明，sympy Gröbner 机检）：记 $\gamma:=J_1y_1-J_2y_2\ge1$，则
$$\gamma(3ma+2b)=S_J(b^2-a^2),$$
故 $(2J_2-1)(b^2-a^2)\ge3ma+2b$，即 $b^2-a^2\ge\frac{3\sqrt3}{2}a\sqrt m$、$b\gtrsim1.62\sqrt a\,m^{1/4}$。
另有 $b=a+1$ 不可能（$b\ge a+2$）、$\delta:=m-3J_1J_2\ge3aJ_2+1$、G9′ 给 $\delta\gtrsim2\sqrt{3m}$、
$(a+b)\mid\gamma(3m-2)$、$a+b\ge4$。
lead 早先的"近边界"启发式（$b=a+1$、$J_1\approx a^2$、$m\approx3a^2(a+1)^2$）**已被推翻**，勿重走。

## 7. 方向排序（下一轮）

1. **小窗口间隙分析**（task-22 已完成一轮）：核心恒等式、G3（$b^2-a^2\ge\frac{3\sqrt3}{2}a\sqrt m$）、
   $b\ge a+2$、G9′、$(a+b)\mid\gamma(3m-2)$ 已得；最小间隙枚举（$a\le3$、$b\le60$）0 配置。
   下一步：把这些界与 R2 平方整除、R4 范数方程、NE-sign、Pell 整性叠加，找无条件矛盾；已形式化 `Gap.lean`。
2. **把必要条件叠加成排除定理**：`attack-stack` 的结论：最小情形 $\tilde m=pq$ **不是更小的子问题**
   （排除 ω=2 碰撞 ⟺ 缺口在 ω=2 成立）；大小界（区间界 + mod-48/96）排除不了最小情形（2,353 个幸存），
   NE-sign 灭掉 p≤200 的全部 198 个幸存者。缺口定位：需要 $\mathfrak p^4$ 约化生成元系数积
   $X_1r_1\ge m/3$ 的下界（类群/约化理论，不是大小估计）。
3. **改进指数**：任何 $\min(R,S)\ge m^{1/2+\varepsilon}$ 的界即证猜想。NC-B（Baragar 型）已证明太弱，不必重复。
4. **形式化**：已完成 `Collision.lean`、`PellDictionary.lean`、`Identity.lean`、`Gap.lean`、`CharRoot.lean`、
   `CharRootUpper.lean`（区间界上下界均为强归纳 + 反射恒等式，全程整数运算）。形式化常能暴露笔记里的隐藏错误
   （本轮已抓到三处：N1' 的 $z'\le x$、N7 的奇性前提、弱界 $382/1000$）。
5. **计算**：检验器已排除 $m\le10^{12}$ 的全部 Markov 数（前提是区间界、NE-sign、C4 三条未形式化引理）；
   继续扩大范围只是证据，不是证明。
6. **文献**：Button 1998/2001、Schmutz 1996、Aigner 2013、Baragar 1996、Zhang 2007 的原文仍待核
   （`literature/classical.md` 标 `[待核]`）。

## 8. 开放子问题（陈述明确，可单独攻击）

- 区间界的 Lean 形式化（多项式形式 $(2u-3z)^2<5z^2\wedge(u+z)^2<2z^2$）。
- N4 补齐 p=2 与 p∤z 的情形。
- `attack-split.md` §2.2 引理 L 的正确版本：非单位本原 $\gamma$（$c,e\ne0$，$|N|>1$）有 $|N|\ge3z-2$。
- G1(4) 的链结构（ε-链唯一最小元、链与最大三元组一一对应）未形式化。
- 缺陷不等式能否在别的窗口给出比 D2 更强的信息（目前结论：不能）。

## 9. 文件索引

- `GOAL.md`：目标与里程碑（M4、M5 已完成）。
- `notes/progress-2026-12-24.md`：本轮逐项记录。
- `notes/attack-*.md`：四条攻击路线；`notes/audit-*.md`：两份证明审计；`notes/review-notes.md`：笔记复核。
- `notes/computation.md`：计算实验（$z\le10^{300}$ 等）。
- `literature/*.md`：经典、近期、代码与论坛。
- `evidence/`：`lake build` 与 `#print axioms` 的实际输出。
