# 审计：Gore《Patterns Within the Markov Tree》声称的唯一性猜想证明（arXiv:2506.04299v2）

任务板：task-13（独立审计 Gore）。审计对象：v2 的 §2 "A Proof of The Uniqueness Conjecture"。
脚本与原始输出：`/tmp/markov-audit-gore/`（Python 3.14.4 + sympy 1.14.0）。

---

## 0 一句话结论

**[定理（本审计证明）]** 该证明不成立，卡在 §2 第 166–167 行（PDF p.6）"these are the *only* solutions"这一步：它把"基线解的一条单位轨道"当成"广义 Pell 方程的全部解"，而由本审计证明的字典定理 **G1**，"只有一条链"**等价于**唯一性猜想本身（对每个 R），不是它的引理。论文实际只证明了"由假定三元组生成的那条链 ⊂ 解集"。表 2 是 Mathematica 数值观察（与已知计算一致），不是证明。

---

## 1 书目与版本

| 项 | 值 | 等级 |
| --- | --- | --- |
| 题名 | Patterns Within the Markov Tree | [已验证] abs 页 `citation_title` |
| 作者 | Robert A. Gore（LaTeX 源 `\author{Robert A. Gore\\Cheyney, PA}`） | [已验证] 源文件第 15 行 |
| arXiv | 2506.04299，math.GM | [已验证] |
| 版本 | v1 2025-06-04 12:45:50 UTC；v2 2025-08-26 14:29:16 UTC（本次审计对象） | [已验证] abs 页 Submission history |
| 篇幅 | PDF 24 页（`pdftotext` 分页）；LaTeX 源 826 行 `Markov_IV.tex` | [已验证] |
| 期刊 / 评议 | 无 journal-ref、无 DOI、无会议；参考文献仅 1 条（Quanta Magazine 2023 的科普文章） | [已验证] 源文件第 818–820 行 |
| 源文件 | `https://arxiv.org/e-print/2506.04299v2` → `/tmp/markov-audit-gore/src/Markov_IV.tex`；PDF `https://arxiv.org/pdf/2506.04299v2` | [已验证] |

**章节编号更正**：证明所在章节在 LaTeX 源中是第 2 个 `\section`（第 132 行 `\section{A Proof of  The Uniqueness Conjecture}`），PDF 目录同样标 "2 A Proof of The Uniqueness Conjecture"（p.5 起）。任务说明中的"§3"与 v2 不符（论文后文把别处交叉引用成 "Section 3.2/3.3"，对应的其实是第 4 节）。下文一律称 **§2**。

---

## 2 主定理的原文精确陈述

**[已验证]** 论文**没有任何 theorem / lemma 环境**（源文件里搜不到 `\begin{theorem}`），主定理是散文句：

- 摘要（第 21 行）：
  > "Analysis of this Pell equation leads to the resolution of the Uniqueness Conjecture."
- §2 结论（第 207–210 行，PDF p.7）：
  > "Thus, the Fr\"obenius Uniqueness Conjecture, which postulates that the region number of a *Markov triplet* determines the remaining values of that triplet, is true. This statement follows from the analysis of the full Pell equation, $V[\{x,R,z\},n+1] ^2 - D(R) ~U[\{x,R,z\},n+1] ^2 = - (2R)^2$, not the above, more dramatic, *Mathematica* analysis since the table could have been created by sorting the $n = \{...~-3, -2, -1, 0, 1, 2~ ...\}$ values of $U[\{x, R, z\}, n+1]$."

其中 "region number" 的定义（第 29 行）：

> "define $R$ with $R>x$ and $R>z$ as the region number of triplet $\{x, R, z\}$"

即 R = 三元组的最大元。**[已验证]** 故该陈述与 `GOAL.md` 的 `markov_uniqueness`（按 $c\le b\le a$ 排序后最大数决定另两个）等价。

---

## 3 §2 证明结构地图

| 步 | 内容（LaTeX 源行号 / PDF 页） | 状态 |
| --- | --- | --- |
| S0 | Fibonacci 类比：$L_n^2-5F_n^2=4(-1)^n$ 的解恰为 $(L_n,F_n)$（137 / p.5） | 已知定理，正确 |
| S1 | 定义 $U[\{x,R,z\},n+1]=zU_{n+1}(3R,1)-xU_n(3R,1)$，$V[\{x,R,z\},n+1]=zV_{n+1}(3R,1)-xV_n(3R,1)$（141–143 / p.5） | 定义 |
| S2 | 恒等式 $V^2-D(R)U^2=-(2R)^2$，$D(R)=(3R)^2-4$（145–154 / p.5–6） | **正确**；且与 Markov 方程**等价**（L1） |
| S3 | "单位剩余 Pell 方程 $k^2-Dl^2=1$ 的最简解是 $\frac12\{3R,1\}$"（159–162 / p.6） | **字面错误**（半整数），可修补（L2） |
| S4 | 轨道公式 $(X_m+\sqrt D\,Y_m)=\varepsilon^m(X_0+\sqrt D\,Y_0)$ 给出基线解 $(3Rz-2x,\,z)$ 所在的链（163–165 / p.6） | **正确**（L3） |
| S5 | "这些就是**全部**解"：$K^2-D(R)J^2=-(2R)^2 \iff K=V[\{x,R,z\},n+1],\ J=U[\{x,R,z\},n+1]$（166–167 / p.6） | **未证；等价于猜想**（L4、G1） |
| S6 | Mathematica 观察："R 是 Markov 数 $\iff$ 有解；两个最小解 J 恰是 x 和 z"（175–178 / p.7）+ 表 2（182–205 / p.7） | 数值观察；第一句其实可证（G2），第二句是唯一性的推论 |
| S7 | 结论（207–210 / p.7） | 依赖 S5，不成立 |

依赖关系：S7 ← S5 ← {S2, S3, S4}。**S2–S4 只给出"基线轨道 ⊂ 解集"；S5 是从"⊂"跳到"="。**

---

## 4 关键引理逐条核验

### L1（恒等式 S2）：正确，但与 Markov 方程等价，不含新信息

**[已验证]** `python3 /tmp/markov-audit-gore/verify_pell_identity.py`（sympy，符号 $x,z,R$，$n=-4..6$）：

```
  n=-4: V^2 - D U^2 - 4(x^2+z^2-3Rxz) = 0
  ...
  n= 6: V^2 - D U^2 - 4(x^2+z^2-3Rxz) = 0
  ALL ZERO: True
== (1b) hyperbolic form, symbolic n: U_k=sinh(k th)/sinh th, V_k=2 cosh(k th) ==
  n=0: difference = 0   n=1: difference = 0   n=2: difference = 0   n=3: difference = 0
```

math-rigor `verify_identity`（$n=2$ 的显式式）：`proven`，"the difference reduces to zero by simplify"。

**[定理]** 对任意实数 $x,z,R$ 与整数 $n$，
$$V[\{x,R,z\},n+1]^2-D(R)U[\{x,R,z\},n+1]^2=4\,(x^2+z^2-3Rxz).$$
手算：$V=2z\cosh((n+1)\theta)-2x\cosh(n\theta)$，$U=(z\sinh((n+1)\theta)-x\sinh(n\theta))/\sinh\theta$，$D=4\sinh^2\theta$，故
$V^2-DU^2=4[z^2+x^2-2xz\cosh\theta]=4(x^2+z^2-3Rxz)$。∎

所以 "Pell 方程"就是 Markov 方程的改写：它不提供独立于 Markov 方程的约束。

### L2（单位 S3）：字面错误，可修补

原文："the simplest solution to the unit residual Pell equation $k_{n}^2 - D(R)~l_{n}^2=1$ is $\{k_0, l_0\}=\frac{1}{2}\{3R,1\}$"。

**[已验证]** $(3R/2)^2-D(1/2)^2=1$ 对所有 R 成立，但 $(3R/2,\,1/2)$ **永远不是整数对**（$l_0=1/2$）。同脚本输出：

```
R=   2 D=      32: smallest integer solution (17, 3) = eps^2
R=   5 D=     221: smallest integer solution (1665, 112) = eps^3
R=  13 D=    1517: smallest integer solution (29601, 760) = eps^3
R=  34 D=   10400: smallest integer solution (5201, 51) = eps^2
R= 194 D=  338720: smallest integer solution (169361, 291) = eps^2
```

正确表述：$\varepsilon=(3R+\sqrt D)/2$ 是相应二次序的基本单位（代数整数，范数 1），且它把整数解格映为整数解（奇偶性，见 G1(iv)）。这是措辞 / 严格性问题，**不是**主缺口。

### L3（轨道 = 序列 S4）：正确

**[已验证]** 对 max ≤ 10^6 的全部 40 个 Markov 三元组、$m=-5..5$：在 $\mathbb Q(\sqrt D)$ 中精确计算 $\varepsilon^m(X_0+\sqrt D\,Y_0)$，与 $(V[\{x,R,z\},m+1],U[\{x,R,z\},m+1])$ 逐项相等；$U[\cdot,n]$ 全为正；$\{R,U[\cdot,n+1],U[\cdot,n]\}$ 都是 Markov 三元组。`failures: 0`。

### L4（"只有这些解" S5）：**未证**，且等价于唯一性猜想

原文（第 155–167 行，PDF p.6）：

> "Now, one can prove that $V[\{x,R,z\},n+1]$ and $U[\{x,R,z\},n+1]$ are the *only* solutions to this Pell equation by choosing a convenient baseline solution to $\mathbf{X}_{n}^2 - D(R) \mathbf{Y}_{n}^2=- (2R)^2$ as $\{\mathbf{X}_0, \mathbf{Y}_0\} = \{V[\{x,R,z\},1], U[\{x,R,z\},1]\}$ and by noting that the simplest solution to the unit residual Pell equation $k_{n}^2 - D(R)~ l_{n}^2=1$ is $\{k_0, l_0\}=\frac{1}{2}\{3R,1\}$. Thus, the set of solutions to the Pell equation, $\mathbf{X}_{m}^2 - D(R) \mathbf{Y}_{m}^2=- (2R)^2$, (referenced to the baseline solution) is given by $(\mathbf{X}_m + \sqrt{D(R)} ~\mathbf{Y}_m) = (k_0+\sqrt{D(R)} ~l_0)^m ~(\mathbf{X}_0+\sqrt{D[R]}~\mathbf{Y}_0)$. Since the results, $\{\mathbf{X}_m, \mathbf{Y}_m\}$, have the same recurrence kernels, generating functions, and values as $\{V[\{x,R,z\},m+1], ~U[\{x,R,z\},m+1]\}$ respectively, these are the *only* solutions: $\mathbf{K} ^2 - D(R) ~\mathbf{J} ^2 = - (2R)^2$ is true *if and only if* $\mathbf{K} = V[\{x,R,z\},n+1]$ and $\mathbf{J} = U[\{x,R,z\},n+1]$."

**逻辑缺口**：广义 Pell 方程 $X^2-DY^2=N$（$|N|>1$）的解集一般是**若干条**单位轨道的并；这段话只证明了"基线解的那条轨道 = 序列函数"（L3），没有对任意解做约化，也没有排除其它轨道。括号里的 "(referenced to the baseline solution)" 本身就承认它只描述了一条轨道。要使 S5 成立，必须证明每条链的最小元都落在 $0<J\le R/\sqrt{3R-2}$ 内且该区间只有一个解——由 G1(v) 这恰好就是猜想本身。

**[已验证]** 推理形式在**同一判别式族** $D=9R^2-4$（$\varepsilon$ 作用）上就不成立：

```
K^2 - 221 J^2 = -3500 (same D as R=5): reduced reps = [(6, 4), (45, 5)]  #chains = 2
   chain of (6,4):  J = [4, 27, 33, 401, 491, 5988, 7332]
   chain of (45,5): J = [5, 15, 60, 220, 895, 3285]
   brute-force solutions J<=10^5: [4, 5, 15, 27, 33, 60, 220, 401, 491, 895, 3285, 5988, 7332, 13365, 49055, 89419]
   all of them are in the two chains: True
```

（`python3 /tmp/markov-audit-gore/minicheck.py`；两条链不交；$J=1,2,3$ 时 $221J^2<3500$ 不是解，所以 4 与 5 分别是两条链的最小元。）同类例子：$K^2-32J^2=-476$（R=2 的 D）两条链 $\{4,9,15,50,86,\dots\}$、$\{5,6,24,31,139,\dots\}$；$K^2-1517J^2=-24236$（R=13 的 D）两条链。

**[已验证]** math-rigor `find_counterexample`：断言"所有 $0<J\le1000$ 的解都在链 A"，判定 `refuted`，反例 $(K,J)=(890,60)$（$890^2-221\cdot60^2=-3500$；$J=60$ 在链 B）。

### L5（表 2 / Mathematica S6）：数值观察，不是证明

**[已验证]** 表 2 的 12 行全部被"单链"精确复现（`pell_chains.py` (E) 段，`matches Table 2: True` ×12）。这与"唯一性至今无反例"一致，不构成证明。论文自己也说结论"不依赖" Mathematica 分析（第 209–210 行）——但去掉 S5 后剩下的只有数值观察。

---

## 5 解集结构：Pell–Markov 字典（本审计证明）

**[定理 G1]** 设 $R\ge1$，$D=9R^2-4$，$\varepsilon=(3R+\sqrt D)/2$。

1. 若 $(K,J)\in\mathbb Z^2$，$J>0$，$K^2-DJ^2=-4R^2$，则 $K\equiv3RJ\pmod2$；$x_\pm=(3RJ\pm K)/2$ 是正整数，$x_++x_-=3RJ$，$x_+x_-=R^2+J^2$，且 $(x_\pm,R,J)$ 都是 Markov 三元组。
2. 反之，若 $(x,R,J)$ 是 Markov 三元组（$x,R,J>0$），则 $(3RJ-2x,\,J)$ 是解。
3. 正解 $J$ 的集合 = 含 R 的所有 Markov 三元组中除 R 以外的元素。
4. $\varepsilon$ 把整数解映为整数解；每条链（ε-轨道，符号与共轭视为同一）有唯一最小元 $J_0$，且 $0<J_0\le R/\sqrt{3R-2}$；链与"以 R 为最大元的 Markov 三元组"一一对应：$(K_0,J_0)\mapsto(J_0,\ R,\ (3RJ_0-K_0)/2)$。
5. **推论**："方程只有一条链" $\iff$ "R 恰为一个 Markov 三元组的最大元"。

**证明**（手算；关键步骤机检见 §8）：

(1) 奇偶：R 偶 $\Rightarrow D\equiv0\pmod4\Rightarrow K$ 偶；R 奇 $\Rightarrow K^2\equiv J^2\pmod2\Rightarrow K\equiv J\equiv3RJ$。$|K|<3RJ$ 给出 $x_\pm>0$。代数：
$$4\bigl(x_+^2+R^2+J^2-3x_+RJ\bigr)=(3RJ+K)^2+4R^2+4J^2-6RJ(3RJ+K)=K^2-(9R^2-4)J^2+4R^2=0.$$
（math-rigor `verify_identity`：`proven`。）$x_++x_-=3RJ$，$x_+x_-=(9R^2J^2-K^2)/4=R^2+J^2$。

(2) 同一恒等式反向：$K=3RJ-2x$ 时 $K^2-DJ^2=4(x^2+R^2+J^2-3xRJ)=0$。

(3) 由 (1)(2)（K 的两个符号对应两个 Vieta 伙伴）。

(4) $\varepsilon\cdot(K+J\sqrt D)=\frac{3RK+DJ}{2}+\frac{K+3RJ}{2}\sqrt D$，由 (1) 的奇偶性为整数。记 $\alpha=K+J\sqrt D$。轨道上 $|Y|$ 互不相同（若 $|Y_m|=|Y_{m'}|$，则 $\varepsilon^m\alpha=\pm\varepsilon^{m'}\alpha$，给出 $\varepsilon^{m-m'}=\pm1$；或 $\varepsilon^m\alpha=\pm\varepsilon^{-m'}\bar\alpha$，给出 $\varepsilon^{m+m'}=\pm\bar\alpha/\alpha$，而 $|\bar\alpha/\alpha|=1$；两种情形都迫使 $m=m'$），且随 $|m|\to\infty$ 趋于无穷，故最小元存在唯一。设 $(K_0,J_0)$ 为最小元（取 $K_0>0$）。$\varepsilon^{-1}(K_0+J_0\sqrt D)$ 的 $\sqrt D$ 系数为 $J'=(3RJ_0-K_0)/2\in\mathbb Z$，由最小性 $|J'|\ge J_0$。若 $J'\le-J_0$ 则 $K_0\ge(3R+2)J_0>\sqrt D\,J_0>K_0$，矛盾；故 $J'\ge J_0$，即 $K_0\le(3R-2)J_0$。代入 $K_0^2=DJ_0^2-4R^2$ 得 $(12R-8)J_0^2\le4R^2$，即 $J_0\le R/\sqrt{3R-2}$。（这两步经 `logic_entails` 机检：`proven`。）

链与最大三元组的一一对应，用 Markov 树的标准结构（Markov 定理 + 递降）：含 R 的三元组在树中分成若干条互不相交的路径，每条路径恰经过一个以 R 为最大元的三元组。理由：若 R 不是最大元，则父三元组仍含 R（排序 $(a,b,c)$ 的父为 $(a,b,3ab-c)$，保留了 $a,b$），且恰有一个子三元组含 R（两个子是 $(b,c,3bc-a)$ 与 $(a,c,3ac-b)$；$R=a$ 时只有后者含 R，$R=b$ 时只有前者含 R）；若 R 是最大元，则两个子三元组都含 R。沿一条路径，相邻的非 R 元素满足 $a_{m-1}+a_{m+1}=3Ra_m$，对应解 $(a_{m+1}-a_{m-1},\,a_m)$ 在 ε 作用下依次变为 $(a_{m+2}-a_m,\,a_{m+1})$，所以一条路径的非 R 元素恰是一条 ε-链。于是链 ↔ 路径 ↔ 最大元为 R 的三元组；链的最小元 $J_0$ 与次小元 $t=(3RJ_0-K_0)/2$ 正是该三元组的 $x\le z$（其余元素 $\ge\min(3Rx-z,\,3Rz-x)>z$，因为 $3Rx\le2z$ 会给出 $x<1$）。

(5) 由 (3)(4)。∎

> **补充（2026-12-24，lean-gore 形式化时发现）**：有限判据 G1′ 的"小解 ⟺ 最小元"**不需要 Markov 树**，
> 可初等证明：小解界迫使 $J\le R$ 且 $\min(x_-,x_+)\le R$，故 $(\min,J,R)$ 已是以 $R$ 为最大元的三元组；
> 若 $\min<J$，则 $R^2-J^2(3R-2)=(\min-J)(3JR-\min-J)<0$，与小解界矛盾。已在 Lean 中机检：
> `min_of_small_pell`、`maxTriple_iff_small_pell`、`markovUniquenessConjecture_iff_small_pell_unique`
> （`lean/MarkovUniqueness/PellDictionary.lean`）。因此 G1′ 现在是完整的机检等价，不只易方向。

**[定理 G1′（有限判据）]** R 的唯一性 $\iff$ 方程 $K^2-(9R^2-4)J^2=-4R^2$ 在 $0<J\le\lfloor R/\sqrt{3R-2}\rfloor$ 内恰有一个解。这是"每个 R 一个有限检验"，不是证明。

**[定理 G2（论文的 Mathematica 观察之一其实可证）]** 方程有解 $\iff$ R 是 Markov 数。证明：有解 $\Rightarrow$ 由 G1(1) 得含 R 的三元组；若 R 不是其最大元，则父三元组仍含 R（排序 $(a,b,c)$ 的父为 $(a,3ab-c,b)$，含 $a,b$），沿树下降到根即得最大元为 R 的三元组。反向由 G1(2)。∎（用到 Markov 定理"所有解都在树上"。）

**数值核验**（命令见 §8）：

- [已验证] `pell_chains.py` (C)：$R\in\{1,2,5,13,29,34,89,169,194,233,433,985,1325,2897,6466,7561\}$，$J\le10^6$ 的全部解（暴力枚举）都落在唯一的链里，`equal: True` ×16。
- [已验证] `pell_chains.py` (D)：$R\le10^7$ 的全部 56 个 Markov 数，链数 = 最大元为 R 的三元组数，`mismatches: 0`；链数最大值为 1，`#R with >1 chain: 0`。
- [已验证] `pell_chains.py` (B)：$R\le10^5$ 的全部非 Markov 数无解（`[]`）。
- [已验证] `dictionary_check.py`：(a) 解 ⇒ 三元组，232 次检验 0 失败；(b) 三元组 ⇒ 解，336 次检验 0 失败；(c) 解集 = 含 R 三元组的非 R 元素，40 个 R 中 39 个一致，唯一不一致是 R=1 的奇异三元组 $(1,1,1)$（"非 R 元素"按集合定义不含 1，而 $J=1$ 是解）；(d) 链数 = 最大三元组数，56 个 R，0 处不一致。
- [已验证] 与仓库 `notes/computation.md` 的独立结果一致：$\le10^6$ 有 40 个 Markov 数，$\le10^7$ 有 56 个。

---

## 6 第一个错误 / 未证步骤

**[定理（本审计）]** 第一个**未证**步骤 = **S5**（LaTeX 源第 166–167 行，PDF p.6）：

> "Since the results ... have the same recurrence kernels, generating functions, and values as ..., these are the *only* solutions"

- 缺口类型：**把"一条轨道 ⊂ 解集"当成"解集 = 一条轨道"**（分类遗漏 + 循环）。前一句只说明轨道与序列函数重合，不排除其它轨道。
- 该步"要成立需要什么"：需要证明该方程每条链的最小元都落在 $0<J\le R/\sqrt{3R-2}$ 内，且该区间内恰有一个解。由 G1(5)，这等价于"R 只是一个三元组的最大元"，即唯一性猜想本身。

**[已验证]** 第一个**字面错误** = S3（第 159–162 行）：$\frac12\{3R,1\}$ 不是整数解（L2）。可修补，不影响主结论。

**[已验证]** 量词错位：论文只验证"由给定三元组 $(x,R,z)$ 生成的那条链"，从未讨论"以 R 为最大元的其它三元组"对应的链；表 2 列的是 Mathematica 排序后的解，隐含假定它们全在一条链上。

---

## 7 可修补性

- **[定理]** **标准 Pell 理论补不上**：它给出"解集 = 有限条轨道的并"和约化界（G1(4)），但不给轨道条数；这里条数就是最大元为 R 的三元组个数。要把条数定为 1，等价于证明猜想。
- **[已验证-原文（据 `literature/classical.md` §3.4、F5 行）]** 已知部分结果（$p^k$、$2p^k$ 唯一：Zhang 2007 Thm 1，Aigner Cor. 3.20）正是"单链"在特殊 R 下已被证明的版本；Zhang 的证明用 Frobenius 同余关系、Farey 斜率参数化与 Markov 矩阵。**[推断]** 它们不是 Pell 方程解集理论的形式推论。Button 1998 / Schmutz 1996 的书目已核实，内容本审计未读（`literature/classical.md` 标 `[待核]`）。
- **[待验证]** 需要的新事实：一个能排除"第二个约化代表"的论证（等价于排除第二个最大三元组）。本仓库的下降 / 模方法 / 素因子路线目前都卡在同一处（见 `notes/attack-*.md`）。
- **结论**：缺口即整个问题，不可用已知定理补上。
- 论文中确实成立、可留作"已核实的正确观察"的部分：恒等式 L1（但与 Markov 方程等价）、轨道公式 L3、序列函数与表 2 的数值观察（与已知计算一致）、G2 的可证观察。它们不构成证明。

---

## 8 结论

**[定理（本审计）]** **该证明不成立，卡在 §2 第 166–167 行（PDF p.6）"这些是全部解"：该断言未证，且由字典定理 G1 与唯一性猜想等价；论文实际只证明了"由假定三元组生成的那条链是解集的一部分"。**

---

## 附录 A：命令与输出

脚本（`/tmp/markov-audit-gore/`）：

```bash
python3 /tmp/markov-audit-gore/verify_pell_identity.py   # L1, L2, L3
python3 /tmp/markov-audit-gore/pell_chains.py            # L5, G1 数值核验 (B)(C)(D)(E)
python3 /tmp/markov-audit-gore/dictionary_check.py       # G1 (a)-(d)
python3 /tmp/markov-audit-gore/multi_chain_examples.py   # L4 的两链例子（多个 R）
python3 /tmp/markov-audit-gore/minicheck.py              # 自包含最小复现
```

自包含最小复现（`minicheck.py` 的核心，可直接粘贴运行）：

```python
from math import isqrt
def is_sq(t):
    if t < 0: return False
    r = isqrt(t); return r*r == t
def chains(R, Jmax=10**6, N=None):
    """约化代表（每条链一个）+ 各链在 J<=Jmax 内的全部元素；N 缺省为 -4R^2"""
    D = 9*R*R - 4; N = -4*R*R if N is None else N
    B = isqrt((-N) // (4*(3*R - 2)))          # 约化界 floor(sqrt(|N|/(4(3R-2))))
    out, reps = set(), []
    for J in range(1, B + 1):
        if is_sq(D*J*J + N):
            K = isqrt(D*J*J + N); reps.append((K, J))
            t = (3*R*J - K)//2                 # 链上次小元
            for a, b in ((J, 3*R*J - t), (t, 3*R*t - J)):
                while a <= Jmax:
                    out.add(a); a, b = b, 3*R*b - a
    return reps, out
def brute(R, Jmax=10**6, N=None):
    D = 9*R*R - 4; N = -4*R*R if N is None else N
    return {J for J in range(1, Jmax+1) if is_sq(D*J*J + N)}
for R in (1, 2, 5, 13, 29, 34, 89, 169, 194, 233, 433, 985, 1325, 2897, 6466, 7561):
    reps, ch = chains(R); b = brute(R)
    print(f"R={R:5d}: reduced reps={reps} #chains={len(reps)} solutions J<=10^6: {len(b)} "
          f"single chain covers all: {ch == b}")
```

`minicheck.py` 输出（节选）：

```
R=    5: reduced reps=[(11, 1)]  #chains=1  solutions J<=10^6: 11  single chain covers all: True
R=  194: reduced reps=[(2884, 5)]  #chains=1  solutions J<=10^6: 4  single chain covers all: True
R= 7561: reduced reps=[(294491, 13)]  #chains=1  solutions J<=10^6: 3  single chain covers all: True
K^2 - 221 J^2 = -3500 (same D as R=5): reduced reps = [(6, 4), (45, 5)]  #chains = 2
```

`pell_chains.py` 输出（节选）：

```
== (E) paper Table 2 vs the single chain generated from the reduced representative ==
  R=    5 bound=  1 reduced=[(11, 1)] chain[:6]=[1, 2, 13, 29, 194, 433] matches Table 2: True
  R= 7561 bound= 50 reduced=[(294491, 13)] chain[:6]=[13, 194, 294685, 4400489, 6684339842, 99816291793] matches Table 2: True
== (D) #chains(R) vs #Markov triples with largest element R, all R <= 10^7 ==
  Markov numbers R <= 10^7: 56; mismatches between #chains and #max-triples: 0
  max over R of #chains: 1; #R with >1 chain: 0
== (B) non-Markov R <= 10^5: the equation has no solution at all ==
  R <= 10^5 that are not Markov numbers but give a solution: []
```

## 附录 B：math-rigor 机检记录

| 调用 | 断言 | 判定 |
| --- | --- | --- |
| `verify_identity` | L1（$n=2$ 的显式恒等式，符号 $x,z,R$） | `proven`（"the difference reduces to zero by simplify"） |
| `verify_identity` | G1(1) 的代数恒等式（符号 $K,J,R$） | `proven` |
| `verify_forall` | R=5：$0<J\le50$ 的解恰为 $\{1,2,13,29\}$ | `proven`（"refuted the negated goal with z3"） |
| `find_counterexample` | $K^2-221J^2=-3500$ 的解全在链 A | `refuted`，$(K,J)=(890,60)$ |
| `logic_entails` | $J'=(3RJ_0-K_0)/2,\ J'\ge J_0 \Rightarrow K_0\le(3R-2)J_0$ | `proven` |
| `logic_entails` | $K_0^2=DJ_0^2-4R^2,\ K_0\le(3R-2)J_0,\ K_0\ge0,\ J_0>0,\ R\ge1 \Rightarrow J_0^2\le R^2/(3R-2)$ | `proven` |

## 附录 C：原始材料

- LaTeX 源：`/tmp/markov-audit-gore/src/Markov_IV.tex`（826 行；§2 = 第 132–213 行）
- PDF 文本：`/tmp/markov-audit-gore/gore.txt`（§2 = p.5–7）
- abs 页：`/tmp/markov-audit-gore/abs.html`
- 链接：<https://arxiv.org/abs/2506.04299>，<https://arxiv.org/pdf/2506.04299v2>，<https://arxiv.org/e-print/2506.04299v2>
