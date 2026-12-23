# notes/attack-geometric.md —— 几何与代数路线（task-7，agent: attack-geometric）

日期：2026-12-24。脚本与文献缓存：`/tmp/markov-attack-geometric/`（`scripts/`、`lit/`）。
每条断言行首标 `[定理]` / `[已验证(命令)]` / `[待验证]` / `[猜想]`；另用
`[已核实-原文]`（读过 LaTeX 源或 PDF 抽取文本）、`[已核实-摘要]`（只核实书目/摘要）、`[待核]`（仅二手引用）标出处等级。

> **总纲：本文件不包含任何证明猜想的成果。** 下面每条路线都停在「等价表述 / 已知定理 / 精确缺口」。
> 最强的已知正面结果是**密度型**的（非唯一最大数密度为零），不是逐点结论。

---

## 0. 结论摘要

| 路线 | 给出什么 | 闭合可能性 | 卡在哪 |
| --- | --- | --- | --- |
| 1 Fricke–Vogt / 迹 / Farey 树 | 猜想的精确等价表述：标签映射 $p/q\mapsto m_{p/q}$ 在基本域上单射 | 中 | 与原猜想等价；迹的乘法递推只给恒等式，不给单射性 |
| 2 cluster algebra | 精确等价表述：每个 cluster 变量 $x>2$ 恰标号交换图的一条约 | 低 | exchange relation 就是 Vieta 对合；cluster 代数工具管不到「最大元」这个序 |
| 3 双曲 / Teichmüller / 长度谱 | **最干净的等价表述**（McShane–Parlier 2008）：模环面「等长 $\Rightarrow$ 等距」；已有密度定理 | 中 | 渐近方法给不出显式截断；逐点版需要「稳定范数碰撞集为空」 |
| 4 算术张量几何（ATG） | **对 Markov 方程零提及** | 无 | 没有接口 |
| 5 tropical | 热带极限是 Euclid 树；文献只给「近似找反例」的方法 | 低 | 极限常数 $q$ 未知、逼近误差不可控（作者自述） |
| 附 Riedel 的幂零矩阵证明声明 | 一份未发表、未经审稿的证明声明 | 未知 | 我未审完；不可当作证明 |

---

## 1. 路线 1：Fricke–Vogt 特征簇 / $\mathrm{SL}_2(\mathbb Z)$ 迹 / Farey 树

### 1.1 精确对象与出处

- `[已核实-原文]` Fricke 迹恒等式：$A,B\in\mathrm{SL}_2(\mathbb C)$ 时
  $\operatorname{tr}^2A+\operatorname{tr}^2B+\operatorname{tr}^2(AB)=\operatorname{tr}(A)\operatorname{tr}(B)\operatorname{tr}(AB)+\operatorname{tr}([A,B])+2$；
  取 $\operatorname{tr}([A,B])=-2$（尖点环面）即得 **Markoff–Fricke 方程** $t^2+t'^2+t''^2=tt't''$。
  出处：R. Hines, *An infinite product on the Teichmüller space of the once-punctured torus*, arXiv:2001.05557v3, §1
  （`/tmp/markov-attack-geometric/lit/2001.05557/teichprod.tex` 第 64、90–100 行）；McShane–Parlier（arXiv:math/0701835）亦用同一恒等式。
- `[已核实-原文]` **模环面** = $\Gamma'\backslash\mathbb H$，$\Gamma'=[\mathrm{PSL}_2(\mathbb Z),\mathrm{PSL}_2(\mathbb Z)]$，
  在 $\mathrm{PSL}_2(\mathbb Z)$ 中指数 6、自由群 $F_2$（W. Y. Chen, hexagon:2610.00281v2, §1.3）。
  它是唯一性猜想对应的「最大对称」环面，对应迹三元组 $(3,3,3)$。
  Hines §1 给出的生成元：
  $$M_{0/1}=\begin{pmatrix}5&2\\2&1\end{pmatrix},\qquad M_{1/1}=\begin{pmatrix}2&1\\1&1\end{pmatrix},$$
  递推（Stern–Brocot / Farey 树）：若 $p'/q'<p''/q''$ 为 Farey 邻（$p''q'-p'q''=1$），$p/q=(p'+p'')/(q'+q'')$，则
  $$M_{p/q}=M_{p'/q'}M_{p''/q''},\qquad t_{p/q}:=\operatorname{tr}(M_{p/q})=3\,m_{p/q}.$$
  同源第 104 行原话：Frobenius 的老问题即「Markoff 三元组的最大坐标是否唯一决定三元组，
  **换言之上面这些矩阵 $M_{p/q}$ 的迹是否重复**」。
- `[已核实-原文]` W. Y. Chen（hexagon:2610.00281v2）Lemma 2.1(c) 给出**另一套归一化下的精确双射**：
  令 $S=\{(p,q)\in\mathbb R^2:0\le 2p\le q\}$（斜率 $p/q\in[0,1/2]$ 的扇形，是二面体群 $K$（12 阶）作用的基本域），
  则 $v\mapsto$「$v$ 与其两个 Farey 父母的标签组成的排序三元组」是
  $\mathbb Z^2_{\mathrm{prim}}\cap S$ 到排序 Markov 三元组集合的**双射**，且**三元组的最大坐标就是 $m(v)$**；
  其中 $m(v)$ 满足长度公式 $N(v)=2\operatorname{arcosh}(3m(v)/2)$。
  → `[推断]` 两套归一化（Hines 用 $[0,1]$，Chen 用 $[0,1/2]$）只差 Farey 树的一个自同构（根边选 $(0/1,1/1)$ 还是 $(0/1,1/2)$）；
  我只核对了两边的小例子（Hines：$m_{1/2}=5$；Chen：$(1,2)\mapsto(1,1,2)$、$(0,1)\mapsto(1,1,1)$），没有做一般证明。
- `[已核实-摘要]` C. Series, *The geometry of Markoff numbers*, Math. Intelligencer 7 (1985), no. 3, 20–29（Chen 书目 [Ser85]）；
  H. Cohn, *Approach to Markoff's minimal forms through modular functions*, Ann. of Math. (2) 61 (1955), 1–12；
  H. Cohn, *Representation of Markoff's binary quadratic forms by geodesics on a perforated torus*, Acta Arith. 18 (1971), 125–136。
  **我没有读到 Series 原文**；本节结论只依赖 Hines 与 Chen 的原文。
- `[待核]` Aigner, *Markov's theorem and 100 years of the uniqueness conjecture*, Springer 2013：Cor. 3.20（p.59，$p^k$ 与 $2p^k$ 型唯一）
  与 Prop. 4.21（$5p^k$ 型）——只经 OEIS A386894 注释与 Hines 第 460 行二手核实，未读原书。
- `[已核实-摘要]` 素数幂唯一性：P. Schmutz, Math. Ann. 305 (1996) 191–203；J. O. Button, J. Lond. Math. Soc. (2) 58 (1998)；
  M. L. Lang–S. P. Tan, arXiv:math/0508443 = Geom. Dedicata 129 (2007) 15–22；Y. Zhang, arXiv:math/0606283 与 Acta Arith. 128 (2007) 295–301。

### 1.2 已检验的预测（脚本）

命令：`python3 /tmp/markov-attack-geometric/scripts/series_traces.py 12`（深度 12）与 `python3 cluster_markov.py`。

- `[已验证(命令)]` 深度 $\le 12$ 的 4097 个 $p/q\in\mathbb Q\cap[0,1]$：所有 $t_{p/q}$ 被 3 整除；
  4095 个相邻三元组的迹满足 $x^2+y^2+z^2=xyz$（0 次违例）；$m_{p/q}$ **两两不同**（纤维大小全为 1）。
- `[已验证(命令)]` **Vieta 递推**：对 510 个 Farey 三角形 $(a,\ a\oplus b,\ b)$（$\oplus$ 为 Farey 和，$a\ominus b$ 为另一公共邻点），
  $m_{a\oplus b}=3m_a m_b-m_{a\ominus b}$，0 次违例。这正是 Markov 树上的 Vieta 对合。
- `[已验证(命令)]` 深度 $\le 14$ 且 $m_{p/q}\le 10^6$ 的取值集合（40 个数）**等于**所有最大元 $\le 10^6$ 的 Markov 三元组的最大元集合。
- `[已验证(命令)]` 小例子（Hines 归一化）：$m_{0/1}=2,\ m_{1/1}=1,\ m_{1/2}=5,\ m_{1/3}=29,\ m_{2/3}=13,\ m_{3/4}=34$。
- `[推断]` **深度截断的局限**：上面的验证只覆盖深度 $\le 14$ 的有理点，不能排除「某个很深的 $p/q$ 的标签是一个小 Markov 数」；
  因此它**不等于**在迹语言下完整验证了 $\le10^6$ 的唯一性。完整的有界验证（三元组语言）见 `cluster_markov.py`。

### 1.3 猜想的迹语言表述

- `[猜想]`（与原猜想等价；**等价性本身 `[待验证]`**：依据是上面的 Vieta 递推 + 「Farey 三角形 $\leftrightarrow$ Markov 树节点」，
  我只做了数值核对，没有写形式化证明）
  $$\text{唯一性猜想}\iff p/q\longmapsto m_{p/q}=\tfrac13\operatorname{tr}(M_{p/q})\ \text{在}\ \mathbb Q\cap[0,1]\ \text{上单射}.$$
  论证骨架：每个 $p/q\in(0,1)$ 是唯一一个 Farey 三角形 $(p'/q',p/q,p''/q'')$ 的「新顶点」，
  由 Vieta 递推，该三角形的标签三元组是 Markov 三元组，且新顶点的标签是三者中最大的；
  反过来每个 Markov 数都是某个三元组的最大元（Markov 树中每条边由其「子节点的最大元」标号）。
- `[已核实-原文]` **不要**把命题写成「在 $\mathbb Q\cup\{\infty\}$ 上单射」：模环面的等距群会把不同斜率映成同一条长度（见 §3），
  只有在基本域上（Chen 的 $S$，或 Hines 的 $[0,1]$）单射才对应「模去对称性之后」的唯一性。
  Hines 第 104 行同样强调「uniqueness property for the length spectrum (**up to automorphisms**)」。

### 1.4 这条路线缺什么

- `[待验证]` 缺的新引理：一个在 $m_{p/q}=m_{r/s}$ 时直接推出 $p/q=r/s$ 的**算术**约束。
  现有工具（Fricke 恒等式、迹多项式、$\mathrm{SL}_2(\mathbb Z)$ 字长）只给恒等式。
- `[待验证]` Leininger, *The length at infinity of the mapping class group*, J. Topol. 6 (2013) 157–180（doi:10.1112/jtopol/jts027）：
  我**没能核实**其精确陈述（arXiv API、zbMATH、Semantic Scholar、arXiv 网页搜索均未取到；检索词见 §9）。
  凭记忆它与「给定交数 $n$ 的最短简单闭曲线是否唯一」及「length at infinity $=1$」有关。
  **在核实之前不要引用其内容**；Chen 2026 的书目里也没有它。

### 1.5 若要形式化，需要 Lean/Mathlib 里的什么

- `[已验证(命令)]` 本机 mathlib v4.36.0（`/mnt/mldata/math/markov-lean/.lake/packages/mathlib/Mathlib`）中：
  有 `LinearAlgebra/Matrix/Trace.lean`、`LinearAlgebra/Matrix/SpecialLinearGroup.lean`、
  `LinearAlgebra/Matrix/ProjectiveSpecialLinearGroup.lean`、`NumberTheory/DiophantineApproximation/ContinuedFractions.lean`、
  `Algebra/ContinuedFractions/`。
- `[已验证(命令)]` **没有** `SternBrocot`、`Farey`、`ClusterAlgebra`、`Hyperbolic`（Teichmüller 仅有 Witt 向量的 Teichmüller 提升）。
- 需要自己写：Stern–Brocot 树（可用连分数替代）、$2\times2$ 矩阵的 Fricke 恒等式（在 `det A = det B = 1` 下是 `ring` 可解的多项式恒等式）、
  递推 $M_{p/q}=M_{p'/q'}M_{p''/q''}$ 与「迹 $/3$ 是整数、满足 Markov 方程」的归纳证明。
  形式化代价：中等（几百行），但**只能得到等价表述，不能得到猜想**。

---

## 2. 路线 2：cluster algebra / 交换化

### 2.1 精确对象与出处

- `[已验证(命令)]` **Markov 箭图的 cluster 代数**：交换矩阵
  $$B=\begin{pmatrix}0&2&-2\\-2&0&2\\2&-2&0\end{pmatrix},\qquad \text{初始 cluster }(1,1,1).$$
  exchange relation 为 $x\,x'=y^2+z^2$，即 $x'=yz-x$（用 $x^2+y^2+z^2=3xyz$ 化简）——**正是 Vieta 对合**。
  脚本 `cluster_markov.py`：最大元 $\le 10^6$ 的 cluster 共 40 个，全部是 Markov 三元组；cluster 变量集合 = Markov 数；交换图 = Markov 树。
- `[已核实-原文]` Chen–Jia, arXiv:2511.03428v2, 第 282 行：「Markov triples are in one-to-one correspondence with clusters of the
  once-punctured torus cluster algebra」（引 Propp、Peng–Zhang、Huang、Lee–Li–Rabideau–Schiffler）。
- `[已验证(命令)]` **术语陷阱**：若用 2 顶点的交换矩阵 $B=\begin{pmatrix}0&2\\-2&0\end{pmatrix}$（无系数 exchange $x x'=y^2+1$）、
  初始 cluster $(1,1)$，则 cluster 变量只有 $1,2,5,13,34,89,233,\dots$（Fibonacci 分支），交换图是一条射线（脚本 `quiver2.py`）。
  所以「Markov 三元组 $\leftrightarrow$ cluster」必须用 3 顶点的 Markov 箭图版本；引用文献时要写清是哪一套。

### 2.2 猜想的 cluster 语言表述

- `[猜想]`（等价性 `[待验证]`，理由同 §1.3：cluster 图 = Markov 树）唯一性猜想
  $\iff$ 每个 cluster 变量 $x>2$ **恰好是某一个 cluster 的最大元**
  $\iff$ 在以 $(1,1,1)$ 为根的交换图里，每个 $x>2$ 恰好标号一条边（$x=2$ 标号 3 条边，$x=1$ 标号 0 条边）。
- 这句话说明：猜想在 cluster 语言里是关于**交换图的标号单射性**，而 cluster 代数的标准定理（Laurent 现象、正性、有限型分类）都不涉及这个序结构。

### 2.3 已知正面结果（蛇图）

- `[已核实-摘要]` BIRS 报告 *Perspectives on Markov numbers*（25w5411, 2025-01；原文 PDF 被 Cloudflare 拦截，只读到检索引擎返回的正文片段）：
  「每个 Markov 数是某个蛇图的完美匹配数」；Lee–Li–Rabideau–Schiffler 证明了**沿斜率在 $-8/7$ 到 $-5/4$ 之间的任意直线，
  Markov 数单调**；Aigner 关于斜率 0 与 1 的猜想作为特例随之成立。
  精确出处（Chen 书目）：K. Lee–L. Li–M. Rabideau–R. Schiffler, *On the ordering of the Markov numbers*, Adv. in Appl. Math. 143 (2023), 102453；
  M. Rabideau–R. Schiffler, *Continued fractions and orderings on the Markov numbers*, Adv. Math. 370 (2020), 107231。
  → 这是「序」方向的真实进展，但**不是**唯一性（单调性 $\ne$ 单射性）。

### 2.4 可检验预测与检验结果

| 编号 | 预测 | 结果 |
| --- | --- | --- |
| C1 | 3 顶点 Markov 箭图的每个 cluster 都是 Markov 三元组 | `[已验证(命令)]` 40/40，$10^6$ 以内 |
| C2 | 2 顶点箭图只给 Fibonacci 分支 | `[已验证(命令)]` cluster 变量 = $1,2,5,13,34,\dots$ |
| C3 | 「每个 cluster 变量恰为 1 个 cluster 的最大元」在 $10^6$ 内成立 | `[已验证(命令)]` 40 个最大元无一重复（只是有界验证，不是定理） |

### 2.5 若要形式化

Mathlib 无 cluster 代数（`[已验证(命令)]` 无 `ClusterAlgebra` 目录）。需要自己定义 mutation、cluster、交换图；
只为了写猜想陈述的话，**直接写「三元组 + Vieta 对合 + 树」更省事**，cluster 语言是纯包装。

---

## 3. 路线 3：双曲几何 / Teichmüller / 长度谱

### 3.1 精确等价表述（最干净的一条，已读原文）

- `[已核实-原文]` G. McShane–H. Parlier, *Multiplicities of simple closed geodesics and hypersurfaces in Teichmüller space*,
  Geom. Topol. 12 (2008), no. 4, 1883–1919（arXiv:math/0701835；源文件 `/tmp/markov-attack-geometric/lit/mp/mp.tex`），
  第 277–380 行：
  - 模环面 $\mathbf M$ 是等距群阶为 12 的唯一尖点环面（保向等距群阶 6）；
  - 若 $(\alpha,\beta,\gamma)$ 两两交于一点，则 $(2\cosh(\ell(\alpha)/2),2\cosh(\ell(\beta)/2),2\cosh(\ell(\gamma)/2))$
    满足 $x^2+y^2+z^2-xyz=0$（迹的归一化，不是 $3xyz$）；
  - **Conjecture（Markoff isometry property）**：「若 $\alpha,\beta$ 是 $\mathbf M$ 上两条等长的简单闭测地线，
    则存在 $\mathbf M$ 的等距把一条映到另一条。」
  - 文中给出**等价性证明**（第 345–380 行）：等长的 $\alpha,\alpha'$ 对应 $A,B,C=AB$ 与 $A',B',C'=A'B'$（换位子迹 $-2$）；
    若原猜想成立，则三个迹分别相等；由 $F_2\to\mathrm{SL}_2(\mathbb R)$ 表示「由 $\operatorname{tr}x,\operatorname{tr}y,\operatorname{tr}xy$
    唯一决定到共轭」（Fricke–Vogt 定理，Chen 引 [Gol09, Theorem A]），存在 $T$ 把 $(A,B,C)$ 共轭到 $(A',B',C')$，
    $T$ 正规化 $G$，故诱导 $\mathbb H\backslash G$ 的等距把 $\alpha$ 映到 $\alpha'$。
  - `[待核]` 该文同一段写「$\mathrm{SL}_2(\mathbb Z)/G\simeq C_2\times S_3$ 是保向等距群」，与它自己「保向等距群至多 6 个」不自洽
    （$C_2\times S_3$ 阶 12）；Chen 与 Doan 用的是「全等距群 12 阶 / 保向 6 阶」。这不影响等价性，但引用该文时不要照抄这一句。
- `[已核实-原文]` N. M. Doan, *Almost all simple lengths are unique up to isometry*, hexagon:2610.00298v1 (2026-10-17), §1.3
  （`/tmp/markov-attack-geometric/lit/doan.txt` 第 128–145 行）复述同一等价性：
  「模环面上简单曲线迹为 $3m$，长度 $2\operatorname{arcosh}(3m/2)$；等距轨道 $\leftrightarrow$ 排序三元组 $a\le b\le c$（$c=m$）；
  Frobenius 唯一性 $\iff$ 模环面上相等的简单长度都能由等距解释」。

### 3.2 已被证伪的推广（失败路线）

- `[已核实-原文]` McShane–Parlier 的 Theorem（`thm:dense`，第 892–935 行）：
  「在具有最大等距群 $C_2\times S_3$ 的单孔环面族 $\mathcal M$ 中，**不**具有 Markoff isometry property 的子集是**稠密**的」；
  且他们提出的「对所有 $\mathcal M$ 中曲面都成立」的推广（Conjecture `conj:generalization`）**被证明为假**。
  → 教训：唯一性猜想只对**模环面本身**（$(3,3,3)$）成立；「对称环面族」的推广是假的。
- `[已核实-原文]` Hines（arXiv:2001.05557 第 104 行）：「This uniqueness property for the length spectrum (up to automorphisms)
  **does not hold for generic tori**, cf. [mcshaneparlier].」

### 3.3 已知正面结果（密度型）

- `[已核实-原文]` W. Y. Chen, *Almost all Markoff numbers are unique*, hexagon:2610.00281v2 (2026)（`/tmp/markov-attack-geometric/lit/chen.txt`）：
  - **Theorem 1.1**：$T(X)-D(X)=o(\log^2X)$，且 $D_2(X)/D(X)\to0$（$T$ = 最大元 $\le X$ 的排序三元组数，$D$ = 不同最大元个数，
    $D_2$ = 重复的最大元个数）。原话：「The proof gives no rate of decay ...; the uniqueness conjecture is the statement that $D_2(X)=0$ for all $X$.」
  - **Lemma 2.1**（基本域双射，见 §1.1）与长度公式 $N(v)=2\operatorname{arcosh}(3m(v)/2)$。
  - **Proposition 3.1(a)（角点公式）**：对原始向量 $u$ 与任意 $h$，
    $$J_N(u;h)=4\,|\det(u,h)|\,\log\coth\!\big(N(u)/2\big),$$
    即稳定范数 $N$（McShane–Rivin 范数）在每个有理方向不可微，跳跃量由 $N(u)$ 决定。
  - **Lemma 4.5**：若 $G\in\mathrm{GL}_2(\mathbb Q)$ 对**所有** $x\in\mathbb R^2$ 满足 $N(Gx)=N(x)$，则 $G\in K$（12 阶二面体群）。
  - **Proposition 4.1**：对每个固定的 $G\in\mathrm{GL}_2(\mathbb Q)\setminus K$，
    $$\#\{v\in\mathbb Z^2_{\mathrm{prim}}:Gv\in\mathbb Z^2_{\mathrm{prim}},\ N(v)=N(Gv)\le L\}=o_G(L^2).$$
- `[已核实-原文]` Doan Thm 1.1 / Cor. 1.2：对任意固定单孔环面 $X$，$E_X(L)=O_X(L)-D_X(L)=o_X(L^2)$；
  模环面 $|K_M|=12$，几乎每个长度层恰有 6 条曲线；模环面情形**就是** Chen 的定理。
  Doan 明说（第 1170–1176 行）：「neither the pointwise Schmutz–Schaller conjecture nor **full Markoff uniqueness** is claimed here.
  The limiting argument gives no explicit convergence rate and **no cutoff above which every length is good**.」

### 3.4 这条路线缺什么（精确缺口）

- `[待验证]` 把 Prop 4.1 的 $o_G(L^2)$ 加强为**空集**，就是完整猜想（这是我对 Chen §4 设置的读法，未逐行验证）：
  $$\forall G\in\mathrm{GL}_2(\mathbb Q)\setminus K,\ \forall v\in\mathbb Z^2_{\mathrm{prim}}\ \text{with }Gv\in\mathbb Z^2_{\mathrm{prim}}:\quad N(Gv)\ne N(v).$$
  理由：两个不同排序三元组有同一最大元 $\iff$ 基本域 $S$ 中两个不同原始向量 $v\ne w$ 满足 $N(v)=N(w)$；
  此时 $w=Gv$（某 $G\in\mathrm{GL}_2(\mathbb Q)$），且 $G\notin K$（否则 $v,w$ 同在一个 $K$-轨道里，与基本域唯一性矛盾）。
- `[待验证]` 可用的分析工具是角点公式：$N(v)=N(w)$ 时两处跳跃量相同。
  已知「跳跃量 + 算术（素因子）」足以处理 $p^k$、$2p^k$、$5p^k$（Hines 第 460 行；Aigner Cor. 3.20、Prop. 4.21），
  但对一般 Markov 数还没有够用的下界。
- `[待验证]` 另一条候选：McShane–Parlier 的「generic 唯一」若要在模环面上变成逐点结论，需要新的刚性定理。

### 3.5 可检验预测

| 编号 | 预测 | 结果 |
| --- | --- | --- |
| H1 | 模环面上等距轨道与排序三元组一一对应 | `[已核实-原文]` Chen Lemma 2.1(c)、Doan §1.3（未自行复算） |
| H2 | 长度层重数几乎处处为 6 | `[已核实-原文]` Doan Thm 1.1（未自行复算） |
| H3 | 「等长 $\Rightarrow$ 等距」在 $10^6$ 内成立 | `[已验证(命令)]` 等价于 `cluster_markov.py` 的有界验证：最大元 $\le10^6$ 的 40 个排序三元组最大元互不相同（注意：§1.2 的深度截断验证只覆盖到深度 14 的有理点） |
| H4 | 对称环面族的推广成立 | `[已核实-原文]` **已被证伪**（McShane–Parlier `thm:dense`） |

### 3.6 若要形式化

Mathlib 无双曲几何（`[已验证(命令)]` 无 `Hyperbolic` 目录）。可形式化的只有**迹坐标**部分：
`Matrix.SpecialLinearGroup`、`Matrix.trace`，以及「$\operatorname{tr}=3m$」的代数恒等式。
McShane–Parlier 的等价性还需要 Fricke–Vogt 定理（$F_2$ 的不可约表示由三个迹唯一决定到共轭），
这在 Mathlib 里没有，需要自己证（对 $2\times2$ 矩阵是可做的，但工作量不小）。
Teichmüller 空间、长度谱、McShane 恒等式都不在可及范围内。

### 3.7 组合重述（Fisac 2025）——最「可算」的一条等价表述

- `[已核实-原文]` D. Fisac, *Markov's conjecture on integral necklaces*, arXiv:2501.15550v2 = Bull. Lond. Math. Soc. 57 (2025), no. 12, 4122–4131
  （源文件 `/tmp/markov-attack-geometric/lit/fisac/main.tex`）：
  - $\mathcal N$ = 正整数的**原始小变差项链**（循环类；任意两个等长循环块的和相差 $\le1$）；由「块长为 1 的条件」知只含两个相邻整数 $m,m+1$。
  - 双射（[FL24, Prop. 2.8]）：$\mathcal N\leftrightarrow\{(x,y,m)\in\mathbb Z_{>0}^3:\gcd(x,y)=1\}\cup\{(1,0,m):m\ge0\}$，
    $x,y$ 分别是 $m,m+1$ 的出现次数（加上平凡项链 $[0]$）。
  - **Theorem 1.1**：唯一性猜想 $\iff$ $\Phi$ 在 $\mathcal N$ 上**单射**；且 Markov 数集合**恰好**是 $\operatorname{Im}\Phi$。其中
    $$\Phi([n_1,\dots,n_k])=\tfrac13\operatorname{tr}\!\big(L(LR)^{n_1}R\cdots L(LR)^{n_k}R\big),\qquad
    L=\begin{pmatrix}1&1\\0&1\end{pmatrix},\ R=\begin{pmatrix}1&0\\1&1\end{pmatrix},$$
    文中另给出闭式（$\xi=3+\sqrt5$）：$\Phi=\frac{1}{10^k2^{\sum n_i}}\sum_{S\subseteq\{1,\dots,k\}}3^{r(S)-1}2^{k-r(S)}(\xi+2)^{|S|}(\bar\xi+2)^{|S^c|}\xi^{\sum_{i\in S}n_i}\bar\xi^{\sum_{i\in S^c}n_i}$。
  - 同一段还指出：定向简单测地线的长度重数「前两个为 6，其余为 12」；以及 Gaster–Loustau [GL21]（arXiv:2008.07659）
    用 McShane 恒等式把猜想改写为 Lagrange 数上的恒等式（未读）。
- `[已验证(命令)]` 脚本 `python3 /tmp/markov-attack-geometric/scripts/fisac_necklaces.py 9`：
  用机械词（balanced word）由 $(x,y,m)$ 还原项链（已断言每个项链满足小变差条件），计算 $\Phi=\operatorname{tr}/3$：
  - 1653 个项链（$k\le9$、$m<60$，含退化族 $[m]$）的 $\Phi$ 值**两两不同**（0 次碰撞），且全部是 Markov 数；
  - 论文的例子 $[3,4,4,3,4,3,4,4,3,4,3,4]$ 给出 $\Phi=3440971837880006083249$，
    它确实是 Markov 数：三元组 $(537169541,\ 2135248790338,\ 3440971837880006083249)$（脚本 `fisac_example.py` 核实）。
- `[推断]` 这是目前最「可算」的等价表述：反例搜索 = 在 $(x,y,m)$ 上枚举并检测 $\Phi$ 的碰撞；
  形式化也最友好（只需 $2\times2$ 整矩阵的迹与一个有限和），但**同样是重述，不是证明**。

---

## 4. 路线 4：算术张量几何（arithmetic tensor geometry）

### 4.1 它是什么（已核实）

- `[已核实-原文]` OpenAI, **Arithmetic tensor geometry**, **104 页**（`pdfinfo` 核实）、PDF 创建日期 2026-12-12、署日期 2026-12-09、仓库发布 2026-12-11。
  LaTeX 源：`github.com/openai/math/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex`（8156 行，缓存于
  `/tmp/markov-attack-geometric/lit/atg_main.tex`）。作者署名 OpenAI（内部模型参与）。
- `[已核实-原文]` 核心定义（摘要）：把张量因子放在平面的点上；**共享一个指标**的代价
  $=$ 其点集凸包的半周长 $\times$ 该指标可能取值数的二进制对数；两点共享指标时半周长就是距离；代价在张量积下可加。
- `[已核实-原文]` 主定理（摘要）：设 $Y$ 是总代价 $w$ 的共享指标的乘积；用「至多亚指数多个『线乘积』在线性映射下的像之和」的
  二进张量逼近 $Y^{\otimes n}$，允许两类误差（相对欧氏范数趋于 0 的误差；元素被 $2^q$ 整除的误差，$q\ge1$）。
  若该二进张量只有 $o(q)$ 位二进制小数位，则某个线乘积的代价至少为 $nw-o(n)$。
  推论：单位等边三角形三顶点共享 $n$ 比特，至少需要 $3n/2-o(n)$ 比特线容量。
  章节结构（§1–§20）围绕：二误差的秩界、谱点与点间距离、模比较与欧氏平坦、压缩与路由、adelic 转移等。
- `[已核实-摘要]` 相关预印本（同仓库）：*Euclidean geometry in the asymptotic spectrum of tensors*（2026-11-24）、
  *Adelic comparison for tensors and Hodge filtrations*（2026-12-11）、*Simultaneous adelic comparison and arithmetic tensor geometry*（2026-12-14）；
  第三方应用：Pengbin Feng, arXiv:2612.21913（stat.AP, 142 页）。

### 4.2 它对 Markov 方程说了什么

- `[已验证(命令)]` `grep -n -i -E 'markov|markoff' atg_main.tex` 在 8156 行中**只命中 1 行**（第 3461 行）：
  「Such a choice exists by Markov's」——指概率论里的 **Markov 不等式**，与 Markov 方程无关。
- `[已验证(命令)]` 未见 `Markoff`、`Markov equation`、`3xyz` 等字样。
- 结论：**[已核实] ATG 对 Markov 方程与唯一性猜想没有任何直接陈述**。
- `[推断]` ATG 的工具（共享指标定价、张量网络、二进逼近、局部线性映射不增代价）与 Markov 方程的 Vieta 对合、
  素因子结构之间目前看不出接口；把它当作「可能相关」是类比，不是定理。

### 4.3 检索词与渠道（供复核）

`"arithmetic tensor geometry" arXiv`、`OpenAI "Arithmetic Tensor Geometry" arXiv 104 pages`、
`arXiv "Arithmetic Tensor Geometry" Markoff equation uniqueness`；渠道：arXiv API、`api.github.com/repos/openai/math/contents/preprints`（787 个预印本目录）、
`raw.githubusercontent.com`（LaTeX 源与 PDF）。

---

## 5. 路线 5：tropical geometry

### 5.1 文献现状

- `[已核实-原文]` Z. Chen–Z. Jia, *Tropicalization and cluster asymptotic phenomenon of generalized Markov equations*, arXiv:2511.03428v2
  （源文件 `/tmp/markov-attack-geometric/lit/2511.03428/Main.tex`）：
  - 构造广义 Markov 方程的变形 Fock–Goncharov 热带化；热带化后的树结构与经典 Euclid 树本质相同；定义 $k$-广义 Euclid 树；
  - 证明「对数广义 Markov 树」与经典 Euclid 树之间存在渐近现象（差一个极限常数 $q$）；提出 $q$ 的有理性猜想；
  - §8 提出**广义** Markov 唯一性猜想，并给出「用 Euclid 树近似地找反例」的方法（`subsec: Application`）。
  - 第 1755–1759 行作者自述缺口：「we still have a distance away from the truth」——极限 $q$ 的具体值未知；渐近带来的逼近误差。
- `[已核实-原文]` **该文的一处错误**：第 1734 行称唯一性猜想的等价表述之一是「every Markov number appears in exactly one Markov triple,
  up to permutation」。字面为假：`[已验证(命令)]` 2 出现在 $(1,1,2),(1,2,5),(2,5,29),(2,29,169),\dots$（无穷多个）。
  正确说法应为「作为**最大元素**只出现在一个三元组中」。引用该文时注意。

### 5.2 热带版本是否成立

- `[待验证]` 我**没有找到**任何文献明确陈述「Markov 数的热带类似物满足唯一性」。
- `[推断]` 热带极限把 $x^2+y^2+z^2=3xyz$ 变成 max-plus 型的 Euclid 递推（三元组 $(x,y,z)\mapsto(x+y,y,z)$ 之类），
  其标号由连分数给出；连分数展开在有理数上是唯一的，所以**热带版本的单射性几乎是平凡的**。
  这恰恰说明「去热带化」的全部困难在于把 $O(1)$ 的误差控制到 $0$——与 Chen–Jia 自述的缺口一致。
- 相关但未读：K. Spalding–A. P. Veselov, *Lyapunov spectrum of Markov and Euclid trees*, Nonlinearity 30 (2017), 4428–4453（Chen 书目 [SV17]）。

### 5.3 可检验预测

| 编号 | 预测 | 结果 |
| --- | --- | --- |
| T1 | 热带/Euclid 树标号单射 | `[待验证]` 未跑脚本（需先写清定义；预计平凡） |
| T2 | 「每个 Markov 数恰在一个三元组中（模置换）」为假 | `[已验证(命令)]` 反例：2 |
| T3 | 对数 Markov 树 $\sim q\times$ Euclid 树 | `[已核实-原文]` Chen–Jia Thm（未复算） |

---

## 6. 附：Riedel 的幂零矩阵「证明」声明（必须谨慎）

- `[已核实-原文]` N. Riedel, *Markoff Equation and Nilpotent Matrices*, arXiv:0709.1499：摘要声称「the largest member of such a triple
  determines the other two uniquely. This answers a question which has been open for almost 100 years.」
  **该文已撤回**（v7, 2013-03-29），arXiv 备注：「Most of the (correct) portion of this paper has been incorporated into the paper
  "On the Markoff equation" (arXiv:1208.4032)」。
- `[已核实-原文]` N. Riedel, *On the Markoff Equation*, arXiv:1208.4032（v12，最后修订 2022-08-25）：摘要**仍声称**
  「it will be shown that the largest member of such a triple determines the other two uniquely. This answers a question which has been open for 100 years.」
  arXiv 元数据**无期刊出处**（`journal_ref` 为空）。方法（`/tmp/markov-attack-geometric/lit/riedel/ME.tex`，8421 行）：
  3×3 整上单位三角矩阵重构 Markov 树；§6–10 用**二次域中素理想的唯一分解**与理想类（第 133–136、6265–6475 行）。
- `[待验证]` 我**没有审完**这份证明，也没有找到其中具体的错误；也**没有找到**任何同行评议的接受记录。
  处理原则：**不把它当作证明**；若后续要评估，应专门开一个任务逐节核对 §6–10（尤其是「essentially unique factorization into classes of forms」
  那一步），并与 Aigner 书中已知的部分结果对照。

---

## 7. 哪条路线最可能闭合？需要什么新引理？

1. `[推断]` **最可能**：路线 3 + 路线 1 的结合——在迹/稳定范数坐标下，把「非唯一」翻译成「稳定范数的单位球边界上有两个有理方向取值相同」，
   再用**角点公式**（跳跃量 $4|\det(u,h)|\log\coth(N(u)/2)$）与算术（素因子、$3$-进动力）排除。
   已知这套办法能处理素数幂、$2p^k$、$5p^k$。缺的新引理：把 Chen Prop 4.1 的 $o_G(L^2)$ 加强为**空集**（§3.4），
   或给出一个对所有 Markov 数都够用的跳跃量下界。
2. `[推断]` **不可能靠自身闭合**：路线 2（cluster）与路线 5（tropical）都只是重述；路线 4 无接口。
3. `[已核实-原文]` **已被文献证明走不通/走不到底的**：
   - 一般环面的长度谱唯一性（不成立，McShane–Parlier；Hines 第 104 行）；
   - 对称单孔环面族的 Markoff isometry property（**已证伪**，McShane–Parlier `thm:dense`）；
   - 纯渐近计数（Chen 2026、Doan 2026）——作者明说给不出逐点结论与显式截断；
   - 热带渐近（Chen–Jia 2025）——作者明说「still have a distance away from the truth」。

---

## 8. 已证明 / 证明尝试与缺口 / 失败路线 / 下一步

### 已证明（指本项目内已核实或已机检的陈述）
- `[已验证(命令)]` 迹递推 $t_{p/q}=3m_{p/q}$ 在深度 $\le 12$ 的 4097 个有理点上：整除性、相邻三元组的 Markoff–Fricke 方程（4095 个）、单射性。
- `[已验证(命令)]` Vieta 递推 $m_{a\oplus b}=3m_a m_b-m_{a\ominus b}$ 在 510 个 Farey 三角形上成立（0 违例）。
- `[已验证(命令)]` 深度 $\le 14$、$m\le 10^6$ 的 Series 取值集合 = 最大元 $\le 10^6$ 的 Markov 三元组最大元集合（40 个）。
- `[已验证(命令)]` 3 顶点 Markov 箭图的 cluster（$10^6$ 内 40 个）全是 Markov 三元组；2 顶点箭图只给 Fibonacci 分支。
- `[已验证(命令)]` ATG 源文件（8156 行、104 页）对 Markov 方程零提及。
- `[已验证(命令)]` Fisac 的 $\Phi$ 在 1653 个项链（$k\le9,m<60$）上单射，值全为 Markov 数；论文例子值 3440971837880006083249 确为 Markov 数。
- `[已核实-原文]` 模环面上的几何等价表述（McShane–Parlier Conjecture `conj:mod` + 等价性证明；Doan §1.3）；
  非唯一最大数密度为零（Chen Thm 1.1）；对称环面族推广已证伪（McShane–Parlier `thm:dense`）。

### 证明尝试与缺口
- 没有成功的证明尝试。三个等价表述（迹单射、cluster 标号单射、模环面等长 $\Rightarrow$ 等距）都**没有**带来新信息。
- 精确缺口：
  (a) 迹/Farey 表述与原猜想的等价性只做了数值核对（Vieta 递推已机检），未做形式化；
  (b) Leininger 2013 的精确陈述未核实；
  (c) Aigner 书的 Cor. 3.20 / Prop. 4.21 未读原书；
  (d) §3.4 的「Prop 4.1 加强为空集 $\iff$ 唯一性」是我的读法，未逐行验证。

### 失败路线（记录）
- 算术张量几何：检索源文件后确认与 Markov 方程无交集（不是「没找到」，是「核实为无」）。
- 纯渐近/密度方法：被作者本人排除（无显式截断）。
- 对称环面族推广：McShane–Parlier 已证伪。
- Riedel 路线：声明未审；前身已撤回；不采信。

### 下一步（建议给后续 agent）
1. 核实 Leininger 2013 的精确陈述与它对唯一性的真实含义（书库 / J. Topol. 页面 / 作者主页）。
2. 读 Aigner 2013 第 3–4 章（Cor. 3.20、Prop. 4.21）原文，确认「角点公式/跳跃量方法」的确切形式。
3. 若要形式化：优先做「Vieta 对合 + Markov 树 + 迹递推的等价性」这一层（Lean 友好），而不是几何。
   若要一个完全初等的陈述，优先做 §3.7 的 $\Phi$（$2\times2$ 整矩阵的迹 + 有限和），但注意它是**重述**。
4. 不要在 cluster/tropical 方向投入形式化。

---

## 9. 参考文献（按核实等级）

**已核实-原文（读过源文件或 PDF 文本）**
- W. Y. Chen, *Almost all Markoff numbers are unique*, hexagon:2610.00281v2 (2026). https://hexagonmath.org/pdf/2610.00281v2
- N. M. Doan, *Almost all simple lengths are unique up to isometry*, hexagon:2610.00298v1 (2026-10-17). https://hexagonmath.org/pdf/2610.00298v1
- G. McShane–H. Parlier, *Multiplicities of simple closed geodesics and hypersurfaces in Teichmüller space*, Geom. Topol. 12 (2008) 1883–1919. arXiv:math/0701835
- R. Hines, *An infinite product on the Teichmüller space of the once-punctured torus*, arXiv:2001.05557v3
- Z. Chen–Z. Jia, *Tropicalization and cluster asymptotic phenomenon of generalized Markov equations*, arXiv:2511.03428v2
- D. Fisac, *Markov's conjecture on integral necklaces*, arXiv:2501.15550v2 = Bull. Lond. Math. Soc. 57 (2025), no. 12, 4122–4131
- OpenAI, *Arithmetic tensor geometry* (2026-12). https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf
- N. Riedel, arXiv:0709.1499（撤回）、arXiv:1208.4032v12

**已核实-摘要（书目经他人原文的书目核实）**
- C. Series, *The geometry of Markoff numbers*, Math. Intelligencer 7 (1985), no. 3, 20–29
- H. Cohn, Ann. of Math. (2) 61 (1955) 1–12；Acta Arith. 18 (1971) 125–136
- M. L. Lang–S. P. Tan, Geom. Dedicata 129 (2007) 15–22（arXiv:math/0508443）
- P. Schmutz, Math. Ann. 305 (1996) 191–203；J. O. Button, J. Lond. Math. Soc. (2) 58 (1998)
- Y. Zhang, Acta Arith. 128 (2007) 295–301；arXiv:math/0606283
- K. Lee–L. Li–M. Rabideau–R. Schiffler, Adv. in Appl. Math. 143 (2023) 102453；M. Rabideau–R. Schiffler, Adv. Math. 370 (2020) 107231
- J. Gaster–B. Loustau, *The sum of Lagrange numbers*, arXiv:2008.07659（Fisac 称其把猜想改写为 Lagrange 数上的恒等式；未读）
- K. Spalding–A. P. Veselov, Nonlinearity 30 (2017) 4428–4453；A. Sorrentino–A. P. Veselov, Nonlinearity 32 (2019) 2147–2156
- G. McShane, *Convexity and Aigner's conjectures*, arXiv:2101.03316

**待核（未取到）**
- C. J. Leininger, *The length at infinity of the mapping class group*, J. Topol. 6 (2013) 157–180, doi:10.1112/jtopol/jts027
- B. H. Bowditch, *Markov's equation and length functions on Teichmüller space*（arXiv API 无结果）
- M. Aigner, *Markov's theorem and 100 years of the uniqueness conjecture*, Springer 2013（Cor. 3.20、Prop. 4.21）
- BIRS 25w5411 报告 PDF（Cloudflare 拦截，仅有检索片段）

## 10. 检索词与缓存位置

- 已用检索词：`arithmetic tensor geometry Markoff equation`、`"arithmetic tensor geometry" arXiv`、
  `Markoff uniqueness conjecture cluster algebra cluster variables once-punctured torus`、`tropical Markov numbers uniqueness conjecture`、
  `Leininger "length at infinity" mapping class group Markoff numbers`、`Bowditch "Markov's equation and length functions on Teichmuller space"`、
  `Bugeaud "On the quadratic Markoff equation"`、`Button "The uniqueness conjecture for Markoff numbers"`、
  `Markov uniqueness conjecture`（arXiv API）、`abs:"Markoff numbers" AND abs:"uniqueness"`（arXiv API）、arXiv 网页搜索。
- 缓存：`/tmp/markov-attack-geometric/lit/`（arXiv 源 2511.03428、2001.05557、2309.14532、1208.4032、math/0701835；ATG `atg_main.tex`+`atg_paper.pdf`；
  Doan `doan.txt`；Chen `chen.txt`）。脚本：`/tmp/markov-attack-geometric/scripts/`（`series_traces.py`、`cluster_markov.py`、`quiver2.py`）。
