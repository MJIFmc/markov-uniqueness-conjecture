# literature/recent.md —— 2018–2026 文献核实记录（任务板 task-2，负责人 lit-recent）

- 核查日期：2026-12-24（北京时间）。检索与抓取脚本、原始 JSON、LaTeX 源码均在 `/tmp/markov-lit-recent/`（见 §9）。
- 核查方式：arXiv 搜索页（脚本 `axsearch.py`，23 组关键词 × all/title 字段）、arXiv abs 页（脚本 `absfetch.py` → `abs.jsonl`，共 45 篇）、arXiv e-print LaTeX 源码（21 篇）、Crossref API、GitHub API（`gh`）、`web_search`。
- 核实等级沿用 `literature/README.md`：`[已核实-原文]` 读过 LaTeX 源码中的定理；`[已核实-摘要]` 读过 abs 页摘要与书目；`[待核]` 仅来自 arXiv 搜索列表或二手引用。
- **未能使用的交叉核对渠道**：OpenAlex API（HTTP 429，共享 IP 当日配额耗尽）、Semantic Scholar API（HTTP 429）、Zenodo（`zenodo.org` 连接被拒）。凡依赖这些渠道的信息均标 `[待核]`。
- 断言分级：行首 `[定理]` / `[已验证]` / `[待验证]` / `[猜想]`，`[推断]` 单独成段。

---

## 0. 结论速览

1. **[已验证]** 截至 2026-12-24，在 arXiv（2018 年以后）上没有找到已发表或经同行评议的**证明**或**反例**。多篇 2025–2026 年论文原文仍称猜想未解决：
   - Risager, arXiv:2610.36069 原文："The uniqueness conjecture remains open in general."（`[已核实-原文]`）
   - Banaian–Huang, arXiv:2604.17445 引言："The conjecture remains open today, although interesting solutions to partial results have been plentiful."（`[已核实-原文]`）
   - Heffern, hexagon:2611.00410 摘要："The general unicity problem remains open."（`[已核实-原文]`）
   - google-deepmind/formal-conjectures 于 2026-12-10 合并的 `MarkovNumbers.lean` 模块注释："…has been verified by computer for all c ≤ 10^500000, but no proof is known."（`[已核实-原文]`）
   - Silverman, *The Markoff Equation: Past, Present, Future*, Notices Amer. Math. Soc. **73** (2026), no. 5, DOI 10.1090/noti3336（Crossref 书目已核实；正文未读，`[待核]`）。据 `mathdiscoveries/markov-unicity` 的 README 引述，该综述确认猜想仍未解决。
2. **[已验证]** 2026 年出现两篇互相独立的**大范围计算验证**（都不是证明）：Tan–Zhang, arXiv:2611.01007（z ≤ 10^500000，约 2.4×10^11 个三元组）；Heffern, hexagon:2611.00410（前 10^12 个 Markov 值）。见 §2.2、§2.3。
3. **[已验证]** 唯一一篇**声称解决**猜想的 arXiv 论文是 Gore, arXiv:2506.04299（math.GM，v2 2025-08-26，无期刊引用）。其 §3 的论证在"广义 Pell 方程的解集只有一条链"一步有缺口，见 §2.1。**`[推断]`**：该缺口等价于猜想本身，论证因此是循环的；这一判断需要独立复核。
4. **[已验证]** "算术张量几何"（arithmetic tensor geometry）是 OpenAI 于 2026-12 发布的预印本（`openai/math` 仓库，family 382），研究张量网络在数域各嵌入处的共享指标成本下界。**在其正文与整个仓库目录中没有找到任何与 Markov 方程或唯一性猜想相关的内容**。见 §5。
5. **[已验证]** 2024–2026 年与猜想直接相关的**部分结果**主要有三类：(a) k-广义 Markov 数的素数幂唯一性（Gyoda–Maruyama, arXiv:2312.07329）；(b) Markov 纤维（同一 Markov 数对应的简单闭测地线个数）的对数平方上界（Doan–Li–Nguyen, arXiv:2605.14574）；(c) k-Markov 数满足 Aigner 三猜想（Banaian, arXiv:2512.04026）。见 §3。

---

## 1. 检索方法与覆盖范围

**arXiv 搜索式**（`https://arxiv.org/search/?query=…&searchtype=…&order=-announced_date_first&size=50`，脚本逐页抓取并解析 `list-title / title / authors / abstract`）：

| 查询词 | 字段 | 命中总数 | 取回 |
| --- | --- | --- | --- |
| Markoff uniqueness | all | 15 | 10 |
| Markov uniqueness conjecture | all | 65 | 61 |
| Markoff numbers | all | 51 | 43 |
| Markov equation | all | 4,268 | 200（最热） |
| Markoff tree | all | 6 | 6 |
| Markoff surface | all | 44 | 41 |
| Markov numbers | all | 5,903 | 200 |
| Markov triples | all | 127 | 120 |
| Markoff graph | all | 24 | 24 |
| Markoff spectrum | all | 102 | 84 |
| Markov spectrum | all | 1,046 | 200 |
| Fricke-Vogt | all | 8 | 6 |
| Fricke character variety | all | 10 | 8 |
| Markoff-Hurwitz | all | 16 | 16 |
| arithmetic tensor geometry | all | 32 | 27 |
| Markov injectivity | all | 225 | 200 |
| Markoff injectivity | all | 3 | 3 |
| Markov uniqueness | title | 43 | 41 |
| Markov number | title | 72 | 72 |
| Markoff | title | 91 | 81 |
| tropical Markov equation | all | 2 | 2 |
| Markov quiver cluster algebra | all | 3 | 2 |
| Markov numbers cluster algebra | all | 16 | 16 |

- **[已验证]** arXiv 的 `date-filter_by=date_range` 参数未生效（结果含 2010–2017 年论文），因此按"originally announced"年份在本地过滤到 ≥2018。
- **[已验证]** 去重后共 1,090 条 2018 年以后的记录；按标题规则筛出 116 条与 Markov 数/方程/曲面相关的记录（`kept.json`），人工剔除 24 条同名误命中（Markov 链、Markov 过程、量子 Markov 生成元等）。§4 的清单是这 92 条 + 标题不含 Markov 但相关的 6 条。
- **[已验证]** 编号陷阱：`hexagon:2611.00410`（Heffern 的 Markov 验证）与 `arXiv:2611.00410`（量子振荡器测量，quant-ph）是两篇无关论文。

---

## 2. 声称证明 / 反例 / 计算验证的论文（问题 2）

### 2.1 Gore, arXiv:2506.04299 —— 声称"解决"唯一性猜想

- 书目：Robert A. Gore, *Patterns Within the Markov Tree*, arXiv:2506.04299，math.GM，v1 2025-06-04，v2 2025-08-26，23 页，作者单位 "Cheyney, PA"（无机构），**无期刊引用、无 DOI**。`[已核实-摘要]`
- 摘要原句："Analysis of this Pell equation leads to the resolution of the Uniqueness Conjecture."（`[已核实-摘要]`）
- 论文 §3 标题 "A Proof of The Uniqueness Conjecture"。`[已核实-原文]`
- 关键段落（LaTeX 源 `Markov_IV.tex` 第 155–167 行，`[已核实-原文]`）：对固定 R，令 D(R) = (3R)² − 4，作者写出恒等式
  V[{x,R,z},n+1]² − D(R)·U[{x,R,z},n+1]² = −(2R)²，
  然后断言："one can prove that V[…] and U[…] are the **only** solutions to this Pell equation by choosing a convenient baseline solution … and by noting that the simplest solution to the unit residual Pell equation … is {k₀,l₀} = ½{3R,1}. … Since the results {X_m,Y_m} have the same recurrence kernels, generating functions, and values as {V[…],U[…]} respectively, these are the **only** solutions"。
- 第 207 行结论："Thus, the Fröbenius Uniqueness Conjecture … is true. This statement follows from the analysis of the full Pell equation, not the above, more dramatic, *Mathematica* analysis…"（`[已核实-原文]`）
- **`[推断]`（我的分析，待独立复核）**：缺口在"解集只有一条链"。广义 Pell 方程 X² − D·Y² = N 的一般理论只保证解集是**有限多条**单位群轨道；论文只构造了从基线解 (X₀,Y₀) = (3Rz − 2x, z) 出发的一条双向链。对固定 R，方程 K² − (9R² − 4)J² = −4R² 的解 J 恰对应"含 R 的 Markov 三元组"的另一坐标（代入 K = 3RJ − 2x' 即得 x'² + R² + J² = 3x'RJ）。因此"解集只有一条链"⇔"含 R 的三元组只有一条链"⇔ 唯一性猜想。作者既没有排除其他链，也没有引用任何能排除其他链的定理；所构造的那条链正是由一个假定的三元组 {x,R,z} 生成的，所以这是循环论证。表 2（Mathematica 对 R = 1,2,5,13,29,34,194,433,169,89,1325,7561 的解）是与猜想一致的数值观察，不能替代证明。
- **[已验证]** 上述对应关系在有限范围内成立：对 R ∈ [5, 10^14] 的全部 199 个 Markov 数，由三元组 (x,y,R) 生成双向链 J_{n+1} = 3R·J_n − J_{n−1}（J_{−1} = x, J_0 = y），则 (a) 含 R 且最大元 ≤ 10^14 的所有三元组的其余坐标全部落在该链上（199/199）；(b) 相邻链元素 (u,v) 满足 u² + R² + v² = 3Ruv 与 K² − (9R²−4)v² = −4R²，K = 3Rv − 2u（199/199）；(c) x, y 是链上最小的两个正元素（199/199）。脚本 `check_orbits.py`。这只说明小范围内确实是单链，不构成一般性证明。
- 状态核查：**[已验证]** arXiv 页面无撤稿/勘误声明；**[待核]** 未找到同行评议、引用或社区讨论（Semantic Scholar / OpenAlex 不可用）。

### 2.2 Tan–Zhang, arXiv:2611.01007 —— 计算验证 z ≤ 10^500000

- 书目：Hu Tan（AMSS, CAS）, Ying Zhang（Soochow University）, *A Computational Verification of the Markov Uniqueness Conjecture for z ≤ 10^500000*, arXiv:2611.01007，math.GM，v1 2026-10-31，7 页，无期刊引用。补充材料：<https://zenodo.org/records/23670834>（`[待核]`：zenodo.org 从本机不可达）。`[已核实-原文]`
- 原文末句："The result concerns the stated finite range and does not resolve the unrestricted conjecture."（`[已核实-原文]`）
- 方法（§2）：Vieta 树切成 1,456 个前缀节点 + 1,455 棵前沿子树；用 f(t) = arcosh(3t/2) 的加性缺陷做 Q63 定点范围判定；48 位哈希筛出 101,871,768 个候选键；mod 2^128 重放比对；报告 N(B) = 239,536,376,556、边界歧义 0、缺失候选组 0、128 位剩余碰撞 0。
- 原文定理（§2.3，Theorem "Collision exclusion"）："Suppose the traversal visits every element of 𝒯(B) exactly once, the screen lists every repeated key, and replay records every occurrence with its correct residue modulo 2^128. If no two occurrences of any listed key have equal residues, then the maximal-coordinate map π_B is injective."（`[已核实-原文]`）
- 原文引理（§2.2，Lemma "Additive defect"）：对 c ≥ 5 的规范三元组 (a,b,c)，0 < f(a) + f(b) − f(c) < 2/c²。（`[已核实-原文]`）
- **[已验证]** 我用 90 位十进制精度对 c ≤ 10^14 的全部 199 个三元组验证了该引理：(f(a)+f(b)−f(c))·c² ∈ [0.4444, 0.5399] ⊂ (0,2)，0 次违反（`check_defect.py`）。
- **[已验证]** 数量级自洽：用 Zagier 常数 C 计算 C·(500000·ln 10)² = 239,535,842,658（取 Tan–Zhang 的 C = 0.18071704711507）或 239,535,919,001（取 Risager 的 C = 0.1807171047118064780577），与报告值 239,536,376,556 的相对偏差约 2×10⁻⁶（`check_constants.py`）。**这不是对计算的独立验证**，只是说明数量级与渐近律一致。
- 原文自述的限制（§3.2）："The conclusion depends on correct execution of the exhaustive screen and replay; the retained audit does not regenerate the deleted screening buckets." 全量重跑需 ≥250 GB 磁盘、16 进程多日；"a fresh target enumeration was not performed during manuscript preparation."
- 原文 AI 声明："OpenAI's Codex was used extensively throughout this project, including the development of the computational method… and drafting and editing of this manuscript."
- 状态核查：**[已验证]** 截至 2026-12-24 只有 v1，无期刊引用；**[待核]** 是否已被社区复现或引用。

### 2.3 Heffern, hexagon:2611.00410 —— 计算验证前 10^12 个 Markov 值

- 书目：Elleard Felix Webster Heffern, *Verification of the Markov Uniqueness Conjecture for the First One Trillion Markov Values: Meridians on the Markov Surface and Farey Addresses*, **hexagon:2611.00410v1**（<https://hexagonmath.org/2611.00410>），2026-11-13，CC BY 4.0，math.NT/math.CO/cs.MS；页面标注 "A mix of human-written and AI-generated text"、"Human understanding: all parts"；作者注："Version 22 (12 November 2026), 44 pages"。**不在 arXiv 上**（`arXiv:2611.00410` 是另一篇论文）。`[已核实-原文]`（LaTeX 源 `src/hex2611.00410/`）
- 摘要原句："The combined computation compared 1,101,388,071,945 configurations and certified uniqueness of the first one trillion Markov values in numerical order. The trillionth value has 1,021,609 decimal digits. … The general unicity problem remains open."
- 原文定理（§8，Theorem "Degree-10,000 separation"）："Among canonical Meridians of Laurent degree at most 10,000, distinct canonical integer-phase marks have distinct maxima. There are exactly 5,067,077 Meridians in this family." 证明是计算机辅助的（周期 36/38/40 的剩余像相交测试 + 87 对幸存者的奇偶投影），原文注明："The bound is on *degree*, not on the size of a Markov number, and it does not exclude a competitor of higher degree."（`[已核实-原文]`）
- 验证器（§9）：用约化 Farey 标签 p/q 与认证矩阵界按大小分段（magnitude bands）选取候选，段内比较 8 字节剩余，重复者精确比较。原文："Its correctness uses exhaustive band coverage and exact residue resolution, without the Meridian collision-exclusion theorems." 表 1：认证前缀 1,000,000,000,000；内部构型 1,000,000,419,685；比较构型 1,101,388,071,945；19,287 段；重复剩余组 12/24；相等极大值 0。（`[已核实-原文]`）
- **[已验证]** 我独立复算了原文的两个计数：C(K) = 1 + ½Σ_{j≤K}φ(j)，K = 2,565,100 得 1,000,000,419,685（与原文一致）；L = 3,067,794 得 1,430,355,600,632（与原文一致）。并用对数验证了 4·5^{L−2} ≤ B² < 4·5^{L−1}，B = F_{5,130,199}（B 约 1,072,148 位十进制数字）。脚本 `check_heffern.py`，输出见 §9。
- **`[待核]`** Zenodo 记录 24096109 / 24167894 的描述给出第 10^12 个值的地址 M(1228920/1426807)，其高度 p+q = 2,655,727，大于正文中的 K = 2,565,100；两者关系无法从 hexagon 页面核对（zenodo.org 不可达）。正文中"in numerical order"是否依赖"高度序 = 数值序"（Aigner 的排序猜想）也未能核实。
- 溯源声明（页面 "Provenance statement"）：作者构思并全程指导；ChatGPT（OpenAI）提供数学、计算与编辑协助，早期几何下降工作用了 Claude（Anthropic）。

### 2.4 其他"声称"及其状态

| 论文 | 声称 | 状态 |
| --- | --- | --- |
| Yan, arXiv:2612.33274（v1 2026-12-20） | 特征 0 的多项式环上的 "Markoff unicity"：x²+y²+f² = Afxy 在两个次数都小于 deg f 的条件下至多一解（差交换与同时取负） | `[已核实-摘要]` 这是**多项式模拟**，不是整数猜想；v1 仅 4 天，无期刊引用 `[待核]` |
| Yasutomi, arXiv:2609.32450（v2 2026-10-14） | 对替换 φ_{a,b}（b = a+1，a ≥ 2）生成的连分数，x ↦ 拉格朗日常数在 ℚ∩[0,1] 上单射——"an analogue of the Markoff Uniqueness Conjecture" | `[已核实-摘要]` 原文明确是**类比**，不是原猜想 |
| van Son, arXiv:1911.00746（2019） | 扩展 Markov 数的唯一性猜想在一般序列 (a,a),(b,b) 下**不成立**（给出反例） | `[已核实-原文]` Theorem "uniq break"：对任意正整数 n，图 𝒯_n 的唯一性猜想不成立。不影响经典猜想 |
| Karpenkov–van Son, arXiv:1809.01688（2018；J. Number Theory 213 (2020) 16–66） | 构造了广义 Markov 唯一性猜想的**反例** | `[已核实-摘要]` 广义（几何数论）版本，不影响经典猜想 |
| Gyoda–Maruyama, arXiv:2312.07329 | k-广义 Markov 数在 b = p、2p、p^m、2p^m（附条件）时唯一 | `[已核实-原文]` k=0 时推广 Button/Schmutz 的素数幂定理；是**部分结果** |

- **[已验证]** 没有找到 2020–2026 年间声称给出经典猜想**反例**的论文。
- **[已验证]** 没有找到任何撤稿或勘误记录（arXiv 页面无 withdrawal 声明；检索未发现）。

---

## 3. 与唯一性直接相关的关键论文：定理陈述（问题 6）

以下陈述均逐字取自 LaTeX 源码（`[已核实-原文]`），符号保持原文。定理编号按 arXiv 版本源码中的计数器推算（已核对 `\newtheorem` 声明与出现顺序）；**发表版编号可能不同**，因此同时给出 label。

### 3.1 排序方法

**Lee–Li–Rabideau–Schiffler**, *On the ordering of the Markov numbers*, arXiv:2010.13010v2；Adv. Appl. Math. **143** (2023) 102453, DOI 10.1016/j.aam.2022.102453（Crossref）。

> Theorem 1.2（arXiv v2；label `main thm`）. (a) The Markov numbers increase with x along any line y = ax+b with slope a ≥ −8/7 = −1.142857⋯. (b) The Markov numbers decrease with x along any line y = ax+b with slope a ≤ −5/4 = −1.25. (c) There exist lines of slope −6/5 and −7/6 along which the Markov numbers are not monotonic.

> Corollary 1.3（label `cor:Aigner conjectures hold`）. (a) If m_{p/q} = m_{p'/q'} and (p,q) ≠ (p',q'), then −5/4 < (p−p')/(q−q') < −8/7. (b) Given any Markov number m_{p/q}, there are at most ⌊(5q+4p+44)/54⌋ pairs (p',q') satisfying m_{p'/q'} = m_{p/q}, 0<p'<q', gcd(p',q') = 1.

（源文件 `llrs6.tex`；"A complete answer to this question would solve the uniqueness conjecture formulated by Frobenius in 1913."）

**Rabideau–Schiffler**, *Continued fractions and orderings on the Markov numbers*, arXiv:1801.07155v2；Adv. Math. **370** (2020) 107231, DOI 10.1016/j.aim.2020.107231（Crossref）。

> Theorem 1.5（arXiv v2；label `mainthm`）. The conjecture 1.2 (Fixed Numerator Conjecture) holds.
> Theorem 5.20（arXiv v2；label `markovordering thm`；Kwon 引述的发表版编号为 Theorem 5.2）. Let p, q be positive integers such that p < q. Then m_{p/q} < m_{p/(q+1)}.

**Kwon**, *A comment on the paper "Continued fractions and orderings on the Markov numbers, Adv. Math. 370 (2020), 107231"*, arXiv:2105.10916v3（6 页，无期刊引用）。

> "We will see below that the proof of Theorem 5.2 is incomplete and has a logical error, and hence needs some modifications. Note that the fixed numerator conjecture was reproved independently in a different manner. In [LPTV], the authors gave proofs for the three Aigner's conjectures… The authors of [RS] also announced different proofs for the three Aigner's conjectures. See [LLRS]."

（源文件第 2 节；缺口在"偶数个替换"情形的归纳基例："this case is vacuous, and hence cannot be a base case of induction"，并指出偶数情形其实从不发生。`[已核实-原文]`）

**Lagisquet–Pelantová–Tavenas–Vuillon**, *On the Markov numbers: fixed numerator, denominator, and sum conjectures*, arXiv:2010.10335；Adv. Appl. Math. **130** (2021) 102227, DOI 10.1016/j.aam.2021.102227（Crossref）。摘要："We prove that the other two conjectures are also true… we generalize Markov numbers to any couple (p,q) of nonnegative integers… and conjecture that the unicity is still true as soon as p ≤ q. Finally, we show that the three conjectures are in fact true for this superset."（`[已核实-摘要]`）

**Banaian**, *Orderings of k-Markov Numbers*, arXiv:2512.04026v2；Ramanujan J.（DOI 10.1007/s11139-026-01468-5，Crossref）。

> Theorem 1.4（label `thm:Main`）. Conjecture 1.1 (Aigner's three conjectures) holds for the k-Markov numbers for all k ≥ 0.

**Banaian–Huang**, *Orderings of Generalized k-Markov Numbers*, arXiv:2604.17445v1。摘要："We classify lines along which the generalized k-Markov numbers grow monotonically… This gives evidence that a k-version of Frobenius' uniqueness conjecture, which has been proposed by Gyoda and Maruyama, could be true."（`[已核实-摘要]`）

**Gaster**, *Boundary slopes for the Markov ordering on relatively prime pairs*, arXiv:2107.13499v2（v1 2021-07-28，v2 2021-08-09；v2 修正了 v1 第 4 节的一个错误）；Adv. Math. **403** (2022) 108377, DOI 10.1016/j.aim.2022.108377（Crossref）。

> Theorem（label `thm:main thm`）. Let r ∈ ℚ, σ₋ = −log(3/2 + √5/2) / log(3/2 + (3/10)√5) ≈ −1.2417, and σ₊ = −log(3/2 + (3/4)√2) / log(4/3 + (2/3)√2) ≈ −1.1432. (i) If r < σ₋, then ≺_M is monotone decreasing with q along lines of slope r. (ii) If r > σ₊, then ≺_M is monotone increasing with q along lines of slope r. (iii) If r ∈ (σ₋, σ₊), there exist lines of slope r along which ≺_M is not monotone.

（源文件；摘要："Our main theorem is a characterization of slopes along which the Markov ordering is monotone with respect to q, confirming conjectures of Lee-Li-Rabideau-Schiffler that refine conjectures of Aigner. The main tool is an explicit computation of the slopes at the corners of the stable norm ball for the modular torus." 这把 LLRS 的 −5/4 与 −8/7 收紧为精确阈值 σ₋ ≈ −1.2417、σ₊ ≈ −1.1432。`[已核实-原文]`）

### 3.2 双曲几何 / 计数

**Gaster–Loustau**, *The sum of Lagrange numbers*, arXiv:2008.07659；Proc. Amer. Math. Soc. **149** (2021) 5385–5391, DOI 10.1090/proc/15527（Crossref）。

> Theorem 1.1. The Markov Uniqueness Conjecture holds if and only if Σ_{n=1}^∞ (3 − L_n) = 4 − φ − √2.
> Theorem 1.3（label `thm:MainThmPrec`）. We have Σ_{n=1}^∞ (3 − L_n) ≤ 4 − φ − √2, with equality if and only if MUC holds.

（源文件 `Article.tex`；L_n 为第 n 个 Lagrange 数，φ = (1+√5)/2。）

**Doan–Li–Nguyen**, *Stable-norm boundary geometry on once-punctured tori*, arXiv:2605.14574v3（v1 2026-05-14）。

> Corollary (Markoff fibers). There is a constant C > 0 such that for every Markoff number m, #λ_M⁻¹(m) ≤ C(log log(3m))².

（源文件；λ_M 为模环面上简单闭测地线到 Markov 数的映射。**这是对"同一 Markov 数的重数"的非平凡上界**，但不是 1。）

**Risager**, *Counting Markov triples and simple geodesics*, arXiv:2610.36069v1。

> Theorem 1（label `thm:main`）. As x → ∞, M(x) = C(log(3x))² + O(log x (log log log x)^{1/10} / (log log x)^{3/10}). If the quasi-Riemann hypothesis holds, then M(x) = C(log(3x))² + O(log x / (log log x)^{1/2}).

（源文件 `submission1.tex`，`\begin{thm}\label{thm:main}`；"If true M(x) counts Markov numbers of size at most x. The uniqueness conjecture remains open in general."）

**Gaster**, *Twist numbers on hyperbolic once-punctured tori*, arXiv:2312.05394；IMRN 2026, rnag003, DOI 10.1093/imrn/rnag003（Crossref；发表版标题为 *Twist Numbers on Hyperbolic One-Holed Tori*）。

> Theorem 1.1（label `main thm`）. The graph of τ_𝒳 : ℚ∩[0,1] → [0,1] is dense in [0,1]×[0,1].
> Theorem 1.4（label `thm: explicit`）. Suppose that (γ₂,γ,γ₁) is a trio of oriented simple geodesics on 𝒳 that pairwise intersect once … and suppose that the corresponding ordered Markov triple is (n₁,n,n₂). Then tw_𝒳(γ) = 2 cosh⁻¹((n₁/2)·√(9 − 4/n²)).

（源文件 `Twist_numbers.tex`；摘要："With the Markov Uniqueness Conjecture in mind, the twist numbers for simple geodesics on the modular torus 𝒳 are of particular interest."）

**McShane**, *Convexity and Aigner's Conjectures*, arXiv:2101.03316v1（9 页；arXiv 管理员注：与 arXiv:2003.05967 有大量文本重叠）。摘要："We give a new unified proof of certain conjectures from Martin Aigner's book… Our proof relies on a relationship between Markov numbers and the lengths of closed simple geodesics on the punctured torus discovered by H. Cohn."（`[已核实-摘要]`）

### 3.3 q-模拟 / 字方法

**Labbé–Lapointe–Steiner**, *A q-analog of the Markoff injectivity conjecture holds*, arXiv:2212.09852v4；Algebraic Combinatorics **6** (2023) 1677–1685, DOI 10.5802/alco.322。

> Conjecture 1.1 (Markoff Injectivity Conjecture). The map w ↦ μ(w)₁₂ is injective on the set of Christoffel words.
> Theorem 1.2. The map w ↦ μ_q(w)₁₂ is injective on the set of Christoffel words.

（源文件 `qmarkoff.tex`；摘要："The proof is based on the evaluation at q = exp(iπ/3). Other roots of unity provide some information on the original problem, which corresponds to the case q = 1."）

**Labbé–Lapointe**, *The q-analog of the Markoff injectivity conjecture over the language of a balanced sequence*, arXiv:2106.15886v3；Combinatorial Theory **2** (2022) #9, DOI 10.5070/C62156881。

> 摘要："We show that there exists an order <_radix on {0,1}* such that for every balanced sequence s and for all factors u, v in the language of s with u <_radix v, the difference μ_q(v)₁₂ − μ_q(u)₁₂ is a nonzero polynomial of indeterminate q with nonnegative integer coefficients. Therefore, the map u ↦ μ_q(u)₁₂ is injective over the language of a balanced sequence."

### 3.4 模方法 / 素数幂

**Gyoda–Maruyama**, *Uniqueness theorem of generalized Markov numbers that are prime powers*, arXiv:2312.07329v2（无期刊引用）。

> Theorem 1.5（label `thm:criterion-intro`）. Let k ∈ ℤ_{≥0}. For a k-generalized Markov number b ≠ 1 or k+2, if the number of solutions to x² + kx + 1 ≡ 0 mod b is at most two, then there is a unique k-generalized Markov triple (a,b,c) up to order such that max{a,b,c} = b.
> Theorem 1.6（label `thm:intro1`）. For any k ∈ ℤ_{≥0}, if b = p or 2p, where p is a prime, then there is a unique k-generalized Markov triple (a,b,c) up to order such that max{a,b,c} = b.
> Theorem 1.7（label `thm:intro2`）. For a k-generalized Markov number b, if there exists a prime p and m ∈ ℤ_{≥2} such that b = p^m or 2p^m and either (1) k = 2, (2) k ≥ 4 is even and both k/2+1 and k/2−1 are not divisible by p², or (3) k is odd and both k+2 and k−2 are not divisible by p², then there is a unique k-generalized Markov triple (a,b,c) up to order such that max{a,b,c} = b.

（源文件 `main.tex`；k = 0 即经典 Markov 方程。）

### 3.5 其他等价表述与框架

**O'Sullivan**, *Patterns in the Markov numbers and their generalizations*, arXiv:2609.14149v1（49 页）。

> Lemma 7.1. Let T be a real Markov tree with every edge positively directed away from the root … Suppose its base triple (s₀,u₀,t₀) has s₀, u₀, t₀ all distinct. Then T has no repeated numbers exactly when it has uniqueness.
> Theorem 10.11（label `thm-rat`）. Let T be a rising tree with D = 4 or a leveling tree, so it is rational or irrational. Then (a) T has repeated numbers if and only if it is rational, (b) T has uniqueness if and only if it is irrational.

（源文件 `markov-number-patterns.tex`；§7.1 原文对"uniqueness"的定义："if there are two increasing triples a ≤ b ≤ c and a′ ≤ b′ ≤ c then a = a′"——这是对一般 D 的树定义的唯一性，只写 a = a′。`[推断]` 对经典 D = 0 情形这与"a = a′ 且 b = b′"等价，因为固定 a、c 后 Markov 方程的根 b 与 3ac − b 中只有一个不超过 c。）

**Urzúa–Zúñiga**, *The birational geometry of Markov numbers*, arXiv:2310.17957v3；Moscow Math. J. **25** (2025) 197–248, DOI 10.17323/1609-4514-2025-25-2-197-248（Crossref）。

> Conjecture (Markov uniqueness conjecture). If (a′,b′<c) and (a,b<c) are Markov triples, then a′ = a and b′ = b. In other words, the greatest number in a Markov triple determines the triple.

（源文件 `markov.tex`；摘要："As a byproduct, we obtain new numerical/combinatorial data for each Markov number, and new connections with the Markov conjecture (Frobenius Uniqueness Conjecture), which rely on Hirzebruch-Jung continued fractions of Wahl singularities."）

**van Son**, *Uniqueness conjectures for extended Markov numbers*, arXiv:1911.00746v1（6 页）。

> Conjecture 1 (Uniqueness conjecture, Frobenius 1913). Markov triples are uniquely defined by their largest element.
> Theorem 13（label `theorem: uniq break`）. The uniqueness conjecture for general Markov numbers does not hold for any graph 𝒯_n, where n is a positive integer.

**Luo–Marković**, *Unique extremality of affine maps on plane domains*, arXiv:2503.14921v1。摘要："We prove that affine maps are uniquely extremal quasiconformal maps on the complement of a well distribute set in the complex plane answering a conjecture from [markovic]."（`[已核实-摘要]`；与 Markov 唯一性猜想**无**直接关系——这里的 "Marković" 是作者名；收录仅因标题含 "Unique extremality"。）

## 4. 2018–2026 arXiv 论文清单（问题 1）

按 arXiv ID（即首次公布时间）倒序。`v` 列是 abs 页显示的最新版本号；`书目/备注` 列是 abs 页的 journal-ref 与 comments。
核实等级：`[已核实-摘要]` = 已抓取 arXiv abs 页并读摘要；`[待核]` = 仅来自 arXiv 搜索列表（标题、作者、日期可信，摘要未逐篇核对）。
标题里不含 Markov/Markoff 但与猜想相关的 6 篇列在 §4.2。

### 4.1 标题含 Markov / Markoff 的论文（92 篇）

| arXiv ID | v1 日期 | v | 作者 | 标题 | 核心结论 / 与唯一性猜想的关系 | 书目/备注 | 等级 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| [2612.36937](https://arxiv.org/abs/2612.36937) | 2026-12-22 | v1 | Enrico Jabara | Connectivity of Markoff graphs modulo primes | 证明 Baragar 猜想：p ≥ 5 时 x²+y²+z²=xyz 的每个非零 mod p 解都可由 (3,3,3) 经 Vieta 对合到达。模 p 连通性，与唯一性无直接关系。 | 37 pages. Computational programs and instructions for reproducing the calculations are included as ancillary files | [已核实-摘要] |
| [2612.33274](https://arxiv.org/abs/2612.33274) | 2026-12-20 | v1 | Junmin Yan | Polynomial Markoff Unicity in Characteristic Zero | 特征 0 多项式环上的 Markoff 唯一性（多项式模拟），见 §2.4。不是整数猜想的证明。 |  | [已核实-摘要] |
| [2612.28602](https://arxiv.org/abs/2612.28602) | 2026-12-17 |  | Shohei Satake, Yoshinori Yamasaki | On the giant component in Markoff-Hurwitz graphs | Markoff–Hurwitz 图 mod p 的巨连通分量大小估计（改进 Vyugin 2509.19289）。无直接关系。 |  | [待核] |
| [2612.27711](https://arxiv.org/abs/2612.27711) | 2026-12-16 |  | Mirian Abdón, Daniela Oliveira, Juliane Capaverde, Mariana Pérez, Melina Privitelli | Point estimates for generalized fully triangular and Markoff-Hurwitz equations over finite fields | 有限域上广义三角/Markoff–Hurwitz 方程有理解数的点估计。无直接关系。 |  | [待核] |
| [2612.09660](https://arxiv.org/abs/2612.09660) | 2026-12-06 |  | Mikhail Dalinger | Markov Polynomials and Cohn Matrices | Markov 多项式与 Cohn 矩阵（摘要被截断，未读全文）。与唯一性无直接关系。 |  | [待核] |
| [2611.27627](https://arxiv.org/abs/2611.27627) | 2026-11-20 | v1 | Nicolas Nagel, Friedrich Pillichshammer | Generalized Markov numbers and plane lattices | 广义 Markov 方程 x²+y²+z²=kxyz−k+3 的整数解给出低偏差格点规则。应用方向。 |  | [已核实-摘要] |
| [2611.24452](https://arxiv.org/abs/2611.24452) | 2026-11-18 |  | Mingxu Jiang | An Explicit Uniform Connectivity Bound for Generalized Markoff Graphs | 广义 Markoff 曲面 mod p 连通性的显式一致界（p > 10^180，D ≠ 4）。无直接关系。 |  | [待核] |
| [2611.23168](https://arxiv.org/abs/2611.23168) | 2026-11-17 |  | Yosef Berman, Nathaniel Kingsbury-Neuschotz | Congruence Patterns in Spectral Gaps of mod $p$ Markoff Graphs | mod p Markoff 图第二特征值的下界（三个同余类素数族）。谱方向，无直接关系。 |  | [待核] |
| [2611.07454](https://arxiv.org/abs/2611.07454) | 2026-11-05 |  | Zheshuai Tian, Dasheng Wei | Brauer groups of generalised Markoff surfaces | 广义 Markoff 曲面的 Brauer 群计算与反例。算术几何，无直接关系。 |  | [待核] |
| [2611.01007](https://arxiv.org/abs/2611.01007) | 2026-10-31 |  | Hu Tan, Ying Zhang | A Computational Verification of the Markov Uniqueness Conjecture for $z\leq 10^{500000}$ | 计算验证 z ≤ 10^500000，见 §2.2。**直接相关（计算验证）**。 |  | [待核] |
| [2610.36069](https://arxiv.org/abs/2610.36069) | 2026-10-26 | v1 | Morten S. Risager | Counting Markov triples and simple geodesics | 计数 M(x) = C(log 3x)² + o(log x)，首个次 log 误差项；若唯一性成立则 M(x) 即 Markov 数计数。**直接相关（等价表述）**。 | 21 pages, 5 figures. All comments welcome | [已核实-摘要] |
| [2610.24331](https://arxiv.org/abs/2610.24331) | 2026-10-16 |  | Byungchul Cha, Dong Han Kim | Markoff spectra of Hecke groups | Hecke 群（q ≥ 5）Markoff 谱初始离散部分的分类。谱方向。 |  | [待核] |
| [2610.16407](https://arxiv.org/abs/2610.16407) | 2026-10-12 |  | William Y. Chen | Stable reduction and large Nielsen orbits on generalized Markoff surfaces | 广义 Markoff 曲面 mod p 的 SL(2,ℤ) 轨道大小下界。无直接关系。 |  | [待核] |
| [2610.13528](https://arxiv.org/abs/2610.13528) | 2026-10-09 |  | Dasheng Wei | Campana strong approximation on generalized Markoff surfaces | 广义 Markoff 曲面的 Campana 强逼近。无直接关系。 |  | [待核] |
| [2609.28097](https://arxiv.org/abs/2609.28097) | 2026-09-23 | v1 | Yasuaki Gyoda | An Introduction to the Lagrange and Markov Spectra through the Lens of Generalized Markov Numbers | 181 页综述：Lagrange/Markov 谱与广义 Markov 数，含 Frobenius 唯一性猜想的推广。**背景/工具**。 | 181 pages, minor corrections. A self-contained expository survey of the Lagrange and Markov spectra and their connections with generalized Markov numbers, with … | [已核实-摘要] |
| [2609.14149](https://arxiv.org/abs/2609.14149) | 2026-09-12 | v1 | Cormac O'Sullivan | Patterns in the Markov numbers and their generalizations | 任意实 D 的 Markov 树与编码函数；§7 给出唯一性的等价表述（Lemma 7.1、Thm 7.2）。**直接相关（等价表述）**。 | 49 pages, 18 figures | [已核实-摘要] |
| [2608.07880](https://arxiv.org/abs/2608.07880) | 2026-08-07 |  | Jie Ma, Mengxi Yang, Zichen Yang | Sharp vertex connectivity of the Markoff graphs modulo $p$ | mod p Markoff 图的尖锐点连通度。无直接关系。 |  | [待核] |
| [2605.26951](https://arxiv.org/abs/2605.26951) | 2026-05-26 | v1 | Yasuaki Gyoda | Words for generalized Markov numbers | 广义 Markov 数的字框架与 Markov–monodromy 矩阵。工具。 | 22 pages, correction of calculation errors in the word tree | [已核实-摘要] |
| [2604.17445](https://arxiv.org/abs/2604.17445) | 2026-04-19 | v1 | Esther Banaian, Min Huang | Orderings of Generalized k-Markov Numbers | 广义 k-Markov 数沿直线单调性的完整分类；为 k 版 Frobenius 唯一性猜想提供证据。**相关（部分结果）**。 | Comments are welcome! | [已核实-摘要] |
| [2604.17069](https://arxiv.org/abs/2604.17069) | 2026-04-18 | v1 | Oleg Karpenkov, Yefei Ma | Wug-snake graphs and Markov numbers of matrix semigroups | wug-snake 图、矩阵半群的 Markov 数与 Frobenius 映射的矩阵推广。工具。 | 53 pages; v3: added discussions on the construction of minimal rank wug-snake graphs, corrected typos and added more details to several examples | [已核实-摘要] |
| [2603.23306](https://arxiv.org/abs/2603.23306) | 2026-03-24 |  | David Alfaya, Luis Ángel Calvo, Pedro-José Cazorla, Javier Rodrigo, Anitha Srinivasan | Branches of Markoff $m$-triples with two $k$-Fibonacci components | 含两个 k-Fibonacci 分量的 Markoff m-三元组分支分类。无直接关系。 |  | [待核] |
| [2602.17717](https://arxiv.org/abs/2602.17717) | 2026-02-16 | v1 | Spencer Scutt, Mark Turpin | Markov Number Graphs Extended to all Integer Triples | 把 Markov 三元组的连边公式用于一般整数三元组并分类所得图。无直接关系。 | 20 pages, 22 figures | [已核实-摘要] |
| [2602.14802](https://arxiv.org/abs/2602.14802) | 2026-02-16 | v1 | Léa Bittmann, Perrine Jouteur, Ezgi Kantarcı Oğuz, Melody Molander, Emine Yıldırım | A mirror deformation of Markov numbers | 镜像形变 Markov 方程与 mirror Markov 数；q-形变方向。 | 23 pages | [已核实-摘要] |
| [2512.21963](https://arxiv.org/abs/2512.21963) | 2025-12-26 |  | Shohei Satake, Yoshinori Yamasaki | Topological properties of generalized Markoff mod $p$ graphs | 广义 Markoff mod p 图的拓扑性质（非平面性等）。无直接关系。 |  | [待核] |
| [2512.04026](https://arxiv.org/abs/2512.04026) | 2025-12-03 | v1 | Esther Banaian | Orderings of k-Markov Numbers | k-Markov 数满足 Aigner 三猜想（k=0 即经典）。**直接相关（部分结果）**。 | 27 pages, many figures, comments are very welcome! v2: Changed numbering system, updated several proofs (most prominently, the proof of what is now Prop 43), co… | [已核实-摘要] |
| [2511.23401](https://arxiv.org/abs/2511.23401) | 2025-11-28 |  | Elisa Bellah, Claire Dunn, Vernon Naidu, Alette Wells | Connectedness of special points in the Markoff mod $p$ graphs | Markoff mod p 图中特殊点的连通性（与「每个 mod p 解可提升为整数解」的猜想相关）。无直接关系。 |  | [待核] |
| [2511.03428](https://arxiv.org/abs/2511.03428) | 2025-11-05 |  | Zhichao Chen, Zelin Jia | Tropicalization and cluster asymptotic phenomenon of generalized Markov equations | 广义 Markov 方程的 tropical 化与 cluster 渐近现象。**tropical 方向**。 |  | [待核] |
| [2510.10151](https://arxiv.org/abs/2510.10151) | 2025-10-11 |  | Tianyi Tao, Bohan Yang | Markov's equation is not partition regular | Markov 方程不是 partition regular（加性组合）。无直接关系。 |  | [待核] |
| [2510.07577](https://arxiv.org/abs/2510.07577) | 2025-10-08 |  | Daniel E. Martin | Markoff triples and Nielsen equivalence in $\text{SL}_2(\mathbb{F}_p)$ | Markoff 三元组与 SL(2,𝔽_p) 的 Nielsen 等价。模 p 方向。 |  | [待核] |
| [2509.19289](https://arxiv.org/abs/2509.19289) | 2025-09-23 |  | Ilya V. Vyugin | On the structure of solutions graph of the Markoff-Hurwitz equation and recurrence sequences | Markoff–Hurwitz 方程 mod p 解图结构与递推序列。无直接关系。 |  | [待核] |
| [2509.02187](https://arxiv.org/abs/2509.02187) | 2025-09-02 |  | Matthew de Courcy-Ireland, Matthew Litman, Yuma Mizuno | Divisibility by $p$ for Markoff-like Surfaces | Markoff-like 曲面 mod p 的典型轨道大小被 p 整除。无直接关系。 |  | [待核] |
| [2508.21671](https://arxiv.org/abs/2508.21671) | 2025-08-29 |  | João C. C. Vargas | Markoff triples and generating pairs of $\mathrm{SL}_2(\mathbb{F}_p)$ | Markoff 三元组与 SL(2,𝔽_p) 生成对。模 p 方向。 |  | [待核] |
| [2508.18191](https://arxiv.org/abs/2508.18191) | 2025-08-25 |  | Miriam Abdon, Daniela Alves de Oliveira, Juliane Capaverde, Mariana Pérez, Melina Privitelli | Estimates on the number of rational solutions of Markoff-Hurwitz equations over finite fields | Markoff–Hurwitz 型方程 mod q 有理解数估计。无直接关系。 |  | [待核] |
| [2507.19080](https://arxiv.org/abs/2507.19080) | 2025-07-25 | v1 | Sam Evans, Perrine Jouteur, Sophie Morier-Genoud, Valentin Ovsienko | On $q$-deformed Markov numbers. Cohn matrices and perfect matchings with weighted edges | 每个 Markov 数有唯一的 q-形变；q-Markov 数与 Cohn 矩阵的迹。q-形变方向。 | 26 pages, 16 figures | [已核实-摘要] |
| [2507.06900](https://arxiv.org/abs/2507.06900) | 2025-07-09 | v1 | Esther Banaian, Yasuaki Gyoda | Cluster algebraic interpretation of generalized Markov numbers and their matrixizations | 广义 Markov 数的 cluster 代数解释与矩阵化。工具。 | 76 pages, introduction expanded, references added, and proofs revised | [已核实-摘要] |
| [2506.08358](https://arxiv.org/abs/2506.08358) | 2025-06-09 |  | Byungchul Cha, Dong Han Kim, Deokwon Sim | On the Markoff spectrum on the Hecke group of index six | Hecke 群 H₆ 的 Markoff/Lagrange 谱。谱方向。 |  | [待核] |
| [2506.04299](https://arxiv.org/abs/2506.04299) | 2025-06-04 | v1 | Robert A. Gore | Patterns Within the Markov Tree | 声称「解决」唯一性猜想，见 §2.1。**直接相关（声称证明，论证有缺口）**。 | 23 Pages, 5 Figures. Updated Section 2 | [已核实-摘要] |
| [2504.10992](https://arxiv.org/abs/2504.10992) | 2025-04-15 |  | Quang-Duc Dao | Rational and integral points on Markoff-type K3 surfaces | Markoff 型 K3 曲面的有理点与整点。算术几何。 |  | [待核] |
| [2503.21872](https://arxiv.org/abs/2503.21872) | 2025-03-27 | v1 | Gregg Musiker | Super Markov Numbers and Signed Double Dimer Covers | 超 Markov 数（Grassmann 整数解）与带符号双二聚体覆盖。形变方向。 | 36 pages, 19 figures | [已核实-摘要] |
| [2502.18976](https://arxiv.org/abs/2502.18976) | 2025-02-26 |  | Seung Uk Jang | Residual Transitivity implies Minimality for Markoff Surfaces over $p$-adic Integers, by Means of $p$-adic Flows | Markoff 曲面 p-进整数点的残差传递性 ⇒ 极小性。p-进方向。 |  | [待核] |
| [2502.15960](https://arxiv.org/abs/2502.15960) | 2025-02-21 |  | Daniel E. Martin | A new proof of Chen's theorem for Markoff graphs | Chen 定理（Markoff mod p 图连通分量大小被 p 整除）的新证明。模 p。 |  | [待核] |
| [2502.15101](https://arxiv.org/abs/2502.15101) | 2025-02-20 |  | Rafael B. Andrist | Holomorphic automorphisms of Markov-type surfaces | Markov 型曲面的全纯自同构。复几何。 |  | [待核] |
| [2501.14882](https://arxiv.org/abs/2501.14882) | 2025-01-24 | v1 | S. J. Evans, A. P. Veselov, B. Winn | Arithmetic and geometry of Markov polynomials | Markov 多项式系数的算术与几何，提出若干新猜想。无直接关系。 | Slightly revised version with 8 references added | [已核实-摘要] |
| [2411.02629](https://arxiv.org/abs/2411.02629) | 2024-11-04 |  | Vladimir Mitankin, Justin Uhlemann | Local-global principles for semi-integral points on Markoff orbifold pairs | Markoff orbifold 对上半整点的局部-整体原理。算术几何。 |  | [待核] |
| [2409.13885](https://arxiv.org/abs/2409.13885) | 2024-09-20 |  | D. Alfaya, L. A. Calvo, A. Martínez de Guinea, J. Rodrigo, A. Srinivasan | Markoff $m$-triples with $k$-Fibonacci components | 含 k-Fibonacci 分量的 Markoff m-三元组分类。无直接关系。 |  | [待核] |
| [2408.06846](https://arxiv.org/abs/2408.06846) | 2024-08-13 |  | Hrishabh Mishra | Integral Hasse principle for Markoff type cubic surfaces | Markoff 型三次曲面整 Hasse 原理失效次数的上界。算术几何。 |  | [待核] |
| [2407.08203](https://arxiv.org/abs/2407.08203) | 2024-07-11 | v1 | Yasuaki Gyoda, Shuhei Maruyama, Yusuke Sato | SL(2,Z)-matrixizations of generalized Markov numbers | k-广义 Markov 数的 SL(2,ℤ) 矩阵化（Cohn 矩阵、Markov–monodromy 矩阵）。工具。 | 76 pages, 28 figures, minor corrections | [已核实-摘要] |
| [2405.08509](https://arxiv.org/abs/2405.08509) | 2024-05-14 |  | D. Alfaya, L. A. Calvo, A. Martínez de Guinea, J. Rodrigo, A. Srinivasan | A classification of Markoff-Fibonacci m-triples | Markoff–Fibonacci m-三元组分类。无直接关系。 |  | [待核] |
| [2403.07668](https://arxiv.org/abs/2403.07668) | 2024-03-12 | v1 | Nathan Bonin | Conditions of positivity on a shadow Markoff Tree | shadow Markoff 树（对偶数上的 Markov 方程）的正性条件。无直接关系。 | Journal of Integer Sequences, Vol. 27 (2024), 1 47 23 11 2 3 6 Article 24.8.3 | [已核实-摘要] |
| [2402.19300](https://arxiv.org/abs/2402.19300) | 2024-02-29 |  | Zachary Greenberg, Dani Kaufman, Anna Wienhard | -like Properties of Matrices Over Noncommutative Rings and Generalizations of Markov Numbers | 非交换环上 2×2 矩阵的 SL(2)-like 性质与 Markov 数的推广。工具。 |  | [待核] |
| [2401.00630](https://arxiv.org/abs/2401.00630) | 2023-12-31 |  | Colby Austin Brown | An almost linear time algorithm testing whether the Markoff graph modulo $p$ is connected | 判定 Markoff mod p 图连通性的近线性时间算法。模 p 算法。 |  | [待核] |
| [2312.07890](https://arxiv.org/abs/2312.07890) | 2023-12-12 |  | Eunju Shin | Fundamental domain for the Markoff-Hurwitz equation | Markoff–Hurwitz 方程的基本域。无直接关系。 |  | [待核] |
| [2312.07329](https://arxiv.org/abs/2312.07329) | 2023-12-12 | v1 | Yasuaki Gyoda, Shuhei Maruyama | Uniqueness theorem of generalized Markov numbers that are prime powers | k-广义 Markov 数在 b = p、2p、p^m、2p^m（附条件）时的唯一性。**直接相关（部分结果）**。 | 20 pages except Appendix A (List of $k$-generalized Markov primes), minor change in definition of some terms, minor corrections | [已核实-摘要] |
| [2311.11468](https://arxiv.org/abs/2311.11468) | 2023-11-19 |  | Elisa Bellah, Siran Chen, Elena Fuchs, Lynnelle Ye | Bounding Lifts of Markoff Triples mod $p$ | Markoff 三元组 mod p 提升的界（强逼近的定量版本）。模 p。 |  | [待核] |
| [2310.17957](https://arxiv.org/abs/2310.17957) | 2023-10-27 | v1 | Giancarlo Urzúa, Juan Pablo Zúñiga | The birational geometry of Markov numbers | Markov 数的双有理几何；与 Frobenius 唯一性猜想的新联系（HJ 连分数、Wahl 奇点）。**直接相关（框架）**。 |  | [已核实-摘要] |
| [2310.05454](https://arxiv.org/abs/2310.05454) | 2023-10-09 |  | Hajime Kaneko, Wolfgang Steiner | Markoff-Lagrange spectrum of one-sided shifts | 单边移位的 Markoff–Lagrange 谱。谱方向。 |  | [待核] |
| [2308.07579](https://arxiv.org/abs/2308.07579) | 2023-08-15 |  | Jillian Eddy, Elena Fuchs, Matthew Litman, Daniel Martin, Nico Tripeny | Connectivity of Markoff mod-p graphs and maximal divisors | Markoff mod p 图对 p > 3.448×10^392 连通。模 p。 |  | [待核] |
| [2307.10470](https://arxiv.org/abs/2307.10470) | 2023-07-19 |  | A. Srinivasan, L. A. Calvo | Minimal triples for a generalized Markoff equation | 广义 Markoff 方程 a²+b²+c²=3abc+m 的极小三元组。无直接关系。 |  | [待核] |
| [2302.11515](https://arxiv.org/abs/2302.11515) | 2023-02-22 |  | Quang-Duc Dao | Brauer-Manin obstruction for Wehler K3 surfaces of Markoff type | Markoff 型 Wehler K3 曲面的 Brauer–Manin 阻碍。算术几何。 |  | [待核] |
| [2212.09852](https://arxiv.org/abs/2212.09852) | 2022-12-19 | v1 | Sebastien Labbé, Mélodie Lapointe, Wolfgang Steiner | A $q$-analog of the Markoff injectivity conjecture holds | q-模拟的 Markoff 单射猜想成立（q = exp(iπ/3) 处求值）。**直接相关（q-模拟）**。 | Algebraic Combinatorics 6 (2023) 1677-1685；v1: 9 pages, 2 figures. v2: 10 pages, 2 figures. v3: fixed few typos. v4: fixed an error in the statement of Theorem 3.2 | [已核实-摘要] |
| [2211.08511](https://arxiv.org/abs/2211.08511) | 2022-11-15 |  | Joseph H. Silverman | A Heuristic Subexponential Algorithm to Find Paths in Markoff Graphs Over Finite Fields | Markoff 图 mod p 中找路径的启发式亚指数算法。无直接关系。 |  | [待核] |
| [2210.12982](https://arxiv.org/abs/2210.12982) | 2022-10-24 |  | Markus Perling | Unfocused notes on the Markoff equation and T-Singularities | Markoff 方程与 T-奇点（加权射影平面 𝔓(e²,f²,g²) 的极小解消）。间接相关。 |  | [待核] |
| [2210.07366](https://arxiv.org/abs/2210.07366) | 2022-10-13 |  | Esther Banaian, Archan Sen | A Generalization of Markov Numbers | 由轨形广义 cluster 代数引出的 Markov 数推广。工具。 |  | [待核] |
| [2209.10436](https://arxiv.org/abs/2209.10436) | 2022-09-21 |  | Evan M. O'Dorney | Large orbits on Markoff-type K3 surfaces over finite fields | Markoff 型 K3 曲面 mod p 的大轨道。无直接关系。 |  | [待核] |
| [2208.10595](https://arxiv.org/abs/2208.10595) | 2022-08-22 | v1 | Kristin DeVleming, David Stapleton | Smooth limits of plane curves of prime degree and Markov numbers | 素数次数平面曲线的光滑极限与 Markov 数（猜想：p 不是 Markov 数时极限仍是平面曲线）。代数几何中的 Markov 数。 | 49 pages, comments welcome! Updated to correct figure compile error in previous version | [已核实-摘要] |
| [2207.02627](https://arxiv.org/abs/2207.02627) | 2022-07-06 | v1 | A. Muhammed Uludağ, Esra Ünal Yılmaz | Composition laws on the Fricke surface and Markov triples | Fricke 曲面与「双」Fricke 曲面的复合律（Markov 三元组的平方为其解）。**Fricke–Vogt 方向**。 |  | [已核实-摘要] |
| [2206.05517](https://arxiv.org/abs/2206.05517) | 2022-06-11 |  | Ezgi Kantarcı Oğuz | Oriented posets, Rank Matrices and q-deformed Markov Numbers | 定向偏序集、秩矩阵与 q-形变 Markov 数。q-形变方向。 |  | [待核] |
| [2206.05441](https://arxiv.org/abs/2206.05441) | 2022-06-11 |  | Dong Han Kim, Deokwon Sim | The Markoff and Lagrange spectra on the Hecke group H4 | Hecke 群 H₄ 的 Markoff/Lagrange 谱。谱方向。 |  | [待核] |
| [2204.11443](https://arxiv.org/abs/2204.11443) | 2022-04-25 | v1 | Min Huang | On the monotonicity of the generalized Markov numbers | 用 Markov 距离与 Ptolemy 不等式确定广义 Markov 数沿给定斜率直线的单调性。**相关（排序方法）**。 |  | [已核实-摘要] |
| [2202.07142](https://arxiv.org/abs/2202.07142) | 2022-02-14 |  | Quang-Duc Dao | Brauer-Manin obstruction for integral points on Markoff-type cubic surfaces | Markoff 型三次曲面整点的 Brauer–Manin 阻碍。算术几何。 |  | [待核] |
| [2201.12588](https://arxiv.org/abs/2201.12588) | 2022-01-29 |  | Elena Fuchs, Matthew Litman, Joseph H. Silverman, Austin Tran | Orbits on K3 Surfaces of Markoff Type | Markoff 型 K3 曲面的轨道。无直接关系。 |  | [待核] |
| [2110.11030](https://arxiv.org/abs/2110.11030) | 2021-10-21 |  | Amit Ghosh, Chen Meiri, Peter Sarnak | Commutators in $\mathrm{SL}_2$ and Markoff surfaces I | SL(2) 中换位子方程的局部-整体原理与 Markoff 曲面。算术。 |  | [待核] |
| [2107.10906](https://arxiv.org/abs/2107.10906) | 2021-07-22 |  | Elena Fuchs, Kristin Lauter, Matthew Litman, Austin Tran | A Cryptographic Hash Function from Markoff Triples | 基于 Markoff 三元组的密码哈希函数。应用。 |  | [待核] |
| [2106.15886](https://arxiv.org/abs/2106.15886) | 2021-06-30 | v1 | Sébastien Labbé, Mélodie Lapointe | The $q$-analog of the Markoff injectivity conjecture over the language of a balanced sequence | 平衡序列语言上 q-模拟 Markoff 单射性。**直接相关（q-模拟）**。 | Combinatorial Theory 2 (2022) #9；v1: 17 pages, 5 figures, 1 table; v2: 18 pages, restated results in terms of nonnegativity of coefficients of polynomials; v3: 20 pages, improvements made after… | [已核实-摘要] |
| [2105.12411](https://arxiv.org/abs/2105.12411) | 2021-05-26 |  | Matthew de Courcy-Ireland | Non-planarity of Markoff graphs mod p | Markoff 图 mod p 的非平面性。模 p。 |  | [待核] |
| [2105.10916](https://arxiv.org/abs/2105.10916) | 2021-05-23 | v1 | DoYong Kwon | A comment on the paper "Continued fractions and orderings on the Markov numbers, Adv. Math. 370 (2020), 107231" | 指出 Rabideau–Schiffler (Adv. Math. 370) 固定分子猜想证明不完整且有逻辑错误。**直接相关（证明核查）**。 | 6 pages, reference [3] added | [已核实-摘要] |
| [2011.12940](https://arxiv.org/abs/2011.12940) | 2020-11-25 |  | William Chen | Nonabelian level structures, Nielsen equivalence, and Markoff triples | 非交换 level 结构、Nielsen 等价与 Markoff 三元组。模 p。 |  | [待核] |
| [2010.13010](https://arxiv.org/abs/2010.13010) | 2020-10-24 | v1 | Kyungyong Lee, Li Li, Michelle Rabideau, Ralf Schiffler | On the ordering of the Markov numbers | Markov 数排序的斜率定理（−8/7、−5/4）与重数上界。**直接相关（部分结果）**。 |  | [已核实-摘要] |
| [2010.10335](https://arxiv.org/abs/2010.10335) | 2020-10-20 | v1 | Clément Lagisquet, Edita Pelantová, Sébastien Tavenas, Laurent Vuillon | On the Markov numbers: fixed numerator, denominator, and sum conjectures | Aigner 三猜想（固定分子/分母/和）的证明；广义 (p,q) 唯一性猜想。**直接相关（部分结果）**。 | 28 pages, 7 figures | [已核实-摘要] |
| [2008.12913](https://arxiv.org/abs/2008.12913) | 2020-08-29 | v1 | Takeyoshi Kogiso | $q$-Deformations and $t$-deformations of Markov triples | Markov 三元组的 q-形变与 t-形变。q-形变方向。 |  | [已核实-摘要] |
| [2008.04061](https://arxiv.org/abs/2008.04061) | 2020-08-03 | v1 | Genki Shibukawa | An equivalent condition for the Markov triples and the Diophantine equation $a^2+b^2+c^2=abcf(a,b,c)$ | Markov 三元组的等价条件（Rademacher）。间接相关。 | 3 pages | [已核实-摘要] |
| [2005.13935](https://arxiv.org/abs/2005.13935) | 2020-05-28 |  | Hayder Hashim, László Szalay, Szabolcs Tengely | Markoff-Rosenberger triples and generalized Lucas sequences | Markoff–Rosenberger 三元组与广义 Lucas 序列。无直接关系。 |  | [待核] |
| [2003.05584](https://arxiv.org/abs/2003.05584) | 2020-03-11 |  | Ricardo Conceição, Rachael Kelly, Samuel VanFossen | The Markoff equation over polynomial rings | 多项式环上的 Markoff 方程（与 Yan 2612.33274 同方向）。间接相关。 |  | [待核] |
| [1911.06170](https://arxiv.org/abs/1911.06170) | 2019-11-14 |  | Shigeki Akiyama, Hajime Kaneko | Multiplicative analogue of Markoff-Lagrange spectrum and Pisot numbers | Markoff–Lagrange 谱的乘法模拟与 Pisot 数。谱方向。 |  | [待核] |
| [1911.00746](https://arxiv.org/abs/1911.00746) | 2019-11-02 | v1 | Matty van Son | Uniqueness conjectures for extended Markov numbers | 扩展 Markov 数的唯一性猜想及其反例。**直接相关（推广的反例）**。 |  | [已核实-摘要] |
| [1904.06864](https://arxiv.org/abs/1904.06864) | 2019-04-15 |  | Sheng Chen | Integral points on twisted Markoff surfaces | 扭曲 Markoff 曲面的整点与 Brauer–Manin 阻碍。算术几何。 |  | [待核] |
| [1812.07275](https://arxiv.org/abs/1812.07275) | 2018-12-18 |  | Matthew de Courcy-Ireland, Seungjae Lee | Experiments with the Markoff surface | Markoff 曲面 mod p 强逼近的实验（p < 3000）。模 p。 |  | [待核] |
| [1811.00113](https://arxiv.org/abs/1811.00113) | 2018-10-31 |  | Matthew de Courcy-Ireland, Michael Magee | Kesten-McKay law for the Markoff surface mod p | Markoff 曲面 mod p 图特征值的 Kesten–McKay 律。模 p/谱。 |  | [待核] |
| [1809.01688](https://arxiv.org/abs/1809.01688) | 2018-09-05 | v1 | Oleg Karpenkov, Matty van-Son | Generalised Markov numbers | 广义 Markov 数与广义 Markov 唯一性猜想的反例。**直接相关（推广的反例）**。 | 50 pages | [已核实-摘要] |
| [1808.01584](https://arxiv.org/abs/1808.01584) | 2018-08-05 |  | J. -L. Colliot-Thélène, Dasheng Wei, Fei Xu | Brauer-Manin obstruction for Markoff surfaces | Markoff 曲面的 Brauer–Manin 阻碍。算术几何。 |  | [待核] |
| [1807.10223](https://arxiv.org/abs/1807.10223) | 2018-07-26 |  | Daniel Loughran, Vladimir Mitankin | Integral Hasse principle and strong approximation for Markoff surfaces | Markoff 曲面的整 Hasse 原理与强逼近。算术几何。 |  | [待核] |
| [1801.07155](https://arxiv.org/abs/1801.07155) | 2018-01-22 | v1 | Michelle Rabideau, Ralf Schiffler | Continued fractions and orderings on the Markov numbers | 固定分子猜想的证明。**直接相关（部分结果）**。 | 16 pages | [已核实-摘要] |

### 4.2 标题不含 Markov 但与猜想相关的论文

| arXiv ID | v1 日期 | 作者 | 标题 | 核心结论 / 与唯一性猜想的关系 | 等级 |
| --- | --- | --- | --- | --- | --- |
| [2609.32450](https://arxiv.org/abs/2609.32450) | 2026-09-26 | Shin-ichi Yasutomi | On the Ordering and Injectivity of Lagrange Constants Associated with Certain Substitutions | 对替换 φ_{a,a+1} 生成的连分数，a ≥ 2 时 x ↦ 拉格朗日常数在 ℚ∩[0,1] 上单射（原文：an analogue of the Markoff Uniqueness Conjecture）。类比，非原猜想。 | [已核实-摘要] |
| [2605.14574](https://arxiv.org/abs/2605.14574) | 2026-05-14 | Nhat Minh Doan, Xiaobin Li, Van Nguyen | Stable-norm boundary geometry on once-punctured tori | 一次穿孔环面稳定范数球的边界几何；推论：每个 Markov 数 m 的纤维 #λ_M⁻¹(m) ≤ C(log log(3m))²。**直接相关（部分结果）**。 | [已核实-摘要] |
| [2503.14921](https://arxiv.org/abs/2503.14921) | 2025-03-19 | Qiliang Luo, Vladimir Marković | Unique extremality of affine maps on plane domains | 仿射映射在平面区域补集上的唯一极值性（回答 Marković 的猜想）。与 Markov 唯一性猜想无关，仅因标题含 Unique extremality 命中。 | [已核实-摘要] |
| [2312.05394](https://arxiv.org/abs/2312.05394) | 2023-12-08 | Jonah Gaster | Twist numbers on hyperbolic once-punctured tori | 一次穿孔环面上简单测地线的 twist number；动机是 Markov 唯一性猜想。相关（几何方法）。 | [已核实-摘要] |
| [2105.00496](https://arxiv.org/abs/2105.00496) | 2021-05-02 | Alessandro De Luca, Marcia Edson, Luca Q. Zamboni | Extremal values of semi-regular continuants and codings of interval exchange transformations | 半正则 continuant 的极值与区间交换变换编码；Markoff 性质出现。间接相关。 | [已核实-摘要] |
| [2404.16810](https://arxiv.org/abs/2404.16810) | 2024-04-25 | Giorgos Kotsovolis | The Spectrum of $\mathbb{Q}$-Isotropic Binary Quadratic Forms | ℚ-各向同性二元二次型的谱（与 Markov/Lagrange 谱相邻）。间接相关。 | [已核实-摘要] |

## 5. "算术张量几何"（arithmetic tensor geometry）到底是什么（问题 3）

### 5.1 出处

- **[已验证]** 出处：OpenAI, *Arithmetic tensor geometry*，预印本，日期 "December 9, 2026"，作者栏为 "OpenAI"。存放于 GitHub 仓库 `openai/math`：`preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex`（commit `0a7d702ba75db81ba09de7600adeefcd637588c1`，LaTeX 源 8,156 行，428,909 字节，已下载到 `/tmp/markov-lit-recent/openai/atg_main.tex`）。`[已核实-原文]`
- **[已验证]** 在 `openai/math` 的 `CONTENTS.md` 中属于 family 382 "Arithmetic tensor geometry, periods and transcendence"，同族论文还有 *Adelic comparison for tensors and Hodge filtrations*、*Monodromy and algebraic relations among periods*、*Schanuel's conjecture*（均为 2026-12-11）。`[已核实-原文]`
- **[待核]** 篇幅"104 页"来自新闻报道（36氪 / 腾讯新闻 2026-12-13、2026-12-22 的文章），我未编译 PDF 核对页数。
- **[已验证]** 仓库 README 自述："This collection includes results at different stages of verification. Not all have accompanying Lean formalizations… Some of the unformalized results could have issues… these manuscripts are best understood as a form of raw research data, rather than polished academic papers." 即这是 OpenAI 内部模型产出物的公开发布，**不是同行评议论文**。

### 5.2 核心定义与已证明的定理（原文摘要，逐字）

> We study how accurately an algebraic tensor can reproduce shared indices at one embedding of a number field when it admits simple approximations at other places.
> Place the tensor factors at points of a plane. The cost of a shared index is half the perimeter of the convex hull of its points times the binary logarithm of the number of possible values. A wire shares an index between two points. In this case the half-perimeter is their distance. Costs add under tensor product.
> Let Y be a product of shared indices of total cost w. Approximate Y^⊗n by a dyadic tensor that is a sum of subexponentially many images of wire products under linear maps acting separately at each point. Allow two errors, one tending to zero in relative Euclidean norm and one with entries divisible by 2^q for an integer q ≥ 1. If the dyadic tensor has o(q) binary fractional places, some wire product costs at least nw − o(n). Thus sharing n bits among the vertices of a unit equilateral triangle requires at least 3n/2 − o(n) bits of wire capacity in some summand. We apply the bound to limit the accuracy of simultaneous approximations at archimedean places and at places above a fixed prime.

（`atg_main.tex` 第 76–98 行，`[已核实-原文]`。）

- 目录结构（`\section` 级）：1 Introduction；2 A rank bound with two errors；3 Spectral points and distances between points；4 Copying an index within a Euclidean region；5 Modular comparison and Euclidean flats；6 A lower bound for shared indices at high precision；7 Recovering a lower bound from boundary data；8 The two-error bound for products of shared indices；9 Induction on the dimension of a flat；10–14 压缩与路由（wire substitution / permutation routing）；15 Spectral bounds and approximation across places；16 Spectral bounds for matrix products；17 The Gaussian cut formula for abelian codes；18 Spectral values of scored exterior powers。
- **[已验证]** `CONTENTS.md` 对 family 382 的概述声称："Proves Schanuel's conjecture over ℂ and its p-adic analogue for every prime. In particular, e and π are algebraically independent. … The conjectures of Leopoldt and Gross–Kuz'min hold for every number field and every prime."；family 385 声称证明 Beal 猜想并注明 "The proofs use height inequalities from arithmetic tensor geometry."；family 379（2026-11-24，*Euclidean geometry in the asymptotic spectrum of tensors*）声称 "The square matrix multiplication exponent is 9/4 over every field."。**这些都是仓库目录里的声称，我未核实其正确性**。

### 5.3 与 Markov 方程 / 唯一性猜想的关系

- **[已验证]** 没有关系（就我检索到的范围而言）。证据：
  1. `atg_main.tex` 全文中 `markov|markoff` 只命中 1 次（第 3461 行 "Such a choice exists by Markov's inequality"），指的是分析学里的 Markov 不等式。
  2. `openai/math` 的 `CONTENTS.md`（675,875 字节）中 `Markov` 只出现在 Banach 空间的 "Markov type / Markov cotype" 条目（family 327、332），没有任何 Markov 数、Markoff 方程或 Frobenius 猜想的条目。
  3. GitHub 代码搜索（`gh api search/code`）：`"Markov equation"` 在 `openai/math` 中 0 命中；`Markoff` 8 命中，全部在其它预印本的参考文献或引言里（例如 *Integral points on character varieties of curves* 的引言提到 Ghosh–Sarnak 关于 Markoff 三次曲面族的结果），与唯一性猜想无关。
- **[已验证]** arXiv 全字段检索 "arithmetic tensor geometry" 得 32 条。读了搜索列表摘要的 2026-12 论文中，2612.36054（Gao，摘要以 "In OpenAI's arithmetic …" 开头）、2612.21913（Feng，同上）、2612.31374（He，用它处理丢番图四元组的正则性猜想）是跟进 OpenAI 理论的论文；2612.31998、2612.24943 只涉及张量/算术函数；2612.34957 标题为 "ATG for LLMs"，是借用名字的机器学习论文。**没有一篇涉及 Markov 方程**（`[已核实-摘要]`）。
- 检索过的关键词与渠道：arXiv 全字段 "arithmetic tensor geometry"；`openai/math` 仓库 README / CONTENTS.md / main.tex 全文；GitHub 代码搜索 "Markoff"、"Markov equation"；web_search `"arithmetic tensor geometry"`、`"arithmetic tensor geometry" Markov equation uniqueness`。
- **`[推断]`** 用户把"算术张量几何"与 Markov 唯一性猜想联系起来，可能是因为它在 2026-12 的中文报道中被当作"AI 创造的新数学理论"的代表；但截至 2026-12-24，公开材料里没有它与该猜想的任何直接联系。若要建立联系，需要的是它关于"同时丢番图逼近精度"的下界能否用于 Pell 型方程的解的分布——这是我的猜测，没有文献支持。

---

## 6. 相关方向与唯一性猜想的关系（问题 4）

### 6.1 cluster 代数 / Fricke–Vogt 特征簇

- **关系**：Markov 数是 Markov quiver 的 cluster 变量（也等于蛇图的完美匹配数、Cohn 矩阵的 (1,2) 元）；唯一性猜想等价于 Christoffel 字上的映射 w ↦ μ(w)₁₂ 单射。Fricke–Vogt 特征簇给出 x²+y²+z²−xyz = 迹的 Markov 曲面，Markov 三元组是其整点。
- 代表文献：
  1. Labbé–Lapointe–Steiner, arXiv:2212.09852（Algebraic Combinatorics 6 (2023)）：q-模拟单射成立。`[已核实-原文]`
  2. Banaian–Gyoda, arXiv:2507.06900：广义 Markov 数的 cluster 代数解释、Cohn 矩阵与 Markov–monodromy 矩阵。`[已核实-摘要]`
  3. Uludağ–Yılmaz, arXiv:2207.02627：Fricke 曲面与"双"Fricke 曲面的复合律。`[已核实-摘要]`
  4. Schiffler, arXiv:2302.02185：cluster 代数与数论中的完美匹配问题（综述）。`[待核]`
  5. Gekhtman–Nakanishi, arXiv:1904.00971：渐近符号相干猜想（Markov quiver 为主要例子）。`[待核]`

### 6.2 双曲几何与 Teichmüller 理论

- **关系**：模环面（一次穿孔环面）上简单闭测地线的长度 ℓ 与 Markov 数 m 满足 ℓ = 2 arcosh(3m/2)；唯一性猜想即长度谱在简单闭测地线上的单射性。McShane–Rivin 单位球、稳定范数、McShane 恒等式是主要工具。
- 代表文献：
  1. Gaster–Loustau, arXiv:2008.07659（Proc. AMS 149 (2021)）：MUC ⇔ Σ(3−L_n) = 4−φ−√2。`[已核实-原文]`
  2. Doan–Li–Nguyen, arXiv:2605.14574：Markov 纤维 #λ_M⁻¹(m) ≤ C(log log(3m))²。`[已核实-原文]`
  3. Risager, arXiv:2610.36069：M(x) = C(log 3x)² + o(log x)。`[已核实-原文]`
  4. Gaster, arXiv:2312.05394（IMRN 2026）：twist number 的稠密性。`[已核实-原文]`
  5. Palesi, arXiv:2201.09088：迹 systole 与 sink constant（Bowditch 的 Markoff 映射）。`[已核实-摘要]`

### 6.3 tropical 几何

- **关系**：**[已验证]** 在本次检索中这是最薄弱的方向。arXiv 全字段检索 "tropical Markov equation" 只有 2 条，其中相关的是 Chen–Jia, arXiv:2511.03428（广义 Markov 方程的 tropical 化与 cluster 渐近现象，`[待核]`）；"tropical cluster algebra punctured torus" 0 条。
- **`[待验证]`** 理论上，Markov 方程的正实解 / 簇的 tropical 点与 Fock–Goncharov 簇理论有联系，但我在 2018 年后的 arXiv 上没有找到直接讨论"热带方法与唯一性猜想"的论文。这一结论受检索词限制。

### 6.4 强逼近与模 p 的 Markoff 图

- **关系**：强逼近断言 mod p 的 Markoff 方程解可提升为整数解（Bourgain–Gamburd–Sarnak 2016，经典）；模 p 的 Markoff 图的连通性、谱、轨道大小是 2018–2026 最活跃的方向之一。它**不直接给出**唯一性，但提供了 Markov 三元组分布的定量信息与算法。
- 代表文献：
  1. Eddy–Fuchs–Litman–Martin–Tripeny–Vanyo, arXiv:2308.07579：p > 3.448×10^392 时 mod p 图连通。`[待核]`
  2. Jabara, arXiv:2612.36937（2026-12-22）：证明 Baragar 猜想，p ≥ 5 全部连通。`[已核实-摘要]`
  3. Bellah–Chen–Fuchs–Ye, arXiv:2311.11468：mod p 提升的界。`[待核]`
  4. de Courcy-Ireland–Magee, arXiv:1811.00113：mod p 图特征值的 Kesten–McKay 律。`[待核]`
  5. Martin, arXiv:2502.15960：Chen 定理的新证明。`[待核]`

### 6.5 Markoff 数的谱与算术性质

- **关系**：Lagrange 谱在 3 以下的离散部分恰为 {√(9m²−4)/m : m 为 Markov 数}，因此唯一性猜想等价于该映射的单射性；素数幂情形的唯一性（Baragar 1996、Schmutz 1996、Button 1998、Zhang 2007、Chen–Chen 2013）是最强的部分结果。
- 代表文献：
  1. Gyoda–Maruyama, arXiv:2312.07329：k-广义情形的素数幂唯一性。`[已核实-原文]`
  2. Gyoda, arXiv:2609.28097：181 页综述（Lagrange/Markov 谱、广义 Markov 数、Frobenius 猜想的推广）。`[已核实-摘要]`
  3. Yasutomi, arXiv:2609.32450：替换生成的连分数的 Lagrange 常数的排序与单射（Markov 唯一性的类比）。`[已核实-摘要]`
  4. De Luca–Edson–Zamboni, arXiv:2105.00496（Mathematika 69 (2023)）：continuant 极值与 Markoff 性质。`[已核实-摘要]`
  5. Cha–Kim–Sim, arXiv:2506.08358；Kim–Sim, arXiv:2206.05441；Cha–Kim, arXiv:2610.24331：Hecke 群的 Markoff/Lagrange 谱。`[待核]`
  6. Silverman, *The Markoff Equation: Past, Present, Future*, Notices Amer. Math. Soc. **73** (2026), no. 5, DOI 10.1090/noti3336：2026 年的综述（书目经 Crossref 核实，正文未读，`[待核]`）。

---

## 7. 2024–2026 的新方法与自动证明尝试（问题 5）

### 7.1 模方法

- **[已验证]** 2018 年后与"模方法"直接相关的唯一性结果仍是素数幂/小余因子情形：Gyoda–Maruyama（arXiv:2312.07329，v2 2024-07-11）把它推广到 k-广义 Markov 方程。没有找到用新的模方法证明完整猜想的论文。
- **[待核]** 更早的模方法结果（Baragar 1996；Schmutz 1996；Button 1998、2001；Zhang 2007；Chen–Chen 2013 的 3z ± 2 = k·p^l，k ≤ 10^10）来自 `mathdiscoveries/markov-unicity` 仓库 README 的引文，未逐一核对原文。

### 7.2 自动形式化（Lean 4）

| 项目 | 时间 | 内容 | 状态 |
| --- | --- | --- | --- |
| google-deepmind/formal-conjectures PR #7865 | 2026-11-09 提交，2026-12-10 合并 | `FormalConjectures/Wikipedia/MarkovNumbers.lean`：`IsMarkovTriple`、`IsMarkovNumber`、`markov_unicity_conjecture`（`@[category research open]`）与 `markov_unicity_conjecture.variants.le_ten_pow_500000`（`@[category research solved]`），两处 `sorry` | `[已核实-原文]` 文件已取回 `/tmp/markov-lit-recent/gh/MarkovNumbers.lean` |
| carlok/LeanFrontier PR #341 | 2026-09-25 合并 | `LeanFrontier/NumberTheory/MarkovTree/UniquenessConjecture.lean`（+169 行）：定义 `UniquenessConjecture` 并证明约化定理 `uniquenessConjecture_iff_sternNode`（全局猜想 ⇔ 限制到规范 `sternNode`）；PR 说明 "No proof of the conjecture itself is claimed." | `[已核实-原文]` 文件已取回 `/tmp/markov-lit-recent/gh/LeanFrontier_UniquenessConjecture.lean` |
| mathdiscoveries/markov-unicity | 2026-12-02 创建，2026-12-19 最后推送，0 star | "Partial Results Toward Markov Unicity: Mod-48 and Mod-96 Bounds, Companion Width, and Collisions"（作者 Tyler B. Hughes，Apache-2.0，配套页面 mathdiscoveries.org/results/markov-unicity） | `[已核实-摘要]` README；自称 `Solution.lean` 零 `sorry`、仅标准公理；**未声称证明完整猜想**；质量 `[待核]` |

- `formal-conjectures` 中的精确陈述（逐字）：
  ```lean
  def IsMarkovTriple (x y z : ℕ) : Prop := 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 = 3 * x * y * z
  def IsMarkovNumber (n : ℕ) : Prop := ∃ a b : ℕ, IsMarkovTriple n a b
  theorem markov_unicity_conjecture : ∀ c, IsMarkovNumber c → ∃! q : ℕ × ℕ, IsMarkovTriple q.1 q.2 c
  ```
  注意 `IsMarkovNumber n` 把 n 放在三元组的**最小**位，注释称"等价于出现在任一位置"——这一等价性本身需要证明（可作为形式化引理）。
- `LeanFrontier` 中的精确陈述（逐字）：
  ```lean
  def UniquenessConjecture : Prop :=
    ∀ s t : State, s.Positive → t.Positive → s.IsSolution → t.IsSolution → s.maxCoord = t.maxCoord → s.Permutes t
  theorem uniquenessConjecture_iff_sternNode :
    UniquenessConjecture ↔ ∀ p q : List Bool,
      (sternNode p).state.maxCoord = (sternNode q).state.maxCoord → (sternNode p).state.Permutes (sternNode q).state
  ```
  其中 `State.Permutes` 是"坐标多重集相等"（`[已核实-原文]`，未运行 `lake build`）。

### 7.3 AI 辅助证明

- **[已验证]** Tan–Zhang（arXiv:2611.01007）：声明 "OpenAI's Codex was used extensively throughout this project"。
- **[已验证]** Heffern（hexagon:2611.00410）：页面标注 "A mix of human-written and AI-generated text"，溯源声明列出 ChatGPT（OpenAI）与 Claude（Anthropic）。
- **[已验证]** Gore（arXiv:2506.04299）：未声明使用 AI；致谢提到 "This work was begun after reading an article in Quanta Magazine… further analysis using *Mathematica*."
- **[已验证]** OpenAI `openai/math` 仓库（756 篇手稿、381 个 family）：`CONTENTS.md` 中**没有** Markov 唯一性猜想的结果。
- **[已验证]** 没有找到任何公开的、声称由自动证明器或 AI 给出完整证明的尝试。

---

## 8. 最可能推进猜想的三条近期路线

1. **排序 / 斜率方法（cluster 代数 + Markov 距离）**
   - 出处：Lee–Li–Rabideau–Schiffler, arXiv:2010.13010（Adv. Appl. Math. 143 (2023)）；Gaster, arXiv:2107.13499（Adv. Math. 403 (2022)）；Huang, arXiv:2204.11443；Banaian, arXiv:2512.04026；Banaian–Huang, arXiv:2604.17445。
   - 核心思想：Markov 数按 Farey 地址 p/q 索引；比较两个格点连线的斜率就能比较 Markov 数的大小；"完整的排序"等价于唯一性猜想。已证：LLRS 给出斜率 ≥ −8/7 递增、≤ −5/4 递减与重数上界 ⌊(5q+4p+44)/54⌋；Gaster 用模环面稳定范数球的角点斜率把单调斜率精确刻画为 r < σ₋ ≈ −1.2417（递减）与 r > σ₊ ≈ −1.1432（递增），并证明中间区间存在不单调的直线。
   - 缺口：单调性只沿**直线**（固定斜率）成立；"两个任意格点之间的比较"（因而完整排序与唯一性）仍未解决。k-广义情形只是"证据"。

2. **双曲几何 + 稳定范数边界（McShane–Rivin 单位球）**
   - 出处：Doan–Li–Nguyen, arXiv:2605.14574；Risager, arXiv:2610.36069；Gaster–Loustau, arXiv:2008.07659；Gaster, arXiv:2312.05394。
   - 核心思想：把 Markov 数看成模环面上简单闭测地线的长度，用稳定范数球的边界几何（有理方向的角、无理方向的平坦阶）控制同一长度（或同一 Markov 数）的重数与计数误差。已证：#λ_M⁻¹(m) ≤ C(log log 3m)²；M(x) = C(log 3x)² + o(log x)；MUC ⇔ Σ(3−L_n) = 4−φ−√2。
   - 缺口：纤维上界是 (log log m)² 而不是 1；计数误差 o(log x) 仍远大于 1（一次碰撞只使计数差 1），因此计数精度不足以推出单射。

3. **Pell 链 / 二次型类的方法（模方法与理想类）**
   - 出处：Gyoda–Maruyama, arXiv:2312.07329（素数幂唯一性）；Button, J. London Math. Soc. 58 (1998)、J. Number Theory 87 (2001)；Baragar, Canad. Math. Bull. 39 (1996)；以及 Gore, arXiv:2506.04299 §3 的 Pell 表述（`[待验证]`，见 §2.1）。
   - 核心思想：固定最大元 R，方程 K² − (9R² − 4)J² = −4R² 的正整数解 J 排成双向链 J_{n+1} = 3R·J_n − J_{n−1}，中心两项是三元组的另两个坐标；唯一性 ⇔ 解集只有一条链。素数幂情形通过理想类/unitary factor 的算术排除第二条链。
   - 缺口：对一般合成数 R，没有排除第二条链的算术工具；Gore 的论证恰恰跳过了这一步。

---

## 9. 收尾：已核实事实 / 推断 / 开放问题 / 下一步

### 9.1 已核实事实（均可复现）

- arXiv 2018–2026 标题含 Markov/Markoff 且与数论相关的论文 92 篇（§4.1），其中 34 篇已读 abs 页摘要；另 6 篇标题不含 Markov 但相关（§4.2）。
- 关键定理陈述（§3）逐字取自 LaTeX 源码；Crossref 给出 9 篇的期刊卷页与 DOI，另有 Silverman 的 Notices 综述（DOI 10.1090/noti3336）。
- 两篇计算验证论文的关键数字：Tan–Zhang 的缺陷引理（199/199 通过）、N(B) 与 Zagier 渐近常数的一致性（相对偏差 2×10⁻⁶）；Heffern 的 C(K)、C(L) 与 4·5^{L−2} ≤ B² < 4·5^{L−1}。
- 三个 Lean 项目的文件内容（§7.2）。
- OpenAI "算术张量几何" 的出处、摘要、目录与"无 Markov 内容"的检索结果（§5）。

### 9.2 推断（我的判断，需独立复核）

- Gore (2506.04299) §3 的证明在"解集只有一条链"处循环（§2.1）。
- "算术张量几何"与 Markov 唯一性猜想之间目前没有公开的直接联系（§5.3）。

### 9.3 开放问题 / 未核实项

- Heffern 论文中 "in numerical order" 与 Zenodo 地址高度 2,655,727 > K = 2,565,100 的不一致（§2.3）；zenodo.org 从本机不可达。
- 排序猜想（高度序 = 数值序，即 m_{p/q} 的大小由 p+q 决定）的现状：本次检索的论文中没有直接讨论；Gaster (2022) 的主定理只刻画沿直线的单调性，不涉及任意两点的比较。
- BIRS 2025 工作坊报告 *Perspectives on Markov numbers*（Fuchs–Gaster–Rabideau，<https://www.birs.ca/workshops/2025/25w5411/report25w5411.pdf>）可能含 2025 年的进展综述；本机访问返回 403，未读（`[待核]`）。
- Kwon's comment 指出 Rabideau–Schiffler 的证明有缺口；已发表版本（Adv. Math. 370）是否修正未核。
- OpenAlex / Semantic Scholar 交叉核对未完成（429）；引用情况未知。
- 热带几何方向的文献覆盖可能不全（§6.3）。
- `mathdiscoveries/markov-unicity` 的 Lean 结果未构建验证。

### 9.4 下一步

1. 读 Gaster, Adv. Math. 403 (2022) 与 Baragar 1996 原文，确认排序猜想现状与 10^140 验证的具体陈述。
2. 通过可访问的镜像获取 Zenodo 记录 24096109 / 24167894 的 `ordinal_1000000000000.txt`，核对第 10^12 个值。
3. 用 `lake build` 验证 `mathdiscoveries/markov-unicity` 与 `LeanFrontier` 的陈述是否与本项目的形式化陈述对齐。
4. 把"缺陷引理"（0 < f(a)+f(b)−f(c) < 2/c²）作为本项目 Lean 形式化的一个候选引理——它在两篇计算验证论文中都起核心作用。

### 9.5 证据文件（`/tmp/markov-lit-recent/`）

| 文件 | 内容 |
| --- | --- |
| `axsearch.py`, `raw/*.json` | arXiv 搜索脚本与 25 组查询的原始结果（含摘要） |
| `absfetch.py`, `abs.jsonl`, `abs/*.html` | 45 篇论文的 abs 页元数据（标题、作者、摘要、版本历史、期刊引用） |
| `src/<id>/` | 21 篇论文的 LaTeX 源码（含 `hex2611.00410/`） |
| `openai/atg_main.tex`, `openai/CONTENTS.md` | OpenAI 算术张量几何正文与仓库目录 |
| `gh/MarkovNumbers.lean`, `gh/LeanFrontier_UniquenessConjecture.lean` | 两个 Lean 项目的陈述文件 |
| `crossref.py`, `crossref.jsonl` | Crossref 书目查询 |
| `check_defect.py`, `check_constants.py`, `check_orbits.py`, `check_heffern.py` | 独立数值核查脚本（输出见 §2.1–§2.3） |
| `kept.json` | 筛选后的 116 条记录 |
