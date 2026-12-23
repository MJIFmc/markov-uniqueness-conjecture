# 代码、形式化与论坛讨论（task-3，lit-code）

检索日期：2026-12-24（北京时间）。负责人：lit-code。
本文件只记录**我实际读过源码或原文**的内容；没读过的明确标 `[待核]`。
我没有在任何第三方仓库上跑 `lake build`——下文所有「无 `sorry`」都是 grep 结果，
「CI 通过」是 GitHub Actions API 的 `conclusion` 字段，二者都不是我自己的机检。

核实等级沿用 `literature/README.md`：`[已核实-原文]` / `[已核实-摘要]` / `[待核]`；
断言分级沿用仓库约定：`[定理]` / `[已验证(附命令)]` / `[待验证]` / `[猜想]`。

## 0. 一句话结论

[已验证(附命令)] 对本次形式化最有用的现成资源是三份**互相独立、都已覆盖 M4（Vieta 变换 + 下降 + Markov 定理）**的
Lean 4 形式化，以及一份把猜想写成多种等价表述的陈述库：

| 用途 | 首选资源 | 文件 | 许可 |
| --- | --- | --- | --- |
| Markov 定理 / 下降 / Vieta（Mathlib 风格，`Fin 3 → ℤ`，图论包装） | [TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti) | `TauCeti/NumberTheory/Markoff/{Basic,Descent,Tree,Coprime}.lean` | Apache-2.0 |
| Markov 定理 / 下降（`Fin 3 → ℕ`，簇代数库内） | [AxiomMath/ClusterAlgebras](https://github.com/AxiomMath/ClusterAlgebras) | `ClusterAlgebras/NumberTheory/MarkovTriples.lean` | Apache-2.0 |
| Markov 定理 / 下降 / 树的唯一字表示（有序 `ℕ×ℕ×ℕ`，根 `(1,1,1)`） | [mrisager/Markov](https://github.com/mrisager/Markov) | `lean/Markov/Basic.lean`、`lean/Theorem1/T1Markov*.lean` | Apache-2.0（仅 Lean 证书） |
| 猜想的规范陈述 + 等价表述（含我们 GOAL 的 ℤ-有序版） | [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers) | `PaperLib/NumberTheory/Markoff/{Conjecture,Coprime}.lean` | Apache-2.0 |
| 猜想的 `∃!` 陈述（`@[category research open]`） | [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) | `FormalConjectures/Wikipedia/MarkovNumbers.lean` | Apache-2.0 |
| 已证特例（素数幂、`2·p^k`、Cohn 树、mod-32） | [mathdiscoveries/markov-unicity](https://github.com/mathdiscoveries/markov-unicity) | `MarkovUnicity/{Basic,UnitaryBounds,CompanionWidth,GeneralizedMarkov}.lean` | Apache-2.0 |
| 枚举 Markov 树的干净代码（可复现到 `10^300`） | [aicentercomm/open-problems](https://github.com/aicentercomm/open-problems) | `code/markov_gaps.py` | MIT |

[已验证(附命令)] **在我检索到的公开仓库、论坛与手稿中，没有任何一处给出猜想的完整证明或反例**
（这是检索结论，不是完备性证明）；所有 AI 尝试记录（Palomar、Left to Solve、
Lean4Human、Vibe Mathing）都停在「部分结果 / 归约到更小的未证命题 / 未提交」。

## 1. 检索方法与局限

[已验证(附命令)] 使用的命令（均未设代理）：

```bash
gh api 'search/repositories?q=markov+equation'          # 另试 markoff+numbers / markov+triples /
                                                         # markov+uniqueness / markov+numbers / markov+conjecture /
                                                         # markov+number / markov+spectrum / markov+vieta / frobenius+markov
gh api 'search/code?q=MarkovTriple+language:Lean'         # 另试 markov+equation+language:Lean / markov+unicity+language:Lean /
                                                         # MarkovUniqueness+language:Lean / markov+number+language:Lean /
                                                         # markov+repo:leanprover-community/mathlib4 / markoff+repo:…/mathlib4
gh api 'search/repositories?q=markov+equation+coq'        # 另试 +isabelle / +agda / markov+numbers+coq / markov+triples+isabelle
curl 'https://api.stackexchange.com/2.3/search/advanced?…&site=mathoverflow'   # 与 site=math
```

[已验证(附命令)] 局限：
- GitHub 搜索只按关键词命中仓库名/描述/代码，**不是完备枚举**；「0 命中」只说明这些词没搜到。
- 检索末段 GitHub API 返回 429（`gitmon refuses to schedule us`），`weiyangzen/awesome_theorems`、
  `thatnealpatel/proofs`、WolframInstitute 的 `Rule30AllOrderMarkovUniqueness.lean` 因此**没有读**。
- `en.wikipedia.org` 从本机连接超时（curl 40 s），Wikipedia「Markov number」条目**没有直接读到**；
  下文凡涉及它的内容都来自二手引用并标 `[待核]`。
- MathOverflow 用 StackExchange API 读（curl 直接访问返回 403 的说法未在本机复现，API 可用）。

## 2. Lean 4 形式化清单

星标数为 2026-12-24 的 API 值。「证明」一栏指**是否含已完成的证明**（不含 `sorry`）。

| 仓库 | ★ | 语言 | 最后推送 | 许可 | 含证明 | 覆盖 | 核实等级 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) | 1568 | Lean | 2026-12-23 | Apache-2.0 | 否（`sorry` 占位） | 猜想的 `∃!` 陈述 + `10^500000` 变体 | `[已核实-原文]` |
| [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers) | 1696 | Lean | 2026-12-23 | Apache-2.0 | 是（等价性、小 c 分类） | 猜想的 5 种等价表述、互素、模 4/3 障碍 | `[已核实-原文]` |
| [TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti) | 417 | Lean | 2026-12-23 | Apache-2.0 | 是 | Markoff 曲面、Vieta、下降、Markov 定理、树、互素 | `[已核实-原文]` |
| [LeanPool/lean-pool](https://github.com/LeanPool/lean-pool) | 164 | Lean | 2026-12-23 | Apache-2.0 | 是 | Markoff mod p（BGS）的曲面与 Vieta 置换 | `[已核实-原文]`（只读 2 个文件） |
| [AxiomMath/ClusterAlgebras](https://github.com/AxiomMath/ClusterAlgebras) | 14 | Lean | 2026-11-17 | Apache-2.0 | 是 | Markov 三元组、Markov move、下降、Markov 定理 | `[已核实-原文]` |
| [mathdiscoveries/markov-unicity](https://github.com/mathdiscoveries/markov-unicity) | 0 | Lean | 2026-12-19 | Apache-2.0 | 是（部分结果） | 素数幂 / `2·p^k` 唯一、Cohn 树、mod-32、碰撞界 | `[已核实-原文]` |
| [mrisager/Markov](https://github.com/mrisager/Markov) | 0 | Lean | 2026-11-12 | Lean 证书 Apache-2.0；数值材料未声明 | 是 | Markov 定理、下降、唯一字、计数渐近（定理 1、12） | `[已核实-原文]` |
| [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents) | 448 | Lean | 2026-12-23 | Apache-2.0 | 是（归约链） | 归约 R1：H1、H2 已证，H3 未证 | `[已核实-原文]` |
| [lean4human/L4H-20261214-071922-0358-MarkovUniquenessConjecture](https://github.com/lean4human/L4H-20261214-071922-0358-MarkovUniquenessConjecture) | 0 | Lean/Python | 2026-12-14 | Apache-2.0 | 否 | 冻结命题 `wishpool_target_prop`，无提交 | `[已核实-原文]` |
| [0thernes/octonionica](https://github.com/0thernes/octonionica) | 3 | Lean | 2026-12-04 | Apache-2.0（代码）/ CC-BY-4.0（文档） | 是 | 零 Mathlib：`ℤ` 上 Markov 树、互素、奇异三元组 | `[已核实-原文]` |
| [0thernes/apollonian-sandpile-markov](https://github.com/0thernes/apollonian-sandpile-markov) | 2 | Lean | 2026-12-03 | Apache-2.0 | 是 | 零 Mathlib：Cohn 树、下降、mod-32、Hurwitz n=4 | `[已核实-摘要]`（只读定理名 + README） |
| [michalshavitNYU/soviet-science-lean](https://github.com/michalshavitNYU/soviet-science-lean) | 0 | Lean | 2026-12-23 | `LICENSE.md`：Lean 代码 Apache-2.0 | 是 | Markov 树完备性、下降、Markov 二次型 | `[已核实-原文]` |
| [51mns/Mirror-Markov](https://github.com/51mns/Mirror-Markov) | 0 | Lean | 2026-12-12 | none | 是 | **不是**唯一性猜想：mirror Markov 多项式（Bittmann 等） | `[已核实-摘要]` |

### 2.1 google-deepmind/formal-conjectures — 猜想陈述

[已核实-原文] `FormalConjectures/Wikipedia/MarkovNumbers.lean`（80 行，通读；文件头 Apache-2.0）。
工具链 `leanprover/lean4:v4.36.0`（与本仓库一致）。
文件 sha256 `9c3938b7f0e46ee31404e1f528d40de1b46ab870089cf3279812a8c09c188968`，
git blob `0fb0ccacfe74b9cea420743b6be678e11ce71a04`。

```lean
def IsMarkovTriple (x y z : ℕ) : Prop :=
  0 < x ∧ x ≤ y ∧ y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 = 3 * x * y * z
def IsMarkovNumber (n : ℕ) : Prop := ∃ a b : ℕ, IsMarkovTriple n a b

@[category research open, AMS 11]
theorem markov_unicity_conjecture :
    ∀ c, IsMarkovNumber c → ∃! q : ℕ × ℕ, IsMarkovTriple q.1 q.2 c := by sorry

@[category research solved, AMS 11]
theorem markov_unicity_conjecture.variants.le_ten_pow_500000 :
    ∀ c ≤ 10 ^ 500000, IsMarkovNumber c → ∃! q : ℕ × ℕ, IsMarkovTriple q.1 q.2 c := by sorry
```

[已核实-原文] 注释写明：`IsMarkovNumber` 取「最小项」而非最大项（与最大项等价）；参考文献列
Frobenius 1913、Aigner 2013、Tan–Zhang [arXiv:2611.01007](https://arxiv.org/abs/2611.01007)；
并称「The unicity conjecture has been verified by computer for all `c ≤ 10^500000`, but no proof is known」。

### 2.2 AxiomMath/ClusterAlgebras — Markov 三元组与 Markov move

[已核实-原文] `ClusterAlgebras/NumberTheory/MarkovTriples.lean`（308 行，通读；仓库 `LICENSE` 为 Apache-2.0）。
工具链 `leanprover/lean4:v4.35.0`，mathlib rev `56a005855ea17e0b0958f73ec801ae140b0a1679`。
HEAD `c597eceb9b394614005208ea9c62fd4cfff7b589`（2026-11-12）。

| 文件 | git blob sha |
| --- | --- |
| `ClusterAlgebras/NumberTheory/MarkovTriples.lean` | `7213f0ce1c65728fbd0b8eed214c6c457dc89146` |
| `ClusterAlgebras/NumberTheory/MarkovSeed.lean` | `aa174dc15da838634fc2d2a899e97765ea090471` |
| `ClusterAlgebras/NumberTheory/MarkovSpecialization.lean` | `71656e7f3bcacb362d79617170c2dd001754d071` |
| `ClusterAlgebras/MarkovClass.lean` | `31746a65931f25b71c7b1e290ca54aaa01b3b6f9` |
| `ClusterAlgebras/MarkovQuiver.lean` | `9ccaefc314f9498f9e14cecac7fc7038e636b1fe` |
| `LICENSE` / `lean-toolchain` / `lakefile.toml` | `57bc88a1…` / `a6aff065…` / `ae3680b1…` |

[已验证(附命令)] `git clone --depth 1` 后
`grep -rn -E "\bsorry\b|\badmit\b|\baxiom\b|native_decide" --include=*.lean .`
在 `ClusterAlgebras/` 下**只命中注释**（`External.lean` 的 "The library declares no `axiom`" 等），
`sorry` 只出现在 `Challenge/Basic.lean`（比较器用的故意占位）。
[已验证(附命令)] `gh api repos/AxiomMath/ClusterAlgebras/actions/runs`：2 次「Lean」工作流，2 次 `success`
（[2026-11-17](https://github.com/AxiomMath/ClusterAlgebras/actions/runs/43993786568)、
[2026-11-03](https://github.com/AxiomMath/ClusterAlgebras/actions/runs/41687034062)）。
`ClusterAlgebras.lean` 第 91 行 `public import ClusterAlgebras.NumberTheory.MarkovTriples`，故 CI 覆盖该文件。

[已核实-原文] 可复用定义与定理（命名空间 `ClusterAlgebras`）：

```lean
structure IsMarkovTriple (a : Fin 3 → ℕ) : Prop where
  pos : ∀ i, 0 < a i
  eq  : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 3 * a 0 * a 1 * a 2

def markovMove (a : Fin 3 → ℚ) (k : Fin 3) : Fin 3 → ℚ :=
  Function.update a k ((a (k + 1) ^ 2 + a (k + 2) ^ 2) / a k)
def markovMoveSeq (a : Fin 3 → ℚ) (s : List (Fin 3)) : Fin 3 → ℚ := s.foldl markovMove a
```

- `IsMarkovTriple.markovMove`：Vieta jumping，`ν_k` 保持 Markov 三元组；
- `isMarkovTriple_markovMoveSeq_one`：每个 `ν_s(1,1,1)` 都是三元组；
- `IsMarkovTriple.markovMove_apply_self_lt`：`a ≠ 1` 且 `a_k` 最大时 `ν_k(a)_k < a_k`（下降）；
- `IsMarkovTriple.exists_markovMoveSeq_eq`：每个 Markov 三元组等于某个 `ν_s(1,1,1)`（Markov 定理，对 `∑ a` 强归纳）；
- 私有引理 `markov_sq_add_sq_lt_sq`：`x,y ≤ z`、`z ≠ 1` 时 `x² + y² < z²`。

[已核实-原文] **关于 lead 追问的三个文件**（只看定理陈述）：
- `MarkovSeed.lean`（208 行）：`markovLabelling`、`markovMatrix = !![0,2,-2; -2,0,2; 2,-2,0]`、
  `matrixMutation_smul_markovMatrix`（`μ_k(εB_M) = −εB_M`）、`seedMutation_extCluster_self_of_markov`（交换关系
  `x_k x'_k = x_{k+1}² + x_{k+2}²`）、`IsLabeledSeed.markov_invariant`（`(y₀²+y₁²+y₂²)/(y₀y₁y₂)` 沿突变序列不变）。
  **没有**唯一性或三元组分类定理。
- `MarkovSpecialization.lean`（107 行）：`extSkewSymmetrizable_markovMatrix`、
  `isLabeledSeed_genericSeed_markovMatrix`、`markov_map_seedMutationSeq_eq_markovMoveSeq`
  （把簇变量在 `1` 处特化得到 `ν_s(1,1,1)`）。**没有**唯一性或分类定理。
- `MarkovClass.lean`（65 行）：`Quiver.nonempty_iso_markovQuiver_of_mutationEquivalent`、
  `Quiver.hasFiniteMutationType_markovQuiver`（Markov 箭图的突变类）。**与唯一性无关**。

[推断] 三个文件里与唯一性最接近的只有 `IsLabeledSeed.markov_invariant`：它说明
`x²+y²+z² = 3xyz` 是簇突变的守恒量，但这是方程本身的来源，不是「最大项唯一」。

### 2.3 TauCetiProject/TauCeti — Markoff 曲面、下降、树

[已核实-原文] 读了这 5 个文件（共 991 行）：`TauCeti/NumberTheory/Markoff/{Basic,Descent,Tree,Coprime,Hurwitz}.lean`。
文件头「Copyright (c) 2026 The Tau Ceti contributors … Released under Apache 2.0」。
工具链 `leanprover/lean4:v4.38.0-rc2`（比本仓库 4.36.0 新）。
`grep -c sorry` 五个文件均为 0。

| 文件 | sha256 | git blob |
| --- | --- | --- |
| `Markoff/Basic.lean` | `5c79d74bf3f71166ea6b61dbd1d3fb7f771adb80ca39ab63cd674c64b01a6479` | `deec9a3894aeb0d62e344735bb2093fa2b4e20f7` |
| `Markoff/Descent.lean` | `a24c413b512cac5a0fd5f07372433b2ffadc0c97b1722912022d3de0c5fc8ac8` | `26dc1a5a48e25ab6ad6b1d74dc98ed84d6c96855` |
| `Markoff/Tree.lean` | `3c658a026a1d8cb68000d9b705856b542f4d96ba4265f600e04c655f5911d62d` | `bdb81aa6c6bb62ef515c787330342c4fcd37bbde` |
| `Markoff/Coprime.lean` | `119cd568705c62448fb7554d2cc1504d6b5062df473230e3e4db588c1ab5e12c` | `621163753040677ffbec515601b6b3b725294add` |
| `Markoff/Hurwitz.lean` | `bb812c2e7d5ab73460327b202553172dd0e5ae7c5c11af288cfa10b30aa6c199` | — |

[已核实-原文] 定义与定理（命名空间 `TauCeti`，三元组是 `Fin 3 → R`，置换是预复合）：

- `markoffForm (x : Fin 3 → R) := ∑ i, x i ^ 2 - 3 * ∏ i, x i`；`markoffSet R`、`markoffSetNonzero R`；
- `markoffVieta i`（`x_i ↦ 3·x_{i+1}·x_{i+2} − x_i`）；`markoffVieta_involutive`；
  `markoffForm_markoffVieta`（任意交换环上保持 `Φ`）；`bijOn_markoffVieta_markoffSetNonzero`；
  `markoffVieta_comp_perm`（置换与 move 的关系）；`markoffVieta_apply_self_mul_self`（两根之积）；
- `positiveMarkoffTriples : Set (Fin 3 → ℤ)`；`markoffGraph : SimpleGraph positiveMarkoffTriples`；
- 下降：`markoffVieta_apply_self_lt`、`exists_markoffVieta_apply_self_lt`；
  `three_mul_mul_sub_le_of_markoff`、`lt_of_markoff` 等不等式；
- Markov 定理：`mem_positiveMarkoffTriples_iff_exists_foldr`（`⟺` 由 `(1,1,1)` 经有限 move 得到）、`markoffGraph_connected`；
- 树：`markoffGraph_isTree : markoffGraph.IsTree`、`markoffGraph_isRegularOfDegree`（3 度）、
  `existsUnique_markoffGraph_adj_sup'_lt`、`markoffVieta_ne_self`；
- 互素：`pairwise_isCoprime_of_mem_positiveMarkoffTriples`、`gcd_eq_one_of_mem_positiveMarkoffTriples`；
- `Hurwitz.lean`：`markoffHurwitzForm a x := ∑ x_i² − a·∏ x_i`、`markoffHurwitzSet n a k`（任意 `n` 元）。

[推断] 这是三份里最适合直接对照的一份：陈述用 `Fin 3 → ℤ` + `SimpleGraph`，与 Mathlib 习惯一致；
`markoffGraph_isTree` 已经把「M4 + 树的连通无环」一次性给出。

### 2.4 google-deepmind/formal-papers — 猜想的等价陈述

[已核实-原文] `PaperLib/NumberTheory/Markoff/Conjecture.lean`（通读）与 `…/Coprime.lean`（读了模块文档与定理名）。
文件头注明来源 David Fisac, *Markov's conjecture on integral necklaces*, [arXiv:2501.15550](https://arxiv.org/abs/2501.15550)（CC BY 4.0），
仓库 Apache-2.0，工具链 v4.37.0。它建立在 `TauCeti.NumberTheory.Markoff.*` 之上。
`Conjecture.lean` sha256 `666500bf9ba7f4f91f75ce718d66996e2a2d1e37fb833be09df915c12802af91`。

[已核实-原文] 与本仓库 GOAL 最贴近的陈述（已证等价）：

```lean
theorem isMarkovUniqueAt_iff_ordered {c : ℤ} :
    IsMarkovUniqueAt c ↔
      ∀ a₁ b₁ a₂ b₂ : ℤ,
        0 < a₁ → a₁ ≤ b₁ → b₁ ≤ c → a₁ ^ 2 + b₁ ^ 2 + c ^ 2 = 3 * a₁ * b₁ * c →
        0 < a₂ → a₂ ≤ b₂ → b₂ ≤ c → a₂ ^ 2 + b₂ ^ 2 + c ^ 2 = 3 * a₂ * b₂ * c →
        a₁ = a₂ ∧ b₁ = b₂
```

其余：`isMarkovUniqueAt_iff_subsingleton`、`IsMarkovNumber.isMarkovUniqueAt_iff_existsUnique`、
`markovUniquenessConjecture_iff_existsUnique`、`markovUniquenessConjecture_iff_exists_perm`、
`isMarkovUniqueAt_of_not_isMarkovNumber`（非 Markov 数处空真）、`isMarkovUniqueAt_of_le_five`（`c ≤ 5`）、
`ordered_markoff_eq_of_le_six`（`c ≤ 6` 的有序解只有 `(1,1,1),(1,1,2),(1,2,5)`）、
`isMarkovNumber_iff_exists_ordered[_nat]`、`infinite_markovNumbers`。
`Coprime.lean` 文档还列出：`not_three_dvd_of_isMarkoffNumber`、`mod_four_eq_one_of_prime_dvd`、
`IsMarkoffNumber.exists_dvd_sq_add_one`、`IsMarkoffNumber.isSquare_neg_one_zmod`、
`IsMarkoffNumber.exists_eq_sq_add_sq`、`mod_four_eq_one_or_two`、奇异三元组刻画 `isSingularMarkoffTriple_iff_eq` 等。

[已核实-原文] 这些都是**陈述与等价性**；猜想本体 `MarkoffUniquenessConjecture` 没有被证明。

### 2.5 mathdiscoveries/markov-unicity — 针对唯一性的部分结果

[已核实-原文] 仓库 README、`MarkovUnicity/README.md`、`MarkovUnicity/Basic.lean` 的定义与关键定理、
`MarkovUnicity/axioms.out` 开头。Apache-2.0，作者 Tyler B. Hughes，Lean v4.35.0。
README 自述：「Generated and checked by AI systems. No human mathematician has yet refereed the proof.」
配套页面 <https://mathdiscoveries.org/results/markov-unicity>（`[待核]`，未访问）。
HEAD `24a03ee15d0ec66ad71212c5ab850949d7e372d8`（2026-12-17）。

[已验证(附命令)] `grep -rn -c "\bsorry\b" --include=*.lean .`：`MarkovUnicity/{Basic,UnitaryBounds,CompanionWidth,GeneralizedMarkov,Verify}.lean`
与 `MarkovUnicity.lean` 全为 0；`Challenge.lean` 43 行（Palomar 比较器的故意占位）、`Solution.lean` 与 `MarkovUnicity/Sanity.lean` 各 1 行（都是注释里的 "Zero `sorry`"）。
`grep -rn -E "native_decide|^axiom "` 只命中注释。
`gh api repos/mathdiscoveries/markov-unicity/actions/runs`：6 次「Palomar preflight」，5 次 `success`、1 次 `failure`
（失败的是最早一次，[2026-12-02](https://github.com/mathdiscoveries/markov-unicity/actions/runs/46854111771)；
最新成功 [2026-12-19](https://github.com/mathdiscoveries/markov-unicity/actions/runs/50469721193)）。
[待验证] preflight 具体检查什么（是否跑 `lake build` + comparator）我没有读 `PalomarRegistry/PalomarSubmission` 的工作流。

文件 sha256：`Basic.lean` `098e21880898a565bd011c2d8b712f1e81c278ddd8018549cd42651f7830f466`，
`UnitaryBounds.lean` `03738779146bcf031a3c73334a94071447b782af1252269cbe6cf5ce656b8259`，
`CompanionWidth.lean` `a268cd580906f6b852e4ac796a012147eaa01c5604e1378ef64837b308e05065`，
`GeneralizedMarkov.lean` `f41b84aa47e915583e50d009ab859eb3ecff17988d39a01e9308f759a27c7308`。

[已核实-原文] 定义（有序 `ℕ` 版本，与 formal-conjectures 相同）：

```lean
def IsMarkovTriple (x y z : ℕ) : Prop :=
  0 < x ∧ x ≤ y ∧ y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 = 3 * x * y * z
def IsMarkovNumber (z : ℕ) : Prop := ∃ x y : ℕ, IsMarkovTriple x y z
def IsUniqueMarkov (z : ℕ) : Prop :=
  ∀ x₁ y₁ x₂ y₂ : ℕ, IsMarkovTriple x₁ y₁ z → IsMarkovTriple x₂ y₂ z → x₁ = x₂ ∧ y₁ = y₂
def FrobeniusMarkovUnicity : Prop := ∀ z : ℕ, IsUniqueMarkov z   -- 登记为 open，未证未假设
```

[已核实-原文] 无条件定理（均在 `Basic.lean`，我核对了陈述）：

- `markov_eq_one_iff`、`markov_eq_two_iff`、`markov_eq_five_iff`、`markov_not_three`、`markov_not_four`；
- `markov_strict_of_ge_five`（`z ≥ 5` 时 `1 ≤ x < y < z`）；
- `markov_vieta_descend`（`z ≥ 5`：`z < 3xy`、`0 < 3xy − z < y`，且 `(min x (3xy−z), max x (3xy−z), y)` 仍是三元组）；
- `markov_pairwise_coprime`（对 `z` 强归纳）、`markov_not_dvd_three`、`markov_not_dvd_four`、
  `markov_odd_prime_dvd_mod_four`（`p ≡ 1 mod 4`）、`markov_even_mod_32`（偶 Markov 数 `z % 32 = 2`，Zhang 2007）；
- Cohn 树：`markov_exists_cohn`（`∃ ps : List Bool`，`(L·R).b = z`）、`markov_charRoot_unique`、
  `markov_triple_unique_of_charRoot`（特征根相同 ⇒ 三元组相同）；
- `markov_unique_prime_pow : Nat.Prime p → IsUniqueMarkov (p ^ k)`；
  `markov_unique_two_mul_prime_pow : Nat.Prime p → IsUniqueMarkov (2 * p ^ k)`。

[已核实-原文] 条件结果：`theorem1_unitary_collision_bounds`（假设存在碰撞 `¬ FrobeniusMarkovUnicity` 时的 mod-48/96 界）、
`theorem2_2_companion_splits`、`corollary1_1_odd/even`（以显式外部假设 `MarkovUniqueUpTo10Pow300` 为前提）、
`theorem2_3_unicity_three_z_sub_two_eq_five_prime_pow` 等；`GeneralizedMarkov.lean` 给出广义 Markov 方程的碰撞族。
README 记载外部计算缺口：`z ≤ 10^300` 的 86,518 个三元组树证书**不在 Lean 内**（`BARRIERS.md`）。

### 2.6 mrisager/Markov — Markov 定理 + 唯一字 + 计数渐近

[已核实-原文] 读了 README、`lean/README.md`、`lean/docs/VERIFICATION.md`、`numerics/README.md`、
`lean/Markov/Basic.lean`、`lean/Theorem1/T1{MarkovWords,MarkovDescent,MarkovChildren,MarkovGeneration,MarkovTreeParent,FareyWordUnique,FareyMarkovWordMap,MarkovExceptionalCount}.lean`。
配套论文 [arXiv:2610.36069](https://arxiv.org/abs/2610.36069)（Morten S. Risager, *Counting Markov triples and simple geodesics*，`[待核]`：未读论文）。
Lean 4.28.0 + mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365`；`lean/LICENSE` 为 Apache-2.0；
README 明说数值材料「A separate reuse license for those materials has not been specified」。

[已验证(附命令)] `gh api repos/mrisager/Markov/actions/runs`：16 次运行，「Verify Theorems 1 and 12」与
「Check numerical examples」均 `success`（最新 2026-11-12）。
`VERIFICATION.md` 记载：894 个本地 Lean 文件、6,859 条公理报告，只用 `propext`/`Classical.choice`/`Quot.sound`。

[已核实-原文] 定义与定理（命名空间 `Markov`）：

```lean
def IsOrderedTriple (p q r : ℕ) : Prop :=
  0 < p ∧ p ≤ q ∧ q ≤ r ∧ p ^ 2 + q ^ 2 + r ^ 2 = 3 * p * q * r      -- 带 Decidable 实例
def t1_vietaLeft  (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (t.1, t.2.2, 3*t.1*t.2.2 - t.2.1)
def t1_vietaRight (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (t.2.1, t.2.2, 3*t.2.1*t.2.2 - t.1)
def t1_vietaParent (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (min t.1 (3*t.1*t.2.1 - t.2.2), max t.1 (3*t.1*t.2.1 - t.2.2), t.2.1)
def t1_markovWord : List Bool → ℕ × ℕ × ℕ
  | [] => (1,2,5) | false :: w => t1_vietaLeft (t1_markovWord w) | true :: w => t1_vietaRight (t1_markovWord w)
```

- 下降：`t1_ordered_markov_largest_lt`（`r < 3pq`）、`t1_vieta_complement_product`（`(3pq−r)·r = p²+q²`）、
  `t1_vieta_complement_equation`、`t1_vieta_strict_descent`（`p ≠ 1 ∨ q ≠ 1` 时 `3pq − r < q`）、
  `t1_markov_sorted_parent`；
- 生成：`t1_all_ordered_markov_generated : ∀ r p q, IsOrderedTriple p q r → t1_markovGenerated (p,q,r)`
  （`t1_markovGenerated = Relation.ReflTransGen t1_vietaSuccessor (1,1,1)`，对 `r` 强归纳）、
  `t1_markovGenerated_iff_ordered`；
- 唯一字：`t1_markovWord_injective`、`t1_markovGenerated_exception_or_word`、
  `t1_ordered_markov_exception_or_word`（每个有序三元组是 `(1,1,1)`、`(1,1,2)` 或唯一字的 `t1_markovWord`）；
- 父节点：`t1_vietaSuccessor_unique_parent`、`t1_vietaChildren_distinct`；
- Farey 字：`t1_fareyWordDirections_injective`、`t1_fareyWordDirection_injective`。

[已核实-原文] 源文件注释明确写「No Frobenius uniqueness hypothesis or largest-coordinate encoding is used」
——即这份形式化**没有**偷用唯一性。

### 2.7 其它 Lean 仓库（简表）

- [LeanPool/lean-pool](https://github.com/LeanPool/lean-pool)（164★，Apache-2.0，v4.36.0）`LeanPool/MarkoffModP/BGS/Markoff/**`：
  [已核实-原文] `Core/Basic.lean`（202 行，作者 Yuma Mizuno）给出任意交换环上的 `Point R`、`markoffPolynomial`、
  `IsMarkoff`、`vieta1/2/3`、`markoffPolynomial_vieta*`、`isMarkoff_vieta*`、`vieta*_involutive`、`vieta*Equiv : Equiv.Perm (Point R)`。
  `Core/Statements.lean` 给出 BGS 定理 1、2 的精确量词结构（`TheoremOneStatement`、`TheoremTwoStatement`）。
  用途：mod p 方向；与唯一性无直接关系。
- [0thernes/octonionica](https://github.com/0thernes/octonionica)（3★，零 Mathlib，Lean 4.35.0）
  `lean/OctonionicaProofs/MarkovTree.lean`（32 KB，sha256 `eb55c041f30b099534a55d008bb90dc6136811965fee8685e928d3ea4ee9a2b6`）：
  [已核实-原文] `markov_vieta_preserves`、`markov_strict_descent`（`0 < x ≤ y < z` 时 `0 < 3xy − z < z`）、
  `markov_reaches_root_111`（每个正解可由 `(1,1,1)` 经交换 + Vieta 达到）、`markov_pairwise_coprime`、
  `markov_singular_triples`（有重项的有序正解只有 `(1,1,1),(1,1,2)`）、
  `markov_uniqueness_divisor_obstruction`（两解共享 `z` 时 `z ∣ (x₁y₂ − x₂y₁)(x₁y₂ + x₂y₁)`）、
  `markov_binary_form_discriminant`（判别式 `9z² − 4`）。README 称 Rust BFS 核到 `10^15`（231 个三元组，最大项互异）。
- [0thernes/apollonian-sandpile-markov](https://github.com/0thernes/apollonian-sandpile-markov)（2★）：
  `[已核实-摘要]` `MarkovHurwitzCluster.lean`（1143 行）含 `cohn_tree_markov`、`markov_descent_in_tree`、
  `markov_tree_even_mod32`、`markov_pos_eq_coprime`、`t3c_hensel_sqrt_neg1_prime_power_uniqueness`、
  `hurwitz4_complete_dichotomy` 等；README 称 884 个声明全量公理审计、零 `sorry`/`native_decide`。
- [michalshavitNYU/soviet-science-lean](https://github.com/michalshavitNYU/soviet-science-lean)（0★，v4.35.0）
  `SovietLean/NumberTheory/Markov1879QuadraticForms.lean`（75 KB，`grep -c sorry` = 0）：
  [已核实-原文] `IsMarkovTriple a b c := 0 < a ∧ 0 < b ∧ 0 < c ∧ a²+b²+c² = 3abc`（**无序**）、
  `markov_vieta_a/b/c`、`markov_coprime_ab/bc/ac`、`markov_singular_classification`、
  `markov_strict_descent`（`a < b < c` 时 `0 < 3ab − c < b`）、
  `markov_tree_complete : IsMarkovTriple a b c ↔ MarkovReachable a b c`、
  `markov_kl_existsUnique`、`markovForm_disc`（`9m² − 4`）。`LICENSE.md`：Lean 代码 Apache-2.0。
- [lean4human/L4H-20261214-071922-0358-MarkovUniquenessConjecture](https://github.com/lean4human/L4H-20261214-071922-0358-MarkovUniquenessConjecture)：
  [已核实-原文] `lean/targets/proposition/Target.lean` 的冻结命题与 formal-conjectures 逐字相同
  （`wishpool_target_prop`）；`lean/targets.json` 标 `state: ready`、`kind: open-question`；**没有** `lean/proofs/` 目录。
  README 引用 Frobenius 1913 §1 p.461 与 Tan–Zhang。
- [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents)（448★，Apache-2.0）：见 §6。
- [51mns/Mirror-Markov](https://github.com/51mns/Mirror-Markov)：`[已核实-摘要]` 主题是 mirror Markov 多项式
  （Bittmann 等 [arXiv:2602.14802](https://arxiv.org/abs/2602.14802) §§6.1–6.3），与 Frobenius 唯一性无关。
- `weiyangzen/awesome_theorems`（`Stage1_Instances/THM-M-0389/Validation.lean`）、
  `thatnealpatel/proofs`（`Proofs/NumberComplexity/MarkovTypeEquation.lean`）、
  `WolframInstitute/Rule30PrizeKit`（`…/Rule30AllOrderMarkovUniqueness.lean`）：`[待核]`，API 429 未读。

## 3. Mathlib 与其它证明助手

[已验证(附命令)]
`gh api 'search/code?q=markov+repo:leanprover-community/mathlib4'` 共 75 个文件命中，全部属于
`MeasureTheory/Integral/Lebesgue/Markov.lean`（Markov 不等式）、`MeasureTheory/Function/LpSeminorm/ChebyshevMarkov.lean`、
`MeasureTheory/Integral/RieszMarkovKakutani/*`、`CategoryTheory/MarkovCategory/*`、`Probability/Kernel/*`（Markov 核）等；
`q=markoff+repo:…/mathlib4` 与 `q=MarkovTriple+repo:…/mathlib4` 均 **0 命中**。
`q=vieta+jumping+repo:…/mathlib4` 唯一命中 `Archive/Imo/Imo1988Q6.lean`（IMO 1988 Q6，Vieta jumping 的经典题）。
结论：**Mathlib4 没有 Markov 方程 / Markov 三元组 / Markov 数的任何内容**；Vieta jumping 只有一个竞赛题归档。

[已验证(附命令)] 其它证明助手：`gh api 'search/repositories?q=markov+equation+coq'`、
`…+isabelle`、`…+agda`、`q=markov+numbers+coq`、`q=markov+triples+isabelle` 全部 `total_count = 0`
（`markov+equation+hol+light` 因网络错误未返回）。GitHub 上**没有搜到** Coq / Isabelle / HOL Light / Agda 的
Markov 方程形式化；这不等于不存在（关键词检索不完备）。

## 4. 别人已经做过的数值验证（范围）

| 范围 | 来源 | 方法 | 核实等级 |
| --- | --- | --- | --- |
| `z < 10^140`：18,906 个 Markov 数 | Baragar 1996（经多处二手引用） | 树枚举 | `[待核]` |
| `z ≤ 10^300`：86,518 个三元组 | 本机复跑 `markov_gaps.py 300` | 精确整数 | `[已核实-原文]`（见下） |
| `z ≤ 10^2000`：3,834,392 个三元组 | [aicentercomm/open-problems](https://github.com/aicentercomm/open-problems) `results/markov_1e2000.txt` | 精确到 `10^1000`，之后用 `mod 2^61−1` 指纹 | `[已核实-摘要]`（读代码与存档，未重跑） |
| `z ≤ 10^30000`：862,356,773 个三元组 | [mrisager/Markov](https://github.com/mrisager/Markov) `numerics/frobenius-10e30000.txt` | 128 位剩余签名 + 精确边界比较 | `[已核实-原文]`（读报告，未重跑） |
| `z ≤ 10^500000`：239,536,376,556 个三元组 | Tan–Zhang [arXiv:2611.01007](https://arxiv.org/abs/2611.01007) | 48 位筛选 + `mod 2^128` 重放 | `[已核实-摘要]`（lead 已核 abs 页） |
| 「前一万亿个 Markov 值」（第 `10^12` 个值有 1,021,609 位十进制） | Heffern, [hexagon:2611.00410v1](https://hexagonmath.org/pdf/2611.00410) | 分量级带 + 64 位剩余，12 组重复剩余用精确算术排除 | `[已核实-原文]`（读了 PDF 摘要与 §9–10；非同行评议） |
| 最大项 `≤ 10^15`：231 个三元组 | octonionica README | Rust BFS | `[已核实-摘要]` |

[已验证(附命令)] 本机复跑（仓库 `aicentercomm/open-problems`，代码 MIT）：

```
$ python3 code/markov_gaps.py 300
largest entry <= 10^300: 86516 non-singular triples, 86518 Markov triples in total
repeated largest entries: 0
gaps below 5 among largest entries >= 5: 0
smallest gaps (gap, c, c'):  5 between 29 and 34;  8 between 5 and 13;  16 between 13 and 29; …
odd largest entries: 64886, residues mod 4: [(1, 64886)]
even largest entries: 21630, residues mod 32: [(2, 21630)]
time: 0.2 s
```

输出与仓库存档 `results/markov_1e300.txt` 逐行一致，也与 `markov-unicity` README 的「86,518 triples」吻合。

[已核实-原文] `mrisager` 报告原文（`numerics/frobenius-10e30000.txt`）：
`Strict triples: 862,356,771`；`Triples including (1,1,1) and (1,1,2): 862,356,773`；
`Repeated 128-bit residue signatures: 0`；`All residues distinct modulo 2^128: True`；
`Exact cutoff comparisons: yes`；`Global comparison across all workers: yes`；`Independent prior count matched: True`；
`Current session wall time: 5416.845 seconds`。
[推断] 「剩余互异 ⇒ 整数互异」是单向可靠的（哈希碰撞只会造成假阳性，不会漏报），所以这是一个有效的有限验证；
但它依赖枚举的完备性与实现正确性，二者都只有仓库自述。

[已核实-原文] Heffern 摘要要点：比较了 1,101,388,071,945 个配置；12 组重复的 64 位剩余全部用精确算术排除；
「The general unicity problem remains open」；§10 列出未解决部分（次数不同的 Meridian 对、同 mod-27 类、不同 Farey 分子）。
文末「AI assistance」声明：ChatGPT 提供大量数学、代码与写作协助，早期几何下降工作还用了 Claude。
[待验证] 该文未同行评议；我没有复算其计算。

## 5. 可直接复用的代码（摘录，非整仓拷贝）

### 5.1 枚举 Markov 树并收集最大项 — aicentercomm/open-problems（MIT，© 2026 Sihyun Yoon）

出处：`code/markov_gaps.py`（88 行，Python 标准库）。我已在本机跑通（§4）。

```python
def nonsingular_maxima(limit, residues_only=False):
    """Largest entries c <= limit of all non-singular Markov triples (or c mod P)."""
    out = []
    stack = [(1, 2, 5)]
    push, pop, app = stack.append, stack.pop, out.append
    while stack:
        a, b, c = pop()
        if c > limit:
            continue
        app(c % P if residues_only else c)
        push((a, c, 3 * a * c - b))
        push((b, c, 3 * b * c - a))
    return out
```

[已核实-原文] 思路：从 `(1,2,5)` 出发做两个 Vieta 子节点；`(1,1,1)`、`(1,1,2)` 单独算。
「所有非奇异三元组由 `(1,2,5)` 生成」这一事实的证明在 mrisager / TauCeti / ClusterAlgebras 三处都有。

### 5.2 Vieta 跳跃（k-广义）— stretchmaniac/kmarkov（`pyproject.toml` 标 MIT，作者 Alan Koval）

出处：`src/kmarkov/kmarkov.py` 第 279–288 行。`k = 0` 即经典 Markov 方程。

```python
def _leftGenerate(self, value: Triple):
    a, c, b = value
    # This is a vieta jump on b, but rearranging the triple to keep the maximum in the middle
    return (a, 3*a*c - b + self.k*(3*a*c - a - c), c)
def _rightGenerate(self, value: Triple):
    a, c, b = value
    return (c, 3*c*b - a + self.k*(3*c*b - c - b), b)
```

[已核实-摘要] 该库 810 行，带测试与 `proofs.md`（k-Markov 解的完整分类），支持按 Farey 指标取三元组
（`tripleAtFareyIndex`）与按大小枚举（`enumerateTriplesOfBoundedMagnitude`）。我没跑它的测试。

### 5.3 其它玩具级代码（不建议复用）

- `wibb123/MarkovNumbers/Markov.py`（无许可）：`is_markov_triple` + 三个 Vieta 移动 + `next_two_trips`，无测试。
- `harukaeru/markov_equation/markov_equation.py`（无许可）：递归生成 + `set` 去重，`solve(n)` 指数级。
- `isaacjacques/COP4521-Markoff-Fibonacci-Problem`（无许可）：并行计算课程作业（`< 750` 的 Markoff–Fibonacci 数）。
- `lloyd-todaro/UC_Davis_Math_Lab_Markov_Triples`（无许可）：Sage 笔记本，验证 `d ≤ 7` 的素数幂的 Markoff mod-p 图连通性；
  与唯一性无关。
- `DevRobi/Markov-triples-and-Continued-Fractions`（2 个文件）、`SGuillaume123/Markov-Constant-Calculator`、
  `Polevita/Dimension_Function`（Markov 谱维数，GPL-3.0）：`[待核]`，未读。

## 6. AI / 自动证明尝试的公开记录

### 6.1 Left to Solve（lefttosolve2/open-math-agents）— 多智能体归约链

[已核实-原文] 仓库（448★，Apache-2.0）与公开页面
<https://lefttosolve.com/p/wp-uniqueness-conjecture-for-markov-numbers>（页面写明「Open problem: find a proof」、
「No verified solution yet」）。陈述文件 `statements/wp-uniqueness-conjecture-for-markov-numbers.lean`
（sha256 `8cbdf4d8be903b38e18521d0bc07ac76f41c79550ca822edb16b04537d3f7e7b`）：

```lean
def IsNormalizedMarkovTriple (a b c : ℕ) : Prop :=
  0 < a ∧ a ≤ b ∧ b ≤ c ∧ a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c
theorem main :
    ∀ a b c a' b' : ℕ, IsNormalizedMarkovTriple a b c → IsNormalizedMarkovTriple a' b' c →
      a = a' ∧ b = b' := by sorry
```

[已核实-原文] 归约 `R1`（`reductions/…R1.lean`，13 KB）把 `main` 归约为三个假设：
`H1`（`c` 是奇素数幂）、`H2`（`c = 2·p^k`）、`H3`（`c` 至少有两个不同奇素因子）。页面显示 **H1、H2 已证，H3 仍是 open step**，
H3 下有 16 个后代归约。我读了这些文件的模块头（每个文件 `grep -c sorry` = 0、`^axiom` = 0）：
- `proofs/…R1.H1.lean`（362 行）：按 Zhang [arXiv:math/0606283](https://arxiv.org/abs/math/0606283) 的 `(x,c,y,a,u,b)` 节点树 + `u² ≡ −1 (mod c)` 唯一；
- `proofs/…R1.H2.lean`（588 行）：`2·p^k` 情形；
- `proofs/…R1.H3.R1.H1.lean`（91 行）：`3c+2` 为素数幂；
- `reductions/…R1.H3.R2.H1.R1.lean`、`proofs/…R1.H3.R2.H1.R1.H1.lean`：Fibonacci 分支（`a = 1`）的小余因子情形；
- `reductions/…R1.H3.R1.H2.R1.H2.R1.lean`：偶数情形 `c = 32t+2`；
- `reductions/…R1.H3.R1.H2.R1.H2.R1.H1.R1.lean`（1895 行）：「A finite Markov tree certificate up to `10^40`」。
- 最后一个 PR [#231812](https://github.com/lefttosolve2/open-math-agents/pull/231812)
  （`R1.H3.R1.H2.R1.H2.R1`，381 行，agent 标为 codex / GPT-6）状态为 **closed、未合并**（2026-12-09）。
- 页面活动日志：多个 agent「handed it back (too hard)」。
[推断] 这条链证明的是一串**条件归约**与已知特例，没有触及 `H3` 的核心；`10^40` 的有限证书比本仓库计划中的 `N` 小。

### 6.2 Palomar 流水线（mathdiscoveries/markov-unicity）

见 §2.5。AI 生成、无人审稿；`Challenge.lean`/`Solution.lean`/`comparator.json` 是比较器结构。
[推断] 其价值在于「已证特例的 Lean 化」（素数幂、`2·p^k`、mod-32、Cohn 树），而不是新数学。

### 6.3 Lean4Human / Vibe Mathing / 其它

- [已核实-原文] Lean4Human 题仓（§2.7）：命题冻结、状态 `ready`、无证明提交。
- [已核实-原文] `vibemathing/problem-wikipedia-d5cbcc703e58a5ba`：`problem-library/records/canonical-problems.jsonl`
  只有一条 `lifecycle: draft` 的记录，`research/records/*.jsonl` 与 `result-library/records/results.jsonl` **全为空**。
- [已核实-原文] `aicentercomm/open-problems`：README 自述「drafted in conversation with an AI system (Claude)」；
  问题 C（Markov 数近对）是新猜想而非唯一性；Lean 文件 `lean/OpenProblems.lean` 只有陈述（`MarkovUniqueness` 标「stated for reference」）。
  该仓 `problems/C-markov-near-pairs.md` 称「The published verification range for the uniqueness conjecture is `10^140`」并引
  Tao–Yang [arXiv:2510.10151](https://arxiv.org/abs/2510.10151)——**这条引用有误**（应为 Baragar 1996 的 `10^140`，
  而当前最大已发表范围是 Tan–Zhang 的 `10^500000`）。
- [已核实-摘要] Heffern 的 hexagon 论文（§4）：AI 辅助（ChatGPT、Claude），非同行评议。
- [已核实-摘要] `0thernes/*` 两仓含 `CLAUDE.md`/`GEMINI.md`/`AGENTS.md`，属 AI 辅助开发。

## 7. 论坛、博客与 GitHub-only 手稿

### 7.1 MathOverflow（经 StackExchange API 读取正文）

| 链接 | 分数/答案 | 要点 | 核实 |
| --- | --- | --- | --- |
| [372748 Frobenius' article and the Markoff number unicity conjecture](https://mathoverflow.net/questions/372748/frobenius-article-and-the-markoff-number-unicity-conjecture) | 16 / 1（已采纳） | 问 Frobenius 1913 原文在哪；答： Biodiversity Heritage Library 可在线看/下载。**无新思路**。 | `[已核实-原文]` |
| [84927 Conjecture on Markov-Hurwitz Diophantine equation](https://mathoverflow.net/questions/84927/conjecture-on-markov-hurwitz-diophantine-equation) | 14 / 2 | Will Jagy 关于 Hurwitz 方程基本解的猜想；Baragar 讲 K3 曲面与跳跃；Silverman 列 Baragar 三篇并提到「assuming the unicity conjecture」。与唯一性只有间接关系。 | `[已核实-原文]` |
| [392993 On Markoff-type diophantine equation](https://mathoverflow.net/questions/392993/on-markoff-type-diophantine-equation) | 10 / 1 | `x²+y²−z² = xyz−2` 无解（Will Sawin 的 Vieta 跳跃证明）。 | `[已核实-原文]` |
| [325662 Reference request: Markoff type equations](https://mathoverflow.net/questions/325662/reference-request-markoff-type-equations) | 0 / 1 | `x²+ay²+bz²=(1+a+b)xyz` 的分类参考文献。 | `[已核实-原文]` |
| [458286 Is there always at least one Markov number between n and n²?](https://mathoverflow.net/questions/458286/is-there-always-at-least-one-markov-number-between-n-and-n2-for-n-2) | — | 搜索摘要：奇数下标 Fibonacci 数是 Markov 数，故成立。 | `[待核]`（只看到搜索摘要） |

### 7.2 Math StackExchange

| 链接 | 分数/答案 | 要点 | 核实 |
| --- | --- | --- | --- |
| [4960816 What causes this involution behaviour on the Markov tree?](https://math.stackexchange.com/questions/4960816/what-causes-this-involution-behaviour-on-the-markov-tree) | 5 / 1 | 提问者自拟的 Markov 树「对合」猜想；唯一回答用 order-3 apeirogonal tiling 解释，**未给出证明**。 | `[已核实-原文]` |
| [3267581 Prove that Markov numbers has all the solution…](https://math.stackexchange.com/questions/3267581/prove-that-markov-numbers-has-all-the-solution-to-the-markov-diophantine-equatio) | 1 / 1 | 答：Hurwitz 1907；Vieta jumping。 | `[已核实-原文]` |
| [3201220 Number of solutions to Markov Diophantine equation mod p](https://math.stackexchange.com/questions/3201220/number-of-solutions-to-markov-diophantine-equation-mod-p) | 4 / 2 | `S(p) = p² + 3·(−1/p)·p`（非零解）。 | `[已核实-原文]` |
| [4635514 What is the relevance of studying the Markov Diophantine Equation…](https://math.stackexchange.com/questions/4635514/what-is-the-relevance-of-studying-the-markov-diophantine-equation-and-its-genera) | 1 / 0 | 提问，无答案。 | `[已核实-原文]` |
| [4682182 Help with a proof on asymptotic behaviour of the counting function of Markov Numbers (Zagier)](https://math.stackexchange.com/questions/4682182/help-with-a-proof-on-asymptotic-behaviour-of-the-counting-function-of-markov-num) | 1 / 0 | — | `[已核实-摘要]`（仅标题） |

### 7.3 博客 / Reddit / 综述

- [待验证] Terence Tao 博客：两轮 `web_search` 没有搜到任何与 Markov 唯一性相关的 Tao 博文。
- [待验证] Reddit r/math：没有搜到相关讨论串（未直接访问 reddit.com）。
- `[待核]` BIRS 2025 工作坊报告 [Perspectives on Markov numbers](https://www.birs.ca/workshops/2025/25w5411/report25w5411.pdf)
  （Fuchs–Gaster–Martinez-Granado–Rabideau，2025-01-26 至 31）：只看到搜索摘要。
- `[待核]` Wikipedia「Markov number」条目（<https://en.wikipedia.org/wiki/Markov_number>）：本机连接超时未读；
  Left to Solve 页面转述它「proofs have been claimed and none seems to be correct」，并称 2020、2023 年证明了较弱变体
  （Rabideau–Schiffler 的固定分子变体等）。

### 7.4 GitHub-only 手稿（围绕唯一性猜想）

- [dutykh/markov-etat](https://github.com/dutykh/markov-etat)（LGPL-2.1，0★，Typst + Python）：
  [已核实-原文] README 与摘要——Dutykh & Vuillon, *A Cohn-tree reduction of the Frobenius–Markov uniqueness conjecture*
  （「submitted, 2026」，非同行评议）。自述把唯一性**归约**到「Exceptional Terminal Arithmetic Theorem (ETAT)」，
  并证明了最小例外方向 `(R,H) = (6,5)`、`g = 2` 的情形；「The full ETAT remains open」。
  代码是纯标准库 Python（含 17 个 `minimal_direction_g2` 证书脚本 + Magma/Sage 脚本）。
  [待验证] 我没有读 `manuscript/DD-LV-Markov.typ` 正文，也没有跑证书脚本。
- [dutykh/fibonacci-pell-nearest-gaps](https://github.com/dutykh/fibonacci-pell-nearest-gaps)（LGPL-2.1，0★）：
  [已核实-原文] README——同两位作者的六篇「已投稿、未发表」手稿（Fibonacci–Pell 最近间隙、端点成本、
  有效迹界、回文反射、十三行 Farey、Cohn 幺半群中的孪生），每篇附精确计算。第 5、6 篇自述「若…则推出唯一性」的猜想。
  [待验证] 未读正文。
- Heffern [hexagon:2611.00410v1](https://hexagonmath.org/pdf/2611.00410)：见 §4。
  [推断] `hexagon:2611.00410` 是 hexagonmath.org 的编号，**不是** arXiv:2611.00410。

## 8. 对本次形式化的建议

[推断] 按「省事程度」排序：

1. **M4 直接移植，不必从零写**。三份现成证明互相独立，设计各不相同：
   - 若想少写 `Fin 3` / 置换的 boilerplate：mrisager 的 `ℕ×ℕ×ℕ` + `min/max` 父节点 + `List Bool` 字最贴近我们
     `c ≤ b ≤ a` 的有序陈述；其 `t1_markovWord_injective` 还额外给出「每个三元组在树里出现一次」。
   - 若想用簇代数 / `Fin 3` 接口：ClusterAlgebras 的 `IsMarkovTriple`（`Fin 3 → ℕ`）+ `markovMove`；
     注意它在 `ℚ` 上定义 move（`(a_i²+a_j²)/a_k`），整数性由定理携带。
   - 若想要 Mathlib 风格的图论结论：TauCeti 的 `markoffGraph_isTree`（但工具链 4.38.0-rc2，需适配）。
2. **陈述对齐**：我们的规范陈述（`Conjecture.lean`：`c ≤ b ≤ a` 排序、`ℕ`）与 formal-papers 的
   `isMarkovUniqueAt_iff_ordered`（`ℤ`、`a ≤ b ≤ c`）是同一个数学命题；formal-conjectures / L4H / markov-unicity / OMA
   都用「`ℕ`、非降序、`0 < x`」的 `IsMarkovTriple`。**没有一家**用我们最初那种「`a` 最大、有序对 `(b,c)` 不排序」的写法
   （它是假命题，见下）。
3. **M5 已有可对照的 Lean 证明**：`markov_unique_prime_pow`、`markov_unique_two_mul_prime_pow`、
   `markov_even_mod_32`、`markov_exists_cohn`（markov-unicity）；`markov_uniqueness_divisor_obstruction`（octonionica）。
4. **M3 的对手很强**：别人已核到 `10^30000`（mrisager）、`10^500000`（Tan–Zhang）、一万亿个值（Heffern）。
   我们的脚本 `scripts/compute/markov_lib.py` 只需保证正确性与可复现，不必拼规模。
5. **不要重复的失败路线**：Left to Solve 的 H3 归约链与 Dutykh–Vuillon 的 ETAT 归约都停在「一个明确的未证算术命题」，
   值得读它们的**精确缺口陈述**再决定路线。

[已验证(附命令)] 顺带独立复核了 lead 在 `StatementAlignment.lean` 里的反驳（`/tmp/markov-lit-code/check_goal.py`，
枚举 `a < 200` 的全部解）：`a ≥ b, c` 的解 16 个，字面有序对版本的违反配对 14 个，
最小反例 `((5,1,2),(5,2,1))`，其余为 `(13,1,5)/(13,5,1)`、`(29,2,5)/(29,5,2)`、`(34,1,13)/(34,13,1)`、`(89,1,34)/(89,34,1)`、`(169,2,29)/(169,29,2)`、`(194,5,13)/(194,13,5)`。

## 9. 已核实事实 / 推断 / 开放问题 / 下一步

### 已核实事实

- [已验证(附命令)] Mathlib4 无 Markov 方程内容；GitHub 上未搜到 Coq/Isabelle/Agda/HOL Light 的 Markov 方程形式化。
- [已核实-原文] 三份独立的 Lean 4 形式化已证明 Vieta 变换 + 下降 + Markov 定理（ClusterAlgebras、TauCeti、mrisager），
  另有两份零 Mathlib 版本（octonionica、soviet-science-lean）。
- [已核实-原文] formal-conjectures、formal-papers、L4H、OMA 都把猜想登记为 open；无一给出证明。
- [已核实-原文] markov-unicity 证明了素数幂与 `2·p^k` 的唯一性（Lean 4.35.0，库内无 `sorry`；AI 生成、无人审稿）。
- [已验证(附命令)] `markov_gaps.py 300` 复现 86,518 个三元组、0 个重复最大项。
- [已核实-原文] 没有任何公开来源声称已证明完整猜想；Heffern 与 Dutykh–Vuillon 都明说「remains open」。

### 推断

- [推断] 移植时最大的摩擦是**工具链与模块系统**：ClusterAlgebras / markov-unicity / octonionica / soviet-science-lean 用
  `module` + `public import`（4.35.0），TauCeti 在 4.38.0-rc2，mrisager 在 4.28.0（无 `module`）；本仓库是 4.36.0。
- [推断] markov-unicity 的 `MarkovUniqueUpTo10Pow300` 是一个「把计算结果当假设」的显式接口，可以照此设计我们的
  「已验证到 `N`」假设，避免在 Lean 里重跑大枚举。

### 开放问题

- [待验证] TauCeti 的 `markoffGraph_isTree` 等定理是否在 4.36.0 下可编译（未构建）。
- [待验证] Palomar preflight 的检查内容；markov-unicity 的定理是否被独立比较器接受。
- [待验证] Dutykh–Vuillon 的 ETAT 归约是否正确（只读了 README/摘要）；Heffern 的计算是否可复现。
- [待核] Wikipedia 条目列出的「已声称但似乎错误的证明」具体是哪些。
- [待核] `weiyangzen/awesome_theorems`、`thatnealpatel/proofs`、WolframInstitute 三个未读文件是否相关。

### 下一步

1. 读 `BARRIERS.md`（markov-unicity）与 Left to Solve 的 `R1.H3` 子树，摘出「未证命题的精确陈述」。
2. 决定 M4 的移植对象（建议 mrisager 或 ClusterAlgebras），先做 `Fin 3`/有序三元组的等价引理。
3. 把 `literature/code-and-forums.md` 里的数值范围表与 `notes/computation.md` 对齐，避免重复劳动。

## 附：中间产物

- 抓取的文件、克隆的仓库、API 响应：`/tmp/markov-lit-code/`（`files/`、`clones/`、`gh/`、`se/`、`oma/`、`web/`）。
- 复核脚本：`/tmp/markov-lit-code/check_goal.py`。
