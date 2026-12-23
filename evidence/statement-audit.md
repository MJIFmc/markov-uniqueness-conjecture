# Lean 陈述语义审计(task-18)

审计人:agent `lean-audit`。日期:2026-12-24。范围:`lean/` 下五个库的全部规范陈述、移植定理与桥接定理的**陈述**(类型)语义;证明体不在范围内(已由内核检查)。

## 0. 方法、环境与可复现性

- 工具链:`leanprover/lean4:v4.36.0`;mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`;构建目录 `/mnt/mldata/math/markov-lean`。
- 审计时仓库 `lean/` 与构建目录副本**内容一致**(`LC_ALL=C diff -rq lean /mnt/mldata/math/markov-lean` 只报告 `.lake/` 与 `README-DO-NOT-EDIT.txt`;[已核实])。
- 类型打印命令(全部退出码 0,原始输出在 `/tmp/markov-lean-audit/`):

  ```bash
  export PATH="$HOME/.local/bin:$HOME/.elan/bin:$PATH"
  cd /mnt/mldata/math/markov-lean
  lake env lean /tmp/markov-lean-audit/A_ours_pp.lean      # A/C/D/E
  lake env lean /tmp/markov-lean-audit/B_unicity_pp.lean   # B(B_unicity_pp 退出码 1,原因见 §4 注)
  lake env lean /tmp/markov-lean-audit/C_sanity_pp.lean    # B 的非空性见证
  lake env lean /tmp/markov-lean-audit/F_defs_pp.lean      # TauCeti/PaperLib 定义
  lake env lean /tmp/markov-lean-audit/D_axioms.lean       # #print axioms
  lake env lean /tmp/markov-lean-audit/E_nonvacuity.lean   # 本仓库陈述的非空性/边界例(全部通过)
  ```

- 本审计**没有运行 `lake build`**(避免与并行 agent 的构建锁冲突);五个库的 `import` 在 `lake env lean` 下全部成功,说明 `.olean` 齐备。
- 源码哈希(`sha256sum`,2026-12-24T00:47+08:00):

  | 文件 | sha256 |
  | --- | --- |
  | `lean/MarkovUniqueness/Conjecture.lean` | `ffcc06407a7b777566241e47cdab5575f6661a4c263a3108c569fe44eab79dae` |
  | `lean/MarkovUnicity/Basic.lean` | `af91f0cdd3da73c9bbe92a13d8a99bf059c5a9e5835969fc640b64a86566a989` |
  | `lean/MarkovUnicity/UnitaryBounds.lean` | `af746a52e1f382fd1448b3bfb5dfd06aae02ef9092e772d4d930a7e2c553a02c` |
  | `lean/MarkovUnicity/Bridge.lean` | `f479ec037f145945b903b3898028c28af62cd9b3b9cfb9c4af2427065ee56855` |
  | `lean/MarkovUnicity/Sanity.lean` | `48447a93d79fe90cfc8c6eb1a072fa3a48716b7bfa081c4c358ab3d5c8c964dc` |
  | `lean/PaperLib/MarkovUniquenessBridge.lean` | `a7e9e2e060dec2950856ddf0bb643d4504279de49588ec6070a9d34510988c15` |
  | `lean/PaperLib/NumberTheory/Markoff/Conjecture.lean` | `0e6980856f5396692e04cc9df37b6e153fb40089dc999447d9d8e992fa701fbd` |
  | `lean/ClusterAlgebras/NumberTheory/MarkovTriplesBridge.lean` | `353db1e7be1d9d9538066939f7d32b1747633b149188a8679f1428d848443e8c` |
  | `lean/TauCeti/NumberTheory/Markoff/Tree.lean` | `bd207b1a3406eab5d34309fddb3281eaa7b059add892b999838d73f7b7174467` |
  | `lean/TauCeti/NumberTheory/Markoff/Descent.lean` | `7c3138b8591659cafcfba060883330880b00d7e05005bc95b50871ead25f6040` |

- 判定词:**对齐** = 类型就是预期的那句话(仅有无害冗余);**需注意** = 类型与预期一致,但读者必须知道某个限定(条件性、某处真空、命名易误、范围超出文献);**有出入** = 类型与预期不符。断言等级:**[已核实]** = 本次 `lake env lean` 输出或脚本/原文直接看到;**[待验证]** = 未能核实;**未决** = 悬而未决。
- "Lean 类型(原样)"列是默认 pretty-printer 输出的逐字转录,只把换行换成 `<br>`、缩进压成空格;完整原始输出见上面列出的 `.out` 文件。

## 1. 结论摘要

1. **规范陈述与用户目标对齐。** `MarkovUniqueness.MarkovUniquenessConjecture` 就是"两个正整数解都按 `c ≤ b ≤ a` 排序时 `b = b' ∧ c = c'`";它与"只要求 `a` 是最大数、结论为无序对相等"的 `MarkovUniquenessUnordered` 的等价性、两座桥接定理(⟺ MarkovUnicity 的升序形式、⟺ formal-papers 的 ℤ 形式)都已机检。**未发现任何 Lean 陈述与预期"有出入"。** [已核实]
2. **仓库没有声称证明了猜想。** `MarkovUniquenessConjecture`、`MarkovUniquenessUnordered`、`MarkovUnicity.FrobeniusMarkovUnicity`、`Markoff.MarkovUniquenessConjecture`、`MarkovUniqueness.DeepMindUnicity` 都是 `def … : Prop`,不是定理,也不是 `axiom`;没有任何定理以它们为结论。`MarkovUnicity.MarkovUniqueUpTo10Pow300` 也是 `def`(命题),不是公理。[已核实]
3. **三处必须写清的限定**(详见 §2 B13–B16、§5):(a) `corollary1_1_odd/even` 是**条件**结果,前提 `MarkovUniqueUpTo10Pow300` 未在 Lean 内证明(外部计算证书);(b) 所有"碰撞"定理的前提等价于"猜想为假"(机检收据),猜想为真时它们真空;(c) 素数幂定理包含 `p = 2`、`k = 0`,超出文献陈述(多出的情形非空真或真空)。
4. **一处笔记与 Lean 不一致**:`notes/attack-number-theory.md` 的 N7(第 19、316、381–383 行)漏了 Lean 定理 `cofactor_unicity_of_bound_odd` 的奇性前提 `(c * p ^ k) % 2 = 1`。已单独通知 lead。

## 2. 总表

### A. MarkovUniqueness(本仓库规范陈述)

| 声明全名 | Lean 类型(原样) | 数学陈述(带全部前提) | 预期含义 | 判定 | 备注 |
| --- | --- | --- | --- | --- | --- |
| `MarkovUniqueness.IsMarkovTriple` | `def MarkovUniqueness.IsMarkovTriple : ℕ → ℕ → ℕ → Prop := fun a b c => a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c` | `a² + b² + c² = 3abc`(ℕ 上;不含正性,不含排序) | Markov 方程 | 对齐 | [已核实] `IsMarkovTriple 0 0 0` 成立(`decide`),且是唯一含零坐标的解(`E_nonvacuity.lean` 已证)。所以凡用它的地方必须另加正性,各陈述都加了。 |
| `MarkovUniqueness.MarkovUniquenessConjecture` | `def MarkovUniqueness.MarkovUniquenessConjecture : Prop := ∀ (a b c b' c' : ℕ), 0 < a → 0 < b → 0 < c → 0 < b' → 0 < c' → MarkovUniqueness.IsMarkovTriple a b c → MarkovUniqueness.IsMarkovTriple a b' c' → c ≤ b ∧ b ≤ a → c' ≤ b' ∧ b' ≤ a → b = b' ∧ c = c'` | 对任意正整数 `a,b,c,b',c'`,若 `(a,b,c)`、`(a,b',c'))` 都满足 `a²+b²+c²=3abc`(各自),且 `c ≤ b ≤ a`、`c' ≤ b' ≤ a`,则 `b = b'` 且 `c = c'`。 | 用户目标:同一最大数 `a` 只属于一个正整数解(规范化为有序三元组后 `b=b', c=c'`) | 对齐 | [已核实] 是 `def : Prop`,非定理非公理。`0 < b`、`0 < b'`、`0 < c'` 可由 `0 < c` 与排序推出(冗余,无害)。对非 Markov 数的 `a` 真空。弱不等号覆盖平局 `(1,1,1)`、`(2,1,1)`(`E_nonvacuity.lean` 已核:排序解中 `a=1` 只有 `(1,1,1)`,`a=2` 只有 `(2,1,1)`)。`#print axioms`:[propext]。 |
| `MarkovUniqueness.MarkovUniquenessUnordered` | `def MarkovUniqueness.MarkovUniquenessUnordered : Prop := ∀ (a b c b' c' : ℕ), 0 < a → 0 < b → 0 < c → 0 < b' → 0 < c' → MarkovUniqueness.IsMarkovTriple a b c → MarkovUniqueness.IsMarkovTriple a b' c' → b ≤ a ∧ c ≤ a → b' ≤ a ∧ c' ≤ a → b = b' ∧ c = c' ∨ b = c' ∧ c = b'` | 同上但只要求 `a` 是两个三元组的最大数(`b ≤ a`、`c ≤ a`;不要求 `b,c` 之间有序),结论是多重集 `{b,c} = {b',c'}`。 | 用户原话"且 a 是最大数"的形式 | 对齐 | [已核实] 前提可满足且可用两个**不同**三元组满足:`(5,1,2)` 与 `(5,2,1)`(`E_nonvacuity.lean`)。结论是无序对相等,不是字面的 `b=b' ∧ c=c'`(字面版为假,见 A6)。 |
| `MarkovUniqueness.markov_uniqueness_unordered_iff` | `MarkovUniqueness.markov_uniqueness_unordered_iff : MarkovUniqueness.MarkovUniquenessConjecture ↔ MarkovUniqueness.MarkovUniquenessUnordered` | 排序形式 ⟺ 无序形式(双向)。 | 两种写法的陈述对齐 | 对齐 | [已核实] 双向都在类型里(单个 `↔`)。`#print axioms`:[propext]。 |
| `MarkovUniqueness.markov_uniqueness_iff` | `MarkovUniqueness.markov_uniqueness_iff : MarkovUniqueness.MarkovUniquenessConjecture ↔ ∀ (a b c b' c' : ℕ), 0 < a → 0 < b → 0 < c → 0 < b' → 0 < c' → a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c → a ^ 2 + b' ^ 2 + c' ^ 2 = 3 * a * b' * c' → c ≤ b ∧ b ≤ a → c' ≤ b' ∧ b' ≤ a → b = b' ∧ c = c'` | 规范陈述 ⟺ `GOAL.md` 里逐字写出的 `markov_uniqueness`。 | 规范陈述与 GOAL 定理形式是同一命题 | 对齐 | [已核实] 证明是 `Iff.rfl`,即定义展开。 |
| `MarkovUniqueness.markov_uniqueness_of_conjecture` | `MarkovUniqueness.markov_uniqueness_of_conjecture : MarkovUniqueness.MarkovUniquenessConjecture → ∀ (a b c b' c' : ℕ), 0 < a → 0 < b → 0 < c → 0 < b' → 0 < c' → a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c → a ^ 2 + b' ^ 2 + c' ^ 2 = 3 * a * b' * c' → c ≤ b ∧ b ≤ a → c' ≤ b' ∧ b' ≤ a → b = b' ∧ c = c'` | 若猜想成立,则 GOAL 的逐字定理成立。 | 同上(定理形式) | 对齐 | [已核实] 以猜想本身为前提,**不是**对猜想的证明。 |
| `MarkovUniqueness.isMarkovTriple_swap` | `MarkovUniqueness.isMarkovTriple_swap : ∀ (a b c : ℕ), MarkovUniqueness.IsMarkovTriple a b c ↔ MarkovUniqueness.IsMarkovTriple a c b` | 方程关于后两个变量对称。 | 对称性 | 对齐 | [已核实] |
| `MarkovUniqueness.LiteralOrderedStatement` / `MarkovUniqueness.not_literal_ordered_statement` | `def MarkovUniqueness.LiteralOrderedStatement : Prop := ∀ (a b c b' c' : ℕ), 0 < a → 0 < b → 0 < c → 0 < b' → 0 < c' → MarkovUniqueness.IsMarkovTriple a b c → MarkovUniqueness.IsMarkovTriple a b' c' → b ≤ a ∧ c ≤ a → b' ≤ a ∧ c' ≤ a → b = b' ∧ c = c'`<br>`MarkovUniqueness.not_literal_ordered_statement : ¬MarkovUniqueness.LiteralOrderedStatement` | "只要求 `a` 最大、按有序对 `(b,c)` 比较"的字面版本为**假**;反例 `(5,1,2)` 与 `(5,2,1)`。 | 对错误陈述的反驳 | 对齐 | [已核实] 全部前提由内核 `decide` 核验。**这是对错误陈述的反驳,不是对猜想的反驳。** |
| `MarkovUniqueness.IsSortedMarkovTriple` | `def MarkovUniqueness.IsSortedMarkovTriple : ℕ → ℕ → ℕ → Prop := fun x y z => 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 = 3 * x * y * z` | `0 < x ≤ y ≤ z` 且满足方程(升序,最大数在第三位)。 | DeepMind `formal-conjectures` 的 `IsMarkovTriple` | 对齐 | [已核实] 与上游 `FormalConjectures/Wikipedia/MarkovNumbers.lean` 逐字一致(2026-12-24 抓取 raw 文件核对;上游同名,本仓库改名以免冲突)。 |
| `MarkovUniqueness.IsMarkovNumber` | `def MarkovUniqueness.IsMarkovNumber : ℕ → Prop := fun n => ∃ a b, MarkovUniqueness.IsSortedMarkovTriple n a b` | `n` 是某个排序三元组的**最小位**。 | DeepMind 的 `IsMarkovNumber` | 需注意 | [已核实] 与上游逐字一致。**命名易误**:本仓库另有两个同名不同义的 `IsMarkovNumber`(`MarkovUnicity`:最大位;`Markoff`:任一坐标)。已核 `IsMarkovNumber 1`(`(1,1,1)`)、`2`(`(2,5,29)`)、`5`(`(5,13,194)`)。 |
| `MarkovUniqueness.DeepMindUnicity` | `def MarkovUniqueness.DeepMindUnicity : Prop := ∀ (c : ℕ), MarkovUniqueness.IsMarkovNumber c → ∃! q, MarkovUniqueness.IsSortedMarkovTriple q.1 q.2 c` | 每个 Markov 数 `c`(最小位意义下)恰是唯一一个排序三元组 `(q.1, q.2, c)` 的最大位(`q.1 ≤ q.2 ≤ c`)。 | 上游 `markov_unicity_conjecture` 的陈述 | 需注意 | [已核实] 与上游逐字一致(`sorry` 换成 `Prop`)。`∃!` 含存在性;与 A2 的等价**未被声称、也未证明**(文件自述需要 B2/B3)。`c = 1` 处 `∃!` 成立(`E_nonvacuity.lean` 已证:最大位为 1 的排序三元组只有 `(1,1,1)`)。 |

### B. MarkovUnicity(移植自 mathdiscoveries/markov-unicity;上游自述"AI 生成、未经人类审稿")

| 声明全名 | Lean 类型(原样) | 数学陈述(带全部前提) | 预期含义 | 判定 | 备注 |
| --- | --- | --- | --- | --- | --- |
| `MarkovUnicity.IsMarkovTriple` | `def MarkovUnicity.IsMarkovTriple : ℕ → ℕ → ℕ → Prop := fun x y z => 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 = 3 * x * y * z` | `0 < x ≤ y ≤ z` 且 `x²+y²+z² = 3xyz`(升序;正性与排序都写进定义)。 | 归一化 Markov 三元组(最大数在第三位) | 对齐 | [已核实] 与本仓库降序形式 `(a,b,c)` 的对应是 `(x,y,z) ↔ (c,b,a)`,由 C1 机检。 |
| `MarkovUnicity.IsMarkovNumber` | `def MarkovUnicity.IsMarkovNumber : ℕ → Prop := fun z => ∃ x y, MarkovUnicity.IsMarkovTriple x y z` | `z` 是某个归一化三元组的最大坐标。 | Markov 数 | 对齐 | [已核实] 与 A 表的同名定义含义不同(最大位 vs 最小位)。 |
| `MarkovUnicity.IsUniqueMarkov` | `def MarkovUnicity.IsUniqueMarkov : ℕ → Prop := fun z => ∀ (x₁ y₁ x₂ y₂ : ℕ), MarkovUnicity.IsMarkovTriple x₁ y₁ z → MarkovUnicity.IsMarkovTriple x₂ y₂ z → x₁ = x₂ ∧ y₁ = y₂` | 最大数为 `z` 的归一化三元组**至多一个**。 | "在 `z` 处唯一" | 对齐 | [已核实] 只说"至多一个",不说存在;`z` 不是 Markov 数时真空(`isUniqueMarkov_neg` 明确否定"唯一 ⇒ 是 Markov 数")。 |
| `MarkovUnicity.FrobeniusMarkovUnicity` | `def MarkovUnicity.FrobeniusMarkovUnicity : Prop := ∀ (z : ℕ), MarkovUnicity.IsUniqueMarkov z` | 每个自然数 `z` 处至多一个归一化三元组。 | Frobenius 唯一性猜想(升序形式) | 对齐 | [已核实] `def : Prop`。与 A2 等价(C1)。量化到所有 `z`(不限于 Markov 数),非 Markov 数处真空。 |
| `MarkovUnicity.oddPart2` | `def MarkovUnicity.oddPart2 : ℕ → ℕ := fun z => if z % 2 = 0 then z / 2 else z` | `z` 偶则 `z/2`,否则 `z`。 | Markov 数 `z` 的奇数部分 `z̃` | 需注意 | [已核实] 名字有误导:对一般 `z` 不是奇数部分(如 `oddPart2 12 = 6`);只对 Markov 数成立(`4 ∤ z`,`oddPart2_odd_and_mul` 已证其为奇数且 `z = 2·z̃` 或 `z̃`)。被审定理里 `oddPart2 z` 的 `z` 都是某个三元组的最大数,故安全。`z = 0` 时为 0(不进入任何定理)。 |
| `MarkovUnicity.IsCharRoot` | `def MarkovUnicity.IsCharRoot : ℕ → ℕ → ℕ → ℕ → Prop := fun x y z u => 0 < 2 * u ∧ 2 * u < z ∧ u ^ 2 + 1 ≡ 0 [MOD z] ∧ (x ≡ u * y [MOD z] ∨ y ≡ u * x [MOD z])` | `u` 是 `(x,y,z)` 的特征根:`1 ≤ u < z/2`,`u² ≡ −1 (mod z)`,且 `x ≡ u·y` 或 `y ≡ u·x (mod z)`。 | 特征根(Frobenius 同余) | 对齐 | [已核实] `z ≤ 2` 时定义域为空(`2u < z` 与 `u > 0` 矛盾);各定理都带 `5 ≤ z`。`(1,2,5)` 的特征根是 `u = 2`(`isCharRoot_pos`),`u = 1` 不是(`isCharRoot_neg`)。 |
| `MarkovUnicity.markov_pairwise_coprime` | `@MarkovUnicity.markov_pairwise_coprime : ∀ {x y z : ℕ}, MarkovUnicity.IsMarkovTriple x y z → x.Coprime y ∧ x.Coprime z ∧ y.Coprime z` | 归一化三元组的三个坐标两两互素。 | 经典性质(Zhang 2007 §1.4 推论) | 对齐 | [已核实] 非空:`(1,2,5)`(`markov_pairwise_coprime_nonvacuous`)。平局 `(1,1,1)` 也成立。 |
| `MarkovUnicity.markov_even_mod_32` | `@MarkovUnicity.markov_even_mod_32 : ∀ {x y z : ℕ}, MarkovUnicity.IsMarkovTriple x y z → 2 ∣ z → z % 32 = 2` | 偶的最大坐标 `z` 满足 `z ≡ 2 (mod 32)`。 | Zhang 2007:偶 Markov 数 ≡ 2 (mod 32) | 对齐 | [已核实] 非空:`z = 2`(`(1,1,2)`),`z = 34`(`(1,13,34)`)。文献:`literature/classical.md` §3(Acta Arith. 128 (2007), 295–301)。 |
| `MarkovUnicity.markov_vieta_descend` | `@MarkovUnicity.markov_vieta_descend : ∀ {x y z : ℕ}, MarkovUnicity.IsMarkovTriple x y z → 5 ≤ z → z < 3 * x * y ∧ 0 < 3 * x * y - z ∧ 3 * x * y - z < y ∧ MarkovUnicity.IsMarkovTriple (min x (3 * x * y - z)) (max x (3 * x * y - z)) y` | `z ≥ 5` 时 `z' = 3xy − z` 满足 `0 < z' < y < z`,且 `(min(x,z'), max(x,z'), y)` 仍是归一化三元组(最大数为 `y`)。 | Vieta 下降(Zhang 2007 §1.4 / Markov 1880) | 对齐 | [已核实] `3 * x * y - z` 是 `ℕ` 减法,但同时断言了 `z < 3xy`,无截断问题。`z ∈ {1,2}` 的退化情形由前提 `5 ≤ z` 排除。 |
| `MarkovUnicity.markov_triple_unique_of_charRoot` | `@MarkovUnicity.markov_triple_unique_of_charRoot : ∀ {x₁ y₁ x₂ y₂ z u : ℕ}, MarkovUnicity.IsMarkovTriple x₁ y₁ z → MarkovUnicity.IsMarkovTriple x₂ y₂ z → 5 ≤ z → MarkovUnicity.IsCharRoot x₁ y₁ z u → MarkovUnicity.IsCharRoot x₂ y₂ z u → x₁ = x₂ ∧ y₁ = y₂` | `z ≥ 5` 时,共同特征根 `u` 唯一确定归一化三元组。 | 特征根唯一 ⇒ 三元组唯一 | 对齐 | [已核实] 非空:`(1,2,5)`,`u = 2`(`markov_triple_unique_of_charRoot_nonvacuous`)。**注意**:这是"同一 `u`"的唯一性,不是"同一 `z`"的唯一性。 |
| `MarkovUnicity.markov_collision_unitary_split` | `@MarkovUnicity.markov_collision_unitary_split : ∀ {x₁ y₁ x₂ y₂ z : ℕ}, MarkovUnicity.IsMarkovTriple x₁ y₁ z → MarkovUnicity.IsMarkovTriple x₂ y₂ z → (x₁, y₁) ≠ (x₂, y₂) → 5 ≤ z ∧ ∃ u₁ u₂, MarkovUnicity.IsCharRoot x₁ y₁ z u₁ ∧ MarkovUnicity.IsCharRoot x₂ y₂ z u₂ ∧ u₁ ≠ u₂ ∧ have zt := MarkovUnicity.oddPart2 z; have R := zt.gcd (↑u₁ - ↑u₂).natAbs; have S := zt.gcd (u₁ + u₂); R * S = zt ∧ R.Coprime S ∧ 1 < R ∧ 1 < S` | 若两个**不同**的归一化三元组共享最大数 `z`,则 `z ≥ 5`,且存在不同特征根 `u₁ ≠ u₂`,使 `R = gcd(z̃, abs(u₁−u₂))`、`S = gcd(z̃, u₁+u₂)` 给出 `z̃ = oddPart2 z` 的非平凡互素分解 `R·S = z̃`(`R,S > 1`)。 | 碰撞的必要条件("酉分解") | 需注意 | [已核实] 前提"两个不同三元组共享 `z`"**等价于猜想为假**(`Sanity.markov_collision_conditional_receipt`,机检):猜想为真时本定理真空。非空性:未决(依赖猜想真假)。定性上与 Button 2001"碰撞 ⟹ `z` 的奇数部分至少两个不同素因子"一致(`notes/audit-riedel.md` 转述;Button 原文未读,[待验证]);`R,S` 的精确定义是上游 AI 仓库的,无文献出处。 |
| `MarkovUnicity.markov_unique_prime_pow` | `@MarkovUnicity.markov_unique_prime_pow : ∀ {p k : ℕ}, Nat.Prime p → MarkovUnicity.IsUniqueMarkov (p ^ k)` | 对任意素数 `p` 与任意 `k : ℕ`,`p^k` 处至多一个归一化三元组。 | 素数幂 Markov 数唯一(Zhang 2007 Thm 1;Baragar/Button/Schmutz) | 需注意 | [已核实] 非空:`p=5,k=1`(`(1,2,5)`);`p=2,k=0`(`z=1`,`(1,1,1)`)、`p=2,k=1`(`z=2`,`(1,1,2)`)也非空(本审计 `C_sanity.lean` 已核)。`p = 2, k ≥ 2` 时 `4 ∣ 2^k`,不是 Markov 数,**真空**。`k = 0` 时 `p^0 = 1`,非空真。文献陈述是"最大元为素数幂(奇素数,`k ≥ 1`)";Lean 版更宽(多出的情形都真)。`k` 无 `1 ≤ k` 前提。 |
| `MarkovUnicity.markov_unique_two_mul_prime_pow` | `@MarkovUnicity.markov_unique_two_mul_prime_pow : ∀ {p k : ℕ}, Nat.Prime p → MarkovUnicity.IsUniqueMarkov (2 * p ^ k)` | 对任意素数 `p` 与任意 `k`,`2·p^k` 处至多一个归一化三元组。 | 两倍素数幂唯一(同上) | 需注意 | [已核实] 非空:`p=17,k=1`(`z=34`);`p=2,k=0`(`z=2`)。`p = 2, k ≥ 1` 时 `4 ∣ 2·2^k`,**真空**。`p` 奇、`k = 0` 即"两倍素数" `z = 2p`(`p = 5` 时 `z = 10` 不是 Markov 数,真空;`p = 17` 时 `z = 34` 非空)。 |
| `MarkovUnicity.markov_collision_vieta_quadratic` | `@MarkovUnicity.markov_collision_vieta_quadratic : ∀ {x₁ y₁ x₂ y₂ z : ℕ}, MarkovUnicity.IsMarkovTriple x₁ y₁ z → MarkovUnicity.IsMarkovTriple x₂ y₂ z → (x₁, y₁) ≠ (x₂, y₂) → 5 ≤ z ∧ ∃ u₁ u₂, MarkovUnicity.IsCharRoot x₁ y₁ z u₁ ∧ MarkovUnicity.IsCharRoot x₂ y₂ z u₂ ∧ u₁ ≠ u₂ ∧ have zt := MarkovUnicity.oddPart2 z; have R := zt.gcd (↑u₁ - ↑u₂).natAbs; have S := zt.gcd (u₁ + u₂); R * S = zt ∧ R.Coprime S ∧ 1 < R ∧ 1 < S ∧ (∃ X₁ r₁, 1 ≤ X₁ ∧ 1 ≤ r₁ ∧ R ^ 4 = X₁ ^ 2 + 3 * z * r₁ * X₁ + r₁ ^ 2) ∧ ∃ X₂ r₂, 1 ≤ X₂ ∧ 1 ≤ r₂ ∧ S ^ 4 = X₂ ^ 2 + 3 * z * r₂ * X₂ + r₂ ^ 2` | 在 B11 的结论之外,`R⁴ = X₁² + 3 z r₁ X₁ + r₁²` 与 `S⁴ = X₂² + 3 z r₂ X₂ + r₂²` 各有正整数解。 | 碰撞的必要条件(范数方程) | 需注意 | [已核实] 同 B11:前提等价于猜想为假;非空性未决。与 Baragar 1996 Thm 1.1 的范数方程 `x²+y²−3mxy = −m²` 形状相关但不是同一条(Baragar 原文 `[已核实-原文]`,见 `literature/classical.md` §4.2);精确常数无文献出处。 |
| `MarkovUnicity.theorem1_unitary_collision_bounds` | `@MarkovUnicity.theorem1_unitary_collision_bounds : ∀ {x₁ y₁ x₂ y₂ z : ℕ}, MarkovUnicity.IsMarkovTriple x₁ y₁ z → MarkovUnicity.IsMarkovTriple x₂ y₂ z → (x₁, y₁) ≠ (x₂, y₂) → 5 ≤ z ∧ ∃ u₁ u₂, MarkovUnicity.IsCharRoot x₁ y₁ z u₁ ∧ MarkovUnicity.IsCharRoot x₂ y₂ z u₂ ∧ u₁ ≠ u₂ ∧ have zt := MarkovUnicity.oddPart2 z; have R := zt.gcd (↑u₁ - ↑u₂).natAbs; have S := zt.gcd (u₁ + u₂); R * S = zt ∧ R.Coprime S ∧ 1 < R ∧ 1 < S ∧ (z % 2 = 1 → 27 * z + 82 ≤ min R S ^ 4) ∧ (z % 48 = 1 ∨ z % 48 = 5 ∨ z % 48 = 17 ∨ z % 48 = 37 → 72 * z + 73 ≤ min R S ^ 4) ∧ (z % 48 = 25 ∨ z % 48 = 41 → 63 * z + 58 ≤ min R S ^ 4) ∧ (z % 2 = 0 → z % 32 = 2 ∧ (z % 96 = 2 ∨ z % 96 = 34) ∧ 2 * (R * S) = z ∧ 18 * z + 13 ≤ min R S ^ 4)` | 碰撞 ⟹ `z ≥ 5`,存在不同特征根与 `R,S` 如 B11;`z` 奇时 `min(R,S)⁴ ≥ 27z+82`(`z ≡ 1,5,17,37 (mod 48)` 时 `≥ 72z+73`;`z ≡ 25,41 (mod 48)` 时 `≥ 63z+58`);`z` 偶时 `z ≡ 2 (mod 32)`、`z mod 96 ∈ {2,34}`、`2·R·S = z`、`min(R,S)⁴ ≥ 18z+13`。 | 碰撞的 mod-48/96 界 | 需注意 | [已核实] 前提等价于猜想为假;非空性未决。与 `notes/attack-number-theory.md` §3.1 的"仓库 mod-48/96 界"逐项一致。常数 27/82、72/73、63/58、18/13 无文献出处(上游 AI 仓库;notes 标"AI 生成待核")。[待验证] 独立数学复核不在本任务范围。 |
| `MarkovUnicity.theorem1_odd_unitary_bound` / `theorem1_even_unitary_bound` | `@MarkovUnicity.theorem1_odd_unitary_bound : ∀ {x₁ y₁ x₂ y₂ z : ℕ}, MarkovUnicity.IsMarkovTriple x₁ y₁ z → MarkovUnicity.IsMarkovTriple x₂ y₂ z → (x₁, y₁) ≠ (x₂, y₂) → z % 2 = 1 → ∃ R S, R * S = z ∧ R.Coprime S ∧ 1 < R ∧ 1 < S ∧ 27 * z + 82 ≤ min R S ^ 4`<br>`@MarkovUnicity.theorem1_even_unitary_bound : ∀ {x₁ y₁ x₂ y₂ z : ℕ}, MarkovUnicity.IsMarkovTriple x₁ y₁ z → MarkovUnicity.IsMarkovTriple x₂ y₂ z → (x₁, y₁) ≠ (x₂, y₂) → z % 2 = 0 → z % 32 = 2 ∧ (z % 96 = 2 ∨ z % 96 = 34) ∧ ∃ R S, 2 * (R * S) = z ∧ R.Coprime S ∧ 1 < R ∧ 1 < S ∧ 18 * z + 13 ≤ min R S ^ 4` | B13 的奇/偶两个单列版本(显式带奇偶前提)。 | 同 B13 | 需注意 | [已核实] 同 B13。 |
| `MarkovUnicity.MarkovUniqueUpTo` | `def MarkovUnicity.MarkovUniqueUpTo : ℕ → Prop := fun Zmax => ∀ z ≤ Zmax, MarkovUnicity.IsUniqueMarkov z` | 所有 `z ≤ Zmax` 处至多一个归一化三元组。 | "验证到 `Zmax`"的形式化 | 对齐 | [已核实] `MarkovUniqueUpTo 5` 已机检(`Sanity.markovUniqueUpTo_pos`),说明该前提类型可满足(小 `Zmax`)。 |
| `MarkovUnicity.MarkovUniqueUpTo10Pow300` | `def MarkovUnicity.MarkovUniqueUpTo10Pow300 : Prop := MarkovUnicity.MarkovUniqueUpTo (10 ^ 300)` | `z ≤ 10^300` 的每个 `z` 处至多一个归一化三元组。 | 外部计算证书(10^300 树枚举) | 需注意 | **[已核实] 是 `def`(命题),不是 `axiom`**;`#print axioms` 只报 `[propext]`,全仓库无 `axiom` 声明。**未在 Lean 内证明**:只作为 `corollary1_1_*` 的前提 `huniq` 出现。计算依据:`notes/computation.md`(`uniqueness.py`,86518 个三元组、重复 0,[已验证] 脚本,依赖 Markov 树定理)。 |
| `MarkovUnicity.cofactor_unicity_of_bound_odd` | `@MarkovUnicity.cofactor_unicity_of_bound_odd : ∀ {Zmax Cmax : ℕ}, MarkovUnicity.MarkovUniqueUpTo Zmax → Cmax ^ 4 < 27 * Zmax + 82 → ∀ {c p k : ℕ}, Nat.Prime p → 1 ≤ c → c ≤ Cmax → c * p ^ k % 2 = 1 → MarkovUnicity.IsUniqueMarkov (c * p ^ k)` | 若 `Zmax` 以下唯一,且 `Cmax⁴ < 27·Zmax + 82`,则每个**奇**的 `c·p^k`(`p` 素数,`1 ≤ c ≤ Cmax`,`k` 任意)处至多一个归一化三元组。 | Button 2001 余因子框架的可扩展形式 | 需注意 | [已核实] 非空见证:`Zmax=5, Cmax=1, c=1, p=5, k=1`(`Sanity`)。**与 `notes/attack-number-theory.md` N7 的写法不一致**:笔记(第 19、316、381–383 行)漏了奇性前提 `c * p ^ k % 2 = 1`(见 §6)。`k` 无下界(可取 0)。 |
| `MarkovUnicity.cofactor_unicity_of_bound_even` | `@MarkovUnicity.cofactor_unicity_of_bound_even : ∀ {Zmax Cmax : ℕ}, MarkovUnicity.MarkovUniqueUpTo Zmax → Cmax ^ 4 < 18 * Zmax + 13 → ∀ {c p k : ℕ}, Nat.Prime p → 1 ≤ c → c ≤ Cmax → MarkovUnicity.IsUniqueMarkov (2 * c * p ^ k)` | 若 `Zmax` 以下唯一,且 `Cmax⁴ < 18·Zmax + 13`,则每个 `2·c·p^k`(`p` 素数,`1 ≤ c ≤ Cmax`,`k` 任意)处至多一个归一化三元组。 | 偶数情形的余因子框架 | 对齐 | [已核实] 非空见证:`Zmax=5, Cmax=1, c=1, p=5, k=0`(`z=2`)。无奇偶前提(偶 `z` 本来就是 `2·c·p^k` 形;`c` 偶时 `4 ∣ z`,真空)。 |
| `MarkovUnicity.corollary1_1_odd` | `MarkovUnicity.corollary1_1_odd : MarkovUnicity.MarkovUniqueUpTo10Pow300 → ∀ {c p k : ℕ}, Nat.Prime p → p ≠ 2 → 1 ≤ k → 1 ≤ c → c ≤ 2 * 10 ^ 75 → c * p ^ k % 2 = 1 → MarkovUnicity.IsUniqueMarkov (c * p ^ k)` | **在"10^300 以下唯一"这一假设下**,每个奇数 `c·p^k`(`p` 奇素数,`k ≥ 1`,`1 ≤ c ≤ 2·10^75`)处至多一个归一化三元组。 | Button 2001 型余因子唯一性 | 需注意 | [已核实] **条件结果**:前提 `huniq` 未在 Lean 内证明(见 B15)。前提可满足性(除 `huniq` 外):`c=1,p=5,k=1`(`Sanity.corollary1_1_odd_nonvacuous`)。`p ≠ 2` 与 `1 ≤ k` 在证明里未使用(只为贴合文献形状),无害。Button 2001 是**无条件**定理且 `N ≤ 10^35`;本条是有条件、界更大的不同陈述,不能当作 Button 定理的形式化。 |
| `MarkovUnicity.corollary1_1_even` | `MarkovUnicity.corollary1_1_even : MarkovUnicity.MarkovUniqueUpTo10Pow300 → ∀ {c p k : ℕ}, Nat.Prime p → p ≠ 2 → 1 ≤ k → 1 ≤ c → c ≤ 2 * 10 ^ 75 → MarkovUnicity.IsUniqueMarkov (2 * c * p ^ k)` | **在"10^300 以下唯一"这一假设下**,每个 `2·c·p^k`(`p` 奇素数,`k ≥ 1`,`1 ≤ c ≤ 2·10^75`)处至多一个归一化三元组。 | 同上(偶数) | 需注意 | [已核实] 同上;非空见证 `c=1,p=17,k=1`(`z=34`)。 |
| `MarkovUnicity.Sanity.markov_collision_conditional_receipt` | `MarkovUnicity.Sanity.markov_collision_conditional_receipt : (∃ x₁ y₁ x₂ y₂ z, ∃ (_ : MarkovUnicity.IsMarkovTriple x₁ y₁ z) (_ : MarkovUnicity.IsMarkovTriple x₂ y₂ z) (_ : (x₁, y₁) ≠ (x₂, y₂)), True) ↔ ¬MarkovUnicity.FrobeniusMarkovUnicity` | "存在共享最大数的两个不同归一化三元组" ⟺ 猜想(升序形式)为假。 | 说明碰撞类定理的条件性 | 对齐 | [已核实] 双向机检。它是元陈述:不依赖任何碰撞实例。 |
| `MarkovUnicity.theorem2_1_companion_bounds` / `theorem2_2_companion_splits` / `theorem2_3_*`(附带审计,不在必查清单) | 见 `B_unicity_pp.out` 第 134–199 行 | `theorem2_1`:无条件恒等式 `(3z−2)(3m−2) = D²+4`、`(3z+2)(3m+2) = S²+4`(`m = 3xy−z`,`D = 3(y−x)`,`S = 3(x+y)`,`z ≥ 13`)。`theorem2_2`:碰撞 ⟹ `3z−2`、`3z+2` 的非平凡互素分解。`theorem2_3_unicity_three_z_sub_two_eq_five_prime_pow`:**无条件** `IsUniqueMarkov z`,前提 `z ≥ 13`、`z` 奇、`IsNonFibNonPell z`、`3z−2 = 5·q^e`(`q` 奇素数,`e ≥ 1`);`…_add_two_…` 把 `3z−2` 换成 `3z+2`、`z ≥ 459`。 | 上游"companion paper" Theorem 2 | 需注意 | [已核实] `theorem2_2` 的前提同样等价于猜想为假。`theorem2_3_*` 与 Zhang 2007(`3c±2 ∈ {p^k,4p^k,8p^k}`)、Chen–Chen 2013(`3c±2 = k·p^ℓ`,`k ≤ 10^10`)是**不同的更特殊**的陈述,不能混称。`IsNonFibNonPell z := (∀k, k²+4 ≠ 5z²) ∧ (∀k, k²+1 ≠ 2z²)`。 |
| `MarkovUnicity.theorem3_*`(附带审计) | 见 `B_unicity_pp.out` 第 200–216 行 | 广义 Markov 方程 `x²+y²+z² = a·xyz + b`(ℤ)的 Chebyshev/抛物/双曲族。例:`theorem3_1_chebyshev_multiplicity`:`n ≥ 5` 时 `{(v_j, v_{n−j}, v_n) : 1 ≤ j ≤ (n−1)/2}` 恰有 `⌊(n−1)/2⌋` 个严格有序解,都满足 `IsStrictGenMarkov 1 4`。 | 上游 Theorem 3 | 需注意 | [已核实] **不是** Markov 方程(`a = 3, b = 0`),而是别的系数下"唯一性失败"的族;与本猜想无直接关系,不应被当作猜想的证据或反例。 |

### C. 桥接

| 声明全名 | Lean 类型(原样) | 数学陈述(带全部前提) | 预期含义 | 判定 | 备注 |
| --- | --- | --- | --- | --- | --- |
| `MarkovUnicity.frobeniusMarkovUnicity_iff` | `MarkovUnicity.frobeniusMarkovUnicity_iff : MarkovUnicity.FrobeniusMarkovUnicity ↔ MarkovUniqueness.MarkovUniquenessConjecture` | 上游升序猜想 ⟺ 本仓库降序规范陈述。 | 双向、排序方向对齐 | 对齐 | [已核实] 双向(单个 `↔`)。排序方向:上游 `0 < x ≤ y ≤ z`(最大数在第三位)对应本仓库 `c ≤ b ≤ a`(最大数在第一位),`(x,y,z) ↔ (c,b,a)`。`#print axioms`:[propext]。 |
| `PaperLib.NumberTheory.Markoff.markovUniquenessConjecture_iff_markovUniqueness` | `PaperLib.NumberTheory.Markoff.markovUniquenessConjecture_iff_markovUniqueness : Markoff.MarkovUniquenessConjecture ↔ MarkovUniqueness.MarkovUniquenessConjecture` | formal-papers 的 ℤ 猜想 ⟺ 本仓库 ℕ 规范陈述。 | 双向、排序方向对齐 | 对齐 | [已核实] 双向。排序方向:formal-papers 有序形式 `0 < a₁ ≤ b₁ ≤ c`(`c` 最大)对应本仓库最大数 `a ↔ c`、中数 `b ↔ bᵢ`、小数 `c ↔ aᵢ`。`#print axioms`:[propext, Classical.choice, Quot.sound]。 |
| `ClusterAlgebras.isMarkovTriple_fin_iff` | `ClusterAlgebras.isMarkovTriple_fin_iff : ∀ (a b c : ℕ), ClusterAlgebras.IsMarkovTriple ![a, b, c] ↔ 0 < a ∧ 0 < b ∧ 0 < c ∧ MarkovUniqueness.IsMarkovTriple a b c` | `Fin 3 → ℕ` 上的三元组 `![a,b,c]` 是上游 Markov 三元组 ⟺ `a,b,c` 都为正且满足本仓库方程。 | 谓词对齐 | 对齐 | [已核实] 两侧都**没有排序条件**;这是谓词对齐,不是猜想陈述的对齐(ClusterAlgebras 库不含猜想陈述)。 |

### D. PaperLib / TauCeti

| 声明全名 | Lean 类型(原样) | 数学陈述(带全部前提) | 预期含义 | 判定 | 备注 |
| --- | --- | --- | --- | --- | --- |
| `Markoff.MarkovUniquenessConjecture` | `@[reducible] def Markoff.MarkovUniquenessConjecture : Prop := PaperLib.NumberTheory.Markoff.MarkoffUniquenessConjecture`<br>`def PaperLib.NumberTheory.Markoff.MarkoffUniquenessConjecture : Prop := ∀ (q : ℤ), PaperLib.NumberTheory.Markoff.MarkoffUniquenessAt q`<br>`def PaperLib.NumberTheory.Markoff.MarkoffUniquenessAt : ℤ → Prop := fun q => ∀ ⦃x y : Fin 3 → ℤ⦄, x ∈ TauCeti.positiveMarkoffTriples → y ∈ TauCeti.positiveMarkoffTriples → (∀ (i : Fin 3), x i ≤ x 1) → (∀ (i : Fin 3), y i ≤ y 1) → x 1 = q → y 1 = q → x 0 = y 0 ∧ x 2 = y 2 ∨ x 0 = y 2 ∧ x 2 = y 0` | 对每个整数 `q`:任意两个正 Markoff 三元组 `x,y`(每个坐标都为正的 `ℤ` 解),若 `q` 是它们第 1 位的值且是各自的最大坐标,则 `{x₀,x₂} = {y₀,y₂}`。 | Frobenius 唯一性猜想(formal-papers 的规范陈述) | 对齐 | [已核实] `def : Prop`。`q` 放在**第 1 位(中间位置)**而不是第 2 位;结论是无序对相等;`q` 不是 Markov 数时真空(有定理 `isMarkovUniqueAt_of_not_isMarkovNumber` 明说)。与 A2 的等价由 C2 机检。 |
| `Markoff.isMarkovUniqueAt_iff_ordered` | `@Markoff.isMarkovUniqueAt_iff_ordered : ∀ {c : ℤ}, Markoff.IsMarkovUniqueAt c ↔ ∀ (a₁ b₁ a₂ b₂ : ℤ), 0 < a₁ → a₁ ≤ b₁ → b₁ ≤ c → a₁ ^ 2 + b₁ ^ 2 + c ^ 2 = 3 * a₁ * b₁ * c → 0 < a₂ → a₂ ≤ b₂ → b₂ ≤ c → a₂ ^ 2 + b₂ ^ 2 + c ^ 2 = 3 * a₂ * b₂ * c → a₁ = a₂ ∧ b₁ = b₂` | `IsMarkovUniqueAt c` ⟺ 有序 `ℤ` 解 `0 < a ≤ b ≤ c` 至多一组。 | 无序(置换)形式与有序形式等价 | 对齐 | [已核实] 双向。正性只写 `0 < aᵢ`(`bᵢ`、`c` 的正性由 `aᵢ ≤ bᵢ ≤ c` 推出)。 |
| `Markoff.isMarkovUniqueAt_of_le_five` | `@Markoff.isMarkovUniqueAt_of_le_five : ∀ {c : ℤ}, c ≤ 5 → Markoff.IsMarkovUniqueAt c` | 每个整数 `c ≤ 5` 处唯一性成立。 | 小 `c` 的基例 | 需注意 | [已核实] `c ≤ 0` 与 `c = 3,4` 不是 Markov 数,**真空**;非空内容是 `c ∈ {1,2,5}`。另有单点定理 `markoffUniquenessAt_one/two/five/thirteen/twenty_nine`(机检)。 |
| `TauCeti.markoffGraph_connected` | `TauCeti.markoffGraph_connected : TauCeti.markoffGraph.Connected` | `markoffGraph` 连通;`markoffGraph : SimpleGraph ↑positiveMarkoffTriples`,顶点是**有序**正 Markoff 三元组(`Fin 3 → ℤ` 的子类型),`x ~ y` 当且仅当 `x ≠ y` 且 `∃ i, markoffVieta i x = y`。 | Markov 树连通 | 对齐 | [已核实] 顶点非空:`(1,1,1) ∈ positiveMarkoffTriples`。 |
| `TauCeti.markoffGraph_isTree` | `TauCeti.markoffGraph_isTree : TauCeti.markoffGraph.IsTree` | 上述图是树(连通 + 无环)。 | Markov 树定理 | 对齐 | [已核实] 顶点是**有序**三元组(置换是不同顶点),故每个顶点度为 3(`markoffGraph_degree`,含 `(1,1,1)`):1 个父 + 2 个子。与 Baragar 1996 §0 的"有序正整数解构成以 `(1,1,1)` 为根的树"一致(`literature/classical.md` §6,[已核实-原文])。**注意**:树结构本身不推出唯一性猜想(不同结点可以有相同的最大数)。 |

### E. ClusterAlgebras(移植自 AxiomMath/ClusterAlgebras)

| 声明全名 | Lean 类型(原样) | 数学陈述(带全部前提) | 预期含义 | 判定 | 备注 |
| --- | --- | --- | --- | --- | --- |
| `ClusterAlgebras.IsMarkovTriple` | `structure ClusterAlgebras.IsMarkovTriple (a : Fin 3 → ℕ) : Prop`<br>`fields: pos : ∀ (i : Fin 3), 0 < a i`<br>`eq : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 3 * a 0 * a 1 * a 2` | `Fin 3 → ℕ` 的三元组,三个坐标都为正且满足 Markov 方程(无排序)。 | 上游 Markov 三元组 | 对齐 | [已核实] 与本仓库 ℕ³ 谓词的对应见 C3。 |
| `ClusterAlgebras.markovMove` | `def ClusterAlgebras.markovMove : (Fin 3 → ℚ) → Fin 3 → (Fin 3 → ℚ) := fun a k => Function.update a k ((a (k + 1) ^ 2 + a (k + 2) ^ 2) / a k)` | `ν_k(a)`:把第 `k` 位换成 `(a_{k+1}² + a_{k+2}²)/a_k`,其余不变(`ℚ` 上;下标模 3)。 | Markov 变换 / Vieta 变换 | 对齐 | [已核实] 定义在 `ℚ` 上,除以零时按 Lean 约定得 0;在解上等于 `3·a_{k+1}·a_{k+2} − a_k`。 |
| `ClusterAlgebras.markovMoveSeq` | `def ClusterAlgebras.markovMoveSeq : (Fin 3 → ℚ) → List (Fin 3) → (Fin 3 → ℚ) := fun a s => List.foldl ClusterAlgebras.markovMove a s` | 沿列表 `s = [k₁,…,k_d]` 依次作用:`ν_{k_d}(…ν_{k₁}(a))`。 | 变换序列 | 对齐 | [已核实] `foldl`,顺序与文档字符串一致。 |
| `ClusterAlgebras.IsMarkovTriple.exists_markovMoveSeq_eq` | `@ClusterAlgebras.IsMarkovTriple.exists_markovMoveSeq_eq : ∀ {a : Fin 3 → ℕ}, ClusterAlgebras.IsMarkovTriple a → ∃ s, ClusterAlgebras.markovMoveSeq 1 s = fun i => ↑(a i)` | 每个正整数解 `a` 都由 `(1,1,1)` 经有限次 Markov 变换得到(等式在 `Fin 3 → ℚ` 中)。 | Markov 定理 | 对齐 | [已核实] `1 : Fin 3 → ℚ` 是常值 1,即 `(1,1,1)`。与 TauCeti 的 `exists_foldr_markoffVieta_eq` 是同一数学事实的两种形式(后者用 `List.foldr`;其文档字符串把作用顺序写反了,属文字瑕疵)。 |
| `ClusterAlgebras.IsMarkovTriple.markovMove_apply_self_lt` | `@ClusterAlgebras.IsMarkovTriple.markovMove_apply_self_lt : ∀ {a : Fin 3 → ℕ}, ClusterAlgebras.IsMarkovTriple a → a ≠ 1 → ∀ {k : Fin 3}, (∀ (i : Fin 3), a i ≤ a k) → ClusterAlgebras.markovMove (fun i => ↑(a i)) k k < ↑(a k)` | 若 `a ≠ (1,1,1)` 且 `a_k` 是最大坐标,则 `(a_{k+1}²+a_{k+2}²)/a_k < a_k`(在 `ℚ` 中)。 | 下降 | 对齐 | [已核实] `a ≠ 1` 只排除 `(1,1,1)`;`(1,1,2)` 满足结论(`(1+1)/2 = 1 < 2`)。 |
| `ClusterAlgebras.IsMarkovTriple.markovMove`(附带) | `@ClusterAlgebras.IsMarkovTriple.markovMove : ∀ {a : Fin 3 → ℕ}, ClusterAlgebras.IsMarkovTriple a → ∀ (k : Fin 3), ∃ b, ClusterAlgebras.IsMarkovTriple b ∧ ClusterAlgebras.markovMove (fun i => ↑(a i)) k = fun i => ↑(b i)` | Vieta 跳跃:变换结果仍是正整数解。 | Vieta 变换封闭性 | 对齐 | [已核实] |

## 3. 隐藏假设检查(`variable` / `instance` / `section` / 自定义属性)

- `MarkovUniqueness/*.lean`、`MarkovUnicity/*.lean`、`PaperLib/*.lean`:除 `namespace` / `open` 外没有 `variable`、`instance`、`section`。`#check @<全名>` 打印的类型里没有任何未写进声明的额外参数。[已核实]
- `ClusterAlgebras/NumberTheory/MarkovTriples.lean`:`namespace IsMarkovTriple` 内的 `variable {a : Fin 3 → ℕ}` 只是隐式参数,出现在 `#check @` 的花括号里。[已核实]
- `TauCeti/NumberTheory/Markoff/Basic.lean`:`variable {R S : Type*} [CommRing R] [CommRing S]`;两个 `instance … DecidablePred` 只服务证明。`markoffGraph` 及其定理固定在 `ℤ` 上,`markoffGraph_isTree` / `markoffGraph_connected` 的类型没有任何参数。[已核实]
- `TauCeti/.../Tree.lean`:`variable {x : Fin 3 → ℤ} {i j : Fin 3}` 与 `noncomputable instance : markoffGraph.LocallyFinite`(只被 `markoffGraph_degree` 用到);`Descent.lean`:`section Inequality` 内的 `variable {a b c : ℤ}`。[已核实]
- `ClusterAlgebras/Attr.lean`:`initialize Lean.registerBuiltinAttribute { name := cluster_algebras, add := fun _ _ _ => pure () }` —— 只注册一个标签属性,不向内核环境添加任何声明;`#print axioms` 未出现任何非标准公理。[已核实]

## 4. 非空性检查(前提可满足,无"真空真")

| 陈述 | 见证 | 等级 |
| --- | --- | --- |
| `MarkovUniquenessConjecture` | `(1,1,1)` 取两次(平局) | [已核实] `E_nonvacuity.lean` |
| `MarkovUniquenessUnordered` | `(5,1,2)` 与 `(5,2,1)`(两个不同三元组) | [已核实] 同上 |
| `IsMarkovTriple 0 b c → b = 0 ∧ c = 0` | 证明本身说明正性前提必要 | [已核实] 同上 |
| `DeepMindUnicity` 的主体 | `IsSortedMarkovTriple 1 1 1`、`1 1 2`、`2 5 29`;`IsMarkovNumber 1,2,5`;`c = 1` 处 `∃!` 成立 | [已核实] 同上 |
| `markov_pairwise_coprime`、`markov_even_mod_32`、`markov_triple_unique_of_charRoot`、`markov_unique_prime_pow`、`markov_unique_two_mul_prime_pow`、`cofactor_unicity_of_bound_odd/even`、`corollary1_1_odd/even`(除 `huniq` 外) | `MarkovUnicity.Sanity` 的 `*_nonvacuous` 定理(机检) | [已核实] `C_sanity_pp.out` |
| `MarkovUniqueUpTo Zmax` 的前提类型 | `MarkovUniqueUpTo 5` 已证 | [已核实] `Sanity.markovUniqueUpTo_pos` |
| `MarkovUniqueUpTo10Pow300` 本身 | **未在 Lean 内证明**;依据是 `scripts/compute/uniqueness.py` 的 10^300 枚举(86518 个三元组、0 重复) | 计算 [已验证];Lean 内 [未证] |
| `markov_collision_unitary_split`、`markov_collision_vieta_quadratic`、`theorem1_*`、`theorem2_2_companion_splits` | 见证存在 ⟺ 猜想为假 | 未决(等价于猜想) |
| `TauCeti.markoffGraph_*` | `(1,1,1) ∈ positiveMarkoffTriples` | [已核实] `one_mem_positiveMarkoffTriples` |
| `Markoff.isMarkovUniqueAt_of_le_five` | `c = 1,2,5` | [已核实] `markoffUniquenessAt_one/two/five` |

注:`B_unicity_pp.lean` 退出码为 1,唯一原因是它 `import MarkovUnicity`(根模块**不** import `MarkovUnicity.Sanity`,见 `lean/MarkovUnicity.lean` 第 6–10 行),所以其中 7 条 `MarkovUnicity.Sanity.*` 的 `#check` 报 `unknownIdentifier`;这 7 条已在 `C_sanity_pp.lean`(退出码 0)里打印。这是脚本写法问题,不是仓库问题。

## 5. 边界情形

- **平局**:`(1,1,1)`、`(1,1,2)` 在所有被审陈述里都由弱不等号涵盖。排序形式下 `a = 1` 的解只有 `(1,1,1)`、`a = 2` 的解只有 `(2,1,1)`(`E_nonvacuity.lean`);上游 `markov_strict_of_ge_five` 给出 `z ≥ 5` 时 `1 ≤ x < y < z` 严格。[已核实]
- **`p = 2`、`k = 0`**(`markov_unique_prime_pow` / `markov_unique_two_mul_prime_pow` 无 `p ≠ 2`、无 `1 ≤ k` 前提):
  - `2^0 = 1`:非空真(`(1,1,1)`);`2^1 = 2`:非空真(`(1,1,2)`);`2^k (k ≥ 2)`:`4 ∣ 2^k`,不是 Markov 数,**真空**。
  - `2·2^0 = 2`:非空真;`2·2^k (k ≥ 1)`:`4 ∣ 2·2^k`,**真空**。
  - `p^0 = 1`、`2·p^0 = 2`(`p` 任意素数):非空真。
  - 以上六个边界实例已在 `C_sanity.lean` 里用 `markov_unique_prime_pow` / `markov_unique_two_mul_prime_pow` 直接实例化通过。[已核实]
  - `corollary1_1_odd/even` 显式要求 `p ≠ 2`、`1 ≤ k`(`p = 2`、`k = 0` 不在其范围;`p = 2` 情形由 `markov_unique_two_mul_prime_pow` 覆盖,`k = 0` 情形部分由素数幂定理覆盖)。
- **`oddPart2` 对偶 `z`**:被审定理中 `z` 都是某三元组的最大数,`oddPart2 z` 是其完整奇数部分(`z` 奇时 `= z`,偶时 `= z/2`);`oddPart2 2 = 1`、`oddPart2 34 = 17`、`oddPart2 5 = 5`。[已核实]
- **`z ≤ 2` 时 `IsCharRoot` 为空**;所有用到它的定理都带 `5 ≤ z` 或来自 `markov_collision_unitary_split`(其结论含 `5 ≤ z`)。[已核实]
- **`ℕ` 减法**:`3 * x * y - z`、`3 * b * c - a`、`3 * z - 2`、`3 * (y - x)` 都是 `ℕ` 减法;出现处都有相应的正性/大小断言(`z < 3xy`;`z ≥ 13`),无截断导致的弱化。[已核实]

## 6. 依赖闭包

- `#print axioms`(本次实跑,`/tmp/markov-lean-audit/D_axioms.out`,53 条):全部被审声明只依赖 `propext` / `Classical.choice` / `Quot.sound`;`MarkovUnicity.oddPart2` 不依赖任何公理。**没有 `sorryAx`,没有自定义公理。** [已核实]
- 仓库已有的证据:`evidence/axioms-2026-12-24.txt`、`axioms-markovunicity-2026-12-24.txt`(65 个主定理 + 上游 `Verify.lean` 167 个公开声明)、`axioms-clusteralgebras-2026-12-24.txt`、`axioms-paperlib-2026-12-24.txt`、`axioms-tau-2026-12-24.txt`。
- 禁止记号扫描:`grep -rn --include='*.lean' -E '\b(sorry\b|\baxiom\b|\badmit\b|\bnative_decide\b|\bunsafe\b|\bimplemented_by\b|\bextern\b|\bpartial\b' lean/` 只有 1 处命中,在 `lean/MarkovUniqueness/Collision.lean:26` 的**注释**里("全部定理无 `sorry`、无自定义公理、不用 `native_decide`");该文件是并行 agent(`lean-new`,task-16)正在写的,不在本审计范围。代码中 `sorry` / `axiom` / `admit` / `native_decide` 命中数为 0。[已核实]
- `decide` 被使用(内核约简,不引入信任);`native_decide` 未被使用。[已核实]

## 7. 记号/定义与文献的一致性

| Lean 陈述 | 文献陈述 | 一致性 |
| --- | --- | --- |
| `MarkovUniquenessConjecture` | Baragar 1996 p. 3:"if `(x₁,y₁,m)` and `(x₂,y₂,m)` are both integral solutions … and `0<x₁<y₁<m`, then `x₁=x₂` and `y₁=y₂`";Zhang 2007 §1.7:"Suppose `(x,y,z)` and `(x̃,ỹ,z)` are Markoff triples with `x≤y≤z` and `x̃≤ỹ≤z`. Then `x=x̃` and `y=ỹ`" | 与 Zhang 的弱不等式版本一致;比 Baragar 的严格不等式版本**更一般**(多含 `(1,1,1)`、`(1,1,2)` 两个平局情形)。[已核实-原文,经 `literature/classical.md` §2.2] |
| `markov_even_mod_32` | Zhang 2007(Acta Arith. 128):偶 Markov 数 `≡ 2 (mod 32)` | 一致。[已核实-原文,经 `literature/classical.md`] |
| `markov_unique_prime_pow` / `markov_unique_two_mul_prime_pow` | Zhang 2007 Thm 1 / Aigner Cor. 3.20:最大元为素数幂或两倍素数幂 ⇒ 唯一 | 一致,Lean 版更宽(含 `p = 2`、`k = 0`)。[已核实-原文,经 `literature/classical.md` §3] |
| `markov_pairwise_coprime`、`markov_vieta_descend` | Zhang 2007 §1.3–1.4 | 一致。[已核实-原文] |
| `corollary1_1_odd/even` | Button 2001:奇 Markov 数 `m = N p^k`,`k ≥ 1`,`N ≤ 10^35` ⇒ 唯一(**无条件**) | **不是同一条定理**:Lean 版以 `MarkovUniqueUpTo10Pow300` 为前提(条件),`N ≤ 2·10^75`。Button 原文未读(经 Bugeaud 2014 书评转述)。[需注意] |
| `theorem1_unitary_collision_bounds` 的常数 27/82、72/73、63/58、18/13 | 无文献出处 | [待验证] 上游 AI 生成;是否正确不在本审计范围(内核已检证明)。 |
| `markov_collision_unitary_split` | Baragar 1996 Thm 1.1/Cor 1.2 用理想论重述(范数 `−m²`);Button 2001"碰撞 ⟹ 奇数部分至少两个不同素因子" | 定性一致,精确形式不同。[待验证] |
| `TauCeti.markoffGraph_isTree` | Baragar 1996 §0:有序正整数解构成以 `(1,1,1)` 为根的树 | 一致(顶点为有序三元组)。[已核实-原文] |
| `IsSortedMarkovTriple` / `IsMarkovNumber` / `DeepMindUnicity` | google-deepmind/formal-conjectures `MarkovNumbers.lean` | 逐字一致(2026-12-24 抓取 raw 文件核对)。[已核实-原文] |

## 8. 发现(按严重程度)

1. **[需注意 | 中] `corollary1_1_odd/even` 是条件结果,不是 Button 2001 的形式化。** 前提 `MarkovUniqueUpTo10Pow300` 是 `def`(非公理),但未在 Lean 内证明;`evidence/` 与 `notes/computation.md` 里的 10^300 枚举是脚本验证。任何对外表述都必须写"在 10^300 以下唯一性成立的假设下"。
2. **[需注意 | 中] 碰撞类定理的前提等价于"猜想为假"。** `markov_collision_unitary_split`、`markov_collision_vieta_quadratic`、`theorem1_odd/even_unitary_bound`、`theorem1_unitary_collision_bounds`、`theorem2_2_companion_splits` 都以"两个不同归一化三元组共享最大数"为前提;`Sanity.markov_collision_conditional_receipt` 机检了"该前提可满足 ⟺ 猜想为假"。它们是反例的必要条件,猜想为真时真空。
3. **[有出入 | 低] 笔记与 Lean 不一致(非 Lean 陈述问题):** `notes/attack-number-theory.md` N7(第 19、316、381–383 行)漏了 `cofactor_unicity_of_bound_odd` 的奇性前提 `(c * p ^ k) % 2 = 1`。偶数 `z` 需用 `cofactor_unicity_of_bound_even`(更强的 `Cmax⁴ < 18·Zmax + 13`)。已通知 lead(task-17 正在复核该笔记)。
4. **[需注意 | 低] 素数幂定理的范围宽于文献**(`p = 2`、`k = 0`):多出的情形非空真或真空,不影响结论,但引用文献时应说明。
5. **[需注意 | 低] 三个同名 `IsMarkovNumber` 含义不同**(最小位 / 最大位 / 任一坐标);`oddPart2` 对非 Markov 数不是奇数部分。
6. **[需注意 | 低] `RelatedStatements.lean` 头部称与 DeepMind 形式的等价"需要 B2/B3,未证"。** 移植 PaperLib/TauCeti 后,B3 的 ingredients 已在仓库内(`Markoff.IsMarkovNumber.exists_positiveMarkoffTriple_forall_le`),但形式化的 `DeepMindUnicity ↔ MarkovUniquenessConjecture` 仍不存在。该文件没有声称等价,措辞保守,不算出入;如需对外给出"与 DeepMind 陈述等价"的结论,还缺这一座桥。
7. **[需注意 | 低] 文档字符串瑕疵**:`TauCeti.exists_foldr_markoffVieta_eq` 的说明把 `List.foldr` 的作用顺序写反(数学内容不变);`Sanity.lean` 头部提到的 `Challenge.lean`、`m1_verify.py` 是上游文件名,本仓库没有。
8. **[已核实] 未发现**:隐藏假设、空域导致的真空规范陈述、与预期不符的 Lean 陈述、非标准公理、代码中的 `sorry`/`axiom`/`native_decide`。
