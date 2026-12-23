import Mathlib

/-!
# 马尔可夫唯一性猜想:陈述文件

本文件放**陈述**,以及陈述之间的对齐定理(都已完整证明):没有任何未证占位符、没有自定义公理、
没有依赖编译器信任的判定。规范陈述以本文件为准;`GOAL.md` 里的定理形式是它的展开,
见下面的对齐引理。

注意:`MarkovUniquenessConjecture` 的两个三元组都按 `c ≤ b ≤ a` 排序。
最初照用户原话写下的"有序对、不要求 `b ≤ c`"的版本是假命题(反例 `(5,1,2)` 与 `(5,2,1)`),
其反驳在 `StatementAlignment.lean`。
-/

namespace MarkovUniqueness

/-- x^2+y^2+z^2 = 3xyz over ℕ. -/
def IsMarkovTriple (a b c : ℕ) : Prop := a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c

/-- 马尔可夫唯一性猜想(排序形式):同一最大数 a 只属于一个正整数解。
两个三元组都按 c ≤ b ≤ a 排序,于是有序对 (b, c) 唯一。 -/
def MarkovUniquenessConjecture : Prop :=
  ∀ (a b c b' c' : ℕ), 0 < a → 0 < b → 0 < c → 0 < b' → 0 < c' →
    IsMarkovTriple a b c → IsMarkovTriple a b' c' →
    (c ≤ b ∧ b ≤ a) → (c' ≤ b' ∧ b' ≤ a) → b = b' ∧ c = c'

/-- 无序形式:只要求 a 是最大数,不要求 b、c 之间的大小关系;结论是 {b, c} = {b', c'}。
与排序形式等价,见 `markov_uniqueness_unordered_iff`。 -/
def MarkovUniquenessUnordered : Prop :=
  ∀ (a b c b' c' : ℕ), 0 < a → 0 < b → 0 < c → 0 < b' → 0 < c' →
    IsMarkovTriple a b c → IsMarkovTriple a b' c' →
    (b ≤ a ∧ c ≤ a) → (b' ≤ a ∧ c' ≤ a) → (b = b' ∧ c = c') ∨ (b = c' ∧ c = b')

/-- 方程关于后两个变量对称。 -/
theorem isMarkovTriple_swap (a b c : ℕ) : IsMarkovTriple a b c ↔ IsMarkovTriple a c b := by
  unfold IsMarkovTriple
  rw [mul_right_comm (3 * a) b c, add_right_comm (a ^ 2) (b ^ 2) (c ^ 2)]

/-- 陈述对齐(定义展开):`MarkovUniquenessConjecture` 与逐字写出的
`a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c` 形式是同一个命题。
这是对定义的展开,不是对猜想的任何证明。 -/
theorem markov_uniqueness_iff :
    MarkovUniquenessConjecture ↔
      ∀ (a b c b' c' : ℕ), 0 < a → 0 < b → 0 < c → 0 < b' → 0 < c' →
        a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c →
        a ^ 2 + b' ^ 2 + c' ^ 2 = 3 * a * b' * c' →
        (c ≤ b ∧ b ≤ a) → (c' ≤ b' ∧ b' ≤ a) → b = b' ∧ c = c' :=
  Iff.rfl

/-- 陈述对齐(定理形式):若猜想成立,则逐字形式 `markov_uniqueness` 成立。
本引理以猜想本身 `h` 为前提,只说明两种写法对齐,**不是**对猜想的证明。 -/
theorem markov_uniqueness_of_conjecture (h : MarkovUniquenessConjecture)
    (a b c b' c' : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hb' : 0 < b') (hc' : 0 < c')
    (h1 : a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c)
    (h2 : a ^ 2 + b' ^ 2 + c' ^ 2 = 3 * a * b' * c')
    (hmax1 : c ≤ b ∧ b ≤ a) (hmax2 : c' ≤ b' ∧ b' ≤ a) :
    b = b' ∧ c = c' :=
  h a b c b' c' ha hb hc hb' hc' h1 h2 hmax1 hmax2

/-- 排序形式与无序形式等价:把每个三元组的后两个数按大小排好序再应用排序形式,
就得到无序形式;反过来,无序形式作用在两个已排序的三元组上,第二种情形
(交叉相等)与排序条件一起迫使四个数全部相等。 -/
theorem markov_uniqueness_unordered_iff :
    MarkovUniquenessConjecture ↔ MarkovUniquenessUnordered := by
  constructor
  · intro h a b c b' c' ha hb hc hb' hc' h1 h2 hmax1 hmax2
    rcases le_total b c with hbc | hcb <;> rcases le_total b' c' with hb'c' | hc'b'
    · -- b ≤ c, b' ≤ c':两个三元组都要把后两个数互换,(a, c, b) 与 (a, c', b') 才排好
      have h1' := h a c b c' b' ha hc hb hc' hb' ((isMarkovTriple_swap a b c).mp h1)
        ((isMarkovTriple_swap a b' c').mp h2) ⟨hbc, hmax1.2⟩ ⟨hb'c', hmax2.2⟩
      exact Or.inl ⟨h1'.2, h1'.1⟩
    · -- b ≤ c, c' ≤ b':只互换第一个,(a, c, b) 排好,(a, b', c') 已排好
      have h2' := h a c b b' c' ha hc hb hb' hc' ((isMarkovTriple_swap a b c).mp h1) h2
        ⟨hbc, hmax1.2⟩ ⟨hc'b', hmax2.1⟩
      exact Or.inr ⟨h2'.2, h2'.1⟩
    · -- c ≤ b, b' ≤ c':(a, b, c) 已排好,只互换第二个
      exact Or.inr (h a b c c' b' ha hb hc hc' hb' h1 ((isMarkovTriple_swap a b' c').mp h2)
        ⟨hcb, hmax1.1⟩ ⟨hb'c', hmax2.2⟩)
    · -- c ≤ b, c' ≤ b':两个都已按 c ≤ b ≤ a 排好
      exact Or.inl (h a b c b' c' ha hb hc hb' hc' h1 h2 ⟨hcb, hmax1.1⟩ ⟨hc'b', hmax2.1⟩)
  · intro h a b c b' c' ha hb hc hb' hc' h1 h2 hs1 hs2
    rcases h a b c b' c' ha hb hc hb' hc' h1 h2 ⟨hs1.2, le_trans hs1.1 hs1.2⟩
      ⟨hs2.2, le_trans hs2.1 hs2.2⟩ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · -- b = c' 且 c = b',又有 c ≤ b、c' ≤ b',于是 b = c = b' = c'
      exact ⟨le_antisymm hs2.1 hs1.1, le_antisymm hs1.1 hs2.1⟩

end MarkovUniqueness
