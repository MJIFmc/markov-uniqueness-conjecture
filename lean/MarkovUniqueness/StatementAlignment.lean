import MarkovUniqueness.Conjecture

/-!
# 对一个**错误陈述**的反驳

`LiteralOrderedStatement` 是最初照用户原话写下的"有序对"版本:不要求 `b ≤ c`,
结论是 `b = b' ∧ c = c'`。它是假命题,反例是 `(5, 1, 2)` 与 `(5, 2, 1)`:
两者都是正整数解,最大数都是 5,只差后两个数互换。

**这是对错误陈述的反驳,不是对猜想的反驳。** 规范陈述是 `Conjecture.lean` 里的
`MarkovUniquenessConjecture`(两个三元组都按 `c ≤ b ≤ a` 排序),它没有被本文件触及。
-/

namespace MarkovUniqueness

/-- 字面有序对版本(已废止的陈述):同一最大数 a 只属于一个正整数解,按有序对 (b, c) 计,
不要求 b、c 之间的大小关系。假命题,见 `not_literal_ordered_statement`。 -/
def LiteralOrderedStatement : Prop :=
  ∀ (a b c b' c' : ℕ), 0 < a → 0 < b → 0 < c → 0 < b' → 0 < c' →
    IsMarkovTriple a b c → IsMarkovTriple a b' c' →
    (b ≤ a ∧ c ≤ a) → (b' ≤ a ∧ c' ≤ a) → b = b' ∧ c = c'

/-- 字面有序对版本为假:取 (a, b, c) = (5, 1, 2)、(a, b', c') = (5, 2, 1),
全部前提由 `decide` 核验,而结论要求 `1 = 2`。 -/
theorem not_literal_ordered_statement : ¬ LiteralOrderedStatement := by
  intro h
  have h' : ∀ (a b c b' c' : ℕ), 0 < a → 0 < b → 0 < c → 0 < b' → 0 < c' →
      IsMarkovTriple a b c → IsMarkovTriple a b' c' →
      (b ≤ a ∧ c ≤ a) → (b' ≤ a ∧ c' ≤ a) → b = b' ∧ c = c' := h
  have key := h' 5 1 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (show 5 ^ 2 + 1 ^ 2 + 2 ^ 2 = 3 * 5 * 1 * 2 by decide)
    (show 5 ^ 2 + 2 ^ 2 + 1 ^ 2 = 3 * 5 * 2 * 1 by decide)
    (by decide) (by decide)
  exact absurd key.1 (by decide)

end MarkovUniqueness
