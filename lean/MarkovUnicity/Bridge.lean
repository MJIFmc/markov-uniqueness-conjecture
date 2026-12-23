/-
[桥接文件 / Bridge]
把上游 mathdiscoveries/markov-unicity(Apache-2.0,上游自述"AI 生成、未经人类审稿")的
`MarkovUnicity.FrobeniusMarkovUnicity` 与本仓库的规范陈述
`MarkovUniqueness.MarkovUniquenessConjecture` 证明为逻辑等价。

上游的 `MarkovUnicity.IsMarkovTriple x y z` 是升序(0 < x ≤ y ≤ z,最大数在第三位);
本仓库的 `MarkovUniqueness.IsMarkovTriple a b c` 只写方程,排序条件 c ≤ b ≤ a 单独给出
(最大数在第一位)。对应关系:(x, y, z) ↔ (c, b, a)。

本文件由移植 agent 于 2026-12-24 在本机(Lean v4.36.0 + mathlib fc4f59e)编写并核验;
它不依赖上游任何未证命题,只用到两边各自的定义。
-/
import MarkovUnicity.Basic
import MarkovUniqueness.Conjecture

namespace MarkovUnicity

/-- 升序三元组 `(c, b, a)` 给出本仓库降序写法下的方程。 -/
theorem isMarkovTriple_ours_of_upstream {x y z : ℕ} (h : MarkovUnicity.IsMarkovTriple x y z) :
    MarkovUniqueness.IsMarkovTriple z y x := by
  rcases h with ⟨_, _, _, heq⟩
  unfold MarkovUniqueness.IsMarkovTriple
  calc z ^ 2 + y ^ 2 + x ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by ring
    _ = 3 * x * y * z := heq
    _ = 3 * z * y * x := by ring

/-- 反向:本仓库的方程给出升序写法下的方程。 -/
theorem isMarkovTriple_upstream_eq_of_ours {a b c : ℕ}
    (h : MarkovUniqueness.IsMarkovTriple a b c) :
    c ^ 2 + b ^ 2 + a ^ 2 = 3 * c * b * a := by
  unfold MarkovUniqueness.IsMarkovTriple at h
  calc c ^ 2 + b ^ 2 + a ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by ring
    _ = 3 * a * b * c := h
    _ = 3 * c * b * a := by ring

/-- **陈述等价**:上游的 `FrobeniusMarkovUnicity` ⟺ 本仓库规范陈述
`MarkovUniquenessConjecture`(两个三元组都按 c ≤ b ≤ a 排序)。 -/
theorem frobeniusMarkovUnicity_iff :
    MarkovUnicity.FrobeniusMarkovUnicity ↔ MarkovUniqueness.MarkovUniquenessConjecture := by
  constructor
  · intro h a b c b' c' _ _ hc _ hc' h1 h2 ⟨hcb, hba⟩ ⟨hc'b', hb'a⟩
    have hu₁ : MarkovUnicity.IsMarkovTriple c b a := ⟨hc, hcb, hba, isMarkovTriple_upstream_eq_of_ours h1⟩
    have hu₂ : MarkovUnicity.IsMarkovTriple c' b' a :=
      ⟨hc', hc'b', hb'a, isMarkovTriple_upstream_eq_of_ours h2⟩
    have hxy := h a c b c' b' hu₁ hu₂
    exact ⟨hxy.2, hxy.1⟩
  · intro h z x₁ y₁ x₂ y₂ hu₁ hu₂
    have ⟨hx₁, hx₁y₁, hy₁z, _⟩ := hu₁
    have ⟨hx₂, hx₂y₂, hy₂z, _⟩ := hu₂
    have hz : 0 < z := lt_of_lt_of_le hx₁ (le_trans hx₁y₁ hy₁z)
    have hy₁ : 0 < y₁ := lt_of_lt_of_le hx₁ hx₁y₁
    have hy₂ : 0 < y₂ := lt_of_lt_of_le hx₂ hx₂y₂
    have ho₁ : MarkovUniqueness.IsMarkovTriple z y₁ x₁ := isMarkovTriple_ours_of_upstream hu₁
    have ho₂ : MarkovUniqueness.IsMarkovTriple z y₂ x₂ := isMarkovTriple_ours_of_upstream hu₂
    have hxy := h z y₁ x₁ y₂ x₂ hz hy₁ hx₁ hy₂ hx₂ ho₁ ho₂
      ⟨hx₁y₁, hy₁z⟩ ⟨hx₂y₂, hy₂z⟩
    exact ⟨hxy.2, hxy.1⟩

end MarkovUnicity
