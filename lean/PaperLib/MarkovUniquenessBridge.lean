/-
桥接文件(本仓库新增,不是上游文件):

  `MarkovUniqueness.MarkovUniquenessConjecture`(本仓库规范陈述,ℕ,两个三元组都按 c ≤ b ≤ a 排序)
    ⟺ `Markoff.MarkovUniquenessConjecture`(google-deepmind/formal-papers,
       `PaperLib/NumberTheory/Markoff/Conjecture.lean`,ℤ,有序对唯一)

两个陈述都是**猜想**;本文件只证明"两种写法是同一个命题",不证明猜想本身。
右侧经 `Markoff.isMarkovUniqueAt_iff_ordered` 化为
`∀ a₁ b₁ a₂ b₂ c : ℤ, 0 < a₁ → a₁ ≤ b₁ → b₁ ≤ c → … → a₁ = a₂ ∧ b₁ = b₂`,
与左侧逐项对应(最大数 a ↔ c,中数 b ↔ bᵢ,小数 c ↔ aᵢ)。
-/
import MarkovUniqueness.Conjecture
import PaperLib.NumberTheory.Markoff.Conjecture

namespace PaperLib.NumberTheory.Markoff

/-- 把 `ℕ` 上的 Markoff 方程 `(a, b, c)` 读成 `ℤ` 上把 `c` 放在第一个位置的方程
`(c, b, a)`: `c ^ 2 + b ^ 2 + a ^ 2 = 3 * c * b * a`。 -/
private lemma markovTriple_cast {a b c : ℕ} (h : MarkovUniqueness.IsMarkovTriple a b c) :
    (c : ℤ) ^ 2 + (b : ℤ) ^ 2 + (a : ℤ) ^ 2 = 3 * (c : ℤ) * (b : ℤ) * (a : ℤ) := by
  unfold MarkovUniqueness.IsMarkovTriple at h
  have hz : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 = 3 * (a : ℤ) * (b : ℤ) * (c : ℤ) := by
    exact_mod_cast h
  linear_combination hz

/-- 桥接定理:本仓库的 ℕ 排序陈述与 formal-papers 的 `Markoff.MarkovUniquenessConjecture`
是等价命题。**这是陈述对齐,不是对猜想的证明。** -/
theorem markovUniquenessConjecture_iff_markovUniqueness :
    Markoff.MarkovUniquenessConjecture ↔ MarkovUniqueness.MarkovUniquenessConjecture := by
  constructor
  · -- formal-papers 的陈述 ⇒ 本仓库的陈述
    intro h a b c b' c' ha hb hc hb' hc' h1 h2 hs1 hs2
    have hz := (Markoff.isMarkovUniqueAt_iff_ordered (c := (a : ℤ))).mp (h (a : ℤ))
      (c : ℤ) (b : ℤ) (c' : ℤ) (b' : ℤ)
      (by exact_mod_cast hc) (by exact_mod_cast hs1.1) (by exact_mod_cast hs1.2)
      (markovTriple_cast h1)
      (by exact_mod_cast hc') (by exact_mod_cast hs2.1) (by exact_mod_cast hs2.2)
      (markovTriple_cast h2)
    exact ⟨Int.ofNat.inj hz.2, Int.ofNat.inj hz.1⟩
  · -- 本仓库的陈述 ⇒ formal-papers 的陈述
    intro h c
    rw [markoffUniquenessAt_iff_ordered]
    intro a₁ b₁ a₂ b₂ ha₁ hab₁ hbc₁ ha₂ hab₂ hbc₂ heq₁ heq₂
    have hb₁ : 0 < b₁ := lt_of_lt_of_le ha₁ hab₁
    have hb₂ : 0 < b₂ := lt_of_lt_of_le ha₂ hab₂
    have hc : 0 < c := lt_of_lt_of_le hb₁ hbc₁
    have ha₁' : a₁ = (a₁.toNat : ℤ) := (Int.toNat_of_nonneg ha₁.le).symm
    have hb₁' : b₁ = (b₁.toNat : ℤ) := (Int.toNat_of_nonneg hb₁.le).symm
    have hc' : c = (c.toNat : ℤ) := (Int.toNat_of_nonneg hc.le).symm
    have ha₂' : a₂ = (a₂.toNat : ℤ) := (Int.toNat_of_nonneg ha₂.le).symm
    have hb₂' : b₂ = (b₂.toNat : ℤ) := (Int.toNat_of_nonneg hb₂.le).symm
    rw [ha₁'] at ha₁
    rw [ha₁', hb₁'] at hab₁
    rw [hb₁', hc'] at hbc₁
    rw [ha₁', hb₁', hc'] at heq₁
    rw [hb₁'] at hb₁
    rw [hc'] at hc
    rw [ha₂'] at ha₂
    rw [ha₂', hb₂'] at hab₂
    rw [hb₂', hc'] at hbc₂
    rw [ha₂', hb₂', hc'] at heq₂
    rw [hb₂'] at hb₂
    -- 记号对应:最大数 a := c.toNat,中数 b := bᵢ.toNat,小数 c := aᵢ.toNat
    have h' := h c.toNat b₁.toNat a₁.toNat b₂.toNat a₂.toNat
      (by exact_mod_cast hc) (by exact_mod_cast hb₁) (by exact_mod_cast ha₁)
      (by exact_mod_cast hb₂) (by exact_mod_cast ha₂)
      (by unfold MarkovUniqueness.IsMarkovTriple
          exact_mod_cast (by linear_combination heq₁ :
            (c.toNat : ℤ) ^ 2 + (b₁.toNat : ℤ) ^ 2 + (a₁.toNat : ℤ) ^ 2 =
              3 * (c.toNat : ℤ) * (b₁.toNat : ℤ) * (a₁.toNat : ℤ)))
      (by unfold MarkovUniqueness.IsMarkovTriple
          exact_mod_cast (by linear_combination heq₂ :
            (c.toNat : ℤ) ^ 2 + (b₂.toNat : ℤ) ^ 2 + (a₂.toNat : ℤ) ^ 2 =
              3 * (c.toNat : ℤ) * (b₂.toNat : ℤ) * (a₂.toNat : ℤ)))
      ⟨by exact_mod_cast hab₁, by exact_mod_cast hbc₁⟩
      ⟨by exact_mod_cast hab₂, by exact_mod_cast hbc₂⟩
    exact ⟨by rw [ha₁', ha₂']; exact congrArg Nat.cast h'.2,
      by rw [hb₁', hb₂']; exact congrArg Nat.cast h'.1⟩

end PaperLib.NumberTheory.Markoff
