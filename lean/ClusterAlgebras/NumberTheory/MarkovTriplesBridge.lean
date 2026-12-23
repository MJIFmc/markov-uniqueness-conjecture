/-
本文件为本仓库新增(不是上游文件),于 2026-12-24 在本机(Lean v4.36.0 + mathlib fc4f59e)核验。
它把上游 AxiomMath/ClusterAlgebras(Apache-2.0)的 `ClusterAlgebras.IsMarkovTriple`
(定义在 `Fin 3 → ℕ` 上)与本仓库规范陈述用的 `MarkovUniqueness.IsMarkovTriple a b c`
(ℕ³,见 `MarkovUniqueness/Conjecture.lean`,只读引用)对齐,并把上游的 Vieta 变换、下降、
Markov 定理改写成 ℕ³ 形式的后承。

`MarkovUniqueness/Conjecture.lean` 里的 `MarkovUniquenessConjecture` 是未解决的猜想;
本文件只做定义对齐与上游已证定理的改写,不对猜想本身作任何断言。
-/
import ClusterAlgebras.NumberTheory.MarkovTriples
import MarkovUniqueness.Conjecture

namespace ClusterAlgebras

/-! ### `![a, b, c]` 在三个下标处的值 -/

private lemma vec3_zero (a b c : ℕ) : ![a, b, c] 0 = a := rfl
private lemma vec3_one (a b c : ℕ) : ![a, b, c] 1 = b := rfl
private lemma vec3_two (a b c : ℕ) : ![a, b, c] 2 = c := rfl

/-! ### 谓词对齐 -/

/-- 上游 `Fin 3 → ℕ` 上的 Markov 三元组谓词与本仓库 ℕ³ 上的谓词一致:
`![a, b, c]` 是上游的 Markov 三元组,当且仅当 `a, b, c` 都是正数且满足
`a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c`。 -/
theorem isMarkovTriple_fin_iff (a b c : ℕ) :
    IsMarkovTriple ![a, b, c] ↔
      0 < a ∧ 0 < b ∧ 0 < c ∧ MarkovUniqueness.IsMarkovTriple a b c := by
  constructor
  · rintro ⟨hpos, heq⟩
    refine ⟨hpos 0, hpos 1, hpos 2, ?_⟩
    rw [vec3_zero, vec3_one, vec3_two] at heq
    exact heq
  · rintro ⟨ha, hb, hc, heq⟩
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · exact ha
      · exact hb
      · exact hc
    · rw [vec3_zero, vec3_one, vec3_two]
      exact heq

/-! ### 上游定理的 ℕ³ 形式后承 -/

/-- Vieta 变换的 ℕ³ 形式:正整数解 `(a, b, c)` 在第一个坐标上换成的数
`d = (b ^ 2 + c ^ 2) / a` 仍是正整数,且 `(d, b, c)` 仍满足 Markov 方程。 -/
theorem exists_vieta (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : MarkovUniqueness.IsMarkovTriple a b c) :
    ∃ d, 0 < d ∧ d * a = b ^ 2 + c ^ 2 ∧ MarkovUniqueness.IsMarkovTriple d b c := by
  obtain ⟨x, hx, e⟩ := ((isMarkovTriple_fin_iff a b c).mpr ⟨ha, hb, hc, h⟩).markovMove 0
  have h1 : x 1 = b := by
    have h := congrFun e 1
    simp only [markovMove_apply_of_ne _ (by decide : (1 : Fin 3) ≠ 0), vec3_one] at h
    exact_mod_cast h.symm
  have h2 : x 2 = c := by
    have h := congrFun e 2
    simp only [markovMove_apply_of_ne _ (by decide : (2 : Fin 3) ≠ 0), vec3_two] at h
    exact_mod_cast h.symm
  refine ⟨x 0, hx.pos 0, ?_, ?_⟩
  · have h : ((b : ℚ) ^ 2 + (c : ℚ) ^ 2) / (a : ℚ) = (x 0 : ℚ) := congrFun e 0
    rw [div_eq_iff (by exact_mod_cast ha.ne')] at h
    exact_mod_cast h.symm
  · have h := hx.eq
    show x 0 ^ 2 + b ^ 2 + c ^ 2 = 3 * x 0 * b * c
    rw [← h1, ← h2]
    exact h

/-- Vieta 变换的 ℕ³ 形式(显式):`3 * b * c - a` 与 `(b, c)` 仍满足 Markov 方程。 -/
theorem isMarkovTriple_vieta (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : MarkovUniqueness.IsMarkovTriple a b c) :
    MarkovUniqueness.IsMarkovTriple (3 * b * c - a) b c := by
  obtain ⟨d, _, hd, hM⟩ := exists_vieta a b c ha hb hc h
  have hmul : a * (d + a) = a * (3 * b * c) :=
    calc a * (d + a) = a ^ 2 + d * a := by ring
      _ = a ^ 2 + (b ^ 2 + c ^ 2) := by rw [hd]
      _ = a ^ 2 + b ^ 2 + c ^ 2 := by rw [add_assoc]
      _ = 3 * a * b * c := h
      _ = a * (3 * b * c) := by ring
  have hsum : 3 * b * c - a = d := by
    have := Nat.mul_left_cancel ha hmul
    omega
  rw [hsum]
  exact hM

/-- 下降的 ℕ³ 形式:正整数解 `(a, b, c)` 中 `a` 是最大坐标且 `a ≠ 1` 时
`b ^ 2 + c ^ 2 < a ^ 2`,即第一个坐标上的 Vieta 变换严格变小。 -/
theorem sq_add_sq_lt_sq_of_max (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : MarkovUniqueness.IsMarkovTriple a b c) (hba : b ≤ a) (hca : c ≤ a) (ha1 : a ≠ 1) :
    b ^ 2 + c ^ 2 < a ^ 2 := by
  have hM : IsMarkovTriple ![a, b, c] := (isMarkovTriple_fin_iff a b c).mpr ⟨ha, hb, hc, h⟩
  have hne : ![a, b, c] ≠ 1 := by
    intro heq
    have h0 := congrFun heq 0
    exact ha1 (by simpa [vec3_zero] using h0)
  have hmax : ∀ i, ![a, b, c] i ≤ ![a, b, c] 0 := by
    intro i
    fin_cases i
    · exact le_rfl
    · simpa [vec3_one, vec3_zero] using hba
    · simpa [vec3_two, vec3_zero] using hca
  have hlt := hM.markovMove_apply_self_lt hne hmax
  have hlt' : ((b : ℚ) ^ 2 + (c : ℚ) ^ 2) / (a : ℚ) < (a : ℚ) := hlt
  rw [div_lt_iff₀ (by exact_mod_cast ha)] at hlt'
  have hlt'' : b ^ 2 + c ^ 2 < a * a := by exact_mod_cast hlt'
  simpa [sq] using hlt''

/-- Markov 定理的 ℕ³ 形式:每个正整数解 `(a, b, c)` 都由 `(1, 1, 1)` 经过一列 Markov 变换得到
(变换在 `ℚ` 上定义,见上游文件;`![a, b, c]` 是 `a, b, c` 构成的 `Fin 3 → ℕ`)。 -/
theorem exists_markovMoveSeq_eq_nat (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : MarkovUniqueness.IsMarkovTriple a b c) :
    ∃ s : List (Fin 3), markovMoveSeq 1 s = fun i => (![a, b, c] i : ℚ) :=
  ((isMarkovTriple_fin_iff a b c).mpr ⟨ha, hb, hc, h⟩).exists_markovMoveSeq_eq

end ClusterAlgebras
