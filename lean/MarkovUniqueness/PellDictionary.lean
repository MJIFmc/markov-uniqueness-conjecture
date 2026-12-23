/-
本文件为任务板 task-19 新增(2026-12-24,本机 Lean v4.36.0 + mathlib fc4f59e 核验)。

内容:把 `notes/audit-gore.md` §5 的 **Pell–Markov 字典 G1(1)(2)** 的代数部分、
ε 步进(G1(4) 的代数部分)以及 **有限判据 G1′ 的两个方向** 形式化。

符号约定:猜想按 `c ≤ b ≤ a` 排序(`a` 为最大数),而上游 `MarkovUnicity.IsMarkovTriple x y z`
是升序 `0 < x ≤ y ≤ z`。本文件在"以 R 为最大元"处统一用升序的 `MarkovUnicity.IsMarkovTriple`。
- `MarkovUniqueness.IsMarkovTriple a b c`(本仓库规范陈述,只读引用)= `a² + b² + c² = 3abc`。

本文件不含任何未证占位符,也不声称证明唯一性猜想。
-/
import Mathlib
import MarkovUniqueness.Conjecture
import MarkovUnicity.Basic

namespace MarkovUniqueness

/-! ### 1. 定义与核心恒等式 -/

/-- Pell 型方程 `K² − (9R²−4)·J² = −4R²`(`R : ℕ`,`K J : ℤ`)。 -/
def IsPellSol (R : ℕ) (K J : ℤ) : Prop :=
  K ^ 2 - (9 * (R : ℤ) ^ 2 - 4) * J ^ 2 = -4 * (R : ℤ) ^ 2

/-- 核心恒等式:字典 (2) 的代数内容。 -/
lemma pell_identity (x R J : ℤ) :
    (3 * R * J - 2 * x) ^ 2 - (9 * R ^ 2 - 4) * J ^ 2 =
      4 * (x ^ 2 + R ^ 2 + J ^ 2 - 3 * x * R * J) - 4 * R ^ 2 := by
  ring

/-! ### 2. 字典 (2):Markov 三元组给出 Pell 解 -/

/-- 字典 (2):若 `(x, R, J)` 是 Markov 三元组,则 `(3RJ − 2x, J)` 是 Pell 解,
且自动满足奇偶条件 `K ≡ 3RJ (mod 2)`。 -/
lemma markov_imp_pellSol (x R J : ℕ) (h : IsMarkovTriple x R J) :
    IsPellSol R (3 * (R : ℤ) * (J : ℤ) - 2 * (x : ℤ)) (J : ℤ) ∧
      (3 * (R : ℤ) * (J : ℤ) - 2 * (x : ℤ)) ≡ 3 * (R : ℤ) * (J : ℤ) [ZMOD 2] := by
  have h' : (x : ℤ) ^ 2 + (R : ℤ) ^ 2 + (J : ℤ) ^ 2 = 3 * (x : ℤ) * (R : ℤ) * (J : ℤ) := by
    exact_mod_cast h
  refine ⟨?_, ?_⟩
  · show (3 * (R : ℤ) * (J : ℤ) - 2 * (x : ℤ)) ^ 2 - (9 * (R : ℤ) ^ 2 - 4) * (J : ℤ) ^ 2 =
      -4 * (R : ℤ) ^ 2
    linear_combination 4 * h'
  · rw [Int.modEq_iff_dvd]
    exact ⟨(x : ℤ), by ring⟩

/-! ### 3. 字典 (1):Pell 解给出两个 Markov 三元组 -/

/-- 字典 (1) 的 ℤ 形式:正解 `(K, J)` 给出两个正整数根 `x = (3RJ − K)/2`、`y = (3RJ + K)/2`,
`x + y = 3RJ`,`x·y = R² + J²`,且 `(x, R, J)`、`(y, R, J)` 都满足 Markov 方程。 -/
lemma pellSol_roots_int' {r j : ℤ} (hr : 0 < r) (hj : 0 < j) (K : ℤ)
    (hK : K ^ 2 - (9 * r ^ 2 - 4) * j ^ 2 = -4 * r ^ 2) (hpar : K ≡ 3 * r * j [ZMOD 2]) :
    ∃ x y : ℤ, 0 < x ∧ 0 < y ∧
      K = 3 * r * j - 2 * x ∧ y = 3 * r * j - x ∧
      x + y = 3 * r * j ∧ x * y = r ^ 2 + j ^ 2 ∧
      x ^ 2 + r ^ 2 + j ^ 2 = 3 * x * r * j ∧
      y ^ 2 + r ^ 2 + j ^ 2 = 3 * y * r * j := by
  obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp hpar
  have hKx : K = 3 * r * j - 2 * c := by linarith
  have hK' : (3 * r * j - 2 * c) ^ 2 - (9 * r ^ 2 - 4) * j ^ 2 = -4 * r ^ 2 := by
    rw [← hKx]; exact hK
  have hid := pell_identity c r j
  have h4 : 4 * (c ^ 2 + r ^ 2 + j ^ 2 - 3 * c * r * j) = 0 := by
    linear_combination hK' - hid
  have hMx : c ^ 2 + r ^ 2 + j ^ 2 = 3 * c * r * j := by linarith
  have hK2 : K ^ 2 < (3 * r * j) ^ 2 := by
    have hdiff : (3 * r * j) ^ 2 - K ^ 2 = 4 * j ^ 2 + 4 * r ^ 2 := by linear_combination -hK
    linarith [sq_pos_of_pos hr, sq_pos_of_pos hj]
  have hp : 0 < 3 * r * j := by positivity
  have habs : |K| < 3 * r * j := by
    have : |K| < |3 * r * j| := sq_lt_sq.mp hK2
    rwa [abs_of_pos hp] at this
  obtain ⟨hlo, hhi⟩ := abs_lt.mp habs
  refine ⟨c, 3 * r * j - c, by linarith, by linarith, hKx, by ring, by ring, ?_, hMx, ?_⟩
  · linear_combination -hMx
  · linear_combination hMx

/-- 字典 (1) 的 ℕ 形式。 -/
lemma pellSol_roots_int (R J : ℕ) (hR : 0 < R) (hJ : 0 < J) (K : ℤ)
    (hK : IsPellSol R K J) (hpar : K ≡ 3 * (R : ℤ) * (J : ℤ) [ZMOD 2]) :
    ∃ x y : ℤ, 0 < x ∧ 0 < y ∧
      K = 3 * (R : ℤ) * (J : ℤ) - 2 * x ∧ y = 3 * (R : ℤ) * (J : ℤ) - x ∧
      x + y = 3 * (R : ℤ) * (J : ℤ) ∧ x * y = (R : ℤ) ^ 2 + (J : ℤ) ^ 2 ∧
      x ^ 2 + (R : ℤ) ^ 2 + (J : ℤ) ^ 2 = 3 * x * (R : ℤ) * (J : ℤ) ∧
      y ^ 2 + (R : ℤ) ^ 2 + (J : ℤ) ^ 2 = 3 * y * (R : ℤ) * (J : ℤ) :=
  pellSol_roots_int' (by exact_mod_cast hR) (by exact_mod_cast hJ) K hK hpar

/-- 把 ℤ 形式的 Markov 方程转成 ℕ 形式(`x > 0`)。 -/
lemma markov_nat_of_int {x : ℤ} {R J : ℕ} (hx : 0 < x)
    (hM : x ^ 2 + (R : ℤ) ^ 2 + (J : ℤ) ^ 2 = 3 * x * (R : ℤ) * (J : ℤ)) :
    x.toNat ^ 2 + R ^ 2 + J ^ 2 = 3 * x.toNat * R * J := by
  have hcast : (x.toNat : ℤ) = x := Int.toNat_of_nonneg (le_of_lt hx)
  have h1 : ((x.toNat ^ 2 + R ^ 2 + J ^ 2 : ℕ) : ℤ) = ((3 * x.toNat * R * J : ℕ) : ℤ) := by
    push_cast
    rw [hcast]
    exact hM
  exact Int.ofNat.inj h1

/-- 字典 (1) 的 ℕ 形式:两个正整数根 `x, y`,`x + y = 3RJ`,`x·y = R² + J²`,
`(x, R, J)` 与 `(y, R, J)` 都是 Markov 三元组,且 `K = 3RJ − 2x`。 -/
theorem pellSol_roots (R J : ℕ) (hR : 0 < R) (hJ : 0 < J) (K : ℤ)
    (hK : IsPellSol R K J) (hpar : K ≡ 3 * (R : ℤ) * (J : ℤ) [ZMOD 2]) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 3 * R * J ∧ x * y = R ^ 2 + J ^ 2 ∧
      x ^ 2 + R ^ 2 + J ^ 2 = 3 * x * R * J ∧
      y ^ 2 + R ^ 2 + J ^ 2 = 3 * y * R * J ∧
      K = 3 * (R : ℤ) * (J : ℤ) - 2 * (x : ℤ) := by
  obtain ⟨x, y, hx, hy, hKx, hyx, hsum, hprod, hMx, hMy⟩ := pellSol_roots_int R J hR hJ K hK hpar
  have hcastx : (x.toNat : ℤ) = x := Int.toNat_of_nonneg (le_of_lt hx)
  have hcasty : (y.toNat : ℤ) = y := Int.toNat_of_nonneg (le_of_lt hy)
  refine ⟨x.toNat, y.toNat, by omega, by omega, ?_, ?_, markov_nat_of_int hx hMx,
    markov_nat_of_int hy hMy, by rw [hcastx]; exact hKx⟩
  · have h1 : ((x.toNat + y.toNat : ℕ) : ℤ) = ((3 * R * J : ℕ) : ℤ) := by
      push_cast; rw [hcastx, hcasty]; exact hsum
    exact Int.ofNat.inj h1
  · have h1 : ((x.toNat * y.toNat : ℕ) : ℤ) = ((R ^ 2 + J ^ 2 : ℕ) : ℤ) := by
      push_cast; rw [hcastx, hcasty]; exact hprod
    exact Int.ofNat.inj h1

/-- 字典 (1)(2) 合并:**Pell 解 ⟺ 存在 Markov 三元组**。 -/
theorem pellSol_iff_markov (R J : ℕ) (hR : 0 < R) (hJ : 0 < J) (K : ℤ) :
    (K ^ 2 - (9 * (R : ℤ) ^ 2 - 4) * (J : ℤ) ^ 2 = -4 * (R : ℤ) ^ 2 ∧
      K ≡ 3 * (R : ℤ) * (J : ℤ) [ZMOD 2]) ↔
    ∃ x : ℕ, 0 < x ∧ x ^ 2 + R ^ 2 + J ^ 2 = 3 * x * R * J ∧
      K = 3 * (R : ℤ) * (J : ℤ) - 2 * (x : ℤ) := by
  constructor
  · rintro ⟨hK, hpar⟩
    obtain ⟨x, y, hx, hy, hKx, hyx, hsum, hprod, hMx, hMy⟩ := pellSol_roots_int R J hR hJ K hK hpar
    have hcastx : (x.toNat : ℤ) = x := Int.toNat_of_nonneg (le_of_lt hx)
    refine ⟨x.toNat, by omega, markov_nat_of_int hx hMx, by rw [hcastx]; exact hKx⟩
  · rintro ⟨x, _, hM, hKx⟩
    obtain ⟨h1, h2⟩ := markov_imp_pellSol x R J hM
    rw [← hKx] at h1 h2
    exact ⟨h1, h2⟩

/-- 解的正性:`|K| < 3RJ`(即两个根都为正)。 -/
theorem pellSol_abs_lt (R J : ℕ) (hR : 0 < R) (hJ : 0 < J) (K : ℤ) (hK : IsPellSol R K J) :
    |K| < 3 * (R : ℤ) * (J : ℤ) := by
  have hR' : (0 : ℤ) < (R : ℤ) := by exact_mod_cast hR
  have hJ' : (0 : ℤ) < (J : ℤ) := by exact_mod_cast hJ
  unfold IsPellSol at hK
  have hdiff : (3 * (R : ℤ) * (J : ℤ)) ^ 2 - K ^ 2 = 4 * (J : ℤ) ^ 2 + 4 * (R : ℤ) ^ 2 := by
    linear_combination -hK
  have hK2 : K ^ 2 < (3 * (R : ℤ) * (J : ℤ)) ^ 2 := by
    linarith [sq_pos_of_pos hR', sq_pos_of_pos hJ']
  have hp : (0 : ℤ) < 3 * (R : ℤ) * (J : ℤ) := by positivity
  have : |K| < |3 * (R : ℤ) * (J : ℤ)| := sq_lt_sq.mp hK2
  rwa [abs_of_pos hp] at this

/-! ### 4. ε 步进(乘以 `ε = (3R + √D)/2`) -/

/-- ε 步进:`(K, J) ↦ ((3RK + D·J)/2, (K + 3RJ)/2)`,其中 `D = 9R² − 4`。 -/
def pellStep (R : ℕ) (K J : ℤ) : ℤ × ℤ :=
  ((3 * (R : ℤ) * K + (9 * (R : ℤ) ^ 2 - 4) * J) / 2, (K + 3 * (R : ℤ) * J) / 2)

/-- ε 步进保持解:带奇偶条件的解经 `pellStep` 仍是带奇偶条件的解。
在字典下,`x = (3RJ − K)/2` 对应三元组 `(x, R, J)`,而 `pellStep` 的输出 `(K', J')`
对应三元组 `(J, R, y)`,其中 `y = 3RJ − x` 是 `(x, R, J)` 在第一个坐标上的 Vieta 伙伴
(`(y, R, J)` 也是 Markov 三元组,`K' = 3R·y − 2J`,`J' = y`)。 -/
theorem pellStep_spec (R J : ℕ) (hR : 0 < R) (hJ : 0 < J) (K : ℤ)
    (hK : IsPellSol R K J) (hpar : K ≡ 3 * (R : ℤ) * (J : ℤ) [ZMOD 2]) :
    let p := pellStep R K (J : ℤ)
    IsPellSol R p.1 p.2 ∧ p.1 ≡ 3 * (R : ℤ) * p.2 [ZMOD 2] ∧
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧
      x ^ 2 + R ^ 2 + J ^ 2 = 3 * x * R * J ∧
      y ^ 2 + R ^ 2 + J ^ 2 = 3 * y * R * J ∧
      K = 3 * (R : ℤ) * (J : ℤ) - 2 * (x : ℤ) ∧
      p.2 = (y : ℤ) ∧ p.1 = 3 * (R : ℤ) * (y : ℤ) - 2 * (J : ℤ) ∧
      (y : ℤ) = 3 * (R : ℤ) * (J : ℤ) - (x : ℤ) := by
  obtain ⟨x, y, hx, hy, hKx, hyx, hsum, hprod, hMx, hMy⟩ := pellSol_roots_int R J hR hJ K hK hpar
  have hcastx : (x.toNat : ℤ) = x := Int.toNat_of_nonneg (le_of_lt hx)
  have hcasty : (y.toNat : ℤ) = y := Int.toNat_of_nonneg (le_of_lt hy)
  have hp2 : (pellStep R K (J : ℤ)).2 = y := by
    show (K + 3 * (R : ℤ) * (J : ℤ)) / 2 = y
    have : K + 3 * (R : ℤ) * (J : ℤ) = 2 * y := by linarith
    rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
  have hp1 : (pellStep R K (J : ℤ)).1 = 3 * (R : ℤ) * y - 2 * (J : ℤ) := by
    show (3 * (R : ℤ) * K + (9 * (R : ℤ) ^ 2 - 4) * (J : ℤ)) / 2 = 3 * (R : ℤ) * y - 2 * (J : ℤ)
    have : 3 * (R : ℤ) * K + (9 * (R : ℤ) ^ 2 - 4) * (J : ℤ) =
        2 * (3 * (R : ℤ) * y - 2 * (J : ℤ)) := by
      linear_combination 3 * (R : ℤ) * hKx - 6 * (R : ℤ) * hyx
    rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
  have hMy' : IsMarkovTriple y.toNat R J := markov_nat_of_int hy hMy
  have hMJ : IsMarkovTriple J R y.toNat := by
    unfold IsMarkovTriple at *
    linear_combination hMy'
  obtain ⟨hsol, hspar⟩ := markov_imp_pellSol J R y.toNat hMJ
  rw [hcasty] at hsol hspar
  refine ⟨by rw [hp1, hp2]; exact hsol, by rw [hp1, hp2]; exact hspar,
    x.toNat, y.toNat, by omega, by omega, markov_nat_of_int hx hMx, markov_nat_of_int hy hMy,
    by rw [hcastx]; exact hKx, by rw [hp2, hcasty], by rw [hp1, hcasty],
    by rw [hcasty, hcastx]; exact hyx⟩

/-! ### 5. 有限判据 G1′:小解与"以 R 为最大元的三元组"的最小元 -/

/-- 关键恒等式:用 Markov 方程把 `R² − x²(3R − 2)` 写成 `(y − x)(3xR − x − y)`。 -/
lemma max_sq_sub_min_sq (x y R : ℤ) :
    R ^ 2 - x ^ 2 * (3 * R - 2) =
      (y - x) * (3 * x * R - x - y) + (x ^ 2 + y ^ 2 + R ^ 2 - 3 * x * y * R) := by
  ring

/-- 升序三元组 `(x, y, R)` 的最小元满足 `x²(3R − 2) ≤ R²`。 -/
lemma small_of_min_int {x y R : ℤ} (hM : x ^ 2 + y ^ 2 + R ^ 2 = 3 * x * y * R)
    (hx : 1 ≤ x) (hxy : x ≤ y) (hyR : y ≤ R) :
    x ^ 2 * (3 * R - 2) ≤ R ^ 2 := by
  have h3 : x + y ≤ 3 * x * R := by nlinarith
  have hid := max_sq_sub_min_sq x y R
  have hnn : 0 ≤ (y - x) * (3 * x * R - x - y) := mul_nonneg (by linarith) (by linarith)
  linarith

/-- 升序三元组 `(x, y, R)`(`x < y`)的**中间**元不满足小解界:`R² < y²(3R − 2)`。 -/
lemma not_small_of_mid_int {x y R : ℤ} (hM : x ^ 2 + y ^ 2 + R ^ 2 = 3 * x * y * R)
    (hy : 1 ≤ y) (hxy : x < y) (hyR : y ≤ R) :
    R ^ 2 < y ^ 2 * (3 * R - 2) := by
  have h3 : 0 < 3 * y * R - x - y := by nlinarith
  have hid := max_sq_sub_min_sq y x R
  have hM' : y ^ 2 + x ^ 2 + R ^ 2 = 3 * y * x * R := by linear_combination hM
  have hneg : (x - y) * (3 * y * R - x - y) < 0 := mul_neg_of_neg_of_pos (by linarith) h3
  linarith

/-- 小解界在 ℕ 与 ℤ 之间的转换。 -/
lemma small_iff_int (R J : ℕ) (hR : 0 < R) :
    (J : ℤ) ^ 2 * (3 * (R : ℤ) - 2) ≤ (R : ℤ) ^ 2 ↔ J ^ 2 * (3 * R - 2) ≤ R ^ 2 := by
  have h3 : 2 ≤ 3 * R := by omega
  have hcast : ((J ^ 2 * (3 * R - 2) : ℕ) : ℤ) = (J : ℤ) ^ 2 * (3 * (R : ℤ) - 2) := by
    push_cast [Nat.cast_sub h3]; ring
  constructor
  · intro h
    have h' : ((J ^ 2 * (3 * R - 2) : ℕ) : ℤ) ≤ ((R ^ 2 : ℕ) : ℤ) := by
      rw [hcast, Nat.cast_pow]; exact h
    exact Int.ofNat_le.mp h'
  · intro h
    have h' : ((J ^ 2 * (3 * R - 2) : ℕ) : ℤ) ≤ ((R ^ 2 : ℕ) : ℤ) := by exact_mod_cast h
    rw [hcast, Nat.cast_pow] at h'
    exact h'

/-- 小解界蕴含 `J ≤ R`。 -/
lemma le_of_small (R J : ℕ) (hR : 0 < R) (h : J ^ 2 * (3 * R - 2) ≤ R ^ 2) :
    J ≤ R := by
  by_contra hlt
  have hJR : R + 1 ≤ J := by omega
  have h1 : (R + 1) ^ 2 * (3 * R - 2) ≤ J ^ 2 * (3 * R - 2) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hJR 2)
  have h2 : R ^ 2 < (R + 1) ^ 2 * (3 * R - 2) := by
    have hR1 : R ≤ 3 * R - 2 := by omega
    calc R ^ 2 ≤ R ^ 3 := Nat.pow_le_pow_right hR (by omega)
      _ = R * R ^ 2 := by ring
      _ < R * (R + 1) ^ 2 := Nat.mul_lt_mul_of_pos_left (by nlinarith) hR
      _ = (R + 1) ^ 2 * R := by ring
      _ ≤ (R + 1) ^ 2 * (3 * R - 2) := Nat.mul_le_mul_left _ hR1
  omega

/-- **G1′ 易方向(单个三元组)**:以 `R` 为最大元的三元组 `(J, m, R)` 的最小元 `J`
给出一个小解 `J²(3R − 2) ≤ R²`。 -/
theorem small_pell_of_min (R J m : ℕ) (hR : 0 < R)
    (h : MarkovUnicity.IsMarkovTriple J m R) :
    J ^ 2 * (3 * R - 2) ≤ R ^ 2 ∧
      ∃ K : ℤ, IsPellSol R K (J : ℤ) ∧ K ≡ 3 * (R : ℤ) * (J : ℤ) [ZMOD 2] := by
  obtain ⟨hJ, hJm, hmR, hM⟩ := h
  have hM' : m ^ 2 + R ^ 2 + J ^ 2 = 3 * m * R * J := by linear_combination hM
  refine ⟨?_, 3 * (R : ℤ) * (J : ℤ) - 2 * (m : ℤ), markov_imp_pellSol m R J hM'⟩
  apply (small_iff_int R J hR).mp
  refine small_of_min_int (x := (J : ℤ)) (y := (m : ℤ)) (R := (R : ℤ)) ?_ ?_ ?_ ?_
  · exact_mod_cast (by linear_combination hM : J ^ 2 + m ^ 2 + R ^ 2 = 3 * J * m * R)
  · exact_mod_cast hJ
  · exact_mod_cast hJm
  · exact_mod_cast hmR

/-- **G1′ 难方向**:每个小解 `J`(`J²(3R − 2) ≤ R²`)都是某个以 `R` 为最大元的三元组的最小元。
(不需要 Markov 树:小解界本身迫使 `J ≤ R` 且另一根 `≤ R`。)-/
theorem min_of_small_pell (R J : ℕ) (hR : 0 < R) (hJ : 0 < J) (K : ℤ)
    (hK : IsPellSol R K J) (hpar : K ≡ 3 * (R : ℤ) * (J : ℤ) [ZMOD 2])
    (hsmall : J ^ 2 * (3 * R - 2) ≤ R ^ 2) :
    ∃ m : ℕ, MarkovUnicity.IsMarkovTriple J m R := by
  have hJR : J ≤ R := le_of_small R J hR hsmall
  obtain ⟨x, y, hx, hy, hKx, hyx, hsum, hprod, hMx, hMy⟩ := pellSol_roots_int R J hR hJ K hK hpar
  have hR' : (0 : ℤ) < (R : ℤ) := by exact_mod_cast hR
  have hJ' : (0 : ℤ) < (J : ℤ) := by exact_mod_cast hJ
  have hJR' : (J : ℤ) ≤ (R : ℤ) := by exact_mod_cast hJR
  set m : ℤ := min x y
  have hm_pos : 0 < m := lt_min hx hy
  have hmR : m ≤ (R : ℤ) := by
    by_contra hgt
    have hgt' : (R : ℤ) < m := lt_of_not_ge hgt
    have hxR : (R : ℤ) < x := lt_of_lt_of_le hgt' (min_le_left x y)
    have hyR : (R : ℤ) < y := lt_of_lt_of_le hgt' (min_le_right x y)
    have hmul : (x - (R : ℤ)) * (y - (R : ℤ)) =
        (J : ℤ) ^ 2 + 2 * (R : ℤ) ^ 2 - 3 * (R : ℤ) ^ 2 * (J : ℤ) := by
      linear_combination hprod - (R : ℤ) * hsum
    have hle : (J : ℤ) ^ 2 + 2 * (R : ℤ) ^ 2 - 3 * (R : ℤ) ^ 2 * (J : ℤ) ≤ 0 := by
      have a : 0 ≤ (R : ℤ) ^ 2 - (J : ℤ) ^ 2 := by
        have : (R : ℤ) ^ 2 - (J : ℤ) ^ 2 = ((R : ℤ) - (J : ℤ)) * ((R : ℤ) + (J : ℤ)) := by ring
        rw [this]
        exact mul_nonneg (by linarith) (by linarith)
      have b : 0 ≤ 3 * (R : ℤ) ^ 2 * (J : ℤ) - 3 * (R : ℤ) ^ 2 := by
        have : 3 * (R : ℤ) ^ 2 * (J : ℤ) - 3 * (R : ℤ) ^ 2 =
            3 * ((R : ℤ) ^ 2 * ((J : ℤ) - 1)) := by ring
        rw [this]
        exact mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (by linarith))
      linarith
    have hpos : 0 < (x - (R : ℤ)) * (y - (R : ℤ)) := mul_pos (by linarith) (by linarith)
    linarith
  have hMm : m ^ 2 + (R : ℤ) ^ 2 + (J : ℤ) ^ 2 = 3 * m * (R : ℤ) * (J : ℤ) := by
    dsimp only [m]
    rcases le_total x y with h | h
    · rw [min_eq_left h]; exact hMx
    · rw [min_eq_right h]; exact hMy
  have hM'm : m ^ 2 + (J : ℤ) ^ 2 + (R : ℤ) ^ 2 = 3 * m * (J : ℤ) * (R : ℤ) := by
    linear_combination hMm
  have hJm : (J : ℤ) ≤ m := by
    by_contra hlt
    have hlt' : m < (J : ℤ) := lt_of_not_ge hlt
    have hnot : (R : ℤ) ^ 2 < (J : ℤ) ^ 2 * (3 * (R : ℤ) - 2) :=
      not_small_of_mid_int (x := m) (y := (J : ℤ)) (R := (R : ℤ)) hM'm (by linarith) hlt' hJR'
    have hsmall' := (small_iff_int R J hR).mpr hsmall
    linarith
  have hcast : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (le_of_lt hm_pos)
  refine ⟨m.toNat, And.intro hJ (And.intro ?_ (And.intro ?_ ?_))⟩
  · have : (J : ℤ) ≤ (m.toNat : ℤ) := by rw [hcast]; exact hJm
    exact Int.ofNat_le.mp this
  · have : (m.toNat : ℤ) ≤ (R : ℤ) := by rw [hcast]; exact hmR
    exact Int.ofNat_le.mp this
  · have h1 : ((J ^ 2 + m.toNat ^ 2 + R ^ 2 : ℕ) : ℤ) = ((3 * J * m.toNat * R : ℕ) : ℤ) := by
      push_cast
      rw [hcast]
      linear_combination hM'm
    exact Int.ofNat.inj h1

/-- **G1′ 的双向字典**:`J` 是某个以 `R` 为最大元的 Markov 三元组的最小元
⟺ `J` 是 Pell 方程的小解(`0 < J`,`J²(3R − 2) ≤ R²`,存在 `K`)。 -/
theorem maxTriple_iff_small_pell (R J : ℕ) (hR : 0 < R) (hJ : 0 < J) :
    (∃ m : ℕ, MarkovUnicity.IsMarkovTriple J m R) ↔
      (J ^ 2 * (3 * R - 2) ≤ R ^ 2 ∧
        ∃ K : ℤ, IsPellSol R K (J : ℤ) ∧ K ≡ 3 * (R : ℤ) * (J : ℤ) [ZMOD 2]) := by
  constructor
  · rintro ⟨m, hm⟩
    exact small_pell_of_min R J m hR hm
  · rintro ⟨hs, K, hK, hpar⟩
    exact min_of_small_pell R J hR hJ K hK hpar hs

/-! ### 6. 碰撞 ⟹ 两个小解(G1′ 易方向的推论) -/

/-- 最小元相同的两个以 `R` 为最大元的三元组必相同(D5.0 的最小元部分)。 -/
lemma mid_eq_of_min_eq {x y₁ y₂ R : ℕ}
    (h1 : MarkovUnicity.IsMarkovTriple x y₁ R) (h2 : MarkovUnicity.IsMarkovTriple x y₂ R) :
    y₁ = y₂ := by
  have hx : 1 ≤ x := h1.1
  have h1' : (x : ℤ) ^ 2 + (y₁ : ℤ) ^ 2 + (R : ℤ) ^ 2 = 3 * (x : ℤ) * (y₁ : ℤ) * (R : ℤ) := by
    exact_mod_cast h1.2.2.2
  have h2' : (x : ℤ) ^ 2 + (y₂ : ℤ) ^ 2 + (R : ℤ) ^ 2 = 3 * (x : ℤ) * (y₂ : ℤ) * (R : ℤ) := by
    exact_mod_cast h2.2.2.2
  have hfac : ((y₁ : ℤ) - (y₂ : ℤ)) * ((y₁ : ℤ) + (y₂ : ℤ) - 3 * (x : ℤ) * (R : ℤ)) = 0 := by
    linear_combination h1' - h2'
  have hy₁ : (y₁ : ℤ) ≤ (R : ℤ) := by exact_mod_cast h1.2.2.1
  have hy₂ : (y₂ : ℤ) ≤ (R : ℤ) := by exact_mod_cast h2.2.2.1
  have hxR : 3 * (R : ℤ) ≤ 3 * (x : ℤ) * (R : ℤ) := by
    have hx' : (1 : ℤ) ≤ (x : ℤ) := by exact_mod_cast hx
    nlinarith
  have hR' : (0 : ℤ) < (R : ℤ) := by
    exact_mod_cast lt_of_lt_of_le h1.1 (le_trans h1.2.1 h1.2.2.1)
  have hneg : (y₁ : ℤ) + (y₂ : ℤ) - 3 * (x : ℤ) * (R : ℤ) < 0 := by linarith
  have hz : (y₁ : ℤ) - (y₂ : ℤ) = 0 := by
    rcases mul_eq_zero.mp hfac with h | h
    · exact h
    · linarith
  have : (y₁ : ℤ) = (y₂ : ℤ) := by linarith
  exact Int.ofNat.inj this

/-- **碰撞 ⟹ 两个小解**:若存在两个不同的有序三元组都以 `R` 为最大元,
则 Pell 方程在 `0 < J`,`J²(3R − 2) ≤ R²` 内有两个不同的解 `J₁ ≠ J₂`。 -/
theorem collision_imp_two_small_pell {R x₁ y₁ x₂ y₂ : ℕ}
    (h1 : MarkovUnicity.IsMarkovTriple x₁ y₁ R) (h2 : MarkovUnicity.IsMarkovTriple x₂ y₂ R)
    (hne : x₁ ≠ x₂ ∨ y₁ ≠ y₂) :
    ∃ J₁ J₂ : ℕ, ∃ K₁ K₂ : ℤ, J₁ ≠ J₂ ∧ 0 < J₁ ∧ 0 < J₂ ∧
      J₁ ^ 2 * (3 * R - 2) ≤ R ^ 2 ∧ J₂ ^ 2 * (3 * R - 2) ≤ R ^ 2 ∧
      IsPellSol R K₁ (J₁ : ℤ) ∧ IsPellSol R K₂ (J₂ : ℤ) ∧
      K₁ ≡ 3 * (R : ℤ) * (J₁ : ℤ) [ZMOD 2] ∧ K₂ ≡ 3 * (R : ℤ) * (J₂ : ℤ) [ZMOD 2] := by
  have hR : 0 < R := lt_of_lt_of_le h1.1 (le_trans h1.2.1 h1.2.2.1)
  obtain ⟨hs1, K₁, hK₁, hp₁⟩ := small_pell_of_min R x₁ y₁ hR h1
  obtain ⟨hs2, K₂, hK₂, hp₂⟩ := small_pell_of_min R x₂ y₂ hR h2
  have hxne : x₁ ≠ x₂ := by
    rintro rfl
    exact hne.elim (fun h => h rfl) (fun h => h (mid_eq_of_min_eq h1 h2))
  exact ⟨x₁, x₂, K₁, K₂, hxne, h1.1, h2.1, hs1, hs2, hK₁, hK₂, hp₁, hp₂⟩

/-- **G1′ 易方向(逆否形式)**:若 Pell 方程在小区间内至多一个解,则 `R` 是唯一最大元
(`MarkovUnicity.IsUniqueMarkov R`)。 -/
theorem isUniqueMarkov_of_small_pell_unique (R : ℕ)
    (h : ∀ J₁ J₂ : ℕ, ∀ K₁ K₂ : ℤ, 0 < J₁ → 0 < J₂ →
      J₁ ^ 2 * (3 * R - 2) ≤ R ^ 2 → J₂ ^ 2 * (3 * R - 2) ≤ R ^ 2 →
      IsPellSol R K₁ (J₁ : ℤ) → IsPellSol R K₂ (J₂ : ℤ) →
      K₁ ≡ 3 * (R : ℤ) * (J₁ : ℤ) [ZMOD 2] → K₂ ≡ 3 * (R : ℤ) * (J₂ : ℤ) [ZMOD 2] →
      J₁ = J₂) :
    MarkovUnicity.IsUniqueMarkov R := by
  intro x₁ y₁ x₂ y₂ h1 h2
  have hR : 0 < R := lt_of_lt_of_le h1.1 (le_trans h1.2.1 h1.2.2.1)
  obtain ⟨hs1, K₁, hK₁, hp₁⟩ := small_pell_of_min R x₁ y₁ hR h1
  obtain ⟨hs2, K₂, hK₂, hp₂⟩ := small_pell_of_min R x₂ y₂ hR h2
  have hx : x₁ = x₂ := h x₁ x₂ K₁ K₂ h1.1 h2.1 hs1 hs2 hK₁ hK₂ hp₁ hp₂
  subst hx
  exact ⟨rfl, mid_eq_of_min_eq h1 h2⟩

/-- **G1′ 难方向的唯一性形式**:若 `R` 是唯一最大元,则 Pell 方程在小区间内至多一个解。 -/
theorem small_pell_unique_of_isUniqueMarkov (R : ℕ) (hR : 0 < R)
    (h : MarkovUnicity.IsUniqueMarkov R) :
    ∀ J₁ J₂ : ℕ, ∀ K₁ K₂ : ℤ, 0 < J₁ → 0 < J₂ →
      J₁ ^ 2 * (3 * R - 2) ≤ R ^ 2 → J₂ ^ 2 * (3 * R - 2) ≤ R ^ 2 →
      IsPellSol R K₁ (J₁ : ℤ) → IsPellSol R K₂ (J₂ : ℤ) →
      K₁ ≡ 3 * (R : ℤ) * (J₁ : ℤ) [ZMOD 2] → K₂ ≡ 3 * (R : ℤ) * (J₂ : ℤ) [ZMOD 2] →
      J₁ = J₂ := by
  intro J₁ J₂ K₁ K₂ hJ₁ hJ₂ hs₁ hs₂ hK₁ hK₂ hp₁ hp₂
  obtain ⟨m₁, hm₁⟩ := min_of_small_pell R J₁ hR hJ₁ K₁ hK₁ hp₁ hs₁
  obtain ⟨m₂, hm₂⟩ := min_of_small_pell R J₂ hR hJ₂ K₂ hK₂ hp₂ hs₂
  exact (h J₁ m₁ J₂ m₂ hm₁ hm₂).1

/-- **有限判据 G1′(双向)**:`R` 是唯一最大元 ⟺ Pell 方程在 `0 < J`,`J²(3R − 2) ≤ R²` 内
至多一个解 `J`。 -/
theorem isUniqueMarkov_iff_small_pell_unique (R : ℕ) (hR : 0 < R) :
    MarkovUnicity.IsUniqueMarkov R ↔
      (∀ J₁ J₂ : ℕ, ∀ K₁ K₂ : ℤ, 0 < J₁ → 0 < J₂ →
        J₁ ^ 2 * (3 * R - 2) ≤ R ^ 2 → J₂ ^ 2 * (3 * R - 2) ≤ R ^ 2 →
        IsPellSol R K₁ (J₁ : ℤ) → IsPellSol R K₂ (J₂ : ℤ) →
        K₁ ≡ 3 * (R : ℤ) * (J₁ : ℤ) [ZMOD 2] → K₂ ≡ 3 * (R : ℤ) * (J₂ : ℤ) [ZMOD 2] →
        J₁ = J₂) := by
  refine ⟨small_pell_unique_of_isUniqueMarkov R hR, fun h => ?_⟩
  exact isUniqueMarkov_of_small_pell_unique R h

/-! ### 7. 字典 (3)、碰撞的等价形式、存在性与具体例子 -/

/-- **字典 (3)**:正解 `J` 的集合 = 含 `R` 的 Markov 三元组中除 `R` 以外的元素
(不需要 `J ≠ R`:当 `J = R` 时 `R` 本身就是含 `R` 的三元组的元素)。 -/
theorem pellSolSet_eq_elements (R : ℕ) (hR : 0 < R) :
    {J : ℕ | 0 < J ∧ ∃ K : ℤ, IsPellSol R K (J : ℤ) ∧ K ≡ 3 * (R : ℤ) * (J : ℤ) [ZMOD 2]} =
    {J : ℕ | ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ IsMarkovTriple a R b ∧ (J = a ∨ J = b)} := by
  ext J
  constructor
  · rintro ⟨hJ, K, hK, hpar⟩
    obtain ⟨x, hx, hM, _⟩ := (pellSol_iff_markov R J hR hJ K).mp ⟨hK, hpar⟩
    exact ⟨x, J, hx, hJ, hM, Or.inr rfl⟩
  · rintro ⟨a, b, ha, hb, hM, rfl | rfl⟩
    · -- J = a:用对称的三元组 (b, R, a)
      have hM' : IsMarkovTriple b R J := by
        unfold IsMarkovTriple at *
        linear_combination hM
      obtain ⟨h1, h2⟩ := markov_imp_pellSol b R J hM'
      exact ⟨ha, 3 * (R : ℤ) * (J : ℤ) - 2 * (b : ℤ), h1, h2⟩
    · -- J = b
      obtain ⟨h1, h2⟩ := markov_imp_pellSol a R J hM
      exact ⟨hb, 3 * (R : ℤ) * (J : ℤ) - 2 * (a : ℤ), h1, h2⟩

/-- **碰撞 ⟺ 两个小解**(G1′ 的双向形式)。 -/
theorem collision_iff_two_small_pell (R : ℕ) (hR : 0 < R) :
    (∃ x₁ y₁ x₂ y₂ : ℕ, MarkovUnicity.IsMarkovTriple x₁ y₁ R ∧
      MarkovUnicity.IsMarkovTriple x₂ y₂ R ∧ (x₁ ≠ x₂ ∨ y₁ ≠ y₂)) ↔
    (∃ J₁ J₂ : ℕ, ∃ K₁ K₂ : ℤ, J₁ ≠ J₂ ∧ 0 < J₁ ∧ 0 < J₂ ∧
      J₁ ^ 2 * (3 * R - 2) ≤ R ^ 2 ∧ J₂ ^ 2 * (3 * R - 2) ≤ R ^ 2 ∧
      IsPellSol R K₁ (J₁ : ℤ) ∧ IsPellSol R K₂ (J₂ : ℤ) ∧
      K₁ ≡ 3 * (R : ℤ) * (J₁ : ℤ) [ZMOD 2] ∧ K₂ ≡ 3 * (R : ℤ) * (J₂ : ℤ) [ZMOD 2]) := by
  constructor
  · rintro ⟨x₁, y₁, x₂, y₂, h1, h2, hne⟩
    exact collision_imp_two_small_pell h1 h2 hne
  · rintro ⟨J₁, J₂, K₁, K₂, hne, hJ₁, hJ₂, hs₁, hs₂, hK₁, hK₂, hp₁, hp₂⟩
    obtain ⟨m₁, hm₁⟩ := min_of_small_pell R J₁ hR hJ₁ K₁ hK₁ hp₁ hs₁
    obtain ⟨m₂, hm₂⟩ := min_of_small_pell R J₂ hR hJ₂ K₂ hK₂ hp₂ hs₂
    exact ⟨J₁, m₁, J₂, m₂, hm₁, hm₂, Or.inl hne⟩

/-- **存在性**:`R` 是某个 Markov 三元组的最大元 ⟺ Pell 方程有小解。 -/
theorem exists_maxTriple_iff_exists_small_pell (R : ℕ) (hR : 0 < R) :
    (∃ J m : ℕ, MarkovUnicity.IsMarkovTriple J m R) ↔
      (∃ J : ℕ, ∃ K : ℤ, 0 < J ∧ J ^ 2 * (3 * R - 2) ≤ R ^ 2 ∧
        IsPellSol R K (J : ℤ) ∧ K ≡ 3 * (R : ℤ) * (J : ℤ) [ZMOD 2]) := by
  constructor
  · rintro ⟨J, m, h⟩
    obtain ⟨hs, K, hK, hp⟩ := small_pell_of_min R J m hR h
    exact ⟨J, K, h.1, hs, hK, hp⟩
  · rintro ⟨J, K, hJ, hs, hK, hp⟩
    obtain ⟨m, hm⟩ := min_of_small_pell R J hR hJ K hK hp hs
    exact ⟨J, m, hm⟩

/-- **猜想的有限化**:本仓库规范陈述 `MarkovUniquenessConjecture`
⟺ 对每个 `R > 0`,Pell 方程 `K² − (9R² − 4)J² = −4R²` 在
`0 < J`,`J²(3R − 2) ≤ R²` 内至多有一个解 `J`。
(这是对猜想的**等价改写**,不是证明。)-/
theorem markovUniquenessConjecture_iff_small_pell_unique :
    MarkovUniquenessConjecture ↔
      ∀ R : ℕ, 0 < R → ∀ J₁ J₂ : ℕ, ∀ K₁ K₂ : ℤ, 0 < J₁ → 0 < J₂ →
        J₁ ^ 2 * (3 * R - 2) ≤ R ^ 2 → J₂ ^ 2 * (3 * R - 2) ≤ R ^ 2 →
        IsPellSol R K₁ (J₁ : ℤ) → IsPellSol R K₂ (J₂ : ℤ) →
        K₁ ≡ 3 * (R : ℤ) * (J₁ : ℤ) [ZMOD 2] → K₂ ≡ 3 * (R : ℤ) * (J₂ : ℤ) [ZMOD 2] →
        J₁ = J₂ := by
  constructor
  · intro hC R hR J₁ J₂ K₁ K₂ hJ₁ hJ₂ hs₁ hs₂ hK₁ hK₂ hp₁ hp₂
    obtain ⟨m₁, hm₁⟩ := min_of_small_pell R J₁ hR hJ₁ K₁ hK₁ hp₁ hs₁
    obtain ⟨m₂, hm₂⟩ := min_of_small_pell R J₂ hR hJ₂ K₂ hK₂ hp₂ hs₂
    have hM₁ : IsMarkovTriple R m₁ J₁ := by
      unfold IsMarkovTriple at *
      linear_combination hm₁.2.2.2
    have hM₂ : IsMarkovTriple R m₂ J₂ := by
      unfold IsMarkovTriple at *
      linear_combination hm₂.2.2.2
    have h := hC R m₁ J₁ m₂ J₂ hR (lt_of_lt_of_le hm₁.1 hm₁.2.1) hm₁.1
      (lt_of_lt_of_le hm₂.1 hm₂.2.1) hm₂.1 hM₁ hM₂ ⟨hm₁.2.1, hm₁.2.2.1⟩ ⟨hm₂.2.1, hm₂.2.2.1⟩
    exact h.2
  · intro h a b c b' c' ha hb hc hb' hc' h1 h2 hs1 hs2
    have t1 : MarkovUnicity.IsMarkovTriple c b a :=
      ⟨hc, hs1.1, hs1.2, by unfold IsMarkovTriple at *; linear_combination h1⟩
    have t2 : MarkovUnicity.IsMarkovTriple c' b' a :=
      ⟨hc', hs2.1, hs2.2, by unfold IsMarkovTriple at *; linear_combination h2⟩
    have hu : MarkovUnicity.IsUniqueMarkov a := isUniqueMarkov_of_small_pell_unique a (h a ha)
    obtain ⟨hcc', hbb'⟩ := hu c b c' b' t1 t2
    exact ⟨hbb', hcc'⟩

/-! 具体例子(机检,用作陈述对齐的锚点) -/
/-- `(1, 2, 5)` 是 Markov 三元组。 -/
theorem markovTriple_1_2_5 : MarkovUnicity.IsMarkovTriple 1 2 5 := by
  unfold MarkovUnicity.IsMarkovTriple; decide

/-- `(1, 5, 13)` 是 Markov 三元组。 -/
theorem markovTriple_1_5_13 : MarkovUnicity.IsMarkovTriple 1 5 13 := by
  unfold MarkovUnicity.IsMarkovTriple; decide

/-- `R = 5`:`(K, J) = (11, 1)` 是解,且 `J = 1` 满足小解界。 -/
theorem pellSol_5_11_1 : IsPellSol 5 11 1 := by unfold IsPellSol; norm_num

theorem small_5_1 : 1 ^ 2 * (3 * 5 - 2) ≤ 5 ^ 2 := by decide

/-- `R = 5`:`(K, J) = (28, 2)` 是解,但 `J = 2` 不满足小解界(它是中间元)。 -/
theorem pellSol_5_28_2 : IsPellSol 5 28 2 := by unfold IsPellSol; norm_num

theorem not_small_5_2 : ¬ (2 ^ 2 * (3 * 5 - 2) ≤ 5 ^ 2) := by decide

end MarkovUniqueness
