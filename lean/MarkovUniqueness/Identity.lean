import MarkovUniqueness.Conjecture
import MarkovUniqueness.Collision

/-!
# 碰撞交叉的符号型(R1)与间隙关系

本文件形式化 `notes/attack-identity.md` §2 的 R1(交叉配置下 Frobenius 恒等式的三个因子全为正、
无混合符号分支)与 lead 推导的**间隙关系**,以及小窗口 `x²(3m − 2) ≤ m²` 的整数形式
`3x² ≤ m + 1`。

记号:笔记用升序 `(x, y, m)`、`(x', y', m)`(共用最大元 `m`,`x' < x`,于是 `y < y'`)，
本仓库的降序写法是 `IsMarkovTriple m y x`、`IsMarkovTriple m y' x'`(`a = m` 是最大数)。

| 本文件 | 笔记 | 陈述 |
| --- | --- | --- |
| `gap_relation` | 间隙关系(lead) | `(x + x')(3m(y' − y) + 2(x − x')) = (y + y')(3m(x − x') + 2(y' − y))` |
| `gap_gt`、`gap_gt_nat` | 间隙关系(lead) | `y' − y > x − x'` |
| `small_window_int` | 窗口的整数形式 | `x²(3m − 2) ≤ m² → 3x² ≤ m + 1`(`2 ≤ m`) |
| `small_window_int_not_of_one` | 同上的边界 | `m = 1` 时不成立(反例 `x = 1`) |
| `frobenius_identity` | (I2) Frobenius | `(yy' − xx')(xy' − x'y) = m²(x'y' − xy)` |
| `no_mixed_sign` | R1 | 交叉配置下 `x'y' > xy ∧ xy' > x'y ∧ y' ≥ y + 2` |
| `no_mixed_sign_of_min_lt` | R1 + D5a | 只假设 `x' < x`(有序三元组)时的同一结论 |
| `collision_pell_identity`、`collision_pell_identity'` | (I4)、(I4′) | `B·P = m²(x² − x'²)`、`B·P' = m²(y'² − y²)` |
| `not_dvd_of_dvd_cross` | R2 逐素数情形 | 奇素数 `p ∣ m`、`p ∣ B` ⇒ `p ∤ A'` |
| `sq_dvd_cross` | R2 c1(奇除数形式) | 奇 `R ∣ m`、`R ∣ B` ⇒ `R² ∣ B` |

全部定理都是完整证明:没有未证占位符,没有自定义公理声明,也不依赖编译器信任的判定。
-/

namespace MarkovUniqueness

/-! ### 1. 间隙关系 -/

/-- **间隙关系**:两个共用第三坐标 `m` 的 Markov 方程解 `(x, y, m)`、`(x', y', m)`
(不要求有序)满足
`(x + x')(3m(y' − y) + 2(x − x')) = (y + y')(3m(x − x') + 2(y' − y))`。

证明:两方程相减得 `(x² − x'²) + (y² − y'²) = 3m(xy − x'y')`,再把
`xy − x'y'` 写成 `a·y − b·x'` 与 `a·y' − b·x` 的平均(`a = x − x'`、`b = y' − y`)。
两边之差恒等于 `2·P₁ − 2·P₂`(`Pᵢ` 是两个 Markov 方程的左端减右端)。 -/
theorem gap_relation {x y m x' y' : ℕ} (h1 : IsMarkovTriple m y x) (h2 : IsMarkovTriple m y' x') :
    ((x : ℤ) + x') * (3 * (m : ℤ) * ((y' : ℤ) - y) + 2 * ((x : ℤ) - x')) =
      ((y : ℤ) + y') * (3 * (m : ℤ) * ((x : ℤ) - x') + 2 * ((y' : ℤ) - y)) := by
  have h1' : m ^ 2 + y ^ 2 + x ^ 2 = 3 * m * y * x := h1
  have h2' : m ^ 2 + y' ^ 2 + x' ^ 2 = 3 * m * y' * x' := h2
  have h1Z : (m : ℤ) ^ 2 + y ^ 2 + x ^ 2 = 3 * (m : ℤ) * y * x := by exact_mod_cast h1'
  have h2Z : (m : ℤ) ^ 2 + y' ^ 2 + x' ^ 2 = 3 * (m : ℤ) * y' * x' := by exact_mod_cast h2'
  linear_combination 2 * h1Z - 2 * h2Z

/-- **间隙不等式 `b > a`**:交叉配置 `x' < x ≤ y < y'` 下 `y' − y > x − x'`。

由 `gap_relation`:`S_J · L = S_y · R`,其中 `S_J = x + x' < y + y' = S_y`、
`L = 3mb + 2a > 0`、`R = 3ma + 2b`;若 `b ≤ a`,则 `L − R = (3m − 2)(b − a) ≤ 0`,
即 `L ≤ R`,于是 `S_J · L < S_y · L ≤ S_y · R = S_J · L`,矛盾。
(`S_J < S_y` 用到 `x ≤ y`:由 `x' < x ≤ y < y'` 得 `x' < y'`、`x < y'`。) -/
theorem gap_gt {x y m x' y' : ℕ} (hm : 1 ≤ m) (h1 : IsMarkovTriple m y x)
    (h2 : IsMarkovTriple m y' x') (hxx' : x' < x) (hxy : x ≤ y) (hyy' : y < y') :
    (x : ℤ) - x' < (y' : ℤ) - y := by
  have hgap := gap_relation h1 h2
  have hS : (x : ℤ) + x' < (y : ℤ) + y' := by omega
  by_contra hlt
  have hle : (y' : ℤ) - y ≤ (x : ℤ) - x' := le_of_not_gt hlt
  set L : ℤ := 3 * (m : ℤ) * ((y' : ℤ) - y) + 2 * ((x : ℤ) - x')
  set R : ℤ := 3 * (m : ℤ) * ((x : ℤ) - x') + 2 * ((y' : ℤ) - y)
  have hL : 0 < L := by
    have h1' : 0 < 3 * (m : ℤ) := by omega
    have h2' : 0 < (y' : ℤ) - y := by omega
    have h3' : 0 < 2 * ((x : ℤ) - x') := by omega
    have h4' : 0 < 3 * (m : ℤ) * ((y' : ℤ) - y) := mul_pos h1' h2'
    linarith
  have hLR : L ≤ R := by
    have hid : L - R = (3 * (m : ℤ) - 2) * (((y' : ℤ) - y) - ((x : ℤ) - x')) := by ring
    have hnn : (3 * (m : ℤ) - 2) * (((y' : ℤ) - y) - ((x : ℤ) - x')) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by omega) (by linarith)
    linarith
  have hSy : 0 ≤ (y : ℤ) + y' := by positivity
  have hstrict : ((x : ℤ) + x') * L < ((y : ℤ) + y') * L := mul_lt_mul_of_pos_right hS hL
  have hweak : ((y : ℤ) + y') * L ≤ ((y : ℤ) + y') * R := mul_le_mul_of_nonneg_left hLR hSy
  linarith

/-- `gap_gt` 的 ℕ 形式:`x − x' < y' − y`。 -/
theorem gap_gt_nat {x y m x' y' : ℕ} (hm : 1 ≤ m) (h1 : IsMarkovTriple m y x)
    (h2 : IsMarkovTriple m y' x') (hxx' : x' < x) (hxy : x ≤ y) (hyy' : y < y') :
    x - x' < y' - y := by
  have h := gap_gt hm h1 h2 hxx' hxy hyy'
  omega

/-! ### 2. 小窗口的整数形式 -/

/-- **窗口的整数形式**:小解界 `x²(3m − 2) ≤ m²` 蕴含 `3x² ≤ m + 1`(`2 ≤ m`)。

`3x²(3m − 2) ≤ 3m²` 即 `3x²(m − 1) ≤ m² − x² ≤ m² − 1 = (m − 1)(m + 1)`(`x ≥ 1`),
约去 `m − 1 > 0` 即得。假设 `2 ≤ m` 不能放宽到 `1 ≤ m`,见
`small_window_int_not_of_one`。 -/
theorem small_window_int {m x : ℕ} (hm : 2 ≤ m) (h : x ^ 2 * (3 * m - 2) ≤ m ^ 2) :
    3 * x ^ 2 ≤ m + 1 := by
  have h3 : 2 ≤ 3 * m := by omega
  have hcast : ((x ^ 2 * (3 * m - 2) : ℕ) : ℤ) = (x : ℤ) ^ 2 * (3 * (m : ℤ) - 2) := by
    push_cast [Nat.cast_sub h3]; ring
  have hZ : (x : ℤ) ^ 2 * (3 * (m : ℤ) - 2) ≤ (m : ℤ) ^ 2 := by
    have h' : ((x ^ 2 * (3 * m - 2) : ℕ) : ℤ) ≤ ((m ^ 2 : ℕ) : ℤ) := by exact_mod_cast h
    rw [hcast, Nat.cast_pow] at h'
    exact h'
  by_contra hlt
  have hxN : m + 2 ≤ 3 * x ^ 2 := by omega
  have hx : (m : ℤ) + 2 ≤ 3 * (x : ℤ) ^ 2 := by exact_mod_cast hxN
  have hnn : 0 ≤ (3 * (x : ℤ) ^ 2 - (m : ℤ) - 2) * (3 * (m : ℤ) - 2) :=
    mul_nonneg (by linarith) (by omega)
  have hid : (3 * (x : ℤ) ^ 2 - (m : ℤ) - 2) * (3 * (m : ℤ) - 2) =
      3 * ((x : ℤ) ^ 2 * (3 * (m : ℤ) - 2)) - 3 * (m : ℤ) ^ 2 - 4 * (m : ℤ) + 4 := by ring
  have hmZ : (2 : ℤ) ≤ m := by omega
  linarith

/-- `small_window_int` 的假设 `2 ≤ m` 不能换成 `1 ≤ m`:`m = 1`、`x = 1` 满足
小解界 `1²(3·1 − 2) ≤ 1²`,但 `3·1² ≤ 1 + 1` 不成立。 -/
theorem small_window_int_not_of_one :
    ∃ x : ℕ, x ^ 2 * (3 * 1 - 2) ≤ 1 ^ 2 ∧ ¬ (3 * x ^ 2 ≤ 1 + 1) :=
  ⟨1, by decide, by decide⟩

/-! ### 3. Frobenius 恒等式与 R1(无混合符号) -/

/-- **(I2) Frobenius 恒等式**:两个共用第三坐标 `m` 的 Markov 方程解 `(x, y, m)`、`(x', y', m)`
满足 `(yy' − xx')(xy' − x'y) = m²(x'y' − xy)`。

两边之差恒等于 `−x'y'·P₁ + xy·P₂`。 -/
theorem frobenius_identity {x y m x' y' : ℕ} (h1 : IsMarkovTriple m y x)
    (h2 : IsMarkovTriple m y' x') :
    ((y : ℤ) * y' - (x : ℤ) * x') * ((x : ℤ) * y' - (x' : ℤ) * y) =
      (m : ℤ) ^ 2 * ((x' : ℤ) * y' - (x : ℤ) * y) := by
  have h1' : m ^ 2 + y ^ 2 + x ^ 2 = 3 * m * y * x := h1
  have h2' : m ^ 2 + y' ^ 2 + x' ^ 2 = 3 * m * y' * x' := h2
  have h1Z : (m : ℤ) ^ 2 + y ^ 2 + x ^ 2 = 3 * (m : ℤ) * y * x := by exact_mod_cast h1'
  have h2Z : (m : ℤ) ^ 2 + y' ^ 2 + x' ^ 2 = 3 * (m : ℤ) * y' * x' := by exact_mod_cast h2'
  linear_combination -(x' : ℤ) * y' * h1Z + (x : ℤ) * y * h2Z

/-- **R1(无混合符号)**:交叉配置 `0 < x' < x ≤ y < y'`、`y ≤ m` 下,Frobenius 恒等式的三个因子
全为正,并且 `y' ≥ y + 2`:
`x'y' > xy`、`xy' > x'y`、`y' ≥ y + 2`。

证明:`yy' − xx' > 0` 与 `xy' − x'y > 0` 直接由大小关系得到,于是恒等式给出 `x'y' − xy > 0`;
再由 `x'(y' − y) − y(x − x') > 0` 得 `x'(y' − y) > y(x − x') ≥ y ≥ x'`,故 `y' − y > 1`。 -/
theorem no_mixed_sign {x y m x' y' : ℕ} (hx' : 0 < x') (hxy : x ≤ y) (hym : y ≤ m)
    (h1 : IsMarkovTriple m y x) (h2 : IsMarkovTriple m y' x')
    (hlt : x' < x) (hlt' : y < y') :
    x * y < x' * y' ∧ x' * y < x * y' ∧ y + 2 ≤ y' := by
  have hF := frobenius_identity h1 h2
  have hA : 0 < (y : ℤ) * y' - (x : ℤ) * x' := by nlinarith
  have hB : 0 < (x : ℤ) * y' - (x' : ℤ) * y := by nlinarith
  have hC : 0 < (x' : ℤ) * y' - (x : ℤ) * y := by
    have hAB : 0 < ((y : ℤ) * y' - (x : ℤ) * x') * ((x : ℤ) * y' - (x' : ℤ) * y) :=
      mul_pos hA hB
    have hm2 : 0 < (m : ℤ) ^ 2 := by
      have : 0 < m := by omega
      positivity
    by_contra hnc
    have hle : (m : ℤ) ^ 2 * ((x' : ℤ) * y' - (x : ℤ) * y) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hm2) (le_of_not_gt hnc)
    linarith
  refine ⟨?_, ?_, ?_⟩
  · have : (x : ℤ) * y < (x' : ℤ) * y' := by linarith
    exact_mod_cast this
  · have : (x' : ℤ) * y < (x : ℤ) * y' := by linarith
    exact_mod_cast this
  · have hstep : (y : ℤ) * ((x : ℤ) - x') < (x' : ℤ) * ((y' : ℤ) - y) := by
      have hid : (x' : ℤ) * ((y' : ℤ) - y) - (y : ℤ) * ((x : ℤ) - x') =
          (x' : ℤ) * y' - (x : ℤ) * y := by ring
      linarith
    have hy1 : (y : ℤ) ≤ (y : ℤ) * ((x : ℤ) - x') := by nlinarith
    have hx'y : (x' : ℤ) ≤ y := by omega
    have hstep2 : (x' : ℤ) * 1 < (x' : ℤ) * ((y' : ℤ) - y) := by linarith
    have hgt1 : 1 < (y' : ℤ) - y := by
      by_contra hle
      have hle' : (y' : ℤ) - y ≤ 1 := by linarith
      have : (x' : ℤ) * ((y' : ℤ) - y) ≤ (x' : ℤ) * 1 :=
        mul_le_mul_of_nonneg_left hle' (by positivity)
      linarith
    omega

/-- **R1 + D5a**:对两个有序三元组 `(x, y, m)`、`(x', y', m)`,只假设 `x' < x`
(交叉由 `collision_cross` 自动给出 `y < y'`)时,同样有
`y < y' ∧ x'y' > xy ∧ xy' > x'y ∧ y' ≥ y + 2`。 -/
theorem no_mixed_sign_of_min_lt {x y m x' y' : ℕ} (hx' : 0 < x') (hx'y' : x' ≤ y')
    (hy'm : y' ≤ m) (hxy : x ≤ y) (hym : y ≤ m)
    (h1 : IsMarkovTriple m y x) (h2 : IsMarkovTriple m y' x') (hlt : x' < x) :
    y < y' ∧ x * y < x' * y' ∧ x' * y < x * y' ∧ y + 2 ≤ y' := by
  have hx : 0 < x := lt_trans hx' hlt
  obtain ⟨hyy', _⟩ := collision_cross hx hxy hym hx' hx'y' hy'm h1 h2 hlt
  obtain ⟨h1', h2', h3'⟩ := no_mixed_sign hx' hxy hym h1 h2 hlt hyy'
  exact ⟨hyy', h1', h2', h3'⟩

/-! ### 4. 恒等式族 (I4)、(I4′) -/

/-- **(I4)**:`(xy' − x'y)(3mxx' − xy' − x'y) = m²(x² − x'²)`。 -/
theorem collision_pell_identity {x y m x' y' : ℕ} (h1 : IsMarkovTriple m y x)
    (h2 : IsMarkovTriple m y' x') :
    ((x : ℤ) * y' - (x' : ℤ) * y) * (3 * (m : ℤ) * x * x' - (x : ℤ) * y' - (x' : ℤ) * y) =
      (m : ℤ) ^ 2 * ((x : ℤ) ^ 2 - x' ^ 2) := by
  have h1' : m ^ 2 + y ^ 2 + x ^ 2 = 3 * m * y * x := h1
  have h2' : m ^ 2 + y' ^ 2 + x' ^ 2 = 3 * m * y' * x' := h2
  have h1Z : (m : ℤ) ^ 2 + y ^ 2 + x ^ 2 = 3 * (m : ℤ) * y * x := by exact_mod_cast h1'
  have h2Z : (m : ℤ) ^ 2 + y' ^ 2 + x' ^ 2 = 3 * (m : ℤ) * y' * x' := by exact_mod_cast h2'
  linear_combination (x' : ℤ) ^ 2 * h1Z - (x : ℤ) ^ 2 * h2Z

/-- **(I4′)**:`(xy' − x'y)(3myy' − xy' − x'y) = m²(y'² − y²)`。 -/
theorem collision_pell_identity' {x y m x' y' : ℕ} (h1 : IsMarkovTriple m y x)
    (h2 : IsMarkovTriple m y' x') :
    ((x : ℤ) * y' - (x' : ℤ) * y) * (3 * (m : ℤ) * y * y' - (x : ℤ) * y' - (x' : ℤ) * y) =
      (m : ℤ) ^ 2 * ((y' : ℤ) ^ 2 - y ^ 2) := by
  have h1' : m ^ 2 + y ^ 2 + x ^ 2 = 3 * m * y * x := h1
  have h2' : m ^ 2 + y' ^ 2 + x' ^ 2 = 3 * m * y' * x' := h2
  have h1Z : (m : ℤ) ^ 2 + y ^ 2 + x ^ 2 = 3 * (m : ℤ) * y * x := by exact_mod_cast h1'
  have h2Z : (m : ℤ) ^ 2 + y' ^ 2 + x' ^ 2 = 3 * (m : ℤ) * y' * x' := by exact_mod_cast h2'
  linear_combination -(y' : ℤ) ^ 2 * h1Z + (y : ℤ) ^ 2 * h2Z

/-! ### 5. R2 的一部分:平方整除 c1(奇除数形式) -/

/-- **R2 的逐素数情形**:有序三元组 `(x, y, m)`、`(x', y', m)`、奇素数 `p ∣ m`,
若 `p ∣ xy' − x'y`,则 `p ∤ yy' − xx'`。

证明(笔记 §3 的同余计算):`p ∣ m` 给出 `p ∣ x² + y²`;`p ∣ xy' − x'y` 给出 `xy' ≡ x'y (mod p)`。
于是 `(yy' − xx')·x ≡ x'(y² − x²) ≡ 2x'y² (mod p)`,而 `p ∤ 2x'y²`(两两互素、`p ≠ 2`),
故 `p ∤ yy' − xx'`。 -/
lemma not_dvd_of_dvd_cross {x y m x' y' p : ℕ} (hx : 0 < x) (hxy : x ≤ y) (hym : y ≤ m)
    (hx' : 0 < x') (hx'y' : x' ≤ y') (hy'm : y' ≤ m)
    (h1 : IsMarkovTriple m y x) (h2 : IsMarkovTriple m y' x')
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hpm : p ∣ m)
    (hB : (p : ℤ) ∣ (x : ℤ) * y' - (x' : ℤ) * y) :
    ¬ (p : ℤ) ∣ (y : ℤ) * y' - (x : ℤ) * x' := by
  have hcop1 := pairwise_coprime hx hxy hym h1
  have hcop2 := pairwise_coprime hx' hx'y' hy'm h2
  have hpx : ¬ p ∣ x := fun h => (hp.coprime_iff_not_dvd.mp (hcop1.2.1.of_dvd_left hpm)) h
  have hpy : ¬ p ∣ y := fun h => (hp.coprime_iff_not_dvd.mp (hcop1.1.of_dvd_left hpm)) h
  have hpx' : ¬ p ∣ x' := fun h => (hp.coprime_iff_not_dvd.mp (hcop2.2.1.of_dvd_left hpm)) h
  have hpmZ : (p : ℤ) ∣ (m : ℤ) := Int.ofNat_dvd.mpr hpm
  have h1E : m ^ 2 + y ^ 2 + x ^ 2 = 3 * m * y * x := h1
  have hE : (m : ℤ) ^ 2 + (y : ℤ) ^ 2 + (x : ℤ) ^ 2 = 3 * (m : ℤ) * (y : ℤ) * (x : ℤ) := by
    exact_mod_cast h1E
  have hsum : (p : ℤ) ∣ (x : ℤ) ^ 2 + (y : ℤ) ^ 2 := by
    have ha : (p : ℤ) ∣ (m : ℤ) ^ 2 + (y : ℤ) ^ 2 + (x : ℤ) ^ 2 := by
      rw [hE]
      have hmul : 3 * (m : ℤ) * (y : ℤ) * (x : ℤ) = (x : ℤ) * ((y : ℤ) * (3 * (m : ℤ))) := by ring
      rw [hmul]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hpmZ 3) y) x
    have hb : (p : ℤ) ∣ (m : ℤ) ^ 2 := by
      have hsq : (m : ℤ) ^ 2 = (m : ℤ) * m := sq _
      rw [hsq]
      exact dvd_mul_of_dvd_left hpmZ _
    have hc := dvd_sub ha hb
    have hid : (m : ℤ) ^ 2 + (y : ℤ) ^ 2 + (x : ℤ) ^ 2 - (m : ℤ) ^ 2 = (x : ℤ) ^ 2 + (y : ℤ) ^ 2 := by
      ring
    rwa [hid] at hc
  have hkey : (p : ℤ) ∣ ((y : ℤ) * y' - (x : ℤ) * x') * (x : ℤ) - 2 * (x' : ℤ) * (y : ℤ) ^ 2 := by
    have hid : ((y : ℤ) * y' - (x : ℤ) * x') * (x : ℤ) - 2 * (x' : ℤ) * (y : ℤ) ^ 2 =
        (y : ℤ) * ((x : ℤ) * y' - (x' : ℤ) * y) - (x' : ℤ) * ((x : ℤ) ^ 2 + (y : ℤ) ^ 2) := by ring
    rw [hid]
    exact dvd_sub (dvd_mul_of_dvd_right hB y) (dvd_mul_of_dvd_right hsum x')
  intro hA
  have hAx : (p : ℤ) ∣ ((y : ℤ) * y' - (x : ℤ) * x') * (x : ℤ) := dvd_mul_of_dvd_left hA _
  have hdvd : (p : ℤ) ∣ 2 * (x' : ℤ) * (y : ℤ) ^ 2 := by
    have hc := dvd_sub hAx hkey
    have hid : ((y : ℤ) * y' - (x : ℤ) * x') * (x : ℤ) -
        (((y : ℤ) * y' - (x : ℤ) * x') * (x : ℤ) - 2 * (x' : ℤ) * (y : ℤ) ^ 2) =
        2 * (x' : ℤ) * (y : ℤ) ^ 2 := by ring
    rwa [hid] at hc
  have hmul : 2 * (x' : ℤ) * (y : ℤ) ^ 2 = 2 * ((x' : ℤ) * (y : ℤ) ^ 2) := by ring
  rw [hmul] at hdvd
  rcases Int.Prime.dvd_mul' hp hdvd with h2d | hx'y2
  · have h2N : p ∣ 2 := Int.ofNat_dvd.mp h2d
    have h12 : p = 1 ∨ p = 2 := (Nat.dvd_prime Nat.prime_two).mp h2N
    rcases h12 with h1 | h2
    · have h2le : 2 ≤ p := hp.two_le
      omega
    · exact hp2 h2
  · rcases Int.Prime.dvd_mul' hp hx'y2 with hx'd | hy2
    · exact hpx' (Int.ofNat_dvd.mp hx'd)
    · have hyN : p ∣ y := Int.ofNat_dvd.mp (Int.Prime.dvd_pow' hp hy2)
      exact hpy hyN

/-- **R2 c1(奇除数形式)**:有序三元组 `(x, y, m)`、`(x', y', m)` 交叉(`x' < x`、`y < y'`)时,
若 `R` 是 `m` 的**奇**除数且 `R ∣ xy' − x'y`,则 `R² ∣ xy' − x'y`。

笔记 §3 的 c1 取 `R` 为 `m̃` 中满足 `q ∣ xy' − x'y` 的素数幂之积(`R ∣ m̃ ∣ m`、`R` 奇、
`R ∣ B`),故本定理就是 c1。证明:由 (I2) `A'·B = m²C'` 得 `R² ∣ A'·B`;再由
`not_dvd_of_dvd_cross` 得 `R` 的每个素因子都不整除 `A'`,于是 `gcd(R, A') = 1`,约去 `A'`。 -/
theorem sq_dvd_cross {x y m x' y' R : ℕ} (hx : 0 < x) (hxy : x ≤ y) (hym : y ≤ m)
    (hx' : 0 < x') (hx'y' : x' ≤ y') (hy'm : y' ≤ m)
    (h1 : IsMarkovTriple m y x) (h2 : IsMarkovTriple m y' x')
    (hlt : x' < x) (hlt' : y < y')
    (hRodd : R % 2 = 1) (hR : R ∣ m) (hB : R ∣ x * y' - x' * y) :
    R ^ 2 ∣ x * y' - x' * y := by
  obtain ⟨hc1, hc2, _⟩ := no_mixed_sign hx' hxy hym h1 h2 hlt hlt'
  have hB_le : x' * y ≤ x * y' := le_of_lt hc2
  have hA_le : x * x' ≤ y * y' := by nlinarith
  have hC_le : x * y ≤ x' * y' := le_of_lt hc1
  have hAcast : ((y * y' - x * x' : ℕ) : ℤ) = (y : ℤ) * y' - (x : ℤ) * x' := by
    rw [Nat.cast_sub hA_le]; push_cast; ring
  have hBcast : ((x * y' - x' * y : ℕ) : ℤ) = (x : ℤ) * y' - (x' : ℤ) * y := by
    rw [Nat.cast_sub hB_le]; push_cast; ring
  have hCcast : ((x' * y' - x * y : ℕ) : ℤ) = (x' : ℤ) * y' - (x : ℤ) * y := by
    rw [Nat.cast_sub hC_le]; push_cast; ring
  have hF : (y * y' - x * x') * (x * y' - x' * y) = m ^ 2 * (x' * y' - x * y) := by
    have hZ : (((y * y' - x * x') * (x * y' - x' * y) : ℕ) : ℤ) =
        ((m ^ 2 * (x' * y' - x * y) : ℕ) : ℤ) := by
      push_cast
      rw [hAcast, hBcast, hCcast]
      exact frobenius_identity h1 h2
    exact Int.ofNat.inj hZ
  have hRm2 : R ^ 2 ∣ m ^ 2 := pow_dvd_pow_of_dvd hR 2
  have hAB : R ^ 2 ∣ (y * y' - x * x') * (x * y' - x' * y) := by
    rw [hF]
    exact dvd_mul_of_dvd_left hRm2 _
  have hcop : Nat.Coprime R (y * y' - x * x') := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    set p := (Nat.gcd R (y * y' - x * x')).minFac
    have hpp : Nat.Prime p := Nat.minFac_prime hne
    have hpR : p ∣ R := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
    have hpA : p ∣ y * y' - x * x' := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
    have hpm : p ∣ m := dvd_trans hpR hR
    have hp2 : p ≠ 2 := by
      intro heq
      have h2R : 2 ∣ R := heq ▸ hpR
      omega
    have hpB : p ∣ x * y' - x' * y := dvd_trans hpR hB
    have hpBZ : (p : ℤ) ∣ (x : ℤ) * y' - (x' : ℤ) * y := by
      rw [← hBcast]
      exact Int.ofNat_dvd.mpr hpB
    have hpAZ : (p : ℤ) ∣ (y : ℤ) * y' - (x : ℤ) * x' := by
      rw [← hAcast]
      exact Int.ofNat_dvd.mpr hpA
    exact not_dvd_of_dvd_cross hx hxy hym hx' hx'y' hy'm h1 h2 hpp hp2 hpm hpBZ hpAZ
  exact (hcop.pow_left 2).dvd_of_dvd_mul_left hAB

end MarkovUniqueness
