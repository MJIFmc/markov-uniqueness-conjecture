import MarkovUniqueness.Conjecture
import MarkovUniqueness.Collision
import MarkovUniqueness.Identity

/-!
# 碰撞间隙:核心恒等式与新界 G3

本文件形式化 `notes/attack-gap.md` §2 的 A4(核心间隙恒等式)与 §3 的 G2、G3、G9′、G10。

记号:笔记用升序 `(J₁, y₁, m)`、`(J₂, y₂, m)`(`J₁ < J₂ ≤ y₂ < y₁`),本仓库的降序写法是
`IsMarkovTriple m y x`、`IsMarkovTriple m y' x'`,其中 `x = J₁`、`x' = J₂`、`y = y₁`、`y' = y₂`。
于是笔记里的 `a = J₂ − J₁ = x − x'`、`b = y₁ − y₂ = y' − y`、`S_J = x + x'`、
`γ = J₁y₁ − J₂y₂ = x'y' − xy`。

| 本文件 | 笔记 | 陈述 |
| --- | --- | --- |
| `gap_core_identity_int` | A4 | `(x'y' − xy)(3m(x − x') + 2(y' − y)) = (x + x')((y' − y)² − (x − x')²)`(ℤ,只需两个 Markov 方程) |
| `gap_core_identity` | A4 | 同上(ℕ;假设保证减法不截断) |
| `gap_bound` | G3 前半 | `1 ≤ x'y' − xy` ⟹ `3m(x − x') + 2(y' − y) ≤ (2x − 1)((y' − y)² − (x − x')²)` |
| `window_three` | G10 | `3 ≤ m` ⟹ `x²(3m − 2) ≤ m² → 3x² ≤ m` |
| `gap_sq_bound` | G3 后半 | `4((y' − y)² − (x − x')²)² ≥ 27(x − x')²m` |
| `gap_ge_two` | G2 | `3 ≤ m` ⟹ `y' − y ≥ x − x' + 2`(笔记写的是 `5 ≤ m`,这里得到更弱的假设) |
| `window_defect_bound` | G9′ | `18mJ ≤ (m − 3J²)(6m − 4) + 6J + 7m` |

全部定理都是完整证明:没有未证占位符,没有自定义公理声明,也不依赖编译器信任的判定。
-/

namespace MarkovUniqueness

/-! ### 1. 核心间隙恒等式(A4) -/

/-- Markov 方程的正整数解的最大元 `m` 必为正(`x > 0`)。 -/
lemma one_le_max {x y m : ℕ} (hx : 0 < x) (h : IsMarkovTriple m y x) : 1 ≤ m := by
  by_contra h0
  have hm0 : m = 0 := by omega
  have h' : m ^ 2 + y ^ 2 + x ^ 2 = 3 * m * y * x := h
  rw [hm0] at h'
  simp at h'
  have hx2 : x ^ 2 = 0 := by nlinarith
  have hx0 : x = 0 := (Nat.pow_eq_zero.mp hx2).1
  omega

/-- **A4(核心间隙恒等式,ℤ 形式)**:两个共用最大元 `m` 的 Markov 方程解 `(x, y, m)`、`(x', y', m)`
满足 `(x'y' − xy)(3m(x − x') + 2(y' − y)) = (x + x')( (y' − y)² − (x − x')² )`。

只用到两个 Markov 方程,不要求有序。两边之差恒等于 `(x − x')·(P₁ − P₂)`(`Pᵢ` 是两个方程的
左端减右端);等价地,它由 `Identity.gap_relation`(A1)与恒等式
`2(x'y' − xy) = (x + x')(y' − y) − (x − x')(y + y')` 推出。 -/
theorem gap_core_identity_int {x y m x' y' : ℕ} (h1 : IsMarkovTriple m y x)
    (h2 : IsMarkovTriple m y' x') :
    ((x' : ℤ) * y' - (x : ℤ) * y) * (3 * (m : ℤ) * ((x : ℤ) - x') + 2 * ((y' : ℤ) - y)) =
      ((x : ℤ) + x') * (((y' : ℤ) - y) ^ 2 - ((x : ℤ) - x') ^ 2) := by
  have h1' : m ^ 2 + y ^ 2 + x ^ 2 = 3 * m * y * x := h1
  have h2' : m ^ 2 + y' ^ 2 + x' ^ 2 = 3 * m * y' * x' := h2
  have h1Z : (m : ℤ) ^ 2 + y ^ 2 + x ^ 2 = 3 * (m : ℤ) * y * x := by exact_mod_cast h1'
  have h2Z : (m : ℤ) ^ 2 + y' ^ 2 + x' ^ 2 = 3 * (m : ℤ) * y' * x' := by exact_mod_cast h2'
  linear_combination ((x : ℤ) - x') * h1Z - ((x : ℤ) - x') * h2Z

/-- **A4(核心间隙恒等式,ℕ 形式)**:`x' < x`、`y < y'`、`xy ≤ x'y'` 时
`(x'y' − xy)(3m(x − x') + 2(y' − y)) = (x + x')((y' − y)² − (x − x')²)`。

ℕ 减法不截断这一点**不是**额外假设:由 ℤ 形式的恒等式,左端 `≥ 0`,故右端
`(x + x')((y' − y)² − (x − x')²) ≥ 0`,而 `x + x' > 0`,于是 `(y' − y)² ≥ (x − x')²`,
即 `x − x' ≤ y' − y`。 -/
theorem gap_core_identity {x y m x' y' : ℕ} (h1 : IsMarkovTriple m y x) (h2 : IsMarkovTriple m y' x')
    (hxx' : x' < x) (hyy' : y < y') (hγ : x * y ≤ x' * y') :
    (x' * y' - x * y) * (3 * m * (x - x') + 2 * (y' - y)) =
      (x + x') * ((y' - y) ^ 2 - (x - x') ^ 2) := by
  have hZ := gap_core_identity_int h1 h2
  set a : ℤ := (x : ℤ) - x'
  set b : ℤ := (y' : ℤ) - y
  set γ : ℤ := (x' : ℤ) * y' - (x : ℤ) * y
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  have hγZ : 0 ≤ γ := by
    have : (x : ℤ) * y ≤ (x' : ℤ) * y' := by exact_mod_cast hγ
    linarith
  have hm : 1 ≤ m := one_le_max (by omega : 0 < x) h1
  have hmZ : (1 : ℤ) ≤ m := by exact_mod_cast hm
  have hfac : 0 < 3 * (m : ℤ) * a + 2 * b := by nlinarith
  have hS : 0 < (x : ℤ) + x' := by omega
  have hR : 0 ≤ ((x : ℤ) + x') * (b ^ 2 - a ^ 2) := by
    have hL : 0 ≤ γ * (3 * (m : ℤ) * a + 2 * b) := mul_nonneg hγZ (le_of_lt hfac)
    linarith
  have hD : 0 ≤ b ^ 2 - a ^ 2 := by
    by_contra hneg
    have hneg' : b ^ 2 - a ^ 2 < 0 := lt_of_not_ge hneg
    have : ((x : ℤ) + x') * (b ^ 2 - a ^ 2) < 0 := mul_neg_of_pos_of_neg hS hneg'
    linarith
  have hab : a ≤ b := by nlinarith
  have habN : x - x' ≤ y' - y := by omega
  have hsq : (x - x') ^ 2 ≤ (y' - y) ^ 2 := Nat.pow_le_pow_left habN 2
  have hgoal : (((x' * y' - x * y) * (3 * m * (x - x') + 2 * (y' - y)) : ℕ) : ℤ) =
      (((x + x') * ((y' - y) ^ 2 - (x - x') ^ 2) : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub (le_of_lt hxx'), Nat.cast_sub (le_of_lt hyy'), Nat.cast_sub hγ,
      Nat.cast_sub hsq]
    exact hZ
  exact Int.ofNat.inj hgoal

/-- **A4(交叉配置)**:交叉配置 `0 < x' < x ≤ y < y'`、`y ≤ m` 下 `gap_core_identity` 的假设
`xy ≤ x'y'` 由 `Identity.no_mixed_sign` 给出。 -/
theorem gap_core_identity_cross {x y m x' y' : ℕ} (hx' : 0 < x') (hxy : x ≤ y) (hym : y ≤ m)
    (h1 : IsMarkovTriple m y x) (h2 : IsMarkovTriple m y' x') (hxx' : x' < x) (hyy' : y < y') :
    (x' * y' - x * y) * (3 * m * (x - x') + 2 * (y' - y)) =
      (x + x') * ((y' - y) ^ 2 - (x - x') ^ 2) :=
  gap_core_identity h1 h2 hxx' hyy' (le_of_lt (no_mixed_sign hx' hxy hym h1 h2 hxx' hyy').1)

/-! ### 2. 间隙界 G3(前半) -/

/-- **G3(前半)**:`γ = x'y' − xy ≥ 1` 时
`3m(x − x') + 2(y' − y) ≤ (2x − 1)((y' − y)² − (x − x')²)`。

由 A4:`3m(x − x') + 2(y' − y) ≤ γ·(3m(x − x') + 2(y' − y)) = (x + x')((y' − y)² − (x − x')²)`,
再用 `x + x' ≤ 2x − 1`。 -/
theorem gap_bound {x y m x' y' : ℕ} (h1 : IsMarkovTriple m y x) (h2 : IsMarkovTriple m y' x')
    (hxx' : x' < x) (hyy' : y < y') (hγ : 1 ≤ x' * y' - x * y) :
    3 * m * (x - x') + 2 * (y' - y) ≤ (2 * x - 1) * ((y' - y) ^ 2 - (x - x') ^ 2) := by
  have hle : x * y ≤ x' * y' := by omega
  have hid := gap_core_identity h1 h2 hxx' hyy' hle
  set a := x - x'
  set b := y' - y
  set D := b ^ 2 - a ^ 2
  have hmul : 3 * m * a + 2 * b ≤ (x' * y' - x * y) * (3 * m * a + 2 * b) := by
    calc 3 * m * a + 2 * b = 1 * (3 * m * a + 2 * b) := (one_mul _).symm
      _ ≤ (x' * y' - x * y) * (3 * m * a + 2 * b) := Nat.mul_le_mul_right _ hγ
  have hS : x + x' ≤ 2 * x - 1 := by omega
  calc 3 * m * a + 2 * b
      ≤ (x' * y' - x * y) * (3 * m * a + 2 * b) := hmul
    _ = (x + x') * D := hid
    _ ≤ (2 * x - 1) * D := Nat.mul_le_mul_right D hS

/-! ### 3. 窗口的加强整数形式(G10) -/

/-- **G10(加强)**:小解界 `x²(3m − 2) ≤ m²` 在 `3 ≤ m` 时蕴含 `3x² ≤ m`
(`Identity.small_window_int` 只给 `3x² ≤ m + 1`)。

若 `3x² ≥ m + 1`,则 `3·x²(3m − 2) ≥ (m + 1)(3m − 2) = 3m² + m − 2 > 3m²`。 -/
theorem window_three {m x : ℕ} (hm : 3 ≤ m) (h : x ^ 2 * (3 * m - 2) ≤ m ^ 2) :
    3 * x ^ 2 ≤ m := by
  by_contra hlt
  have hx : m + 1 ≤ 3 * x ^ 2 := by omega
  have hxZ : (m : ℤ) + 1 ≤ 3 * (x : ℤ) ^ 2 := by exact_mod_cast hx
  have hZ : (x : ℤ) ^ 2 * (3 * (m : ℤ) - 2) ≤ (m : ℤ) ^ 2 := by
    have h' : ((x ^ 2 * (3 * m - 2) : ℕ) : ℤ) ≤ ((m ^ 2 : ℕ) : ℤ) := by exact_mod_cast h
    have hcast : ((x ^ 2 * (3 * m - 2) : ℕ) : ℤ) = (x : ℤ) ^ 2 * (3 * (m : ℤ) - 2) := by
      push_cast [Nat.cast_sub (by omega : 2 ≤ 3 * m)]; ring
    rw [hcast, Nat.cast_pow] at h'
    exact h'
  have hmZ : (3 : ℤ) ≤ m := by exact_mod_cast hm
  have hnn : 0 ≤ 3 * (m : ℤ) - 2 := by omega
  have hmul : ((m : ℤ) + 1) * (3 * (m : ℤ) - 2) ≤ 3 * (x : ℤ) ^ 2 * (3 * (m : ℤ) - 2) :=
    mul_le_mul_of_nonneg_right hxZ hnn
  have hid : ((m : ℤ) + 1) * (3 * (m : ℤ) - 2) = 3 * (m : ℤ) ^ 2 + (m : ℤ) - 2 := by ring
  linarith

/-! ### 4. 间隙界 G3(后半,平方形式) -/

/-- **G3(后半,平方形式)**:在 `gap_bound` 的假设与窗口整数形式 `3x² ≤ m` 下
`27(x − x')²m ≤ 4((y' − y)² − (x − x')²)²`
(实数形式:`(y' − y)² − (x − x')² ≥ (3√3/2)(x − x')√m`)。

记 `a = x − x'`、`D = (y' − y)² − (x − x')²`、`P = (2x − 1)²`。由 `gap_bound` 有
`3ma ≤ (2x − 1)D`,平方得 `9m²a² ≤ PD²`;又 `P ≤ 4x²`(x ≥ 1)与 `3x² ≤ m` 给出 `3P ≤ 4m`,
故 `27m²a² ≤ 3PD² ≤ 4mD²`,约去 `m > 0`。 -/
theorem gap_sq_bound {x y m x' y' : ℕ} (h1 : IsMarkovTriple m y x) (h2 : IsMarkovTriple m y' x')
    (hxx' : x' < x) (hyy' : y < y') (hγ : 1 ≤ x' * y' - x * y) (hwin : 3 * x ^ 2 ≤ m) :
    27 * (x - x') ^ 2 * m ≤ 4 * ((y' - y) ^ 2 - (x - x') ^ 2) ^ 2 := by
  set a := x - x'
  set D := (y' - y) ^ 2 - (x - x') ^ 2
  have hx : 1 ≤ x := by omega
  have hgb : 3 * m * a + 2 * (y' - y) ≤ (2 * x - 1) * D := gap_bound h1 h2 hxx' hyy' hγ
  have hA : 3 * m * a ≤ (2 * x - 1) * D :=
    le_trans (Nat.le_add_right (3 * m * a) (2 * (y' - y))) hgb
  have hA2 : (3 * m * a) ^ 2 ≤ ((2 * x - 1) * D) ^ 2 := Nat.pow_le_pow_left hA 2
  have hP : (2 * x - 1) ^ 2 ≤ 4 * x ^ 2 := by
    calc (2 * x - 1) ^ 2 ≤ (2 * x) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 4 * x ^ 2 := by ring
  have hB : 3 * (2 * x - 1) ^ 2 ≤ 4 * m := by
    calc 3 * (2 * x - 1) ^ 2 ≤ 3 * (4 * x ^ 2) := Nat.mul_le_mul_left 3 hP
      _ = 4 * (3 * x ^ 2) := by ring
      _ ≤ 4 * m := Nat.mul_le_mul_left 4 hwin
  have hC : 27 * m ^ 2 * a ^ 2 ≤ 3 * ((2 * x - 1) ^ 2 * D ^ 2) := by
    calc 27 * m ^ 2 * a ^ 2 = 3 * (3 * m * a) ^ 2 := by ring
      _ ≤ 3 * ((2 * x - 1) * D) ^ 2 := Nat.mul_le_mul_left 3 hA2
      _ = 3 * ((2 * x - 1) ^ 2 * D ^ 2) := by ring
  have hD' : 3 * ((2 * x - 1) ^ 2 * D ^ 2) ≤ 4 * m * D ^ 2 := by
    calc 3 * ((2 * x - 1) ^ 2 * D ^ 2) = (3 * (2 * x - 1) ^ 2) * D ^ 2 := by ring
      _ ≤ (4 * m) * D ^ 2 := Nat.mul_le_mul_right (D ^ 2) hB
      _ = 4 * m * D ^ 2 := by ring
  have hE : m * (27 * a ^ 2 * m) ≤ m * (4 * D ^ 2) := by
    calc m * (27 * a ^ 2 * m) = 27 * m ^ 2 * a ^ 2 := by ring
      _ ≤ 3 * ((2 * x - 1) ^ 2 * D ^ 2) := hC
      _ ≤ 4 * m * D ^ 2 := hD'
      _ = m * (4 * D ^ 2) := by ring
  have hm : 0 < m := lt_of_lt_of_le (by nlinarith : 0 < 3 * x ^ 2) hwin
  exact Nat.le_of_mul_le_mul_left hE hm

/-- `gap_sq_bound` 的窗口形式:只假设小解界 `x²(3m − 2) ≤ m²` 与 `3 ≤ m`。 -/
theorem gap_sq_bound_of_window {x y m x' y' : ℕ} (h1 : IsMarkovTriple m y x)
    (h2 : IsMarkovTriple m y' x') (hxx' : x' < x) (hyy' : y < y') (hγ : 1 ≤ x' * y' - x * y)
    (hm : 3 ≤ m) (hwin : x ^ 2 * (3 * m - 2) ≤ m ^ 2) :
    27 * (x - x') ^ 2 * m ≤ 4 * ((y' - y) ^ 2 - (x - x') ^ 2) ^ 2 :=
  gap_sq_bound h1 h2 hxx' hyy' hγ (window_three hm hwin)

/-- `gap_sq_bound_of_window` 的交叉配置形式:`1 ≤ x'y' − xy` 由 `Identity.no_mixed_sign` 给出。 -/
theorem gap_sq_bound_cross {x y m x' y' : ℕ} (hx' : 0 < x') (hxy : x ≤ y) (hym : y ≤ m)
    (h1 : IsMarkovTriple m y x) (h2 : IsMarkovTriple m y' x') (hxx' : x' < x) (hyy' : y < y')
    (hm : 3 ≤ m) (hwin : x ^ 2 * (3 * m - 2) ≤ m ^ 2) :
    27 * (x - x') ^ 2 * m ≤ 4 * ((y' - y) ^ 2 - (x - x') ^ 2) ^ 2 := by
  have hγ : 1 ≤ x' * y' - x * y := by
    have := (no_mixed_sign hx' hxy hym h1 h2 hxx' hyy').1
    omega
  exact gap_sq_bound_of_window h1 h2 hxx' hyy' hγ hm hwin

/-! ### 5. 最小间隙 `b = a + 1` 不可能(G2) -/

/-- **G2**:`3 ≤ m`、小解界 `x²(3m − 2) ≤ m²` 与 `1 ≤ x'y' − xy` 时
`x − x' + 2 ≤ y' − y`(笔记的陈述是 `5 ≤ m`;这里 `3 ≤ m` 就够)。

`Identity.gap_gt_nat` 给出 `x − x' < y' − y`。若 `y' − y = x − x' + 1`,记 `a = x − x'`,
则 `gap_bound` 给出 `(2x − 1)(2a + 1) ≥ 3ma + 2(a + 1)`;而 `3x² ≤ m`、`x ≥ 1`、`a ≥ 1` 给出
`3ma + 2(a + 1) − (2x − 1)(2a + 1) ≥ (3ma − 9x²a) + (x − 1)(9xa + 5a − 2) + 9a + 1 > 0`,矛盾。 -/
theorem gap_ge_two {x y m x' y' : ℕ} (h1 : IsMarkovTriple m y x) (h2 : IsMarkovTriple m y' x')
    (hxx' : x' < x) (hxy : x ≤ y) (hyy' : y < y') (hγ : 1 ≤ x' * y' - x * y)
    (hm : 3 ≤ m) (hwin : x ^ 2 * (3 * m - 2) ≤ m ^ 2) :
    x - x' + 2 ≤ y' - y := by
  set a := x - x'
  set b := y' - y
  have hab : a < b := gap_gt_nat (by omega) h1 h2 hxx' hxy hyy'
  by_contra hlt
  have hbeq : b = a + 1 := by omega
  have hgb : 3 * m * a + 2 * b ≤ (2 * x - 1) * (b ^ 2 - a ^ 2) := gap_bound h1 h2 hxx' hyy' hγ
  have hD : b ^ 2 - a ^ 2 = 2 * a + 1 := by
    rw [hbeq]
    have hsq : (a + 1) ^ 2 = a ^ 2 + (2 * a + 1) := by ring
    rw [hsq, Nat.add_sub_cancel_left]
  rw [hD, hbeq] at hgb
  have hx : 1 ≤ x := by omega
  have ha : 1 ≤ a := by omega
  have hw : 3 * x ^ 2 ≤ m := window_three hm hwin
  have key : (2 * (x : ℤ) - 1) * (2 * (a : ℤ) + 1) < 3 * (m : ℤ) * a + 2 * ((a : ℤ) + 1) := by
    have hwZ : 3 * (x : ℤ) ^ 2 ≤ m := by exact_mod_cast hw
    have hxZ : (1 : ℤ) ≤ x := by exact_mod_cast hx
    have haZ : (1 : ℤ) ≤ a := by exact_mod_cast ha
    have hfac1 : 0 ≤ ((x : ℤ) - 1) * (9 * (x : ℤ) * a + 5 * a - 2) :=
      mul_nonneg (by linarith) (by nlinarith)
    have hfac2 : 0 ≤ 3 * (m : ℤ) * a - 9 * (x : ℤ) ^ 2 * a := by nlinarith
    have hid : 3 * (m : ℤ) * a + 2 * ((a : ℤ) + 1) - (2 * (x : ℤ) - 1) * (2 * (a : ℤ) + 1) =
        (3 * (m : ℤ) * a - 9 * (x : ℤ) ^ 2 * a) +
          (((x : ℤ) - 1) * (9 * (x : ℤ) * a + 5 * a - 2) + (9 * (a : ℤ) + 1)) := by ring
    linarith
  have hgbZ : 3 * (m : ℤ) * a + 2 * ((a : ℤ) + 1) ≤ (2 * (x : ℤ) - 1) * (2 * (a : ℤ) + 1) := by
    zify [show 1 ≤ 2 * x by omega, show 1 ≤ 2 * a by omega] at hgb
    exact hgb
  linarith

/-- `gap_ge_two` 的交叉配置形式:`1 ≤ x'y' − xy` 由 `Identity.no_mixed_sign` 给出。 -/
theorem gap_ge_two_cross {x y m x' y' : ℕ} (hx' : 0 < x') (hxy : x ≤ y) (hym : y ≤ m)
    (h1 : IsMarkovTriple m y x) (h2 : IsMarkovTriple m y' x') (hxx' : x' < x) (hyy' : y < y')
    (hm : 3 ≤ m) (hwin : x ^ 2 * (3 * m - 2) ≤ m ^ 2) :
    x - x' + 2 ≤ y' - y := by
  have hγ : 1 ≤ x' * y' - x * y := by
    have := (no_mixed_sign hx' hxy hym h1 h2 hxx' hyy').1
    omega
  exact gap_ge_two h1 h2 hxx' hxy hyy' hγ hm hwin

/-! ### 6. 窗口亏损 `e = m − 3J²` 的下界(G9′) -/

/-- **G9′(窗口亏损下界)**:对任一窗口解 `(J, y, m)`(`1 ≤ J ≤ y`、`2y ≤ m`、`3 ≤ m`、小解界
`J²(3m − 2) ≤ m²`)有 `18mJ ≤ (m − 3J²)(6m − 4) + 6J + 7m`,
即笔记的 `e(6m − 4) ≥ 18mJ − 6J − 7m`(`e = m − 3J²`;这里把右端写成不截断的等价形式)。

证明(笔记 §3):B4 `me + 2J² = (y − J)((3m − 1)J − y)`;`y − J ≥ 1`(若 `y = J`,则
`me + 2J² = 0`,与 `m ≥ 3`、`e ≥ 0`、`J ≥ 1` 矛盾),`(3m − 1)J − y ≥ 0`,
故 `me + 2J² ≥ (3m − 1)J − y ≥ (3m − 1)J − m/2`;乘 6 并代入 `12J² = 4(m − e)`。 -/
theorem window_defect_bound {J y m : ℕ} (hm : 3 ≤ m) (hJ : 1 ≤ J) (hJy : J ≤ y) (hy : 2 * y ≤ m)
    (h : IsMarkovTriple m y J) (hwin : J ^ 2 * (3 * m - 2) ≤ m ^ 2) :
    18 * m * J ≤ (m - 3 * J ^ 2) * (6 * m - 4) + 6 * J + 7 * m := by
  have hw : 3 * J ^ 2 ≤ m := window_three hm hwin
  have h' : m ^ 2 + y ^ 2 + J ^ 2 = 3 * m * y * J := h
  have hZ : (m : ℤ) ^ 2 + (y : ℤ) ^ 2 + (J : ℤ) ^ 2 = 3 * (m : ℤ) * (y : ℤ) * (J : ℤ) := by
    exact_mod_cast h'
  have hB4 : ((y : ℤ) - J) * ((3 * (m : ℤ) - 1) * J - y) =
      (m : ℤ) * ((m : ℤ) - 3 * (J : ℤ) ^ 2) + 2 * (J : ℤ) ^ 2 := by
    linear_combination -hZ
  have hmZ : (3 : ℤ) ≤ m := by exact_mod_cast hm
  have hJZ : (1 : ℤ) ≤ J := by exact_mod_cast hJ
  have hyZ : 2 * (y : ℤ) ≤ m := by exact_mod_cast hy
  have hJyZ : (J : ℤ) ≤ y := by exact_mod_cast hJy
  have he : 0 ≤ (m : ℤ) - 3 * (J : ℤ) ^ 2 := by
    have hwZ : (3 : ℤ) * (J : ℤ) ^ 2 ≤ m := by exact_mod_cast hw
    linarith
  have hdiff : 1 ≤ (y : ℤ) - J := by
    by_contra hle
    have heq : (y : ℤ) - J = 0 := by omega
    have hpos : 0 < (m : ℤ) * ((m : ℤ) - 3 * (J : ℤ) ^ 2) + 2 * (J : ℤ) ^ 2 := by nlinarith
    have hzero : ((y : ℤ) - J) * ((3 * (m : ℤ) - 1) * J - y) = 0 := by rw [heq]; ring
    linarith
  have hB0 : 0 ≤ (3 * (m : ℤ) - 1) * J - y := by nlinarith
  have hB1 : (3 * (m : ℤ) - 1) * J - y ≤ ((y : ℤ) - J) * ((3 * (m : ℤ) - 1) * J - y) := by
    calc (3 * (m : ℤ) - 1) * J - y = 1 * ((3 * (m : ℤ) - 1) * J - y) := (one_mul _).symm
      _ ≤ ((y : ℤ) - J) * ((3 * (m : ℤ) - 1) * J - y) := mul_le_mul_of_nonneg_right hdiff hB0
  have hB2 : 2 * (3 * (m : ℤ) - 1) * J - m ≤ 2 * ((3 * (m : ℤ) - 1) * J - y) := by linarith
  have hstep : 3 * (2 * (3 * (m : ℤ) - 1) * J - m) ≤
      6 * ((m : ℤ) * ((m : ℤ) - 3 * (J : ℤ) ^ 2) + 2 * (J : ℤ) ^ 2) := by
    have hmid : 3 * (2 * ((3 * (m : ℤ) - 1) * J - y)) ≤
        6 * (((y : ℤ) - J) * ((3 * (m : ℤ) - 1) * J - y)) := by linarith
    linarith
  have hid : 6 * ((m : ℤ) * ((m : ℤ) - 3 * (J : ℤ) ^ 2) + 2 * (J : ℤ) ^ 2) =
      ((m : ℤ) - 3 * (J : ℤ) ^ 2) * (6 * (m : ℤ) - 4) + 4 * m := by ring
  have hgoal : 18 * (m : ℤ) * J ≤
      ((m : ℤ) - 3 * (J : ℤ) ^ 2) * (6 * (m : ℤ) - 4) + 6 * J + 7 * m := by linarith
  have hfinal : ((18 * m * J : ℕ) : ℤ) ≤
      (((m - 3 * J ^ 2) * (6 * m - 4) + 6 * J + 7 * m : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub hw, Nat.cast_sub (by omega : 4 ≤ 6 * m)]
    exact hgoal
  exact_mod_cast hfinal

/-- `window_defect_bound` 的有序三元组形式:`0 < J ≤ y ≤ m` 时 `2y ≤ m` 由
`Collision.middle_le_half_max` 给出。 -/
theorem window_defect_bound_of_ordered {J y m : ℕ} (hJ : 0 < J) (hJy : J ≤ y) (hym : y ≤ m)
    (h : IsMarkovTriple m y J) (hm : 3 ≤ m) (hwin : J ^ 2 * (3 * m - 2) ≤ m ^ 2) :
    18 * m * J ≤ (m - 3 * J ^ 2) * (6 * m - 4) + 6 * J + 7 * m :=
  window_defect_bound hm hJ hJy (middle_le_half_max hJ hJy hym h (by omega)) h hwin

/-- 笔记的截断减法写法 `(m − 3J²)(6m − 4) ≥ 18mJ − 6J − 7m`(右端在 ℕ 里是截断减法,
在 `window_defect_bound` 的假设下右端其实非负,所以两种写法等价)。 -/
theorem window_defect_bound_sub {J y m : ℕ} (hm : 3 ≤ m) (hJ : 1 ≤ J) (hJy : J ≤ y)
    (hy : 2 * y ≤ m) (h : IsMarkovTriple m y J) (hwin : J ^ 2 * (3 * m - 2) ≤ m ^ 2) :
    18 * m * J - 6 * J - 7 * m ≤ (m - 3 * J ^ 2) * (6 * m - 4) := by
  have := window_defect_bound hm hJ hJy hy h hwin
  omega

end MarkovUniqueness
