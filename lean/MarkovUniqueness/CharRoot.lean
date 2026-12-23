import MarkovUniqueness.Collision
import MarkovUnicity.Basic

/-!
# 特征根:存在唯一、有向根与父→子递推

本文件对应 `notes/attack-interval.md` §2 的形式化(任务 task-21),分四部分:

1. `IsCharRoot'`:本仓库降序形式(`c ≤ b ≤ a`,`a` 为最大数)下的特征根,
   以及存在唯一性(直接引用 `MarkovUnicity` 已核验的 `markov_exists_charRoot` /
   `markov_charRoot_unique`,换算 `(x, y, z) ↔ (c, b, a)`)。
2. **有向根** `IsOrientedRoot x y z ρ`(`0 < ρ < z` 且 `x ≡ ρ·y [MOD z]`,升序写法):
   唯一性、`ρ² ≡ −1`、与特征根的关系 `u = ρ` 或 `u = z − ρ`。
3. **父→子递推**(笔记 §2.2 引理 1、§2.3 引理 2 的 (2.1),整数形式):
   子节点 `(x, z, 3xz − y)` 的有向根 `v` 满足 `z·v = ρ·(3xz − y) + x`;
   子节点 `(y, z, 3yz − x)` 的有向根 `v` 满足 `z·v = (z − ρ)·(3yz − x) + y`
   (即笔记的 `τ(T_a) = τ(T) + s/(y·w_a)`、`τ(T_b) = 1 − τ(T) + m/(y·w_b)`)。
   以及特征根在子节点处的取值(`charRoot_left_child` / `charRoot_right_child`)。
4. **陈述对齐**:精确区间界的多项式形式与实数形式等价;基例 `(1, 2, 5)`;
   目标陈述 `CharRootIntervalBound` / `CharRootRationalBound`(仅作为命题定义,
   本文件**没有证明**它们,见文末说明)。
5. **半边传播**(朝 (d) 的部分结果):`F(ρ, z) < 0 ⟹ F(v, w) < 0`,其中
   `F(P, Z) = P² − 3PZ + Z²`,`v` 是由父有向根 `ρ` 直接构造的子有向根。

全部定理都是完整证明:没有未证占位符,没有自定义公理声明,也不依赖编译器信任的判定。
-/

namespace MarkovUniqueness

/-! ## 1. 特征根(本仓库降序形式) -/

/-- 特征根,本仓库降序形式(`0 < c ≤ b ≤ a`,`a` 是最大数):
`0 < 2u < a`、`u² ≡ −1 [MOD a]`,且 `c ≡ u·b [MOD a]` 或 `b ≡ u·c [MOD a]`。
(与 `MarkovUnicity.IsCharRoot` 的升序写法 `(x, y, z) ↔ (c, b, a)` 对应;
ℤ 形式的 `u² + 1 ≡ 0 [ZMOD a]` 见 `isCharRoot'_sq_int`。) -/
def IsCharRoot' (a b c u : ℕ) : Prop :=
  0 < c ∧ c ≤ b ∧ b ≤ a ∧ 0 < 2 * u ∧ 2 * u < a ∧ u ^ 2 + 1 ≡ 0 [MOD a] ∧
    (c ≡ u * b [MOD a] ∨ b ≡ u * c [MOD a])

/-- 与 `MarkovUnicity.IsCharRoot`(升序)的换算。 -/
theorem isCharRoot'_iff_upstream {a b c u : ℕ} :
    IsCharRoot' a b c u ↔ 0 < c ∧ c ≤ b ∧ b ≤ a ∧ MarkovUnicity.IsCharRoot c b a u := by
  unfold IsCharRoot' MarkovUnicity.IsCharRoot
  constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩ <;> exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- 特征根存在(降序形式),由 `MarkovUnicity.markov_exists_charRoot` 得到。 -/
theorem exists_isCharRoot' {a b c : ℕ} (hc : 0 < c) (hcb : c ≤ b) (hba : b ≤ a)
    (h : IsMarkovTriple a b c) (ha : 5 ≤ a) : ∃ u, IsCharRoot' a b c u := by
  obtain ⟨u, hu⟩ := MarkovUnicity.markov_exists_charRoot (isMarkovTriple_upstream hc hcb hba h) ha
  exact ⟨u, isCharRoot'_iff_upstream.mpr ⟨hc, hcb, hba, hu⟩⟩

/-- 特征根唯一(降序形式),由 `MarkovUnicity.markov_charRoot_unique` 得到。 -/
theorem isCharRoot'_unique {a b c u₁ u₂ : ℕ} (hc : 0 < c) (hcb : c ≤ b) (hba : b ≤ a)
    (h : IsMarkovTriple a b c) (hu₁ : IsCharRoot' a b c u₁) (hu₂ : IsCharRoot' a b c u₂) :
    u₁ = u₂ :=
  MarkovUnicity.markov_charRoot_unique (isMarkovTriple_upstream hc hcb hba h)
    (isCharRoot'_iff_upstream.mp hu₁).2.2.2 (isCharRoot'_iff_upstream.mp hu₂).2.2.2

/-- 特征根存在且唯一(降序形式)。 -/
theorem existsUnique_isCharRoot' {a b c : ℕ} (hc : 0 < c) (hcb : c ≤ b) (hba : b ≤ a)
    (h : IsMarkovTriple a b c) (ha : 5 ≤ a) : ∃! u, IsCharRoot' a b c u := by
  obtain ⟨u, hu⟩ := exists_isCharRoot' hc hcb hba h ha
  exact ⟨u, hu, fun u' hu' => isCharRoot'_unique hc hcb hba h hu' hu⟩

/-- `u² + 1 ≡ 0 [MOD a]` 的 ℤ 形式。 -/
theorem isCharRoot'_sq_int {a b c u : ℕ} (hu : IsCharRoot' a b c u) :
    ((u : ℤ) ^ 2 + 1) ≡ 0 [ZMOD a] := by
  have h : u ^ 2 + 1 ≡ 0 [MOD a] := hu.2.2.2.2.2.1
  exact_mod_cast h

/-! ## 2. 有向根 -/

/-- 有向根(笔记 §2.1(c),升序写法):`0 < ρ < z` 且 `x ≡ ρ·y [MOD z]`。 -/
def IsOrientedRoot (x y z ρ : ℕ) : Prop := 0 < ρ ∧ ρ < z ∧ x ≡ ρ * y [MOD z]

/-- 有向根唯一(用两两互素)。 -/
theorem orientedRoot_unique {x y z ρ₁ ρ₂ : ℕ} (h : MarkovUnicity.IsMarkovTriple x y z)
    (h₁ : IsOrientedRoot x y z ρ₁) (h₂ : IsOrientedRoot x y z ρ₂) : ρ₁ = ρ₂ := by
  obtain ⟨_, _, hyz⟩ := MarkovUnicity.markov_pairwise_coprime h
  rcases h₁ with ⟨h11, h12, h13⟩
  rcases h₂ with ⟨h21, h22, h23⟩
  have hm : ρ₁ * y ≡ ρ₂ * y [MOD z] := h13.symm.trans h23
  have hdvd : (z : ℤ) ∣ ((ρ₁ : ℤ) - ρ₂) * y := by
    have hZ : ((ρ₁ * y : ℕ) : ℤ) ≡ ((ρ₂ * y : ℕ) : ℤ) [ZMOD z] := by exact_mod_cast hm
    rw [Int.modEq_iff_dvd] at hZ
    obtain ⟨k, hk⟩ := hZ
    refine ⟨-k, ?_⟩
    push_cast at hk ⊢
    linarith
  have hcp : IsCoprime (z : ℤ) (y : ℤ) := hyz.symm.isCoprime
  obtain ⟨k, hk⟩ := hcp.dvd_of_dvd_mul_right hdvd
  have hzpos : (0 : ℤ) < z := by omega
  have hdiff₁ : -z < (ρ₁ : ℤ) - ρ₂ := by omega
  have hdiff₂ : (ρ₁ : ℤ) - ρ₂ < z := by omega
  have hk0 : k = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : k ≤ -1 := by omega
      have hzk : z * k ≤ -z := by nlinarith
      linarith
    · have : 1 ≤ k := by omega
      have hzk : z ≤ z * k := by nlinarith
      linarith
  rw [hk0, mul_zero] at hk
  have h0 : (ρ₁ : ℤ) = ρ₂ := by linarith
  exact_mod_cast h0

/-- 有向根满足 `ρ² ≡ −1 [MOD z]`(笔记 §2.1(c))。 -/
theorem orientedRoot_sq {x y z ρ : ℕ} (h : MarkovUnicity.IsMarkovTriple x y z)
    (hρ : IsOrientedRoot x y z ρ) : ρ ^ 2 + 1 ≡ 0 [MOD z] := by
  obtain ⟨_, _, hyz⟩ := MarkovUnicity.markov_pairwise_coprime h
  obtain ⟨hx, hxy, hyz', heq⟩ := h
  have hzpos : 0 < z := lt_of_lt_of_le hx (le_trans hxy hyz')
  have hzle : z ≤ 3 * x * y := by
    have h1 : z * z ≤ 3 * x * y * z := by nlinarith [sq z]
    exact Nat.le_of_mul_le_mul_right h1 hzpos
  have hmk : x ^ 2 + y ^ 2 ≡ 0 [MOD z] := by
    rw [Nat.modEq_zero_iff_dvd]
    refine ⟨3 * x * y - z, ?_⟩
    zify [hzle] at heq ⊢
    linarith
  have hxy2 : x ^ 2 ≡ ρ ^ 2 * y ^ 2 [MOD z] := by
    have := hρ.2.2.pow 2
    rwa [mul_pow] at this
  have h3 : ρ ^ 2 * y ^ 2 + y ^ 2 ≡ 0 [MOD z] := by
    have h2 : y ^ 2 + x ^ 2 ≡ 0 [MOD z] := by rw [add_comm (y ^ 2) (x ^ 2)]; exact hmk
    rw [add_comm (ρ ^ 2 * y ^ 2) (y ^ 2)]
    exact (hxy2.symm.add_left (y ^ 2)).trans h2
  have h4 : (ρ ^ 2 + 1) * y ^ 2 ≡ 0 [MOD z] := by
    rw [show (ρ ^ 2 + 1) * y ^ 2 = ρ ^ 2 * y ^ 2 + y ^ 2 by ring]
    exact h3
  rw [Nat.modEq_zero_iff_dvd] at h4 ⊢
  exact (hyz.symm.pow_right 2).dvd_of_dvd_mul_right h4

/-- 翻转:`b ≡ u·a [MOD n]` 且 `u² ≡ −1 [MOD n]`、`2u < n` 时 `a ≡ (n − u)·b [MOD n]`。 -/
theorem modEq_flip {a b n u : ℕ} (hu2 : 2 * u < n) (husq : u ^ 2 + 1 ≡ 0 [MOD n])
    (h : b ≡ u * a [MOD n]) : a ≡ (n - u) * b [MOD n] := by
  have hun : u ≤ n := by omega
  have h1 : u * b ≡ u * (u * a) [MOD n] := h.mul_left u
  have h2 : u * (u * a) + a ≡ (u ^ 2 + 1) * a [MOD n] := by
    rw [show (u ^ 2 + 1) * a = u * (u * a) + a by ring]
  have h3 : (u ^ 2 + 1) * a ≡ 0 [MOD n] :=
    (husq.mul_right a).trans (by rw [zero_mul])
  have h4 : u * b + a ≡ 0 [MOD n] := (h1.add_right a).trans (h2.trans h3)
  have hn0 : n * b ≡ 0 [MOD n] := Nat.modEq_zero_iff_dvd.mpr ⟨b, by ring⟩
  have h5 : (n - u) * b + (u * b + a) ≡ a [MOD n] := by
    have hid : (n - u) * b + (u * b + a) = n * b + a := by
      zify [hun]; ring
    rw [hid]
    exact (hn0.add_right a).trans (by rw [zero_add])
  have h6 : (n - u) * b + (u * b + a) ≡ (n - u) * b [MOD n] := by
    exact (h4.add_left ((n - u) * b)).trans (by rw [add_zero])
  exact h5.symm.trans h6

/-- 特征根与有向根的关系(笔记 §2.1(d)):`u = ρ` 或 `u = z − ρ`。 -/
theorem orientedRoot_of_charRoot {x y z u : ℕ} (hu : MarkovUnicity.IsCharRoot x y z u) :
    IsOrientedRoot x y z u ∨ IsOrientedRoot x y z (z - u) := by
  rcases hu with ⟨hu1, hu2, husq, hxy | hyx⟩
  · exact Or.inl ⟨by omega, by omega, hxy⟩
  · right
    exact ⟨by omega, by omega, modEq_flip hu2 husq hyx⟩

/-! ## 3. 父→子递推(笔记 §2.2–§2.3) -/

/-- Vieta 变换后的方程:若 `x² + y² + z² = 3xyz`、`0 < x`、`y ≤ z`,则
`x² + z² + (3xz − y)² = 3·x·z·(3xz − y)`。 -/
theorem markov_eq_left_child {x y z : ℕ} (hx : 0 < x) (hyz : y ≤ z)
    (heq : x ^ 2 + y ^ 2 + z ^ 2 = 3 * x * y * z) :
    x ^ 2 + z ^ 2 + (3 * x * z - y) ^ 2 = 3 * x * z * (3 * x * z - y) := by
  have hx3 : 3 * z ≤ 3 * x * z := by
    calc 3 * z = 3 * z * 1 := by ring
      _ ≤ 3 * z * x := Nat.mul_le_mul_left _ hx
      _ = 3 * x * z := by ring
  have hy_le : y ≤ 3 * x * z := by omega
  have hw : (3 * x * z - y) + y = 3 * x * z := Nat.sub_add_cancel hy_le
  have heqZ : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 + (z : ℤ) ^ 2 = 3 * (x : ℤ) * y * z := by exact_mod_cast heq
  have hwZ : ((3 * x * z - y : ℕ) : ℤ) + y = 3 * (x : ℤ) * z := by exact_mod_cast hw
  have hgoal : (x : ℤ) ^ 2 + (z : ℤ) ^ 2 + ((3 * x * z - y : ℕ) : ℤ) ^ 2 =
      3 * (x : ℤ) * z * ((3 * x * z - y : ℕ) : ℤ) := by
    linear_combination heqZ + (((3 * x * z - y : ℕ) : ℤ) - y) * hwZ
  exact_mod_cast hgoal

/-- 子节点的初等界:`2z ≤ 3az − b` 且 `a < 3az − b`(`0 < a ≤ z`,`b ≤ z`)。 -/
theorem child_bounds {a b z : ℕ} (ha : 0 < a) (haz : a ≤ z) (hbz : b ≤ z) :
    2 * z ≤ 3 * a * z - b ∧ a < 3 * a * z - b := by
  have ha3 : 3 * z ≤ 3 * a * z := by
    calc 3 * z = 3 * z * 1 := by ring
      _ ≤ 3 * z * a := Nat.mul_le_mul_left _ ha
      _ = 3 * a * z := by ring
  omega

/-- 左子节点 `(x, z, 3xz − y)` 仍是 Markov 三元组。 -/
theorem isMarkovTriple_left_child {x y z : ℕ} (h : MarkovUnicity.IsMarkovTriple x y z) :
    MarkovUnicity.IsMarkovTriple x z (3 * x * z - y) := by
  rcases h with ⟨hx, hxy, hyz, heq⟩
  refine ⟨hx, le_trans hxy hyz, ?_, markov_eq_left_child hx hyz heq⟩
  have ha3 : 3 * z ≤ 3 * x * z := by
    calc 3 * z = 3 * z * 1 := by ring
      _ ≤ 3 * z * x := Nat.mul_le_mul_left _ hx
      _ = 3 * x * z := by ring
  omega

/-- 右子节点 `(y, z, 3yz − x)` 仍是 Markov 三元组。 -/
theorem isMarkovTriple_right_child {x y z : ℕ} (h : MarkovUnicity.IsMarkovTriple x y z) :
    MarkovUnicity.IsMarkovTriple y z (3 * y * z - x) := by
  rcases h with ⟨hx, hxy, hyz, heq⟩
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have heq' : y ^ 2 + x ^ 2 + z ^ 2 = 3 * y * x * z := by
    have hswap : y ^ 2 + x ^ 2 + z ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by ring
    have hmul : 3 * y * x * z = 3 * x * y * z := by ring
    rw [hswap, hmul]
    exact heq
  refine ⟨hy, hyz, ?_, markov_eq_left_child hy (le_trans hxy hyz) heq'⟩
  have ha3 : 3 * z ≤ 3 * y * z := by
    calc 3 * z = 3 * z * 1 := by ring
      _ ≤ 3 * z * y := Nat.mul_le_mul_left _ hy
      _ = 3 * y * z := by ring
  omega

/-- **有向根的左子节点递推**(笔记 (2.1) 第一式,整数形式):
`ρ` 是 `(x, y, z)` 的有向根,则 `(x, z, 3xz − y)` 的有向根 `v` 满足
`z·v = ρ·(3xz − y) + x`(即 `v/(3xz − y) = ρ/z + x/(z·(3xz − y))`)。 -/
theorem orientedRoot_left_child {x y z ρ : ℕ} (h : MarkovUnicity.IsMarkovTriple x y z)
    (hρ : IsOrientedRoot x y z ρ) :
    ∃ v, IsOrientedRoot x z (3 * x * z - y) v ∧ z * v = ρ * (3 * x * z - y) + x := by
  obtain ⟨hx, hxy, hyz, heq⟩ := h
  rcases hρ with ⟨hρ1, hρ2, hρ3⟩
  have ha3 : 3 * z ≤ 3 * x * z := by
    calc 3 * z = 3 * z * 1 := by ring
      _ ≤ 3 * z * x := Nat.mul_le_mul_left _ hx
      _ = 3 * x * z := by ring
  have hy_le : y ≤ 3 * x * z := by omega
  have h2z' : 2 * z ≤ 3 * x * z - y := by omega
  have hxw' : x < 3 * x * z - y := by omega
  have hwy' : 3 * x * z - y + y = 3 * x * z := Nat.sub_add_cancel hy_le
  generalize hw_def : 3 * x * z - y = w at *
  have hdvd : z ∣ ρ * w + x := by
    have h1 : ρ * w + x ≡ ρ * w + ρ * y [MOD z] := hρ3.add_left (ρ * w)
    have h2 : ρ * (w + y) ≡ 0 [MOD z] := by
      rw [hwy']
      exact Nat.modEq_zero_iff_dvd.mpr ⟨ρ * 3 * x, by ring⟩
    have h3 : ρ * w + ρ * y = ρ * (w + y) := by ring
    rw [h3] at h1
    exact Nat.modEq_zero_iff_dvd.mp (h1.trans h2)
  have hv : z * ((ρ * w + x) / z) = ρ * w + x := Nat.mul_div_cancel' hdvd
  generalize hv_def : (ρ * w + x) / z = v at *
  refine ⟨v, ⟨?_, ?_, ?_⟩, hv⟩
  · by_contra hneg
    have : v = 0 := by omega
    rw [this, mul_zero] at hv
    omega
  · have h2 : ρ * w + w ≤ z * w := by
      have : ρ + 1 ≤ z := by omega
      calc ρ * w + w = (ρ + 1) * w := by ring
        _ ≤ z * w := Nat.mul_le_mul_right w this
    have hlt : z * v < z * w := by omega
    exact Nat.lt_of_mul_lt_mul_left hlt
  · rw [Nat.modEq_iff_dvd]
    refine ⟨(ρ : ℤ), ?_⟩
    have hv' : v * z = ρ * w + x := by rw [mul_comm]; exact hv
    have hvZ : (v : ℤ) * z = ρ * w + x := by exact_mod_cast hv'
    push_cast
    linear_combination hvZ

/-- **有向根的右子节点递推**(笔记 (2.1) 第二式,整数形式):
`ρ` 是 `(x, y, z)` 的有向根,则 `(y, z, 3yz − x)` 的有向根 `v` 满足
`z·v = (z − ρ)·(3yz − x) + y`(即 `v/(3yz − x) = 1 − ρ/z + y/(z·(3yz − x))`)。 -/
theorem orientedRoot_right_child {x y z ρ : ℕ} (h : MarkovUnicity.IsMarkovTriple x y z)
    (hρ : IsOrientedRoot x y z ρ) :
    ∃ v, IsOrientedRoot y z (3 * y * z - x) v ∧ z * v = (z - ρ) * (3 * y * z - x) + y := by
  obtain ⟨hx, hxy, hyz, heq⟩ := h
  rcases hρ with ⟨hρ1, hρ2, hρ3⟩
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have ha3 : 3 * z ≤ 3 * y * z := by
    calc 3 * z = 3 * z * 1 := by ring
      _ ≤ 3 * z * y := Nat.mul_le_mul_left _ hy
      _ = 3 * y * z := by ring
  have hx_le : x ≤ 3 * y * z := by omega
  have h2z' : 2 * z ≤ 3 * y * z - x := by omega
  have hyw' : y < 3 * y * z - x := by omega
  have hwx' : 3 * y * z - x + x = 3 * y * z := Nat.sub_add_cancel hx_le
  generalize hw_def : 3 * y * z - x = w at *
  have hsq : ρ ^ 2 + 1 ≡ 0 [MOD z] := orientedRoot_sq ⟨hx, hxy, hyz, heq⟩ ⟨hρ1, hρ2, hρ3⟩
  have hdvd : z ∣ (z - ρ) * w + y := by
    have h1 : ρ * x ≡ ρ * (ρ * y) [MOD z] := hρ3.mul_left ρ
    have h2 : ρ * x + y ≡ ρ * (ρ * y) + y [MOD z] := h1.add_right y
    have h3 : ρ * (ρ * y) + y ≡ (ρ ^ 2 + 1) * y [MOD z] := by
      rw [show (ρ ^ 2 + 1) * y = ρ * (ρ * y) + y by ring]
    have h4 : (ρ ^ 2 + 1) * y ≡ 0 [MOD z] :=
      (hsq.mul_right y).trans (by rw [zero_mul])
    have h5 : ρ * x + y ≡ 0 [MOD z] := h2.trans (h3.trans h4)
    have h6 : ρ * (w + x) ≡ 0 [MOD z] := by
      rw [hwx']
      exact Nat.modEq_zero_iff_dvd.mpr ⟨ρ * 3 * y, by ring⟩
    have h7 : ((z - ρ) * w + y) + ρ * (w + x) ≡ 0 [MOD z] := by
      have hid : ((z - ρ) * w + y) + ρ * (w + x) = z * w + (ρ * x + y) := by
        have hzr : ρ ≤ z := hρ2.le
        zify [hzr]; ring
      rw [hid]
      have hz0 : z * w ≡ 0 [MOD z] := Nat.modEq_zero_iff_dvd.mpr ⟨w, by ring⟩
      simpa using hz0.add h5
    have h8 : ((z - ρ) * w + y) + ρ * (w + x) ≡ (z - ρ) * w + y [MOD z] := by
      simpa using h6.symm.add_left ((z - ρ) * w + y)
    exact Nat.modEq_zero_iff_dvd.mp (h8.symm.trans h7)
  have hv : z * (((z - ρ) * w + y) / z) = (z - ρ) * w + y := Nat.mul_div_cancel' hdvd
  generalize hv_def : ((z - ρ) * w + y) / z = v at *
  refine ⟨v, ⟨?_, ?_, ?_⟩, hv⟩
  · by_contra hneg
    have : v = 0 := by omega
    rw [this, mul_zero] at hv
    omega
  · have h2 : (z - ρ) * w + w ≤ z * w := by
      have : z - ρ + 1 ≤ z := by omega
      calc (z - ρ) * w + w = (z - ρ + 1) * w := by ring
        _ ≤ z * w := Nat.mul_le_mul_right w this
    have hlt : z * v < z * w := by omega
    exact Nat.lt_of_mul_lt_mul_left hlt
  · rw [Nat.modEq_iff_dvd]
    refine ⟨((z - ρ : ℕ) : ℤ), ?_⟩
    have hv' : v * z = (z - ρ) * w + y := by rw [mul_comm]; exact hv
    have hvZ : (v : ℤ) * z = ((z - ρ : ℕ) : ℤ) * w + y := by exact_mod_cast hv'
    push_cast
    linear_combination hvZ

/-- **特征根在左子节点处的取值(有向根形式)**:`ρ` 是 `(x, y, z)` 的有向根,则左子节点
`(x, z, 3xz − y)` 的特征根 `u'` 满足 `z·u' = ρ·(3xz − y) + x` 或
`z·((3xz − y) − u') = ρ·(3xz − y) + x`(即 `u'` 是 `v` 与 `(3xz − y) − v` 中落在
`(0, (3xz − y)/2)` 内的那个,`v = (ρ·(3xz − y) + x)/z`)。 -/
theorem charRoot_left_child_of_oriented {x y z ρ : ℕ} (h : MarkovUnicity.IsMarkovTriple x y z)
    (hz : 5 ≤ z) (hρ : IsOrientedRoot x y z ρ) :
    ∃ u', MarkovUnicity.IsCharRoot x z (3 * x * z - y) u' ∧
      (z * u' = ρ * (3 * x * z - y) + x ∨
        z * ((3 * x * z - y) - u') = ρ * (3 * x * z - y) + x) := by
  set w := 3 * x * z - y with hw_def
  have h2z : 2 * z ≤ w := by
    rw [hw_def]
    exact (child_bounds h.1 (le_trans h.2.1 h.2.2.1) h.2.2.1).1
  have hw : MarkovUnicity.IsMarkovTriple x z w := isMarkovTriple_left_child h
  have hw5 : 5 ≤ w := by omega
  obtain ⟨u', hu'⟩ := MarkovUnicity.markov_exists_charRoot hw hw5
  obtain ⟨v, hv, hzv⟩ := orientedRoot_left_child h hρ
  rw [← hw_def] at hv hzv
  refine ⟨u', hu', ?_⟩
  rcases orientedRoot_of_charRoot hu' with h1 | h2
  · left
    have : u' = v := orientedRoot_unique hw h1 hv
    rw [this]; exact hzv
  · right
    have : w - u' = v := orientedRoot_unique hw h2 hv
    rw [this]; exact hzv

/-- **特征根在右子节点处的取值(有向根形式)**:`ρ` 是 `(x, y, z)` 的有向根,则右子节点
`(y, z, 3yz − x)` 的特征根 `u'` 满足 `z·u' = (z − ρ)·(3yz − x) + y` 或
`z·((3yz − x) − u') = (z − ρ)·(3yz − x) + y`。 -/
theorem charRoot_right_child_of_oriented {x y z ρ : ℕ} (h : MarkovUnicity.IsMarkovTriple x y z)
    (hz : 5 ≤ z) (hρ : IsOrientedRoot x y z ρ) :
    ∃ u', MarkovUnicity.IsCharRoot y z (3 * y * z - x) u' ∧
      (z * u' = (z - ρ) * (3 * y * z - x) + y ∨
        z * ((3 * y * z - x) - u') = (z - ρ) * (3 * y * z - x) + y) := by
  set w := 3 * y * z - x with hw_def
  have h2z : 2 * z ≤ w := by
    rw [hw_def]
    exact (child_bounds (lt_of_lt_of_le h.1 h.2.1) h.2.2.1 (le_trans h.2.1 h.2.2.1)).1
  have hw : MarkovUnicity.IsMarkovTriple y z w := isMarkovTriple_right_child h
  have hw5 : 5 ≤ w := by omega
  obtain ⟨u', hu'⟩ := MarkovUnicity.markov_exists_charRoot hw hw5
  obtain ⟨v, hv, hzv⟩ := orientedRoot_right_child h hρ
  rw [← hw_def] at hv hzv
  refine ⟨u', hu', ?_⟩
  rcases orientedRoot_of_charRoot hu' with h1 | h2
  · left
    have : u' = v := orientedRoot_unique hw h1 hv
    rw [this]; exact hzv
  · right
    have : w - u' = v := orientedRoot_unique hw h2 hv
    rw [this]; exact hzv

/-- 特征根在左子节点处的取值,`x ≡ u·y [MOD z]` 的情形(有向根 `ρ = u`)。 -/
theorem charRoot_left_child {x y z u : ℕ} (h : MarkovUnicity.IsMarkovTriple x y z) (hz : 5 ≤ z)
    (hu : MarkovUnicity.IsCharRoot x y z u) (hxy : x ≡ u * y [MOD z]) :
    ∃ u', MarkovUnicity.IsCharRoot x z (3 * x * z - y) u' ∧
      (z * u' = u * (3 * x * z - y) + x ∨
        z * ((3 * x * z - y) - u') = u * (3 * x * z - y) + x) := by
  rcases hu with ⟨hu1, hu2, _, _⟩
  exact charRoot_left_child_of_oriented h hz ⟨by omega, by omega, hxy⟩

/-- 特征根在左子节点处的取值,`y ≡ u·x [MOD z]` 的情形(有向根 `ρ = z − u`)。 -/
theorem charRoot_left_child_of_yx {x y z u : ℕ} (h : MarkovUnicity.IsMarkovTriple x y z) (hz : 5 ≤ z)
    (hu : MarkovUnicity.IsCharRoot x y z u) (hyx : y ≡ u * x [MOD z]) :
    ∃ u', MarkovUnicity.IsCharRoot x z (3 * x * z - y) u' ∧
      (z * u' = (z - u) * (3 * x * z - y) + x ∨
        z * ((3 * x * z - y) - u') = (z - u) * (3 * x * z - y) + x) := by
  rcases hu with ⟨hu1, hu2, husq, _⟩
  exact charRoot_left_child_of_oriented h hz ⟨by omega, by omega, modEq_flip hu2 husq hyx⟩

/-- 特征根在右子节点处的取值,`x ≡ u·y [MOD z]` 的情形(有向根 `ρ = u`)。 -/
theorem charRoot_right_child {x y z u : ℕ} (h : MarkovUnicity.IsMarkovTriple x y z) (hz : 5 ≤ z)
    (hu : MarkovUnicity.IsCharRoot x y z u) (hxy : x ≡ u * y [MOD z]) :
    ∃ u', MarkovUnicity.IsCharRoot y z (3 * y * z - x) u' ∧
      (z * u' = (z - u) * (3 * y * z - x) + y ∨
        z * ((3 * y * z - x) - u') = (z - u) * (3 * y * z - x) + y) := by
  rcases hu with ⟨hu1, hu2, _, _⟩
  exact charRoot_right_child_of_oriented h hz ⟨by omega, by omega, hxy⟩

/-- 特征根在右子节点处的取值,`y ≡ u·x [MOD z]` 的情形(有向根 `ρ = z − u`)。 -/
theorem charRoot_right_child_of_yx {x y z u : ℕ} (h : MarkovUnicity.IsMarkovTriple x y z) (hz : 5 ≤ z)
    (hu : MarkovUnicity.IsCharRoot x y z u) (hyx : y ≡ u * x [MOD z]) :
    ∃ u', MarkovUnicity.IsCharRoot y z (3 * y * z - x) u' ∧
      (z * u' = u * (3 * y * z - x) + y ∨
        z * ((3 * y * z - x) - u') = u * (3 * y * z - x) + y) := by
  rcases hu with ⟨hu1, hu2, husq, _⟩
  obtain ⟨u', hu', hor⟩ :=
    charRoot_right_child_of_oriented h hz ⟨by omega, by omega, modEq_flip hu2 husq hyx⟩
  refine ⟨u', hu', ?_⟩
  rcases hor with h1 | h2
  · left; rw [show z - (z - u) = u by omega] at h1; exact h1
  · right; rw [show z - (z - u) = u by omega] at h2; exact h2

/-! ## 4. 陈述对齐:多项式形式 ⟺ 实数形式;基例;目标陈述 -/

/-- 下界的两种写法等价:`(3Z − 2U)² < 5Z² ⟺ (3 − √5)/2 · Z < U`(`0 < Z`,`2U < Z`)。
这是笔记 §0 / 任务说明里"精确界可以写成纯多项式不等式"的机检陈述。 -/
theorem poly_lower_iff_real {U Z : ℝ} (hZ : 0 < Z) (h : 2 * U < Z) :
    (3 * Z - 2 * U) ^ 2 < 5 * Z ^ 2 ↔ (3 - Real.sqrt 5) / 2 * Z < U := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsq5 : (Real.sqrt 5 * Z) ^ 2 = 5 * Z ^ 2 := by rw [mul_pow, hs]
  constructor
  · intro h1
    by_contra h2
    have h2' : U ≤ (3 - Real.sqrt 5) / 2 * Z := le_of_not_gt h2
    have hle : Real.sqrt 5 * Z ≤ 3 * Z - 2 * U := by linarith
    have hsq : (Real.sqrt 5 * Z) ^ 2 ≤ (3 * Z - 2 * U) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hle 2
    linarith
  · intro h1
    have hle : 3 * Z - 2 * U < Real.sqrt 5 * Z := by linarith
    have hsq : (3 * Z - 2 * U) ^ 2 < (Real.sqrt 5 * Z) ^ 2 :=
      by
        have hpos : 0 < (Real.sqrt 5 * Z - (3 * Z - 2 * U)) * (Real.sqrt 5 * Z + (3 * Z - 2 * U)) :=
          mul_pos (by linarith) (by linarith)
        have hid : (Real.sqrt 5 * Z) ^ 2 - (3 * Z - 2 * U) ^ 2 =
            (Real.sqrt 5 * Z - (3 * Z - 2 * U)) * (Real.sqrt 5 * Z + (3 * Z - 2 * U)) := by ring
        linarith
    linarith

/-- 上界的两种写法等价:`(U + Z)² < 2Z² ⟺ U < (√2 − 1) · Z`(`0 < Z`,`0 < U`)。 -/
theorem poly_upper_iff_real {U Z : ℝ} (hZ : 0 < Z) (hU : 0 < U) :
    (U + Z) ^ 2 < 2 * Z ^ 2 ↔ U < (Real.sqrt 2 - 1) * Z := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2 : (Real.sqrt 2 * Z) ^ 2 = 2 * Z ^ 2 := by rw [mul_pow, hs]
  constructor
  · intro h1
    by_contra h2
    have h2' : (Real.sqrt 2 - 1) * Z ≤ U := le_of_not_gt h2
    have hle : Real.sqrt 2 * Z ≤ U + Z := by linarith
    have hsq : (Real.sqrt 2 * Z) ^ 2 ≤ (U + Z) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hle 2
    linarith
  · intro h1
    have hle : U + Z < Real.sqrt 2 * Z := by linarith
    have hsq : (U + Z) ^ 2 < (Real.sqrt 2 * Z) ^ 2 :=
      by
        have hpos : 0 < (Real.sqrt 2 * Z - (U + Z)) * (Real.sqrt 2 * Z + (U + Z)) :=
          mul_pos (by linarith) (by linarith)
        have hid : (Real.sqrt 2 * Z) ^ 2 - (U + Z) ^ 2 =
            (Real.sqrt 2 * Z - (U + Z)) * (Real.sqrt 2 * Z + (U + Z)) := by ring
        linarith
    linarith

/-- 下界,ℕ 形式:`(3z − 2u)² < 5z² ⟺ (3 − √5)/2 · z < u`(`2u < z`)。 -/
theorem poly_lower_iff_real_nat {u z : ℕ} (h : 2 * u < z) :
    (3 * z - 2 * u) ^ 2 < 5 * z ^ 2 ↔ (3 - Real.sqrt 5) / 2 * (z : ℝ) < (u : ℝ) := by
  have hZ : (0 : ℝ) < z := Nat.cast_pos.mpr (by omega)
  have h' : 2 * (u : ℝ) < z := by exact_mod_cast h
  have key := poly_lower_iff_real hZ h'
  have hcast : ((3 * z - 2 * u : ℕ) : ℝ) = 3 * (z : ℝ) - 2 * (u : ℝ) := by
    rw [Nat.cast_sub (by omega : 2 * u ≤ 3 * z)]
    push_cast
    ring
  constructor
  · intro h1
    have h1' : (((3 * z - 2 * u) ^ 2 : ℕ) : ℝ) < ((5 * z ^ 2 : ℕ) : ℝ) := Nat.cast_lt.mpr h1
    push_cast at h1'
    rw [hcast] at h1'
    exact key.mp h1'
  · intro h1
    have h1' : (((3 * z - 2 * u) ^ 2 : ℕ) : ℝ) < ((5 * z ^ 2 : ℕ) : ℝ) := by
      push_cast
      rw [hcast]
      exact key.mpr h1
    exact Nat.cast_lt.mp h1'

/-- 上界,ℕ 形式:`(u + z)² < 2z² ⟺ u < (√2 − 1) · z`(`0 < u`,`0 < z`)。 -/
theorem poly_upper_iff_real_nat {u z : ℕ} (h : 0 < u) (hzpos : 0 < z) :
    (u + z) ^ 2 < 2 * z ^ 2 ↔ (u : ℝ) < (Real.sqrt 2 - 1) * (z : ℝ) := by
  have hZ : (0 : ℝ) < z := Nat.cast_pos.mpr hzpos
  have key := poly_upper_iff_real hZ (by exact_mod_cast h : (0 : ℝ) < u)
  constructor
  · intro h1
    have h1' : (((u + z) ^ 2 : ℕ) : ℝ) < ((2 * z ^ 2 : ℕ) : ℝ) := Nat.cast_lt.mpr h1
    push_cast at h1'
    exact key.mp h1'
  · intro h1
    have h1' : (((u + z) ^ 2 : ℕ) : ℝ) < ((2 * z ^ 2 : ℕ) : ℝ) := by
      push_cast
      exact key.mpr h1
    exact Nat.cast_lt.mp h1'

/-- 任务说明里的 ℤ 写法 `(2u − 3z)² < 5z² ∧ (u + z)² < 2z²` 与上面的 ℕ 写法等价
(`IsCharRoot' a b c u` 时 `2u < a`,故 `3a − 2u > 0`)。 -/
theorem intervalBound_int_iff {a b c u : ℕ} (hu : IsCharRoot' a b c u) :
    ((2 * (u : ℤ) - 3 * a) ^ 2 < 5 * (a : ℤ) ^ 2 ∧ ((u : ℤ) + a) ^ 2 < 2 * (a : ℤ) ^ 2) ↔
      ((3 * a - 2 * u) ^ 2 < 5 * a ^ 2 ∧ (u + a) ^ 2 < 2 * a ^ 2) := by
  have h2u : 2 * u ≤ a := hu.2.2.2.2.1.le
  have hcast : ((3 * a - 2 * u : ℕ) : ℤ) = 3 * (a : ℤ) - 2 * (u : ℤ) := by
    rw [Nat.cast_sub (by omega : 2 * u ≤ 3 * a)]
    push_cast
    ring
  have hsq : (2 * (u : ℤ) - 3 * a) ^ 2 = ((3 * a - 2 * u : ℕ) : ℤ) ^ 2 := by
    rw [hcast]; ring
  constructor
  · rintro ⟨h1, h2⟩
    rw [hsq] at h1
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  · rintro ⟨h1, h2⟩
    rw [hsq]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- 基例:`(1, 2, 5)` 的特征根是 `2`。 -/
theorem isCharRoot_1_2_5 : MarkovUnicity.IsCharRoot 1 2 5 2 :=
  ⟨by omega, by omega, rfl, Or.inr rfl⟩

/-- 基例满足多项式区间界:`(15 − 4)² = 121 < 125`,`(2 + 5)² = 49 < 50`。 -/
theorem interval_1_2_5 : (3 * 5 - 2 * 2) ^ 2 < 5 * 5 ^ 2 ∧ (2 + 5) ^ 2 < 2 * 5 ^ 2 := by
  norm_num

/-- **目标陈述(本文件未整体证明)**:特征根区间界的多项式形式
`(3z − 2u)² < 5z² ∧ (u + z)² < 2z²`(`z` 为最大元,降序形式里是 `a`)。
由 `poly_lower_iff_real_nat` / `poly_upper_iff_real_nat`,它与
`(3 − √5)/2 · z < u < (√2 − 1) · z` 等价(Bombieri 2007, App. B Lemma B.1;
`notes/attack-interval.md` §2 给出独立的初等证明)。
第一个合取项(下界)已在 §6 证明:`isCharRoot'_lower_poly`;第二个合取项(上界)由 `MarkovUniqueness.CharRootUpper` 证明。 -/
def CharRootIntervalBound : Prop :=
  ∀ (a b c u : ℕ), 0 < c → c ≤ b → b ≤ a → IsMarkovTriple a b c → 5 ≤ a → IsCharRoot' a b c u →
    (3 * a - 2 * u) ^ 2 < 5 * a ^ 2 ∧ (u + a) ^ 2 < 2 * a ^ 2

/-- **目标陈述**:笔记 §5 的弱有理界 `3819/10000 < u/z < 4143/10000`。
第一个合取项(下界)已在 §6 证明:`isCharRoot'_lower_rational`;第二个合取项(上界)由 `MarkovUniqueness.CharRootUpper` 证明。
(注:任务说明里写的 `382/1000 < u/z` 是**假**的:在 `(1, 4181, 10946)` 上 `u = 4181`,
`1000u = 4181000 < 4181372 = 382z`。) -/
def CharRootRationalBound : Prop :=
  ∀ (a b c u : ℕ), 0 < c → c ≤ b → b ≤ a → IsMarkovTriple a b c → 5 ≤ a → IsCharRoot' a b c u →
    3819 * a < 10000 * u ∧ 10000 * u < 4143 * a

/-! ## 5. 半边传播(朝目标 (d) 的部分结果)

记 `F(P, Z) := P² − 3·P·Z + Z²`。`F(u, z) < 0` 与下界 `(3z − 2u)² < 5z²` 是同一件事
(`sq_three_sub_two_eq`),所以 `F` 就是笔记里 `α = (3 − √5)/2` 的多项式替身。

下面的恒等式说明:**由父有向根 `ρ` 直接构造出来的子有向根 `v`(`z·v = ρ·w + x`)满足
`z²·F(v, w) = w²·F(ρ, z) + x·w·(2ρ − 3z) + x²`**,而交叉项恒负(`2ρ < 3z`,`x < w`),
所以 `F(ρ, z) < 0 ⟹ F(v, w) < 0`(`quadForm_child_neg`),不需要任何实数或平方根。
右子节点是同一条定理(`ρ ↦ z − ρ`,`x ↦ y`)。

这是 (d) 的一半:它覆盖"子节点的特征根就是直接构造出来的 `v`"的情形(`2v < w`)。
另一半(子节点特征根是反射后的 `w − v`)需要 `w²·|F(z − ρ, z)| > x·w·(z + 2ρ) + x²`,
即笔记 §2.4–§2.6 的 `L`/`κ` 不变量(实数、带 `√(9s² − 4)`),本文件没有做。
-/

/-- 二次型恒等式:若 `z·v = ρ·w + x`,则
`z²·(v² − 3vw + w²) = w²·(ρ² − 3ρz + z²) + x·w·(2ρ − 3z) + x²`。 -/
theorem quadForm_child {x z w ρ v : ℤ} (h : z * v = ρ * w + x) :
    z ^ 2 * (v ^ 2 - 3 * v * w + w ^ 2) =
      w ^ 2 * (ρ ^ 2 - 3 * ρ * z + z ^ 2) + x * w * (2 * ρ - 3 * z) + x ^ 2 := by
  linear_combination (z * v + ρ * w + x - 3 * z * w) * h

/-- `F(P, Z) < 0` 与多项式下界 `(3Z − 2P)² < 5Z²` 是同一件事。 -/
theorem sq_three_sub_two_eq {v w : ℤ} :
    (3 * w - 2 * v) ^ 2 - 5 * w ^ 2 = 4 * (v ^ 2 - 3 * v * w + w ^ 2) := by
  ring

/-- 半边传播:若 `F(ρ, z) < 0`、`0 < x < w`、`ρ < z`、`0 < z`、`z·v = ρ·w + x`,则 `F(v, w) < 0`。 -/
theorem quadForm_child_neg {x z w ρ v : ℤ} (hx : 0 < x) (hxw : x < w) (hρ : ρ < z) (hz : 0 < z)
    (h : z * v = ρ * w + x) (hF : ρ ^ 2 - 3 * ρ * z + z ^ 2 < 0) :
    v ^ 2 - 3 * v * w + w ^ 2 < 0 := by
  have hid := quadForm_child h
  have hw : 0 < w := by linarith
  have h1 : w ^ 2 * (ρ ^ 2 - 3 * ρ * z + z ^ 2) < 0 := mul_neg_of_pos_of_neg (by positivity) hF
  have h2 : x * w * (2 * ρ - 3 * z) + x ^ 2 < 0 := by
    have hz1 : 1 ≤ 3 * z - 2 * ρ := by omega
    have hwx : w ≤ w * (3 * z - 2 * ρ) := by
      calc w = w * 1 := by ring
        _ ≤ w * (3 * z - 2 * ρ) := mul_le_mul_of_nonneg_left hz1 (by linarith)
    have hneg : x - w * (3 * z - 2 * ρ) < 0 := by linarith
    have hid2 : x * w * (2 * ρ - 3 * z) + x ^ 2 = x * (x - w * (3 * z - 2 * ρ)) := by ring
    rw [hid2]
    exact mul_neg_of_pos_of_neg hx hneg
  have h3 : 0 < z ^ 2 := by positivity
  have hlt : z ^ 2 * (v ^ 2 - 3 * v * w + w ^ 2) < 0 := by linarith
  by_contra hge
  have hge' : 0 ≤ v ^ 2 - 3 * v * w + w ^ 2 := by linarith
  have hnn : 0 ≤ z ^ 2 * (v ^ 2 - 3 * v * w + w ^ 2) := mul_nonneg h3.le hge'
  linarith

/-- 左子节点的半边传播:`ρ` 是 `(x, y, z)` 的有向根,`v` 是左子节点 `(x, z, 3xz − y)` 的有向根;
若 `F(ρ, z) < 0`,则 `F(v, 3xz − y) < 0`。当 `2v < 3xz − y` 时 `v` 就是子节点的特征根,
于是子节点特征根满足下界 `(3w − 2v)² < 5w²`(`w = 3xz − y`)。 -/
theorem orientedRoot_left_child_lower {x y z ρ v : ℕ} (h : MarkovUnicity.IsMarkovTriple x y z)
    (hρ : IsOrientedRoot x y z ρ) (hv : IsOrientedRoot x z (3 * x * z - y) v)
    (hF : (ρ : ℤ) ^ 2 - 3 * (ρ : ℤ) * z + (z : ℤ) ^ 2 < 0) :
    (v : ℤ) ^ 2 - 3 * (v : ℤ) * ((3 * x * z - y : ℕ) : ℤ) + ((3 * x * z - y : ℕ) : ℤ) ^ 2 < 0 := by
  obtain ⟨v', hv', hzv'⟩ := orientedRoot_left_child h hρ
  have heq : v' = v := orientedRoot_unique (isMarkovTriple_left_child h) hv' hv
  rw [heq] at hzv'
  obtain ⟨_, hxw⟩ := child_bounds h.1 (le_trans h.2.1 h.2.2.1) h.2.2.1
  have hxZ : (0 : ℤ) < x := by exact_mod_cast h.1
  have hxwZ : (x : ℤ) < (3 * x * z - y : ℕ) := by exact_mod_cast hxw
  have hρZ : (ρ : ℤ) < z := by exact_mod_cast hρ.2.1
  have hzZ : (0 : ℤ) < z := by exact_mod_cast (lt_of_lt_of_le h.1 (le_trans h.2.1 h.2.2.1))
  have hrel : (z : ℤ) * v = ρ * ((3 * x * z - y : ℕ) : ℤ) + x := by exact_mod_cast hzv'
  exact quadForm_child_neg hxZ hxwZ hρZ hzZ hrel hF

/-- 右子节点的半边传播:`ρ` 是 `(x, y, z)` 的有向根,`v` 是右子节点 `(y, z, 3yz − x)` 的有向根
(由 `z − ρ` 构造);若 `F(z − ρ, z) < 0`,则 `F(v, 3yz − x) < 0`。 -/
theorem orientedRoot_right_child_lower {x y z ρ v : ℕ} (h : MarkovUnicity.IsMarkovTriple x y z)
    (hρ : IsOrientedRoot x y z ρ) (hv : IsOrientedRoot y z (3 * y * z - x) v)
    (hF : ((z - ρ : ℕ) : ℤ) ^ 2 - 3 * ((z - ρ : ℕ) : ℤ) * z + (z : ℤ) ^ 2 < 0) :
    (v : ℤ) ^ 2 - 3 * (v : ℤ) * ((3 * y * z - x : ℕ) : ℤ) + ((3 * y * z - x : ℕ) : ℤ) ^ 2 < 0 := by
  rcases hρ with ⟨hρ1, hρ2, hρ3⟩
  obtain ⟨v', hv', hzv'⟩ := orientedRoot_right_child h ⟨hρ1, hρ2, hρ3⟩
  have heq : v' = v := orientedRoot_unique (isMarkovTriple_right_child h) hv' hv
  rw [heq] at hzv'
  obtain ⟨_, hyw⟩ := child_bounds (lt_of_lt_of_le h.1 h.2.1) h.2.2.1 (le_trans h.2.1 h.2.2.1)
  have hyZ : (0 : ℤ) < y := by exact_mod_cast (lt_of_lt_of_le h.1 h.2.1)
  have hywZ : (y : ℤ) < (3 * y * z - x : ℕ) := by exact_mod_cast hyw
  have hρZ : ((z - ρ : ℕ) : ℤ) < z := by omega
  have hzZ : (0 : ℤ) < z := by exact_mod_cast (lt_of_lt_of_le h.1 (le_trans h.2.1 h.2.2.1))
  have hrel : (z : ℤ) * v = ((z - ρ : ℕ) : ℤ) * ((3 * y * z - x : ℕ) : ℤ) + y := by
    exact_mod_cast hzv'
  exact quadForm_child_neg hyZ hywZ hρZ hzZ hrel hF


/-! ## 6. α 下界(多项式形式)的完整初等证明

记 `F(P, Z) := P² − 3·P·Z + Z²`。本节对最大元作强归纳,证明:对每个有序 Markov 三元组
`(x, y, z)`(`z ≥ 5`)及其特征根 `u`,`F(u, z) < 0`,即 `(3z − 2u)² < 5z²`
(由 `poly_lower_iff_real_nat`,等价于 `u/z > (3 − √5)/2`)。全程只用整数运算,不需要
`Real.sqrt`,也不用笔记 §2 的 `L/κ` 不变量。关键是 §5 的半边传播(子有向根)加上一条
"反射根恒等式" `quadForm_child_reflected`:它把子节点反射根 `w − v` 的 `F` 用父节点根的
`F` 与一个交叉项表出;交叉项的符号在两种定向(`ρ = u` 与 `ρ = y − u`)下分别由
`F ≤ −y²/4` 与 `F ≤ −1` 两种粗界控制(88 个三元组上的数值复核见
`/tmp/markov-lean-interval/`)。 -/

theorem quadForm_child_reflected {x z w ρ v : ℤ} (h : z * v = ρ * w - x) :
    z ^ 2 * (v ^ 2 - 3 * v * w + w ^ 2) =
      w ^ 2 * (ρ ^ 2 - 3 * ρ * z + z ^ 2) + x * w * (3 * z - 2 * ρ) + x ^ 2 := by
  linear_combination (z * v + ρ * w - x - 3 * z * w) * h

/-- `F(u, y) = u² + u·y − y² ≤ −y²/4`(`2u ≤ y`)时的反射粗界。 -/
theorem refl_bound_quarter {x y z u : ℤ} (hx : 0 < x) (hxy : x ≤ y) (hy5 : 5 ≤ y) (hz2 : 2 * y ≤ z)
    (hu2 : 2 * u ≤ y) (hu0 : 0 ≤ u) :
    z ^ 2 * (u ^ 2 + u * y - y ^ 2) + x * z * (y + 2 * u) + x ^ 2 < 0 := by
  have hy0 : 0 < y := by linarith
  have hz10 : 10 ≤ z := by linarith
  have hA : 4 * (u * u) ≤ y * y := by
    nlinarith [mul_nonneg (show 0 ≤ y - 2 * u by linarith) (show 0 ≤ y + 2 * u by linarith)]
  have hB : 2 * u * y ≤ y * y := mul_le_mul_of_nonneg_right hu2 hy0.le
  have hC : x * z * (2 * u) ≤ y * z * y := by
    have h1 : x * z * (2 * u) ≤ x * z * y := mul_le_mul_of_nonneg_left hu2 (by positivity)
    have h2 : x * z ≤ y * z := mul_le_mul_of_nonneg_right hxy (by linarith)
    have h3 : x * z * y ≤ y * z * y := mul_le_mul_of_nonneg_right h2 hy0.le
    linarith
  have hD : x * z * y ≤ y * z * y := by
    have h2 : x * z ≤ y * z := mul_le_mul_of_nonneg_right hxy (by linarith)
    exact mul_le_mul_of_nonneg_right h2 hy0.le
  have hE : x * x ≤ y * y := mul_le_mul hxy hxy (by linarith) (by linarith)
  have hA' : 4 * (u * u) * (z * z) ≤ (y * y) * (z * z) :=
    mul_le_mul_of_nonneg_right hA (by positivity)
  have hB' : 2 * u * y * (2 * (z * z)) ≤ (y * y) * (2 * (z * z)) :=
    mul_le_mul_of_nonneg_right hB (by positivity)
  have hC' : x * z * (2 * u) * 4 ≤ y * z * y * 4 := mul_le_mul_of_nonneg_right hC (by norm_num)
  have hD' : x * z * y * 4 ≤ y * z * y * 4 := mul_le_mul_of_nonneg_right hD (by norm_num)
  have hE' : (x * x) * 4 ≤ (y * y) * 4 := mul_le_mul_of_nonneg_right hE (by norm_num)
  have h4 : 4 * (z ^ 2 * (u ^ 2 + u * y - y ^ 2) + x * z * (y + 2 * u) + x ^ 2) ≤
      y ^ 2 * (8 * z + 4 - z ^ 2) := by
    linarith [show 4 * (z ^ 2 * (u ^ 2 + u * y - y ^ 2) + x * z * (y + 2 * u) + x ^ 2) =
        4 * (u * u) * (z * z) + 2 * u * y * (2 * (z * z)) - 4 * (z * z) * (y * y) +
          x * z * y * 4 + x * z * (2 * u) * 4 + (x * x) * 4 by ring,
      show y ^ 2 * (8 * z + 4 - z ^ 2) = (y * y) * (z * z) + (y * y) * (2 * (z * z)) -
          4 * (z * z) * (y * y) + y * z * y * 4 + y * z * y * 4 + (y * y) * 4 by ring]
  have hzq : 8 * z + 4 < z ^ 2 := by nlinarith
  have hneg : y ^ 2 * (8 * z + 4 - z ^ 2) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (by linarith)
  linarith

theorem refl_bound_quarter' {x y z q' : ℤ} (hx : 0 < x) (hxy : x ≤ y) (hy5 : 5 ≤ y)
    (hz2 : 2 * y ≤ z) (hq' : y ≤ 2 * q') (hq'y : q' ≤ y) :
    z ^ 2 * (q' ^ 2 - 3 * q' * y + y ^ 2) + x * z * (3 * y - 2 * q') + x ^ 2 < 0 := by
  have h := refl_bound_quarter hx hxy hy5 hz2 (u := y - q') (by linarith) (by linarith)
  have hid : z ^ 2 * (q' ^ 2 - 3 * q' * y + y ^ 2) + x * z * (3 * y - 2 * q') + x ^ 2 =
      z ^ 2 * ((y - q') ^ 2 + (y - q') * y - y ^ 2) + x * z * (y + 2 * (y - q')) + x ^ 2 := by ring
  linarith

/-- `F(u, y) ≤ −1` 时的反射粗界(左子节点):`z² > x·z·(3y − 2u) + x²`。 -/
theorem refl_bound_one {x y z u z' : ℤ} (hx : 0 < x) (hxy : x ≤ y) (hy5 : 5 ≤ y) (hz2 : 2 * y ≤ z)
    (hz' : 2 * z' ≤ y) (hu3 : y < 3 * u) (hrel : z + z' = 3 * x * y) :
    z ^ 2 + x * z * (2 * u - 3 * y) - x ^ 2 > 0 := by
  have hy0 : 0 < y := by linarith
  have h6 : y * (4 * x - 3) < 6 * (2 * x * u - z') := by nlinarith
  have hApos : 0 < 2 * x * u - z' := by nlinarith
  have hmul : y * (4 * x - 3) * z < 6 * (2 * x * u - z') * z :=
    mul_lt_mul_of_pos_right h6 (by linarith)
  have hzB : y * (4 * x - 3) * (2 * y) ≤ y * (4 * x - 3) * z :=
    mul_le_mul_of_nonneg_left hz2 (by nlinarith)
  have hB : 6 * x ^ 2 < y * (4 * x - 3) * (2 * y) := by
    rcases le_or_gt x 1 with hx1 | hx2
    · have hxeq : x = 1 := by omega
      subst hxeq
      nlinarith
    · have h45 : 5 ≤ 4 * x - 3 := by linarith
      have hyx : x ^ 2 ≤ y ^ 2 := by nlinarith
      have hm : 5 * x ^ 2 ≤ y ^ 2 * (4 * x - 3) := by
        have h0 := mul_le_mul hyx h45 (by positivity) (by positivity)
        linarith only [h0, show x ^ 2 * 5 = 5 * x ^ 2 by ring]
      have hid : y * (4 * x - 3) * (2 * y) = 2 * (y ^ 2 * (4 * x - 3)) := by ring
      have hx2sq : 0 < x ^ 2 := by positivity
      rw [hid]
      linarith only [hm, hx2sq]
  have h6z : 6 * x ^ 2 < 6 * (2 * x * u - z') * z := by linarith
  have hzx : x ^ 2 < (2 * x * u - z') * z := by linarith
  have hid : z ^ 2 + x * z * (2 * u - 3 * y) - x ^ 2 = (2 * x * u - z') * z - x ^ 2 := by
    linear_combination z * hrel
  linarith

/-! ## 三步引理(ℕ 输入) -/

theorem step_direct {a y n q v : ℕ} (ha : 0 < a) (han : a < n) (hq : q < y) (hy : 0 < y)
    (h : y * v = q * n + a) (hF : (q : ℤ) ^ 2 - 3 * (q : ℤ) * y + (y : ℤ) ^ 2 < 0) :
    (v : ℤ) ^ 2 - 3 * (v : ℤ) * n + (n : ℤ) ^ 2 < 0 := by
  have hZ : (y : ℤ) * v = q * n + a := by exact_mod_cast h
  exact quadForm_child_neg (by exact_mod_cast ha) (by exact_mod_cast han) (by exact_mod_cast hq)
    (by exact_mod_cast hy) hZ hF

theorem step_reflected_one {a y n q v : ℕ} (hvn : v ≤ n) (hq : q ≤ y)
    (h : y * v = q * n + a)
    (hF : ((y - q : ℕ) : ℤ) ^ 2 - 3 * ((y - q : ℕ) : ℤ) * y + (y : ℤ) ^ 2 ≤ -1)
    (hnum : (n : ℤ) ^ 2 + a * n * (2 * ((y - q : ℕ) : ℤ) - 3 * y) - a ^ 2 > 0) :
    ((n - v : ℕ) : ℤ) ^ 2 - 3 * ((n - v : ℕ) : ℤ) * n + (n : ℤ) ^ 2 < 0 := by
  have hZ : (y : ℤ) * v = q * n + a := by exact_mod_cast h
  have hs1 : ((n - v : ℕ) : ℤ) = (n : ℤ) - v := Int.ofNat_sub hvn
  have hs2 : ((y - q : ℕ) : ℤ) = (y : ℤ) - q := Int.ofNat_sub hq
  have hrel : (y : ℤ) * ((n - v : ℕ) : ℤ) = ((y - q : ℕ) : ℤ) * n - a := by
    rw [hs1, hs2]
    linear_combination -hZ
  have hid := quadForm_child_reflected hrel
  have h1 : (n : ℤ) ^ 2 * (((y - q : ℕ) : ℤ) ^ 2 - 3 * ((y - q : ℕ) : ℤ) * y + (y : ℤ) ^ 2) ≤
      -((n : ℤ) ^ 2) := by
    have hm := mul_le_mul_of_nonneg_left hF (sq_nonneg (n : ℤ))
    linarith [show (n : ℤ) ^ 2 * (((y - q : ℕ) : ℤ) ^ 2 - 3 * ((y - q : ℕ) : ℤ) * y + (y : ℤ) ^ 2) =
        (n : ℤ) ^ 2 * (((y - q : ℕ) : ℤ) ^ 2 - 3 * ((y - q : ℕ) : ℤ) * y + (y : ℤ) ^ 2) by ring,
      show (n : ℤ) ^ 2 * (-1) = -((n : ℤ) ^ 2) by ring]
  have hid2 : (n : ℤ) ^ 2 * (((y - q : ℕ) : ℤ) ^ 2 - 3 * ((y - q : ℕ) : ℤ) * y + (y : ℤ) ^ 2) +
      a * n * (3 * y - 2 * ((y - q : ℕ) : ℤ)) + a ^ 2 =
      (n : ℤ) ^ 2 * (((y - q : ℕ) : ℤ) ^ 2 - 3 * ((y - q : ℕ) : ℤ) * y + (y : ℤ) ^ 2) + (n : ℤ) ^ 2 -
        ((n : ℤ) ^ 2 + a * n * (2 * ((y - q : ℕ) : ℤ) - 3 * y) - a ^ 2) := by ring
  have hlt : (y : ℤ) ^ 2 * (((n - v : ℕ) : ℤ) ^ 2 - 3 * ((n - v : ℕ) : ℤ) * n + (n : ℤ) ^ 2) < 0 := by
    linarith
  by_contra hge
  have hge' : 0 ≤ ((n - v : ℕ) : ℤ) ^ 2 - 3 * ((n - v : ℕ) : ℤ) * n + (n : ℤ) ^ 2 := by linarith
  have hnn := mul_nonneg (sq_nonneg (y : ℤ)) hge'
  linarith

theorem step_reflected_quarter {a y n q v : ℕ} (ha : 0 < a) (hay : a ≤ y) (hy5 : 5 ≤ y)
    (hn2 : 2 * y ≤ n) (hvn : v ≤ n) (hq : q ≤ y) (h : y * v = q * n + a) (hq2 : 2 * q ≤ y) :
    ((n - v : ℕ) : ℤ) ^ 2 - 3 * ((n - v : ℕ) : ℤ) * n + (n : ℤ) ^ 2 < 0 := by
  have hZ : (y : ℤ) * v = q * n + a := by exact_mod_cast h
  have hs1 : ((n - v : ℕ) : ℤ) = (n : ℤ) - v := Int.ofNat_sub hvn
  have hs2 : ((y - q : ℕ) : ℤ) = (y : ℤ) - q := Int.ofNat_sub hq
  have hrel : (y : ℤ) * ((n - v : ℕ) : ℤ) = ((y - q : ℕ) : ℤ) * n - a := by
    rw [hs1, hs2]
    linear_combination -hZ
  have hid := quadForm_child_reflected hrel
  have hnum := refl_bound_quarter' (x := a) (y := y) (z := n) (q' := ((y - q : ℕ) : ℤ))
    (by exact_mod_cast ha) (by exact_mod_cast hay) (by exact_mod_cast hy5) (by exact_mod_cast hn2)
    (by rw [hs2]; omega) (by rw [hs2]; omega)
  have hlt : (y : ℤ) ^ 2 * (((n - v : ℕ) : ℤ) ^ 2 - 3 * ((n - v : ℕ) : ℤ) * n + (n : ℤ) ^ 2) < 0 := by
    linarith
  by_contra hge
  have hge' : 0 ≤ ((n - v : ℕ) : ℤ) ^ 2 - 3 * ((n - v : ℕ) : ℤ) * n + (n : ℤ) ^ 2 := by linarith
  have hnn := mul_nonneg (sq_nonneg (y : ℤ)) hge'
  linarith

/-- `F(u, y) < 0 ⟹ y < 3u`。 -/
theorem gt_third_of_F_neg {u y : ℕ} (hF : (u : ℤ) ^ 2 - 3 * (u : ℤ) * y + (y : ℤ) ^ 2 < 0) :
    y < 3 * u := by
  by_contra hle
  have hleZ : 3 * (u : ℤ) ≤ y := by omega
  have hnn : 0 ≤ (y - 3 * (u : ℤ)) * y + (u : ℤ) ^ 2 :=
    add_nonneg (mul_nonneg (by linarith) (by positivity)) (sq_nonneg _)
  have hid : (u : ℤ) ^ 2 - 3 * (u : ℤ) * y + (y : ℤ) ^ 2 = (y - 3 * (u : ℤ)) * y + (u : ℤ) ^ 2 := by
    ring
  linarith only [hid, hnn, hF]

/-- `2u < y ⟹ F(y − u, y) = u² + u·y − y² < 0`。 -/
theorem F_reflected_triv {u y : ℕ} (hu2 : 2 * u < y) :
    ((y - u : ℕ) : ℤ) ^ 2 - 3 * ((y - u : ℕ) : ℤ) * y + (y : ℤ) ^ 2 < 0 := by
  have hy0Z : (0 : ℤ) < y := by exact_mod_cast (by omega : 0 < y)
  have hs : ((y - u : ℕ) : ℤ) = (y : ℤ) - u := Int.ofNat_sub (by omega)
  rw [hs]
  have hid : ((y : ℤ) - u) ^ 2 - 3 * ((y : ℤ) - u) * y + (y : ℤ) ^ 2 =
      (u : ℤ) ^ 2 + (u : ℤ) * y - (y : ℤ) ^ 2 := by ring
  rw [hid]
  have h2u : 2 * (u : ℤ) ≤ y := by omega
  have hq1 : (2 * (u : ℤ)) ^ 2 ≤ (y : ℤ) ^ 2 := pow_le_pow_left₀ (by positivity) h2u 2
  have hq2 : 2 * (u : ℤ) * y ≤ (y : ℤ) ^ 2 := by
    have hm := mul_le_mul_of_nonneg_right h2u hy0Z.le
    linarith only [hm, show (y : ℤ) * y = (y : ℤ) ^ 2 by ring]
  have h4 : 4 * ((u : ℤ) ^ 2 + (u : ℤ) * y - (y : ℤ) ^ 2) ≤ -((y : ℤ) ^ 2) := by
    linarith only [hq1, hq2, show 4 * ((u : ℤ) ^ 2 + (u : ℤ) * y - (y : ℤ) ^ 2) =
      (2 * (u : ℤ)) ^ 2 + 2 * (2 * (u : ℤ) * y) - 4 * (y : ℤ) ^ 2 by ring]
  have hy2 : 0 < (y : ℤ) ^ 2 := by positivity
  linarith only [h4, hy2]

/-! ## 主定理 -/

theorem charRoot_lower {x y z u : ℕ} (h : MarkovUnicity.IsMarkovTriple x y z) (hz : 5 ≤ z)
    (hu : MarkovUnicity.IsCharRoot x y z u) :
    (u : ℤ) ^ 2 - 3 * (u : ℤ) * z + (z : ℤ) ^ 2 < 0 := by
  suffices hall : ∀ n x y : ℕ, MarkovUnicity.IsMarkovTriple x y n → 5 ≤ n →
      ∀ u : ℕ, MarkovUnicity.IsCharRoot x y n u → (u : ℤ) ^ 2 - 3 * (u : ℤ) * n + (n : ℤ) ^ 2 < 0 from
    hall z x y h hz u hu
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x y hn hn5 u hu
    by_cases hn_eq : n = 5
    · subst hn_eq
      rcases MarkovUnicity.markov_eq_five_iff.mp hn with ⟨rfl, rfl⟩
      have hu2 : u = 2 := MarkovUnicity.markov_charRoot_unique hn hu isCharRoot_1_2_5
      subst hu2
      norm_num
    · have hn_gt : 5 < n := by omega
      have hy5 : 5 ≤ y := MarkovUnicity.markov_y_ge_five_of_gt_five hn hn_gt
      obtain ⟨hn_lt, hz'_pos, hz'_lt, hpar⟩ := MarkovUnicity.markov_vieta_descend hn hn5
      obtain ⟨hx1, hx_lt_y, hy_lt_n⟩ := MarkovUnicity.markov_strict_of_ge_five hn hn5
      obtain ⟨hx, hxy, hyn, heq⟩ := hn
      have hn' : MarkovUnicity.IsMarkovTriple x y n := ⟨hx, hxy, hyn, heq⟩
      set z' := 3 * x * y - n
      have hrel : z' + n = 3 * x * y := Nat.sub_add_cancel hn_lt.le
      have hz2 : 2 * y ≤ n := by
        have : 3 * y ≤ 3 * x * y := by
          calc 3 * y = 3 * y * 1 := by ring
            _ ≤ 3 * y * x := Nat.mul_le_mul_left _ hx
            _ = 3 * x * y := by ring
        omega
      have hxn : x < n := lt_trans hx_lt_y hy_lt_n
      have hsub : 3 * x * y - z' = n := Nat.sub_sub_self hn_lt.le
      have hrelZ : (n : ℤ) + z' = 3 * x * y := by
        have h1 : n + z' = 3 * x * y := by rw [add_comm]; exact hrel
        exact_mod_cast h1
      rcases le_total x z' with hxz' | hz'x
      · -- 左子节点:父 (x, z', y)
        have hpar' : MarkovUnicity.IsMarkovTriple x z' y := by
          rwa [min_eq_left hxz', max_eq_right hxz'] at hpar
        obtain ⟨up, hup⟩ := MarkovUnicity.markov_exists_charRoot hpar' hy5
        have hFup : (up : ℤ) ^ 2 - 3 * (up : ℤ) * y + (y : ℤ) ^ 2 < 0 :=
          ih y hy_lt_n x z' hpar' hy5 up hup
        rcases hup with ⟨hup1, hup2, hupsq, hupc⟩
        have hup3 : y < 3 * up := gt_third_of_F_neg hFup
        have hF1 : (up : ℤ) ^ 2 - 3 * (up : ℤ) * y + (y : ℤ) ^ 2 ≤ -1 := by omega
        have hFtriv : ((y - up : ℕ) : ℤ) ^ 2 - 3 * ((y - up : ℕ) : ℤ) * y + (y : ℤ) ^ 2 < 0 :=
          F_reflected_triv hup2
        rcases orientedRoot_of_charRoot ⟨hup1, hup2, hupsq, hupc⟩ with hρ | hρ
        · -- 父有向根 ρ = up
          obtain ⟨v, hv, hyv⟩ := orientedRoot_left_child hpar' hρ
          rw [hsub] at hv hyv
          rcases orientedRoot_of_charRoot hu with hu1 | hu2
          · have hvu : v = u := orientedRoot_unique hn' hv hu1
            have hs := step_direct hx hxn hρ.2.1 (by omega) hyv hFup
            rw [hvu] at hs
            exact hs
          · have hvu : v = n - u := orientedRoot_unique hn' hv hu2
            have hs := step_reflected_quarter hx hxy hy5 hz2 hv.2.1.le hρ.2.1.le hyv hup2.le
            rw [hvu] at hs
            have hnn : n - (n - u) = u := Nat.sub_sub_self (by have := hu.2.1; omega)
            rw [hnn] at hs
            exact hs
        · -- 父有向根 ρ = y − up
          obtain ⟨v, hv, hyv⟩ := orientedRoot_left_child hpar' hρ
          rw [hsub] at hv hyv
          rcases orientedRoot_of_charRoot hu with hu1 | hu2
          · have hvu : v = u := orientedRoot_unique hn' hv hu1
            have hs := step_direct hx hxn hρ.2.1 (by omega) hyv hFtriv
            rw [hvu] at hs
            exact hs
          · have hvu : v = n - u := orientedRoot_unique hn' hv hu2
            have hz'half : 2 * z' ≤ y := by
              have hd : MarkovUniqueness.IsMarkovTriple y z' x := by
                unfold MarkovUniqueness.IsMarkovTriple
                rw [show y ^ 2 + z' ^ 2 + x ^ 2 = x ^ 2 + z' ^ 2 + y ^ 2 by ring,
                    show 3 * y * z' * x = 3 * x * z' * y by ring]
                exact hpar'.2.2.2
              exact middle_le_half_max hx hxz' (le_of_lt hz'_lt) hd (by omega)
            have hq' : ((y - (y - up) : ℕ) : ℤ) = (up : ℤ) := by
              rw [Nat.sub_sub_self (by omega : up ≤ y)]
            have hnum : (n : ℤ) ^ 2 + x * n * (2 * ((y - (y - up) : ℕ) : ℤ) - 3 * y) - x ^ 2 > 0 := by
              rw [hq']
              exact refl_bound_one (by exact_mod_cast hx) (by exact_mod_cast hxy)
                (by exact_mod_cast hy5) (by exact_mod_cast hz2) (by exact_mod_cast hz'half)
                (by exact_mod_cast hup3) hrelZ
            have hFq' : ((y - (y - up) : ℕ) : ℤ) ^ 2 - 3 * ((y - (y - up) : ℕ) : ℤ) * y +
                (y : ℤ) ^ 2 ≤ -1 := by
              rw [hq']; exact hF1
            have hs := step_reflected_one hv.2.1.le hρ.2.1.le hyv hFq' hnum
            rw [hvu] at hs
            have hnn : n - (n - u) = u := Nat.sub_sub_self (by have := hu.2.1; omega)
            rw [hnn] at hs
            exact hs
      · -- 右子节点:父 (z', x, y)
        have hpar' : MarkovUnicity.IsMarkovTriple z' x y := by
          rwa [min_eq_right hz'x, max_eq_left hz'x] at hpar
        obtain ⟨up, hup⟩ := MarkovUnicity.markov_exists_charRoot hpar' hy5
        have hFup : (up : ℤ) ^ 2 - 3 * (up : ℤ) * y + (y : ℤ) ^ 2 < 0 :=
          ih y hy_lt_n z' x hpar' hy5 up hup
        rcases hup with ⟨hup1, hup2, hupsq, hupc⟩
        have hup3 : y < 3 * up := gt_third_of_F_neg hFup
        have hF1 : (up : ℤ) ^ 2 - 3 * (up : ℤ) * y + (y : ℤ) ^ 2 ≤ -1 := by omega
        have hFtriv : ((y - up : ℕ) : ℤ) ^ 2 - 3 * ((y - up : ℕ) : ℤ) * y + (y : ℤ) ^ 2 < 0 :=
          F_reflected_triv hup2
        have hz'x_lt : z' < x := by
          by_contra hge
          have heq : z' = x := by omega
          have hpar'' : MarkovUnicity.IsMarkovTriple x x y := heq ▸ hpar'
          have := (MarkovUnicity.markov_strict_of_ge_five hpar'' hy5).2.1
          omega
        have hz'half : 2 * z' ≤ y := by
          have hd : MarkovUniqueness.IsMarkovTriple y x z' := by
            unfold MarkovUniqueness.IsMarkovTriple
            rw [show y ^ 2 + x ^ 2 + z' ^ 2 = z' ^ 2 + x ^ 2 + y ^ 2 by ring,
                show 3 * y * x * z' = 3 * z' * x * y by ring]
            exact hpar'.2.2.2
          have h2x : 2 * x ≤ y := middle_le_half_max hz'_pos (le_of_lt hz'x_lt) hxy hd (by omega)
          omega
        rcases orientedRoot_of_charRoot ⟨hup1, hup2, hupsq, hupc⟩ with hρ | hρ
        · -- 父有向根 ρ = up:子有向根由 y − up 构造
          obtain ⟨v, hv, hyv⟩ := orientedRoot_right_child hpar' hρ
          rw [hsub] at hv hyv
          rcases orientedRoot_of_charRoot hu with hu1 | hu2
          · have hvu : v = u := orientedRoot_unique hn' hv hu1
            have hs := step_direct hx hxn (by omega) (by omega) hyv hFtriv
            rw [hvu] at hs
            exact hs
          · have hvu : v = n - u := orientedRoot_unique hn' hv hu2
            have hq' : ((y - (y - up) : ℕ) : ℤ) = (up : ℤ) := by
              rw [Nat.sub_sub_self (by omega : up ≤ y)]
            have hnum : (n : ℤ) ^ 2 + x * n * (2 * ((y - (y - up) : ℕ) : ℤ) - 3 * y) - x ^ 2 > 0 := by
              rw [hq']
              exact refl_bound_one (by exact_mod_cast hx) (by exact_mod_cast hxy)
                (by exact_mod_cast hy5) (by exact_mod_cast hz2) (by exact_mod_cast hz'half)
                (by exact_mod_cast hup3) hrelZ
            have hFq' : ((y - (y - up) : ℕ) : ℤ) ^ 2 - 3 * ((y - (y - up) : ℕ) : ℤ) * y +
                (y : ℤ) ^ 2 ≤ -1 := by
              rw [hq']; exact hF1
            have hs := step_reflected_one hv.2.1.le (by omega) hyv hFq' hnum
            rw [hvu] at hs
            have hnn : n - (n - u) = u := Nat.sub_sub_self (by have := hu.2.1; omega)
            rw [hnn] at hs
            exact hs
        · -- 父有向根 ρ = y − up:子有向根由 up 构造
          obtain ⟨v, hv, hyv⟩ := orientedRoot_right_child hpar' hρ
          rw [hsub] at hv hyv
          have hyv' : y * v = up * n + x := by
            rw [Nat.sub_sub_self (by omega : up ≤ y)] at hyv
            exact hyv
          rcases orientedRoot_of_charRoot hu with hu1 | hu2
          · have hvu : v = u := orientedRoot_unique hn' hv hu1
            have hs := step_direct hx hxn (by omega) (by omega) hyv' hFup
            rw [hvu] at hs
            exact hs
          · have hvu : v = n - u := orientedRoot_unique hn' hv hu2
            have hs := step_reflected_quarter hx hxy hy5 hz2 hv.2.1.le (by omega) hyv' (by omega)
            rw [hvu] at hs
            have hnn : n - (n - u) = u := Nat.sub_sub_self (by have := hu.2.1; omega)
            rw [hnn] at hs
            exact hs

/-! ## 推论:多项式形式与弱有理界的下半 -/

/-- α 下界的多项式形式(升序):`(3z − 2u)² < 5z²`。 -/
theorem charRoot_lower_poly {x y z u : ℕ} (h : MarkovUnicity.IsMarkovTriple x y z) (hz : 5 ≤ z)
    (hu : MarkovUnicity.IsCharRoot x y z u) :
    (3 * z - 2 * u) ^ 2 < 5 * z ^ 2 := by
  have hF := charRoot_lower h hz hu
  have hid := sq_three_sub_two_eq (v := (u : ℤ)) (w := (z : ℤ))
  have hlt : (3 * (z : ℤ) - 2 * (u : ℤ)) ^ 2 < 5 * (z : ℤ) ^ 2 := by linarith
  have hcast : ((3 * z - 2 * u : ℕ) : ℤ) = 3 * (z : ℤ) - 2 * (u : ℤ) := by
    rw [Nat.cast_sub (by have := hu.2.1; omega : 2 * u ≤ 3 * z)]
    push_cast
    ring
  have hlt' : ((3 * z - 2 * u : ℕ) : ℤ) ^ 2 < 5 * (z : ℤ) ^ 2 := by rwa [hcast]
  exact_mod_cast hlt'

/-- α 下界(任务说明的降序写法 `IsCharRoot'`):`(3a − 2u)² < 5a²`,
即 `CharRootIntervalBound` 的第一个合取项。 -/
theorem isCharRoot'_lower_poly {a b c u : ℕ} (hc : 0 < c) (hcb : c ≤ b) (hba : b ≤ a)
    (h : IsMarkovTriple a b c) (ha : 5 ≤ a) (hu : IsCharRoot' a b c u) :
    (3 * a - 2 * u) ^ 2 < 5 * a ^ 2 :=
  charRoot_lower_poly (isMarkovTriple_upstream hc hcb hba h) ha
    (isCharRoot'_iff_upstream.mp hu).2.2.2

/-- 弱有理界的下半(笔记 §5):`3819·a < 10000·u`。 -/
theorem isCharRoot'_lower_rational {a b c u : ℕ} (hc : 0 < c) (hcb : c ≤ b) (hba : b ≤ a)
    (h : IsMarkovTriple a b c) (ha : 5 ≤ a) (hu : IsCharRoot' a b c u) :
    3819 * a < 10000 * u := by
  have hF := charRoot_lower (isMarkovTriple_upstream hc hcb hba h) ha
    (isCharRoot'_iff_upstream.mp hu).2.2.2
  by_contra hle
  have hle' : 10000 * u ≤ 3819 * a := by omega
  have hleZ : 10000 * (u : ℤ) ≤ 3819 * a := by exact_mod_cast hle'
  have hid : 100000000 * ((u : ℤ) ^ 2 - 3 * (u : ℤ) * a + (a : ℤ) ^ 2) =
      14761 * (a : ℤ) ^ 2 + (10000 * (u : ℤ) - 3819 * a) * (10000 * (u : ℤ) - 26181 * a) := by ring
  have h1 : 10000 * (u : ℤ) - 3819 * a ≤ 0 := by linarith
  have h2 : 10000 * (u : ℤ) - 26181 * a ≤ 0 := by linarith
  have hp : 0 ≤ (10000 * (u : ℤ) - 3819 * a) * (10000 * (u : ℤ) - 26181 * a) :=
    mul_nonneg_of_nonpos_of_nonpos h1 h2
  have hpos : 0 < 14761 * (a : ℤ) ^ 2 := by positivity
  have hbig : 0 < 100000000 * ((u : ℤ) ^ 2 - 3 * (u : ℤ) * a + (a : ℤ) ^ 2) := by linarith
  linarith

end MarkovUniqueness
