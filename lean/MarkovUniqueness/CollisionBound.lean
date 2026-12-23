import MarkovUniqueness.CharRootUpper
import MarkovUnicity.UnitaryBounds

/-!
# 区间界的碰撞推论(`notes/attack-interval.md` §4,任务 task-28)

把已机检的两块接起来:

* 特征根区间界(多项式形式,`MarkovUniqueness.CharRoot` / `MarkovUniqueness.CharRootUpper`):
  `charRoot_lower_poly`(`(3z − 2u)² < 5z²`)与 `charRoot_upper_poly`(`(u + z)² < 2z²`);
* 碰撞的酉分解(`MarkovUnicity`):`markov_collision_unitary_split`——两个同最大元 `z` 的不同有序三元组
  给出不同的特征根 `u₁ ≠ u₂`,且 `R = gcd(oddPart2 z, |u₁ − u₂|)`、`S = gcd(oddPart2 z, u₁ + u₂)`
  满足 `R * S = oddPart2 z`、`Nat.Coprime R S`、`1 < R`、`1 < S`;以及
  `theorem1_unitary_collision_bounds`(z 奇时 `27 * z + 82 ≤ (min R S) ^ 4`)。

## 主要结果

1. `charRoot_lower_rational_6` / `charRoot_upper_rational_6`:
   `381966 * z < 1000000 * u < 414214 * z`
   (`381966/10⁶ < (3 − √5)/2`,`√2 − 1 < 414214/10⁶`;全程整数,不用 `Real.sqrt`)。
2. `collision_R_lt`(推论 ①):碰撞时 `1000000 * R < 32248 * z`,即 `R < 0.032248 · z`
   (`0.032248 > β − α = (2√2 + √5 − 5)/2 = 0.0322475511…`)。
3. `collision_S_ge`(推论 ②):z 奇时 `32 ≤ S`,z 偶时 `16 ≤ S`。
4. `collision_minR_ge`(推论 ③):z 奇时 `10 ≤ R`。
5. `collision_z_ge_320`(推论 ④):z 奇时 `320 ≤ z`。

记号:全部用 `MarkovUnicity` 的升序记号 `IsMarkovTriple x y z`(`0 < x ≤ y ≤ z`)与
`IsCharRoot x y z u`。"碰撞"指两个有序三元组 `(x₁, y₁, z) ≠ (x₂, y₂, z)` 共享最大元 `z`。

全部定理都是完整证明:没有未证占位符,没有自定义公理声明,也不依赖编译器信任的判定。
-/

namespace MarkovUniqueness

/-! ## 1. 特征根的 `10⁻⁶` 精度有理界 -/

/-- 下界 `(3z − 2u)² < 5z²` 的有理形式:`381966 * z < 1000000 * u`。
(`381966/10⁶ = 0.381966 < (3 − √5)/2`。)
整数证明:若 `10⁶·u ≤ 381966·z`,则 `10⁶·(3z − 2u) ≥ 2236068·z`,平方后
`(2236068)²·z² = 5000000100624·z² > 5·10¹²·z²`,与 `(3z − 2u)² < 5z²` 矛盾。 -/
theorem charRoot_lower_rational_6 {x y z u : ℕ} (h : MarkovUnicity.IsMarkovTriple x y z)
    (hz : 5 ≤ z) (hu : MarkovUnicity.IsCharRoot x y z u) :
    381966 * z < 1000000 * u := by
  have hpoly : (3 * z - 2 * u) ^ 2 < 5 * z ^ 2 := charRoot_lower_poly h hz hu
  have h2u : 2 * u < z := hu.2.1
  by_contra hle
  have hle' : 1000000 * u ≤ 381966 * z := by omega
  have hpolyZ : (3 * (z : ℤ) - 2 * (u : ℤ)) ^ 2 < 5 * (z : ℤ) ^ 2 := by
    have h1 : ((3 * z - 2 * u : ℕ) : ℤ) ^ 2 < 5 * (z : ℤ) ^ 2 := by exact_mod_cast hpoly
    have hcast : ((3 * z - 2 * u : ℕ) : ℤ) = 3 * (z : ℤ) - 2 * (u : ℤ) := by
      rw [Nat.cast_sub (by omega : 2 * u ≤ 3 * z)]
      push_cast
      ring
    rwa [hcast] at h1
  have hleZ : 1000000 * (u : ℤ) ≤ 381966 * (z : ℤ) := by exact_mod_cast hle'
  have hdZ : 2236068 * (z : ℤ) ≤ 1000000 * (3 * (z : ℤ) - 2 * (u : ℤ)) := by linarith
  have hsq : (2236068 * (z : ℤ)) ^ 2 ≤ (1000000 * (3 * (z : ℤ) - 2 * (u : ℤ))) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (by norm_num) (Nat.cast_nonneg z)) hdZ 2
  have hid : (1000000 * (3 * (z : ℤ) - 2 * (u : ℤ))) ^ 2 =
      1000000000000 * (3 * (z : ℤ) - 2 * (u : ℤ)) ^ 2 := by ring
  have hid2 : (2236068 * (z : ℤ)) ^ 2 = 5000000100624 * (z : ℤ) ^ 2 := by ring
  rw [hid, hid2] at hsq
  have hzpos : (0 : ℤ) < z := by omega
  have hgt : 5000000000000 * (z : ℤ) ^ 2 < 5000000100624 * (z : ℤ) ^ 2 :=
    mul_lt_mul_of_pos_right (by norm_num) (pow_pos hzpos 2)
  have hpolyZ' :
      1000000000000 * (3 * (z : ℤ) - 2 * (u : ℤ)) ^ 2 < 5000000000000 * (z : ℤ) ^ 2 := by
    linarith
  linarith

/-- 上界 `(u + z)² < 2z²` 的有理形式:`1000000 * u < 414214 * z`。
(`414214/10⁶ = 0.414214 > √2 − 1`。)
整数证明:若 `414214·z ≤ 10⁶·u`,则 `10⁶·(u + z) ≥ 1414214·z`,平方后
`(1414214)²·z² = 2000001237796·z² > 2·10¹²·z²`,与 `(u + z)² < 2z²` 矛盾。 -/
theorem charRoot_upper_rational_6 {x y z u : ℕ} (h : MarkovUnicity.IsMarkovTriple x y z)
    (hz : 5 ≤ z) (hu : MarkovUnicity.IsCharRoot x y z u) :
    1000000 * u < 414214 * z := by
  have hpoly : (u + z) ^ 2 < 2 * z ^ 2 := charRoot_upper_poly h hz hu
  by_contra hle
  have hle' : 414214 * z ≤ 1000000 * u := by omega
  have hpolyZ : ((u : ℤ) + z) ^ 2 < 2 * (z : ℤ) ^ 2 := by exact_mod_cast hpoly
  have hleZ : 414214 * (z : ℤ) ≤ 1000000 * (u : ℤ) := by exact_mod_cast hle'
  have hdZ : 1414214 * (z : ℤ) ≤ 1000000 * ((u : ℤ) + z) := by linarith
  have hsq : (1414214 * (z : ℤ)) ^ 2 ≤ (1000000 * ((u : ℤ) + z)) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (by norm_num) (Nat.cast_nonneg z)) hdZ 2
  have hid : (1000000 * ((u : ℤ) + z)) ^ 2 = 1000000000000 * ((u : ℤ) + z) ^ 2 := by ring
  have hid2 : (1414214 * (z : ℤ)) ^ 2 = 2000001237796 * (z : ℤ) ^ 2 := by ring
  rw [hid, hid2] at hsq
  have hzpos : (0 : ℤ) < z := by omega
  have hgt : 2000000000000 * (z : ℤ) ^ 2 < 2000001237796 * (z : ℤ) ^ 2 :=
    mul_lt_mul_of_pos_right (by norm_num) (pow_pos hzpos 2)
  have hpolyZ' : 1000000000000 * ((u : ℤ) + z) ^ 2 < 2000000000000 * (z : ℤ) ^ 2 := by linarith
  linarith

/-! ## 2. 两个特征根之差与 `R` 的上界 -/

/-- 两个特征根之差:`1000000 * |u₁ − u₂| < 32248 * z`(`414214 − 381966 = 32248`)。
(不需要 `u₁ ≠ u₂`:`u₁ = u₂` 时两边是 `0 < 32248·z`。) -/
theorem charRoot_pair_gap {x₁ y₁ x₂ y₂ z u₁ u₂ : ℕ}
    (h₁ : MarkovUnicity.IsMarkovTriple x₁ y₁ z) (h₂ : MarkovUnicity.IsMarkovTriple x₂ y₂ z)
    (hz : 5 ≤ z) (hu₁ : MarkovUnicity.IsCharRoot x₁ y₁ z u₁)
    (hu₂ : MarkovUnicity.IsCharRoot x₂ y₂ z u₂) :
    1000000 * Int.natAbs ((u₁ : ℤ) - u₂) < 32248 * z := by
  have hlo₁ := charRoot_lower_rational_6 h₁ hz hu₁
  have hup₁ := charRoot_upper_rational_6 h₁ hz hu₁
  have hlo₂ := charRoot_lower_rational_6 h₂ hz hu₂
  have hup₂ := charRoot_upper_rational_6 h₂ hz hu₂
  rcases le_total u₁ u₂ with h | h
  · have habs : Int.natAbs ((u₁ : ℤ) - u₂) = u₂ - u₁ := by omega
    rw [habs]
    have hsub : 1000000 * (u₂ - u₁) + 1000000 * u₁ = 1000000 * u₂ := by
      rw [Nat.mul_sub_left_distrib, Nat.sub_add_cancel (Nat.mul_le_mul_left 1000000 h)]
    linarith
  · have habs : Int.natAbs ((u₁ : ℤ) - u₂) = u₁ - u₂ := by omega
    rw [habs]
    have hsub : 1000000 * (u₁ - u₂) + 1000000 * u₂ = 1000000 * u₁ := by
      rw [Nat.mul_sub_left_distrib, Nat.sub_add_cancel (Nat.mul_le_mul_left 1000000 h)]
    linarith

/-- 推论 ① 的核心形式(给定特征根):`R = gcd(oddPart2 z, |u₁ − u₂|)` 满足
`1000000 * R < 32248 * z`。(用到 `u₁ ≠ u₂`:`R ≤ |u₁ − u₂|` 需要 `0 < |u₁ − u₂|`。) -/
theorem charRoot_pair_R_lt {x₁ y₁ x₂ y₂ z u₁ u₂ : ℕ}
    (h₁ : MarkovUnicity.IsMarkovTriple x₁ y₁ z) (h₂ : MarkovUnicity.IsMarkovTriple x₂ y₂ z)
    (hz : 5 ≤ z) (hu₁ : MarkovUnicity.IsCharRoot x₁ y₁ z u₁)
    (hu₂ : MarkovUnicity.IsCharRoot x₂ y₂ z u₂) (hune : u₁ ≠ u₂) :
    1000000 * Nat.gcd (MarkovUnicity.oddPart2 z) (Int.natAbs ((u₁ : ℤ) - u₂)) < 32248 * z := by
  have hgap := charRoot_pair_gap h₁ h₂ hz hu₁ hu₂
  have hpos : 0 < Int.natAbs ((u₁ : ℤ) - u₂) := by omega
  have hle : Nat.gcd (MarkovUnicity.oddPart2 z) (Int.natAbs ((u₁ : ℤ) - u₂)) ≤
      Int.natAbs ((u₁ : ℤ) - u₂) := Nat.gcd_le_right (MarkovUnicity.oddPart2 z) hpos
  have hmul : 1000000 * Nat.gcd (MarkovUnicity.oddPart2 z) (Int.natAbs ((u₁ : ℤ) - u₂)) ≤
      1000000 * Int.natAbs ((u₁ : ℤ) - u₂) := Nat.mul_le_mul_left 1000000 hle
  linarith

/-- **推论 ① `collision_R_lt`**:碰撞时 `1000000 * R < 32248 * z`,即 `R < 0.032248 · z`。
`u₁, u₂, R, S` 是 `markov_collision_unitary_split` 给出的那一份(结论里同时保留该引理的全部输出)。 -/
theorem collision_R_lt {x₁ y₁ x₂ y₂ z : ℕ}
    (h₁ : MarkovUnicity.IsMarkovTriple x₁ y₁ z) (h₂ : MarkovUnicity.IsMarkovTriple x₂ y₂ z)
    (hne : (x₁, y₁) ≠ (x₂, y₂)) :
    ∃ u₁ u₂ : ℕ,
      MarkovUnicity.IsCharRoot x₁ y₁ z u₁ ∧ MarkovUnicity.IsCharRoot x₂ y₂ z u₂ ∧ u₁ ≠ u₂ ∧
      let zt := MarkovUnicity.oddPart2 z
      let R := Nat.gcd zt (Int.natAbs ((u₁ : ℤ) - u₂))
      let S := Nat.gcd zt (u₁ + u₂)
      R * S = zt ∧ Nat.Coprime R S ∧ 1 < R ∧ 1 < S ∧
      1000000 * R < 32248 * z := by
  rcases MarkovUnicity.markov_collision_unitary_split h₁ h₂ hne with
    ⟨hz5, u₁, u₂, hu₁, hu₂, hune, hRS, hcop, hR1, hS1⟩
  exact ⟨u₁, u₂, hu₁, hu₂, hune, hRS, hcop, hR1, hS1, charRoot_pair_R_lt h₁ h₂ hz5 hu₁ hu₂ hune⟩

/-! ## 3. `S` 的下界 -/

/-- 推论 ② 的核心形式(z 奇):`S = gcd(oddPart2 z, u₁ + u₂)` 满足 `32 ≤ S`。
由 `R * S = z`(z 奇时 `oddPart2 z = z`)与 `10⁶·R < 32248·z`:若 `S ≤ 31`,则
`10⁶·z ≤ 31·10⁶·R < 31·32248·z = 999688·z < 10⁶·z`,矛盾。 -/
theorem collision_S_ge_odd_of {x₁ y₁ x₂ y₂ z u₁ u₂ : ℕ}
    (h₁ : MarkovUnicity.IsMarkovTriple x₁ y₁ z) (h₂ : MarkovUnicity.IsMarkovTriple x₂ y₂ z)
    (hz : 5 ≤ z) (hu₁ : MarkovUnicity.IsCharRoot x₁ y₁ z u₁)
    (hu₂ : MarkovUnicity.IsCharRoot x₂ y₂ z u₂) (hune : u₁ ≠ u₂)
    (hRS : Nat.gcd (MarkovUnicity.oddPart2 z) (Int.natAbs ((u₁ : ℤ) - u₂)) *
        Nat.gcd (MarkovUnicity.oddPart2 z) (u₁ + u₂) = MarkovUnicity.oddPart2 z)
    (hodd : z % 2 = 1) :
    32 ≤ Nat.gcd (MarkovUnicity.oddPart2 z) (u₁ + u₂) := by
  set R := Nat.gcd (MarkovUnicity.oddPart2 z) (Int.natAbs ((u₁ : ℤ) - u₂))
  set S := Nat.gcd (MarkovUnicity.oddPart2 z) (u₁ + u₂)
  have hR : 1000000 * R < 32248 * z := charRoot_pair_R_lt h₁ h₂ hz hu₁ hu₂ hune
  have hzt : MarkovUnicity.oddPart2 z = z := by unfold MarkovUnicity.oddPart2; simp [hodd]
  have hRSz : R * S = z := by rw [hRS, hzt]
  have hzpos : 0 < z := by omega
  by_contra hlt
  have hS31 : S ≤ 31 := by omega
  have hzle : z ≤ 31 * R := by
    calc z = R * S := hRSz.symm
      _ ≤ R * 31 := Nat.mul_le_mul_left R hS31
      _ = 31 * R := by ring
  have h1 : 1000000 * z ≤ 31 * (1000000 * R) := by
    calc 1000000 * z ≤ 1000000 * (31 * R) := Nat.mul_le_mul_left 1000000 hzle
      _ = 31 * (1000000 * R) := by ring
  have h2 : 31 * (1000000 * R) < 31 * (32248 * z) := Nat.mul_lt_mul_of_pos_left hR (by norm_num)
  have h3 : 31 * (32248 * z) = 999688 * z := by ring
  have h4 : 999688 * z < 1000000 * z := Nat.mul_lt_mul_of_pos_right (by norm_num) hzpos
  linarith

/-- 推论 ② 的核心形式(z 偶):`S = gcd(oddPart2 z, u₁ + u₂)` 满足 `16 ≤ S`。
z 偶时 `oddPart2 z = z / 2`,故 `2·R·S = z`;若 `S ≤ 15`,则
`10⁶·z ≤ 30·10⁶·R < 30·32248·z = 967440·z < 10⁶·z`,矛盾。 -/
theorem collision_S_ge_even_of {x₁ y₁ x₂ y₂ z u₁ u₂ : ℕ}
    (h₁ : MarkovUnicity.IsMarkovTriple x₁ y₁ z) (h₂ : MarkovUnicity.IsMarkovTriple x₂ y₂ z)
    (hz : 5 ≤ z) (hu₁ : MarkovUnicity.IsCharRoot x₁ y₁ z u₁)
    (hu₂ : MarkovUnicity.IsCharRoot x₂ y₂ z u₂) (hune : u₁ ≠ u₂)
    (hRS : Nat.gcd (MarkovUnicity.oddPart2 z) (Int.natAbs ((u₁ : ℤ) - u₂)) *
        Nat.gcd (MarkovUnicity.oddPart2 z) (u₁ + u₂) = MarkovUnicity.oddPart2 z)
    (hev : z % 2 = 0) :
    16 ≤ Nat.gcd (MarkovUnicity.oddPart2 z) (u₁ + u₂) := by
  set R := Nat.gcd (MarkovUnicity.oddPart2 z) (Int.natAbs ((u₁ : ℤ) - u₂))
  set S := Nat.gcd (MarkovUnicity.oddPart2 z) (u₁ + u₂)
  have hR : 1000000 * R < 32248 * z := charRoot_pair_R_lt h₁ h₂ hz hu₁ hu₂ hune
  have hzt : MarkovUnicity.oddPart2 z = z / 2 := by unfold MarkovUnicity.oddPart2; simp [hev]
  have hRSz : 2 * (R * S) = z := by
    have : R * S = z / 2 := by rw [hRS, hzt]
    omega
  have hzpos : 0 < z := by omega
  by_contra hlt
  have hS15 : S ≤ 15 := by omega
  have hzle : z ≤ 30 * R := by
    calc z = 2 * (R * S) := hRSz.symm
      _ = 2 * R * S := by ring
      _ ≤ 2 * R * 15 := Nat.mul_le_mul_left (2 * R) hS15
      _ = 30 * R := by ring
  have h1 : 1000000 * z ≤ 30 * (1000000 * R) := by
    calc 1000000 * z ≤ 1000000 * (30 * R) := Nat.mul_le_mul_left 1000000 hzle
      _ = 30 * (1000000 * R) := by ring
  have h2 : 30 * (1000000 * R) < 30 * (32248 * z) := Nat.mul_lt_mul_of_pos_left hR (by norm_num)
  have h3 : 30 * (32248 * z) = 967440 * z := by ring
  have h4 : 967440 * z < 1000000 * z := Nat.mul_lt_mul_of_pos_right (by norm_num) hzpos
  linarith

/-- **推论 ② `collision_S_ge`**:碰撞时,z 奇则 `32 ≤ S`,z 偶则 `16 ≤ S`。 -/
theorem collision_S_ge {x₁ y₁ x₂ y₂ z : ℕ}
    (h₁ : MarkovUnicity.IsMarkovTriple x₁ y₁ z) (h₂ : MarkovUnicity.IsMarkovTriple x₂ y₂ z)
    (hne : (x₁, y₁) ≠ (x₂, y₂)) :
    ∃ u₁ u₂ : ℕ,
      MarkovUnicity.IsCharRoot x₁ y₁ z u₁ ∧ MarkovUnicity.IsCharRoot x₂ y₂ z u₂ ∧ u₁ ≠ u₂ ∧
      let zt := MarkovUnicity.oddPart2 z
      let R := Nat.gcd zt (Int.natAbs ((u₁ : ℤ) - u₂))
      let S := Nat.gcd zt (u₁ + u₂)
      R * S = zt ∧ Nat.Coprime R S ∧ 1 < R ∧ 1 < S ∧
      (z % 2 = 1 → 32 ≤ S) ∧ (z % 2 = 0 → 16 ≤ S) := by
  rcases MarkovUnicity.markov_collision_unitary_split h₁ h₂ hne with
    ⟨hz5, u₁, u₂, hu₁, hu₂, hune, hRS, hcop, hR1, hS1⟩
  refine ⟨u₁, u₂, hu₁, hu₂, hune, hRS, hcop, hR1, hS1, ?_, ?_⟩
  · intro hodd
    exact collision_S_ge_odd_of h₁ h₂ hz5 hu₁ hu₂ hune hRS hodd
  · intro hev
    exact collision_S_ge_even_of h₁ h₂ hz5 hu₁ hu₂ hune hRS hev

/-! ## 4. z 奇时 `R` 的下界与 `z` 的下界 -/

/-- 推论 ③ 的核心形式(z 奇):`10 ≤ R`。
由 `32 ≤ S`、`R * S = z` 与 `27 * z + 82 ≤ (min R S) ^ 4`(`theorem1_unitary_collision_bounds`):
若 `R ≤ 9`,则 `R ^ 4 ≤ 729·R`,而 `27·z + 82 ≥ 27·32·R + 82 = 864·R + 82`,矛盾。 -/
theorem collision_minR_ge_of {x₁ y₁ x₂ y₂ z u₁ u₂ : ℕ}
    (h₁ : MarkovUnicity.IsMarkovTriple x₁ y₁ z) (h₂ : MarkovUnicity.IsMarkovTriple x₂ y₂ z)
    (hne : (x₁, y₁) ≠ (x₂, y₂))
    (hu₁ : MarkovUnicity.IsCharRoot x₁ y₁ z u₁) (hu₂ : MarkovUnicity.IsCharRoot x₂ y₂ z u₂)
    (hune : u₁ ≠ u₂)
    (hRS : Nat.gcd (MarkovUnicity.oddPart2 z) (Int.natAbs ((u₁ : ℤ) - u₂)) *
        Nat.gcd (MarkovUnicity.oddPart2 z) (u₁ + u₂) = MarkovUnicity.oddPart2 z)
    (hodd : z % 2 = 1) :
    10 ≤ Nat.gcd (MarkovUnicity.oddPart2 z) (Int.natAbs ((u₁ : ℤ) - u₂)) := by
  set R := Nat.gcd (MarkovUnicity.oddPart2 z) (Int.natAbs ((u₁ : ℤ) - u₂))
  set S := Nat.gcd (MarkovUnicity.oddPart2 z) (u₁ + u₂)
  have hz5 : 5 ≤ z := (MarkovUnicity.markov_collision_unitary_split h₁ h₂ hne).1
  have hS32 : 32 ≤ S := collision_S_ge_odd_of h₁ h₂ hz5 hu₁ hu₂ hune hRS hodd
  have hzt : MarkovUnicity.oddPart2 z = z := by unfold MarkovUnicity.oddPart2; simp [hodd]
  have hRSz : R * S = z := by rw [hRS, hzt]
  obtain ⟨_, v₁, v₂, hv₁, hv₂, _, _, _, _, _, hbd, _, _, _⟩ :=
    MarkovUnicity.theorem1_unitary_collision_bounds h₁ h₂ hne
  have e1 : u₁ = v₁ := MarkovUnicity.markov_charRoot_unique h₁ hu₁ hv₁
  have e2 : u₂ = v₂ := MarkovUnicity.markov_charRoot_unique h₂ hu₂ hv₂
  have hbd' : 27 * z + 82 ≤ (min R S) ^ 4 := by
    have hv := hbd hodd
    rwa [← e1, ← e2] at hv
  have hmin : min R S ≤ R := Nat.min_le_left R S
  have h4 : (min R S) ^ 4 ≤ R ^ 4 := Nat.pow_le_pow_left hmin 4
  have hz32 : 32 * R ≤ z := by
    calc 32 * R = R * 32 := by ring
      _ ≤ R * S := Nat.mul_le_mul_left R hS32
      _ = z := hRSz
  by_contra hlt
  have hR9 : R ≤ 9 := by omega
  have hR3 : R ^ 3 ≤ 729 := by
    have h9 : R ^ 3 ≤ 9 ^ 3 := Nat.pow_le_pow_left hR9 3
    have h93 : (9 : ℕ) ^ 3 = 729 := by norm_num
    omega
  have hR4 : R ^ 4 ≤ 729 * R := by
    calc R ^ 4 = R ^ 3 * R := by ring
      _ ≤ 729 * R := Nat.mul_le_mul_right R hR3
  linarith

/-- **推论 ③ `collision_minR_ge`**:碰撞且 z 奇时 `10 ≤ R`。 -/
theorem collision_minR_ge {x₁ y₁ x₂ y₂ z : ℕ}
    (h₁ : MarkovUnicity.IsMarkovTriple x₁ y₁ z) (h₂ : MarkovUnicity.IsMarkovTriple x₂ y₂ z)
    (hne : (x₁, y₁) ≠ (x₂, y₂)) (hodd : z % 2 = 1) :
    ∃ u₁ u₂ : ℕ,
      MarkovUnicity.IsCharRoot x₁ y₁ z u₁ ∧ MarkovUnicity.IsCharRoot x₂ y₂ z u₂ ∧ u₁ ≠ u₂ ∧
      let zt := MarkovUnicity.oddPart2 z
      let R := Nat.gcd zt (Int.natAbs ((u₁ : ℤ) - u₂))
      let S := Nat.gcd zt (u₁ + u₂)
      R * S = zt ∧ Nat.Coprime R S ∧ 1 < R ∧ 1 < S ∧
      10 ≤ R := by
  rcases MarkovUnicity.markov_collision_unitary_split h₁ h₂ hne with
    ⟨hz5, u₁, u₂, hu₁, hu₂, hune, hRS, hcop, hR1, hS1⟩
  exact ⟨u₁, u₂, hu₁, hu₂, hune, hRS, hcop, hR1, hS1,
    collision_minR_ge_of h₁ h₂ hne hu₁ hu₂ hune hRS hodd⟩

/-- **推论 ④ `collision_z_ge_320`**:碰撞且 z 奇时 `320 ≤ z`(`z = R·S ≥ 10·32`)。 -/
theorem collision_z_ge_320 {x₁ y₁ x₂ y₂ z : ℕ}
    (h₁ : MarkovUnicity.IsMarkovTriple x₁ y₁ z) (h₂ : MarkovUnicity.IsMarkovTriple x₂ y₂ z)
    (hne : (x₁, y₁) ≠ (x₂, y₂)) (hodd : z % 2 = 1) :
    320 ≤ z := by
  rcases MarkovUnicity.markov_collision_unitary_split h₁ h₂ hne with
    ⟨hz5, u₁, u₂, hu₁, hu₂, hune, hRS, hcop, hR1, hS1⟩
  set R := Nat.gcd (MarkovUnicity.oddPart2 z) (Int.natAbs ((u₁ : ℤ) - u₂))
  set S := Nat.gcd (MarkovUnicity.oddPart2 z) (u₁ + u₂)
  have hR10 : 10 ≤ R := collision_minR_ge_of h₁ h₂ hne hu₁ hu₂ hune hRS hodd
  have hS32 : 32 ≤ S := collision_S_ge_odd_of h₁ h₂ hz5 hu₁ hu₂ hune hRS hodd
  have hzt : MarkovUnicity.oddPart2 z = z := by unfold MarkovUnicity.oddPart2; simp [hodd]
  have hRSz : R * S = z := by rw [hRS, hzt]
  have h320 : 320 ≤ R * S := by
    calc 320 = 10 * 32 := by norm_num
      _ ≤ R * S := Nat.mul_le_mul hR10 hS32
  linarith

/-- 四条推论合并(z 奇):碰撞时 `10⁶·R < 32248·z`、`32 ≤ S`、`10 ≤ R`、`320 ≤ z`。 -/
theorem collision_odd_bounds {x₁ y₁ x₂ y₂ z : ℕ}
    (h₁ : MarkovUnicity.IsMarkovTriple x₁ y₁ z) (h₂ : MarkovUnicity.IsMarkovTriple x₂ y₂ z)
    (hne : (x₁, y₁) ≠ (x₂, y₂)) (hodd : z % 2 = 1) :
    ∃ u₁ u₂ : ℕ,
      MarkovUnicity.IsCharRoot x₁ y₁ z u₁ ∧ MarkovUnicity.IsCharRoot x₂ y₂ z u₂ ∧ u₁ ≠ u₂ ∧
      let zt := MarkovUnicity.oddPart2 z
      let R := Nat.gcd zt (Int.natAbs ((u₁ : ℤ) - u₂))
      let S := Nat.gcd zt (u₁ + u₂)
      R * S = zt ∧ Nat.Coprime R S ∧ 1 < R ∧ 1 < S ∧
      1000000 * R < 32248 * z ∧ 32 ≤ S ∧ 10 ≤ R ∧ 320 ≤ z := by
  rcases MarkovUnicity.markov_collision_unitary_split h₁ h₂ hne with
    ⟨hz5, u₁, u₂, hu₁, hu₂, hune, hRS, hcop, hR1, hS1⟩
  have hR := charRoot_pair_R_lt h₁ h₂ hz5 hu₁ hu₂ hune
  have hS := collision_S_ge_odd_of h₁ h₂ hz5 hu₁ hu₂ hune hRS hodd
  have hR10 := collision_minR_ge_of h₁ h₂ hne hu₁ hu₂ hune hRS hodd
  have hz320 := collision_z_ge_320 h₁ h₂ hne hodd
  exact ⟨u₁, u₂, hu₁, hu₂, hune, hRS, hcop, hR1, hS1, hR, hS, hR10, hz320⟩

end MarkovUniqueness
