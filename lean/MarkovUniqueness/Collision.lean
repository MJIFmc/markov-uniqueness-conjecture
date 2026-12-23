import MarkovUniqueness.Conjecture
import MarkovUnicity.Basic

/-!
# 下降、交叉与整除唯一性(笔记里已证的初等引理)

本文件把 `notes/attack-descent.md`(§D2、§D5a、§D5d)与 `notes/attack-number-theory.md`(§N1')
里已证的初等引理写成定理,统一用本仓库的 ℕ³ 形式 `IsMarkovTriple a b c`,按 `c ≤ b ≤ a` 排序
(`a` 是最大数)。笔记用升序 `(x, y, z)`(z 为最大数),对应 `(x, y, z) ↔ (c, b, a)`。

与笔记的对应:

| 本文件 | 笔记 | 陈述 |
| --- | --- | --- |
| `descent` | D2(更正后的形式) | `0 < 3bc − a ≤ b` |
| `descent_eq_iff` | D2 的等号情形 | `3bc − a = b ↔ (a, b, c) = (2, 1, 1)` |
| `middle_le_half_max` | N1' | `2 < a → 2b ≤ a` |
| `collision_cross` | D5a | `c' < c → b < b'` 且 `−b < 3(c'b' − cb) < b'` |
| `eq_of_dvd_cross` | D5d | `a ∣ (cb' − c'b) → b = b' ∧ c = c'` |
| `pairwise_coprime`、`odd_prime_dvd_mod_four` | D4b、D4c/N1 | 只引用 `MarkovUnicity` 已核验的定理 |

`eq_of_dvd_cross` 的证明是笔记 D5d 的初等证明(主恒等式 (C) 取 `ε = 1`,奇偶分情形),
不经过 `MarkovUnicity` 的 Cohn 树机器;`MarkovUnicity.Basic` 在这里只提供两两互素、
`4 ∤ a`、以及 `a ≤ 2` 的小情形。

全部定理都是完整证明:没有未证占位符,没有自定义公理声明,也不依赖编译器信任的判定。
-/

namespace MarkovUniqueness

/-- 把本仓库的降序写法翻译成 `MarkovUnicity` 的升序写法:`(x, y, z) ↔ (c, b, a)`。 -/
theorem isMarkovTriple_upstream {a b c : ℕ} (hc : 0 < c) (hcb : c ≤ b) (hba : b ≤ a)
    (h : IsMarkovTriple a b c) : MarkovUnicity.IsMarkovTriple c b a := by
  refine ⟨hc, hcb, hba, ?_⟩
  unfold IsMarkovTriple at h
  calc c ^ 2 + b ^ 2 + a ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by ring
    _ = 3 * a * b * c := h
    _ = 3 * c * b * a := by ring

/-- `a ≤ 3bc`:由 `a² ≤ 3abc` 约去 `a`。 -/
theorem le_three_mul {a b c : ℕ} (ha : 0 < a) (h : IsMarkovTriple a b c) :
    a ≤ 3 * b * c := by
  have heq : a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c := h
  have h2 : a ^ 2 ≤ 3 * a * b * c := by
    have : a ^ 2 ≤ a ^ 2 + (b ^ 2 + c ^ 2) := Nat.le_add_right _ _
    rw [← add_assoc, heq] at this
    exact this
  have h1 : a * a ≤ a * (3 * b * c) := by
    calc a * a = a ^ 2 := (sq a).symm
      _ ≤ 3 * a * b * c := h2
      _ = a * (3 * b * c) := by ring
  exact Nat.le_of_mul_le_mul_left h1 ha

/-! ### D2:下降 -/

/-- **D2(下降,更正后的形式)**:有序三元组 `0 < c ≤ b ≤ a`、`(a, b, c) ≠ (1, 1, 1)` 时,
在最大位做 Vieta 变换得到的 `3bc − a` 满足 `0 < 3bc − a ≤ b`。
笔记原先写的严格不等式 `3bc − a < b` 在 `(2, 1, 1)` 处不成立,这里用 `≤`。 -/
theorem descent {a b c : ℕ} (hc : 0 < c) (hcb : c ≤ b) (hba : b ≤ a)
    (h : IsMarkovTriple a b c) (hne : (a, b, c) ≠ (1, 1, 1)) :
    0 < 3 * b * c - a ∧ 3 * b * c - a ≤ b := by
  have hb : 0 < b := lt_of_lt_of_le hc hcb
  have ha : 0 < a := lt_of_lt_of_le hb hba
  have heq : a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c := h
  have ha_le : a ≤ 3 * b * c := le_three_mul ha h
  set d := 3 * b * c - a
  have hda : d + a = 3 * b * c := Nat.sub_add_cancel ha_le
  -- D1(ii):a·(3bc − a) = b² + c²
  have had : a * d = b ^ 2 + c ^ 2 := by
    have h1 : a * d + a ^ 2 = 3 * a * b * c := by
      calc a * d + a ^ 2 = a * (d + a) := by ring
        _ = a * (3 * b * c) := by rw [hda]
        _ = 3 * a * b * c := by ring
    have h2 : a ^ 2 + (b ^ 2 + c ^ 2) = 3 * a * b * c := by rw [← add_assoc]; exact heq
    linarith
  have hd_pos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with hd0 | hpos
    · exfalso
      rw [hd0, mul_zero] at had
      have : 0 < b ^ 2 + c ^ 2 := by positivity
      omega
    · exact hpos
  -- b < a:否则 b = a,由 `markov_eq_yz_cases` 只能是 (1, 1, 1)
  have hba_lt : b < a := by
    rcases lt_or_eq_of_le hba with hlt | heq'
    · exact hlt
    · exfalso
      rcases MarkovUnicity.markov_eq_yz_cases (isMarkovTriple_upstream hc hcb hba h) heq'
        with ⟨_, hb1, ha1⟩
      have hc1 : c = 1 := by omega
      exact hne (by rw [ha1, hb1, hc1])
  -- (b − a)(b − d) = c² + (2 − 3c)b² ≤ 0,而 b − a < 0
  have hfac : ((b : ℤ) - a) * ((b : ℤ) - d) = (c : ℤ) ^ 2 + (2 - 3 * (c : ℤ)) * b ^ 2 := by
    have h1 : (a : ℤ) * d = b ^ 2 + c ^ 2 := by exact_mod_cast had
    have h2 : (a : ℤ) + d = 3 * ((b : ℤ) * c) := by
      have : a + d = 3 * (b * c) := by rw [add_comm, ← mul_assoc]; exact hda
      exact_mod_cast this
    linear_combination h1 - (b : ℤ) * h2
  have hnonpos : (c : ℤ) ^ 2 + (2 - 3 * (c : ℤ)) * b ^ 2 ≤ 0 := by
    have hcsq : (c : ℤ) ^ 2 ≤ b ^ 2 := by
      have : c ^ 2 ≤ b ^ 2 := pow_le_pow_left' hcb 2
      exact_mod_cast this
    calc (c : ℤ) ^ 2 + (2 - 3 * (c : ℤ)) * b ^ 2
      _ ≤ b ^ 2 + (2 - 3 * (c : ℤ)) * b ^ 2 := by linarith
      _ = (3 - 3 * (c : ℤ)) * b ^ 2 := by ring
      _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (sq_nonneg (b : ℤ))
  refine ⟨hd_pos, ?_⟩
  by_contra hlt
  have h1 : (b : ℤ) - d < 0 := by
    rw [sub_neg]
    exact_mod_cast Nat.lt_of_not_ge hlt
  have h2 : (b : ℤ) - a < 0 := by
    rw [sub_neg]
    exact_mod_cast hba_lt
  have hpos : 0 < ((b : ℤ) - a) * ((b : ℤ) - d) := mul_pos_of_neg_of_neg h2 h1
  linarith

/-- **D2 的等号情形**:`3bc − a = b` 当且仅当 `(a, b, c) = (2, 1, 1)`。 -/
theorem descent_eq_iff {a b c : ℕ} (hc : 0 < c) (hcb : c ≤ b) (hba : b ≤ a)
    (h : IsMarkovTriple a b c) :
    3 * b * c - a = b ↔ a = 2 ∧ b = 1 ∧ c = 1 := by
  constructor
  · intro hd
    have hb : 0 < b := lt_of_lt_of_le hc hcb
    have ha : 0 < a := lt_of_lt_of_le hb hba
    have ha_le : a ≤ 3 * b * c := le_three_mul ha h
    have hdaN : a + b = 3 * (b * c) := by rw [← mul_assoc]; omega
    have hda : (a : ℤ) + b = 3 * ((b : ℤ) * c) := by exact_mod_cast hdaN
    have hE : (a : ℤ) ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c := by exact_mod_cast h
    -- 把 a = 3bc − b 代进方程:b²(2 − 3c) + c² = 0
    have key : (b : ℤ) ^ 2 * (2 - 3 * (c : ℤ)) + c ^ 2 = 0 := by
      linear_combination hE - ((a : ℤ) - b) * hda
    have hc1 : c = 1 := by
      by_contra hne1
      have hc2 : 2 ≤ c := by omega
      have hcsq : (c : ℤ) ^ 2 ≤ b ^ 2 := by
        have : c ^ 2 ≤ b ^ 2 := pow_le_pow_left' hcb 2
        exact_mod_cast this
      have hmul : (b : ℤ) ^ 2 * (2 - 3 * (c : ℤ)) ≤ (b : ℤ) ^ 2 * (-4) :=
        mul_le_mul_of_nonneg_left (by omega) (sq_nonneg (b : ℤ))
      have hle : (b : ℤ) ^ 2 * (2 - 3 * (c : ℤ)) + c ^ 2 ≤ -3 * (c : ℤ) ^ 2 := by
        calc (b : ℤ) ^ 2 * (2 - 3 * (c : ℤ)) + c ^ 2
          _ ≤ (b : ℤ) ^ 2 * (-4) + c ^ 2 := by linarith
          _ ≤ -4 * (c : ℤ) ^ 2 + c ^ 2 := by linarith
          _ = -3 * (c : ℤ) ^ 2 := by ring
      have hpos : (0 : ℤ) < (c : ℤ) ^ 2 := by positivity
      linarith
    have hb1 : b = 1 := by
      have : (b : ℤ) ^ 2 = 1 := by
        rw [hc1] at key
        push_cast at key
        linarith
      have : b ^ 2 = 1 := by exact_mod_cast this
      nlinarith
    have ha2 : a = 2 := by
      rw [hb1, hc1] at hdaN
      norm_num at hdaN
      omega
    exact ⟨ha2, hb1, hc1⟩
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num

/-! ### N1':第二大元素 ≤ 最大元的一半 -/

/-- **N1'**:有序三元组 `0 < c ≤ b ≤ a` 且 `2 < a` 时 `2b ≤ a`。
由 D2:`3bc − a ≤ b`,故 `a ≥ 3bc − b = b(3c − 1) ≥ 2b`。 -/
theorem middle_le_half_max {a b c : ℕ} (hc : 0 < c) (hcb : c ≤ b) (hba : b ≤ a)
    (h : IsMarkovTriple a b c) (ha2 : 2 < a) : 2 * b ≤ a := by
  have hne : (a, b, c) ≠ (1, 1, 1) := by
    intro heq
    have : a = 1 := by simpa using congrArg Prod.fst heq
    omega
  have ⟨_, hd⟩ := descent hc hcb hba h hne
  have h1 : 3 * b * c ≤ a + b := by omega
  have h2 : 2 * b + b ≤ 3 * b * c := by nlinarith
  have h3 : 2 * b + b ≤ a + b := le_trans h2 h1
  exact Nat.le_of_add_le_add_right h3

/-! ### D5a:碰撞交叉 -/

/-- **D5a(碰撞交叉)**:同最大数 `a` 的两个有序三元组 `(a, b, c)`、`(a, b', c')`,
若 `c' < c`,则 `b < b'`,且 `−b < 3(c'b' − cb) < b'`。 -/
theorem collision_cross {a b c b' c' : ℕ} (hc : 0 < c) (hcb : c ≤ b) (hba : b ≤ a)
    (hc' : 0 < c') (hc'b' : c' ≤ b') (hb'a : b' ≤ a)
    (h1 : IsMarkovTriple a b c) (h2 : IsMarkovTriple a b' c') (hlt : c' < c) :
    b < b' ∧ -(b : ℤ) < 3 * ((c' : ℤ) * b' - (c : ℤ) * b) ∧
      3 * ((c' : ℤ) * b' - (c : ℤ) * b) < (b' : ℤ) := by
  have hne1 : (a, b, c) ≠ (1, 1, 1) := by
    intro heq
    have hbc : b = 1 ∧ c = 1 := by simpa using congrArg Prod.snd heq
    have : c = 1 := hbc.2
    omega
  have hne2 : (a, b', c') ≠ (1, 1, 1) := by
    intro heq
    have : a = 1 := by simpa using congrArg Prod.fst heq
    omega
  obtain ⟨hz1, hz1le⟩ := descent hc hcb hba h1 hne1
  obtain ⟨hz2, hz2le⟩ := descent hc' hc'b' hb'a h2 hne2
  have ha1 : 0 < a := lt_of_lt_of_le (lt_of_lt_of_le hc hcb) hba
  have ha2 : 0 < a := lt_of_lt_of_le (lt_of_lt_of_le hc' hc'b') hb'a
  have hle1 : a ≤ 3 * b * c := le_three_mul ha1 h1
  have hle2 : a ≤ 3 * b' * c' := le_three_mul ha2 h2
  have hzZ : ((3 * b * c - a : ℕ) : ℤ) = 3 * (b : ℤ) * c - a := by
    rw [Nat.cast_sub hle1]; push_cast; ring
  have hz'Z : ((3 * b' * c' - a : ℕ) : ℤ) = 3 * (b' : ℤ) * c' - a := by
    rw [Nat.cast_sub hle2]; push_cast; ring
  have hdiff : ((3 * b' * c' - a : ℕ) : ℤ) - ((3 * b * c - a : ℕ) : ℤ) =
      3 * ((c' : ℤ) * b' - (c : ℤ) * b) := by
    linear_combination hz'Z - hzZ
  have hz_pos : (0 : ℤ) < ((3 * b * c - a : ℕ) : ℤ) := by exact_mod_cast hz1
  have hz'pos : (0 : ℤ) < ((3 * b' * c' - a : ℕ) : ℤ) := by exact_mod_cast hz2
  have hz_le : ((3 * b * c - a : ℕ) : ℤ) ≤ b := by exact_mod_cast hz1le
  have hz'_le : ((3 * b' * c' - a : ℕ) : ℤ) ≤ b' := by exact_mod_cast hz2le
  have hbb' : b < b' := by
    by_contra hge
    have hle : b' ≤ b := le_of_not_gt hge
    have hneg : (c' : ℤ) * b' - (c : ℤ) * b ≤ -b := by nlinarith
    linarith
  refine ⟨hbb', ?_, ?_⟩
  · linarith
  · linarith

/-! ### D5d:同 char root(整除交叉项)必相等 -/

/-- **D5d**:同最大数 `a` 的两个有序三元组 `(a, b, c)`、`(a, b', c')`,
若 `a ∣ (cb' − c'b)`,则 `b = b' ∧ c = c'`。

证明(笔记 D5d 的初等证明):写 `cb' = c'b + ka`。主恒等式 (C) 取 `ε = 1` 给出
`2c'bk + a(k² − c'² − 3cc'k + c²) = 0`,故 `a ∣ 2c'bk`。
`a` 奇时由两两互素得 `a ∣ k`,而 `|k| < a`,故 `k = 0`;
`a = 2n`(`n` 奇)时得 `n ∣ k` 且 `|k| < 2n`,再用 `2c < a`、`2c' < a` 排除 `k = ±n`。
于是 `k = 0`,`(C)` 化为 `c = c'`,进而 `b = b'`。 -/
theorem eq_of_dvd_cross {a b c b' c' : ℕ} (hc : 0 < c) (hcb : c ≤ b) (hba : b ≤ a)
    (hc' : 0 < c') (hc'b' : c' ≤ b') (hb'a : b' ≤ a)
    (h1 : IsMarkovTriple a b c) (h2 : IsMarkovTriple a b' c')
    (hdvd : (a : ℤ) ∣ (c : ℤ) * b' - (c' : ℤ) * b) : b = b' ∧ c = c' := by
  have hb : 0 < b := lt_of_lt_of_le hc hcb
  have hb' : 0 < b' := lt_of_lt_of_le hc' hc'b'
  have ha : 0 < a := lt_of_lt_of_le hb hba
  have haZ : (0 : ℤ) < a := by exact_mod_cast ha
  have hu1 : MarkovUnicity.IsMarkovTriple c b a := isMarkovTriple_upstream hc hcb hba h1
  have hu2 : MarkovUnicity.IsMarkovTriple c' b' a := isMarkovTriple_upstream hc' hc'b' hb'a h2
  by_cases ha2 : a ≤ 2
  · rcases (by omega : a = 1 ∨ a = 2) with rfl | rfl
    · exact ⟨by omega, by omega⟩
    · rcases MarkovUnicity.markov_eq_two_iff.mp hu1 with ⟨rfl, rfl⟩
      rcases MarkovUnicity.markov_eq_two_iff.mp hu2 with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
  · have ha5 : 5 ≤ a := MarkovUnicity.markov_ge_five_of_gt_two hu1 (by omega)
    obtain ⟨_, hcb_lt, hba_lt⟩ := MarkovUnicity.markov_strict_of_ge_five hu1 ha5
    obtain ⟨_, hc'b'_lt, hb'a_lt⟩ := MarkovUnicity.markov_strict_of_ge_five hu2 ha5
    have hcp1 := MarkovUnicity.markov_pairwise_coprime hu1
    have hcp2 := MarkovUnicity.markov_pairwise_coprime hu2
    -- 2c < a、2c' < a
    have h2c : 2 * c < a := lt_of_lt_of_le (by omega : 2 * c < 2 * b)
        (middle_le_half_max hc hcb hba h1 (by omega))
    have h2c' : 2 * c' < a := lt_of_lt_of_le (by omega : 2 * c' < 2 * b')
        (middle_le_half_max hc' hc'b' hb'a h2 (by omega))
    -- |k| < a 所需的界:cb' < a²、c'b < a²
    have hcb'_lt : c * b' < a * a := by
      calc c * b' ≤ (a - 1) * b' := Nat.mul_le_mul_right b' (by omega)
        _ ≤ (a - 1) * a := Nat.mul_le_mul_left (a - 1) (by omega)
        _ < a * a := Nat.mul_lt_mul_of_pos_right (by omega) ha
    have hc'b_lt : c' * b < a * a := by
      calc c' * b ≤ (a - 1) * b := Nat.mul_le_mul_right b (by omega)
        _ ≤ (a - 1) * a := Nat.mul_le_mul_left (a - 1) (by omega)
        _ < a * a := Nat.mul_lt_mul_of_pos_right (by omega) ha
    have hcb'Z : (c : ℤ) * b' < (a : ℤ) ^ 2 := by
      have : (c : ℤ) * b' < (a : ℤ) * a := by exact_mod_cast hcb'_lt
      simpa only [sq] using this
    have hc'bZ : (c' : ℤ) * b < (a : ℤ) ^ 2 := by
      have : (c' : ℤ) * b < (a : ℤ) * a := by exact_mod_cast hc'b_lt
      simpa only [sq] using this
    obtain ⟨k, hk⟩ := hdvd
    have hk_eq : (c : ℤ) * b' = (c' : ℤ) * b + (a : ℤ) * k := by linarith
    have hk_lt : k < (a : ℤ) := by
      by_contra hge
      have h1' : (a : ℤ) ^ 2 ≤ (a : ℤ) * k := by
        calc (a : ℤ) ^ 2 = a * a := sq (a : ℤ)
          _ ≤ k * a := mul_le_mul_of_nonneg_right (by linarith : (a : ℤ) ≤ k) (by positivity)
          _ = a * k := mul_comm k a
      have h2' : (0 : ℤ) ≤ (c' : ℤ) * b := by positivity
      linarith
    have hk_gt : -(a : ℤ) < k := by
      by_contra hle
      have h1' : (a : ℤ) * k ≤ -(a : ℤ) ^ 2 := by
        calc (a : ℤ) * k = k * a := mul_comm (a : ℤ) k
          _ ≤ (-a) * a :=
              mul_le_mul_of_nonneg_right (by linarith : k ≤ -(a : ℤ)) (by positivity)
          _ = -(a : ℤ) ^ 2 := by ring
      have h2' : (0 : ℤ) ≤ (c : ℤ) * b' := by positivity
      linarith
    -- 主恒等式 (C),ε = 1:a·C = −c'²·P₁ + c²·P₂ − R·(R + 2c'b + 2ka − 3acc')
    have hC : 2 * (c' : ℤ) * b * k + (a : ℤ) * (k ^ 2 - c' ^ 2 - 3 * c * c' * k + c ^ 2) = 0 := by
      have hP1 : (a : ℤ) ^ 2 + b ^ 2 + c ^ 2 - 3 * a * b * c = 0 := by
        have : (a : ℤ) ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c := by exact_mod_cast h1
        linarith
      have hP2 : (a : ℤ) ^ 2 + b' ^ 2 + c' ^ 2 - 3 * a * b' * c' = 0 := by
        have : (a : ℤ) ^ 2 + b' ^ 2 + c' ^ 2 = 3 * a * b' * c' := by exact_mod_cast h2
        linarith
      have hR : (c : ℤ) * b' - c' * b - k * a = 0 := by linear_combination hk_eq
      have t1 : -(c' ^ 2 : ℤ) * ((a : ℤ) ^ 2 + b ^ 2 + c ^ 2 - 3 * a * b * c) = 0 := by
        rw [hP1, mul_zero]
      have t2 : (c : ℤ) ^ 2 * ((a : ℤ) ^ 2 + b' ^ 2 + c' ^ 2 - 3 * a * b' * c') = 0 := by
        rw [hP2, mul_zero]
      have t3 : ((c : ℤ) * b' - c' * b - k * a) *
          ((c * b' - c' * b - k * a) + 2 * c' * b + 2 * k * a - 3 * a * c * c') = 0 := by
        rw [hR, zero_mul]
      have hmul0 : (a : ℤ) *
          (2 * c' * b * k + a * (k ^ 2 - c' ^ 2 - 3 * c * c' * k + c ^ 2)) = 0 := by
        calc (a : ℤ) * (2 * c' * b * k + a * (k ^ 2 - c' ^ 2 - 3 * c * c' * k + c ^ 2))
          _ = -(c' ^ 2 : ℤ) * ((a : ℤ) ^ 2 + b ^ 2 + c ^ 2 - 3 * a * b * c)
            + (c : ℤ) ^ 2 * ((a : ℤ) ^ 2 + b' ^ 2 + c' ^ 2 - 3 * a * b' * c')
            - ((c : ℤ) * b' - c' * b - k * a) *
                ((c * b' - c' * b - k * a) + 2 * c' * b + 2 * k * a - 3 * a * c * c') := by ring
          _ = 0 := by rw [t1, t2, t3]; ring
      have ha0 : (a : ℤ) ≠ 0 := by positivity
      exact (mul_eq_zero.mp hmul0).resolve_left ha0
    have hdvd2 : (a : ℤ) ∣ 2 * (c' : ℤ) * b * k :=
      ⟨-(k ^ 2 - c' ^ 2 - 3 * c * c' * k + c ^ 2), by linarith⟩
    have hk0 : k = 0 := by
      by_cases haeven : a % 2 = 0
      · -- a = 2n,n 奇
        obtain ⟨n, han⟩ : ∃ n, a = 2 * n := ⟨a / 2, by omega⟩
        have hanZ : (a : ℤ) = 2 * (n : ℤ) := by exact_mod_cast han
        have hn_pos : 0 < n := by omega
        have hnZ : (0 : ℤ) < n := by exact_mod_cast hn_pos
        have hn_odd : n % 2 = 1 := by
          have h4 : ¬ (4 ∣ a) := (MarkovUnicity.markov_not_dvd_four hu1).2.2
          omega
        have hdvd_n : (n : ℤ) ∣ (c' : ℤ) * b * k := by
          obtain ⟨j, hj⟩ := hdvd2
          refine ⟨j, ?_⟩
          have h2' : 2 * ((c' : ℤ) * b * k) = 2 * ((n : ℤ) * j) := by
            calc 2 * ((c' : ℤ) * b * k) = 2 * c' * b * k := by ring
              _ = (a : ℤ) * j := hj
              _ = (2 * (n : ℤ)) * j := by rw [hanZ]
              _ = 2 * ((n : ℤ) * j) := by ring
          linarith
        have hn_c' : Nat.Coprime n c' := hcp2.2.1.symm.of_dvd_left ⟨2, by rw [han, mul_comm]⟩
        have hn_b : Nat.Coprime n b := hcp1.2.2.symm.of_dvd_left ⟨2, by rw [han, mul_comm]⟩
        have hcp_n : IsCoprime (n : ℤ) ((c' : ℤ) * b) := hn_c'.isCoprime.mul_right hn_b.isCoprime
        obtain ⟨t, ht⟩ := hcp_n.dvd_of_dvd_mul_right
          (by rwa [mul_comm] : (n : ℤ) ∣ k * ((c' : ℤ) * b))
        have ht_gt : -2 < t := by
          by_contra hle
          have h1' : (n : ℤ) * t ≤ (n : ℤ) * (-2) :=
            mul_le_mul_of_nonneg_left (by linarith : t ≤ -2) (by positivity)
          linarith
        have ht_lt : t < 2 := by
          by_contra hge
          have h1' : (n : ℤ) * 2 ≤ (n : ℤ) * t :=
            mul_le_mul_of_nonneg_left (by linarith : (2 : ℤ) ≤ t) (by positivity)
          linarith
        have ht_cases : t = -1 ∨ t = 0 ∨ t = 1 := by omega
        have h1Z : 2 * ((c : ℤ) * b') < (a : ℤ) ^ 2 := by
          have : 2 * (c * b') < a * a := by
            calc 2 * (c * b') = (2 * c) * b' := by ring
              _ < a * b' := Nat.mul_lt_mul_of_pos_right h2c hb'
              _ ≤ a * a := Nat.mul_le_mul_left a (le_of_lt hb'a_lt)
          have : 2 * ((c : ℤ) * b') < (a : ℤ) * a := by exact_mod_cast this
          simpa only [sq] using this
        have h2Z : 2 * ((c' : ℤ) * b) < (a : ℤ) ^ 2 := by
          have : 2 * (c' * b) < a * a := by
            calc 2 * (c' * b) = (2 * c') * b := by ring
              _ < a * b := Nat.mul_lt_mul_of_pos_right h2c' hb
              _ ≤ a * a := Nat.mul_le_mul_left a (le_of_lt hba_lt)
          have : 2 * ((c' : ℤ) * b) < (a : ℤ) * a := by exact_mod_cast this
          simpa only [sq] using this
        rcases ht_cases with rfl | rfl | rfl
        · exfalso
          have hkey : 2 * ((c : ℤ) * b' - (c' : ℤ) * b) = -(a : ℤ) ^ 2 := by
            have h3 : (c : ℤ) * b' - (c' : ℤ) * b = -(a : ℤ) * n := by
              have : (a : ℤ) * k = -(a : ℤ) * n := by rw [ht]; ring
              linarith
            calc 2 * ((c : ℤ) * b' - (c' : ℤ) * b) = 2 * (-(a : ℤ) * n) := by rw [h3]
              _ = -(a : ℤ) * (2 * (n : ℤ)) := by ring
              _ = -(a : ℤ) ^ 2 := by rw [← hanZ]; ring
          have h2' : (0 : ℤ) ≤ (c' : ℤ) * b := by positivity
          have h3' : 2 * ((c : ℤ) * b' - (c' : ℤ) * b) =
              2 * ((c : ℤ) * b') - 2 * ((c' : ℤ) * b) := by ring
          have h4' : (0 : ℤ) ≤ (c : ℤ) * b' := by positivity
          linarith
        · simp at ht
          exact ht
        · exfalso
          have hkey : 2 * ((c : ℤ) * b' - (c' : ℤ) * b) = (a : ℤ) ^ 2 := by
            have h3 : (c : ℤ) * b' - (c' : ℤ) * b = (a : ℤ) * n := by
              have : (a : ℤ) * k = (a : ℤ) * n := by rw [ht]; ring
              linarith
            calc 2 * ((c : ℤ) * b' - (c' : ℤ) * b) = 2 * ((a : ℤ) * n) := by rw [h3]
              _ = (a : ℤ) * (2 * (n : ℤ)) := by ring
              _ = (a : ℤ) ^ 2 := by rw [← hanZ]; ring
          have h2' : (0 : ℤ) ≤ (c' : ℤ) * b := by positivity
          have h3' : 2 * ((c : ℤ) * b' - (c' : ℤ) * b) =
              2 * ((c : ℤ) * b') - 2 * ((c' : ℤ) * b) := by ring
          have h4' : (0 : ℤ) ≤ (c : ℤ) * b' := by positivity
          linarith
      · -- a 奇
        have hcp_a2 : IsCoprime (a : ℤ) 2 := by
          have : Nat.Coprime a 2 :=
            (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬ 2 ∣ a)).symm
          exact this.isCoprime
        have hcp_all : IsCoprime (a : ℤ) (2 * (c' : ℤ) * b) :=
          (hcp_a2.mul_right hcp2.2.1.symm.isCoprime).mul_right hcp1.2.2.symm.isCoprime
        obtain ⟨t, ht⟩ := hcp_all.dvd_of_dvd_mul_right (by rwa [mul_comm] : (a : ℤ) ∣ k * (2 * c' * b))
        have ht0 : t = 0 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h1' : (a : ℤ) * t ≤ (a : ℤ) * (-1) :=
              mul_le_mul_of_nonneg_left (by linarith : t ≤ -1) (by positivity)
            linarith
          · have h1' : (a : ℤ) * 1 ≤ (a : ℤ) * t :=
              mul_le_mul_of_nonneg_left (by linarith : (1 : ℤ) ≤ t) (by positivity)
            linarith
        simp [ht, ht0]
    -- k = 0:(C) 给出 c = c',再由 cb' = c'b 得 b = b'
    have hc_eq : c = c' := by
      have hsq : (c : ℤ) ^ 2 = (c' : ℤ) ^ 2 := by
        have hC0 : (a : ℤ) * ((c : ℤ) ^ 2 - (c' : ℤ) ^ 2) = 0 := by
          rw [hk0] at hC
          linear_combination hC
        have ha0 : (a : ℤ) ≠ 0 := by positivity
        have : (c : ℤ) ^ 2 - (c' : ℤ) ^ 2 = 0 := (mul_eq_zero.mp hC0).resolve_left ha0
        linarith
      have hsq' : c ^ 2 = c' ^ 2 := by exact_mod_cast hsq
      rcases lt_trichotomy c c' with hlt | heq | hgt
      · exfalso
        have h1' : (c + 1) * (c + 1) ≤ c' * c' := Nat.mul_le_mul hlt hlt
        have h2' : (c + 1) * (c + 1) = c * c + 2 * c + 1 := by ring
        have h3' : c * c = c' * c' := by simpa only [sq] using hsq'
        omega
      · exact heq
      · exfalso
        have h1' : (c' + 1) * (c' + 1) ≤ c * c := Nat.mul_le_mul hgt hgt
        have h2' : (c' + 1) * (c' + 1) = c' * c' + 2 * c' + 1 := by ring
        have h3' : c * c = c' * c' := by simpa only [sq] using hsq'
        omega
    have hb_eq : b = b' := by
      have hZ : (c : ℤ) * b' = (c : ℤ) * b := by
        have : (c : ℤ) * b' = (c' : ℤ) * b := by rw [hk0] at hk_eq; linarith
        rwa [← hc_eq] at this
      have hN : c * b' = c * b := by exact_mod_cast hZ
      exact (Nat.mul_left_cancel hc hN).symm
    exact ⟨hb_eq, hc_eq⟩

/-! ### D4b、D4c/N1:只引用 `MarkovUnicity` 已核验的定理 -/

/-- **D4b(两两互素)**:Markov 三元组两两互素。引用 `MarkovUnicity.markov_pairwise_coprime`。 -/
theorem pairwise_coprime {a b c : ℕ} (hc : 0 < c) (hcb : c ≤ b) (hba : b ≤ a)
    (h : IsMarkovTriple a b c) :
    Nat.Coprime a b ∧ Nat.Coprime a c ∧ Nat.Coprime b c := by
  obtain ⟨h1, h2, h3⟩ := MarkovUnicity.markov_pairwise_coprime (isMarkovTriple_upstream hc hcb hba h)
  exact ⟨h3.symm, h2.symm, h1.symm⟩

/-- **D4c / N1**:任一坐标的每个奇素因子 `p` 都满足 `p ≡ 1 (mod 4)`。
引用 `MarkovUnicity.markov_odd_prime_dvd_mod_four`。 -/
theorem odd_prime_dvd_mod_four {a b c p : ℕ} (hc : 0 < c) (hcb : c ≤ b) (hba : b ≤ a)
    (h : IsMarkovTriple a b c) (hp : Nat.Prime p) (hp2 : p ≠ 2) (hdvd : p ∣ a ∨ p ∣ b ∨ p ∣ c) :
    p % 4 = 1 := by
  have hu := isMarkovTriple_upstream hc hcb hba h
  rcases hdvd with h | h | h
  · exact MarkovUnicity.markov_odd_prime_dvd_mod_four hu hp hp2 (Or.inr (Or.inr h))
  · exact MarkovUnicity.markov_odd_prime_dvd_mod_four hu hp hp2 (Or.inr (Or.inl h))
  · exact MarkovUnicity.markov_odd_prime_dvd_mod_four hu hp hp2 (Or.inl h)

end MarkovUniqueness
