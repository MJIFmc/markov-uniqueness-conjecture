import MarkovUniqueness.CharRoot

/-!
# 特征根区间界的上界(多项式形式)

本文件证明 `CharRoot.lean` §4 里区间界的**上界**:对有序 Markov 三元组 `(x, y, z)`(`z ≥ 5`)
及其特征根 `u`,

```
z ^ 2 > u ^ 2 + 2 * u * z      即  (u + z) ^ 2 < 2 * z ^ 2      即  u / z < √2 − 1
```

(`poly_upper_iff_real_nat`)。主定理全程只用整数运算,不需要 `Real.sqrt`,也不用
`notes/attack-interval.md` §2 的 `L`/`κ` 实数不变量;推论 `charRoot_upper_real` 只是把多项式形式
经 `poly_upper_iff_real_nat` 翻译成实数形式。

## 关键观察:上界方向的"好"情形与"坏"情形恰好对偶

记 `H(P, Z) := P² + 2·P·Z − Z²`(根 `−1 ± √2`)。沿用 `CharRoot.lean` §5 的记号:父有向根 `ρ`
构造子有向根 `v`,`y·v = ρ·n + x`(`y` 父最大元,`n` 子最大元,`x` 是子三元组里不变的那个最小元)。
直接恒等式 `quadFormH_child` 的交叉项 `+2xn(ρ + y)` **为正**,所以 `H(ρ, y) < 0` 不能直接推出
`H(v, n) < 0`;反射恒等式 `quadFormH_child_reflected` 的交叉项**为负**,反射步是"免费"的。
与下界 `F` 的情形正好相反(`F` 的直接步免费、反射步要定量界)。

但上界可以用一个**纯整数的定量不变量**传播。设父三元组为 `(p, q, y)`(`p ≤ q ≤ y`),`ρ` 是它的
有向根(`p ≡ ρ·q [MOD y]`),`u` 是特征根。令

```
(直接定向, ρ = u)   c := (p·u + q) / y        (整数,因为 p ≡ u·q 且 u² ≡ −1 ⟹ p·u + q ≡ 0 [MOD y])
(反射定向, ρ = y−u) c := (q·u + p) / y        (同理 q·u + p ≡ 0 [MOD y])
```

不变量是 `c ≤ n₀/2`(`n₀` 是与 `u` 相乘的那个元:`p` 或 `q`),即

```
2·(p·ρ + q) ≤ p·y     (2ρ < y 时)        2·(q·(y − ρ) + p) ≤ q·y     (2ρ > y 时)
```

连同 `y² > u² + 2uy` 一起归纳。在直接步里 `c` **不变**(`c' = c`,这是笔记里 `L(T_a) = L(T)` 的整数
替身),于是 `n − 2x(u + y) = y·(x − 2c) + z' ≥ z'`,配合 `n·z' = x² + y²` 正好补上交叉项;
反射步则由 `2u < y` 直接给出。基例 `(1, 2, 5)` 取等号。数值复核(891 个三元组,`z ≤ 10³⁰`,
`/tmp/markov-lean-upper/check_invariant.py`):失败 0 次,取等号的恰是 Pell 射线 `(2, J_k, J_{k+1})`
与基例。

## 主要结果

* `quadFormH_child` / `quadFormH_child_reflected`:`H` 的两条传播恒等式。
* `charRoot_upper_aux`:带不变量的强归纳。
* `charRoot_upper_poly` / `isCharRoot'_upper_poly`:`(u + z)² < 2z²`;`charRoot_upper_real`:
  实数形式 `u < (√2 − 1)·z`。
* `isCharRoot'_upper_rational`:`10000·u < 4143·a`。
* `charRootIntervalBound` / `charRootRationalBound`:`CharRoot.lean` §4 两个目标命题的完整证明
  (下界来自 `CharRoot.lean`,上界来自本文件)。

全部定理都是完整证明:没有未证占位符,没有自定义公理声明,也不依赖编译器信任的判定。
-/

namespace MarkovUniqueness

/-! ## 1. 二次型 `H` 的传播恒等式 -/

/-- 直接步恒等式:若 `y·v = q·n + x`,则
`y²·(v² + 2vn − n²) = n²·(q² + 2qy − y²) + 2xn(q + y) + x²`。
交叉项为正,所以它单独**不能**把 `H(q, y) < 0` 传给 `H(v, n)`。 -/
theorem quadFormH_child {x y n q v : ℤ} (h : y * v = q * n + x) :
    y ^ 2 * (v ^ 2 + 2 * v * n - n ^ 2) =
      n ^ 2 * (q ^ 2 + 2 * q * y - y ^ 2) + 2 * x * n * (q + y) + x ^ 2 := by
  linear_combination (y * v + q * n + x + 2 * y * n) * h

/-- 反射步恒等式:若 `y·v = q·n − x`,则
`y²·(v² + 2vn − n²) = n²·(q² + 2qy − y²) − 2xn(q + y) + x²`。
交叉项为负,所以 `H(q, y) < 0` **可以**直接传给 `H(v, n)`(只要 `x < n`)。 -/
theorem quadFormH_child_reflected {x y n q v : ℤ} (h : y * v = q * n - x) :
    y ^ 2 * (v ^ 2 + 2 * v * n - n ^ 2) =
      n ^ 2 * (q ^ 2 + 2 * q * y - y ^ 2) - 2 * x * n * (q + y) + x ^ 2 := by
  linear_combination (y * v + q * n - x + 2 * y * n) * h

/-! ## 2. 两类归纳步(ℕ 输入) -/

/-- **直接步**。父 `(·, ·, y)` 的特征根 `q` 满足 `y² > q² + 2qy`,不变量 `2(x·q + z') ≤ x·y`,
`n = 3xy − z'`,`x² + y² = n·z'`,子有向根 `v` 由 `y·v = q·n + x` 给出。则
`n² > v² + 2vn`,且不变量原样传到子节点:`2(x·v + y) ≤ x·n`。 -/
theorem upper_step_direct {x y n z' q v : ℕ} (hy : 0 < y) (hrel : n + z' = 3 * x * y)
    (hnz : x ^ 2 + y ^ 2 = n * z') (h : y * v = q * n + x)
    (hF : y ^ 2 > q ^ 2 + 2 * q * y) (hinv : 2 * (x * q + z') ≤ x * y) :
    n ^ 2 > v ^ 2 + 2 * v * n ∧ 2 * (x * v + y) ≤ x * n := by
  have h3 : 3 * x * y = 3 * (x * y) := by ring
  have hgap : z' + 2 * (x * q) + 2 * (x * y) ≤ n := by omega
  have hkey : x ^ 2 < n * z' := by
    have : 0 < y ^ 2 := by positivity
    omega
  have hbig : x ^ 2 + 2 * (x * n) * (q + y) < n ^ 2 := by
    have hm : n * (z' + 2 * (x * q) + 2 * (x * y)) ≤ n * n := Nat.mul_le_mul_left n hgap
    have hring : n * (z' + 2 * (x * q) + 2 * (x * y)) = n * z' + 2 * (x * n) * (q + y) := by ring
    linarith
  have hid : y ^ 2 * (v ^ 2 + 2 * v * n) = n ^ 2 * (q ^ 2 + 2 * q * y) + 2 * (x * n) * (q + y) + x ^ 2 := by
    have hrw : y ^ 2 * (v ^ 2 + 2 * v * n) = (y * v) ^ 2 + 2 * y * n * (y * v) := by ring
    rw [hrw, h]
    ring
  have h1 : n ^ 2 * (q ^ 2 + 2 * q * y) + n ^ 2 ≤ y ^ 2 * n ^ 2 := by
    calc n ^ 2 * (q ^ 2 + 2 * q * y) + n ^ 2 = n ^ 2 * (q ^ 2 + 2 * q * y + 1) := by ring
      _ ≤ n ^ 2 * y ^ 2 := Nat.mul_le_mul_left _ hF
      _ = y ^ 2 * n ^ 2 := by ring
  have h4 : y ^ 2 * (v ^ 2 + 2 * v * n) < y ^ 2 * n ^ 2 := by linarith
  refine ⟨Nat.lt_of_mul_lt_mul_left h4, ?_⟩
  have h6 : y * (2 * (x * v + y)) ≤ y * (x * n) := by
    calc y * (2 * (x * v + y)) = 2 * x * (y * v) + 2 * y ^ 2 := by ring
      _ = 2 * x * (q * n + x) + 2 * y ^ 2 := by rw [h]
      _ = 2 * n * (x * q) + 2 * (x ^ 2 + y ^ 2) := by ring
      _ = 2 * n * (x * q) + 2 * (n * z') := by rw [hnz]
      _ = 2 * n * (x * q + z') := by ring
      _ ≤ n * (x * y) := by
        have hm := Nat.mul_le_mul_left n hinv
        linarith [show 2 * n * (x * q + z') = n * (2 * (x * q + z')) by ring]
      _ = y * (x * n) := by ring
  exact Nat.le_of_mul_le_mul_left h6 hy

/-- **反射步**。父特征根 `q` 满足 `y² > q² + 2qy`、`2q < y`,子特征根 `u` 由 `y·u + x = q·n` 给出。
则 `n² > u² + 2un`,且 `2(y·u + x) ≤ y·n`(这一步不需要任何定量不变量)。 -/
theorem upper_step_reflected {x y n q u : ℕ} (hxn : x < n) (hq2 : 2 * q < y)
    (h : y * u + x = q * n) (hF : y ^ 2 > q ^ 2 + 2 * q * y) :
    n ^ 2 > u ^ 2 + 2 * u * n ∧ 2 * (y * u + x) ≤ y * n := by
  have hZ : (y : ℤ) * u = (q : ℤ) * n - x := by omega
  have hidZ : (y : ℤ) ^ 2 * ((u : ℤ) ^ 2 + 2 * u * n) + 2 * (x * n) * (q + y) =
      n ^ 2 * (q ^ 2 + 2 * q * y) + x ^ 2 := by
    linear_combination ((y : ℤ) * u + q * n - x + 2 * y * n) * hZ
  have hid : y ^ 2 * (u ^ 2 + 2 * u * n) + 2 * (x * n) * (q + y) = n ^ 2 * (q ^ 2 + 2 * q * y) + x ^ 2 := by
    exact_mod_cast hidZ
  have h1 : n ^ 2 * (q ^ 2 + 2 * q * y) + n ^ 2 ≤ y ^ 2 * n ^ 2 := by
    calc n ^ 2 * (q ^ 2 + 2 * q * y) + n ^ 2 = n ^ 2 * (q ^ 2 + 2 * q * y + 1) := by ring
      _ ≤ n ^ 2 * y ^ 2 := Nat.mul_le_mul_left _ hF
      _ = y ^ 2 * n ^ 2 := by ring
  have h2 : x ^ 2 + 1 ≤ n ^ 2 := by nlinarith
  have h3 : n ^ 2 * (q ^ 2 + 2 * q * y) + x ^ 2 + 1 ≤ y ^ 2 * n ^ 2 := by linarith
  have h4 : y ^ 2 * (u ^ 2 + 2 * u * n) + 1 ≤ y ^ 2 * n ^ 2 := by omega
  have h5 : y ^ 2 * (u ^ 2 + 2 * u * n) < y ^ 2 * n ^ 2 := by omega
  refine ⟨Nat.lt_of_mul_lt_mul_left h5, ?_⟩
  rw [h]
  have h7 : 2 * q * n < y * n := Nat.mul_lt_mul_of_pos_right hq2 (by omega)
  linarith [show 2 * (q * n) = 2 * q * n by ring]

/-! ## 3. 带不变量的强归纳 -/

/-- 上界连同整数不变量:对有序 Markov 三元组 `(x, y, z)`(`z ≥ 5`)与特征根 `u`,
`z² > u² + 2uz`;并且对每个有向根 `ρ`(`x ≡ ρ·y [MOD z]`),
`2ρ < z` 时 `2(x·ρ + y) ≤ x·z`,`2ρ > z` 时 `2(y·(z − ρ) + x) ≤ y·z`。 -/
theorem charRoot_upper_aux {x y z u : ℕ} (h : MarkovUnicity.IsMarkovTriple x y z) (hz : 5 ≤ z)
    (hu : MarkovUnicity.IsCharRoot x y z u) :
    z ^ 2 > u ^ 2 + 2 * u * z ∧
      ∀ ρ, IsOrientedRoot x y z ρ →
        (2 * ρ < z ∧ 2 * (x * ρ + y) ≤ x * z) ∨ (2 * ρ > z ∧ 2 * (y * (z - ρ) + x) ≤ y * z) := by
  suffices hall : ∀ n x y : ℕ, MarkovUnicity.IsMarkovTriple x y n → 5 ≤ n →
      ∀ u : ℕ, MarkovUnicity.IsCharRoot x y n u →
        n ^ 2 > u ^ 2 + 2 * u * n ∧
          ∀ ρ, IsOrientedRoot x y n ρ →
            (2 * ρ < n ∧ 2 * (x * ρ + y) ≤ x * n) ∨
              (2 * ρ > n ∧ 2 * (y * (n - ρ) + x) ≤ y * n) from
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
      refine ⟨by norm_num, fun ρ hρ => ?_⟩
      have hρ3 : ρ = 3 := orientedRoot_unique hn hρ ⟨by omega, by omega, by decide⟩
      subst hρ3
      right
      refine ⟨by omega, by norm_num⟩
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
      have hnz : x ^ 2 + y ^ 2 = n * z' := by
        have h2 : n * z' + n ^ 2 = 3 * x * y * n := by linear_combination n * hrel
        linarith
      rcases le_total x z' with hxz' | hz'x
      · -- 左子节点:父 (x, z', y)
        have hpar' : MarkovUnicity.IsMarkovTriple x z' y := by
          rwa [min_eq_left hxz', max_eq_right hxz'] at hpar
        obtain ⟨up, hup⟩ := MarkovUnicity.markov_exists_charRoot hpar' hy5
        obtain ⟨hF, hinv⟩ := ih y hy_lt_n x z' hpar' hy5 up hup
        rcases hup with ⟨hup1, hup2, hupsq, hupc⟩
        rcases orientedRoot_of_charRoot ⟨hup1, hup2, hupsq, hupc⟩ with hρ | hρ
        · -- 父有向根 ρ = up:直接步
          obtain ⟨v, hv, hyv⟩ := orientedRoot_left_child hpar' hρ
          rw [hsub] at hv hyv
          have h2v : 2 * v < n := by
            have hA : 2 * up * n + n ≤ y * n := by
              calc 2 * up * n + n = (2 * up + 1) * n := by ring
                _ ≤ y * n := Nat.mul_le_mul_right n (by omega)
            have hB : 2 * x < n := by omega
            have hC : 2 * (y * v) = 2 * up * n + 2 * x := by rw [hyv]; ring
            have hD : y * (2 * v) = 2 * (y * v) := by ring
            have h1 : y * (2 * v) < y * n := by omega
            exact Nat.lt_of_mul_lt_mul_left h1
          have hinv' : 2 * (x * up + z') ≤ x * y := by
            rcases hinv up hρ with ⟨_, hi⟩ | ⟨hgt, _⟩
            · exact hi
            · omega
          have hstep := upper_step_direct (by omega) (by omega) hnz hyv hF hinv'
          have hvu : v = u := by
            rcases orientedRoot_of_charRoot hu with hu1 | hu2
            · exact orientedRoot_unique hn' hv hu1
            · have := orientedRoot_unique hn' hv hu2
              have := hu.2.1
              omega
          rw [hvu] at hstep h2v
          refine ⟨hstep.1, ?_⟩
          intro ρc hρc
          have hρv : ρc = u := by rw [← hvu]; exact orientedRoot_unique hn' hρc hv
          rw [hρv]
          exact Or.inl ⟨h2v, hstep.2⟩
        · -- 父有向根 ρ = y − up:反射步
          obtain ⟨v, hv, hyv⟩ := orientedRoot_left_child hpar' hρ
          rw [hsub] at hv hyv
          have h2v : n < 2 * v := by
            have hA : y * n + n ≤ 2 * (y - up) * n := by
              calc y * n + n = (y + 1) * n := by ring
                _ ≤ 2 * (y - up) * n := Nat.mul_le_mul_right n (by omega)
            have hC : 2 * (y * v) = 2 * (y - up) * n + 2 * x := by rw [hyv]; ring
            have hD : y * (2 * v) = 2 * (y * v) := by ring
            have h1 : y * n < y * (2 * v) := by omega
            exact Nat.lt_of_mul_lt_mul_left h1
          rcases orientedRoot_of_charRoot hu with hu1 | hu2
          · have hvu : v = u := orientedRoot_unique hn' hv hu1
            have := hu.2.1
            omega
          · have hvu : v = n - u := orientedRoot_unique hn' hv hu2
            have hyu : y * u + x = up * n := by
              have hZ : (y : ℤ) * v = ((y : ℤ) - up) * n + x := by
                have h1 : (y : ℤ) * v = ((y - up : ℕ) : ℤ) * n + x := by exact_mod_cast hyv
                rw [Int.ofNat_sub (by omega : up ≤ y)] at h1
                exact h1
              have hvuZ : (v : ℤ) = (n : ℤ) - u := by omega
              rw [hvuZ] at hZ
              have hyuZ : (y : ℤ) * u + x = up * n := by linear_combination -hZ
              exact_mod_cast hyuZ
            have hstep := upper_step_reflected hxn hup2 hyu hF
            have hu_le : u ≤ n := by have := hu.2.1; omega
            rw [hvu] at h2v
            refine ⟨hstep.1, ?_⟩
            intro ρc hρc
            have hρv : ρc = n - u := by rw [← hvu]; exact orientedRoot_unique hn' hρc hv
            rw [hρv]
            right
            refine ⟨h2v, ?_⟩
            rw [Nat.sub_sub_self hu_le]
            exact hstep.2
      · -- 右子节点:父 (z', x, y)
        have hpar' : MarkovUnicity.IsMarkovTriple z' x y := by
          rwa [min_eq_right hz'x, max_eq_left hz'x] at hpar
        obtain ⟨up, hup⟩ := MarkovUnicity.markov_exists_charRoot hpar' hy5
        obtain ⟨hF, hinv⟩ := ih y hy_lt_n z' x hpar' hy5 up hup
        rcases hup with ⟨hup1, hup2, hupsq, hupc⟩
        rcases orientedRoot_of_charRoot ⟨hup1, hup2, hupsq, hupc⟩ with hρ | hρ
        · -- 父有向根 ρ = up:反射步
          obtain ⟨v, hv, hyv⟩ := orientedRoot_right_child hpar' hρ
          rw [hsub] at hv hyv
          have h2v : n < 2 * v := by
            have hA : y * n + n ≤ 2 * (y - up) * n := by
              calc y * n + n = (y + 1) * n := by ring
                _ ≤ 2 * (y - up) * n := Nat.mul_le_mul_right n (by omega)
            have hC : 2 * (y * v) = 2 * (y - up) * n + 2 * x := by rw [hyv]; ring
            have hD : y * (2 * v) = 2 * (y * v) := by ring
            have h1 : y * n < y * (2 * v) := by omega
            exact Nat.lt_of_mul_lt_mul_left h1
          rcases orientedRoot_of_charRoot hu with hu1 | hu2
          · have hvu : v = u := orientedRoot_unique hn' hv hu1
            have := hu.2.1
            omega
          · have hvu : v = n - u := orientedRoot_unique hn' hv hu2
            have hyu : y * u + x = up * n := by
              have hZ : (y : ℤ) * v = ((y : ℤ) - up) * n + x := by
                have h1 : (y : ℤ) * v = ((y - up : ℕ) : ℤ) * n + x := by exact_mod_cast hyv
                rw [Int.ofNat_sub (by omega : up ≤ y)] at h1
                exact h1
              have hvuZ : (v : ℤ) = (n : ℤ) - u := by omega
              rw [hvuZ] at hZ
              have hyuZ : (y : ℤ) * u + x = up * n := by linear_combination -hZ
              exact_mod_cast hyuZ
            have hstep := upper_step_reflected hxn hup2 hyu hF
            have hu_le : u ≤ n := by have := hu.2.1; omega
            rw [hvu] at h2v
            refine ⟨hstep.1, ?_⟩
            intro ρc hρc
            have hρv : ρc = n - u := by rw [← hvu]; exact orientedRoot_unique hn' hρc hv
            rw [hρv]
            right
            refine ⟨h2v, ?_⟩
            rw [Nat.sub_sub_self hu_le]
            exact hstep.2
        · -- 父有向根 ρ = y − up:直接步
          obtain ⟨v, hv, hyv⟩ := orientedRoot_right_child hpar' hρ
          rw [hsub] at hv hyv
          rw [Nat.sub_sub_self (by omega : up ≤ y)] at hyv
          have h2v : 2 * v < n := by
            have hA : 2 * up * n + n ≤ y * n := by
              calc 2 * up * n + n = (2 * up + 1) * n := by ring
                _ ≤ y * n := Nat.mul_le_mul_right n (by omega)
            have hB : 2 * x < n := by omega
            have hC : 2 * (y * v) = 2 * up * n + 2 * x := by rw [hyv]; ring
            have hD : y * (2 * v) = 2 * (y * v) := by ring
            have h1 : y * (2 * v) < y * n := by omega
            exact Nat.lt_of_mul_lt_mul_left h1
          have hinv' : 2 * (x * up + z') ≤ x * y := by
            rcases hinv (y - up) hρ with ⟨hlt, _⟩ | ⟨_, hi⟩
            · omega
            · rw [Nat.sub_sub_self (by omega : up ≤ y)] at hi
              exact hi
          have hstep := upper_step_direct (by omega) (by omega) hnz hyv hF hinv'
          have hvu : v = u := by
            rcases orientedRoot_of_charRoot hu with hu1 | hu2
            · exact orientedRoot_unique hn' hv hu1
            · have := orientedRoot_unique hn' hv hu2
              have := hu.2.1
              omega
          rw [hvu] at hstep h2v
          refine ⟨hstep.1, ?_⟩
          intro ρc hρc
          have hρv : ρc = u := by rw [← hvu]; exact orientedRoot_unique hn' hρc hv
          rw [hρv]
          exact Or.inl ⟨h2v, hstep.2⟩

/-! ## 4. 推论:多项式上界与弱有理上界 -/

/-- β 上界的多项式形式(升序):`(u + z)² < 2z²`。 -/
theorem charRoot_upper_poly {x y z u : ℕ} (h : MarkovUnicity.IsMarkovTriple x y z) (hz : 5 ≤ z)
    (hu : MarkovUnicity.IsCharRoot x y z u) :
    (u + z) ^ 2 < 2 * z ^ 2 := by
  have hF := (charRoot_upper_aux h hz hu).1
  linarith [show (u + z) ^ 2 = u ^ 2 + 2 * u * z + z ^ 2 by ring]

/-- β 上界(任务说明的降序写法 `IsCharRoot'`):`(u + a)² < 2a²`,
即 `CharRootIntervalBound` 的第二个合取项。 -/
theorem isCharRoot'_upper_poly {a b c u : ℕ} (hc : 0 < c) (hcb : c ≤ b) (hba : b ≤ a)
    (h : IsMarkovTriple a b c) (ha : 5 ≤ a) (hu : IsCharRoot' a b c u) :
    (u + a) ^ 2 < 2 * a ^ 2 :=
  charRoot_upper_poly (isMarkovTriple_upstream hc hcb hba h) ha
    (isCharRoot'_iff_upstream.mp hu).2.2.2

/-- β 上界的实数形式(升序):`u < (√2 − 1)·z`,由 `poly_upper_iff_real_nat` 从多项式形式得到。 -/
theorem charRoot_upper_real {x y z u : ℕ} (h : MarkovUnicity.IsMarkovTriple x y z) (hz : 5 ≤ z)
    (hu : MarkovUnicity.IsCharRoot x y z u) :
    (u : ℝ) < (Real.sqrt 2 - 1) * (z : ℝ) :=
  (poly_upper_iff_real_nat (by have := hu.1; omega) (by omega)).mp (charRoot_upper_poly h hz hu)

/-- 弱有理界的上半(笔记 §5):`10000·u < 4143·a`。 -/
theorem isCharRoot'_upper_rational {a b c u : ℕ} (hc : 0 < c) (hcb : c ≤ b) (hba : b ≤ a)
    (h : IsMarkovTriple a b c) (ha : 5 ≤ a) (hu : IsCharRoot' a b c u) :
    10000 * u < 4143 * a := by
  have hF := (charRoot_upper_aux (isMarkovTriple_upstream hc hcb hba h) ha
    (isCharRoot'_iff_upstream.mp hu).2.2.2).1
  by_contra hle
  have hle' : 4143 * a ≤ 10000 * u := by omega
  have hkey : 100000000 * (u ^ 2 + 2 * u * a) = (10000 * u) ^ 2 + 20000 * a * (10000 * u) := by ring
  have hge1 : (4143 * a) ^ 2 ≤ (10000 * u) ^ 2 := Nat.pow_le_pow_left hle' 2
  have hge2 : 20000 * a * (4143 * a) ≤ 20000 * a * (10000 * u) := Nat.mul_le_mul_left _ hle'
  have hgt : 100000000 * a ^ 2 < (4143 * a) ^ 2 + 20000 * a * (4143 * a) := by
    have hrw : (4143 * a) ^ 2 + 20000 * a * (4143 * a) = 100024449 * a ^ 2 := by ring
    rw [hrw]
    have hlt : 100000000 < 100024449 := by norm_num
    have hm : 100000000 * a ^ 2 < 100024449 * a ^ 2 := Nat.mul_lt_mul_of_pos_right hlt (by positivity)
    exact hm
  have hbig : 100000000 * a ^ 2 < 100000000 * (u ^ 2 + 2 * u * a) := by linarith
  have hbig' : 100000000 * (u ^ 2 + 2 * u * a) < 100000000 * a ^ 2 :=
    Nat.mul_lt_mul_of_pos_left hF (by norm_num)
  omega

/-- `CharRoot.lean` §4 的目标命题 `CharRootIntervalBound`(精确区间界的多项式形式)
的完整证明:下界来自 `isCharRoot'_lower_poly`,上界来自 `isCharRoot'_upper_poly`。 -/
theorem charRootIntervalBound : CharRootIntervalBound :=
  fun _ _ _ _ hc hcb hba h ha hu =>
    ⟨isCharRoot'_lower_poly hc hcb hba h ha hu, isCharRoot'_upper_poly hc hcb hba h ha hu⟩

/-- `CharRoot.lean` §4 的目标命题 `CharRootRationalBound`(弱有理界)的完整证明。 -/
theorem charRootRationalBound : CharRootRationalBound :=
  fun _ _ _ _ hc hcb hba h ha hu =>
    ⟨isCharRoot'_lower_rational hc hcb hba h ha hu, isCharRoot'_upper_rational hc hcb hba h ha hu⟩

end MarkovUniqueness
