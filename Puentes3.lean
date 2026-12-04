import Mathlib

noncomputable def kappa (a : ℝ) : ℝ := a / (1 + |a|)

noncomputable def wgt (m : ℕ) (X n : ℝ) : ℝ :=
  kappa ((m : ℝ) * (Real.log (X / n) / Real.log X))

noncomputable def nLow (m : ℕ) (X : ℝ) : ℝ := X ^ (1 - 2 / (m : ℝ))
noncomputable def nHigh (m : ℕ) (X : ℝ) : ℝ := X ^ (1 - 1 / (2 * (m : ℝ)))

lemma kappa_two : kappa 2 = 2 / 3 := by unfold kappa; norm_num

lemma kappa_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ kappa a := by
  unfold kappa; positivity

lemma kappa_lt_one {a : ℝ} (ha : 0 ≤ a) : kappa a < 1 := by
  unfold kappa
  rw [div_lt_one (by positivity : (0 : ℝ) < 1 + |a|), abs_of_nonneg ha]
  linarith

lemma kappa_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : kappa a ≤ kappa b := by
  have h1 : kappa a = 1 - 1 / (1 + a) := by
    unfold kappa; rw [abs_of_nonneg ha, eq_sub_iff_add_eq, ← add_div,
      show a + 1 = 1 + a by ring]
    exact div_self (by positivity)
  have h2 : kappa b = 1 - 1 / (1 + b) := by
    unfold kappa; rw [abs_of_nonneg (le_trans ha hab), eq_sub_iff_add_eq,
      ← add_div, show b + 1 = 1 + b by ring]
    exact div_self (ne_of_gt (show (0 : ℝ) < 1 + b by
      have hb : (0 : ℝ) ≤ b := le_trans ha hab; linarith))
  rw [h1, h2]
  have h3 : (1 : ℝ) / (1 + b) ≤ 1 / (1 + a) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  linarith

lemma kappa_ge_two_of_ge_two {a : ℝ} (h : 2 ≤ a) : 2 / 3 ≤ kappa a := by
  have := kappa_mono (by norm_num : (0 : ℝ) ≤ 2) h
  rw [kappa_two] at this
  exact this

lemma arg_ge_two {m : ℕ} (hm : 1 ≤ m) {X : ℝ} (hX : 2 ≤ X) {n : ℕ}
    (hn1 : 1 ≤ n) (hn : (n : ℝ) ≤ nLow m X) :
    2 ≤ (m : ℝ) * (Real.log (X / (n : ℝ)) / Real.log X) := by
  have hX0 : (0 : ℝ) < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by linarith)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by linarith)
  have hpow : X ^ (2 / (m : ℝ)) = X / nLow m X := by
    unfold nLow
    calc X ^ (2 / (m : ℝ)) = X ^ (1 - (1 - 2 / (m : ℝ))) := by congr 1; ring
      _ = X ^ (1 : ℝ) / X ^ (1 - 2 / (m : ℝ)) := Real.rpow_sub hX0 _ _
      _ = X / X ^ (1 - 2 / (m : ℝ)) := by rw [Real.rpow_one]
  have hXn : X ^ (2 / (m : ℝ)) ≤ X / (n : ℝ) := by
    rw [hpow]
    apply div_le_div_of_nonneg_left (le_of_lt hX0) (by positivity) hn
  have hlog : (2 / (m : ℝ)) * Real.log X ≤ Real.log (X / (n : ℝ)) := by
    have h1 : Real.log (X ^ (2 / (m : ℝ))) ≤ Real.log (X / (n : ℝ)) :=
      Real.log_le_log (Real.rpow_pos_of_pos hX0 _) hXn
    rw [Real.log_rpow hX0] at h1
    exact h1
  have h2 : (2 : ℝ) / (m : ℝ) ≤ Real.log (X / (n : ℝ)) / Real.log X := by
    rw [le_div_iff₀ hL]
    exact hlog
  calc (2 : ℝ) = (m : ℝ) * (2 / (m : ℝ)) := by field_simp
    _ ≤ (m : ℝ) * (Real.log (X / (n : ℝ)) / Real.log X) := by
        apply mul_le_mul_of_nonneg_left h2 (le_of_lt hm0)

lemma wgt_ge_two_thirds {m : ℕ} (hm : 1 ≤ m) {X : ℝ} (hX : 2 ≤ X) {n : ℕ}
    (hn1 : 1 ≤ n) (hn : (n : ℝ) ≤ nLow m X) :
    2 / 3 ≤ wgt m X (n : ℝ) ∧ wgt m X (n : ℝ) ≤ 1 := by
  have harg : 0 ≤ (m : ℝ) * (Real.log (X / (n : ℝ)) / Real.log X) := by
    apply mul_nonneg (by positivity)
    apply div_nonneg _ (le_of_lt (Real.log_pos (by linarith)))
    apply Real.log_nonneg
    rw [le_div_iff₀ (Nat.cast_pos.mpr (by linarith : 0 < n))]
    have hXn : (n : ℝ) ≤ X := le_trans hn (by
      unfold nLow
      calc X ^ (1 - 2 / (m : ℝ)) ≤ X ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by
              have hm0 : (0:ℝ) < m := Nat.cast_pos.mpr (by linarith)
              have : (0:ℝ) ≤ 2 / m := by positivity
              linarith)
        _ = X := Real.rpow_one X)
    simp [hXn]
  constructor
  · exact kappa_ge_two_of_ge_two (arg_ge_two hm hX hn1 hn)
  · exact le_of_lt (kappa_lt_one harg)

lemma vonMangoldt_le_logX {n : ℕ} {X : ℝ} (_hX : 2 ≤ X) (hn1 : 1 ≤ n)
    (hn : (n : ℝ) ≤ X) :
    ArithmeticFunction.vonMangoldt n ≤ Real.log X := by
  calc ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) :=
        ArithmeticFunction.vonMangoldt_le_log
    _ ≤ Real.log X := by
        apply Real.log_le_log (Nat.cast_pos.mpr (by linarith : 0 < n)) hn

theorem ASK_bridge_weak {m : ℕ} (hm : 1 ≤ m) {X : ℝ} (hX : 2 ≤ X)
    (ha : (3 / 2 : ℝ) ≤ nLow m X) :
    abs ((∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
        ArithmeticFunction.vonMangoldt n * wgt m X n)
     - (∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
        ArithmeticFunction.vonMangoldt n))
    ≤ X * Real.log X := by
  have hX0 : (0 : ℝ) < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by linarith)
  have ha0 : (0 : ℝ) ≤ nLow m X := by
    unfold nLow; positivity
  have haX : nLow m X ≤ X := by
    unfold nLow
    calc X ^ (1 - 2 / (m : ℝ)) ≤ X ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by
            have : (0:ℝ) ≤ 2 / m := by positivity
            linarith)
      _ = X := Real.rpow_one X
  have hdiff : (∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
        ArithmeticFunction.vonMangoldt n * wgt m X n)
     - ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
        ArithmeticFunction.vonMangoldt n
     = -∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
        ArithmeticFunction.vonMangoldt n * (1 - wgt m X n) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro n _
    ring
  have hnonneg : 0 ≤ ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
      ArithmeticFunction.vonMangoldt n * (1 - wgt m X n) := by
    apply Finset.sum_nonneg
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnX : (n : ℝ) ≤ X := by
      have : n ≤ ⌊X⌋₊ := (Finset.mem_Icc.mp hn).2
      calc (n : ℝ) ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast this
        _ ≤ X := Nat.floor_le (by linarith)
    have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt n :=
      ArithmeticFunction.vonMangoldt_nonneg
    have hw : wgt m X (n : ℝ) ≤ 1 := by
      have harg : 0 ≤ (m : ℝ) * (Real.log (X / (n : ℝ)) / Real.log X) := by
        apply mul_nonneg (by positivity)
        apply div_nonneg _ (le_of_lt hL)
        apply Real.log_nonneg
        rw [le_div_iff₀ (Nat.cast_pos.mpr (by linarith : 0 < n))]
        simp [hnX]
      exact le_of_lt (kappa_lt_one harg)
    exact mul_nonneg hΛ (by linarith)
  rw [hdiff, abs_neg, abs_of_nonneg hnonneg]
  have hsplit : (∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
        ArithmeticFunction.vonMangoldt n * (1 - wgt m X n))
      = (∑ n ∈ Finset.Icc 1 ⌊nLow m X⌋₊,
          ArithmeticFunction.vonMangoldt n * (1 - wgt m X n))
        + ∑ n ∈ Finset.Icc (⌊nLow m X⌋₊ + 1) ⌊X⌋₊,
          ArithmeticFunction.vonMangoldt n * (1 - wgt m X n) := by
    have hle : ⌊nLow m X⌋₊ ≤ ⌊X⌋₊ := Nat.floor_mono haX
    have hconv : ∀ a b : ℕ, Finset.Icc a b = Finset.Ico a (b + 1) := by
      intro a b
      ext x
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [hconv 1 ⌊X⌋₊, hconv 1 ⌊nLow m X⌋₊,
      hconv (⌊nLow m X⌋₊ + 1) ⌊X⌋₊]
    exact (Finset.sum_Ico_consecutive
      (fun n => ArithmeticFunction.vonMangoldt n * (1 - wgt m X n))
      (by omega : 1 ≤ ⌊nLow m X⌋₊ + 1)
      (by omega : ⌊nLow m X⌋₊ + 1 ≤ ⌊X⌋₊ + 1)).symm
  rw [hsplit]
  have hA : (∑ n ∈ Finset.Icc 1 ⌊nLow m X⌋₊,
        ArithmeticFunction.vonMangoldt n * (1 - wgt m X n))
      ≤ (1 / 3) * nLow m X * Real.log X := by
    have hterm : ∀ n ∈ Finset.Icc 1 ⌊nLow m X⌋₊,
        ArithmeticFunction.vonMangoldt n * (1 - wgt m X n)
          ≤ (1 / 3) * Real.log X := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnn : (n : ℝ) ≤ nLow m X := by
        have : n ≤ ⌊nLow m X⌋₊ := (Finset.mem_Icc.mp hn).2
        calc (n : ℝ) ≤ (⌊nLow m X⌋₊ : ℝ) := by exact_mod_cast this
          _ ≤ nLow m X := Nat.floor_le ha0
      have hnX : (n : ℝ) ≤ X := le_trans hnn haX
      have hw := wgt_ge_two_thirds hm hX hn1 hnn
      have hΛ : ArithmeticFunction.vonMangoldt n ≤ Real.log X :=
        vonMangoldt_le_logX hX hn1 hnX
      have hΛ0 : 0 ≤ ArithmeticFunction.vonMangoldt n :=
        ArithmeticFunction.vonMangoldt_nonneg
      calc ArithmeticFunction.vonMangoldt n * (1 - wgt m X n)
          ≤ Real.log X * (1 / 3) := by
            apply mul_le_mul hΛ (by linarith [hw.1]) (by linarith) (by linarith)
        _ = (1 / 3) * Real.log X := by ring
    calc (∑ n ∈ Finset.Icc 1 ⌊nLow m X⌋₊,
          ArithmeticFunction.vonMangoldt n * (1 - wgt m X n))
        ≤ (Finset.Icc 1 ⌊nLow m X⌋₊).card • ((1 / 3) * Real.log X) :=
          Finset.sum_le_card_nsmul _ _ _ hterm
      _ = (⌊nLow m X⌋₊ : ℝ) * ((1 / 3) * Real.log X) := by
          rw [Nat.card_Icc]
          simp
      _ ≤ nLow m X * ((1 / 3) * Real.log X) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast Nat.floor_le ha0
      _ = (1 / 3) * nLow m X * Real.log X := by ring
  have hR : (∑ n ∈ Finset.Icc (⌊nLow m X⌋₊ + 1) ⌊X⌋₊,
        ArithmeticFunction.vonMangoldt n * (1 - wgt m X n))
      ≤ (X - nLow m X + 1) * Real.log X := by
    have hterm : ∀ n ∈ Finset.Icc (⌊nLow m X⌋₊ + 1) ⌊X⌋₊,
        ArithmeticFunction.vonMangoldt n * (1 - wgt m X n)
          ≤ Real.log X := by
      intro n hn
      have hn1 : 1 ≤ n := le_trans (by norm_num : 1 ≤ ⌊nLow m X⌋₊ + 1)
        (Finset.mem_Icc.mp hn).1
      have hnX : (n : ℝ) ≤ X := by
        have : n ≤ ⌊X⌋₊ := (Finset.mem_Icc.mp hn).2
        calc (n : ℝ) ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast this
          _ ≤ X := Nat.floor_le (by linarith)
      have hΛ : ArithmeticFunction.vonMangoldt n ≤ Real.log X :=
        vonMangoldt_le_logX hX hn1 hnX
      have hΛ0 : 0 ≤ ArithmeticFunction.vonMangoldt n :=
        ArithmeticFunction.vonMangoldt_nonneg
      have hw0 : 0 ≤ wgt m X (n : ℝ) := by
        have harg : 0 ≤ (m : ℝ) * (Real.log (X / (n : ℝ)) / Real.log X) := by
          apply mul_nonneg (by positivity)
          apply div_nonneg _ (le_of_lt hL)
          apply Real.log_nonneg
          rw [le_div_iff₀ (Nat.cast_pos.mpr (by linarith : 0 < n))]
          simp [hnX]
        exact kappa_nonneg harg
      have hw1 : wgt m X (n : ℝ) ≤ 1 := le_of_lt (kappa_lt_one
        (by
          apply mul_nonneg (by positivity)
          apply div_nonneg _ (le_of_lt hL)
          apply Real.log_nonneg
          rw [le_div_iff₀ (Nat.cast_pos.mpr (by linarith : 0 < n))]
          simp [hnX]))
      calc ArithmeticFunction.vonMangoldt n * (1 - wgt m X n)
          ≤ Real.log X * 1 := by
            apply mul_le_mul hΛ (by linarith [hw1]) (by linarith [hw1])
              (by linarith [hL])
        _ = Real.log X := by ring
    calc (∑ n ∈ Finset.Icc (⌊nLow m X⌋₊ + 1) ⌊X⌋₊,
          ArithmeticFunction.vonMangoldt n * (1 - wgt m X n))
        ≤ (Finset.Icc (⌊nLow m X⌋₊ + 1) ⌊X⌋₊).card • Real.log X :=
          Finset.sum_le_card_nsmul _ _ _ hterm
      _ = ((⌊X⌋₊ : ℝ) - ⌊nLow m X⌋₊) * Real.log X := by
          have hcard : (Finset.Icc (⌊nLow m X⌋₊ + 1) ⌊X⌋₊).card
              = ⌊X⌋₊ - ⌊nLow m X⌋₊ := by
            rw [Nat.card_Icc]; omega
          have hle2 : ⌊nLow m X⌋₊ ≤ ⌊X⌋₊ := Nat.floor_mono haX
          rw [hcard, nsmul_eq_mul, Nat.cast_sub hle2]
      _ ≤ (X - nLow m X + 1) * Real.log X := by
          apply mul_le_mul_of_nonneg_right _ (le_of_lt hL)
          have h1 : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le (by linarith)
          have h2 : (nLow m X : ℝ) - 1 < (⌊nLow m X⌋₊ : ℝ) := by
            have h := Nat.lt_floor_add_one (nLow m X)
            linarith
          linarith
  have hkey : Real.log X ≤ (2 / 3) * nLow m X * Real.log X := by
    have h := mul_le_mul_of_nonneg_right ha (le_of_lt hL)
    linarith
  linarith [hA, hR, hkey, hL]

noncomputable def dyadicBlock (m : ℕ) (X : ℝ) (k : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc
      (⌊X ^ (1 - (1 / 2 : ℝ) ^ k)⌋₊ + 1)
      ⌊X ^ (1 - (1 / 2 : ℝ) ^ (k + 1))⌋₊,
    ArithmeticFunction.vonMangoldt n * (1 - wgt m X n)

def AVG (_m : ℕ) (X : ℝ) : Prop :=
  ∀ y₁ y₂ : ℝ, 1 ≤ y₁ → y₁ ≤ y₂ → y₂ ≤ X →
    (∑ n ∈ Finset.Icc (⌊y₁⌋₊ + 1) ⌊y₂⌋₊,
      ArithmeticFunction.vonMangoldt n)
      ≤ 4 * (y₂ - y₁) + 12 * Real.log X

lemma one_sub_kappa_le {t : ℝ} (ht : 0 < t) : 1 - kappa t ≤ 1 / t := by
  have h1 : (1:ℝ) - kappa t = 1 / (1 + t) := by
    have hne : (1:ℝ) + t ≠ 0 := ne_of_gt (by linarith)
    unfold kappa; rw [abs_of_nonneg (le_of_lt ht)]
    field_simp; ring
  rw [h1]; exact one_div_le_one_div_of_le ht (by linarith)
lemma inv_half_pow (k : ℕ) : ((1/2:ℝ)^k)⁻¹ = (2:ℝ)^k := by
  rw [← inv_pow, inv_div]; norm_num
lemma rpow_width_le {X : ℝ} (hX : 2 ≤ X) (k : ℕ) :
    X ^ (1 - (1/2:ℝ)^(k+1)) - X ^ (1 - (1/2:ℝ)^k)
      ≤ X * ((1/2:ℝ)^k * Real.log X) / 2 := by
  have hX0 : (0:ℝ) < X := by linarith
  have hlog : (0:ℝ) ≤ Real.log X := Real.log_nonneg (by linarith)
  have h1 : ∀ u : ℝ, X ^ (1 - u) = X * Real.exp (-(u * Real.log X)) := by
    intro u
    rw [Real.rpow_sub hX0, Real.rpow_one, Real.rpow_def_of_pos hX0,
      div_eq_mul_inv, ← Real.exp_neg]
    congr 1; rw [mul_comm]
  rw [h1, h1, show (1/2:ℝ)^(k+1) = (1/2:ℝ)^k / 2 by rw [pow_succ]; ring,
    show (1/2:ℝ)^k / 2 * Real.log X = ((1/2:ℝ)^k * Real.log X) / 2 by ring]
  set t := (1/2:ℝ)^k * Real.log X with ht
  have ht0 : (0:ℝ) ≤ t := by rw [ht]; exact mul_nonneg (by positivity) hlog
  have hA : Real.exp (-(t/2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hB : (0:ℝ) ≤ 1 - Real.exp (-(t/2)) := by linarith
  have hC : 1 - Real.exp (-(t/2)) ≤ t / 2 := by
    have h := Real.add_one_le_exp (-(t/2)); linarith
  have hexp : Real.exp (-(t/2)) - Real.exp (-t)
      = Real.exp (-(t/2)) * (1 - Real.exp (-(t/2))) := by
    have h2 : -t = -(t/2) + -(t/2) := by ring
    rw [h2, Real.exp_add]; ring
  have hbound : Real.exp (-(t/2)) - Real.exp (-t) ≤ t / 2 := by
    rw [hexp]
    have hmul := mul_le_mul hA hC hB (by norm_num : (0:ℝ) ≤ (1:ℝ))
    linarith
  calc X * Real.exp (-(t/2)) - X * Real.exp (-t)
      = X * (Real.exp (-(t/2)) - Real.exp (-t)) := by ring
    _ ≤ X * (t / 2) := mul_le_mul_of_nonneg_left hbound (by linarith)
    _ = X * t / 2 := by ring
lemma one_sub_wgt_le {m : ℕ} {X : ℝ} (hm : 1 ≤ m) (hX : 2 ≤ X) (k : ℕ)
    {n : ℝ} (hn : (1:ℝ) ≤ n) (hnb : n ≤ X ^ (1 - (1/2:ℝ)^(k+1))) :
    1 - wgt m X n ≤ (2:ℝ)^(k+1) / (m:ℝ) := by
  have hX0 : (0:ℝ) < X := by linarith
  have hlogX : (0:ℝ) < Real.log X := Real.log_pos (by linarith)
  have hm0 : (0:ℝ) < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hlog : (1/2:ℝ)^(k+1) * Real.log X ≤ Real.log (X / n) := by
    have hb0 : (0:ℝ) < X ^ (1 - (1/2:ℝ)^(k+1)) := Real.rpow_pos_of_pos hX0 _
    have h2 : X / (X ^ (1 - (1/2:ℝ)^(k+1))) ≤ X / n :=
      div_le_div_of_nonneg_left (le_of_lt hX0) (by linarith : (0:ℝ) < n) hnb
    have h3 : Real.log (X / (X ^ (1 - (1/2:ℝ)^(k+1))))
        = (1/2:ℝ)^(k+1) * Real.log X := by
      rw [Real.log_div (ne_of_gt hX0) (ne_of_gt hb0), Real.log_rpow hX0]; ring
    have h4 : Real.log (X / (X ^ (1 - (1/2:ℝ)^(k+1)))) ≤ Real.log (X / n) :=
      Real.log_le_log (div_pos hX0 hb0) h2
    rwa [h3] at h4
  have ht : (m:ℝ) * (1/2:ℝ)^(k+1)
      ≤ (m:ℝ) * (Real.log (X / n) / Real.log X) := by
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hm0)
    rw [le_div_iff₀ hlogX]; exact hlog
  have ht0 : (0:ℝ) < (m:ℝ) * (Real.log (X / n) / Real.log X) :=
    lt_of_lt_of_le (mul_pos hm0 (by positivity)) ht
  have hκ : 1 - wgt m X n ≤ 1 / ((m:ℝ) * (Real.log (X / n) / Real.log X)) := by
    unfold wgt; exact one_sub_kappa_le ht0
  have hconv : (1:ℝ) / ((m:ℝ) * (1/2:ℝ)^(k+1)) = (2:ℝ)^(k+1) / (m:ℝ) := by
    rw [one_div, mul_inv, inv_half_pow, div_eq_mul_inv]; ring
  calc 1 - wgt m X n
      ≤ 1 / ((m:ℝ) * (Real.log (X / n) / Real.log X)) := hκ
    _ ≤ 1 / ((m:ℝ) * (1/2:ℝ)^(k+1)) :=
        one_div_le_one_div_of_le (mul_pos hm0 (by positivity)) ht
    _ = (2:ℝ)^(k+1) / (m:ℝ) := hconv
theorem dyadicBlock_le_of_AVG {m : ℕ} {X : ℝ} (hm : 1 ≤ m) (hX : 2 ≤ X)
    (hmX : (m:ℝ) ≤ X) (hAVG : AVG m X) {k : ℕ}
    (hk : k ≤ Nat.ceil (Real.log (m:ℝ) / Real.log 2)) :
    dyadicBlock m X k ≤ 52 * X * Real.log X / (m:ℝ) := by
  have hX1 : (1:ℝ) ≤ X := by linarith
  have hX0 : (0:ℝ) < X := by linarith
  have hm0 : (0:ℝ) < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hlogX : (0:ℝ) < Real.log X := Real.log_pos (by linarith)
  have hlog : (0:ℝ) ≤ Real.log X := le_of_lt hlogX
  have hnonneg : (0:ℝ) ≤ (2:ℝ)^(k+1) / (m:ℝ) :=
    div_nonneg (pow_nonneg (by norm_num) _) (Nat.cast_nonneg m)
  have ha1 : (1:ℝ) ≤ X ^ (1 - (1/2:ℝ)^k) :=
    Real.one_le_rpow hX1 (by
      have h : (1/2:ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith)
  have hab : X ^ (1 - (1/2:ℝ)^k) ≤ X ^ (1 - (1/2:ℝ)^(k+1)) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by
      have h1 : (1/2:ℝ)^(k+1) ≤ (1/2:ℝ)^k :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith)
  have hbX : X ^ (1 - (1/2:ℝ)^(k+1)) ≤ X := by
    calc X ^ (1 - (1/2:ℝ)^(k+1)) ≤ X ^ (1:ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le hX1
          have h1 : (0:ℝ) ≤ (1/2:ℝ)^(k+1) := by positivity
          linarith
      _ = X := Real.rpow_one X
  have hterm : ∀ n ∈ Finset.Icc (⌊X ^ (1 - (1/2:ℝ)^k)⌋₊ + 1)
      ⌊X ^ (1 - (1/2:ℝ)^(k+1))⌋₊,
      ArithmeticFunction.vonMangoldt n * (1 - wgt m X (n:ℝ))
        ≤ (2:ℝ)^(k+1) / (m:ℝ) * ArithmeticFunction.vonMangoldt n := by
    intro n hn; rw [Finset.mem_Icc] at hn
    have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hnb : (n:ℝ) ≤ X ^ (1 - (1/2:ℝ)^(k+1)) :=
      le_trans (by exact_mod_cast hn.2)
        (Nat.floor_le (Real.rpow_nonneg (le_of_lt hX0) _))
    have hΛ : (0:ℝ) ≤ ArithmeticFunction.vonMangoldt n :=
      ArithmeticFunction.vonMangoldt_nonneg
    calc ArithmeticFunction.vonMangoldt n * (1 - wgt m X (n:ℝ))
        ≤ ArithmeticFunction.vonMangoldt n * ((2:ℝ)^(k+1) / (m:ℝ)) :=
          mul_le_mul_of_nonneg_left (one_sub_wgt_le hm hX k hn1 hnb) hΛ
      _ = (2:ℝ)^(k+1) / (m:ℝ) * ArithmeticFunction.vonMangoldt n := by ring
  have hsum : dyadicBlock m X k
      ≤ ((2:ℝ)^(k+1) / (m:ℝ)) * ∑ n ∈ Finset.Icc
          (⌊X ^ (1 - (1/2:ℝ)^k)⌋₊ + 1)
          ⌊X ^ (1 - (1/2:ℝ)^(k+1))⌋₊,
          ArithmeticFunction.vonMangoldt n := by
    unfold dyadicBlock; rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
  have hAVG' : (∑ n ∈ Finset.Icc (⌊X ^ (1 - (1/2:ℝ)^k)⌋₊ + 1)
        ⌊X ^ (1 - (1/2:ℝ)^(k+1))⌋₊, ArithmeticFunction.vonMangoldt n)
      ≤ 4 * (X ^ (1 - (1/2:ℝ)^(k+1)) - X ^ (1 - (1/2:ℝ)^k))
        + 12 * Real.log X :=
    hAVG _ _ ha1 hab hbX
  have h2k : (2:ℝ)^(k+1) ≤ 4 * (m:ℝ) := by
    have h1 : (2:ℝ) ^ (Real.log (m:ℝ) / Real.log 2) = (m:ℝ) := by
      rw [show Real.log (m:ℝ) / Real.log 2 = Real.logb 2 (m:ℝ) from rfl]
      exact Real.rpow_logb (by norm_num) (by norm_num) hm0
    have hlogm : (0:ℝ) ≤ Real.log (m:ℝ) / Real.log 2 :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast hm))
        (le_of_lt (Real.log_pos (by norm_num)))
    have hK1 : (2:ℝ) ^ Nat.ceil (Real.log (m:ℝ) / Real.log 2) < 2 * (m:ℝ) := by
      rw [← Real.rpow_natCast]
      have h2 := Real.rpow_lt_rpow_of_exponent_lt (show (1:ℝ) < 2 by norm_num)
        (Nat.ceil_lt_add_one hlogm)
      rwa [show (2:ℝ) ^ (Real.log (m:ℝ) / Real.log 2 + 1) = 2 * (m:ℝ) by
        rw [Real.rpow_add (by norm_num), h1, Real.rpow_one]; ring] at h2
    have h4 : (2:ℝ)^(k+1)
        ≤ (2:ℝ)^(Nat.ceil (Real.log (m:ℝ) / Real.log 2) + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_succ] at h4
    rw [pow_succ] at h4
    rw [pow_succ]
    linarith
  have hpow2 : (2:ℝ)^(k+1) * (1/2:ℝ)^k = 2 := by
    have h : (2:ℝ)^k * (1/2:ℝ)^k = 1 := by rw [← mul_pow]; norm_num
    rw [pow_succ]; linear_combination 2 * h
  have hA : ((2:ℝ)^(k+1) / (m:ℝ)) * (4 * (X * ((1/2:ℝ)^k * Real.log X) / 2))
      = 4 * X * Real.log X / (m:ℝ) := by
    rw [div_mul_eq_mul_div, div_eq_div_iff (ne_of_gt hm0) (ne_of_gt hm0)]
    linear_combination (2 * X * Real.log X * (m:ℝ)) * hpow2
  have hB : ((2:ℝ)^(k+1) / (m:ℝ)) * (12 * Real.log X) ≤ 48 * Real.log X := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hm0]
    have h := mul_le_mul_of_nonneg_right h2k (mul_nonneg (show (0:ℝ) ≤ 12 by norm_num) hlog)
    linarith
  have h48 : 48 * Real.log X ≤ 48 * X * Real.log X / (m:ℝ) := by
    rw [le_div_iff₀ hm0]
    have h := mul_le_mul_of_nonneg_left hmX (mul_nonneg (show (0:ℝ) ≤ 48 by norm_num) hlog)
    linarith
  calc dyadicBlock m X k
      ≤ ((2:ℝ)^(k+1) / (m:ℝ)) * (4 * (X ^ (1 - (1/2:ℝ)^(k+1))
          - X ^ (1 - (1/2:ℝ)^k)) + 12 * Real.log X) :=
        le_trans hsum (mul_le_mul_of_nonneg_left hAVG' hnonneg)
    _ ≤ ((2:ℝ)^(k+1) / (m:ℝ)) * (4 * (X * ((1/2:ℝ)^k * Real.log X) / 2)
          + 12 * Real.log X) := by
        apply mul_le_mul_of_nonneg_left _ hnonneg
        have hw := rpow_width_le hX k; linarith
    _ ≤ 4 * X * Real.log X / (m:ℝ) + 48 * Real.log X := by
        rw [mul_add]; exact add_le_add hA.le hB
    _ ≤ 52 * X * Real.log X / (m:ℝ) := by
        calc 4 * X * Real.log X / (m:ℝ) + 48 * Real.log X
            ≤ 4 * X * Real.log X / (m:ℝ) + 48 * X * Real.log X / (m:ℝ) :=
              add_le_add_right h48 _
          _ = 52 * X * Real.log X / (m:ℝ) := by ring

lemma sum_Icc_split {f : ℕ → ℝ} {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    (∑ n ∈ Finset.Icc a c, f n)
      = (∑ n ∈ Finset.Icc a b, f n)
        + ∑ n ∈ Finset.Icc (b + 1) c, f n := by
  have hconv : ∀ x y : ℕ, Finset.Icc x y = Finset.Ico x (y + 1) := by
    intro x y
    ext z
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hconv a c, hconv a b, hconv (b + 1) c]
  exact (Finset.sum_Ico_consecutive f (by omega : a ≤ b + 1)
    (by omega : b + 1 ≤ c + 1)).symm

set_option maxHeartbeats 1000000 in
lemma sum_dyadic_blocks {f : ℕ → ℝ} {X : ℝ} (hX : 2 ≤ X)
    (hf1 : f 1 = 0) (k : ℕ) :
    (∑ n ∈ Finset.Icc 1 ⌊X ^ (1 - (1 / 2 : ℝ) ^ k)⌋₊, f n)
      = ∑ j ∈ Finset.range k,
          ∑ n ∈ Finset.Icc (⌊X ^ (1 - (1 / 2 : ℝ) ^ j)⌋₊ + 1)
            ⌊X ^ (1 - (1 / 2 : ℝ) ^ (j + 1))⌋₊, f n := by
  have hX1 : (1 : ℝ) ≤ X := by linarith
  have hfloor1 : ∀ i : ℕ, 1 ≤ ⌊X ^ (1 - (1 / 2 : ℝ) ^ i)⌋₊ := by
    intro i
    have h1 : (1 : ℝ) ≤ X ^ (1 - (1 / 2 : ℝ) ^ i) :=
      Real.one_le_rpow hX1 (by
        have h2 : (1 / 2 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith)
    exact Nat.le_floor h1
  induction k with
  | zero =>
    rw [Finset.sum_range_zero]
    have hX0 : X ^ (1 - (1 / 2 : ℝ) ^ 0) = 1 := by simp
    rw [hX0, Nat.floor_one, Finset.Icc_self]
    simp [hf1]
  | succ k ih =>
    have hmono : ⌊X ^ (1 - (1 / 2 : ℝ) ^ k)⌋₊
        ≤ ⌊X ^ (1 - (1 / 2 : ℝ) ^ (k + 1))⌋₊ := by
      apply Nat.floor_mono
      apply Real.rpow_le_rpow_of_exponent_le hX1
      have h1 : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ k :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith
    have hsplit := sum_Icc_split (f := f) (a := 1)
      (b := ⌊X ^ (1 - (1 / 2 : ℝ) ^ k)⌋₊)
      (c := ⌊X ^ (1 - (1 / 2 : ℝ) ^ (k + 1))⌋₊)
      (hfloor1 k) hmono
    rw [hsplit, ih, Finset.sum_range_succ]

lemma X_sub_rpow_le {X : ℝ} (hX : 2 ≤ X) {s : ℝ} (_hs0 : 0 ≤ s) :
    X - X ^ (1 - s) ≤ X * s * Real.log X := by
  have hX0 : (0 : ℝ) < X := by linarith
  have h1 : X ^ (1 - s) = X * Real.exp (-(s * Real.log X)) := by
    rw [Real.rpow_sub hX0, Real.rpow_one, Real.rpow_def_of_pos hX0,
      div_eq_mul_inv, ← Real.exp_neg]
    congr 1
    rw [mul_comm]
  rw [h1]
  have h2 : 1 - Real.exp (-(s * Real.log X)) ≤ s * Real.log X := by
    have h := Real.add_one_le_exp (-(s * Real.log X))
    linarith
  calc X - X * Real.exp (-(s * Real.log X))
      = X * (1 - Real.exp (-(s * Real.log X))) := by ring
    _ ≤ X * (s * Real.log X) := by
        apply mul_le_mul_of_nonneg_left h2 (by linarith)
    _ = X * s * Real.log X := by ring

set_option maxHeartbeats 1000000 in
theorem ASK_sharp_of_AVG {m : ℕ} (hm : 1 ≤ m) {X : ℝ} (hX : 2 ≤ X)
    (hmX : (m : ℝ) ≤ X) (hAVG : AVG m X) :
    abs ((∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
        ArithmeticFunction.vonMangoldt n * wgt m X n)
     - (∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
        ArithmeticFunction.vonMangoldt n))
    ≤ (52 * (Real.log (m : ℝ) / Real.log 2 + 2) + 14)
        * X * Real.log X / (m : ℝ) := by
  have hX0 : (0 : ℝ) < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by linarith)
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  set K := Nat.ceil (Real.log (m : ℝ) / Real.log 2) with hKdef
  set s : ℝ := (1 / 2 : ℝ) ^ (K + 1) with hsdef
  set Y : ℝ := X ^ (1 - s) with hYdef
  have hlogm : (0 : ℝ) ≤ Real.log (m : ℝ) / Real.log 2 := by
    apply div_nonneg _ (le_of_lt hlog2)
    apply Real.log_nonneg
    exact_mod_cast hm
  have hKge : Real.log (m : ℝ) / Real.log 2 ≤ (K : ℝ) := Nat.le_ceil _
  have hKlt : (K : ℝ) < Real.log (m : ℝ) / Real.log 2 + 1 :=
    Nat.ceil_lt_add_one hlogm
  have hm_le_pow : (m : ℝ) ≤ (2 : ℝ) ^ K := by
    have hcast : (2 : ℝ) ^ ((K : ℝ)) = (2 : ℝ) ^ K := Real.rpow_natCast 2 K
    rw [← hcast]
    have h : (2 : ℝ) ^ (Real.log (m : ℝ) / Real.log 2) = (m : ℝ) := by
      rw [show Real.log (m : ℝ) / Real.log 2 = Real.logb 2 (m : ℝ) from rfl]
      exact Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
    rw [← h]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hKge
  have hsK : (1 / 2 : ℝ) ^ K ≤ 1 / (m : ℝ) := by
    rw [show (1 / 2 : ℝ) ^ K = 1 / (2 : ℝ) ^ K by rw [one_div_pow]]
    exact one_div_le_one_div_of_le (by positivity) hm_le_pow
  have hs_le : s ≤ 1 / (2 * (m : ℝ)) := by
    rw [hsdef, pow_succ]
    calc (1 / 2 : ℝ) ^ K * (1 / 2) ≤ (1 / (m : ℝ)) * (1 / 2) := by
          apply mul_le_mul_of_nonneg_right hsK (by norm_num)
      _ = 1 / (2 * (m : ℝ)) := by field_simp
  have hY1 : (1 : ℝ) ≤ Y := by
    rw [hYdef]
    apply Real.one_le_rpow (by linarith)
    have : (0 : ℝ) ≤ s := by rw [hsdef]; positivity
    have : s ≤ 1 := by
      rw [hsdef]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hYX : Y ≤ X := by
    rw [hYdef]
    calc X ^ (1 - s) ≤ X ^ (1 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le (by linarith)
          have : (0 : ℝ) ≤ s := by rw [hsdef]; positivity
          linarith
      _ = X := Real.rpow_one X
  have htail_width : X - Y ≤ X * Real.log X / (2 * (m : ℝ)) := by
    have h := X_sub_rpow_le hX (s := s) (by rw [hsdef]; positivity)
    rw [← hYdef] at h
    calc X - Y ≤ X * s * Real.log X := h
      _ ≤ X * (1 / (2 * (m : ℝ))) * Real.log X := by
          apply mul_le_mul_of_nonneg_right _ (le_of_lt hL)
          apply mul_le_mul_of_nonneg_left hs_le (by linarith)
      _ = X * Real.log X / (2 * (m : ℝ)) := by field_simp
  have hdiff : (∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
        ArithmeticFunction.vonMangoldt n * wgt m X n)
     - ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
        ArithmeticFunction.vonMangoldt n
     = -∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
        ArithmeticFunction.vonMangoldt n * (1 - wgt m X n) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro n _
    ring
  have hnonneg : 0 ≤ ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
      ArithmeticFunction.vonMangoldt n * (1 - wgt m X n) := by
    apply Finset.sum_nonneg
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnX : (n : ℝ) ≤ X := by
      have : n ≤ ⌊X⌋₊ := (Finset.mem_Icc.mp hn).2
      calc (n : ℝ) ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast this
        _ ≤ X := Nat.floor_le (by linarith)
    have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt n :=
      ArithmeticFunction.vonMangoldt_nonneg
    have hw : wgt m X (n : ℝ) ≤ 1 := by
      have harg : 0 ≤ (m : ℝ) * (Real.log (X / (n : ℝ)) / Real.log X) := by
        apply mul_nonneg (by positivity)
        apply div_nonneg _ (le_of_lt hL)
        apply Real.log_nonneg
        rw [le_div_iff₀ (Nat.cast_pos.mpr (by linarith : 0 < n))]
        simp [hnX]
      exact le_of_lt (kappa_lt_one harg)
    exact mul_nonneg hΛ (by linarith)
  rw [hdiff, abs_neg, abs_of_nonneg hnonneg]
  have hsplit := sum_Icc_split
    (f := fun n => ArithmeticFunction.vonMangoldt n * (1 - wgt m X n))
    (a := 1) (b := ⌊Y⌋₊) (c := ⌊X⌋₊)
    (Nat.le_floor hY1)
    (Nat.floor_mono hYX)
  rw [hsplit]
  have hhead : (∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
        ArithmeticFunction.vonMangoldt n * (1 - wgt m X n))
      ≤ 52 * ((K : ℝ) + 1) * X * Real.log X / (m : ℝ) := by
    have hYeq : ⌊Y⌋₊ = ⌊X ^ (1 - (1 / 2 : ℝ) ^ (K + 1))⌋₊ := by
      rw [hYdef, hsdef]
    have hf1 : ArithmeticFunction.vonMangoldt 1 * (1 - wgt m X (1 : ℝ)) = 0 := by
      simp
    rw [hYeq, sum_dyadic_blocks (f := fun n =>
      ArithmeticFunction.vonMangoldt n * (1 - wgt m X n)) hX hf1 (K + 1)]
    calc (∑ k ∈ Finset.range (K + 1),
            ∑ n ∈ Finset.Icc (⌊X ^ (1 - (1 / 2 : ℝ) ^ k)⌋₊ + 1)
              ⌊X ^ (1 - (1 / 2 : ℝ) ^ (k + 1))⌋₊,
            ArithmeticFunction.vonMangoldt n * (1 - wgt m X n))
        ≤ (Finset.range (K + 1)).card • (52 * X * Real.log X / (m : ℝ)) := by
          apply Finset.sum_le_card_nsmul
          intro k hk
          have hkK : k ≤ K := by
            have := Finset.mem_range.mp hk
            omega
          exact dyadicBlock_le_of_AVG hm hX hmX hAVG hkK
      _ = ((K : ℝ) + 1) * (52 * X * Real.log X / (m : ℝ)) := by
          rw [Finset.card_range]
          simp
      _ = 52 * ((K : ℝ) + 1) * X * Real.log X / (m : ℝ) := by ring
  have htail : (∑ n ∈ Finset.Icc (⌊Y⌋₊ + 1) ⌊X⌋₊,
        ArithmeticFunction.vonMangoldt n * (1 - wgt m X n))
      ≤ 14 * X * Real.log X / (m : ℝ) := by
    have hle : (∑ n ∈ Finset.Icc (⌊Y⌋₊ + 1) ⌊X⌋₊,
          ArithmeticFunction.vonMangoldt n * (1 - wgt m X n))
        ≤ ∑ n ∈ Finset.Icc (⌊Y⌋₊ + 1) ⌊X⌋₊,
          ArithmeticFunction.vonMangoldt n := by
      apply Finset.sum_le_sum
      intro n hn
      have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt n :=
        ArithmeticFunction.vonMangoldt_nonneg
      have hw : 0 ≤ wgt m X (n : ℝ) := by
        have hn1 : 1 ≤ n := le_trans (by norm_num : 1 ≤ ⌊Y⌋₊ + 1)
          (Finset.mem_Icc.mp hn).1
        have hnX : (n : ℝ) ≤ X := by
          have : n ≤ ⌊X⌋₊ := (Finset.mem_Icc.mp hn).2
          calc (n : ℝ) ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast this
            _ ≤ X := Nat.floor_le (by linarith)
        have harg : 0 ≤ (m : ℝ) * (Real.log (X / (n : ℝ)) / Real.log X) := by
          apply mul_nonneg (by positivity)
          apply div_nonneg _ (le_of_lt hL)
          apply Real.log_nonneg
          rw [le_div_iff₀ (Nat.cast_pos.mpr (by linarith : 0 < n))]
          simp [hnX]
        exact kappa_nonneg harg
      calc ArithmeticFunction.vonMangoldt n * (1 - wgt m X n)
          ≤ ArithmeticFunction.vonMangoldt n * 1 := by
            apply mul_le_mul_of_nonneg_left (by linarith) hΛ
        _ = ArithmeticFunction.vonMangoldt n := by ring
    have havg := hAVG Y X hY1 hYX (le_refl X)
    calc (∑ n ∈ Finset.Icc (⌊Y⌋₊ + 1) ⌊X⌋₊,
          ArithmeticFunction.vonMangoldt n * (1 - wgt m X n))
        ≤ 4 * (X - Y) + 12 * Real.log X := le_trans hle havg
      _ ≤ 4 * (X * Real.log X / (2 * (m : ℝ))) + 12 * Real.log X := by
          linarith [htail_width]
      _ = 2 * X * Real.log X / (m : ℝ) + 12 * Real.log X := by field_simp; ring
      _ ≤ 14 * X * Real.log X / (m : ℝ) := by
          have h2 : Real.log X ≤ X * Real.log X / (m : ℝ) := by
            rw [le_div_iff₀ hm0]
            calc Real.log X * (m : ℝ) ≤ Real.log X * X := by
                  apply mul_le_mul_of_nonneg_left hmX (le_of_lt hL)
              _ = X * Real.log X := by ring
          calc 2 * X * Real.log X / (m : ℝ) + 12 * Real.log X
              ≤ 2 * X * Real.log X / (m : ℝ)
                + 12 * (X * Real.log X / (m : ℝ)) := by
                apply add_le_add_right
                apply mul_le_mul_of_nonneg_left h2 (by norm_num)
            _ = 14 * X * Real.log X / (m : ℝ) := by ring
  calc (∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
        ArithmeticFunction.vonMangoldt n * (1 - wgt m X n))
      + ∑ n ∈ Finset.Icc (⌊Y⌋₊ + 1) ⌊X⌋₊,
        ArithmeticFunction.vonMangoldt n * (1 - wgt m X n)
      ≤ 52 * ((K : ℝ) + 1) * X * Real.log X / (m : ℝ)
        + 14 * X * Real.log X / (m : ℝ) := by
        apply add_le_add hhead htail
    _ ≤ (52 * (Real.log (m : ℝ) / Real.log 2 + 2) + 14)
        * X * Real.log X / (m : ℝ) := by
        have hK : (K : ℝ) + 1 ≤ Real.log (m : ℝ) / Real.log 2 + 2 := by
          linarith [hKlt]
        have hpos : (0 : ℝ) ≤ X * Real.log X / (m : ℝ) := by positivity
        calc 52 * ((K : ℝ) + 1) * X * Real.log X / (m : ℝ)
            + 14 * X * Real.log X / (m : ℝ)
            = (52 * ((K : ℝ) + 1) + 14) * (X * Real.log X / (m : ℝ)) := by
              ring
          _ ≤ (52 * (Real.log (m : ℝ) / Real.log 2 + 2) + 14)
              * (X * Real.log X / (m : ℝ)) := by
              apply mul_le_mul_of_nonneg_right _ hpos
              linarith [hK]
          _ = (52 * (Real.log (m : ℝ) / Real.log 2 + 2) + 14)
              * X * Real.log X / (m : ℝ) := by ring

noncomputable def ErrF (m : ℕ) (X : ℝ) : ℝ :=
  (52 * (Real.log (m : ℝ) / Real.log 2) + 118) * X * Real.log X / (m : ℝ)
    + (m : ℝ)

noncomputable def ASKsum (m : ℕ) (X : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
    ArithmeticFunction.vonMangoldt n * wgt m X n

theorem no_offline_zero_of_DIV
    {m : ℕ} {X : ℝ} (MAIN A : ℝ) (shift : ℝ → ℝ)
    (hDIV : |ASKsum m X - MAIN - A| ≤ ErrF m X)
    (hmove : ∀ δ : ℝ, δ ≠ 0 → |shift δ| > 2 * ErrF m X)
    (δ : ℝ) (hδ : δ ≠ 0)
    (hzero : |ASKsum m X - (MAIN + shift δ) - A| ≤ ErrF m X) :
    False := by
  have htri : |shift δ|
      ≤ |ASKsum m X - MAIN - A|
        + |ASKsum m X - (MAIN + shift δ) - A| := by
    have h : shift δ
        = (ASKsum m X - MAIN - A)
          - (ASKsum m X - (MAIN + shift δ) - A) := by ring
    have h2 := abs_sub (ASKsum m X - MAIN - A)
      (ASKsum m X - (MAIN + shift δ) - A)
    rw [← h] at h2
    exact h2
  have hle : |shift δ| ≤ 2 * ErrF m X := by linarith [htri, hDIV, hzero]
  linarith [hmove δ hδ, hle]

#print axioms ASK_bridge_weak
#print axioms ASK_sharp_of_AVG
#print axioms no_offline_zero_of_DIV
