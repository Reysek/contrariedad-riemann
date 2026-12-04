import Mathlib

noncomputable def kappa (a : ℝ) : ℝ := a / (1 + |a|)

lemma kappa_two : kappa 2 = 2 / 3 := by unfold kappa; norm_num
lemma kappa_half : kappa (1 / 2) = 1 / 3 := by unfold kappa; norm_num

noncomputable def wgt (m : ℕ) (X n : ℝ) : ℝ :=
  kappa ((m : ℝ) * (Real.log (X / n) / Real.log X))

lemma wgt_anchor_low {m : ℕ} (hm : 1 ≤ m) {X : ℝ} (hX : 1 < X) :
    wgt m X (X ^ (1 - 2 / (m : ℝ))) = 2 / 3 := by
  unfold wgt
  have hX0 : (0 : ℝ) < X := by linarith
  have hlog : Real.log X ≠ 0 := (Real.log_pos hX).ne'
  have hp : (0 : ℝ) < X ^ (1 - 2 / (m : ℝ)) := Real.rpow_pos_of_pos hX0 _
  rw [Real.log_div hX0.ne' hp.ne', Real.log_rpow hX0]
  have h1 : Real.log X - (1 - 2 / (m : ℝ)) * Real.log X = (2 / (m : ℝ)) * Real.log X := by ring
  rw [h1, mul_div_cancel_right₀ _ hlog]
  have hm0 : (m : ℝ) ≠ 0 := by
    have : (0 : ℝ) < m := Nat.cast_pos.mpr (by linarith)
    linarith
  have h2 : (m : ℝ) * (2 / (m : ℝ)) = 2 := by field_simp
  rw [h2, kappa_two]

lemma wgt_anchor_high {m : ℕ} (hm : 1 ≤ m) {X : ℝ} (hX : 1 < X) :
    wgt m X (X ^ (1 - 1 / (2 * (m : ℝ)))) = 1 / 3 := by
  unfold wgt
  have hX0 : (0 : ℝ) < X := by linarith
  have hlog : Real.log X ≠ 0 := (Real.log_pos hX).ne'
  have hp : (0 : ℝ) < X ^ (1 - 1 / (2 * (m : ℝ))) := Real.rpow_pos_of_pos hX0 _
  rw [Real.log_div hX0.ne' hp.ne', Real.log_rpow hX0]
  have h1 : Real.log X - (1 - 1 / (2 * (m : ℝ))) * Real.log X
      = (1 / (2 * (m : ℝ))) * Real.log X := by ring
  rw [h1, mul_div_cancel_right₀ _ hlog]
  have hm0 : (m : ℝ) ≠ 0 := by
    have : (0 : ℝ) < m := Nat.cast_pos.mpr (by linarith)
    linarith
  have h2 : (m : ℝ) * (1 / (2 * (m : ℝ))) = 1 / 2 := by field_simp
  rw [h2, kappa_half]

lemma wgt_transition_width {m : ℕ} (hm : 1 ≤ m) {X : ℝ} (hX : 2 ≤ X) :
    X ^ (1 - 1 / (2 * (m : ℝ))) - X ^ (1 - 2 / (m : ℝ))
      ≤ (3 / 2) * X * Real.log X / (m : ℝ) := by
  have hX0 : (0 : ℝ) < X := by linarith
  have hlog : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr (by linarith)
  set a : ℝ := Real.log X / (2 * m) with ha_def
  set b : ℝ := 2 * Real.log X / m with hb_def
  have ha0 : 0 ≤ a := by rw [ha_def]; positivity
  have hb0 : 0 ≤ b := by rw [hb_def]; positivity
  have hab : a ≤ b := by
    rw [ha_def, hb_def]
    have h1 : Real.log X / (2 * (m : ℝ)) = (1 / 4) * (2 * Real.log X / (m : ℝ)) := by
      field_simp; ring
    rw [h1]
    have h2 : (0 : ℝ) ≤ 2 * Real.log X / (m : ℝ) := by positivity
    linarith
  have hba : b - a = 3 * Real.log X / (2 * m) := by
    rw [ha_def, hb_def]; field_simp; ring
  have hX_pow : ∀ s : ℝ, X ^ (1 + s) = X * Real.exp (s * Real.log X) := by
    intro s
    rw [Real.rpow_add hX0, Real.rpow_one, Real.rpow_def_of_pos hX0,
      mul_comm (Real.log X) s]
  have key :
    X ^ (1 - 1 / (2 * (m : ℝ))) - X ^ (1 - 2 / (m : ℝ))
      = X * (Real.exp (-a) - Real.exp (-b)) := by
    have e1 : Real.exp ((-1 / (2 * (m : ℝ))) * Real.log X) = Real.exp (-a) := by
      rw [ha_def]; congr 1; field_simp
    have e2 : Real.exp ((-2 / (m : ℝ)) * Real.log X) = Real.exp (-b) := by
      rw [hb_def]; congr 1; field_simp
    rw [show (1 : ℝ) - 1 / (2 * m) = 1 + (-1 / (2 * m)) by ring, hX_pow, e1]
    rw [show (1 : ℝ) - 2 / m = 1 + (-2 / m) by ring, hX_pow, e2]
    ring
  rw [key]
  have hbound : Real.exp (-a) - Real.exp (-b) ≤ b - a := by
    have hdiff : Real.exp (-a) - Real.exp (-b)
               = Real.exp (-a) * (1 - Real.exp (-(b - a))) := by
      have e1 : Real.exp (-b) = Real.exp (-a) * Real.exp (a - b) := by
        rw [← Real.exp_add]; congr 1; ring
      have e2 : Real.exp (-(b - a)) = Real.exp (a - b) := by congr 1; ring
      rw [e1, e2]; ring
    rw [hdiff]
    have h1 : Real.exp (-a) ≤ 1 := by
      rw [Real.exp_le_one_iff]; linarith
    have hexp : Real.exp (-(b - a)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; linarith
    have h2 : 1 - Real.exp (-(b - a)) ≤ b - a := by
      have h := Real.add_one_le_exp (-(b - a))
      linarith
    calc Real.exp (-a) * (1 - Real.exp (-(b - a)))
        ≤ 1 * (1 - Real.exp (-(b - a))) := by
          apply mul_le_mul_of_nonneg_right h1
          linarith
      _ = 1 - Real.exp (-(b - a)) := by ring
      _ ≤ b - a := h2
  calc X * (Real.exp (-a) - Real.exp (-b))
      ≤ X * (b - a) := by
        apply mul_le_mul_of_nonneg_left hbound (by linarith)
    _ = X * (3 * Real.log X / (2 * m)) := by rw [hba]
    _ = (3 / 2) * X * Real.log X / m := by field_simp

noncomputable def nLow (m : ℕ) (X : ℝ) : ℝ := X ^ (1 - 2 / (m : ℝ))
noncomputable def nHigh (m : ℕ) (X : ℝ) : ℝ := X ^ (1 - 1 / (2 * (m : ℝ)))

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

#print axioms ASK_bridge_weak
