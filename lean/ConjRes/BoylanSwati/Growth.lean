import ConjRes.BoylanSwati.Digits

/-!
# Part (3) of Boylan-Swati Conjecture 1.7, assuming Table II (written proof, Sec. 6)

With `ρ = (3 + √17)/2` (the larger root of `x² = 3x + 2`) and `α = log₅ ρ`:
* `c_le_rho_pow`: `cᵢ ≤ ρⁱ`; `rho_pow_le_c`: `ρ^{i-1} ≤ cᵢ` (`i ≥ 1`);
* `W_le`: `W(n) ≤ 9 + 6 n^α` for every `n` (unconditional: `W` is an explicit digit function);
* `part3`: under `TableII D`, `S'(k) ≤ 15 k^α` for `k ≥ 1`, `5 ∤ k`;
* `part3_sharp`: the exponent cannot be lowered, `(5^t+1)^α ≤ 2ρ S'(5^t+1)`.
-/

namespace ConjRes.BoylanSwati

/-- `ρ = (3 + √17)/2`. -/
noncomputable def rho : ℝ := (3 + Real.sqrt 17) / 2

theorem alpha_eq : alpha = Real.logb 5 rho := rfl

theorem rho_sq : rho ^ 2 = 3 * rho + 2 := by
  unfold rho
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 17 by norm_num)
  nlinarith [h]

theorem three_le_sqrt17 : 3 ≤ Real.sqrt 17 := by
  rw [show (3 : ℝ) = Real.sqrt 9 by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt (by norm_num)

theorem sqrt17_le_seven : Real.sqrt 17 ≤ 7 := by
  rw [show (7 : ℝ) = Real.sqrt 49 by
    rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt (by norm_num)

theorem three_le_rho : 3 ≤ rho := by
  unfold rho; linarith [three_le_sqrt17]

theorem rho_le_five : rho ≤ 5 := by
  unfold rho; linarith [sqrt17_le_seven]

theorem rho_pos : 0 < rho := by linarith [three_le_rho]

theorem c_le_rho_pow : ∀ i, (c i : ℝ) ≤ rho ^ i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases i with _ | _ | i
    · simp [c]
    · simp only [c]; push_cast; linarith [three_le_rho]
    · have h1 := ih (i + 1) (by omega)
      have h0 := ih i (by omega)
      rw [c_add_two]
      push_cast
      have hρ : rho ^ (i + 2) = 3 * rho ^ (i + 1) + 2 * rho ^ i := by
        have := rho_sq
        calc rho ^ (i + 2) = rho ^ i * rho ^ 2 := by ring
          _ = rho ^ i * (3 * rho + 2) := by rw [this]
          _ = _ := by ring
      rw [hρ]
      linarith

theorem rho_pow_le_c : ∀ i, 1 ≤ i → rho ^ (i - 1) ≤ (c i : ℝ) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    rcases i with _ | _ | _ | i
    · omega
    · simp [c]
    · simp only [c]; norm_num; linarith [rho_le_five]
    · have h1 := ih (i + 2) (by omega) (by omega)
      have h0 := ih (i + 1) (by omega) (by omega)
      rw [show i + 2 - 1 = i + 1 by omega] at h1
      rw [show i + 1 - 1 = i by omega] at h0
      show rho ^ (i + 2) ≤ (c ((i + 1) + 2) : ℝ)
      rw [c_add_two]
      push_cast
      have hρ : rho ^ (i + 2) = 3 * rho ^ (i + 1) + 2 * rho ^ i := by
        have := rho_sq
        calc rho ^ (i + 2) = rho ^ i * rho ^ 2 := by ring
          _ = rho ^ i * (3 * rho + 2) := by rw [this]
          _ = _ := by ring
      rw [hρ]
      show 3 * rho ^ (i + 1) + 2 * rho ^ i ≤ 3 * (c (i + 2) : ℝ) + 2 * (c (i + 1) : ℝ)
      linarith

theorem five_rpow_alpha : (5 : ℝ) ^ alpha = rho :=
  Real.rpow_logb (by norm_num) (by norm_num) rho_pos

theorem alpha_nonneg : 0 ≤ alpha := by
  rw [alpha_eq]
  exact Real.logb_nonneg (by norm_num) (by linarith [three_le_rho])

theorem alpha_le_one : alpha ≤ 1 := by
  rw [alpha_eq, Real.logb_le_iff_le_rpow (by norm_num) rho_pos, Real.rpow_one]
  exact rho_le_five

/-- `ρ · x^α = (5x)^α`. -/
theorem rho_mul_rpow (x : ℝ) (hx : 0 ≤ x) : rho * x ^ alpha = (5 * x) ^ alpha := by
  rw [Real.mul_rpow (by norm_num) hx, five_rpow_alpha]

/-- The key estimate: `G_i(M) + 2ρⁱ ≤ 6ρⁱ M^α` for `M ≥ 1`. -/
theorem G_bound : ∀ M : ℕ, 1 ≤ M → ∀ i : ℕ,
    (G i M : ℝ) + 2 * rho ^ i ≤ 6 * rho ^ i * (M : ℝ) ^ alpha := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    intro hM i
    have hρi : 0 < rho ^ i := pow_pos rho_pos i
    have hd : ((M % 5 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (by omega : M % 5 ≤ 4)
    have hc : (c i : ℝ) ≤ rho ^ i := c_le_rho_pow i
    have hc0 : (0 : ℝ) ≤ c i := Nat.cast_nonneg _
    have h1 : ((M % 5 : ℕ) : ℝ) * c i ≤ 4 * rho ^ i := by
      calc ((M % 5 : ℕ) : ℝ) * c i ≤ 4 * (c i : ℝ) := by
            exact mul_le_mul_of_nonneg_right hd hc0
        _ ≤ 4 * rho ^ i := by linarith
    have hGM : (G i M : ℝ) = ((M % 5 : ℕ) : ℝ) * c i + (G (i + 1) (M / 5) : ℝ) := by
      rw [G_eq]
      simp only [show M ≠ 0 by omega, ↓reduceIte]
      push_cast
      ring
    have hMα : 1 ≤ (M : ℝ) ^ alpha :=
      Real.one_le_rpow (by exact_mod_cast hM) alpha_nonneg
    rw [hGM]
    rcases Nat.eq_zero_or_pos (M / 5) with hq | hq
    · rw [hq, G_zero]
      push_cast
      have : 6 * rho ^ i * 1 ≤ 6 * rho ^ i * (M : ℝ) ^ alpha :=
        mul_le_mul_of_nonneg_left hMα (by positivity)
      linarith
    · have ih' := ih (M / 5) (Nat.div_lt_self (by omega) (by norm_num)) hq (i + 1)
      have hq5 : (5 : ℝ) * ((M / 5 : ℕ) : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast (by omega : 5 * (M / 5) ≤ M)
      have key : rho * ((M / 5 : ℕ) : ℝ) ^ alpha ≤ (M : ℝ) ^ alpha := by
        rw [rho_mul_rpow _ (Nat.cast_nonneg _)]
        exact Real.rpow_le_rpow (by positivity) hq5 alpha_nonneg
      have key2 : 6 * rho ^ i * (rho * ((M / 5 : ℕ) : ℝ) ^ alpha) ≤
          6 * rho ^ i * (M : ℝ) ^ alpha :=
        mul_le_mul_of_nonneg_left key (by positivity)
      have h3 : 0 ≤ rho ^ i * (rho - 3) :=
        mul_nonneg hρi.le (by linarith [three_le_rho])
      rw [pow_succ] at ih'
      nlinarith [ih', key2, h3, h1]

/-- **`W(n) ≤ 9 + 6 n^α`** for every `n` (an unconditional statement about the digit weight). -/
theorem W_le (n : ℕ) : (W n : ℝ) ≤ 9 + 6 * (n : ℝ) ^ alpha := by
  unfold W
  push_cast
  have hB : (B (n % 25) : ℝ) ≤ 9 := by exact_mod_cast B_le _
  have hn0 : 0 ≤ (n : ℝ) ^ alpha := Real.rpow_nonneg (Nat.cast_nonneg _) _
  rcases Nat.eq_zero_or_pos (n / 25) with hq | hq
  · rw [hq, G_zero]
    push_cast
    linarith
  · have hG := G_bound (n / 25) hq 2
    have h25 : (25 : ℝ) * ((n / 25 : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by omega : 25 * (n / 25) ≤ n)
    have key : rho ^ 2 * ((n / 25 : ℕ) : ℝ) ^ alpha ≤ (n : ℝ) ^ alpha := by
      have e : rho ^ 2 * ((n / 25 : ℕ) : ℝ) ^ alpha =
          (5 * (5 * ((n / 25 : ℕ) : ℝ))) ^ alpha := by
        rw [← rho_mul_rpow _ (by positivity), ← rho_mul_rpow _ (Nat.cast_nonneg _)]
        ring
      rw [e]
      exact Real.rpow_le_rpow (by positivity) (by linarith) alpha_nonneg
    have hρ2 : 0 < rho ^ 2 := pow_pos rho_pos 2
    nlinarith [hG, key, hρ2]

/-- **Part (3) of Boylan-Swati Conjecture 1.7, given Table II**, with explicit constants:
`S'(k) ≤ 9 + 6 k^α ≤ 15 k^α` for every `k ≥ 1` with `5 ∤ k`, `α = log₅((3 + √17)/2)`. -/
theorem part3 {D : ℕ → WithBot ℕ} (hD : TableII D) (k : ℕ) (hk : 1 ≤ k) (h5 : ¬ 5 ∣ k) :
    (Sprime D k : ℝ) ≤ 9 + 6 * (k : ℝ) ^ alpha ∧ (Sprime D k : ℝ) ≤ 15 * (k : ℝ) ^ alpha := by
  rw [Sprime_eq_W hD k hk h5]
  have h1 := W_le k
  have hk1 : 1 ≤ (k : ℝ) ^ alpha := Real.one_le_rpow (by exact_mod_cast hk) alpha_nonneg
  exact ⟨h1, by linarith⟩

/-- Part (3) in the form `S'(k) = O(k^α)` on
`5 ∤ k`, with `α` written out as `log₅((3 + √17)/2)`. -/
theorem part3_alt {D : ℕ → WithBot ℕ} (hD : TableII D) :
    ∃ A : ℝ, ∀ k : ℕ, 1 ≤ k → ¬ 5 ∣ k →
      (Sprime D k : ℝ) ≤ A * (k : ℝ) ^ Real.logb 5 ((3 + Real.sqrt 17) / 2) :=
  ⟨15, fun k hk h5 => (part3 hD k hk h5).2⟩

/-- The exponent `α` in part (3) is optimal: `(5^t + 1)^α ≤ 2ρ · S'(5^t + 1)` for all `t`. -/
theorem part3_sharp {D : ℕ → WithBot ℕ} (hD : TableII D) (t : ℕ) :
    ((5 ^ t + 1 : ℕ) : ℝ) ^ alpha ≤ 2 * rho * (Sprime D (5 ^ t + 1) : ℝ) := by
  rw [Sprime_pow_add_one hD]
  push_cast
  -- `(5^t + 1)^α ≤ (2·5^t)^α = 2^α ρ^t ≤ 2ρ^t`
  have h1 : ((5 : ℝ) ^ t + 1) ^ alpha ≤ (2 * (5 : ℝ) ^ t) ^ alpha := by
    apply Real.rpow_le_rpow (by positivity) _ alpha_nonneg
    have : (1 : ℝ) ≤ 5 ^ t := one_le_pow₀ (by norm_num)
    linarith
  have h2 : (2 * (5 : ℝ) ^ t) ^ alpha = 2 ^ alpha * rho ^ t := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_pow_comm (by norm_num),
      five_rpow_alpha]
  have h3 : (2 : ℝ) ^ alpha ≤ 2 := by
    calc (2 : ℝ) ^ alpha ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) alpha_le_one
      _ = 2 := Real.rpow_one 2
  have h4 : rho ^ t ≤ rho * ((c t : ℝ) + 1) := by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp [c]; linarith [three_le_rho]
    · have := rho_pow_le_c t ht
      have e : rho ^ t = rho * rho ^ (t - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [e]
      have := rho_pos
      nlinarith
  have hρt : 0 ≤ rho ^ t := (pow_pos rho_pos t).le
  have h2a : (0 : ℝ) ≤ 2 ^ alpha := by positivity
  calc ((5 : ℝ) ^ t + 1) ^ alpha ≤ 2 ^ alpha * rho ^ t := h2 ▸ h1
    _ ≤ 2 * rho ^ t := mul_le_mul_of_nonneg_right h3 hρt
    _ ≤ 2 * (rho * ((c t : ℝ) + 1)) := by linarith
    _ = 2 * rho * ((c t : ℝ) + 1) := by ring

end ConjRes.BoylanSwati
