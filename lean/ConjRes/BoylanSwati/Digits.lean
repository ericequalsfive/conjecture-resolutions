import ConjRes.BoylanSwati.Weight

/-!
# Part (2) of Boylan-Swati Conjecture 1.7, assuming Table II (written proof, Sec. 5)

Main results (all under the hypothesis `TableII D`, for an arbitrary `D : ℕ → WithBot ℕ`):
* `step_spec`: for `5 ∤ n`, either `D'(n) = -∞` and `W n = 1`, or `D'(n) = m` with `5 ∤ m`,
  `1 ≤ m < n` and `W n = W m + 1` (Lemma 5.1 of the written proof);
* `Sprime_eq_W`: `S'(n) = W(n)` for `5 ∤ n`;
* `Sprime_pow_add_one`: `S'(5^t + 1) = c_t + 1`;
* `part2`: the recurrence for `c_t := S'(5^t+1) - 1` and the base-5 digit formula.
-/

namespace ConjRes.BoylanSwati

/-! ### The step `x ↦ x - [5 ∣ x]` -/

/-- `x - 1` if `5 ∣ x`, else `x`. -/
def step1 (x : ℕ) : ℕ := if 5 ∣ x then x - 1 else x

theorem step1_add (a y : ℕ) (hy : 1 ≤ y) : step1 (5 * a + y) = 5 * a + step1 y := by
  unfold step1
  split_ifs <;> omega

theorem Dprime_coe_eq (D : ℕ → WithBot ℕ) (k : ℕ) :
    Dprime D (k : WithBot ℕ) =
      (match D k with
      | ⊥ => ⊥
      | (d : ℕ) => if 5 ∣ d then ((d - 1 : ℕ) : WithBot ℕ) else (d : WithBot ℕ)) := rfl

theorem Dprime_of_bot {D : ℕ → WithBot ℕ} {k : ℕ} (h : D k = ⊥) :
    Dprime D (k : WithBot ℕ) = ⊥ := by
  rw [Dprime_coe_eq, h]

theorem Dprime_of_coe {D : ℕ → WithBot ℕ} {k d : ℕ} (h : D k = (d : WithBot ℕ)) :
    Dprime D (k : WithBot ℕ) = (step1 d : WithBot ℕ) := by
  rw [Dprime_coe_eq, h]
  show (if 5 ∣ d then ((d - 1 : ℕ) : WithBot ℕ) else (d : WithBot ℕ)) = _
  unfold step1
  split_ifs <;> rfl

/-! ### Evaluating Table II -/

/-- The Table II decrement on the residues `s = n mod 25` with `s ≢ 0 (mod 5)`, `s ∉ {1, 2}`. -/
def delta (s : ℕ) : ℕ := if s = 13 then 3 else if s = 14 then 4 else 2

/-- The Table II decrement `e(t) = (5^t + 1)/3` (`t` odd), `(5^t + 5)/3` (`t` even). -/
def eT (t : ℕ) : ℕ := if t % 2 = 1 then (5 ^ t + 1) / 3 else (5 ^ t + 5) / 3


theorem tableII_one_two (n : ℕ) (h : n = 1 ∨ n = 2) : tableII n = ⊥ := by
  unfold tableII
  simp only [h, ↓reduceIte]

theorem tableII_small (n : ℕ) (hn : 3 ≤ n) (h1 : n % 25 ≠ 1)
    (h2 : n % 25 ≠ 2) : tableII n = ((n - delta (n % 25) : ℕ) : WithBot ℕ) := by
  unfold tableII
  have hn12 : ¬ (n = 1 ∨ n = 2) := by omega
  simp only [hn12, ↓reduceIte]
  by_cases h12 : n % 5 = 1 ∨ n % 5 = 2
  · simp only [h12, ↓reduceIte]
    have hv : padicValNat 5 (n - n % 5) = 1 := by
      have e : n - n % 5 = 5 * (n / 5) := by omega
      have hq : n / 5 ≠ 0 := by omega
      have hnd : ¬ 5 ∣ n / 5 := by omega
      rw [e, padicValNat.mul (by norm_num) hq, padicValNat_self,
        padicValNat.eq_zero_of_not_dvd hnd]
    have hd : delta (n % 25) = 2 := by
      unfold delta
      have : n % 25 ≠ 13 := by omega
      have : n % 25 ≠ 14 := by omega
      simp [*]
    simp only [hv, hd]
    norm_num
  · simp only [h12, ↓reduceIte]
    unfold delta
    split_ifs <;> rfl

theorem tableII_big (n : ℕ) (hn : 3 ≤ n) (hj : n % 25 = 1 ∨ n % 25 = 2) :
    tableII n = ((n - eT (padicValNat 5 (n - n % 5)) : ℕ) : WithBot ℕ) := by
  unfold tableII
  have hn12 : ¬ (n = 1 ∨ n = 2) := by omega
  have h12 : n % 5 = 1 ∨ n % 5 = 2 := by omega
  simp only [hn12, h12, ↓reduceIte]
  unfold eT
  split_ifs <;> rfl

/-! ### The low block `R_{t,j}` (written proof, proof of Lemma 5.1) -/

/-- `R_{t,j}`: for `5 ∤ m`, `t ≥ 2`, `j ∈ {1, 2}`: `D'(5^t m + j) = 5^t (m - 1) + R_{t,j}` (written proof, Lemma 5.1). -/
def Rt (t j : ℕ) : ℕ := step1 (5 ^ t + j - eT t)

theorem eT_add_two (t : ℕ) : eT (t + 2) = eT t + 8 * 5 ^ t := by
  unfold eT
  have hp : 5 ^ (t + 2) = 25 * 5 ^ t := by rw [pow_add]; ring
  have hm : (t + 2) % 2 = t % 2 := by omega
  rw [hp, hm]
  generalize 5 ^ t = x
  split_ifs <;> omega

theorem eT_le (t : ℕ) (ht : 1 ≤ t) : eT t ≤ 5 ^ t := by
  have h5 : 5 ≤ 5 ^ t := by
    calc 5 = 5 ^ 1 := by norm_num
      _ ≤ 5 ^ t := Nat.pow_le_pow_right (by norm_num) ht
  unfold eT
  generalize 5 ^ t = x at h5 ⊢
  split_ifs <;> omega

theorem Rt_add_two (t j : ℕ) (ht : 1 ≤ t) (hj : 1 ≤ j) : Rt (t + 2) j = 16 * 5 ^ t + Rt t j := by
  unfold Rt
  have hle := eT_le t ht
  have hp : 5 ^ (t + 2) = 25 * 5 ^ t := by rw [pow_add]; ring
  have e : 5 ^ (t + 2) + j - eT (t + 2) = 5 * (16 * 5 ^ (t - 1)) + (5 ^ t + j - eT t) := by
    rw [eT_add_two, hp]
    have : 5 ^ t = 5 * 5 ^ (t - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [this] at hle ⊢
    generalize 5 ^ (t - 1) = x at hle ⊢
    omega
  rw [e, step1_add _ _ (by omega)]
  have : 5 ^ t = 5 * 5 ^ (t - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [this]
  ring

theorem G_one (i : ℕ) : G i 1 = c i := by
  have := G_digit i 1 0 (by norm_num)
  simpa using this

theorem G_sixteen (i : ℕ) : G i 16 = c i + 3 * c (i + 1) := by
  have h1 := G_digit i 1 3 (by norm_num)
  have h2 := G_digit (i + 1) 3 0 (by norm_num)
  norm_num at h1 h2
  rw [h1, h2]

theorem Rt_spec (t j : ℕ) (ht : 2 ≤ t) (hj : j = 1 ∨ j = 2) :
    1 ≤ Rt t j ∧ Rt t j < 5 ^ t ∧ ¬ 5 ∣ Rt t j ∧ W (Rt t j) = c t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases (show t = 2 ∨ t = 3 ∨ 4 ≤ t by omega) with rfl | rfl | h4
    · -- `R_{2,j} = 16, 17`
      have e2 : eT 2 = 10 := by decide
      have hW : ∀ r, r < 25 → W r = B r := W_lt_25
      rcases hj with rfl | rfl
      · have hr : Rt 2 1 = 16 := by unfold Rt; rw [e2]; decide
        rw [hr, hW 16 (by norm_num)]; decide
      · have hr : Rt 2 2 = 17 := by unfold Rt; rw [e2]; decide
        rw [hr, hW 17 (by norm_num)]; decide
    · -- `R_{3,j} = 84 = 3·25 + 9`
      have e3 : eT 3 = 42 := by decide
      have hr : Rt 3 j = 84 := by
        unfold Rt; rw [e3]; rcases hj with rfl | rfl <;> decide
      rw [hr]
      refine ⟨by norm_num, by norm_num, by decide, ?_⟩
      have hs := W_split 2 3 9 le_rfl (by norm_num)
      norm_num at hs
      rw [hs, W_lt_25 9 (by norm_num)]
      have h3 := G_digit 2 3 0 (by norm_num)
      norm_num at h3
      rw [h3]
      decide
    · obtain ⟨s, rfl⟩ : ∃ s, t = s + 2 := ⟨t - 2, by omega⟩
      have hs2 : 2 ≤ s := by omega
      obtain ⟨h1, h2, h3, h4⟩ := ih s (by omega) hs2
      have hj1 : 1 ≤ j := by omega
      rw [Rt_add_two s j (by omega) hj1]
      have hp : 5 ^ (s + 2) = 25 * 5 ^ s := by rw [pow_add]; ring
      refine ⟨by omega, ?_, ?_, ?_⟩
      · rw [hp]; omega
      · have h5 : 5 ∣ 16 * 5 ^ s := by
          refine Dvd.dvd.mul_left ?_ 16
          exact dvd_pow_self 5 (by omega)
        intro hd
        exact h3 ((Nat.dvd_add_right h5).mp hd)
      · have := W_split s 16 (Rt s j) hs2 h2
        rw [mul_comm] at this
        rw [this, h4, G_sixteen, c_add_two]
        ring

/-! ### The one-step lemma (Lemma 5.1) -/

/-- The finite check on the two-digit block. -/
def sm (s : ℕ) : ℕ := step1 (s - delta s)

theorem small_check : ∀ s < 25, s % 5 ≠ 0 → s ≠ 1 → s ≠ 2 →
    delta s + 1 ≤ s ∧ 1 ≤ sm s ∧ sm s % 5 ≠ 0 ∧ sm s < s ∧ B s = B (sm s) + 1 := by
  intro s hs
  interval_cases s <;> decide

/-- **Lemma 5.1** of the written proof: under Table II, one application of `D'` to `n` (`5 ∤ n`) either
reaches `-∞` (and then `W n = 1`) or reaches some `m < n`, `5 ∤ m`, with `W n = W m + 1`. -/
theorem step_spec {D : ℕ → WithBot ℕ} (hD : TableII D) (n : ℕ) (hn : 1 ≤ n) (h5 : ¬ 5 ∣ n) :
    (Dprime D (n : WithBot ℕ) = ⊥ ∧ W n = 1) ∨
    ∃ m : ℕ, Dprime D (n : WithBot ℕ) = (m : WithBot ℕ) ∧ 1 ≤ m ∧ ¬ 5 ∣ m ∧ m < n ∧
      W n = W m + 1 := by
  have hDn := hD n hn h5
  by_cases h12 : n = 1 ∨ n = 2
  · -- terminal values
    left
    refine ⟨Dprime_of_bot (hDn.trans (tableII_one_two n h12)), ?_⟩
    rcases h12 with rfl | rfl <;> rw [W_lt_25 _ (by norm_num)] <;> decide
  right
  have hn3 : 3 ≤ n := by omega
  by_cases hj : n % 25 = 1 ∨ n % 25 = 2
  · -- `n = 5^t m' + j`, `t ≥ 2`
    set j := n % 5 with hjdef
    have hjj : n % 25 = j := by omega
    set N := n - j with hNdef
    have hN0 : N ≠ 0 := by omega
    set t := padicValNat 5 N with htdef
    have hdvd : 5 ^ t ∣ N := pow_padicValNat_dvd
    have hndvd : ¬ 5 ^ (t + 1) ∣ N := pow_succ_padicValNat_not_dvd hN0
    have ht2 : 2 ≤ t := by
      rw [htdef, ← padicValNat_dvd_iff_le hN0]
      norm_num
      omega
    obtain ⟨m', hm'⟩ := hdvd
    have hm'5 : ¬ 5 ∣ m' := by
      rintro ⟨q, rfl⟩
      apply hndvd
      exact ⟨q, by rw [hm', pow_succ]; ring⟩
    have hm'0 : m' ≠ 0 := by
      rintro rfl
      simp at hm'
      omega
    obtain ⟨m, rfl⟩ : ∃ m, m' = m + 1 := ⟨m' - 1, by omega⟩
    have hDv : D n = ((n - eT t : ℕ) : WithBot ℕ) := by
      rw [hDn, tableII_big n hn3 hj]
    have hle := eT_le t (by omega)
    have hpt : 5 ^ t = 5 * 5 ^ (t - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hnexp : n = 5 ^ t * m + 5 ^ t + j := by
      have : n = N + j := by omega
      rw [this, hm']; ring
    have ey : n - eT t = 5 * (5 ^ (t - 1) * m) + (5 ^ t + j - eT t) := by
      rw [hnexp]
      have : 5 ^ t * m = 5 * (5 ^ (t - 1) * m) := by rw [hpt]; ring
      rw [this]
      generalize 5 * (5 ^ (t - 1) * m) = x
      omega
    have hj12 : j = 1 ∨ j = 2 := by omega
    have hstep : step1 (n - eT t) = 5 ^ t * m + Rt t j := by
      rw [ey, step1_add _ _ (by omega), hpt]
      unfold Rt
      rw [hpt]
      ring
    obtain ⟨hR1, hR2, hR3, hR4⟩ := Rt_spec t j ht2 hj12
    refine ⟨5 ^ t * m + Rt t j, ?_, by omega, ?_, ?_, ?_⟩
    · rw [Dprime_of_coe hDv, hstep]
    · intro hd
      have h5t : 5 ∣ 5 ^ t * m := Dvd.dvd.mul_right (dvd_pow_self 5 (by omega)) m
      exact hR3 ((Nat.dvd_add_right h5t).mp hd)
    · rw [hnexp]
      have : 5 ^ t * m + Rt t j < 5 ^ t * m + 5 ^ t := by omega
      omega
    · -- `W n = 1 + G_t(m+1)` and `W m = c_t + G_t(m)`
      have hjt : j < 5 ^ t := by omega
      have e1 : n = 5 ^ t * (m + 1) + j := by rw [hnexp]; ring
      rw [e1, W_split t (m + 1) j ht2 hjt, W_split t m (Rt t j) ht2 hR2, hR4,
        W_lt_25 j (by omega)]
      have hB : B j = 1 := by rcases hj12 with h | h <;> rw [h] <;> decide
      rw [hB]
      -- `G_t(m+1) = c_t + G_t(m)` since the last digit of `m + 1` is nonzero
      have hr : (m + 1) % 5 ≠ 0 := by omega
      have e2 : m + 1 = (m + 1) % 5 + 5 * ((m + 1) / 5) := by omega
      have e3 : m = ((m + 1) % 5 - 1) + 5 * ((m + 1) / 5) := by omega
      have hG1 := G_digit t ((m + 1) % 5) ((m + 1) / 5) (Nat.mod_lt _ (by norm_num))
      have hG2 := G_digit t ((m + 1) % 5 - 1) ((m + 1) / 5) (by omega)
      rw [← e2] at hG1
      rw [← e3] at hG2
      rw [hG1, hG2]
      obtain ⟨r, hr'⟩ : ∃ r, (m + 1) % 5 = r + 1 := ⟨(m + 1) % 5 - 1, by omega⟩
      rw [hr']
      simp only [Nat.add_sub_cancel]
      ring
  · -- `n mod 25 = s` with `s ∉ {1, 2}`: the step stays in the low block
    set s := n % 25 with hsdef
    have hs25 : s < 25 := Nat.mod_lt _ (by norm_num)
    have hs5 : s % 5 ≠ 0 := by omega
    obtain ⟨hc1, hc2, hc3, hc4, hc5⟩ :=
      small_check s hs25 hs5 (by omega) (by omega)
    have hDv : D n = ((n - delta s : ℕ) : WithBot ℕ) := by
      rw [hDn, tableII_small n hn3 (by omega) (by omega)]
    have ey : n - delta s = 5 * (5 * (n / 25)) + (s - delta s) := by omega
    have hstep : step1 (n - delta s) = 25 * (n / 25) + sm s := by
      rw [ey, step1_add _ _ (by omega)]
      unfold sm
      ring
    refine ⟨25 * (n / 25) + sm s, ?_, by omega, by omega, by omega, ?_⟩
    · rw [Dprime_of_coe hDv, hstep]
    · unfold W
      have h1 : (25 * (n / 25) + sm s) % 25 = sm s := by omega
      have h2 : (25 * (n / 25) + sm s) / 25 = n / 25 := by omega
      rw [h1, h2, hc5]
      ring

/-! ### `S' = W` -/

theorem iterate_hits {D : ℕ → WithBot ℕ} (hD : TableII D) :
    ∀ n : ℕ, 1 ≤ n → ¬ 5 ∣ n →
      (Dprime D)^[W n] (n : WithBot ℕ) = ⊥ ∧
      ∀ t < W n, (Dprime D)^[t] (n : WithBot ℕ) ≠ ⊥ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn h5
    rcases step_spec hD n hn h5 with ⟨hb, hW⟩ | ⟨m, hm, hm1, hm5, hmn, hW⟩
    · rw [hW]
      refine ⟨by simpa using hb, ?_⟩
      intro t ht
      have : t = 0 := by omega
      subst this
      simp
    · obtain ⟨ih1, ih2⟩ := ih m hmn hm1 hm5
      rw [hW]
      refine ⟨?_, ?_⟩
      · rw [Function.iterate_succ_apply, hm, ih1]
      · intro t ht
        rcases t with _ | t
        · simp
        · rw [Function.iterate_succ_apply, hm]
          exact ih2 t (by omega)

/-- **`S'(n) = W(n)`** for every `n ≥ 1` with `5 ∤ n`, under Table II (written proof, Lemma 5.1). -/
theorem Sprime_eq_W {D : ℕ → WithBot ℕ} (hD : TableII D) (n : ℕ) (hn : 1 ≤ n)
    (h5 : ¬ 5 ∣ n) : Sprime D n = W n := by
  obtain ⟨h1, h2⟩ := iterate_hits hD n hn h5
  have hW1 : 1 ≤ W n := by
    by_contra h
    have h0 : W n = 0 := by omega
    rw [h0] at h1
    simp at h1
  have hmem : W n ∈ {t : ℕ | 1 ≤ t ∧ (Dprime D)^[t] (n : WithBot ℕ) = ⊥} := ⟨hW1, h1⟩
  unfold Sprime
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨_, hmem⟩ ?_)
  intro t ht
  by_contra hlt
  exact h2 t (by omega) ht.2

/-- The iteration terminates: `S'(n) ≥ 1` and `D'^{(S'(n))}(n) = -∞`, and no earlier iterate is
`-∞` (so the `sInf` in the definition of `S'` is attained). -/
theorem Sprime_spec {D : ℕ → WithBot ℕ} (hD : TableII D) (n : ℕ) (hn : 1 ≤ n)
    (h5 : ¬ 5 ∣ n) :
    1 ≤ Sprime D n ∧ (Dprime D)^[Sprime D n] (n : WithBot ℕ) = ⊥ ∧
      ∀ t, 1 ≤ t → t < Sprime D n → (Dprime D)^[t] (n : WithBot ℕ) ≠ ⊥ := by
  rw [Sprime_eq_W hD n hn h5]
  obtain ⟨h1, h2⟩ := iterate_hits hD n hn h5
  refine ⟨?_, h1, fun t _ ht => h2 t ht⟩
  by_contra h
  have h0 : W n = 0 := by omega
  rw [h0] at h1
  simp at h1

/-! ### Part (2) -/

theorem W_pow_add_one (t : ℕ) : W (5 ^ t + 1) = c t + 1 := by
  rcases (show t = 0 ∨ t = 1 ∨ 2 ≤ t by omega) with rfl | rfl | ht
  · rw [W_lt_25 _ (by norm_num)]; decide
  · rw [W_lt_25 _ (by norm_num)]; decide
  · have := W_split t 1 1 ht (Nat.one_lt_pow (by omega) (by norm_num))
    rw [mul_one] at this
    rw [this, G_one, W_lt_25 1 (by norm_num)]
    have : B 1 = 1 := by decide
    rw [this]
    ring

theorem not_five_dvd_pow_add_one (t : ℕ) : ¬ 5 ∣ 5 ^ t + 1 := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · decide
  · have : 5 ∣ 5 ^ t := dvd_pow_self 5 (by omega)
    omega

/-- `S'(5^t + 1) = c_t + 1`. -/
theorem Sprime_pow_add_one {D : ℕ → WithBot ℕ} (hD : TableII D) (t : ℕ) :
    Sprime D (5 ^ t + 1) = c t + 1 := by
  rw [Sprime_eq_W hD _ (Nat.le_add_left 1 _) (not_five_dvd_pow_add_one t), W_pow_add_one]

/-- The paper's `c_t = S'(5^t+1) - 1` equals the recurrence sequence `c`. -/
theorem cS_eq_c {D : ℕ → WithBot ℕ} (hD : TableII D) (t : ℕ) : cS D t = c t := by
  unfold cS
  rw [Sprime_pow_add_one hD]
  omega

/-- `G` as a digit sum (base-5 digits via `Nat.digits`). -/
theorem G_eq_digits (M : ℕ) : ∀ i, G i M =
    ∑ j ∈ Finset.range (Nat.digits 5 M).length, (Nat.digits 5 M).getD j 0 * c (i + j) := by
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    intro i
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp
    · have hih := ih (M / 5) (Nat.div_lt_self hM (by norm_num)) (i + 1)
      rw [Nat.digits_def' (by norm_num) hM, List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero]
      rw [G_eq]
      simp only [hM.ne', ↓reduceIte]
      rw [hih, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 2
      ring

/-- The digit sum `Σ_{i ≥ 2} aᵢ cᵢ` of the conjecture equals `G 2 (k / 25)`. -/
theorem digitSum_eq (k : ℕ) :
    (∑ i ∈ Finset.range (Nat.digits 5 k).length,
      if 2 ≤ i then (Nat.digits 5 k).getD i 0 * c i else 0) = G 2 (k / 25) := by
  rcases Nat.lt_or_ge k 5 with hk | hk
  · have h25 : k / 25 = 0 := by omega
    rw [h25, G_zero]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp
    · rw [Nat.digits_def' (by norm_num) hk0, Nat.div_eq_of_lt hk, Nat.digits_zero]
      simp
  · have hk0 : 0 < k := by omega
    have hk5 : 0 < k / 5 := by omega
    rw [Nat.digits_def' (by norm_num) hk0, Nat.digits_def' (by norm_num) hk5,
      Nat.div_div_eq_div_mul]
    norm_num only [List.length_cons]
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    norm_num
    rw [G_eq_digits (k / 25) 2]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
    ring

/-- The low block `s = a₀ + 5a₁` of the base-5 digits `aᵢ` of `k` is `k mod 25`. -/
theorem digits_low_block (k : ℕ) :
    (Nat.digits 5 k).getD 0 0 + 5 * (Nat.digits 5 k).getD 1 0 = k % 25 := by
  rcases Nat.lt_or_ge k 5 with hk | hk
  · rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp
    · rw [Nat.digits_def' (by norm_num) hk0, Nat.div_eq_of_lt hk, Nat.digits_zero]
      simp only [List.getD_cons_zero, List.getD_cons_succ, List.getD_nil]
      omega
  · rw [Nat.digits_def' (by norm_num) (by omega : 0 < k),
      Nat.digits_def' (by norm_num) (by omega : 0 < k / 5)]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    omega

/-- **Part (2) of Boylan-Swati Conjecture 1.7, given Table II.** With `c_t := S'(5^t+1) - 1`
(`cS D t`): `c₀ = 0`, `c₁ = 2`, `cᵢ = 3cᵢ₋₁ + 2cᵢ₋₂` (`i ≥ 2`), and for every `k ≥ 1`, `5 ∤ k`,
writing `k = Σ aᵢ5ⁱ` (`aᵢ = (Nat.digits 5 k)[i]`) and `s = a₀ + 5a₁ = k mod 25`:
`S'(k) = S'(s) + Σ_{i ≥ 2} aᵢ cᵢ`. -/
theorem part2 {D : ℕ → WithBot ℕ} (hD : TableII D) :
    (cS D 0 = 0 ∧ cS D 1 = 2 ∧ ∀ i, 2 ≤ i → cS D i = 3 * cS D (i - 1) + 2 * cS D (i - 2)) ∧
    ∀ k : ℕ, 1 ≤ k → ¬ 5 ∣ k →
      Sprime D k = Sprime D (k % 25) +
        ∑ i ∈ Finset.range (Nat.digits 5 k).length,
          if 2 ≤ i then (Nat.digits 5 k).getD i 0 * cS D i else 0 := by
  refine ⟨⟨by rw [cS_eq_c hD]; rfl, by rw [cS_eq_c hD]; rfl, ?_⟩, ?_⟩
  · intro i hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
    simp only [cS_eq_c hD, Nat.add_sub_cancel, show j + 2 - 1 = j + 1 by omega]
    rfl
  · intro k hk h5
    have hs1 : 1 ≤ k % 25 := by omega
    have hs5 : ¬ 5 ∣ k % 25 := by omega
    simp only [cS_eq_c hD]
    rw [digitSum_eq, Sprime_eq_W hD k hk h5, Sprime_eq_W hD _ hs1 hs5,
      W_lt_25 _ (Nat.mod_lt _ (by norm_num))]
    rfl

/-- Part (2) in an alternative form (with `D` a parameter): `S'(5^t+1) = c_t + 1` and the
digit formula with the recurrence sequence `c`. -/
theorem part2_alt {D : ℕ → WithBot ℕ} (hD : TableII D) :
    (∀ t : ℕ, Sprime D (5 ^ t + 1) = c t + 1) ∧
    ∀ k : ℕ, 1 ≤ k → ¬ 5 ∣ k →
      Sprime D k = Sprime D (k % 25) +
        ∑ i ∈ Finset.range (Nat.digits 5 k).length, if 2 ≤ i then (Nat.digits 5 k).getD i 0 * c i
          else 0 := by
  refine ⟨Sprime_pow_add_one hD, fun k hk h5 => ?_⟩
  have := (part2 hD).2 k hk h5
  simpa only [cS_eq_c hD] using this

end ConjRes.BoylanSwati
