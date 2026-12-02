import ConjRes.BoylanSwati.Digits
import Mathlib.Data.Nat.Choose.Lucas

/-!
# Part (4): the digit inequalities (written proof, Sec. 7)

With `c = 0, 2, 6, 22, 78, …` (`c (i+2) = 3 c (i+1) + 2 c i`), `G i M = Σ_j d_j c_{i+j}`
(`d_j` the base-5 digits of `M`) and `W n = B (n mod 25) + G 2 (n / 25)` (all from
`ConjRes.BoylanSwati.Weight`):

* `G_add_le` (carry bound): `G_i(K + J) ≤ G_i(K) + G_i(J)` for `i ≥ 1` (a carry replaces
  `5 c_i` by `c_{i+1} ≤ 5 c_i`); hence `W_add_le`: `W(25K + m) ≤ G_2(K) + W(m)`;
* `G_lucas` (additivity under `⪯`): if `5 ∤ C(M, L)` (i.e. `L ⪯ M` digitwise, by Lucas) then
  `G_i(M - L) + G_i(L) = G_i(M)`;
* `lemma71` (digit inequality, Lemma 7.1): if `L ≥ 1`, `3J ≤ 2L + g`, `g ∈ [-3, 2]`, `i ≥ 2`, then
  `G_i(J) - G_i(L) ≤ F_i(g)`; for `g = -2` equality forces `L = 25^v`, `3J + 2 = 2L`
  (and for `g = -1`, `L = 5·25^v`, `3J + 1 = 2L`);
* `lemma72` (Lemma 7.2): for `1 ≤ s < 25`, `5 ∤ s`, `L ≥ 1`, `3m ≤ 3s + 50L`:
  `W(m) ≤ B(s) + G_2(L)`, with equality only if `s ∈ {2, 7}`, `L = 25^v`, `3m + 2 = 3s + 50L`;
* `W_le_W_five_mul` (Lemma 7.4): `W(n) ≤ W(5n)`.

The finitely many step inequalities of Lemma 7.1 are linear in `(A, C) = (c_i, c_{i-1})`; they are
proved for all `(A, C)` with `3C ≤ A ≤ 4C`, `C ≥ 1` (which holds for `i ≥ 2`) by case analysis.
-/

namespace ConjRes.BoylanSwati.Part4

open ConjRes.BoylanSwati

/-! ### The sequence `c` -/

theorem c_le_succ (i : ℕ) : c i ≤ c (i + 1) := by
  rcases i with _ | i
  · decide
  · rw [c_add_two]; omega

theorem c_mono {i j : ℕ} (h : i ≤ j) : c i ≤ c j := monotone_nat_of_le_succ c_le_succ h

theorem c_succ_le_five_mul (i : ℕ) (hi : 1 ≤ i) : c (i + 1) ≤ 5 * c i := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [c_add_two]
  have := c_le_succ j
  omega

theorem c_ratio (i : ℕ) (hi : 2 ≤ i) :
    3 * c (i - 1) ≤ c i ∧ c i ≤ 4 * c (i - 1) ∧ 2 ≤ c (i - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
  rw [show j + 2 - 1 = j + 1 by omega, c_add_two]
  have h1 : 2 * c j ≤ c (j + 1) := by
    rcases j with _ | j
    · decide
    · rw [c_add_two]; omega
  have h2 : c 1 ≤ c (j + 1) := c_mono (by omega)
  have hc1 : c 1 = 2 := rfl
  omega

theorem c_succ_eq (i : ℕ) (hi : 1 ≤ i) : c (i + 1) = 3 * c i + 2 * c (i - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [show j + 1 - 1 = j by omega]
  exact c_add_two j

/-! ### Elementary properties of `G` -/

theorem G_decomp (i N : ℕ) : G i N = (N % 5) * c i + G (i + 1) (N / 5) := by
  have := G_digit i (N % 5) (N / 5) (Nat.mod_lt _ (by norm_num))
  rwa [Nat.mod_add_div] at this

theorem G_mono_index : ∀ N i, G i N ≤ G (i + 1) N := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro i
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · rw [G_decomp i N, G_decomp (i + 1) N]
      have h1 := ih (N / 5) (Nat.div_lt_self hN (by norm_num)) (i + 1)
      have h2 := Nat.mul_le_mul_left (N % 5) (c_le_succ i)
      omega

/-- **Carry bound**: `G_i(K + J) ≤ G_i(K) + G_i(J)` for `i ≥ 1`. -/
theorem G_add_le_aux : ∀ n K J i, K + J = n → 1 ≤ i → G i (K + J) ≤ G i K + G i J := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro K J i hn hi
    rcases Nat.eq_zero_or_pos (K + J) with h0 | hpos
    · have hK : K = 0 := by omega
      have hJ : J = 0 := by omega
      subst hK hJ
      simp
    obtain ⟨a, K', ha, rfl⟩ : ∃ a K', a < 5 ∧ K = a + 5 * K' :=
      ⟨K % 5, K / 5, Nat.mod_lt _ (by norm_num), (Nat.mod_add_div K 5).symm⟩
    obtain ⟨b, J', hb, rfl⟩ : ∃ b J', b < 5 ∧ J = b + 5 * J' :=
      ⟨J % 5, J / 5, Nat.mod_lt _ (by norm_num), (Nat.mod_add_div J 5).symm⟩
    rw [G_digit i a K' ha, G_digit i b J' hb]
    have h2 := ih (K' + J') (by omega) K' J' (i + 1) rfl (by omega)
    by_cases hab : a + b < 5
    · have e : a + 5 * K' + (b + 5 * J') = (a + b) + 5 * (K' + J') := by ring
      rw [e, G_digit i (a + b) (K' + J') hab, Nat.add_mul]
      omega
    · have e : a + 5 * K' + (b + 5 * J') = (a + b - 5) + 5 * (K' + J' + 1) := by omega
      rw [e, G_digit i (a + b - 5) (K' + J' + 1) (by omega)]
      have h1 := ih (K' + J' + 1) (by omega) (K' + J') 1 (i + 1) rfl (by omega)
      rw [G_one] at h1
      have h3 := c_succ_le_five_mul i hi
      have e3 : (a + b - 5) * c i + 5 * c i = a * c i + b * c i := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega), Nat.add_mul]
      omega

theorem G_add_le (K J i : ℕ) (hi : 1 ≤ i) : G i (K + J) ≤ G i K + G i J :=
  G_add_le_aux _ K J i rfl hi

/-- `W(25K + m) ≤ G_2(K) + W(m)`. -/
theorem W_add_le (K m : ℕ) : W (25 * K + m) ≤ G 2 K + W m := by
  unfold W
  have h1 : (25 * K + m) % 25 = m % 25 := by omega
  have h2 : (25 * K + m) / 25 = K + m / 25 := by omega
  rw [h1, h2]
  have := G_add_le K (m / 25) 2 (by norm_num)
  omega

/-- **Additivity under `L ⪯ M`** (Lucas): if `5 ∤ C(M, L)` then `G_i(M - L) + G_i(L) = G_i(M)`. -/
theorem G_lucas : ∀ M L i, L ≤ M → ¬ 5 ∣ M.choose L → G i (M - L) + G i L = G i M := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    intro L i hLM hc
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · have : L = 0 := by omega
      subst this
      simp
    have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 5) (n := M) (k := L)
    have h1 : ¬ 5 ∣ (M % 5).choose (L % 5) * (M / 5).choose (L / 5) := by
      intro hd
      apply hc
      exact (Nat.modEq_zero_iff_dvd.mp (hluc.trans (Nat.modEq_zero_iff_dvd.mpr hd)))
    have h1a : ¬ 5 ∣ (M % 5).choose (L % 5) := fun hd => h1 (Dvd.dvd.mul_right hd _)
    have h1b : ¬ 5 ∣ (M / 5).choose (L / 5) := fun hd => h1 (Dvd.dvd.mul_left hd _)
    have hle1 : L % 5 ≤ M % 5 := by
      by_contra hlt
      rw [Nat.choose_eq_zero_of_lt (by omega)] at h1a
      exact h1a (dvd_zero 5)
    have hle2 : L / 5 ≤ M / 5 := by
      by_contra hlt
      rw [Nat.choose_eq_zero_of_lt (by omega)] at h1b
      exact h1b (dvd_zero 5)
    have IH := ih (M / 5) (Nat.div_lt_self hM (by norm_num)) (L / 5) (i + 1) hle2 h1b
    have e1 : (M - L) % 5 = M % 5 - L % 5 := by omega
    have e2 : (M - L) / 5 = M / 5 - L / 5 := by omega
    rw [G_decomp i (M - L), G_decomp i L, G_decomp i M, e1, e2]
    have e3 : (M % 5 - L % 5) * c i + L % 5 * c i = M % 5 * c i := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hle1]
    omega

/-! ### Lemma 7.4 -/

theorem chk74 : ∀ a < 5, ∀ b < 5, B (5 * b + a) ≤ B (5 * a) + 6 * b := by decide

/-- **Lemma 7.4**: `W(n) ≤ W(5n)`. -/
theorem W_le_W_five_mul (n : ℕ) : W n ≤ W (5 * n) := by
  unfold W
  have e1 : n % 25 = 5 * (n / 5 % 5) + n % 5 := by omega
  have e2 : 5 * n % 25 = 5 * (n % 5) := by omega
  have e3 : 5 * n / 25 = n / 5 % 5 + 5 * (n / 25) := by omega
  rw [e1, e2, e3, G_digit 2 _ _ (Nat.mod_lt _ (by norm_num))]
  have h1 := chk74 (n % 5) (Nat.mod_lt _ (by norm_num)) (n / 5 % 5) (Nat.mod_lt _ (by norm_num))
  have h2 := G_mono_index (n / 25) 2
  have hc2 : c 2 = 6 := rfl
  rw [hc2]
  omega

theorem chkB_pos : ∀ s < 25, s % 5 ≠ 0 → 1 ≤ B s := by decide

theorem W_pos (n : ℕ) (h5 : ¬ 5 ∣ n) : 1 ≤ W n := by
  unfold W
  have := chkB_pos (n % 25) (Nat.mod_lt _ (by norm_num)) (by omega)
  omega

/-! ### Lemma 7.1 -/

/-- `F_i(g)` of the written proof, for `g = -3, …, 2`, in terms of `A = c_i`, `C = c_{i-1}`:
`(-A-2C, -A, -2C, -2C, 0, A-2C)`. -/
def Fv (g A C : ℤ) : ℤ :=
  if g ≤ -3 then -A - 2 * C else if g = -2 then -A else if g ≤ 0 then -2 * C
  else if g = 1 then 0 else A - 2 * C

/-- The continuing steps of Lemma 7.1 (all `g ∈ [-3,2]`, digits `d, e`), with the equality steps
from `g = -2` and `g = -1`. Here `F_{i+1}` uses `(c_{i+1}, c_i) = (3A + 2C, A)`. -/
theorem step_ineq (g d e A C : ℤ) (hg1 : -3 ≤ g) (hg2 : g ≤ 2) (hd0 : 0 ≤ d) (hd : d ≤ 4)
    (he0 : 0 ≤ e) (he : e ≤ 4) (hAC1 : 3 * C ≤ A) (hAC2 : A ≤ 4 * C) (hC : 1 ≤ C) :
    (e - d) * A + Fv ((2 * d + g - 3 * e) / 5) (3 * A + 2 * C) A ≤ Fv g A C ∧
    (g = -2 → (e - d) * A + Fv ((2 * d + g - 3 * e) / 5) (3 * A + 2 * C) A = Fv g A C →
      d = 0 ∧ e = 1) ∧
    (g = -1 → (e - d) * A + Fv ((2 * d + g - 3 * e) / 5) (3 * A + 2 * C) A = Fv g A C →
      d = 0 ∧ e = 3) := by
  interval_cases g <;> interval_cases d <;> interval_cases e <;> norm_num [Fv] <;> omega

/-- The terminal steps of Lemma 7.1 (`L = d ∈ [1,4]`, `J = e`). -/
theorem term_ineq (g d e A C : ℤ) (hg1 : -3 ≤ g) (hg2 : g ≤ 2) (hd1 : 1 ≤ d) (hd : d ≤ 4)
    (he0 : 0 ≤ e) (he : e ≤ 4) (hAC1 : 3 * C ≤ A) (hAC2 : A ≤ 4 * C) (hC : 1 ≤ C)
    (hg' : 0 ≤ 2 * d + g - 3 * e) :
    (e - d) * A ≤ Fv g A C ∧
    (g = -2 → (e - d) * A = Fv g A C → d = 1 ∧ e = 0) ∧
    (g = -1 → (e - d) * A ≠ Fv g A C) := by
  interval_cases g <;> interval_cases d <;> interval_cases e <;> norm_num [Fv] <;> omega

/-- **Lemma 7.1 (digit inequality)**, with the equality cases at `g = -2` and `g = -1`. -/
theorem lemma71 : ∀ L : ℕ, 1 ≤ L → ∀ i : ℕ, 2 ≤ i → ∀ (J : ℕ) (g : ℤ), -3 ≤ g → g ≤ 2 →
    3 * (J : ℤ) ≤ 2 * L + g →
    ((G i J : ℤ) - G i L ≤ Fv g (c i) (c (i - 1))) ∧
    (g = -2 → (G i J : ℤ) - G i L = Fv g (c i) (c (i - 1)) →
      (∃ v, L = 25 ^ v) ∧ 3 * (J : ℤ) + 2 = 2 * L) ∧
    (g = -1 → (G i J : ℤ) - G i L = Fv g (c i) (c (i - 1)) →
      (∃ v, L = 5 * 25 ^ v) ∧ 3 * (J : ℤ) + 1 = 2 * L) := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    intro hL i hi J g hg1 hg2 hJ
    obtain ⟨hr1, hr2, hC⟩ := c_ratio i hi
    have hci := c_succ_eq i (by omega)
    obtain ⟨d, L', hd, rfl⟩ : ∃ d L', d < 5 ∧ L = d + 5 * L' :=
      ⟨L % 5, L / 5, Nat.mod_lt _ (by norm_num), (Nat.mod_add_div L 5).symm⟩
    obtain ⟨e, J', he, rfl⟩ : ∃ e J', e < 5 ∧ J = e + 5 * J' :=
      ⟨J % 5, J / 5, Nat.mod_lt _ (by norm_num), (Nat.mod_add_div J 5).symm⟩
    have hdiff : (G i (e + 5 * J') : ℤ) - G i (d + 5 * L') =
        ((e : ℤ) - d) * c i + ((G (i + 1) J' : ℤ) - G (i + 1) L') := by
      rw [G_digit i e J' he, G_digit i d L' hd]
      push_cast
      ring
    rw [hdiff]
    have hA1 : 3 * (c (i - 1) : ℤ) ≤ c i := by exact_mod_cast hr1
    have hA2 : (c i : ℤ) ≤ 4 * c (i - 1) := by exact_mod_cast hr2
    have hC1 : (1 : ℤ) ≤ c (i - 1) := by exact_mod_cast (show 1 ≤ c (i - 1) by omega)
    have hd' : (d : ℤ) ≤ 4 := by exact_mod_cast (show d ≤ 4 by omega)
    have he' : (e : ℤ) ≤ 4 := by exact_mod_cast (show e ≤ 4 by omega)
    obtain ⟨st1, st2, st3⟩ := step_ineq g d e (c i) (c (i - 1)) hg1 hg2 (by positivity) hd'
      (by positivity) he' hA1 hA2 hC1
    set g' : ℤ := (2 * (d : ℤ) + g - 3 * e) / 5 with hg'def
    have hg'1 : -3 ≤ g' := by omega
    have hg'2 : g' ≤ 2 := by omega
    have hJ' : 3 * (J' : ℤ) ≤ 2 * L' + g' := by
      push_cast at hJ
      omega
    rcases Nat.eq_zero_or_pos L' with hL0 | hL'
    · -- terminal step: `L = d`, hence `J' = 0`
      subst hL0
      have hJ0 : J' = 0 := by
        push_cast at hJ'
        omega
      subst hJ0
      have hd1 : (1 : ℤ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
      have hg0 : 0 ≤ 2 * (d : ℤ) + g - 3 * e := by
        push_cast at hJ'
        omega
      obtain ⟨t1, t2, t3⟩ := term_ineq g d e (c i) (c (i - 1)) hg1 hg2 hd1 hd'
        (by positivity) he' hA1 hA2 hC1 hg0
      simp only [G_zero, Nat.cast_zero, sub_zero, add_zero]
      refine ⟨t1, fun hg heq => ?_, fun hg heq => absurd heq (t3 hg)⟩
      obtain ⟨h1, h2⟩ := t2 hg heq
      have hd1' : d = 1 := by exact_mod_cast h1
      have he0' : e = 0 := by exact_mod_cast h2
      subst hd1' he0'
      exact ⟨⟨0, by norm_num⟩, by norm_num⟩
    · -- continuing step
      obtain ⟨i1, i2, i3⟩ := ih L' (by omega) hL' (i + 1) (by omega) J' g' hg'1 hg'2 hJ'
      rw [show i + 1 - 1 = i by omega, hci] at i1 i2 i3
      push_cast at i1 i2 i3
      refine ⟨by linarith, fun hg heq => ?_, fun hg heq => ?_⟩
      · have hstep : ((e : ℤ) - d) * c i + Fv g' (3 * c i + 2 * c (i - 1)) (c i) =
            Fv g (c i) (c (i - 1)) := by linarith
        obtain ⟨h1, h2⟩ := st2 hg hstep
        have hd0 : d = 0 := by exact_mod_cast h1
        have he1 : e = 1 := by exact_mod_cast h2
        subst hd0 he1
        have hg'v : g' = -1 := by rw [hg'def, hg]; norm_num
        have hIH : (G (i + 1) J' : ℤ) - G (i + 1) L' = Fv g' (3 * c i + 2 * c (i - 1)) (c i) := by
          linarith
        obtain ⟨⟨v, hv⟩, h3⟩ := i3 hg'v hIH
        refine ⟨⟨v + 1, ?_⟩, ?_⟩
        · rw [hv, pow_succ]; ring
        · push_cast
          linarith
      · have hstep : ((e : ℤ) - d) * c i + Fv g' (3 * c i + 2 * c (i - 1)) (c i) =
            Fv g (c i) (c (i - 1)) := by linarith
        obtain ⟨h1, h2⟩ := st3 hg hstep
        have hd0 : d = 0 := by exact_mod_cast h1
        have he3 : e = 3 := by exact_mod_cast h2
        subst hd0 he3
        have hg'v : g' = -2 := by rw [hg'def, hg]; norm_num
        have hIH : (G (i + 1) J' : ℤ) - G (i + 1) L' = Fv g' (3 * c i + 2 * c (i - 1)) (c i) := by
          linarith
        obtain ⟨⟨v, hv⟩, h3⟩ := i2 hg'v hIH
        refine ⟨⟨v, ?_⟩, ?_⟩
        · rw [hv]; ring
        · push_cast
          linarith

/-! ### Lemma 7.2 -/

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1000 in
/-- The finite check of Lemma 7.2: `B(r) + F_2(g) ≤ B(s)`, `g = ⌊3(s - r)/25⌋`, with equality only
at `(s, r) = (2, 18), (7, 23)`. -/
theorem chk72 : ∀ s : ℕ, s < 25 → s % 5 ≠ 0 → ∀ r : ℕ, r < 25 →
    (B r : ℤ) + Fv ((3 * ((s : ℤ) - r)) / 25) 6 2 ≤ B s ∧
    ((B r : ℤ) + Fv ((3 * ((s : ℤ) - r)) / 25) 6 2 = B s →
      (s = 2 ∧ r = 18) ∨ (s = 7 ∧ r = 23)) := by
  decide

/-- **Lemma 7.2.** For `1 ≤ s < 25`, `5 ∤ s`, `L ≥ 1` and `3m ≤ 3s + 50L` (i.e.
`m ≤ s + ⌊2l/3⌋`, `l = 25L`): `W(m) ≤ B(s) + G_2(L)`, with equality only if `s ∈ {2, 7}`,
`L = 25^v` and `3m + 2 = 3s + 50L` (i.e. `m = s + ⌊2l/3⌋` and `l ≡ 1 mod 3`). -/
theorem lemma72 (s L m : ℕ) (hs : s < 25) (hs5 : ¬ 5 ∣ s) (hL : 1 ≤ L)
    (hm : 3 * m ≤ 3 * s + 50 * L) :
    W m ≤ B s + G 2 L ∧
    (W m = B s + G 2 L → (s = 2 ∨ s = 7) ∧ (∃ v, L = 25 ^ v) ∧ 3 * m + 2 = 3 * s + 50 * L) := by
  have hW : W m = B (m % 25) + G 2 (m / 25) := rfl
  have hr25 : m % 25 < 25 := Nat.mod_lt _ (by norm_num)
  have hmJ : m = 25 * (m / 25) + m % 25 := (Nat.div_add_mod m 25).symm
  set g : ℤ := (3 * ((s : ℤ) - (m % 25 : ℕ))) / 25 with hg
  have hg1 : -3 ≤ g := by omega
  have hg2 : g ≤ 2 := by omega
  have hJg : 3 * ((m / 25 : ℕ) : ℤ) ≤ 2 * L + g := by omega
  obtain ⟨l1, l2, -⟩ := lemma71 L hL 2 le_rfl (m / 25) g hg1 hg2 hJg
  have hc2 : ((c 2 : ℕ) : ℤ) = 6 := rfl
  have hc1 : ((c (2 - 1) : ℕ) : ℤ) = 2 := rfl
  rw [hc2, hc1] at l1 l2
  obtain ⟨k1, k2⟩ := chk72 s hs (by omega) (m % 25) hr25
  rw [← hg] at k1 k2
  have hWZ : (W m : ℤ) = B (m % 25) + G 2 (m / 25) := by rw [hW]; push_cast; ring
  refine ⟨?_, fun heq => ?_⟩
  · have : (W m : ℤ) ≤ B s + G 2 L := by rw [hWZ]; linarith
    exact_mod_cast this
  · have heqZ : (W m : ℤ) = B s + G 2 L := by exact_mod_cast heq
    have e1 : (B (m % 25) : ℤ) + Fv g 6 2 = B s := by linarith
    have e2 : (G 2 (m / 25) : ℤ) - G 2 L = Fv g 6 2 := by linarith
    have hsr := k2 e1
    have hg' : g = -2 := by
      rcases hsr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [hg, h1, h2] <;> norm_num
    obtain ⟨⟨v, hv⟩, h3⟩ := l2 hg' e2
    refine ⟨by omega, ⟨v, hv⟩, ?_⟩
    rcases hsr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-! ### The case `L = 0` -/

/-- For `3 ≤ s < 25`, `5 ∤ s`: every `m ≤ s - δ(s)` (the Table II degree) has `B(m) < B(s)`. -/
theorem chkL0 : ∀ s : ℕ, s < 25 → s % 5 ≠ 0 → 3 ≤ s → ∀ m : ℕ, m ≤ s - delta s → B m < B s := by
  decide

end ConjRes.BoylanSwati.Part4
