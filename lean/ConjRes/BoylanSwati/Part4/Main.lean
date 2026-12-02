import ConjRes.BoylanSwati.Part4.Hecke
import ConjRes.BoylanSwati.Part4.TraceSupport
import ConjRes.BoylanSwati.Core.Main

/-!
# Boylan-Swati Conjecture 1.7, part (4), from the Hecke-trace hypothesis

Source: M. Boylan, Swati, Acta Arith. 224 (2026), 197-220, Sec. 1.3.1 (arXiv:2410.24182 v3,
Conjecture 1.7 (4); Acta (iii)): `N₁₉(Δ̃^k, 5) ≤ S'₁₉(k, 5)` for `k ≥ 1`, `5 ∤ k`, where
`N₁₉(Δ̃^k, 5) = min {u ≥ 1 : T₁₉^u(Δ̃^k) = 0}`.

**Main results** (no axioms beyond `propext`, `Classical.choice`, `Quot.sound`):

* `part4_of_heckeTrace`: under `HeckeTraceHyp`, for every `k ≥ 1` with
  `5 ∤ k`: `1 ≤ S'(k)` and `T₁₉^{S'(k)}(Δ̃^k) = 0` (`S' = Sprime Ddeg`, defined from the true
  degree function `Ddeg`).
* `part4_nilpotencyIndex_le`: the same in terms of the nilpotency index `Nnil k` (an `sInf`):
  `1 ≤ N(k) ≤ S'(k)` and `T₁₉^{N(k)}(Δ̃^k) = 0`.
* `kill_W` (stronger, all `k ≥ 1`, including `5 ∣ k`): `T₁₉^{W(k)}(Δ̃^k) = 0`, where `W` is the
  explicit digit weight `W(Σ aᵢ5ⁱ) = B(a₀ + 5a₁) + Σ_{i≥2} aᵢcᵢ` (and `W = S'` on `5 ∤ k`).

`HeckeTraceHyp` (`T₁₉(Δ̃^k) = -Tr_E(Y^k)(Δ̃)` for `k ≥ 1`) enters here as a hypothesis; it is
proved as `heckeTraceHyp_holds` in `ConjRes.BoylanSwati.Final`.

**Proof** (written proof, Sec. 7): strong induction on `n ≥ 1` that `T^{W(n)}(Δ̃^n) = 0`.
* `5 ∣ n`: Frobenius `T(F⁵) = T(F)⁵` (`iterate_heckeT19_pow_five`) and `W(n/5) ≤ W(n)`
  (Lemma 7.4, `W_le_W_five_mul`).
* `5 ∤ n`: `T(Δ̃^n) = -Tr(Y^n)(Δ̃)`; every exponent `m` of `Tr(Y^n)` has `1 ≤ m < n` and
  `W(m) < W(n)` (Lemma 7.3, `support_pE`; `m ≠ 0` because `T` kills constant terms), so
  `T^{W(n)-1}` kills each `Δ̃^m` by induction, and `T^{W(n)}(Δ̃^n) = T^{W(n)-1}(T Δ̃^n) = 0`.
Finally `S'(k) = W(k)` for `5 ∤ k` under Table II (`Sprime_eq_W`), and Table II holds under
`HeckeTraceHyp` (`tableII_of_heckeTrace`).
-/

namespace ConjRes.BoylanSwati

open Part4 Core PowerSeries

/-- Under `HeckeTraceHyp`, `Tr(Y^n)` has zero constant term (`n ≥ 1`), since `T₁₉` kills
constant terms and `Δ̃(0) = 0`. -/
theorem pE_coeff_zero (h : HeckeTraceHyp) (n : ℕ) (hn : 1 ≤ n) : (pE n).coeff 0 = 0 := by
  have h1 := congrArg (coeff 0) (h n hn)
  rw [coeff_zero_heckeT19, map_neg, coeff_zero_aeval_deltaT] at h1
  have e : (pE n).coeff 0 = (Algebra.trace (Polynomial (ZMod 5)) (AdjoinRoot modEq19)
      (AdjoinRoot.root modEq19 ^ n)).coeff 0 := rfl
  rw [e]
  exact neg_eq_zero.mp h1.symm

/-- **Part (4) in the strong form**: under `HeckeTraceHyp`, `T₁₉^{W(n)}(Δ̃^n) = 0` for every
`n ≥ 1` (no hypothesis `5 ∤ n`). -/
theorem kill_W (h : HeckeTraceHyp) : ∀ n : ℕ, 1 ≤ n → heckeT19^[W n] (deltaT ^ n) = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h5 : 5 ∣ n
    · obtain ⟨n', rfl⟩ := h5
      have hn' : 1 ≤ n' := by omega
      have h1 := ih n' (by omega) hn'
      have h2 : heckeT19^[W n'] (deltaT ^ (5 * n')) = 0 := by
        rw [mul_comm 5 n', pow_mul, iterate_heckeT19_pow_five, h1, zero_pow (by norm_num)]
      exact iterate_heckeT19_eq_zero_of_le (W_le_W_five_mul n') h2
    · obtain ⟨w, hw⟩ : ∃ w, W n = w + 1 := ⟨W n - 1, by have := W_pos n h5; omega⟩
      rw [hw, Function.iterate_succ_apply, h n hn, ← heckeLin_pow_apply, map_neg,
        heckeLin_pow_apply, neg_eq_zero]
      apply iterate_aeval_eq_zero
      intro m hm
      have hm' : (pE n).coeff m ≠ 0 := hm
      obtain ⟨hWm, hmn⟩ := support_pE n m hn h5 hm'
      have hm1 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · exact absurd (pE_coeff_zero h n hn) hm'
        · exact hpos
      exact iterate_heckeT19_eq_zero_of_le (by omega) (ih m hmn hm1)

/-- **Boylan-Swati Conjecture 1.7, part (4), from the Hecke-trace hypothesis**:
`N₁₉(Δ̃^k, 5) ≤ S'(k)`, in the form: for every `k ≥ 1` with `5 ∤ k`, `S'(k) ≥ 1` and
`T₁₉^{S'(k)}(Δ̃^k) = 0` (`S' = Sprime Ddeg` for the true degree function
`Ddeg k = deg_{Δ̃} T₁₉(Δ̃^k)`). -/
theorem part4_of_heckeTrace (h : HeckeTraceHyp) : ∀ k, 1 ≤ k → ¬ 5 ∣ k →
    1 ≤ Sprime Ddeg k ∧ heckeT19^[Sprime Ddeg k] (deltaT ^ k) = 0 := by
  intro k hk h5
  have hD := tableII_of_heckeTrace h
  obtain ⟨h1, -, -⟩ := Sprime_spec hD k hk h5
  refine ⟨h1, ?_⟩
  rw [Sprime_eq_W hD k hk h5]
  exact kill_W h k hk

/-- The nilpotency index `N₁₉(Δ̃^k, 5) = min {u ≥ 1 : T₁₉^u(Δ̃^k) = 0}` (Boylan-Swati (1.1);
`sInf ∅ = 0`, which does not occur under `HeckeTraceHyp`, see `part4_nilpotencyIndex_le`). -/
noncomputable def Nnil (k : ℕ) : ℕ := sInf {u : ℕ | 1 ≤ u ∧ heckeT19^[u] (deltaT ^ k) = 0}

/-- **Part (4) with the nilpotency index**: under `HeckeTraceHyp`, for `k ≥ 1`, `5 ∤ k`:
`1 ≤ N₁₉(Δ̃^k, 5) ≤ S'(k)` and `T₁₉^{N₁₉(Δ̃^k,5)}(Δ̃^k) = 0`. -/
theorem part4_nilpotencyIndex_le (h : HeckeTraceHyp) (k : ℕ) (hk : 1 ≤ k) (h5 : ¬ 5 ∣ k) :
    1 ≤ Nnil k ∧ Nnil k ≤ Sprime Ddeg k ∧ heckeT19^[Nnil k] (deltaT ^ k) = 0 := by
  obtain ⟨h1, h2⟩ := part4_of_heckeTrace h k hk h5
  have hmem : Sprime Ddeg k ∈ {u : ℕ | 1 ≤ u ∧ heckeT19^[u] (deltaT ^ k) = 0} := ⟨h1, h2⟩
  have hspec := Nat.sInf_mem ⟨_, hmem⟩
  exact ⟨hspec.1, Nat.sInf_le hmem, hspec.2⟩

end ConjRes.BoylanSwati
