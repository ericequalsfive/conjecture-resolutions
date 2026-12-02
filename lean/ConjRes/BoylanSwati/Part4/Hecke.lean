import ConjRes.BoylanSwati.Certificate
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Module.LinearMap.End

/-!
# Part (4): elementary properties of `T₁₉ = heckeT19` on `𝔽₅⟦q⟧`

* `heckeLin`: `T₁₉` is `𝔽₅`-linear (`heckeLin_pow_apply`: its powers are the iterates);
* `heckeT19_pow_five` (Frobenius): `T₁₉(F⁵) = T₁₉(F)⁵`, since `(F⁵)_n = [5 ∣ n] F_{n/5}` over `𝔽₅`;
* `coeff_zero_heckeT19`: `T₁₉(F)` has zero constant term;
* `coeff_zero_aeval_deltaT`: the constant term of `P(Δ̃)` is `P(0)`;
* `iterate_aeval_eq_zero`: if `T^[k](Δ̃^m) = 0` for every exponent `m` of `P`, then
  `T^[k](P(Δ̃)) = 0`.
-/

namespace ConjRes.BoylanSwati.Part4

open PowerSeries

theorem coeff_heckeT19 (f : PowerSeries (ZMod 5)) (n : ℕ) :
    coeff n (heckeT19 f) = coeff (19 * n) f - if 19 ∣ n then coeff (n / 19) f else 0 := by
  rw [heckeT19, coeff_mk]

theorem heckeT19_add (f g : PowerSeries (ZMod 5)) :
    heckeT19 (f + g) = heckeT19 f + heckeT19 g := by
  ext n
  simp only [coeff_heckeT19, map_add]
  split_ifs <;> ring

theorem heckeT19_smul (a : ZMod 5) (f : PowerSeries (ZMod 5)) :
    heckeT19 (a • f) = a • heckeT19 f := by
  ext n
  simp only [coeff_heckeT19, map_smul, smul_eq_mul]
  split_ifs <;> ring

/-- `T₁₉` as an `𝔽₅`-linear endomorphism of `𝔽₅⟦q⟧`. -/
noncomputable def heckeLin : Module.End (ZMod 5) (PowerSeries (ZMod 5)) where
  toFun := heckeT19
  map_add' := heckeT19_add
  map_smul' := heckeT19_smul

theorem heckeLin_apply (f : PowerSeries (ZMod 5)) : heckeLin f = heckeT19 f := rfl

theorem heckeLin_pow_apply (j : ℕ) (f : PowerSeries (ZMod 5)) :
    (heckeLin ^ j) f = heckeT19^[j] f := by
  rw [Module.End.pow_apply]
  rfl

theorem iterate_heckeT19_zero (j : ℕ) : heckeT19^[j] 0 = 0 := by
  rw [← heckeLin_pow_apply, map_zero]

/-- Once `T^[j] f = 0`, all further iterates vanish. -/
theorem iterate_heckeT19_eq_zero_of_le {j k : ℕ} (hjk : j ≤ k) {f : PowerSeries (ZMod 5)}
    (hf : heckeT19^[j] f = 0) : heckeT19^[k] f = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hjk
  rw [add_comm, Function.iterate_add_apply, hf, iterate_heckeT19_zero]

/-- The constant term of `T₁₉(F)` vanishes: `c(0) - c(0) = 0`. -/
theorem coeff_zero_heckeT19 (f : PowerSeries (ZMod 5)) : coeff 0 (heckeT19 f) = 0 := by
  rw [coeff_heckeT19]
  simp

/-! ### Frobenius -/

/-- Over `𝔽₅`, `F⁵ = F(q⁵)`. -/
theorem pow_five_eq_expand (f : PowerSeries (ZMod 5)) :
    f ^ 5 = expand 5 (by norm_num) f := by
  have h := map_frobenius_expand (R := ZMod 5) 5 (by norm_num) (f := f)
  rw [ZMod.frobenius_zmod, PowerSeries.map_id] at h
  exact h.symm

theorem coeff_pow_five (f : PowerSeries (ZMod 5)) (n : ℕ) :
    coeff n (f ^ 5) = if 5 ∣ n then coeff (n / 5) f else 0 := by
  rw [pow_five_eq_expand, coeff_expand]

/-- **Frobenius**: `T₁₉(F⁵) = T₁₉(F)⁵` on `𝔽₅⟦q⟧`. -/
theorem heckeT19_pow_five (f : PowerSeries (ZMod 5)) : heckeT19 (f ^ 5) = (heckeT19 f) ^ 5 := by
  ext n
  rw [coeff_heckeT19, coeff_pow_five, coeff_pow_five, coeff_pow_five, coeff_heckeT19]
  by_cases h5 : 5 ∣ n
  · rw [ite_eq_left (by omega : 5 ∣ 19 * n), ite_eq_left h5, show 19 * n / 5 = 19 * (n / 5) by omega]
    by_cases h19 : 19 ∣ n
    · rw [ite_eq_left h19, ite_eq_left (by omega : 5 ∣ n / 19), ite_eq_left (by omega : 19 ∣ n / 5),
        show n / 19 / 5 = n / 5 / 19 by omega]
    · rw [ite_eq_right h19, ite_eq_right (by omega : ¬ 19 ∣ n / 5)]
  · rw [ite_eq_right (by omega : ¬ 5 ∣ 19 * n), ite_eq_right h5]
    by_cases h19 : 19 ∣ n
    · rw [ite_eq_left h19, ite_eq_right (by omega : ¬ 5 ∣ n / 19), sub_zero]
    · rw [ite_eq_right h19, sub_zero]

theorem iterate_heckeT19_pow_five (j : ℕ) (f : PowerSeries (ZMod 5)) :
    heckeT19^[j] (f ^ 5) = (heckeT19^[j] f) ^ 5 := by
  induction j generalizing f with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, heckeT19_pow_five, ih]

/-! ### Polynomials in `Δ̃` -/

theorem coeff_zero_aeval_deltaT (P : Polynomial (ZMod 5)) :
    coeff 0 (Polynomial.aeval deltaT P) = P.coeff 0 := by
  rw [Polynomial.aeval_eq_sum_range, map_sum, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    rw [map_smul, deltaT, mul_pow, coeff_X_pow_mul', ite_eq_right (by omega), smul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h

/-- If every exponent `m` of `P` (with `P_m ≠ 0`) satisfies `T^[k](Δ̃^m) = 0`, then
`T^[k](P(Δ̃)) = 0`. -/
theorem iterate_aeval_eq_zero (k : ℕ) (P : Polynomial (ZMod 5))
    (hP : ∀ m, P.coeff m ≠ 0 → heckeT19^[k] (deltaT ^ m) = 0) :
    heckeT19^[k] (Polynomial.aeval deltaT P) = 0 := by
  rw [Polynomial.aeval_eq_sum_range, ← heckeLin_pow_apply, map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [map_smul, heckeLin_pow_apply]
  by_cases hc : P.coeff m = 0
  · rw [hc, zero_smul]
  · rw [hP m hc, smul_zero]

end ConjRes.BoylanSwati.Part4
