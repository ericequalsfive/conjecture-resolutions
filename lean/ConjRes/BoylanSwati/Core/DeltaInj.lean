import ConjRes.BoylanSwati.Core.Bridge

/-!
# `Δ̃` is transcendental over `𝔽₅`: the polynomial in `Ddeg` is unique

`Δ̃ = q · g` with `g(0) = 1`, so for `P ≠ 0` the coefficient of `q^{v}` (`v` the trailing degree
of `P`) in `P(Δ̃)` is the trailing coefficient of `P`. Hence `aeval Δ̃` is injective, and under
`HeckeTraceHyp` the polynomial chosen in `Ddeg k` is `-Tr(Y^k)`:
`Ddeg k = deg Tr(Y^k)` (`Ddeg_eq_degree_pE`).
-/

namespace ConjRes.BoylanSwati.Core

open PowerSeries

theorem constantCoeff_etaProd (R : Type*) [CommRing R] (k : ℕ) :
    constantCoeff (etaProd R k) = 1 := by
  rw [etaProd, constantCoeff_mk, Finset.range_zero, Finset.prod_empty, coeff_zero_eq_constantCoeff_apply,
    map_one]

/-- `Δ̃ = q · g` with `g = ∏ (1 - qⁿ)²⁴`, `g(0) = 1`. -/
theorem constantCoeff_eta24 : constantCoeff (etaProd (ZMod 5) 1 ^ 24) = 1 := by
  rw [map_pow, constantCoeff_etaProd, one_pow]

theorem coeff_aeval_deltaT (P : Polynomial (ZMod 5)) :
    coeff P.natTrailingDegree (Polynomial.aeval deltaT P) = P.trailingCoeff := by
  set n0 := P.natTrailingDegree with hn0
  set g := etaProd (ZMod 5) 1 ^ 24 with hg
  rw [Polynomial.aeval_eq_sum_range, map_sum]
  rw [Finset.sum_eq_single n0]
  · rw [deltaT, ← hg, mul_pow, map_smul, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
      coeff_zero_eq_constantCoeff_apply, map_pow, constantCoeff_eta24, one_pow, smul_eq_mul,
      mul_one]
    rfl
  · intro i _ hi
    rw [deltaT, ← hg, mul_pow, map_smul, coeff_X_pow_mul']
    rcases Nat.lt_or_gt_of_ne hi with h | h
    · rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree h, zero_smul]
    · rw [if_neg (by omega), smul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.natTrailingDegree_le_natDegree P)))
      h

theorem aeval_deltaT_ne_zero (P : Polynomial (ZMod 5)) (hP : P ≠ 0) :
    Polynomial.aeval deltaT P ≠ 0 := by
  intro h
  have := coeff_aeval_deltaT P
  rw [h, map_zero] at this
  exact Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hP this.symm

/-- **`Δ̃` is transcendental**: `P ↦ P(Δ̃)` is injective on `𝔽₅[X]`. -/
theorem aeval_deltaT_injective :
    Function.Injective (Polynomial.aeval deltaT : Polynomial (ZMod 5) → PowerSeries (ZMod 5)) := by
  intro P Q h
  by_contra hne
  apply aeval_deltaT_ne_zero (P - Q) (sub_ne_zero.mpr hne)
  rw [map_sub, h, sub_self]

/-- Under `HeckeTraceHyp`, `Ddeg k = deg Tr(Y^k)` for `k ≥ 1`. -/
theorem Ddeg_eq_degree_pE (h : HeckeTraceHyp) (k : ℕ) (hk : 1 ≤ k) : Ddeg k = (pE k).degree := by
  have hpE : Polynomial.aeval deltaT (-(pE k)) = heckeT19 (deltaT ^ k) := by
    rw [map_neg, h k hk]
    rfl
  have hex : ∃ P : Polynomial (ZMod 5), Polynomial.aeval deltaT P = heckeT19 (deltaT ^ k) :=
    ⟨-(pE k), hpE⟩
  unfold Ddeg
  rw [dif_pos hex]
  have hch : Classical.choose hex = -(pE k) :=
    aeval_deltaT_injective (by rw [Classical.choose_spec hex, hpE])
  rw [hch, Polynomial.degree_neg]

end ConjRes.BoylanSwati.Core
