import ConjRes.BoylanSwati.Bridge.TraceRoots
import ConjRes.BoylanSwati.Bridge.ModEqFacts
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Ring.GeomSum

/-!
# The elementary bridge `ModEq19Prop → HeckeTraceHyp`

Given the level-19 modular equation mod 5,
`E(Δ̃(q), Δ̃(q¹⁹)) = 0` in `𝔽₅⟦q⟧` (`ModEq19Prop`), we prove, for every `k`,

  `T₁₉(Δ̃^k) = -Tr_{E}(Y^k)(Δ̃)`   (`HeckeTraceHyp`).

Route. Let `K` be a field over `𝔽₅` with a primitive 19th root of unity `ζ` (e.g.
`GaloisField 5 9`, since `19 ∣ 5⁹ - 1`). Ring homs `𝔽₅⟦q⟧ → K⟦t⟧`:
* `iotaK`: `q ↦ t¹⁹` (`PowerSeries.expand 19`, then base change), injective;
* `sigmaJ ζ j`: `q ↦ ζ^j t` (base change, then `rescale (ζ^j)`).

With `φ : 𝔽₅[X] → K⟦t⟧`, `X ↦ Δ̃(t¹⁹)`, the 20 series `Δ̃(t³⁶¹) = iotaK Δ̃(q¹⁹)` and
`Δ̃(ζ^j t) = sigmaJ ζ j Δ̃` (`j < 19`) are roots of `E^φ(Y) = E(Δ̃(t¹⁹), Y)`: the first by applying
`iotaK` to `ModEq19Prop`, the others by applying `sigmaJ ζ j` to the symmetric form
`E(Δ̃(q¹⁹), Δ̃(q)) = 0` (`E` is symmetric) and `sigmaJ ζ j Δ̃(q¹⁹) = Δ̃(t¹⁹)` (as `ζ¹⁹ = 1`).
They are pairwise distinct (their `t¹`-coefficients are `0` and `ζ^j`), and `K⟦t⟧` is a domain, so
by `trace_root_pow_eq_sum`, `φ(Tr(Y^k)) = Δ̃(t³⁶¹)^k + Σ_j Δ̃(ζ^j t)^k`. Comparing coefficients
with `iotaK (T₁₉ Δ̃^k)`, using `Σ_{j<19} ζ^{jn} = 19·[19 ∣ n]` and `19 = -1` in `𝔽₅`, gives
`iotaK (T₁₉ Δ̃^k) = iotaK (-Tr(Y^k)(Δ̃))`, and `iotaK` is injective.
-/

namespace ConjRes.BoylanSwati.Bridge

open ConjRes.BoylanSwati PowerSeries Finset

theorem nineteen_ne_zero : (19 : ℕ) ≠ 0 := by norm_num

section General

variable (K : Type*) [Field K] [Algebra (ZMod 5) K]

/-- `ι_K : 𝔽₅⟦q⟧ → K⟦t⟧`, `q ↦ t¹⁹`. -/
noncomputable def iotaK : PowerSeries (ZMod 5) →+* PowerSeries K :=
  (PowerSeries.map (algebraMap (ZMod 5) K)).comp
    (PowerSeries.expand 19 nineteen_ne_zero).toRingHom

theorem coeff_iotaK (f : PowerSeries (ZMod 5)) (n : ℕ) :
    coeff n (iotaK K f) = if 19 ∣ n then algebraMap (ZMod 5) K (coeff (n / 19) f) else 0 := by
  show coeff n (PowerSeries.map (algebraMap (ZMod 5) K)
    (PowerSeries.expand 19 nineteen_ne_zero f)) = _
  rw [coeff_map, coeff_expand]
  split_ifs <;> simp

theorem iotaK_injective : Function.Injective (iotaK K) := by
  intro f g h
  ext n
  have h1 := congrArg (coeff (19 * n)) h
  simp only [coeff_iotaK, dvd_mul_right 19 n, ↓reduceIte,
    Nat.mul_div_cancel_left n (by norm_num : 0 < 19)] at h1
  exact (algebraMap (ZMod 5) K).injective h1

/-- `σ_j : 𝔽₅⟦q⟧ → K⟦t⟧`, `q ↦ ζ^j t`. -/
noncomputable def sigmaJ (ζ : K) (j : ℕ) : PowerSeries (ZMod 5) →+* PowerSeries K :=
  (PowerSeries.rescale (ζ ^ j)).comp (PowerSeries.map (algebraMap (ZMod 5) K))

theorem coeff_sigmaJ (ζ : K) (j : ℕ) (f : PowerSeries (ZMod 5)) (n : ℕ) :
    coeff n (sigmaJ K ζ j f) = (ζ ^ j) ^ n * algebraMap (ZMod 5) K (coeff n f) := by
  show coeff n (PowerSeries.rescale (ζ ^ j) (PowerSeries.map (algebraMap (ZMod 5) K) f)) = _
  rw [coeff_rescale, coeff_map]

theorem deltaT19_eq_expand : deltaT19 = PowerSeries.expand 19 nineteen_ne_zero deltaT := by
  ext n
  rw [deltaT19, coeff_mk, coeff_expand]

theorem sigmaJ_deltaT19 (ζ : K) (hζ : ζ ^ 19 = 1) (j : ℕ) :
    sigmaJ K ζ j deltaT19 = iotaK K deltaT := by
  ext n
  rw [coeff_sigmaJ, coeff_iotaK, deltaT19, coeff_mk]
  split_ifs with h
  · obtain ⟨m, rfl⟩ := h
    rw [← pow_mul, show j * (19 * m) = 19 * (j * m) by ring, pow_mul, hζ, one_pow, one_mul]
  · simp

theorem coeff_one_deltaT : coeff 1 deltaT = 1 := by
  rw [deltaT, show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul,
    coeff_zero_eq_constantCoeff_apply, map_pow]
  have : constantCoeff (etaProd (ZMod 5) 1) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, etaProd, coeff_mk]
    simp
  rw [this, one_pow]

variable {K}

/-- The 20 roots `Δ̃(t³⁶¹), Δ̃(ζ⁰t), …, Δ̃(ζ¹⁸t)` of `E(Δ̃(t¹⁹), Y)`. -/
noncomputable def roots19 (ζ : K) : Fin 20 → PowerSeries K :=
  Fin.cons (iotaK K deltaT19) (fun j : Fin 19 => sigmaJ K ζ j deltaT)

variable (K) in
/-- `φ : 𝔽₅[X] → K⟦t⟧`, `X ↦ Δ̃(t¹⁹)`. -/
noncomputable def phiK : Polynomial (ZMod 5) →+* PowerSeries K :=
  Polynomial.eval₂RingHom ((iotaK K).comp (algebraMap (ZMod 5) (PowerSeries (ZMod 5))))
    (iotaK K deltaT)

theorem roots19_isRoot (ζ : K) (hζ : ζ ^ 19 = 1) (h : ModEq19Prop) (i : Fin 20) :
    modEq19.eval₂ (phiK K) (roots19 ζ i) = 0 := by
  unfold ModEq19Prop at h
  rw [phiK, eval₂_modEq19]
  cases i using Fin.cases with
  | zero =>
    rw [roots19, Fin.cons_zero, ← map_modEqSum (iotaK K) deltaT deltaT19, h, map_zero]
  | succ j =>
    rw [roots19, Fin.cons_succ, ← sigmaJ_deltaT19 K ζ hζ j,
      ← map_modEqSum (sigmaJ K ζ j) deltaT19 deltaT, modEq19_swap h, map_zero]

theorem roots19_injective (ζ : K) (hζ : IsPrimitiveRoot ζ 19) :
    Function.Injective (roots19 ζ) := by
  have c0 : coeff 1 (iotaK K deltaT19) = 0 := by
    rw [coeff_iotaK]
    exact ite_eq_right_iff.mpr fun h => absurd h (by norm_num)
  have cs : ∀ j : ℕ, coeff 1 (sigmaJ K ζ j deltaT) = ζ ^ j := by
    intro j
    rw [coeff_sigmaJ, coeff_one_deltaT, map_one, pow_one, mul_one]
  rw [roots19, Fin.cons_injective_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨j, hj⟩
    have h1 := congrArg (coeff 1) hj
    rw [cs, c0] at h1
    exact pow_ne_zero _ (hζ.ne_zero (by norm_num)) h1
  · intro a b hab
    have h1 := congrArg (coeff 1) hab
    simp only [cs] at h1
    exact Fin.ext (hζ.pow_inj a.2 b.2 h1)

theorem nineteen_eq_neg_one : (19 : K) = -1 := by
  have h := congrArg (algebraMap (ZMod 5) K) (show ((19 : ℕ) : ZMod 5) = -1 by decide)
  rw [map_natCast, map_neg, map_one, Nat.cast_ofNat] at h
  exact h

/-- Roots-of-unity filter: `Σ_{j<19} ζ^{jn} = 19·[19 ∣ n] = -[19 ∣ n]` in characteristic 5. -/
theorem sum_pow_root (ζ : K) (hζ : IsPrimitiveRoot ζ 19) (n : ℕ) :
    ∑ j : Fin 19, (ζ ^ (j : ℕ)) ^ n = if 19 ∣ n then -1 else 0 := by
  have e : ∀ j : Fin 19, (ζ ^ (j : ℕ)) ^ n = (ζ ^ n) ^ (j : ℕ) := fun j => by
    rw [← pow_mul, ← pow_mul, mul_comm]
  simp_rw [e]
  rw [Fin.sum_univ_eq_sum_range (fun j => (ζ ^ n) ^ j) 19]
  split_ifs with h
  · rw [(hζ.pow_eq_one_iff_dvd n).mpr h]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [Nat.cast_ofNat]
    exact nineteen_eq_neg_one
  · have hne : ζ ^ n ≠ 1 := fun h' => h ((hζ.pow_eq_one_iff_dvd n).mp h')
    have hgs := geom_sum_mul (ζ ^ n) 19
    have h19 : (ζ ^ n) ^ 19 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    rw [h19, sub_self] at hgs
    exact (mul_eq_zero.mp hgs).resolve_right (sub_ne_zero.mpr hne)

/-- **The bridge, for any field `K ⊇ 𝔽₅` with a primitive 19th root of unity.** -/
theorem heckeTrace_of_modEq19_of_root (ζ : K) (hζ : IsPrimitiveRoot ζ 19)
    (h : ModEq19Prop) : HeckeTraceHyp := by
  intro k _
  have hζ19 : ζ ^ 19 = 1 := hζ.pow_eq_one
  apply iotaK_injective K
  set tr := Algebra.trace (Polynomial (ZMod 5)) (AdjoinRoot modEq19)
    (AdjoinRoot.root modEq19 ^ k)
  let y : Fin modEq19.natDegree → PowerSeries K :=
    fun i => roots19 ζ (Fin.cast modEq19_natDegree i)
  have hy : Function.Injective y :=
    (roots19_injective ζ hζ).comp (Fin.cast_injective modEq19_natDegree)
  have hroot : ∀ i, modEq19.eval₂ (phiK K) (y i) = 0 :=
    fun i => roots19_isRoot ζ hζ19 h _
  have htr := trace_root_pow_eq_sum modEq19_monic (phiK K) y hy hroot k
  have h1 : iotaK K (Polynomial.aeval deltaT tr) = phiK K tr := by
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
    rfl
  have hsum : ∑ i, y i ^ k = ∑ i : Fin 20, roots19 ζ i ^ k :=
    Fintype.sum_equiv (finCongr modEq19_natDegree) _ _ (fun i => rfl)
  rw [map_neg, h1, htr, hsum, Fin.sum_univ_succ]
  simp only [roots19, Fin.cons_zero, Fin.cons_succ]
  rw [← map_pow, deltaT19_eq_expand, ← map_pow]
  simp_rw [← map_pow]
  ext n
  rw [coeff_iotaK, map_neg, map_add, coeff_iotaK, map_sum]
  simp_rw [coeff_sigmaJ]
  rw [← Finset.sum_mul, sum_pow_root ζ hζ n]
  simp only [heckeT19, coeff_mk, coeff_expand]
  split_ifs with hn hn2
  · rw [Nat.mul_div_cancel' hn]
    simp only [map_sub]
    ring
  · rw [Nat.mul_div_cancel' hn]
    simp
  · simp

end General

/-- `GaloisField 5 9` contains a primitive 19th root of unity (`19 ∣ 5⁹ - 1`). -/
theorem exists_primitiveRoot_19 : ∃ ζ : GaloisField 5 9, IsPrimitiveRoot ζ 19 := by
  have hcard : Nat.card (GaloisField 5 9) = 5 ^ 9 := GaloisField.card 5 9 (by norm_num)
  have hu : Nat.card (GaloisField 5 9)ˣ = 5 ^ 9 - 1 := by rw [Nat.card_units, hcard]
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := (GaloisField 5 9)ˣ) 19
    (by rw [hu]; norm_num)
  exact ⟨x, IsPrimitiveRoot.coe_units_iff.mpr (hx ▸ IsPrimitiveRoot.orderOf x)⟩

/-- **Elementary bridge:** the level-19 modular equation mod 5
implies the Hecke-trace formula `T₁₉(Δ̃^k) = -Tr_E(Y^k)(Δ̃)` for all `k ≥ 1`. -/
theorem heckeTrace_of_modEq19 (h : ModEq19Prop) : HeckeTraceHyp := by
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot_19
  exact heckeTrace_of_modEq19_of_root ζ hζ h

end ConjRes.BoylanSwati.Bridge
