import ConjRes.BoylanSwati.Modular.EvalSeries
import ConjRes.BoylanSwati.Modular.ModPoly

/-!
# The level-19 modular equation mod 5 from the level-one `e_r` identities

Main result:

* `modEq19_of_esymm (h : EsymmIdentity) : ModEq19Prop`.

Route.
1. **Vieta** (`modPoly_eval_eq_zero`): `∏ᵢ (Y - G τ i) = Σ_r (-1)^r e_r(G τ) Y^{20-r}`
   (`Multiset.prod_X_sub_X_eq_sum_esymm`) vanishes at `Y = G τ none = 19¹² Δ(19τ)`; with
   `EsymmIdentity` this is `Ψ(E₄(τ), Δ(τ), Δ(19τ)) = 0` for every `τ ∈ ℍ`.
2. **`q`-expansions** (`psiZ_eq_zero`): with `q = e^{2πiτ}`, `E₄(τ)`, `Δ(τ)`, `Δ(19τ)` are the
   sums at `q` of the integer series `E4Z`, `deltaZ`, `deltaZ19 = deltaZ(X¹⁹)` (absolutely
   convergent); evaluation at `q` is a ring hom on absolutely convergent series (`evalHom`), so the
   integer series `psiZ = Ψ(E4Z, deltaZ, deltaZ19)` sums to `0` at every `q = e^{2πiτ}`, hence
   `psiZ = 0` (uniqueness of `q`-expansions).
3. **Reduction mod 5** (`modEq19_of_esymm`): `E4Z ↦ 1`, `deltaZ ↦ Δ̃`, `deltaZ19 ↦ Δ̃(q¹⁹)`,
   `19¹² ↦ 1`, and `(-1)^r c_{r,a} ↦ e_{a,20-r}` (kernel check), so the image of `psiZ` in
   `𝔽₅⟦q⟧` is the double sum of `ModEq19Prop`.
-/

namespace ConjRes.BoylanSwati.Modular

open ConjRes.BoylanSwati ConjRes.ModularHecke ConjRes.ModularBridge
open PowerSeries UpperHalfPlane ModularForm EisensteinSeries
open scoped MatrixGroups ModularForm

local notation "𝕢" => Function.Periodic.qParam

/-! ### Step 1: Vieta -/

/-- **Vieta at the root `G τ none`**: `Ψ(E₄(τ), Δ(τ), Δ(19τ)) = 0` for every `τ ∈ ℍ`, given
the level-one identities `EsymmIdentity` for the elementary symmetric functions of the 20
conjugates `G τ i` of `19¹² Δ(19τ)`. -/
theorem modPoly_eval_eq_zero (h : EsymmIdentity) (τ : ℍ) :
    modPoly (E₄ τ) (CuspForm.discriminant τ) (CuspForm.discriminant (gR 19 • τ)) = 0 := by
  set s : Multiset ℂ := Multiset.map (G τ) Finset.univ.val with hs
  have hcard : Multiset.card s = 20 := by simp [s]
  have hv := congrArg (Polynomial.eval (G τ none)) (Multiset.prod_X_sub_X_eq_sum_esymm s)
  rw [Polynomial.eval_multiset_prod, Multiset.map_map] at hv
  have hzero : (Multiset.map (Polynomial.eval (G τ none) ∘
      fun t => Polynomial.X - Polynomial.C t) s).prod = 0 := by
    apply Multiset.prod_eq_zero
    rw [Multiset.mem_map]
    exact ⟨G τ none, Multiset.mem_map_of_mem _ (Finset.mem_univ_val _), by simp⟩
  rw [hzero, hcard, Polynomial.eval_finsetSum] at hv
  refine Eq.trans ?_ hv.symm
  unfold modPoly
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr' : r ≤ 20 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_neg, Polynomial.eval_one, hs,
    h τ r hr']
  rfl

/-! ### Step 2: the integer `q`-series and its vanishing -/

/-- `Δ(q¹⁹)` as an integer power series. -/
noncomputable def deltaZ19 : PowerSeries ℤ :=
  PowerSeries.mk fun n => if 19 ∣ n then coeff (n / 19) deltaZ else 0

theorem coeff_map_deltaZ19 {S : Type*} [CommRing S] (φ : ℤ →+* S) (n : ℕ) :
    coeff n (PowerSeries.map φ deltaZ19) =
      if 19 ∣ n then coeff (n / 19) (PowerSeries.map φ deltaZ) else 0 := by
  rw [coeff_map, deltaZ19, coeff_mk]
  split_ifs
  · rw [coeff_map]
  · rw [map_zero]

/-- `deltaZ19` reduces mod 5 to `deltaT19 = Δ̃(q¹⁹)`. -/
theorem map_deltaZ19_zmod5 :
    PowerSeries.map (Int.castRingHom (ZMod 5)) deltaZ19 = deltaT19 := by
  ext n
  rw [coeff_map_deltaZ19, map_deltaZ_zmod5, deltaT19, coeff_mk]

/-- `E₄(τ) = Σ E4Zₙ qⁿ`. -/
theorem hasSum_E4Z (τ : ℍ) :
    HasSum (fun n => coeff n (PowerSeries.map (Int.castRingHom ℂ) E4Z) * 𝕢 1 (τ : ℂ) ^ n)
      (E₄ τ) := by
  have := ModularForm.hasSum_qExpansion E₄ one_pos one_mem_strictPeriods_SL τ
  rwa [qExpansion_E₄] at this

/-- `Δ(τ) = Σ deltaZₙ qⁿ`. -/
theorem hasSum_deltaZ (τ : ℍ) :
    HasSum (fun n => coeff n (PowerSeries.map (Int.castRingHom ℂ) deltaZ) * 𝕢 1 (τ : ℂ) ^ n)
      (CuspForm.discriminant τ) := by
  simpa only [smul_eq_mul] using hasSum_discriminant τ

/-- `Δ(19τ) = Σ deltaZ19ₙ qⁿ` (`q(19τ) = q(τ)¹⁹`). -/
theorem hasSum_deltaZ19 (τ : ℍ) :
    HasSum (fun n => coeff n (PowerSeries.map (Int.castRingHom ℂ) deltaZ19) * 𝕢 1 (τ : ℂ) ^ n)
      (CuspForm.discriminant (gR 19 • τ)) := by
  have h1 := hasSum_deltaZ (gR 19 • τ)
  rw [qParam_gR_smul] at h1
  exact hasSum_dilate (by norm_num) (coeff_map_deltaZ19 _) h1

/-- `Ψ` of absolutely convergent series is absolutely convergent, with value `Ψ` of the values. -/
theorem evalAt_modPoly {q : ℂ} {e d t : PowerSeries ℂ} (he : AbsConvAt e q)
    (hd : AbsConvAt d q) (ht : AbsConvAt t q) :
    AbsConvAt (modPoly e d t) q ∧
      evalAt (modPoly e d t) q = modPoly (evalAt e q) (evalAt d q) (evalAt t q) := by
  have h1 := map_modPoly (absConvSubring q).subtype ⟨e, he⟩ ⟨d, hd⟩ ⟨t, ht⟩
  have h2 := map_modPoly (evalHom q) ⟨e, he⟩ ⟨d, hd⟩ ⟨t, ht⟩
  simp only [Subring.coe_subtype] at h1
  refine ⟨?_, ?_⟩
  · rw [← h1]
    exact (modPoly _ _ _ : absConvSubring q).2
  · rw [← h1]
    exact h2

/-- The integer power series `Ψ(E4Z, deltaZ, deltaZ19)`. -/
noncomputable def psiZ : PowerSeries ℤ := modPoly E4Z deltaZ deltaZ19

/-- **The integer `q`-series `Ψ(E₄, Δ, Δ(q¹⁹))` vanishes.** -/
theorem psiZ_eq_zero (h : EsymmIdentity) : psiZ = 0 := by
  have key : ∀ τ : ℍ, HasSum (fun n =>
      coeff n (PowerSeries.map (Int.castRingHom ℂ) psiZ) • 𝕢 1 (τ : ℂ) ^ n) 0 := by
    intro τ
    obtain ⟨hE1, hE2⟩ := absConvAt_of_hasSum (hasSum_E4Z τ)
    obtain ⟨hD1, hD2⟩ := absConvAt_of_hasSum (hasSum_deltaZ τ)
    obtain ⟨hT1, hT2⟩ := absConvAt_of_hasSum (hasSum_deltaZ19 τ)
    obtain ⟨hA, hB⟩ := evalAt_modPoly hE1 hD1 hT1
    rw [hE2, hD2, hT2, modPoly_eval_eq_zero h τ, ← map_modPoly] at hB
    rw [← map_modPoly] at hA
    simpa only [smul_eq_mul, psiZ, hB] using hA.hasSum
  ext n
  have := coeff_eq_zero_of_hasSum_zero _ key n
  rw [coeff_map, eq_intCast, Int.cast_eq_zero] at this
  rw [this, map_zero]

/-! ### Step 3: reduction mod 5 -/

/-- The level-one identities for the elementary symmetric functions of the conjugates
of `Δ(19τ)` imply the level-19 modular equation mod 5, `E(Δ̃(q), Δ̃(q¹⁹)) = 0` in `𝔽₅⟦q⟧`. -/
theorem modEq19_of_esymm (h : EsymmIdentity) : ModEq19Prop := by
  have h0 := congrArg (PowerSeries.map (Int.castRingHom (ZMod 5))) (psiZ_eq_zero h)
  rw [psiZ, map_modPoly, map_zero, map_E4Z_zmod5, map_deltaZ_zmod5, map_deltaZ19_zmod5,
    modPoly_one_eq] at h0
  exact h0

end ConjRes.BoylanSwati.Modular
