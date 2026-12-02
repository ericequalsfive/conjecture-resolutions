import ConjRes.ModularBridge.QExpDelta
import ConjRes.ModularBridge.QExpE4

/-!
# Reduction mod 5 of integral `q`-expansions

* `seriesOver φ`: for an injective ring hom `φ : A →+* ℂ`, the subring of `ℂ⟦q⟧` of power series
  with all coefficients in `φ(A)`; `seriesEquiv φ hφ : A⟦q⟧ ≃+* seriesOver φ`; and, for any ring
  hom `ψ : A →+* k`, the reduction ring hom `reduceVia φ hφ ψ : seriesOver φ →+* k⟦q⟧`,
  characterised by `reduceVia_map`.
* `intSeries := seriesOver (Int.castRingHom ℂ)` (integer `q`-expansions) and
  `reduce5 : intSeries →+* 𝔽₅⟦q⟧`.
* `reduce5_qExpansion_discriminant`: `reduce5 (qExpansion 1 Δ) = deltaT` (the `Δ̃` of
  `ConjRes.BoylanSwati.Certificate`).
* `reduce5_qExpansion_E₄`: `reduce5 (qExpansion 1 E₄) = 1` (`E₄ ≡ 1 mod 5`).
* For the modular forms `Δᵏ` and `E₄ᵃ Δᵇ` (`deltaMF := (Δ : ModularForm 𝒮ℒ 12)`, Mathlib's
  `ModularForm.pow`, `ModularForm.mul`): their `q`-expansions are integral, equal to the images
  of `deltaZ ^ k` and `E4Z ^ a * deltaZ ^ b`, and reduce to `deltaT ^ k` resp. `deltaT ^ b`.
-/

namespace ConjRes.ModularBridge

open PowerSeries UpperHalfPlane ModularForm ConjRes.BoylanSwati
open scoped MatrixGroups

/-! ### Generic reduction of `A`-integral complex power series -/

section generic

variable {A : Type*} [CommRing A] (φ : A →+* ℂ) (hφ : Function.Injective φ)

/-- Power series over `ℂ` whose coefficients all lie in `φ(A)`. -/
noncomputable abbrev seriesOver : Subring (PowerSeries ℂ) := (PowerSeries.map φ).range

/-- `A⟦q⟧ ≃+* seriesOver φ` (coefficientwise `φ`). -/
noncomputable def seriesEquiv : PowerSeries A ≃+* seriesOver φ :=
  RingEquiv.ofBijective (PowerSeries.map φ).rangeRestrict
    ⟨fun _ _ h => PowerSeries.map_injective φ hφ (congrArg Subtype.val h),
      RingHom.rangeRestrict_surjective _⟩

variable {k : Type*} [CommRing k] (ψ : A →+* k)

/-- Reduction `seriesOver φ → k⟦q⟧` along `ψ : A →+* k`: a ring homomorphism. -/
noncomputable def reduceVia : seriesOver φ →+* PowerSeries k :=
  (PowerSeries.map ψ).comp (seriesEquiv φ hφ).symm.toRingHom

theorem seriesEquiv_symm_map (G : PowerSeries A) (h : PowerSeries.map φ G ∈ seriesOver φ) :
    (seriesEquiv φ hφ).symm ⟨PowerSeries.map φ G, h⟩ = G := by
  rw [RingEquiv.symm_apply_eq]
  rfl

/-- The reduction of the image of `G ∈ A⟦q⟧` is the coefficientwise reduction of `G`. -/
theorem reduceVia_map (G : PowerSeries A) (h : PowerSeries.map φ G ∈ seriesOver φ) :
    reduceVia φ hφ ψ ⟨PowerSeries.map φ G, h⟩ = PowerSeries.map ψ G := by
  simp only [reduceVia, RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, seriesEquiv_symm_map]

/-- Version with an arbitrary representative. -/
theorem reduceVia_eq (F : PowerSeries ℂ) (hF : F ∈ seriesOver φ) (G : PowerSeries A)
    (hG : PowerSeries.map φ G = F) : reduceVia φ hφ ψ ⟨F, hF⟩ = PowerSeries.map ψ G := by
  subst hG
  exact reduceVia_map φ hφ ψ G hF

end generic

/-! ### Integer `q`-expansions and reduction mod 5 -/

/-- Complex power series with integer coefficients. -/
noncomputable abbrev intSeries : Subring (PowerSeries ℂ) := seriesOver (Int.castRingHom ℂ)

theorem intCastRingHom_complex_injective : Function.Injective (Int.castRingHom ℂ) :=
  Int.cast_injective

/-- **Reduction mod 5** of integer `q`-expansions, `ℤ⟦q⟧ ⊂ ℂ⟦q⟧ → 𝔽₅⟦q⟧` (a ring hom). -/
noncomputable def reduce5 : intSeries →+* PowerSeries (ZMod 5) :=
  reduceVia (Int.castRingHom ℂ) intCastRingHom_complex_injective (Int.castRingHom (ZMod 5))

theorem reduce5_eq (F : PowerSeries ℂ) (hF : F ∈ intSeries) (G : PowerSeries ℤ)
    (hG : PowerSeries.map (Int.castRingHom ℂ) G = F) :
    reduce5 ⟨F, hF⟩ = PowerSeries.map (Int.castRingHom (ZMod 5)) G :=
  reduceVia_eq _ _ _ F hF G hG

/-! ### `Δ` -/

theorem qExpansion_discriminant_mem_intSeries :
    qExpansion 1 CuspForm.discriminant ∈ intSeries :=
  ⟨deltaZ, qExpansion_discriminant.symm⟩

/-- **The reduction mod 5 of the `q`-expansion of `Δ` is `Δ̃ = deltaT`.** -/
theorem reduce5_qExpansion_discriminant :
    reduce5 ⟨qExpansion 1 CuspForm.discriminant, qExpansion_discriminant_mem_intSeries⟩ =
      deltaT := by
  rw [reduce5_eq _ _ deltaZ qExpansion_discriminant.symm, map_deltaZ_zmod5]

/-! ### `E₄` -/

theorem qExpansion_E₄_mem_intSeries : qExpansion 1 E₄ ∈ intSeries :=
  ⟨E4Z, qExpansion_E₄.symm⟩

/-- **`E₄ ≡ 1 (mod 5)`**: the reduction mod 5 of the `q`-expansion of `E₄` is `1`. -/
theorem reduce5_qExpansion_E₄ :
    reduce5 ⟨qExpansion 1 E₄, qExpansion_E₄_mem_intSeries⟩ = 1 := by
  rw [reduce5_eq _ _ E4Z qExpansion_E₄.symm, map_E4Z_zmod5]

/-! ### Powers and products: `Δᵏ`, `E₄ᵃ Δᵇ` -/

/-- `Δ` as a modular form of weight 12 and level 1. -/
noncomputable def deltaMF : ModularForm 𝒮ℒ 12 := CuspForm.discriminant

theorem coe_deltaMF : ⇑deltaMF = ModularForm.discriminant := rfl

theorem qExpansion_deltaMF :
    qExpansion 1 deltaMF = PowerSeries.map (Int.castRingHom ℂ) deltaZ :=
  qExpansion_discriminant

theorem qExpansion_deltaMF_pow (k : ℕ) :
    qExpansion 1 (deltaMF.pow k) = PowerSeries.map (Int.castRingHom ℂ) (deltaZ ^ k) := by
  rw [ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL, qExpansion_deltaMF, map_pow]

theorem qExpansion_E₄_pow (a : ℕ) :
    qExpansion 1 (E₄.pow a) = PowerSeries.map (Int.castRingHom ℂ) (E4Z ^ a) := by
  rw [ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL, qExpansion_E₄, map_pow]

/-- `q`-expansion of `E₄ᵃ Δᵇ ∈ M_{4a+12b}(SL₂ℤ)`: the image of `E4Z ^ a * deltaZ ^ b`. -/
theorem qExpansion_E₄_pow_mul_deltaMF_pow (a b : ℕ) :
    qExpansion 1 ((E₄.pow a).mul (deltaMF.pow b)) =
      PowerSeries.map (Int.castRingHom ℂ) (E4Z ^ a * deltaZ ^ b) := by
  rw [ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL, qExpansion_E₄_pow,
    qExpansion_deltaMF_pow, map_mul]

theorem qExpansion_deltaMF_pow_mem_intSeries (k : ℕ) :
    qExpansion 1 (deltaMF.pow k) ∈ intSeries :=
  ⟨deltaZ ^ k, (qExpansion_deltaMF_pow k).symm⟩

/-- `Δᵏ` reduces to `Δ̃ᵏ`. -/
theorem reduce5_qExpansion_deltaMF_pow (k : ℕ) :
    reduce5 ⟨qExpansion 1 (deltaMF.pow k), qExpansion_deltaMF_pow_mem_intSeries k⟩ =
      deltaT ^ k := by
  rw [reduce5_eq _ _ (deltaZ ^ k) (qExpansion_deltaMF_pow k).symm, map_pow, map_deltaZ_zmod5]

theorem qExpansion_E₄_pow_mul_deltaMF_pow_mem_intSeries (a b : ℕ) :
    qExpansion 1 ((E₄.pow a).mul (deltaMF.pow b)) ∈ intSeries :=
  ⟨E4Z ^ a * deltaZ ^ b, (qExpansion_E₄_pow_mul_deltaMF_pow a b).symm⟩

/-- `E₄ᵃ Δᵇ` reduces to `Δ̃ᵇ` (since `E₄ ≡ 1 mod 5`). -/
theorem reduce5_qExpansion_E₄_pow_mul_deltaMF_pow (a b : ℕ) :
    reduce5 ⟨qExpansion 1 ((E₄.pow a).mul (deltaMF.pow b)),
      qExpansion_E₄_pow_mul_deltaMF_pow_mem_intSeries a b⟩ = deltaT ^ b := by
  rw [reduce5_eq _ _ (E4Z ^ a * deltaZ ^ b) (qExpansion_E₄_pow_mul_deltaMF_pow a b).symm,
    map_mul, map_pow, map_pow, map_E4Z_zmod5, map_deltaZ_zmod5, one_pow, one_mul]

end ConjRes.ModularBridge
