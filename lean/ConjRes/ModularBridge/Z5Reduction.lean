import ConjRes.ModularBridge.Reduction
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Reduction mod 5 of 5-integral rational `q`-expansions (rational version)

* `Z5 : Subring ℚ`: the 5-integral rationals `ℤ_(5) = ℚ ∩ ℤ₅` (`‖x‖₅ ≤ 1`);
  `div_mem_Z5`: `a / b ∈ Z5` when `5 ∤ b`.
* `red5Q : Z5 →+* ZMod 5`: reduction mod 5 (via `ℤ₅ → 𝔽₅`, `PadicInt.toZMod`);
  `red5Q_intCast`, `red5Q_div`: `red5Q (a / b) = a / b` in `𝔽₅`.
* `z5Series : Subring ℂ⟦q⟧`: complex power series with 5-integral rational coefficients, and the
  reduction ring hom `reduceZ5 : z5Series →+* 𝔽₅⟦q⟧`.
* Compatibility with the integer reduction: `intSeries_le_z5Series` and `reduceZ5_of_intSeries`
  (`reduceZ5 = reduce5` on integer series), hence `reduceZ5 (qExpansion 1 Δ) = deltaT` and
  `reduceZ5 (qExpansion 1 E₄) = 1`.
-/

namespace ConjRes.ModularBridge

open PowerSeries UpperHalfPlane ModularForm ConjRes.BoylanSwati

instance fact_prime_five : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-! ### 5-integral rationals -/

/-- The 5-integral rationals `ℤ_(5) = {x ∈ ℚ : ‖x‖₅ ≤ 1}`. -/
noncomputable def Z5 : Subring ℚ := (PadicInt.subring 5).comap (Rat.castHom ℚ_[5])

theorem mem_Z5 {x : ℚ} : x ∈ Z5 ↔ ‖(x : ℚ_[5])‖ ≤ 1 := Iff.rfl

theorem intCast_mem_Z5 (n : ℤ) : (n : ℚ) ∈ Z5 := by
  rw [mem_Z5, Rat.cast_intCast]
  exact Padic.norm_int_le_one n

/-- `a / b` is 5-integral when `5 ∤ b`. -/
theorem div_mem_Z5 (a : ℤ) (b : ℕ) (hb : ¬ 5 ∣ b) : ((a : ℚ) / b) ∈ Z5 := by
  rw [mem_Z5, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, norm_div,
    (Padic.norm_natCast_eq_one_iff).2 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).2 hb),
    div_one]
  exact Padic.norm_int_le_one a

/-- The inclusion `ℤ_(5) → ℤ₅`. -/
noncomputable def Z5.toPadicInt : Z5 →+* ℤ_[5] :=
  ((Rat.castHom ℚ_[5]).comp Z5.subtype).codRestrict (PadicInt.subring 5) fun x => x.2

/-- **Reduction mod 5** on `ℤ_(5)`. -/
noncomputable def red5Q : Z5 →+* ZMod 5 := PadicInt.toZMod.comp Z5.toPadicInt

theorem red5Q_intCast (n : ℤ) : red5Q ⟨(n : ℚ), intCast_mem_Z5 n⟩ = (n : ZMod 5) := by
  have : (⟨(n : ℚ), intCast_mem_Z5 n⟩ : Z5) = (n : Z5) := Subtype.ext (by simp)
  rw [this, map_intCast]

/-- `red5Q (a / b) = a / b` in `𝔽₅` when `5 ∤ b`. -/
theorem red5Q_div (a : ℤ) (b : ℕ) (hb : ¬ 5 ∣ b) :
    red5Q ⟨(a : ℚ) / b, div_mem_Z5 a b hb⟩ = (a : ZMod 5) / (b : ZMod 5) := by
  have hb0 : (b : ℚ) ≠ 0 := by
    have : b ≠ 0 := by rintro rfl; exact hb (dvd_zero 5)
    exact_mod_cast this
  have hb5 : (b : ZMod 5) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hb
  have key : (b : Z5) * ⟨(a : ℚ) / b, div_mem_Z5 a b hb⟩ = (a : Z5) :=
    Subtype.ext (by simp [mul_div_cancel₀ _ hb0])
  have := congrArg red5Q key
  rw [map_mul, map_natCast, map_intCast] at this
  rw [eq_div_iff hb5, mul_comm, this]

/-! ### 5-integral complex power series -/

/-- The embedding `ℤ_(5) → ℂ`. -/
noncomputable def Z5.toComplex : Z5 →+* ℂ := (Rat.castHom ℂ).comp Z5.subtype

theorem Z5.toComplex_injective : Function.Injective Z5.toComplex := by
  intro x y h
  exact Subtype.ext (Rat.cast_injective h)

/-- Complex power series whose coefficients are 5-integral rationals. -/
noncomputable abbrev z5Series : Subring (PowerSeries ℂ) := seriesOver Z5.toComplex

/-- **Reduction mod 5** of 5-integral rational `q`-expansions (a ring hom). -/
noncomputable def reduceZ5 : z5Series →+* PowerSeries (ZMod 5) :=
  reduceVia Z5.toComplex Z5.toComplex_injective red5Q

theorem reduceZ5_eq (F : PowerSeries ℂ) (hF : F ∈ z5Series) (G : PowerSeries Z5)
    (hG : PowerSeries.map Z5.toComplex G = F) :
    reduceZ5 ⟨F, hF⟩ = PowerSeries.map red5Q G :=
  reduceVia_eq _ _ _ F hF G hG

/-- Constants from `ℤ_(5)` are 5-integral series (for scalar multiples `c • F = C c * F`). -/
theorem C_mem_z5Series (c : Z5) : PowerSeries.C (Z5.toComplex c) ∈ z5Series :=
  ⟨PowerSeries.C c, PowerSeries.map_C _ _⟩

theorem reduceZ5_C (c : Z5) :
    reduceZ5 ⟨PowerSeries.C (Z5.toComplex c), C_mem_z5Series c⟩ = PowerSeries.C (red5Q c) := by
  rw [reduceZ5_eq _ _ (PowerSeries.C c) (PowerSeries.map_C _ _), PowerSeries.map_C]

theorem toComplex_comp_intCast :Z5.toComplex.comp (Int.castRingHom Z5) = Int.castRingHom ℂ :=
  RingHom.ext fun n => by simp

theorem red5Q_comp_intCast : red5Q.comp (Int.castRingHom Z5) = Int.castRingHom (ZMod 5) :=
  RingHom.ext fun n => by simp

/-- Integer series are 5-integral. -/
theorem intSeries_le_z5Series : intSeries ≤ z5Series := by
  rintro F ⟨G, rfl⟩
  refine ⟨PowerSeries.map (Int.castRingHom Z5) G, ?_⟩
  rw [← RingHom.comp_apply, ← PowerSeries.map_comp, toComplex_comp_intCast]

/-- On integer series, `reduceZ5` is `reduce5`. -/
theorem reduceZ5_of_intSeries (F : PowerSeries ℂ) (hF : F ∈ intSeries) :
    reduceZ5 ⟨F, intSeries_le_z5Series hF⟩ = reduce5 ⟨F, hF⟩ := by
  obtain ⟨G, hG⟩ := id hF
  rw [reduce5_eq F hF G hG, reduceZ5_eq F _ (PowerSeries.map (Int.castRingHom Z5) G)
    (by rw [← RingHom.comp_apply, ← PowerSeries.map_comp, toComplex_comp_intCast, hG]),
    ← RingHom.comp_apply, ← PowerSeries.map_comp, red5Q_comp_intCast]

theorem reduceZ5_qExpansion_discriminant :
    reduceZ5 ⟨qExpansion 1 CuspForm.discriminant,
      intSeries_le_z5Series qExpansion_discriminant_mem_intSeries⟩ = deltaT := by
  rw [reduceZ5_of_intSeries _ qExpansion_discriminant_mem_intSeries,
    reduce5_qExpansion_discriminant]

theorem reduceZ5_qExpansion_E₄ :
    reduceZ5 ⟨qExpansion 1 E₄, intSeries_le_z5Series qExpansion_E₄_mem_intSeries⟩ = 1 := by
  rw [reduceZ5_of_intSeries _ qExpansion_E₄_mem_intSeries, reduce5_qExpansion_E₄]

end ConjRes.ModularBridge
