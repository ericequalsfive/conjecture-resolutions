import ConjRes.ModularBridge.Z5Reduction

/-!
# `q`-expansion bridges between Mathlib's `Δ`, `E₄` and `Δ̃ = deltaT` (summary)

`modularBridge_summary` collects the three bridges:

1. `qExpansion 1 Δ` (Mathlib's `CuspForm.discriminant`) is the image of the integer power series
   `X * etaProd ℤ 1 ^ 24 = q ∏ (1 - qⁿ)²⁴`;
2. `qExpansion 1 E₄` is the image of the integer power series `E4Z = 1 + 240 Σ σ₃(n) qⁿ`, and
   `E4Z ≡ 1 (mod 5)`;
3. the reduction of `X * etaProd ℤ 1 ^ 24` mod 5 is `deltaT` of
   `ConjRes.BoylanSwati.Certificate`; equivalently, the reduction ring hom
   `reduce5 : intSeries →+* 𝔽₅⟦q⟧` sends `qExpansion 1 Δ` to `deltaT` and `qExpansion 1 E₄` to `1`.
-/

namespace ConjRes.ModularBridge

open PowerSeries UpperHalfPlane ModularForm ConjRes.BoylanSwati

theorem modularBridge_summary :
    qExpansion 1 CuspForm.discriminant =
        PowerSeries.map (Int.castRingHom ℂ) (X * etaProd ℤ 1 ^ 24) ∧
      qExpansion 1 E₄ = PowerSeries.map (Int.castRingHom ℂ) E4Z ∧
      PowerSeries.map (Int.castRingHom (ZMod 5)) E4Z = 1 ∧
      PowerSeries.map (Int.castRingHom (ZMod 5)) (X * etaProd ℤ 1 ^ 24) = deltaT ∧
      reduce5 ⟨qExpansion 1 CuspForm.discriminant, qExpansion_discriminant_mem_intSeries⟩ =
        deltaT ∧
      reduce5 ⟨qExpansion 1 E₄, qExpansion_E₄_mem_intSeries⟩ = 1 :=
  ⟨qExpansion_discriminant, qExpansion_E₄, map_E4Z_zmod5, map_deltaZ_zmod5,
    reduce5_qExpansion_discriminant, reduce5_qExpansion_E₄⟩

end ConjRes.ModularBridge
