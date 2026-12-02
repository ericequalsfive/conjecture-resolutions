import ConjRes.ModularHecke.Formula
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Level-one Hecke operators `T_p`: the `q`-expansion formula

For a prime `p`, a weight `k : ℤ` and `f ∈ M_k(SL₂(ℤ))` with `q`-expansion `∑ a(n) qⁿ`
(Mathlib's `qExpansion 1 f`, `q = exp(2πiτ)`), we prove

`a_{T_p f}(n) = a(p n) + p^(k-1) · [p ∣ n] · a(n / p)`,

the classical formula. Mathlib's slash action is normalised by `det(g)^(k-1)`, so
`heckeT p f = trace (f ∣[k] diag(p,1))` is exactly the classical `T_p`, with no extra power
of `p`.
-/

open ModularForm UpperHalfPlane Matrix Matrix.SpecialLinearGroup Complex
open scoped MatrixGroups ModularForm Real

local notation "𝕢" => Function.Periodic.qParam

noncomputable section

namespace ConjRes.ModularHecke

variable (p : ℕ) [hp : Fact p.Prime] {k : ℤ}

/-- Roots-of-unity filter: `∑_{j<p} ζ_p^{j m} = p·[p ∣ m]`. -/
lemma sum_exp_pow (m : ℕ) :
    ∑ j : Fin p, (cexp (2 * π * Complex.I / p)) ^ ((j : ℕ) * m) = if p ∣ m then (p : ℂ) else 0 := by
  set ζ := cexp (2 * π * Complex.I / p)
  have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p hp.out.ne_zero
  have h1 : ∀ j : ℕ, ζ ^ (j * m) = (ζ ^ m) ^ j := fun j ↦ by rw [← pow_mul, mul_comm]
  simp_rw [h1]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (ζ ^ m) ^ j) p]
  split_ifs with h
  · have : ζ ^ m = 1 := (hζ.pow_eq_one_iff_dvd m).mpr h
    simp [this]
  · have hne : ζ ^ m ≠ 1 := fun h' ↦ h ((hζ.pow_eq_one_iff_dvd m).mp h')
    rw [geom_sum_eq hne]
    have : (ζ ^ m) ^ p = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    simp [this]

lemma qParam_gR_smul (τ : ℍ) : 𝕢 1 ((gR p • τ : ℍ) : ℂ) = 𝕢 1 (τ : ℂ) ^ p := by
  rw [coe_gR_smul]
  simp only [Function.Periodic.qParam]
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma qParam_alpha_smul (j : ℕ) (τ : ℍ) :
    𝕢 1 ((alpha p j • τ : ℍ) : ℂ) = cexp (2 * π * Complex.I * τ / p) * cexp (2 * π * Complex.I / p) ^ j := by
  rw [coe_alpha_smul]
  simp only [Function.Periodic.qParam]
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma exp_div_pow (τ : ℍ) : cexp (2 * π * Complex.I * τ / p) ^ p = 𝕢 1 (τ : ℂ) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  simp only [Function.Periodic.qParam]
  rw [← Complex.exp_nat_mul]
  congr 1
  field_simp
  push_cast
  ring

lemma mul_left_injective_nat : Function.Injective (fun m : ℕ ↦ p * m) :=
  fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hp.out.pos h

/-- The `q`-series of `τ ↦ p^(k-1) f(pτ)`. -/
lemma hasSum_gR_term (f : ModularForm 𝒮ℒ k) (τ : ℍ) :
    HasSum (fun n : ℕ ↦ ((p : ℂ) ^ (k - 1) *
        if p ∣ n then (qExpansion 1 f).coeff (n / p) else 0) * 𝕢 1 (τ : ℂ) ^ n)
      ((p : ℂ) ^ (k - 1) * f (gR p • τ)) := by
  have h1 := ModularForm.hasSum_qExpansion (h := 1) f one_pos one_mem_strictPeriods_SL (gR p • τ)
  rw [qParam_gR_smul] at h1
  have h2 := h1.mul_left ((p : ℂ) ^ (k - 1))
  rw [← (mul_left_injective_nat p).hasSum_iff]
  · convert h2 using 1
    ext m
    simp only [Function.comp_apply, dvd_mul_right, ↓reduceIte,
      Nat.mul_div_cancel_left m hp.out.pos, pow_mul]
    ring
  · intro n hn
    have : ¬ p ∣ n := by
      rintro ⟨m, rfl⟩
      exact hn ⟨m, rfl⟩
    simp [this]

/-- The `q`-series of `τ ↦ p⁻¹ ∑_{j<p} f((τ+j)/p)`. -/
lemma hasSum_alpha_term (f : ModularForm 𝒮ℒ k) (τ : ℍ) :
    HasSum (fun n : ℕ ↦ (qExpansion 1 f).coeff (p * n) * 𝕢 1 (τ : ℂ) ^ n)
      ((p : ℂ)⁻¹ * ∑ j : Fin p, f (alpha p (j : ℕ) • τ)) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  set a := fun m ↦ (qExpansion 1 f).coeff m with ha
  set w := cexp (2 * π * Complex.I * τ / p) with hw
  set ζ := cexp (2 * π * Complex.I / p) with hζ
  have h1 : ∀ j : Fin p, HasSum (fun m ↦ (p : ℂ)⁻¹ * (a m * (w * ζ ^ (j : ℕ)) ^ m))
      ((p : ℂ)⁻¹ * f (alpha p (j : ℕ) • τ)) := fun j ↦ by
    have := ModularForm.hasSum_qExpansion (h := 1) f one_pos one_mem_strictPeriods_SL
      (alpha p (j : ℕ) • τ)
    rw [qParam_alpha_smul] at this
    exact this.mul_left _
  have h2 := hasSum_sum (s := Finset.univ) (fun j _ ↦ h1 j)
  rw [← Finset.mul_sum] at h2
  have h3 : (fun m ↦ ∑ j : Fin p, (p : ℂ)⁻¹ * (a m * (w * ζ ^ (j : ℕ)) ^ m)) =
      fun m ↦ if p ∣ m then a m * w ^ m else 0 := by
    ext m
    have : ∑ j : Fin p, (p : ℂ)⁻¹ * (a m * (w * ζ ^ (j : ℕ)) ^ m) =
        (p : ℂ)⁻¹ * a m * w ^ m * ∑ j : Fin p, ζ ^ ((j : ℕ) * m) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow, ← pow_mul]
      ring
    rw [this, hζ, sum_exp_pow]
    split_ifs
    · field_simp
    · simp
  rw [h3] at h2
  have hwp : w ^ p = 𝕢 1 (τ : ℂ) := exp_div_pow p τ
  have h4 := ((mul_left_injective_nat p).hasSum_iff
    (f := fun m ↦ if p ∣ m then a m * w ^ m else 0) (fun n hn ↦ ?_)).mpr h2
  · convert h4 using 1
    ext n
    simp only [Function.comp_apply, dvd_mul_right, ↓reduceIte, pow_mul, hwp, ha]
  · have : ¬ p ∣ n := by
      rintro ⟨m, rfl⟩
      exact hn ⟨m, rfl⟩
    simp [this]

/-- **The `q`-expansion of `T_p`** (classical normalisation): for a prime `p` and
`f ∈ M_k(SL₂(ℤ))`, the `n`-th `q`-expansion coefficient of `heckeT p f` is
`a(p n) + p^(k-1) · a(n / p) · [p ∣ n]`, where `a = (qExpansion 1 f).coeff`. -/
theorem heckeT_qExpansion_coeff (f : ModularForm 𝒮ℒ k) (n : ℕ) :
    (qExpansion 1 (heckeT p f)).coeff n = (qExpansion 1 f).coeff (p * n) +
      (p : ℂ) ^ (k - 1) * if p ∣ n then (qExpansion 1 f).coeff (n / p) else 0 := by
  refine (ModularFormClass.qExpansion_coeff_unique (c := fun n ↦ (qExpansion 1 f).coeff (p * n) +
      (p : ℂ) ^ (k - 1) * if p ∣ n then (qExpansion 1 f).coeff (n / p) else 0)
    one_pos one_mem_strictPeriods_SL (fun τ ↦ ?_) n).symm
  rw [heckeT_apply]
  convert (hasSum_gR_term p f τ).add (hasSum_alpha_term p f τ) using 1
  · ext m
    simp only [smul_eq_mul]
    ring

end ConjRes.ModularHecke
