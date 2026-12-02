import ConjRes.ModularBridge.EtaSeries
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# The `q`-expansion of the discriminant `Δ`

Main result:

* `qExpansion_discriminant`: `qExpansion 1 CuspForm.discriminant` is the image in `ℂ⟦q⟧` of the
  integer power series `deltaZ = X * etaProd ℤ 1 ^ 24 = q ∏_{n ≥ 1} (1 - qⁿ)²⁴`.

Route: `discriminant_eq_q_prod` (Mathlib) writes `Δ(τ) = q ∏' (1 - q^{n+1})²⁴`;
`hasProd_eulerFunction` (analytic pentagonal theorem) identifies `∏' (1 - q^{n+1})` with the Euler
function `Σ pₙ qⁿ` (`pₙ` the coefficients of `pentagonalSeries`); a Cauchy-product argument
(`absConvAt_mul`) evaluates `X * pentagonalSeries ^ 24` at `q`; `etaProd_one_eq_pentagonalSeries`
(formal pentagonal theorem) identifies the coefficients; and `qExpansion_coeff_unique` concludes.
-/

namespace ConjRes.ModularBridge

open PowerSeries UpperHalfPlane ModularForm Pentagonal

/-! ### Evaluating absolutely convergent power series -/

/-- The power series `f` converges absolutely at `q`. -/
def AbsConvAt (f : PowerSeries ℂ) (q : ℂ) : Prop :=
  Summable fun n => ‖coeff n f * q ^ n‖

/-- The value `Σ aₙ qⁿ` of a power series at `q` (meaningful under `AbsConvAt f q`). -/
noncomputable def evalAt (f : PowerSeries ℂ) (q : ℂ) : ℂ :=
  ∑' n, coeff n f * q ^ n

theorem AbsConvAt.hasSum {f : PowerSeries ℂ} {q : ℂ} (hf : AbsConvAt f q) :
    HasSum (fun n => coeff n f * q ^ n) (evalAt f q) :=
  (Summable.of_norm hf).hasSum

/-- Power series supported in a single degree. -/
theorem absConvAt_of_single {f : PowerSeries ℂ} (q : ℂ) (b : ℕ)
    (h : ∀ n, n ≠ b → coeff n f = 0) :
    AbsConvAt f q ∧ evalAt f q = coeff b f * q ^ b := by
  refine ⟨(hasSum_single b fun n hn => by simp [h n hn]).summable, ?_⟩
  exact (hasSum_single b fun n hn => by simp [h n hn]).tsum_eq

theorem absConvAt_one (q : ℂ) : AbsConvAt 1 q ∧ evalAt 1 q = 1 := by
  obtain ⟨h1, h2⟩ := absConvAt_of_single (f := 1) q 0 fun n hn => by simp [coeff_one, hn]
  exact ⟨h1, by simpa using h2⟩

theorem absConvAt_X (q : ℂ) : AbsConvAt X q ∧ evalAt X q = q := by
  obtain ⟨h1, h2⟩ := absConvAt_of_single (f := X) q 1 fun n hn => by simp [coeff_X, hn]
  exact ⟨h1, by simpa using h2⟩

/-- Cauchy product: absolute convergence is stable under products, and evaluation is
multiplicative. -/
theorem absConvAt_mul {f g : PowerSeries ℂ} {q : ℂ} (hf : AbsConvAt f q) (hg : AbsConvAt g q) :
    AbsConvAt (f * g) q ∧ evalAt (f * g) q = evalAt f q * evalAt g q := by
  have key : ∀ n, coeff n (f * g) * q ^ n =
      ∑ kl ∈ Finset.antidiagonal n, (coeff kl.1 f * q ^ kl.1) * (coeff kl.2 g * q ^ kl.2) := by
    intro n
    rw [coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    rw [Finset.mem_antidiagonal] at hkl
    rw [← hkl, pow_add]
    ring
  refine ⟨?_, ?_⟩
  · show Summable fun n => ‖coeff n (f * g) * q ^ n‖
    simp_rw [key]
    exact summable_norm_sum_mul_antidiagonal_of_summable_norm
      (f := fun n => coeff n f * q ^ n) (g := fun n => coeff n g * q ^ n) hf hg
  · show ∑' n, coeff n (f * g) * q ^ n =
      (∑' n, coeff n f * q ^ n) * ∑' n, coeff n g * q ^ n
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (f := fun n => coeff n f * q ^ n) (g := fun n => coeff n g * q ^ n) hf hg]
    simp_rw [key]

theorem absConvAt_pow {f : PowerSeries ℂ} {q : ℂ} (hf : AbsConvAt f q) (k : ℕ) :
    AbsConvAt (f ^ k) q ∧ evalAt (f ^ k) q = evalAt f q ^ k := by
  induction k with
  | zero => simpa using absConvAt_one q
  | succ k ih =>
    obtain ⟨h1, h2⟩ := absConvAt_mul ih.1 hf
    exact ⟨by rwa [pow_succ], by rw [pow_succ, h2, ih.2, pow_succ]⟩

/-- The pentagonal series converges absolutely on the unit disc, to the Euler function. -/
theorem absConvAt_pentagonalSeries {q : ℂ} (hq : ‖q‖ < 1) :
    AbsConvAt (pentagonalSeries ℂ) q ∧ evalAt (pentagonalSeries ℂ) q = eulerFunction q := by
  refine ⟨?_, rfl⟩
  refine (summable_geometric_of_lt_one (norm_nonneg q) hq).of_nonneg_of_le
    (fun n => norm_nonneg _) fun n => ?_
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn
    rw [PowerSeries.coeff_pentagonalSeries_pentagonal, norm_mul, norm_pow]
    have : ‖((k.negOnePow : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or k.negOnePow with h | h <;> simp [h]
    rw [this, one_mul]
  · simp [PowerSeries.coeff_pentagonalSeries_eq_zero ℂ hn]

/-- The complex image of `deltaZ` converges absolutely on the unit disc, to
`q · (∏' (1 - q^{n+1}))²⁴`. -/
theorem absConvAt_deltaZ {q : ℂ} (hq : ‖q‖ < 1) :
    AbsConvAt (PowerSeries.map (Int.castRingHom ℂ) deltaZ) q ∧
      evalAt (PowerSeries.map (Int.castRingHom ℂ) deltaZ) q =
        q * ∏' n : ℕ, (1 - q ^ (n + 1)) ^ 24 := by
  rw [map_deltaZ, etaProd_one_eq_pentagonalSeries]
  obtain ⟨hP, hPv⟩ := absConvAt_pentagonalSeries hq
  obtain ⟨hP24, hP24v⟩ := absConvAt_pow hP 24
  obtain ⟨hXP, hXPv⟩ := absConvAt_mul (absConvAt_X q).1 hP24
  refine ⟨hXP, ?_⟩
  rw [hXPv, hP24v, hPv, (absConvAt_X q).2, ((hasProd_eulerFunction hq).pow 24).tprod_eq]

/-- The cusp function of `Δ` on the unit disc is the sum of the integer series `deltaZ`. -/
theorem cuspFunction_discriminant_eq {q : ℂ} (hq : ‖q‖ < 1) :
    cuspFunction 1 ModularForm.discriminant q =
      evalAt (PowerSeries.map (Int.castRingHom ℂ) deltaZ) q := by
  rw [(absConvAt_deltaZ hq).2]
  exact discriminant_cuspFunction_eqOn (mem_ball_zero_iff.2 hq)

theorem hasSum_cuspFunction_discriminant {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n => coeff n (PowerSeries.map (Int.castRingHom ℂ) deltaZ) * q ^ n)
      (cuspFunction 1 ModularForm.discriminant q) := by
  rw [cuspFunction_discriminant_eq hq]
  exact (absConvAt_deltaZ hq).1.hasSum

/-! ### The `q`-expansion of `Δ` -/

/-- `Δ(τ) = Σ cₙ qⁿ` with `cₙ` the coefficients of `deltaZ`, for every `τ ∈ ℍ`. -/
theorem hasSum_discriminant (τ : ℍ) :
    HasSum (fun m => coeff m (PowerSeries.map (Int.castRingHom ℂ) deltaZ) •
        Function.Periodic.qParam 1 τ ^ m)
      (CuspForm.discriminant τ) := by
  have hq : ‖Function.Periodic.qParam 1 (τ : ℂ)‖ < 1 :=
    Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos
  obtain ⟨h1, h2⟩ := absConvAt_deltaZ hq
  have h := h1.hasSum
  rw [h2] at h
  simpa only [smul_eq_mul, CuspForm.coe_discriminant, discriminant_eq_q_prod, eta_q] using h

/-- **The `q`-expansion of `Δ` is `q ∏ (1 - qⁿ)²⁴`, with integer coefficients**:
`qExpansion 1 Δ` is the image of the integer series `deltaZ = X * etaProd ℤ 1 ^ 24`. -/
theorem qExpansion_discriminant :
    qExpansion 1 CuspForm.discriminant = PowerSeries.map (Int.castRingHom ℂ) deltaZ := by
  ext m
  exact (ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL
    hasSum_discriminant m).symm

/-- The same for the function `ModularForm.discriminant : ℍ → ℂ`. -/
theorem qExpansion_discriminant_fun :
    qExpansion 1 ModularForm.discriminant = PowerSeries.map (Int.castRingHom ℂ) deltaZ :=
  qExpansion_discriminant

/-- Coefficientwise form: `(qExpansion 1 Δ).coeff n = τ(n) ∈ ℤ`. -/
theorem qExpansion_discriminant_coeff (n : ℕ) :
    (qExpansion 1 CuspForm.discriminant).coeff n = ((coeff n deltaZ : ℤ) : ℂ) := by
  rw [qExpansion_discriminant, coeff_map, eq_intCast]

end ConjRes.ModularBridge
