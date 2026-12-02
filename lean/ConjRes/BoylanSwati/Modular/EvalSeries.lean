import ConjRes.ModularBridge.QExpDelta
import Mathlib.NumberTheory.ModularForms.QExpansion

/-!
# Evaluating absolutely convergent power series

Built on `AbsConvAt` / `evalAt` of `ConjRes.ModularBridge.QExpDelta`:

* `absConvSubring q`: the power series over `ℂ` converging absolutely at `q` form a subring of
  `ℂ⟦X⟧`, and `evalHom q : absConvSubring q →+* ℂ` (evaluation at `q`) is a ring hom (Cauchy
  product, `absConvAt_mul`);
* `absConvAt_of_hasSum`: in `ℂ` (finite-dimensional over `ℝ`) a convergent power series is
  absolutely convergent, with value its sum;
* `hasSum_dilate`: the power series `g = f(X^p)` converges at `q` to the value of `f` at `q^p`;
* `coeff_eq_zero_of_hasSum_zero`: uniqueness of `q`-expansions — if `Σ cₘ qᵐ = 0` for every
  `q = e^{2πiτ}`, `τ ∈ ℍ`, then `c = 0` (Mathlib's `ModularFormClass.qExpansion_coeff_unique`
  applied to the zero modular form).
-/

namespace ConjRes.BoylanSwati.Modular

open PowerSeries UpperHalfPlane ModularForm ConjRes.ModularBridge
open scoped MatrixGroups

local notation "𝕢" => Function.Periodic.qParam

/-! ### The subring of absolutely convergent series and evaluation -/

theorem absConvAt_zero (q : ℂ) : AbsConvAt 0 q := by
  simp only [AbsConvAt, map_zero, zero_mul, norm_zero]
  exact summable_zero

theorem evalAt_zero (q : ℂ) : evalAt 0 q = 0 := by
  simp [evalAt]

theorem absConvAt_add {f g : PowerSeries ℂ} {q : ℂ} (hf : AbsConvAt f q) (hg : AbsConvAt g q) :
    AbsConvAt (f + g) q ∧ evalAt (f + g) q = evalAt f q + evalAt g q := by
  refine ⟨?_, ?_⟩
  · refine (Summable.add hf hg).of_nonneg_of_le (fun n => norm_nonneg _) fun n => ?_
    rw [map_add, add_mul]
    exact norm_add_le _ _
  · show ∑' n, coeff n (f + g) * q ^ n = ∑' n, coeff n f * q ^ n + ∑' n, coeff n g * q ^ n
    simp_rw [map_add, add_mul]
    exact (Summable.of_norm hf).tsum_add (Summable.of_norm hg)

theorem absConvAt_neg {f : PowerSeries ℂ} {q : ℂ} (hf : AbsConvAt f q) :
    AbsConvAt (-f) q ∧ evalAt (-f) q = -evalAt f q := by
  refine ⟨?_, ?_⟩
  · simpa only [AbsConvAt, map_neg, neg_mul, norm_neg] using hf
  · show ∑' n, coeff n (-f) * q ^ n = -∑' n, coeff n f * q ^ n
    simp_rw [map_neg, neg_mul]
    exact tsum_neg

/-- The subring of `ℂ⟦X⟧` of power series converging absolutely at `q`. -/
noncomputable def absConvSubring (q : ℂ) : Subring (PowerSeries ℂ) where
  carrier := {f | AbsConvAt f q}
  mul_mem' hf hg := (absConvAt_mul hf hg).1
  one_mem' := (absConvAt_one q).1
  add_mem' hf hg := (absConvAt_add hf hg).1
  zero_mem' := absConvAt_zero q
  neg_mem' hf := (absConvAt_neg hf).1

theorem mem_absConvSubring {f : PowerSeries ℂ} {q : ℂ} :
    f ∈ absConvSubring q ↔ AbsConvAt f q :=
  Iff.rfl

/-- Evaluation at `q`, as a ring hom on the series converging absolutely at `q`. -/
noncomputable def evalHom (q : ℂ) : absConvSubring q →+* ℂ where
  toFun f := evalAt f q
  map_one' := (absConvAt_one q).2
  map_mul' f g := (absConvAt_mul f.2 g.2).2
  map_zero' := evalAt_zero q
  map_add' f g := (absConvAt_add f.2 g.2).2

theorem evalHom_apply (q : ℂ) (f : absConvSubring q) : evalHom q f = evalAt f q :=
  rfl

/-! ### Convergent `q`-series are absolutely convergent -/

/-- A power series converging at `q ∈ ℂ` converges absolutely there (`ℂ` is finite-dimensional
over `ℝ`), and its value is the sum. -/
theorem absConvAt_of_hasSum {f : PowerSeries ℂ} {q v : ℂ}
    (h : HasSum (fun n => coeff n f * q ^ n) v) : AbsConvAt f q ∧ evalAt f q = v :=
  ⟨h.summable.norm, h.tsum_eq⟩

/-- **Dilation.** If `g = f(X^p)` (`p ≥ 1`) and `Σ fₘ (q^p)^m = v`, then `Σ gₙ qⁿ = v`. -/
theorem hasSum_dilate {f g : PowerSeries ℂ} {q v : ℂ} {p : ℕ} (hp : 0 < p)
    (hg : ∀ n, coeff n g = if p ∣ n then coeff (n / p) f else 0)
    (h : HasSum (fun m => coeff m f * (q ^ p) ^ m) v) :
    HasSum (fun n => coeff n g * q ^ n) v := by
  have hinj : Function.Injective (fun m : ℕ => p * m) :=
    fun a b hab => Nat.eq_of_mul_eq_mul_left hp hab
  rw [← hinj.hasSum_iff]
  · convert h using 1
    ext m
    simp only [Function.comp_apply, hg, dvd_mul_right, ↓reduceIte,
      Nat.mul_div_cancel_left m hp, pow_mul]
  · intro n hn
    have : ¬ p ∣ n := by
      rintro ⟨m, rfl⟩
      exact hn ⟨m, rfl⟩
    simp [hg, this]

/-! ### Uniqueness of `q`-expansions -/

/-- **Uniqueness of `q`-expansions.** If `Σ cₘ qᵐ` converges to `0` at every `q = e^{2πiτ}`
(`τ ∈ ℍ`), then all `cₘ` vanish. (Both `c` and `0` are `q`-expansions of the zero modular form.) -/
theorem coeff_eq_zero_of_hasSum_zero (c : ℕ → ℂ)
    (hc : ∀ τ : ℍ, HasSum (fun m => c m • 𝕢 1 (τ : ℂ) ^ m) 0) (m : ℕ) : c m = 0 := by
  have h1 := ModularFormClass.qExpansion_coeff_unique (c := c) (f := (0 : ModularForm 𝒮ℒ 0))
    one_pos one_mem_strictPeriods_SL (fun τ => by simpa using hc τ) m
  have h2 := ModularFormClass.qExpansion_coeff_unique (c := fun _ => 0)
    (f := (0 : ModularForm 𝒮ℒ 0)) one_pos one_mem_strictPeriods_SL
    (fun τ => by simp) m
  rw [h1, ← h2]

end ConjRes.BoylanSwati.Modular
