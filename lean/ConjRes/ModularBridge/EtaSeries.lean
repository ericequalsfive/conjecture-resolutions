import ConjRes.BoylanSwati.Certificate
import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Integer `q`-series of `Δ` and `E₄`, and their reductions mod 5 (purely algebraic part)

This file contains no analysis. It works with the coefficientwise definition
`ConjRes.BoylanSwati.etaProd R k = ∏_{i ≥ 1} (1 - q^{k i})` (`Certificate.lean`) and proves:

* `coeff_etaProd_eq` / `coeff_prod_range_stable`: the `n`-th coefficient of `etaProd R k` is the
  `n`-th coefficient of any finite product `∏_{i < N} (1 - X^{k(i+1)})` with `N ≥ n` (`k ≥ 1`);
* `map_etaProd`: `etaProd` commutes with `PowerSeries.map` along any ring hom;
* `etaProd_one_eq_pentagonalSeries`: `etaProd R 1 = PowerSeries.pentagonalSeries R` (Euler's
  pentagonal number theorem, via Mathlib's `coeff_prod_one_sub_X_pow_eventually_eq`);
* `deltaZ := X * etaProd ℤ 1 ^ 24 ∈ ℤ⟦q⟧` (the integer `q`-expansion of `Δ`, see
  `ConjRes.ModularBridge.QExpDelta`) and `map_deltaZ_zmod5 : deltaZ mod 5 = deltaT`;
* `E4Z := 1 + 240 Σ σ₃(n) qⁿ ∈ ℤ⟦q⟧` (the integer `q`-expansion of `E₄`, see
  `ConjRes.ModularBridge.QExpE4`) and `map_E4Z_zmod5 : E4Z mod 5 = 1`.
-/

namespace ConjRes.ModularBridge

open PowerSeries ConjRes.BoylanSwati

section general

variable {R : Type*} [CommRing R]

/-- Multiplying by `1 - X^m` with `n < m` does not change the `n`-th coefficient. -/
theorem coeff_mul_one_sub_X_pow_of_lt (f : PowerSeries R) {n m : ℕ} (h : n < m) :
    coeff n (f * (1 - X ^ m)) = coeff n f := by
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', ite_eq_right (by omega), sub_zero]

/-- Stability of the coefficients of the finite products `∏_{i < N} (1 - X^{k(i+1)})`. -/
theorem coeff_prod_range_stable (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    ∀ N, n ≤ N → coeff n (∏ i ∈ Finset.range N, (1 - X ^ (k * (i + 1)) : PowerSeries R)) =
      coeff n (∏ i ∈ Finset.range n, (1 - X ^ (k * (i + 1)) : PowerSeries R)) := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => rfl
  | succ N hN ih =>
    rw [Finset.prod_range_succ, coeff_mul_one_sub_X_pow_of_lt _ (by nlinarith), ih]

/-- The `n`-th coefficient of `etaProd R k` is that of any long enough finite product. -/
theorem coeff_etaProd_eq (k : ℕ) (hk : 1 ≤ k) (n N : ℕ) (hN : n ≤ N) :
    coeff n (etaProd R k) =
      coeff n (∏ i ∈ Finset.range N, (1 - X ^ (k * (i + 1)) : PowerSeries R)) := by
  rw [coeff_prod_range_stable k hk n N hN]
  simp [etaProd]

/-- `etaProd` commutes with base change along ring homomorphisms. -/
theorem map_etaProd {S : Type*} [CommRing S] (f : R →+* S) (k : ℕ) :
    PowerSeries.map f (etaProd R k) = etaProd S k := by
  ext n
  simp only [etaProd, coeff_map, coeff_mk]
  rw [← coeff_map, map_prod]
  simp

/-- **Euler's pentagonal number theorem** for the coefficientwise product:
`∏_{n ≥ 1} (1 - qⁿ) = Σ_k (-1)^k q^{k(3k-1)/2}` in `R⟦q⟧`. -/
theorem etaProd_one_eq_pentagonalSeries : etaProd R 1 = pentagonalSeries R := by
  ext n
  have hev := (Filter.tendsto_finset_range.eventually
    (coeff_prod_one_sub_X_pow_eventually_eq R n)).and (Filter.eventually_ge_atTop n)
  obtain ⟨N, hN, hnN⟩ := hev.exists
  rw [coeff_etaProd_eq 1 le_rfl n N hnN, ← hN]
  simp

end general

/-! ### The integer series of `Δ` -/

/-- `Δ = q ∏_{n ≥ 1} (1 - qⁿ)²⁴` as an integer power series. -/
noncomputable def deltaZ : PowerSeries ℤ := X * etaProd ℤ 1 ^ 24

/-- Base change of `deltaZ` to any commutative ring. -/
theorem map_deltaZ {S : Type*} [CommRing S] (f : ℤ →+* S) :
    PowerSeries.map f deltaZ = X * etaProd S 1 ^ 24 := by
  simp [deltaZ, map_etaProd]

/-- **Reduction of `Δ` mod 5**: the image of `deltaZ` in `𝔽₅⟦q⟧` is `Δ̃ = deltaT`. -/
theorem map_deltaZ_zmod5 : PowerSeries.map (Int.castRingHom (ZMod 5)) deltaZ = deltaT := by
  rw [map_deltaZ]
  rfl

theorem coeff_zero_etaProd {R : Type*} [CommRing R] (k : ℕ) : coeff 0 (etaProd R k) = 1 := by
  simp [etaProd]

/-- `q ∏ (1 - qⁿ)²⁴ = q + O(q²)` over any commutative ring. -/
theorem coeff_X_mul_etaProd_pow {R : Type*} [CommRing R] :
    coeff 0 (X * etaProd R 1 ^ 24) = 0 ∧ coeff 1 (X * etaProd R 1 ^ 24) = 1 := by
  refine ⟨coeff_zero_X_mul _, ?_⟩
  rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply,
    map_pow, ← coeff_zero_eq_constantCoeff_apply, coeff_zero_etaProd, one_pow]

theorem coeff_zero_deltaZ : coeff 0 deltaZ = 0 := coeff_X_mul_etaProd_pow.1

theorem coeff_one_deltaZ : coeff 1 deltaZ = 1 := coeff_X_mul_etaProd_pow.2

theorem coeff_zero_deltaT : coeff 0 deltaT = 0 := coeff_X_mul_etaProd_pow.1

theorem coeff_one_deltaT : coeff 1 deltaT = 1 := coeff_X_mul_etaProd_pow.2

/-- `deltaZ` via the pentagonal series. -/
theorem deltaZ_eq_pentagonal : deltaZ = X * pentagonalSeries ℤ ^ 24 := by
  rw [deltaZ, etaProd_one_eq_pentagonalSeries]

/-! ### The integer series of `E₄` -/

open ArithmeticFunction in
/-- `E₄ = 1 + 240 Σ_{n ≥ 1} σ₃(n) qⁿ` as an integer power series. -/
noncomputable def E4Z : PowerSeries ℤ :=
  PowerSeries.mk fun n => if n = 0 then 1 else 240 * (sigma 3 n : ℤ)

open ArithmeticFunction in
theorem coeff_E4Z (n : ℕ) : coeff n E4Z = if n = 0 then 1 else 240 * (sigma 3 n : ℤ) := by
  simp [E4Z]

/-- **`E₄ ≡ 1 (mod 5)`** at the level of integer `q`-series. -/
theorem map_E4Z_zmod5 : PowerSeries.map (Int.castRingHom (ZMod 5)) E4Z = 1 := by
  ext n
  rw [coeff_map, coeff_E4Z, coeff_one]
  split_ifs with h
  · simp
  · have h240 : ((240 : ℤ) : ZMod 5) = 0 := by decide
    simp only [eq_intCast, Int.cast_mul, h240, zero_mul]

/-- All coefficients of `E4Z` other than the constant one are divisible by `240`, hence by `5`. -/
theorem five_dvd_coeff_E4Z (n : ℕ) (hn : n ≠ 0) : (5 : ℤ) ∣ coeff n E4Z := by
  rw [coeff_E4Z, ite_eq_right hn]
  exact Dvd.dvd.mul_right (by norm_num) _

end ConjRes.ModularBridge
