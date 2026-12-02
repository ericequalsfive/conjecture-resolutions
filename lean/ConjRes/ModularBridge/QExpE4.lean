import ConjRes.ModularBridge.EtaSeries
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion

/-!
# The `q`-expansion of `E₄`

Main results:

* `qExpansion_E₄`: `qExpansion 1 E₄` is the image in `ℂ⟦q⟧` of the integer power series
  `E4Z = 1 + 240 Σ_{n ≥ 1} σ₃(n) qⁿ` (from Mathlib's `EisensteinSeries.E_qExpansion_coeff` and
  `B₄ = -1/30`);
* `qExpansion_E₄_coeff_int`: all coefficients are integers;
* `E₄ ≡ 1 (mod 5)`: `map_E4Z_zmod5` (in `ConjRes.ModularBridge.EtaSeries`) and
  `five_dvd_qExpansion_E₄_coeff`.
-/

namespace ConjRes.ModularBridge

open PowerSeries UpperHalfPlane ModularForm EisensteinSeries ArithmeticFunction

theorem bernoulli_four_eq : bernoulli 4 = -1 / 30 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_four]

/-- **The `q`-expansion of `E₄` is `1 + 240 Σ σ₃(n) qⁿ`, with integer coefficients.** -/
theorem qExpansion_E₄ : qExpansion 1 E₄ = PowerSeries.map (Int.castRingHom ℂ) E4Z := by
  ext m
  rw [E_qExpansion_coeff _ ⟨2, rfl⟩, coeff_map, coeff_E4Z]
  split_ifs with h
  · simp
  · rw [bernoulli_four_eq]
    push_cast
    norm_num

/-- Coefficientwise form: `(qExpansion 1 E₄).coeff n ∈ ℤ`. -/
theorem qExpansion_E₄_coeff_int (n : ℕ) :
    (qExpansion 1 E₄).coeff n = ((coeff n E4Z : ℤ) : ℂ) := by
  rw [qExpansion_E₄, coeff_map, eq_intCast]

/-- `E₄ ≡ 1 (mod 5)`: every non-constant coefficient of `qExpansion 1 E₄` is `5` times an
integer, and the constant coefficient is `1`. -/
theorem five_dvd_qExpansion_E₄_coeff (n : ℕ) (hn : n ≠ 0) :
    ∃ a : ℤ, (qExpansion 1 E₄).coeff n = 5 * (a : ℂ) := by
  obtain ⟨a, ha⟩ := five_dvd_coeff_E4Z n hn
  exact ⟨a, by rw [qExpansion_E₄_coeff_int, ha]; push_cast; ring⟩

theorem qExpansion_E₄_coeff_zero : (qExpansion 1 E₄).coeff 0 = 1 := by
  rw [qExpansion_E₄_coeff_int, coeff_E4Z]
  simp

end ConjRes.ModularBridge
