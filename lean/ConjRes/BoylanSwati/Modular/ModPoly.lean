import ConjRes.BoylanSwati.Modular.Interface

/-!
# The polynomial `Ψ(e, d, d₁₉) = Σ_r (-1)^r e_r · (19¹² d₁₉)^{20-r}` and its reduction mod 5

* `modPoly e d d19 = Σ_{r ≤ 20} (-1)^r (Σ_{a ≤ r} c_{r,a} e^{3(r-a)} d^a) (19¹² d₁₉)^{20-r}` in any
  commutative ring; `map_modPoly`: ring homs commute with `modPoly`.
  With `e = E₄(τ)`, `d = Δ(τ)`, `d₁₉ = Δ(19τ)` and `EsymmIdentity`, the inner sums are the
  elementary symmetric functions `e_r` of the 20 conjugates `G τ i`, and `modPoly` is
  `∏ᵢ (Y - G τ i)` at `Y = G τ none` (Vieta), see `ConjRes.BoylanSwati.Modular.ModEqProof`.
* Kernel checks (`decide +kernel`, exact integer arithmetic on `cTable`, `eRows`):
  `cCoef_eq_zero_of_lt` (`c_{r,a} = 0` for `a > r`) and `cCoef_congr_int`
  (`(-1)^r c_{r,a} ≡ e_{a,20-r} (mod 5)` for all `r, a ≤ 20`; for `a > r` this says
  `e_{a,j} ≡ 0` for `a + j > 20`).
* `modPoly_one_eq`: over any `𝔽₅`-algebra, `modPoly 1 d d₁₉ = Σ_{j,i ≤ 20} e_{ij} d^i d₁₉^j`,
  the double sum of `ModEq19Prop` (using `19¹² = 1` in `𝔽₅`).
-/

namespace ConjRes.BoylanSwati.Modular

open ConjRes.BoylanSwati

/-! ### Kernel checks on the coefficient tables -/

/-- Kernel check: `c_{r,a} = 0` for `a > r` (rows of `cTable` have length `r + 1`). -/
theorem cCoef_eq_zero_of_lt : ∀ r < 21, ∀ a < 21, r < a → cCoef r a = 0 := by
  decide +kernel

/-- Kernel check: `(-1)^r c_{r,a} ≡ e_{a,20-r} (mod 5)` for all `r, a ≤ 20`. -/
theorem cCoef_congr_int : ∀ r < 21, ∀ a < 21,
    ((-1) ^ r * cCoef r a) % 5 = (eCoef a (20 - r) : ℤ) % 5 := by
  decide +kernel

/-- `(-1)^r c_{r,a} = e_{a,20-r}` in `𝔽₅`. -/
theorem cCoef_congr (r : ℕ) (hr : r < 21) (a : ℕ) (ha : a < 21) :
    (-1 : ZMod 5) ^ r * (cCoef r a : ZMod 5) = (eCoef a (20 - r) : ZMod 5) := by
  have h := cCoef_congr_int r hr a ha
  have h2 : (((-1) ^ r * cCoef r a : ℤ) : ZMod 5) = ((eCoef a (20 - r) : ℤ) : ZMod 5) :=
    (ZMod.intCast_eq_intCast_iff' _ _ 5).2 (by exact_mod_cast h)
  push_cast at h2
  exact h2

/-! ### The polynomial `Ψ` -/

/-- `Ψ(e, d, d₁₉) = Σ_{r ≤ 20} (-1)^r (Σ_{a ≤ r} c_{r,a} e^{3(r-a)} d^a) (19¹² d₁₉)^{20-r}`. -/
def modPoly {R : Type*} [CommRing R] (e d d19 : R) : R :=
  ∑ r ∈ Finset.range 21, (-1) ^ r *
    ((∑ a ∈ Finset.range (r + 1), (cCoef r a : R) * e ^ (3 * (r - a)) * d ^ a) *
      ((19 : R) ^ 12 * d19) ^ (20 - r))

/-- Ring homs commute with `modPoly`. -/
theorem map_modPoly {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (e d d19 : R) :
    φ (modPoly e d d19) = modPoly (φ e) (φ d) (φ d19) := by
  simp only [modPoly, map_sum, map_mul, map_pow, map_neg, map_one, map_intCast, map_ofNat]

/-- **Reduction mod 5.** Over any `𝔽₅`-algebra, with `e = 1`:
`Ψ(1, d, d₁₉) = Σ_{j ≤ 20} Σ_{i ≤ 20} e_{ij} d^i d₁₉^j`. -/
theorem modPoly_one_eq {R : Type*} [CommRing R] [Algebra (ZMod 5) R] (d d19 : R) :
    modPoly (1 : R) d d19 = ∑ j ∈ Finset.range 21, ∑ i ∈ Finset.range 21,
      (eCoef i j : ZMod 5) • (d ^ i * d19 ^ j) := by
  have h19 : (19 : R) ^ 12 = 1 := by
    have h : ((19 : ZMod 5) ^ 12) = 1 := by decide
    have := congrArg (algebraMap (ZMod 5) R) h
    rwa [map_pow, map_ofNat, map_one] at this
  unfold modPoly
  rw [← Finset.sum_range_reflect
    (fun j => ∑ i ∈ Finset.range 21, (eCoef i j : ZMod 5) • (d ^ i * d19 ^ j)) 21]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr' : r < 21 := Finset.mem_range.mp hr
  have e1 : 21 - 1 - r = 20 - r := by omega
  simp only [e1, h19, one_mul, one_pow, mul_one, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_subset (Finset.range_subset_range.2 (by omega : r + 1 ≤ 21))]
  · refine Finset.sum_congr rfl fun a ha => ?_
    have ha' : a < 21 := Finset.mem_range.mp ha
    have key := congrArg (algebraMap (ZMod 5) R) (cCoef_congr r hr' a ha')
    rw [map_mul, map_pow, map_neg, map_one, map_intCast, map_natCast] at key
    rw [Algebra.smul_def, map_natCast, ← key]
    ring
  · intro a ha hna
    have : r < a := by
      rw [Finset.mem_range] at ha hna
      omega
    rw [cCoef_eq_zero_of_lt r hr' a (Finset.mem_range.mp ha) this]
    simp

end ConjRes.BoylanSwati.Modular
