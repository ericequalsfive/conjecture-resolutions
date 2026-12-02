import ConjRes.BoylanSwati.Modular.EsymmForms
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-!
# The level-one identities for the elementary symmetric functions of the conjugates

`esymmIdentity : EsymmIdentity`: for all `τ ∈ ℍ` and `r ≤ 20`,

  `e_r(G τ) = Σ_{a ≤ r} c_{r,a} E₄(τ)^{3(r-a)} Δ(τ)^a`,

where `G τ` are the 20 conjugates `19¹² Δ(19τ)`, `Δ((τ + j)/19)` (`j < 19`) and the `c_{r,a}` are
the integers `cCoef r a` of `ConjRes.BoylanSwati.Modular.Interface`.

Proof (strong induction on `r`):
* Newton's identities (`MvPolynomial.mul_esymm_eq_sum`, evaluated at `G τ`): `newton_G`,
  `r e_r = (-1)^(r+1) Σ_{a<r} (-1)^a e_a P_{r-a}` with `P_k τ = Σᵢ (G τ i)^k = 19 T₁₉(Δ^k)(τ)`;
* by induction `e_a = Bfun a` for `a < r`, and `Ffun_eq_zero` (Sturm bound in weight `12 r`,
  `ConjRes.BoylanSwati.Modular.EsymmForms`) says `r Bfun r = (-1)^(r+1) Σ_{a<r} (-1)^a Bfun a P_{r-a}`.
-/

namespace ConjRes.BoylanSwati.Modular

open UpperHalfPlane ModularForm EisensteinSeries Finset
open scoped MatrixGroups ModularForm

theorem sum_filter_antidiagonal_lt {M : Type*} [AddCommMonoid M] (r : ℕ) (f : ℕ × ℕ → M) :
    ∑ p ∈ antidiagonal r with p.1 < r, f p = ∑ a ∈ range r, f (a, r - a) := by
  rw [sum_filter, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ]
  simp only [lt_irrefl, ite_false, add_zero]
  exact sum_congr rfl fun a ha => by simp [mem_range.1 ha]

theorem aeval_psum_G (τ : ℍ) (n : ℕ) :
    MvPolynomial.aeval (G τ) (MvPolynomial.psum (Option (Fin 19)) ℂ n) = Pfun n τ := by
  simp [MvPolynomial.psum, Pfun]

/-- **Newton's identities** for the 20 conjugates `G τ i`. -/
theorem newton_G (τ : ℍ) (r : ℕ) :
    (r : ℂ) * (Multiset.map (G τ) univ.val).esymm r =
      (-1) ^ (r + 1) * ∑ a ∈ range r,
        (-1) ^ a * ((Multiset.map (G τ) univ.val).esymm a * Pfun (r - a) τ) := by
  have h := congrArg (MvPolynomial.aeval (R := ℂ) (G τ))
    (MvPolynomial.mul_esymm_eq_sum (Option (Fin 19)) ℂ r)
  simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum,
    MvPolynomial.aeval_esymm_eq_multiset_esymm, aeval_psum_G] at h
  rw [h, sum_filter_antidiagonal_lt]
  simp only [mul_assoc]

/-- `e_r(G τ) = Σ_{a ≤ r} c_{r,a} E₄(τ)^{3(r-a)} Δ(τ)^a` for `r ≤ 20`. -/
theorem esymm_eq_Bfun : ∀ r : ℕ, r ≤ 20 → ∀ τ : ℍ,
    (Multiset.map (G τ) univ.val).esymm r = Bfun r τ := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro hr τ
    rcases Nat.eq_zero_or_pos r with rfl | hr1
    · have h00 : cCoef 0 0 = 1 := rfl
      simp [Bfun, h00]
    · have hF := congrFun (Ffun_eq_zero hr1 hr) τ
      have hN := newton_G τ r
      have hsum : ∑ a ∈ range r,
            (-1) ^ a * ((Multiset.map (G τ) univ.val).esymm a * Pfun (r - a) τ) =
          ∑ a ∈ range r, (-1) ^ a * (Bfun a τ * Pfun (r - a) τ) :=
        sum_congr rfl fun a ha => by
          have ha' := mem_range.1 ha
          rw [ih a ha' (by omega) τ]
      rw [hsum] at hN
      have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr1.ne'
      apply mul_left_cancel₀ hr0
      rw [hN]
      simp only [Ffun, Pi.zero_apply] at hF
      linear_combination -hF

/-- **The level-one identities** `e_r(G τ) = Σ_{a ≤ r} c_{r,a} E₄(τ)^{3(r-a)} Δ(τ)^a`
(`r ≤ 20`). -/
theorem esymmIdentity : EsymmIdentity := fun τ r hr => esymm_eq_Bfun r hr τ

end ConjRes.BoylanSwati.Modular
