import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Trace.Defs

/-!
# Traces in `AdjoinRoot g` for a monic polynomial `g` (general lemmas)

For a monic `g ∈ R[X]` of degree `d` over a commutative ring `R`, with the power basis
`1, θ, …, θ^{d-1}` (`θ = root g`) and coordinates `modByMonicHom` (`x = mk g r`, `deg r < d`):

* `trace_eq_sum`: `Tr(x) = Σ_{i<d} [X^i] (x θ^i mod g)`;
* `trace_mk_map`: base change of the trace along a ring hom `φ : R →+* S`:
  `φ (Tr_R (mk g f)) = Tr_S (mk (g.map φ) (f.map φ))`;
* `modByMonicHom_mul_root`: the coordinates of `x θ` are `X r - r_{d-1} g` (multiplication by
  `θ` is the companion shift);
* `trace_eq_of_algEquiv'`: the trace is invariant under algebra isomorphisms.
-/

namespace ConjRes.BoylanSwati.Core

open Polynomial AdjoinRoot

section General

variable {R : Type*} [CommRing R] {g : R[X]}

theorem mk_modByMonicHom (hg : g.Monic) (x : AdjoinRoot g) : mk g (modByMonicHom hg x) = x :=
  mk_leftInverse hg x

theorem degree_modByMonicHom_lt [Nontrivial R] (hg : g.Monic) (x : AdjoinRoot g) :
    (modByMonicHom hg x).degree < g.degree := by
  obtain ⟨f, rfl⟩ := mk_surjective x
  rw [modByMonicHom_mk]
  exact degree_modByMonic_lt f hg

theorem coeff_modByMonicHom_eq_zero [Nontrivial R] (hg : g.Monic) (x : AdjoinRoot g) {l : ℕ}
    (hl : g.natDegree ≤ l) : (modByMonicHom hg x).coeff l = 0 := by
  apply coeff_eq_zero_of_degree_lt
  refine lt_of_lt_of_le (degree_modByMonicHom_lt hg x) ?_
  rw [degree_eq_natDegree hg.ne_zero]
  exact_mod_cast hl

/-- The trace in `AdjoinRoot g` in coordinates. -/
theorem trace_eq_sum (hg : g.Monic) (x : AdjoinRoot g) :
    Algebra.trace R (AdjoinRoot g) x =
      ∑ i ∈ Finset.range g.natDegree, (modByMonicHom hg (x * root g ^ i)).coeff i := by
  classical
  rw [Algebra.trace_eq_matrix_trace (powerBasis' hg).basis, Matrix.trace]
  rw [← Fin.sum_univ_eq_sum_range (fun i => (modByMonicHom hg (x * root g ^ i)).coeff i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, PowerBasis.coe_basis]
  rfl

theorem trace_mk_eq_sum (hg : g.Monic) (f : R[X]) :
    Algebra.trace R (AdjoinRoot g) (mk g f) =
      ∑ i ∈ Finset.range g.natDegree, ((f * X ^ i) %ₘ g).coeff i := by
  rw [trace_eq_sum hg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mk_X, ← map_pow, ← map_mul, modByMonicHom_mk]

/-- Base change of the trace of `mk g f` along a ring homomorphism. -/
theorem trace_mk_map {S : Type*} [CommRing S] [Nontrivial S] (φ : R →+* S) (hg : g.Monic)
    (f : R[X]) :
    φ (Algebra.trace R (AdjoinRoot g) (mk g f)) =
      Algebra.trace S (AdjoinRoot (g.map φ)) (mk (g.map φ) (f.map φ)) := by
  rw [trace_mk_eq_sum hg, trace_mk_eq_sum (hg.map φ), map_sum, hg.natDegree_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Polynomial.coeff_map, Polynomial.map_modByMonic φ hg, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X]

/-- Multiplication by the root in coordinates: the companion shift. -/
theorem modByMonicHom_mul_root [Nontrivial R] (hg : g.Monic) (hd : 0 < g.natDegree)
    (x : AdjoinRoot g) :
    AdjoinRoot.modByMonicHom hg (x * root g) =
      X * AdjoinRoot.modByMonicHom hg x
        - C ((AdjoinRoot.modByMonicHom hg x).coeff (g.natDegree - 1)) * g := by
  set r := AdjoinRoot.modByMonicHom hg x with hr
  have hx : x = mk g r := (mk_modByMonicHom hg x).symm
  have hdeg : r.degree < g.degree := degree_modByMonicHom_lt hg x
  set c := r.coeff (g.natDegree - 1)
  rw [hx, ← mk_X, ← map_mul, modByMonicHom_mk]
  refine (div_modByMonic_unique (f := r * X) (C c) (X * r - C c * g) hg ⟨by ring, ?_⟩).2
  rw [degree_eq_natDegree hg.ne_zero, degree_lt_iff_coeff_zero]
  intro m hm
  have hm' : g.natDegree ≤ m := by exact_mod_cast hm
  have hrm : ∀ n, g.natDegree ≤ n → r.coeff n = 0 := fun n hn =>
    coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hdeg
      (by rw [degree_eq_natDegree hg.ne_zero]; exact_mod_cast hn))
  rw [coeff_sub, coeff_C_mul, ← pow_one (X : R[X]), coeff_X_pow_mul']
  rcases Nat.eq_or_lt_of_le hm' with h | h
  · subst h
    rw [if_pos (by omega), hg.coeff_natDegree, mul_one, sub_self]
  · rw [if_pos (by omega), hrm (m - 1) (by omega), coeff_eq_zero_of_natDegree_lt h, mul_zero,
      sub_zero]

/-- The trace is invariant under algebra isomorphisms (as `Algebra.trace_eq_of_algEquiv`, which
lives in a heavier module). -/
theorem trace_eq_of_algEquiv' {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] (e : B ≃ₐ[A] C) (x : B) :
    Algebra.trace A C (e x) = Algebra.trace A B x := by
  simp_rw [Algebra.trace_apply, ← LinearMap.trace_conj' _ e.toLinearEquiv]
  congr
  ext
  simp

end General

end ConjRes.BoylanSwati.Core
