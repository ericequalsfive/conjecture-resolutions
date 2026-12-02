import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Trace.Defs
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Trace in `AdjoinRoot P` as a sum over roots (general algebra)

Let `A` be a commutative ring, `P ∈ A[X]` monic of degree `n`, `φ : A →+* R` a ring hom into an
integral domain `R`, and `y₁, …, yₙ ∈ R` **pairwise distinct** roots of `P^φ`. Then for every
`x ∈ AdjoinRoot P`,

  `φ (Tr_{(AdjoinRoot P)/A} x) = Σᵢ evᵢ x`,  where `evᵢ = AdjoinRoot.lift φ yᵢ`.

In particular `φ (Tr (root P ^ k)) = Σᵢ yᵢ ^ k` (`trace_root_pow_eq_sum`).

Proof (no fraction field, no eigenvectors), for any power basis `1, g, …, g^{n-1}` of `S/A` and
ring homs `evᵢ : S → R` extending `φ` with pairwise distinct `yᵢ = evᵢ g`: let `L` be the matrix
of multiplication by `x` in the power basis, mapped by `φ`, and `V = (yᵢ^m)` the Vandermonde
matrix. Since `evᵢ z = Σ_m φ(repr z m) yᵢ^m`, we get `V L = D V` with `D = diag(evᵢ x)`. With
the adjugate, `det V · tr L = tr (adj V · V · L) = tr (V · adj V · D) = det V · tr D`, and
`det V ≠ 0` because the `yᵢ` are distinct and `R` is a domain.
-/

namespace ConjRes.BoylanSwati.Bridge

open Polynomial

variable {A R S : Type*} [CommRing A] [CommRing R] [CommRing S] [Algebra A S]

/-- `ev z = Σ_m φ(repr z m) · (ev g)^m` for a ring hom `ev : S →+* R` extending `φ`. -/
theorem hom_eq_sum_repr (pb : PowerBasis A S) (φ : A →+* R) (ev : S →+* R)
    (hev : ∀ a, ev (algebraMap A S a) = φ a) (z : S) :
    ev z = ∑ m : Fin pb.dim, φ (pb.basis.repr z m) * ev pb.gen ^ (m : ℕ) := by
  conv_lhs => rw [← pb.basis.sum_repr z]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Algebra.smul_def, map_mul, PowerBasis.coe_basis, map_pow, hev]

/-- **Trace = sum over distinct evaluations** (general power basis). -/
theorem trace_eq_sum_hom [IsDomain R] (pb : PowerBasis A S) (φ : A →+* R)
    (ev : Fin pb.dim → S →+* R) (hev : ∀ i a, ev i (algebraMap A S a) = φ a)
    (hinj : Function.Injective fun i => ev i pb.gen) (x : S) :
    φ (Algebra.trace A S x) = ∑ i, ev i x := by
  classical
  let y : Fin pb.dim → R := fun i => ev i pb.gen
  let L : Matrix (Fin pb.dim) (Fin pb.dim) R := (Algebra.leftMulMatrix pb.basis x).map φ
  let V : Matrix (Fin pb.dim) (Fin pb.dim) R := Matrix.vandermonde y
  let D : Matrix (Fin pb.dim) (Fin pb.dim) R := Matrix.diagonal fun i => ev i x
  have htr : φ (Algebra.trace A S x) = L.trace := by
    rw [Algebra.trace_eq_matrix_trace pb.basis x]
    simp only [Matrix.trace, Matrix.diag, map_sum, L, Matrix.map_apply]
  have hVL : V * L = D * V := by
    ext i j
    rw [Matrix.mul_apply, Matrix.diagonal_mul]
    simp only [V, L, y, Matrix.vandermonde_apply, Matrix.map_apply,
      Algebra.leftMulMatrix_eq_repr_mul]
    have h1 := hom_eq_sum_repr pb φ (ev i) (hev i) (x * pb.basis j)
    rw [map_mul, PowerBasis.coe_basis, map_pow] at h1
    rw [PowerBasis.coe_basis, h1]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_comm]
  have hdet : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hinj
  have key : V.det * L.trace = V.det * D.trace := by
    calc V.det * L.trace = (V.adjugate * V * L).trace := by
          rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
            smul_eq_mul]
      _ = (V.adjugate * (D * V)).trace := by rw [Matrix.mul_assoc, hVL]
      _ = (V * (V.adjugate * D)).trace := by
          rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
      _ = V.det * D.trace := by
          rw [← Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul,
            Matrix.trace_smul, smul_eq_mul]
  rw [htr, mul_left_cancel₀ hdet key, Matrix.trace_diagonal]

/-- **Trace = sum over distinct roots** in `AdjoinRoot P`. -/
theorem trace_eq_sum_lift [IsDomain R] {P : A[X]} (hP : P.Monic) (φ : A →+* R)
    (y : Fin P.natDegree → R) (hy : Function.Injective y) (hroot : ∀ i, P.eval₂ φ (y i) = 0)
    (x : AdjoinRoot P) :
    φ (Algebra.trace A (AdjoinRoot P) x) = ∑ i, AdjoinRoot.lift φ (y i) (hroot i) x := by
  have hev : ∀ (i : Fin (AdjoinRoot.powerBasis' hP).dim) a,
      AdjoinRoot.lift φ (y i) (hroot i) (algebraMap A (AdjoinRoot P) a) = φ a := by
    intro i a
    rw [AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]
  have hinj : Function.Injective fun i : Fin (AdjoinRoot.powerBasis' hP).dim =>
      AdjoinRoot.lift φ (y i) (hroot i) (AdjoinRoot.powerBasis' hP).gen := by
    intro i j hij
    simp only [AdjoinRoot.powerBasis'_gen, AdjoinRoot.lift_root] at hij
    exact hy hij
  exact trace_eq_sum_hom (AdjoinRoot.powerBasis' hP) φ
    (fun i => AdjoinRoot.lift φ (y i) (hroot i)) hev hinj x

/-- `φ (Tr (root P ^ k)) = Σᵢ yᵢ ^ k` for pairwise distinct roots `yᵢ` of `P^φ`, `n = deg P`. -/
theorem trace_root_pow_eq_sum [IsDomain R] {P : A[X]} (hP : P.Monic) (φ : A →+* R)
    (y : Fin P.natDegree → R) (hy : Function.Injective y) (hroot : ∀ i, P.eval₂ φ (y i) = 0)
    (k : ℕ) :
    φ (Algebra.trace A (AdjoinRoot P) (AdjoinRoot.root P ^ k)) = ∑ i, y i ^ k := by
  rw [trace_eq_sum_lift hP φ y hy hroot]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_pow, AdjoinRoot.lift_root]

end ConjRes.BoylanSwati.Bridge
