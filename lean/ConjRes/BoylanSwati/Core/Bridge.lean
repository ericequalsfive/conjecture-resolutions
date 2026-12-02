import ConjRes.BoylanSwati.Core.HPoly
import ConjRes.BoylanSwati.Core.TraceAdjoin
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Field.ZMod

/-!
# The base change `X = u⁻³`, `Y = X(1 + uV)` (Laurent bridge)

Let `pE k = Tr_{𝔽₅[X]}(Y^k) ∈ 𝔽₅[X]` be the trace of `Y^k` in `𝔽₅[X][Y]/(E)` (as in
`HeckeTraceHyp`), and `tau k = Tr_{𝔽₅[u]}(U^k) ∈ 𝔽₅[u]` the trace of `U^k`, `U = 1 + uV`, in
`𝔽₅[u][V]/(H)`. Over the Laurent polynomials `S = 𝔽₅[u, u⁻¹]` (with `X ↦ u⁻³`), the two quotient
algebras become isomorphic via `Y ↦ u⁻³(1 + uV)` (this uses `key_eval`, i.e. `K = u²⁰ H`), and
traces commute with base change. Hence (`bridge`)

  `pE k (u⁻³) = u⁻³ᵏ · tau k (u)`  in `S`,

and therefore (`extract`, `degree_pE`): `pE k = 0 ↔ tau k = 0`, and otherwise
`3 · deg pE k + v_u(tau k) = 3k`, i.e. `deg pE k = k - v_u(tau k)/3`.
-/

namespace ConjRes.BoylanSwati.Core

open Polynomial AdjoinRoot

local notation "T" => LaurentPolynomial.T

/-- The Laurent polynomials `𝔽₅[u, u⁻¹]` (`u = T 1`). -/
abbrev SL := LaurentPolynomial (ZMod 5)

/-- `𝔽₅[X] → S`, `X ↦ u⁻³`. -/
noncomputable def phi1 : Rp →+* SL := eval₂RingHom LaurentPolynomial.C (T (-3))

/-- `𝔽₅[u] → S` (inclusion). -/
noncomputable def phi2 : Rp →+* SL := Polynomial.toLaurent

/-- `pE k = Tr(Y^k)` in `𝔽₅[X][Y]/(E)` over `𝔽₅[X]`. -/
noncomputable def pE (k : ℕ) : Rp :=
  Algebra.trace Rp (AdjoinRoot modEq19) (AdjoinRoot.root modEq19 ^ k)

/-- `AdjoinRoot H` over `𝔽₅[u]`. -/
abbrev AH := AdjoinRoot Hpoly

/-- `V`. -/
noncomputable def vH : AH := AdjoinRoot.root Hpoly

/-- `u` in `AH`. -/
noncomputable def uH : AH := AdjoinRoot.of Hpoly X

/-- `U = 1 + uV`. -/
noncomputable def UH : AH := AdjoinRoot.mk Hpoly (1 + Polynomial.C X * X)

theorem UH_eq : UH = 1 + uH * vH := by
  simp only [UH, uH, vH, map_add, map_one, map_mul, mk_C, mk_X]

/-- The trace `AH → 𝔽₅[u]`. -/
noncomputable def trH (x : AH) : Rp := Algebra.trace Rp AH x

/-- `tau k = Tr(U^k) ∈ 𝔽₅[u]`. -/
noncomputable def tau (k : ℕ) : Rp := trH (UH ^ k)

section Iso

/-- `E` over `S`. -/
noncomputable abbrev E1 : Polynomial SL := modEq19.map phi1

/-- `H` over `S`. -/
noncomputable abbrev H2 : Polynomial SL := Hpoly.map phi2

theorem E1_monic : E1.Monic := modEq19_monic.map phi1

theorem H2_monic : H2.Monic := Hpoly_monic.map phi2

variable {B : Type*} [CommRing B] [Algebra SL B]

/-- `E` over `S`, evaluated in an `S`-algebra. -/
theorem aeval_E1 (y : B) :
    aeval y E1 = evE ((algebraMap SL B).comp LaurentPolynomial.C) (algebraMap SL B (T (-3))) y := by
  rw [aeval_def, eval₂_map, evE]
  congr 1
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · simp [phi1]
  · simp [phi1]

/-- `H` over `S`, evaluated in an `S`-algebra. -/
theorem aeval_H2 (v : B) :
    aeval v H2 = evH ((algebraMap SL B).comp LaurentPolynomial.C) (algebraMap SL B (T 1)) v := by
  rw [aeval_def, eval₂_map, evH]
  congr 1
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · simp [phi2]
  · simp [phi2]

theorem algebraMap_T_mul (B : Type*) [CommRing B] [Algebra SL B] (m n : ℤ) :
    algebraMap SL B (T m) * algebraMap SL B (T n) = algebraMap SL B (T (m + n)) := by
  rw [← map_mul, ← LaurentPolynomial.T_add]

theorem algebraMap_T_pow (B : Type*) [CommRing B] [Algebra SL B] (m : ℤ) (n : ℕ) :
    algebraMap SL B (T m) ^ n = algebraMap SL B (T (n * m)) := by
  rw [← map_pow, LaurentPolynomial.T_pow]

theorem algebraMap_T_zero (B : Type*) [CommRing B] [Algebra SL B] :
    algebraMap SL B (T 0) = 1 := by
  rw [LaurentPolynomial.T_zero, map_one]

/-- The image of `Y`: `u⁻³ (1 + u V)` in `S[V]/(H)`. -/
noncomputable def y2 : AdjoinRoot H2 :=
  algebraMap SL _ (T (-3)) * (1 + algebraMap SL _ (T 1) * root H2)

/-- The image of `V`: `u⁻¹ (u³ Y - 1)` in `S[Y]/(E)`. -/
noncomputable def z1 : AdjoinRoot E1 :=
  algebraMap SL _ (T (-1)) * (algebraMap SL _ (T 3) * root E1 - 1)

theorem aeval_y2 : aeval y2 E1 = 0 := by
  rw [aeval_E1]
  have hu : algebraMap SL (AdjoinRoot H2) (T 1) * algebraMap SL (AdjoinRoot H2) (T (-1)) = 1 := by
    rw [algebraMap_T_mul]; norm_num [algebraMap_T_zero]
  have h3 : algebraMap SL (AdjoinRoot H2) (T (-3)) = algebraMap SL (AdjoinRoot H2) (T (-1)) ^ 3 := by
    rw [algebraMap_T_pow]; norm_num
  have := key_eval ((algebraMap SL (AdjoinRoot H2)).comp LaurentPolynomial.C)
    (algebraMap SL (AdjoinRoot H2) (T 1)) (algebraMap SL (AdjoinRoot H2) (T (-1))) (root H2) hu
  rw [y2, h3, this, ← aeval_H2, aeval_eq, mk_self, mul_zero]

theorem aeval_z1 : aeval z1 H2 = 0 := by
  rw [aeval_H2]
  set u := algebraMap SL (AdjoinRoot E1) (T 1)
  set ν := algebraMap SL (AdjoinRoot E1) (T (-1))
  have hu : u * ν = 1 := by
    rw [algebraMap_T_mul]; norm_num [algebraMap_T_zero]
  have h3 : algebraMap SL (AdjoinRoot E1) (T 3) = u ^ 3 := by
    rw [algebraMap_T_pow]; norm_num
  have hkey := key_eval ((algebraMap SL (AdjoinRoot E1)).comp LaurentPolynomial.C) u ν z1 hu
  have hw : ν ^ 3 * (1 + u * z1) = root E1 := by
    rw [z1, h3]
    linear_combination (ν ^ 3 * (u ^ 3 * root E1 - 1)) * hu +
      root E1 * (u ^ 2 * ν ^ 2 + u * ν + 1) * hu
  have h3' : algebraMap SL (AdjoinRoot E1) (T (-3)) = ν ^ 3 := by
    rw [algebraMap_T_pow]; norm_num
  rw [hw, ← h3', ← aeval_E1, aeval_eq, mk_self] at hkey
  have : u ^ 40 * (ν ^ 40 * evH ((algebraMap SL (AdjoinRoot E1)).comp LaurentPolynomial.C) u z1)
      = evH ((algebraMap SL (AdjoinRoot E1)).comp LaurentPolynomial.C) u z1 := by
    rw [← mul_assoc, ← mul_pow, hu, one_pow, one_mul]
  rw [← this, ← hkey, mul_zero]

/-- `S[Y]/(E) → S[V]/(H)`, `Y ↦ u⁻³(1 + uV)`. -/
noncomputable def fwd : AdjoinRoot E1 →ₐ[SL] AdjoinRoot H2 :=
  liftAlgHom E1 (Algebra.ofId SL _) y2 aeval_y2

/-- `S[V]/(H) → S[Y]/(E)`, `V ↦ u⁻¹(u³Y - 1)`. -/
noncomputable def bwd : AdjoinRoot H2 →ₐ[SL] AdjoinRoot E1 :=
  liftAlgHom H2 (Algebra.ofId SL _) z1 aeval_z1

theorem bwd_fwd : bwd.comp fwd = AlgHom.id SL (AdjoinRoot E1) := by
  apply AdjoinRoot.algHom_ext
  simp only [AlgHom.comp_apply, fwd, bwd, liftAlgHom_root, AlgHom.id_apply, y2, map_mul, map_add,
    map_one, AlgHom.commutes, z1]
  have hpq : algebraMap SL (AdjoinRoot E1) (T 1) * algebraMap SL (AdjoinRoot E1) (T (-1)) = 1 := by
    rw [algebraMap_T_mul]; norm_num [algebraMap_T_zero]
  have hrs : algebraMap SL (AdjoinRoot E1) (T (-3)) * algebraMap SL (AdjoinRoot E1) (T 3) = 1 := by
    rw [algebraMap_T_mul]; norm_num [algebraMap_T_zero]
  linear_combination (algebraMap SL (AdjoinRoot E1) (T (-3)) *
    (algebraMap SL (AdjoinRoot E1) (T 3) * root E1 - 1)) * hpq + root E1 * hrs

theorem fwd_bwd : fwd.comp bwd = AlgHom.id SL (AdjoinRoot H2) := by
  apply AdjoinRoot.algHom_ext
  simp only [AlgHom.comp_apply, fwd, bwd, liftAlgHom_root, AlgHom.id_apply, y2, map_mul, map_sub,
    map_one, AlgHom.commutes, z1]
  have hpq : algebraMap SL (AdjoinRoot H2) (T 1) * algebraMap SL (AdjoinRoot H2) (T (-1)) = 1 := by
    rw [algebraMap_T_mul]; norm_num [algebraMap_T_zero]
  have hrs : algebraMap SL (AdjoinRoot H2) (T 3) * algebraMap SL (AdjoinRoot H2) (T (-3)) = 1 := by
    rw [algebraMap_T_mul]; norm_num [algebraMap_T_zero]
  linear_combination (algebraMap SL (AdjoinRoot H2) (T (-1)) *
    (1 + algebraMap SL (AdjoinRoot H2) (T 1) * root H2)) * hrs + root H2 * hpq

/-- The `S`-algebra isomorphism `S[Y]/(E) ≃ S[V]/(H)`. -/
noncomputable def isoEH : AdjoinRoot E1 ≃ₐ[SL] AdjoinRoot H2 :=
  AlgEquiv.ofAlgHom fwd bwd fwd_bwd bwd_fwd

end Iso

theorem trace_algebraMap_mul {B : Type*} [CommRing B] [Algebra SL B] (s : SL) (x : B) :
    Algebra.trace SL B (algebraMap SL B s * x) = s * Algebra.trace SL B x := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

theorem isoEH_root : isoEH (root E1) = y2 := by
  show fwd (root E1) = y2
  exact liftAlgHom_root _ _ _ _

/-- **The bridge**: `pE k (u⁻³) = u⁻³ᵏ · tau k` in `𝔽₅[u, u⁻¹]`. -/
theorem bridge (k : ℕ) : phi1 (pE k) = T (-3) ^ k * phi2 (tau k) := by
  have h1 : phi1 (pE k) = Algebra.trace SL (AdjoinRoot E1) (root E1 ^ k) := by
    have := trace_mk_map phi1 modEq19_monic (X ^ k)
    have e1 : AdjoinRoot.mk modEq19 (X ^ k) = root modEq19 ^ k := by rw [map_pow, mk_X]
    have e2 : AdjoinRoot.mk E1 ((X ^ k : Rp[X]).map phi1) = root E1 ^ k := by
      rw [Polynomial.map_pow, Polynomial.map_X, map_pow, mk_X]
    rw [e1, e2] at this
    exact this
  have h2 : phi2 (tau k) =
      Algebra.trace SL (AdjoinRoot H2) ((1 + algebraMap SL _ (T 1) * root H2) ^ k) := by
    have := trace_mk_map phi2 Hpoly_monic ((1 + Polynomial.C X * X) ^ k)
    have e1 : AdjoinRoot.mk Hpoly ((1 + Polynomial.C X * X) ^ k) = UH ^ k := by
      rw [map_pow]; rfl
    have e2 : AdjoinRoot.mk H2 (((1 + Polynomial.C X * X) ^ k : Rp[X]).map phi2) =
        (1 + algebraMap SL _ (T 1) * root H2) ^ k := by
      rw [Polynomial.map_pow, map_pow]
      congr 1
      simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_X, map_add, map_one, map_mul, mk_C, mk_X, phi2, Polynomial.toLaurent_X]
      rfl
    rw [e1, e2] at this
    exact this
  rw [h1, h2, ← trace_eq_of_algEquiv' isoEH]
  have : isoEH (root E1 ^ k) =
      algebraMap SL _ (T (-3) ^ k) * (1 + algebraMap SL _ (T 1) * root H2) ^ k := by
    rw [map_pow, isoEH_root, map_pow, ← mul_pow]
    rfl
  rw [this, trace_algebraMap_mul]

/-! ### Reading off the degree -/

theorem phi1_mul_T (p : Rp) :
    phi1 p * T (3 * p.natDegree) = Polynomial.toLaurent
      (∑ i ∈ Finset.range (p.natDegree + 1), Polynomial.C (p.coeff i) * X ^ (3 * (p.natDegree - i))) := by
  rw [phi1, coe_eval₂RingHom, eval₂_eq_sum_range, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [Polynomial.toLaurent_C_mul_X_pow, mul_assoc, LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add]
  congr 2
  push_cast [show i ≤ p.natDegree by omega]
  ring

/-- **Extraction.** If `p(u⁻³) = u⁻³ᵏ τ(u)` then `p = 0 ↔ τ = 0`, and for `τ ≠ 0`,
`3 deg p + v_u(τ) = 3k`. -/
theorem extract (p τ : Rp) (k : ℕ) (h : phi1 p = T (-3) ^ k * phi2 τ) :
    (p = 0 ↔ τ = 0) ∧ (τ ≠ 0 → 3 * p.natDegree + τ.natTrailingDegree = 3 * k) := by
  have h1 := phi1_mul_T p
  set n := p.natDegree with hn
  set P' := ∑ i ∈ Finset.range (n + 1), Polynomial.C (p.coeff i) * X ^ (3 * (n - i)) with hP'
  have h2 : P' * X ^ (3 * k) = τ * X ^ (3 * n) := by
    apply Polynomial.toLaurent_injective
    rw [map_mul, map_mul, ← h1, h, Polynomial.toLaurent_X_pow, Polynomial.toLaurent_X_pow, phi2]
    have e : (T (-3) : SL) ^ k * T (↑(3 * k)) = 1 := by
      rw [LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_zero]
      congr 1
      push_cast
      ring
    have e2 : (T (3 * (n : ℤ)) : SL) = T (↑(3 * n)) := by
      push_cast
      rfl
    calc T (-3) ^ k * toLaurent τ * T (3 * (n : ℤ)) * T ↑(3 * k)
        = toLaurent τ * T (3 * (n : ℤ)) * (T (-3) ^ k * T ↑(3 * k)) := by ring
      _ = toLaurent τ * T ↑(3 * n) := by rw [e, mul_one, e2]
  have hc0 : P'.coeff 0 = p.coeff n := by
    rw [hP', finsetSum_coeff, Finset.sum_eq_single n]
    · rw [coeff_C_mul_X_pow, Nat.sub_self, mul_zero, if_pos rfl]
    · intro i hi hin
      rw [Finset.mem_range] at hi
      rw [coeff_C_mul_X_pow, if_neg (by omega)]
    · intro hn'
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn'
  have hlead : p ≠ 0 → p.coeff n ≠ 0 := fun hp => by
    rw [hn, ← leadingCoeff]
    exact leadingCoeff_ne_zero.mpr hp
  have hX : ∀ m, (X : Rp) ^ m ≠ 0 := fun m => pow_ne_zero _ X_ne_zero
  have hpτ : p = 0 ↔ τ = 0 := by
    constructor
    · intro hp
      have hP0 : P' = 0 := by
        rw [hP']
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [hp, coeff_zero, map_zero, zero_mul]
      rw [hP0, zero_mul] at h2
      exact (mul_eq_zero.mp h2.symm).resolve_right (hX _)
    · intro hτ
      rw [hτ, zero_mul] at h2
      have hP0 : P' = 0 := (mul_eq_zero.mp h2).resolve_right (hX _)
      by_contra hp
      have := hlead hp
      rw [← hc0, hP0, coeff_zero] at this
      exact this rfl
  refine ⟨hpτ, fun hτ => ?_⟩
  have hp : p ≠ 0 := fun hp => hτ (hpτ.mp hp)
  have hP0 : P' ≠ 0 := fun h0 => hlead hp (by rw [← hc0, h0, coeff_zero])
  have e1 := natTrailingDegree_mul_X_pow hP0 (3 * k)
  have e2 := natTrailingDegree_mul_X_pow hτ (3 * n)
  have e3 : P'.natTrailingDegree = 0 :=
    natTrailingDegree_eq_zero.mpr (Or.inr (by rw [hc0]; exact hlead hp))
  rw [h2, e2, e3] at e1
  omega

/-- **Degree of `Tr(Y^k)` from the `u`-valuation of `Tr(U^k)`.** -/
theorem degree_pE (k : ℕ) :
    (tau k = 0 → pE k = 0) ∧
    (tau k ≠ 0 → pE k ≠ 0 ∧ 3 * (pE k).natDegree + (tau k).natTrailingDegree = 3 * k) := by
  have h := extract (pE k) (tau k) k (bridge k)
  exact ⟨h.1.mpr, fun hτ => ⟨fun hp => hτ (h.1.mp hp), h.2 hτ⟩⟩

end ConjRes.BoylanSwati.Core
