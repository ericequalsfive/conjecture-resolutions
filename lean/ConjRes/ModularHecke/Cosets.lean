import ConjRes.ModularHecke.Defs
import Mathlib.Algebra.Field.ZMod

/-!
# Level-one Hecke operators `T_p`: explicit coset representatives

The trace in `heckeT p f` runs over `SL₂(ℤ) ⧸ (Gp p ∩ SL₂(ℤ))`, and `Gp p ∩ SL₂(ℤ) = Γ₀(p)`
(`mem_Gp_iff`). We give the explicit representatives `1` and `A j = !![j, 1; -1, 0]`,
`0 ≤ j < p`, as an equivalence `Option (Fin p) ≃ SL₂(ℤ) ⧸ Γ₀(p)`, and deduce

`heckeT p f = f ∣[k] diag(p,1) + ∑_{j<p} f ∣[k] !![1, j; 0, p]`.
-/

open ModularForm UpperHalfPlane Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups Pointwise ModularForm
open ConjAct

noncomputable section

namespace ConjRes.ModularHecke

variable (p : ℕ) [hp : Fact p.Prime]

/-- The quotient `SL₂(ℤ) ⧸ Γ₀(p)` over which the trace in `heckeT p` is taken. -/
abbrev Q := 𝒮ℒ ⧸ (Gp p).subgroupOf 𝒮ℒ

/-- `SL(2, ℤ) → 𝒮ℒ`, the corestriction of `mapGL ℝ` to its range. -/
abbrev toS : SL(2, ℤ) →* 𝒮ℒ := (mapGL ℝ).rangeRestrict

omit hp in
@[simp] lemma coe_toS (γ : SL(2, ℤ)) : ((toS γ : 𝒮ℒ) : GL (Fin 2) ℝ) = mapGL ℝ γ := rfl

lemma mk_toS_eq_iff (a b : SL(2, ℤ)) :
    (QuotientGroup.mk (toS a) : Q p) = QuotientGroup.mk (toS b) ↔ (p : ℤ) ∣ (a⁻¹ * b) 1 0 := by
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, ← map_inv, ← map_mul, coe_toS, mem_Gp_iff]

/-- The coset representative `A j = !![j, 1; -1, 0] = (S T^j)⁻¹` in `SL(2, ℤ)`. -/
def A (j : ℤ) : SL(2, ℤ) := ⟨!![j, 1; -1, 0], by simp [Matrix.det_fin_two]⟩

@[simp] lemma A_coe (j : ℤ) : ((A j : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![j, 1; -1, 0] :=
  rfl

lemma inv_A_mul_apply_one_zero (j : ℤ) (γ : SL(2, ℤ)) :
    ((A j)⁻¹ * γ) 1 0 = γ 0 0 + j * γ 1 0 := by
  simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]

/-- The explicit coset representatives, indexed by `Option (Fin p)`: `none ↦ 1`,
`some j ↦ A j`. -/
def cosetRep : Option (Fin p) → Q p
  | none => QuotientGroup.mk (toS 1)
  | some j => QuotientGroup.mk (toS (A j))

lemma cosetRep_injective : Function.Injective (cosetRep p) := by
  have hp1 := hp.out.one_lt
  intro x y h
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some j =>
      exfalso
      simp only [cosetRep, mk_toS_eq_iff, inv_one, one_mul, A_coe, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
        Matrix.cons_val_fin_one] at h
      have h1 : (p : ℤ) ∣ 1 := (dvd_neg).mp h
      have : (p : ℤ) = 1 := Int.eq_one_of_dvd_one (by positivity) h1
      omega
  | some i =>
    cases y with
    | none =>
      exfalso
      simp only [cosetRep, mk_toS_eq_iff, inv_A_mul_apply_one_zero] at h
      simp at h
      have : (p : ℤ) = 1 := Int.eq_one_of_dvd_one (by positivity) h
      omega
    | some j =>
      simp only [cosetRep, mk_toS_eq_iff, inv_A_mul_apply_one_zero, A_coe, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
        Matrix.cons_val_fin_one] at h
      have hi := i.isLt
      have hj := j.isLt
      obtain ⟨t, ht⟩ := h
      have : t = 0 := by
        rcases lt_trichotomy t 0 with h' | h' | h'
        · nlinarith
        · exact h'
        · nlinarith
      subst this
      congr 1
      ext
      omega

lemma exists_fin_dvd (a c : ℤ) (hc : ¬ (p : ℤ) ∣ c) : ∃ j : Fin p, (p : ℤ) ∣ a + (j : ℕ) * c := by
  have hc' : (c : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hu : IsUnit (c : ZMod p) := isUnit_iff_ne_zero.mpr hc'
  obtain ⟨b, hb⟩ := hu.exists_left_inv
  refine ⟨⟨(-(a : ZMod p) * b).val, ZMod.val_lt _⟩, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val]
  linear_combination (-(a : ZMod p)) * hb

lemma cosetRep_surjective : Function.Surjective (cosetRep p) := by
  intro q
  induction q using QuotientGroup.induction_on with
  | H x =>
    obtain ⟨_, γ, rfl⟩ := x
    have hx : (⟨mapGL ℝ γ, γ, rfl⟩ : 𝒮ℒ) = toS γ := rfl
    rw [hx]
    by_cases hc : (p : ℤ) ∣ γ 1 0
    · refine ⟨none, ?_⟩
      show (QuotientGroup.mk (toS 1) : Q p) = _
      rw [mk_toS_eq_iff]
      simpa using hc
    · obtain ⟨j, hj⟩ := exists_fin_dvd p (γ 0 0) (γ 1 0) hc
      refine ⟨some j, ?_⟩
      simp only [cosetRep, mk_toS_eq_iff, inv_A_mul_apply_one_zero]
      exact hj

lemma cosetRep_bijective : Function.Bijective (cosetRep p) :=
  ⟨cosetRep_injective p, cosetRep_surjective p⟩

/-- The explicit bijection `Option (Fin p) ≃ SL₂(ℤ) ⧸ Γ₀(p)`. -/
def cosetEquiv : Option (Fin p) ≃ Q p :=
  Equiv.ofBijective (cosetRep p) (cosetRep_bijective p)

@[simp] lemma cosetEquiv_none : cosetEquiv p none = QuotientGroup.mk (toS 1) := rfl

@[simp] lemma cosetEquiv_some (j : Fin p) :
    cosetEquiv p (some j) = QuotientGroup.mk (toS (A j)) := rfl

end ConjRes.ModularHecke
