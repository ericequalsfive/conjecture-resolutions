import ConjRes.ModularHecke.Cosets

/-!
# Level-one Hecke operators `T_p`: the coset formula

With `α_j = !![1, j; 0, p]` we prove

`heckeT p f = f ∣[k] diag(p,1) + ∑_{j<p} f ∣[k] α_j`,

i.e. `(heckeT p f)(τ) = p^(k-1) f(pτ) + p⁻¹ ∑_{j<p} f((τ+j)/p)`.
-/

open ModularForm UpperHalfPlane Matrix Matrix.SpecialLinearGroup SlashInvariantForm
open scoped MatrixGroups Pointwise ModularForm
open ConjAct

noncomputable section

namespace ConjRes.ModularHecke

variable (p : ℕ) [hp : Fact p.Prime]

/-- `α_j = !![1, j; 0, p]` in `GL(2, ℝ)`. -/
def alpha (j : ℕ) : GL (Fin 2) ℝ :=
  GeneralLinearGroup.mkOfDetNeZero !![1, (j : ℝ); 0, (p : ℝ)]
    (by simp [Matrix.det_fin_two_of, hp.out.ne_zero])

lemma alpha_val (j : ℕ) :
    ((alpha p j : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![1, (j : ℝ); 0, (p : ℝ)] := rfl

/-- The matrix identity behind the coset computation: `diag(p,1) = S · α_j · A_j`. -/
lemma gR_eq_S_alpha_A (j : ℕ) :
    gR p = mapGL ℝ ModularGroup.S * alpha p j * mapGL ℝ (A j) := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, gR_val, alpha_val]
  ext i l
  fin_cases i <;> fin_cases l <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_S]

lemma det_gR : ((gR p).det : ℝ) = p := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, gR_val, Matrix.det_fin_two_of]; ring

lemma det_alpha (j : ℕ) : ((alpha p j).det : ℝ) = p := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, alpha_val, Matrix.det_fin_two_of]; ring

lemma coe_gR_smul (τ : ℍ) : ((gR p • τ : ℍ) : ℂ) = p * τ := by
  have hpos : (0 : ℝ) < (gR p).det := by rw [det_gR]; exact_mod_cast hp.out.pos
  rw [coe_smul_of_det_pos hpos]
  simp [num, denom, gR_val]

lemma coe_alpha_smul (j : ℕ) (τ : ℍ) : ((alpha p j • τ : ℍ) : ℂ) = (τ + j) / p := by
  have hpos : (0 : ℝ) < (alpha p j).det := by rw [det_alpha]; exact_mod_cast hp.out.pos
  rw [coe_smul_of_det_pos hpos]
  simp [num, denom, alpha_val]

variable {k : ℤ}

lemma slash_gR_apply (F : ℍ → ℂ) (τ : ℍ) :
    (F ∣[k] gR p) τ = (p : ℂ) ^ (k - 1) * F (gR p • τ) := by
  have hpos : (0 : ℝ) < (gR p).det := by rw [det_gR]; exact_mod_cast hp.out.pos
  rw [slash_def]
  simp only [σ, hpos, ↓reduceIte, ContinuousAlgEquiv.refl_apply]
  rw [det_gR, abs_of_nonneg (Nat.cast_nonneg p)]
  simp [denom, gR_val]
  ring

lemma slash_alpha_apply (j : ℕ) (F : ℍ → ℂ) (τ : ℍ) :
    (F ∣[k] alpha p j) τ = (p : ℂ)⁻¹ * F (alpha p j • τ) := by
  have hpos : (0 : ℝ) < (alpha p j).det := by rw [det_alpha]; exact_mod_cast hp.out.pos
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [slash_def]
  simp only [σ, hpos, ↓reduceIte, ContinuousAlgEquiv.refl_apply]
  rw [det_alpha, abs_of_nonneg (Nat.cast_nonneg p)]
  simp only [denom, alpha_val, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  push_cast
  simp only [zero_mul, zero_add]
  rw [zpow_sub₀ hp0, zpow_neg, zpow_one]
  field_simp

lemma quotientFunc_mk' {F : Type*} [FunLike F ℍ ℂ] [SlashInvariantFormClass F (Gp p) k] (f : F)
    (h : 𝒮ℒ) : quotientFunc f (QuotientGroup.mk h : Q p) = ⇑f ∣[k] (h : GL (Fin 2) ℝ)⁻¹ :=
  rfl

/-- The coset formula: `T_p f = f ∣[k] diag(p,1) + ∑_{j<p} f ∣[k] !![1, j; 0, p]`. -/
theorem coe_heckeT (f : ModularForm 𝒮ℒ k) :
    ⇑(heckeT p f) = (⇑f ∣[k] gR p) + ∑ j : Fin p, (⇑f ∣[k] alpha p (j : ℕ)) := by
  rw [heckeT, ModularForm.coe_trace]
  let : Fintype (Q p) := Fintype.ofFinite _
  rw [← (cosetEquiv p).sum_comp, Fintype.sum_option]
  congr 1
  · rw [cosetEquiv_none, quotientFunc_mk', coe_toS, map_one, inv_one, SlashAction.slash_one,
      ModularForm.coe_translate]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [cosetEquiv_some, quotientFunc_mk', coe_toS, ModularForm.coe_translate,
      ← SlashAction.slash_mul, gR_eq_S_alpha_A p j, mul_inv_cancel_right, SlashAction.slash_mul,
      SlashInvariantFormClass.slash_action_eq f _ (MonoidHom.mem_range.mpr ⟨ModularGroup.S, rfl⟩)]

/-- Pointwise form of the coset formula:
`(T_p f)(τ) = p^(k-1) f(pτ) + p⁻¹ ∑_{j<p} f((τ+j)/p)`. -/
theorem heckeT_apply (f : ModularForm 𝒮ℒ k) (τ : ℍ) :
    heckeT p f τ = (p : ℂ) ^ (k - 1) * f (gR p • τ) +
      (p : ℂ)⁻¹ * ∑ j : Fin p, f (alpha p (j : ℕ) • τ) := by
  rw [coe_heckeT, Pi.add_apply, Finset.sum_apply, slash_gR_apply, Finset.mul_sum]
  simp only [slash_alpha_apply]

end ConjRes.ModularHecke
