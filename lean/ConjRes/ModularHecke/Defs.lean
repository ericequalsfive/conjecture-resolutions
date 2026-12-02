import Mathlib.NumberTheory.ModularForms.NormTrace
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

/-!
# Level-one Hecke operators `T_p`: definition

For a prime `p` and a level-one modular form `f` of weight `k`, we define
`heckeT p f := trace_{SL₂(ℤ)} (f ∣[k] diag(p,1))`.
-/

open ModularForm UpperHalfPlane Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups Pointwise ModularForm
open ConjAct

noncomputable section

namespace ConjRes.ModularHecke

/-- `diag(p, 1)` in `GL(2, ℚ)`. -/
def gQ (p : ℕ) [hp : Fact p.Prime] : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero !![(p : ℚ), 0; 0, 1] (by simp [hp.out.ne_zero])

/-- `diag(p, 1)` in `GL(2, ℝ)`. -/
def gR (p : ℕ) [Fact p.Prime] : GL (Fin 2) ℝ := (gQ p).map (Rat.castHom ℝ)

lemma gR_val (p : ℕ) [Fact p.Prime] :
    ((gR p : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![(p : ℝ), 0; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gR, gQ]

/-- The level of `f ∣[k] diag(p,1)`, namely `diag(p,1)⁻¹ SL₂(ℤ) diag(p,1)`. -/
abbrev Gp (p : ℕ) [Fact p.Prime] : Subgroup (GL (Fin 2) ℝ) := toConjAct (gR p)⁻¹ • 𝒮ℒ

instance (p : ℕ) [Fact p.Prime] : (Gp p).IsArithmetic := by
  have := Subgroup.IsArithmetic.conj 𝒮ℒ (gQ p)⁻¹
  simpa [Gp, gR, map_inv] using this

/-- The Hecke operator `T_p` on level-one modular forms of weight `k`, defined as the trace
down to `SL₂(ℤ)` of `f ∣[k] diag(p,1)`. With Mathlib's slash normalisation, which for
`det g > 0` (the only case used here) is `(f ∣[k] g)(τ) = det(g)^(k-1) (cτ+d)^(-k) f(gτ)`, this is
the classical `T_p`. -/
def heckeT (p : ℕ) [Fact p.Prime] {k : ℤ} (f : ModularForm 𝒮ℒ k) : ModularForm 𝒮ℒ k :=
  ModularForm.trace 𝒮ℒ (ModularForm.translate f (gR p))

lemma mem_Gp_iff (p : ℕ) [hp : Fact p.Prime] (γ : SL(2, ℤ)) :
    mapGL ℝ γ ∈ Gp p ↔ (p : ℤ) ∣ γ 1 0 := by
  rw [Gp, map_inv, Subgroup.mem_inv_pointwise_smul_iff, toConjAct_smul, MonoidHom.mem_range]
  constructor
  · rintro ⟨δ, hδ⟩
    have h1 : mapGL ℝ δ * gR p = gR p * mapGL ℝ γ := by rw [hδ]; group
    have h2 := congrArg (fun A : GL (Fin 2) ℝ => (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0) h1
    simp [gR_val, Matrix.mul_apply, Fin.sum_univ_two] at h2
    exact ⟨δ 1 0, by exact_mod_cast (h2.symm.trans (mul_comm _ _))⟩
  · rintro ⟨c, hc⟩
    have hdet : (!![γ 0 0, p * γ 0 1; c, γ 1 1] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
      have := γ.det_coe
      rw [Matrix.det_fin_two] at this
      rw [Matrix.det_fin_two_of]
      linear_combination this + γ 0 1 * hc
    let δ : SL(2, ℤ) := ⟨!![γ 0 0, p * γ 0 1; c, γ 1 1], hdet⟩
    have hδ : (δ : Matrix (Fin 2) (Fin 2) ℤ) = !![γ 0 0, p * γ 0 1; c, γ 1 1] := rfl
    refine ⟨δ, ?_⟩
    rw [eq_mul_inv_iff_mul_eq]
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, gR_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hc, hδ] <;> ring

end ConjRes.ModularHecke
