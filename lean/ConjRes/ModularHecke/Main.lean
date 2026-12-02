import ConjRes.ModularHecke.QExpansion
import Mathlib.Tactic.NormNum.Prime

/-!
# Level-one Hecke operators `T_p`: main results

* `heckeT p : M_k(SL₂(ℤ)) → M_k(SL₂(ℤ))` (`Defs.lean`) is the trace to level one of
  `f ∣[k] diag(p,1)`; `heckeTₗ` bundles it as a `ℂ`-linear map.
* `subgroupOf_Gp_iff`: the group over which the trace is taken is `Γ₀(p)`;
  `relIndex_Gp`: its index in `SL₂(ℤ)` is `p + 1`.
* `coe_heckeT`/`heckeT_apply` (`Formula.lean`): `T_p f = f ∣ diag(p,1) + ∑_j f ∣ !![1,j;0,p]`.
* `heckeT_qExpansion_coeff` (`QExpansion.lean`), `qExpansion_heckeT`: the classical formula
  `a_{T_p f}(n) = a(pn) + p^(k-1) a(n/p) [p ∣ n]`; `heckeT19_qExpansion_coeff` is `p = 19`.
-/

open ModularForm UpperHalfPlane Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm

noncomputable section

namespace ConjRes.ModularHecke

section general

variable (p : ℕ) [hp : Fact p.Prime] {k : ℤ}

/-- The level of the translated form, intersected with `SL₂(ℤ)`, is `Γ₀(p)`. -/
theorem subgroupOf_Gp_iff (γ : SL(2, ℤ)) :
    toS γ ∈ (Gp p).subgroupOf 𝒮ℒ ↔ γ ∈ CongruenceSubgroup.Gamma0 p := by
  rw [Subgroup.mem_subgroupOf, coe_toS, mem_Gp_iff, CongruenceSubgroup.Gamma0_mem,
    ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- `[SL₂(ℤ) : Γ₀(p)] = p + 1`, read off from the explicit coset representatives. -/
theorem relIndex_Gp : (Gp p).relIndex 𝒮ℒ = p + 1 := by
  rw [Subgroup.relIndex, Subgroup.index, ← Nat.card_congr (cosetEquiv p)]
  simp

theorem heckeT_add (f g : ModularForm 𝒮ℒ k) : heckeT p (f + g) = heckeT p f + heckeT p g := by
  ext τ
  simp only [heckeT_apply, _root_.add_apply, Finset.sum_add_distrib]
  ring

theorem heckeT_smul (c : ℂ) (f : ModularForm 𝒮ℒ k) : heckeT p (c • f) = c • heckeT p f := by
  ext τ
  simp only [heckeT_apply, _root_.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

/-- `T_p` as a `ℂ`-linear endomorphism of `M_k(SL₂(ℤ))`. -/
def heckeTₗ (k : ℤ) : ModularForm 𝒮ℒ k →ₗ[ℂ] ModularForm 𝒮ℒ k where
  toFun := heckeT p
  map_add' := heckeT_add p
  map_smul' := heckeT_smul p

@[simp] lemma heckeTₗ_apply (f : ModularForm 𝒮ℒ k) : heckeTₗ p k f = heckeT p f := rfl

/-- The `q`-expansion of `T_p f` as a power series. -/
theorem qExpansion_heckeT (f : ModularForm 𝒮ℒ k) :
    qExpansion 1 (heckeT p f) = PowerSeries.mk fun n ↦ (qExpansion 1 f).coeff (p * n) +
      (p : ℂ) ^ (k - 1) * if p ∣ n then (qExpansion 1 f).coeff (n / p) else 0 := by
  ext n
  rw [heckeT_qExpansion_coeff, PowerSeries.coeff_mk]

/-- Constant term: `a_{T_p f}(0) = (1 + p^(k-1)) a(0)`. In particular `T_p` maps forms with
vanishing constant term (cusp forms) to forms with vanishing constant term. -/
theorem heckeT_qExpansion_coeff_zero (f : ModularForm 𝒮ℒ k) :
    (qExpansion 1 (heckeT p f)).coeff 0 = (1 + (p : ℂ) ^ (k - 1)) * (qExpansion 1 f).coeff 0 := by
  rw [heckeT_qExpansion_coeff]
  simp only [mul_zero, dvd_zero, ↓reduceIte, Nat.zero_div]
  ring

/-- For `n` prime to `p`: `a_{T_p f}(n) = a(p n)`. -/
theorem heckeT_qExpansion_coeff_of_not_dvd (f : ModularForm 𝒮ℒ k) {n : ℕ} (hn : ¬ p ∣ n) :
    (qExpansion 1 (heckeT p f)).coeff n = (qExpansion 1 f).coeff (p * n) := by
  rw [heckeT_qExpansion_coeff]
  simp [hn]

/-- For `n = p m`: `a_{T_p f}(p m) = a(p² m) + p^(k-1) a(m)`. -/
theorem heckeT_qExpansion_coeff_mul (f : ModularForm 𝒮ℒ k) (m : ℕ) :
    (qExpansion 1 (heckeT p f)).coeff (p * m) =
      (qExpansion 1 f).coeff (p * (p * m)) + (p : ℂ) ^ (k - 1) * (qExpansion 1 f).coeff m := by
  rw [heckeT_qExpansion_coeff]
  simp [Nat.mul_div_cancel_left m hp.out.pos]

/-- For natural weight `k ≥ 1` the factor `p^(k-1)` is a natural-number power. -/
theorem heckeT_qExpansion_coeff_nat {k : ℕ} (hk : 1 ≤ k) (f : ModularForm 𝒮ℒ k) (n : ℕ) :
    (qExpansion 1 (heckeT p f)).coeff n = (qExpansion 1 f).coeff (p * n) +
      (p : ℂ) ^ (k - 1) * if p ∣ n then (qExpansion 1 f).coeff (n / p) else 0 := by
  rw [heckeT_qExpansion_coeff]
  congr 2
  rw [← zpow_natCast]
  congr 1
  omega

/-- `T_p` on cusp forms: the trace to level one of `CuspForm.translate f diag(p,1)`. -/
def heckeTCusp (f : CuspForm 𝒮ℒ k) : CuspForm 𝒮ℒ k :=
  CuspForm.trace 𝒮ℒ (CuspForm.translate f (gR p))

/-- On cusp forms, `heckeTCusp` is `heckeT` of the underlying modular form (so all the formulas
above apply to it). -/
theorem coe_heckeTCusp (f : CuspForm 𝒮ℒ k) :
    ⇑(heckeTCusp p f) = ⇑(heckeT p (f : ModularForm 𝒮ℒ k)) :=
  rfl

/-- Power-sum form of the coset formula (used for the level-one route to `HeckeTraceHyp`):
`p · (T_p f)(τ) = p^k f(pτ) + ∑_{j<p} f((τ+j)/p)`, where `(gR p • τ : ℂ) = p τ`
(`coe_gR_smul`) and `(alpha p j • τ : ℂ) = (τ + j)/p` (`coe_alpha_smul`). -/
theorem natCast_mul_heckeT_apply (f : ModularForm 𝒮ℒ k) (τ : ℍ) :
    (p : ℂ) * heckeT p f τ =
      (p : ℂ) ^ k * f (gR p • τ) + ∑ j : Fin p, f (alpha p (j : ℕ) • τ) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [heckeT_apply, mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hp0, one_mul,
    ← zpow_one_add₀ hp0, add_sub_cancel]

end general

section nineteen

instance fact_prime_19 : Fact (Nat.Prime 19) := ⟨by norm_num⟩

/-- **`T₁₉` on level one** (`p = 19`): `a_{T₁₉ f}(n) = a(19 n) + 19^(k-1) a(n/19) [19 ∣ n]`. -/
theorem heckeT19_qExpansion_coeff {k : ℤ} (f : ModularForm 𝒮ℒ k) (n : ℕ) :
    (qExpansion 1 (heckeT 19 f)).coeff n = (qExpansion 1 f).coeff (19 * n) +
      (19 : ℂ) ^ (k - 1) * if 19 ∣ n then (qExpansion 1 f).coeff (n / 19) else 0 := by
  exact_mod_cast heckeT_qExpansion_coeff 19 f n

/-- `T₁₉` explicitly: `(T₁₉ f)(τ) = 19^(k-1) f(19τ) + 19⁻¹ ∑_{j<19} f((τ+j)/19)`. -/
theorem heckeT19_apply {k : ℤ} (f : ModularForm 𝒮ℒ k) (τ : ℍ) :
    heckeT 19 f τ = (19 : ℂ) ^ (k - 1) * f (gR 19 • τ) +
      (19 : ℂ)⁻¹ * ∑ j : Fin 19, f (alpha 19 (j : ℕ) • τ) := by
  exact_mod_cast heckeT_apply 19 f τ

end nineteen

end ConjRes.ModularHecke
