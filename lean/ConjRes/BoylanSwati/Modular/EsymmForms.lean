import ConjRes.BoylanSwati.Modular.QCoeffs
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula

/-!
# The level-one forms behind `EsymmIdentity`

* `IsMF k f`: the function `f : ℍ → ℂ` is a level-one modular form of weight `k`; closed under
  `+`, `-`, `•`, `*` (weights add), powers and finite sums, and `qExpansion 1` is additive and
  multiplicative on such functions.
* `Bfun r τ = Σ_{a ≤ r} c_{r,a} E₄(τ)^{3(r-a)} Δ(τ)^a` (the right-hand side of `EsymmIdentity`):
  `isMF_Bfun` (weight `12 r`), `qExpansion_Bfun` (the image of `BZ r`).
* `Pfun k τ = Σᵢ (G τ i)^k`: `Pfun_eq` (`= 19 · T₁₉(Δ^k)`), `isMF_Pfun` (weight `12 k`),
  `qExpansion_Pfun` (the image of `19 · TZ k`).
* `Ffun r = r Bfun r - (-1)^(r+1) Σ_{a<r} (-1)^a Bfun a · Pfun (r - a)`: `isMF_Ffun`
  (weight `12 r`), `qExpansion_Ffun` (the image of `FZ r`) and, by the Sturm bound,
  `Ffun_eq_zero` for `1 ≤ r ≤ 20`.
-/

namespace ConjRes.BoylanSwati.Modular

open UpperHalfPlane ModularForm EisensteinSeries PowerSeries Finset ConjRes.ModularBridge
open scoped MatrixGroups ModularForm

/-! ### Level-one modular forms as functions -/

/-- `f` is (the function of) a level-one modular form of weight `k`. -/
def IsMF (k : ℤ) (f : ℍ → ℂ) : Prop := ∃ F : ModularForm 𝒮ℒ k, ⇑F = f

namespace IsMF

theorem of_eq {a b : ℤ} {f : ℍ → ℂ} (h : a = b) (hf : IsMF a f) : IsMF b f := h ▸ hf

theorem zero (k : ℤ) : IsMF k 0 := ⟨0, rfl⟩

theorem add {k : ℤ} {f g : ℍ → ℂ} (hf : IsMF k f) (hg : IsMF k g) : IsMF k (f + g) := by
  obtain ⟨F, rfl⟩ := hf
  obtain ⟨G, rfl⟩ := hg
  exact ⟨F + G, rfl⟩

theorem sub {k : ℤ} {f g : ℍ → ℂ} (hf : IsMF k f) (hg : IsMF k g) : IsMF k (f - g) := by
  obtain ⟨F, rfl⟩ := hf
  obtain ⟨G, rfl⟩ := hg
  exact ⟨F - G, rfl⟩

theorem smul {k : ℤ} {f : ℍ → ℂ} (c : ℂ) (hf : IsMF k f) : IsMF k (c • f) := by
  obtain ⟨F, rfl⟩ := hf
  exact ⟨c • F, rfl⟩

theorem mul {a b : ℤ} {f g : ℍ → ℂ} (hf : IsMF a f) (hg : IsMF b g) : IsMF (a + b) (f * g) := by
  obtain ⟨F, rfl⟩ := hf
  obtain ⟨G, rfl⟩ := hg
  exact ⟨F.mul G, rfl⟩

theorem pow {k : ℤ} {f : ℍ → ℂ} (hf : IsMF k f) (n : ℕ) : IsMF (n * k) (f ^ n) := by
  obtain ⟨F, rfl⟩ := hf
  exact ⟨F.pow n, coe_pow F n⟩

theorem sum {ι : Type*} (s : Finset ι) {k : ℤ} {f : ι → ℍ → ℂ} (hf : ∀ i ∈ s, IsMF k (f i)) :
    IsMF k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero k
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi => hf i (mem_insert_of_mem hi))

theorem analyticAt {k : ℤ} {f : ℍ → ℂ} (hf : IsMF k f) : AnalyticAt ℂ (cuspFunction 1 f) 0 := by
  obtain ⟨F, rfl⟩ := hf
  exact ModularFormClass.analyticAt_cuspFunction_zero F one_pos one_mem_strictPeriods_SL

end IsMF

theorem qExpansion_add_of {a b : ℤ} {f g : ℍ → ℂ} (hf : IsMF a f) (hg : IsMF b g) :
    qExpansion 1 (f + g) = qExpansion 1 f + qExpansion 1 g :=
  UpperHalfPlane.qExpansion_add hf.analyticAt hg.analyticAt

theorem qExpansion_sub_of {a b : ℤ} {f g : ℍ → ℂ} (hf : IsMF a f) (hg : IsMF b g) :
    qExpansion 1 (f - g) = qExpansion 1 f - qExpansion 1 g :=
  UpperHalfPlane.qExpansion_sub hf.analyticAt hg.analyticAt

theorem qExpansion_mul_of {a b : ℤ} {f g : ℍ → ℂ} (hf : IsMF a f) (hg : IsMF b g) :
    qExpansion 1 (f * g) = qExpansion 1 f * qExpansion 1 g :=
  UpperHalfPlane.qExpansion_mul hf.analyticAt hg.analyticAt

theorem qExpansion_smul_of {k : ℤ} {f : ℍ → ℂ} (hf : IsMF k f) (c : ℂ) :
    qExpansion 1 (c • f) = C c * qExpansion 1 f := by
  rw [UpperHalfPlane.qExpansion_smul hf.analyticAt c, smul_eq_C_mul]

theorem qExpansion_sum_of {ι : Type*} (s : Finset ι) {k : ℤ} {f : ι → ℍ → ℂ}
    (hf : ∀ i ∈ s, IsMF k (f i)) : qExpansion 1 (∑ i ∈ s, f i) = ∑ i ∈ s, qExpansion 1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using UpperHalfPlane.qExpansion_zero 1
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, IsMF k (f i) := fun i hi => hf i (mem_insert_of_mem hi)
    rw [sum_insert ha, sum_insert ha, qExpansion_add_of (hf a (mem_insert_self a s)) (IsMF.sum s hs),
      ih hs]

/-! ### `E₄`, `Δ` and `Σ_a c_{r,a} E₄^{3(r-a)} Δ^a` -/

theorem isMF_E4 : IsMF 4 ⇑E₄ := ⟨E₄, rfl⟩

theorem isMF_delta : IsMF 12 ⇑CuspForm.discriminant := ⟨deltaMF, rfl⟩

/-- `E₄^{3(r-a)} Δ^a`. -/
noncomputable def termFun (r a : ℕ) : ℍ → ℂ :=
  fun τ => E₄ τ ^ (3 * (r - a)) * CuspForm.discriminant τ ^ a

theorem termFun_eq (r a : ℕ) :
    termFun r a = ⇑((E₄.pow (3 * (r - a))).mul (deltaMF.pow a)) := by
  rw [ModularForm.coe_mul, ModularForm.coe_pow, ModularForm.coe_pow]
  funext τ
  simp only [termFun, Pi.mul_apply, Pi.pow_apply]
  rfl

theorem isMF_termFun {r a : ℕ} (ha : a ≤ r) : IsMF (12 * r) (termFun r a) := by
  rw [termFun_eq]
  refine IsMF.of_eq ?_ ⟨_, rfl⟩
  push_cast [Nat.cast_sub ha]
  ring

theorem qExpansion_termFun (r a : ℕ) :
    qExpansion 1 (termFun r a) =
      PowerSeries.map (Int.castRingHom ℂ) (E4Z ^ (3 * (r - a)) * deltaZ ^ a) := by
  rw [termFun_eq, qExpansion_E₄_pow_mul_deltaMF_pow]

/-- `Σ_{a ≤ r} c_{r,a} E₄(τ)^{3(r-a)} Δ(τ)^a`, the right-hand side of `EsymmIdentity`. -/
noncomputable def Bfun (r : ℕ) (τ : ℍ) : ℂ :=
  ∑ a ∈ range (r + 1), (cCoef r a : ℂ) * E₄ τ ^ (3 * (r - a)) * CuspForm.discriminant τ ^ a

theorem Bfun_eq_sum (r : ℕ) :
    Bfun r = ∑ a ∈ range (r + 1), (cCoef r a : ℂ) • termFun r a := by
  funext τ
  simp only [Bfun, termFun, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem isMF_Bfun (r : ℕ) : IsMF (12 * r) (Bfun r) := by
  rw [Bfun_eq_sum]
  exact IsMF.sum _ fun a ha => (isMF_termFun (Nat.lt_succ_iff.1 (mem_range.1 ha))).smul _

theorem qExpansion_Bfun (r : ℕ) :
    qExpansion 1 (Bfun r) = PowerSeries.map (Int.castRingHom ℂ) (BZ r) := by
  rw [Bfun_eq_sum, qExpansion_sum_of _ fun a ha =>
    (isMF_termFun (Nat.lt_succ_iff.1 (mem_range.1 ha))).smul _]
  rw [BZ, map_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [qExpansion_smul_of (isMF_termFun (Nat.lt_succ_iff.1 (mem_range.1 ha))), qExpansion_termFun,
    map_mul (PowerSeries.map (Int.castRingHom ℂ)) (C (cCoef r a)), PowerSeries.map_C,
    eq_intCast (Int.castRingHom ℂ)]

/-! ### Power sums of the conjugates: `Σᵢ (G τ i)^k = 19 · T₁₉(Δ^k)(τ)` -/

/-- `Σᵢ (G τ i)^k`. -/
noncomputable def Pfun (k : ℕ) (τ : ℍ) : ℂ := ∑ i, G τ i ^ k

/-- `Σᵢ (G τ i)^k = 19 · T₁₉(Δ^k)(τ)`, from the coset formula `natCast_mul_heckeT_apply`. -/
theorem Pfun_eq (k : ℕ) :
    Pfun k = (19 : ℂ) • ⇑(ConjRes.ModularHecke.heckeT 19 (deltaMF.pow k)) := by
  funext τ
  have h := ConjRes.ModularHecke.natCast_mul_heckeT_apply 19 (deltaMF.pow k) τ
  push_cast at h
  rw [Pi.smul_apply, smul_eq_mul, h, Pfun, Fintype.sum_option]
  simp only [G, ModularForm.coe_pow, Pi.pow_apply]
  congr 1
  rw [mul_pow, ← pow_mul, show ((k : ℤ) * 12) = ((12 * k : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast]
  rfl

theorem isMF_heckeT (k : ℕ) :
    IsMF ((k : ℤ) * 12) ⇑(ConjRes.ModularHecke.heckeT 19 (deltaMF.pow k)) :=
  ⟨_, rfl⟩

theorem isMF_Pfun (k : ℕ) : IsMF (12 * k) (Pfun k) := by
  rw [Pfun_eq]
  exact ((isMF_heckeT k).smul 19).of_eq (by ring)

/-- The `q`-expansion of `Σᵢ (G τ i)^k` is `19 · TZ k` (`heckeT19_qExpansion_coeff` and
`qExpansion_deltaMF_pow`). -/
theorem qExpansion_Pfun {k : ℕ} (hk : 1 ≤ k) :
    qExpansion 1 (Pfun k) = PowerSeries.map (Int.castRingHom ℂ) (C 19 * TZ k) := by
  have h19 : (Int.castRingHom ℂ) 19 = 19 := by simp
  rw [Pfun_eq, qExpansion_smul_of (isMF_heckeT k), map_mul, PowerSeries.map_C, h19]
  congr 1
  ext n
  rw [coeff_map, ConjRes.ModularHecke.heckeT19_qExpansion_coeff, qExpansion_deltaMF_pow, TZ,
    coeff_mk, show ((k : ℤ) * 12 - 1) = ((12 * k - 1 : ℕ) : ℤ) by omega, zpow_natCast]
  split_ifs <;> simp only [coeff_map] <;> simp

/-! ### The difference of the two sides of Newton's identity, and the Sturm bound -/

/-- `r Bfun r - (-1)^(r+1) Σ_{a<r} (-1)^a Bfun a · Pfun (r - a)`. -/
noncomputable def Ffun (r : ℕ) (τ : ℍ) : ℂ :=
  (r : ℂ) * Bfun r τ - (-1) ^ (r + 1) * ∑ a ∈ range r, (-1) ^ a * (Bfun a τ * Pfun (r - a) τ)

theorem Ffun_eq (r : ℕ) : Ffun r = (r : ℂ) • Bfun r -
    ((-1) ^ (r + 1) : ℂ) • ∑ a ∈ range r, ((-1) ^ a : ℂ) • (Bfun a * Pfun (r - a)) := by
  funext τ
  simp only [Ffun, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.mul_apply]

theorem isMF_prod {r a : ℕ} (ha : a < r) : IsMF (12 * r) (Bfun a * Pfun (r - a)) :=
  ((isMF_Bfun a).mul (isMF_Pfun (r - a))).of_eq (by push_cast [Nat.cast_sub ha.le]; ring)

theorem isMF_Ffun (r : ℕ) : IsMF (12 * r) (Ffun r) := by
  rw [Ffun_eq]
  exact ((isMF_Bfun r).smul _).sub
    ((IsMF.sum _ fun a ha => (isMF_prod (mem_range.1 ha)).smul _).smul _)

theorem qExpansion_Ffun (r : ℕ) :
    qExpansion 1 (Ffun r) = PowerSeries.map (Int.castRingHom ℂ) (FZ r) := by
  have hP : ∀ a ∈ range r, IsMF (12 * r) (((-1) ^ a : ℂ) • (Bfun a * Pfun (r - a))) :=
    fun a ha => (isMF_prod (mem_range.1 ha)).smul _
  have hS := IsMF.sum (range r) hP
  rw [Ffun_eq, qExpansion_sub_of ((isMF_Bfun r).smul _) (hS.smul _),
    qExpansion_smul_of (isMF_Bfun r), qExpansion_smul_of hS, qExpansion_sum_of _ hP,
    qExpansion_Bfun]
  have h2 : ∀ a ∈ range r, qExpansion 1 (((-1) ^ a : ℂ) • (Bfun a * Pfun (r - a))) =
      PowerSeries.map (Int.castRingHom ℂ) (C ((-1) ^ a) * (BZ a * (C 19 * TZ (r - a)))) := by
    intro a ha
    have ha' := mem_range.1 ha
    have hc : (Int.castRingHom ℂ) ((-1) ^ a) = (-1) ^ a := by simp
    rw [qExpansion_smul_of (isMF_prod ha'), qExpansion_mul_of (isMF_Bfun a) (isMF_Pfun _),
      qExpansion_Bfun, qExpansion_Pfun (by omega),
      map_mul (PowerSeries.map (Int.castRingHom ℂ)) (C ((-1) ^ a)),
      map_mul (PowerSeries.map (Int.castRingHom ℂ)) (BZ a), PowerSeries.map_C, hc]
  have h1 : (Int.castRingHom ℂ) (r : ℤ) = (r : ℂ) := by simp
  have h3 : (Int.castRingHom ℂ) ((-1) ^ (r + 1)) = (-1) ^ (r + 1) := by simp
  rw [sum_congr rfl h2, FZ]
  simp only [map_sub, map_mul, map_sum, PowerSeries.map_C, h1, h3]

/-- **Sturm bound**: `Ffun r = 0` for `1 ≤ r ≤ 20` (weight `12 r`, and the first `r + 1`
coefficients of its `q`-expansion vanish by the kernel computation `coeff_FZ`). -/
theorem Ffun_eq_zero {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ 20) : Ffun r = 0 := by
  obtain ⟨F, hF⟩ := isMF_Ffun r
  have hq : qExpansion 1 F = PowerSeries.map (Int.castRingHom ℂ) (FZ r) := by
    rw [hF, qExpansion_Ffun]
  have hord : ((r + 1 : ℕ) : ℕ∞) ≤ (qExpansion 1 F).order := by
    refine PowerSeries.nat_le_order _ _ fun i hi => ?_
    rw [hq, coeff_map, coeff_FZ hr1 hr (by omega), map_zero]
  have h0 : F = 0 := by
    refine ModularForm.sturm_bound_levelOne (lt_of_lt_of_le ?_ hord)
    rw [show (12 * (r : ℤ)) = ((12 * r : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast,
      Nat.mul_div_cancel_left r (by norm_num)]
    exact_mod_cast Nat.lt_succ_self r
  rw [← hF, h0, FunLike.coe_zero]

end ConjRes.BoylanSwati.Modular
