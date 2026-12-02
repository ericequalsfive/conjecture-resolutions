import ConjRes.Spectrum.Counting
import ConjRes.Spectrum.Density

/-! The reflection-complexity spectrum of recurrent aperiodic binary words. -/

namespace ConjRes.Spectrum

open ConjRes.Reflection Filter Topology

private theorem ratio_error {a t A B R D : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (ht : 4 ≤ t)
    (hA : 2*A = t*(t+1)) (hB : B ≤ a*A) (hB' : a*A ≤ B+t) (hB₀ : 0 ≤ B)
    (hD : A+B ≤ D) (hD' : D ≤ A+B+16*(t+4))
    (hR : A ≤ R) (hR' : R ≤ A+16*(t+4)) :
    |R/D - 1/(1+a)| ≤ 130/(t+1) := by
  have h₁ : 0 < 1+a := by linarith
  have h₂ : 0 < t+1 := by linarith
  have h₃ : 0 < D := by nlinarith [mul_pos (by linarith : 0 < t) h₂]
  have h₄ : 0 < D*(1+a) := mul_pos h₃ h₁
  have hlow := mul_le_mul_of_nonneg_right hR h₁.le
  have hhigh := mul_le_mul_of_nonneg_right hR' h₁.le
  have hM : 16*(t+4)*a ≤ 16*(t+4) := by nlinarith [mul_nonneg (by linarith : 0 ≤ t+4) (sub_nonneg.mpr ha')]
  have herr : |R*(1+a)-D| ≤ 65*t := by
    rw [abs_le]
    constructor <;> linarith
  have hid : R/D - 1/(1+a) = (R*(1+a)-D)/(D*(1+a)) := by field_simp
  rw [hid, abs_div, abs_of_pos h₄, div_le_div_iff₀ h₄ h₂]
  calc
    _ ≤ 65*t*(t+1) := mul_le_mul_of_nonneg_right herr h₂.le
    _ ≤ _ := by nlinarith [mul_nonneg h₃.le ha]

theorem seq_ratio_limit {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Tendsto (fun n => (r (seq (selected a)) n : ℝ) / C (seq (selected a)) n)
      atTop (𝓝 (1/(1+a))) := by
  apply (tendsto_add_atTop_iff_nat 3).mp
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero_norm' (a := fun t : ℕ => 130 / ((t : ℝ)+1))
  · filter_upwards [eventually_ge_atTop 4] with t ht
    simp only [Real.norm_eq_abs, abs_abs]
    obtain ⟨hD,hD',hR,hR'⟩ := complexity_bounds (selected a) t
    obtain ⟨hB,hB'⟩ := selected_bounds ha ha' t
    exact ratio_error ha ha' (by exact_mod_cast ht) (by exact_mod_cast all_count_twice t)
      hB hB' (by positivity) (by exact_mod_cast hD) (by exact_mod_cast hD')
      (by exact_mod_cast hR) (by exact_mod_cast hR')
  · simpa [div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 130

/-- Every point of the closed interval is attained with recurrence. -/
theorem spectrum_surj_recurrent (L : ℝ) (hL : 1/2 ≤ L) (hL' : L ≤ 1) :
    ∃ u : ℕ → Fin 2, aperiodic u ∧
      (∀ n i B, ∃ j ≥ B, factor u n j = factor u n i) ∧
      Tendsto (fun n => (r u n : ℝ) / C u n) atTop (𝓝 L) := by
  have hpos : 0 < L := by linarith
  let a := 1/L-1
  have ha : 0 ≤ a := by dsimp [a]; rw [sub_nonneg, le_div_iff₀ hpos]; linarith
  have ha' : a ≤ 1 := by dsimp [a]; rw [sub_le_iff_le_add, div_le_iff₀ hpos]; linarith
  refine ⟨seq (selected a), seq_aperiodic _, seq_recurrent _, ?_⟩
  have h : 1/(1+a) = L := by dsimp [a]; field_simp; ring
  simpa only [h] using seq_ratio_limit ha ha'

theorem spectrum_surj (L : ℝ) (hL : 1/2 ≤ L) (hL' : L ≤ 1) :
    ∃ u : ℕ → Fin 2, aperiodic u ∧
      Tendsto (fun n => (r u n : ℝ) / C u n) atTop (𝓝 L) := by
  obtain ⟨u,hu,_,hl⟩ := spectrum_surj_recurrent L hL hL'
  exact ⟨u,hu,hl⟩

theorem limit_set_eq :
    {L : ℝ | ∃ u : ℕ → Fin 2, aperiodic u ∧
      Tendsto (fun n => (r u n : ℝ) / C u n) atTop (𝓝 L)} = Set.Icc (1/2) 1 := by
  ext L
  constructor
  · rintro ⟨u,_,h⟩
    exact ReflectionX.limit_mem_Icc_fintype _ u L h
  · exact fun h => spectrum_surj L h.1 h.2

theorem limit_set_eq_recurrent :
    {L : ℝ | ∃ u : ℕ → Fin 2, aperiodic u ∧
      (∀ n i B, ∃ j ≥ B, factor u n j = factor u n i) ∧
      Tendsto (fun n => (r u n : ℝ) / C u n) atTop (𝓝 L)} = Set.Icc (1/2) 1 := by
  ext L
  constructor
  · rintro ⟨u,_,_,h⟩
    exact ReflectionX.limit_mem_Icc_fintype _ u L h
  · exact fun h => spectrum_surj_recurrent L h.1 h.2

theorem limit_set_eq_finite :
    {L : ℝ | ∃ (α : Type) (_ : Finite α) (u : ℕ → α), aperiodic u ∧
      Tendsto (fun n => (r u n : ℝ) / C u n) atTop (𝓝 L)} = Set.Icc (1/2) 1 := by
  ext L
  constructor
  · rintro ⟨α,hα,u,_,hl⟩
    let := Fintype.ofFinite α
    exact ReflectionX.limit_mem_Icc_fintype α u L hl
  · rintro ⟨h,h'⟩
    obtain ⟨u,hu,hl⟩ := spectrum_surj L h h'
    exact ⟨Fin 2,inferInstance,u,hu,hl⟩

end ConjRes.Spectrum
