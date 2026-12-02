import ConjRes.Reflection.Joint
import ConjRes.Reflection.Aperiodic
import ConjRes.Reflection.OrdCount
import ConjRes.Reflection.ReflCount

namespace ConjRes.Reflection

open Filter Topology

private theorem width (n B : ℕ) : ∃ w : List Digit, read id w = n ∧ B ≤ 3^(0::0::w).length := by
  let k := max n B
  have large (t : ℕ) : t < 3^t := by
    induction t with
    | zero => decide
    | succ t ih => rw [pow_succ]; omega
  obtain ⟨u,hu,hr⟩ := lift_track (List.replicate k ()) (k := n)
    (by simp; exact (le_max_left n B).trans_lt (large k))
  have hk : u.length = k := by simpa using congrArg List.length hu
  exact ⟨u.map Prod.snd, by simpa using hr, by
    simp only [List.length_cons,List.length_map,hk]
    exact (le_max_right n B).trans ((by omega : k ≤ k+1+1).trans (large _).le)⟩

private theorem count_width {Q : Type} (t : Q → INd → Q) (out : Q → Bool) (q : Q)
    (v : Bool) (hs : ∀ w : List INd, out (w.foldl t q) = true ↔
      novel v (read Prod.fst w) (read Prod.snd w)) (n c : ℕ)
    (hc : ∃ B, ∀ b ≥ B, intervalCount (fun i => novel v i n) 0 b = c) :
    ∃ w : List Digit, read id w = n ∧ weight t out q (0::0::w) = c := by
  obtain ⟨B,hB⟩ := hc
  obtain ⟨w,hw,hb⟩ := width n B
  refine ⟨w,hw,?_⟩
  have h := weight_interval t out q v hs (0::0::w) []
  simp only [List.foldl_nil, read_nil,zero_mul,zero_add,read_cons,id_eq,Fin.val_zero,hw] at h
  rw [h,hB _ hb]

/-- Ordinary complexity for every positive length. -/
theorem factor_complexity (n : ℕ) (hn : 1 ≤ n) : C x n = 4*n-1 := by
  obtain ⟨w,hw,hc⟩ := count_width _ _ _ _ Joint.Ord.spec n _ (ordinary_card n)
  have h := Joint.Ord.formula w (hw ▸ hn)
  rw [hw,hc] at h
  omega

/-- Reflection complexity, counting reversal classes even for a language
which is not closed under reversal. -/
theorem reflection_complexity (n : ℕ) (hn : 8 ≤ n) : r x n = 3*n := by
  obtain ⟨w,hw,hc⟩ := count_width _ _ _ _ Joint.Refl.spec n _ (reflection_card n)
  have h := Joint.Refl.formula w (hw ▸ hn)
  rw [hw,hc] at h
  omega

theorem ratio_limit : Tendsto (fun n => (r x n : ℝ) / C x n) atTop (𝓝 (3/4)) := by
  have den : Tendsto (fun n : ℕ => (4:ℝ) - 1/n) atTop (𝓝 (4-0)) :=
    tendsto_const_nhds.sub tendsto_one_div_atTop_nhds_zero_nat
  have lim := (tendsto_const_nhds (x := (3:ℝ))).div den (by norm_num)
  apply (show Tendsto (fun n : ℕ => (3:ℝ)/(4-1/n)) atTop (𝓝 (3/4)) by
    simpa only [Pi.div_def, sub_zero] using lim).congr'
  filter_upwards [eventually_ge_atTop 8] with n hn
  rw [reflection_complexity n hn,factor_complexity n (by omega),Nat.cast_sub (by omega)]
  push_cast
  have hp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  field_simp

theorem not_BDPConjecture35 : ¬ BDPConjecture35 := by
  intro h
  have e := h Letter x x_aperiodic (3/4) ratio_limit
  norm_num at e

end ConjRes.Reflection

