import ConjRes.Reflection23.Joint
import ConjRes.Reflection23.OrdCount
import ConjRes.Reflection23.ReflCount

open ConjRes.Reflection Filter Topology
namespace ConjRes.Reflection23

theorem factor_complexity (n : ℕ) (hn : 7 ≤ n) : C z n = 4*n-5 := by
  obtain ⟨w, hw, hc⟩ := count_width _ _ _ _ Ord.spec n _ (ordinary_card n)
  have h := Ord.formula w (hw ▸ hn)
  rw [hw, hc] at h
  omega

theorem reflection_complexity (n : ℕ) (hn : 8 ≤ n) : r z n = 3*n-4 := by
  obtain ⟨w, hw, hc⟩ := count_width _ _ _ _ Refl.spec n _ (reflection_card n)
  have h := Refl.formula w (hw ▸ hn)
  rw [hw, hc] at h
  omega

/-- An eventually periodic word has at most one representative per position
before the end of its first periodic block, at every factor length. -/
theorem bounded_complexity_of_period {α : Type*} (u : ℕ → α) (N p : ℕ) (hp : 0 < p)
    (h : ∀ i ≥ N, u (i+p) = u i) (n : ℕ) : C u n ≤ N+p := by
  let f (j : Fin (N+p)) : Fac u n := ⟨factor u n j, j, rfl⟩
  have onto : Function.Surjective f := by
    rintro ⟨_, i, rfl⟩
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases hi : i < N+p
      · exact ⟨⟨i, hi⟩, rfl⟩
      · obtain ⟨j, hj⟩ := ih (i-p) (by omega)
        refine ⟨j, hj.trans (Subtype.ext (funext fun k => ?_))⟩
        change u (i-p+k.val) = u (i+k.val)
        simpa only [show i-p+k.val+p = i+k.val by omega] using (h (i-p+k.val) (by omega)).symm
  simpa [C] using Nat.card_le_card_of_surjective f onto

theorem z_aperiodic : aperiodic z := by
  rintro ⟨N,p,hp,h⟩
  have bound := bounded_complexity_of_period z N p hp h (N+p+7)
  rw [factor_complexity _ (by omega)] at bound
  omega

/-- Each occurrence of 0 regenerates the prefix at every substitution depth. -/
private theorem prefix_copy (t k : ℕ) (hk : k < 3^t) : x (3^t+k) = x k := by
  induction t generalizing k with
  | zero =>
    have : k = 0 := by simpa using hk
    simpa [this, digit] using x_digit 0 1
  | succ t ih =>
    rw [pow_succ] at hk ⊢
    have e : 3*(3^t+k/3)+(rem3 k).val = 3^t*3+k := by dsimp [rem3]; omega
    have e' : 3*(k/3)+(rem3 k).val = k := by dsimp [rem3]; omega
    rw [← e, x_digit, ih _ (by omega), ← x_digit, e']

/-- Every finite factor recurs beyond every prescribed position. -/
theorem z_recurrent (n i B : ℕ) : ∃ j ≥ B, factor z n j = factor z n i := by
  let t := B+i+n
  have large (k : ℕ) : k < 3^k := by
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ]; omega
  have ht := large t
  refine ⟨3^t+i, by dsimp [t] at *; omega, ?_⟩
  funext k
  exact congrArg pi (by simpa [Nat.add_assoc] using prefix_copy t (i+k.val) (by dsimp [t] at *; omega))

/-- DFA acceptance on any ternary expansion, including expansions padded
with leading zeros. The unique transition out of state 0 reads a 2. -/
theorem z_digits (w : List Digit) : z (read id w) = 1 ↔
    ∃ a b : List Digit, w = a ++ 2 :: b ∧ (∀ k ∈ a, k ≠ 2) ∧ (∀ k ∈ b, k ≠ 0) := by
  have zero (s : List Digit) : x (read id s) = 0 ↔ ∀ k ∈ s, k ≠ 2 := by
    induction s using List.reverseRecOn with
    | nil => simp
    | append_singleton s d ih =>
      rw [read_snoc, x_digit]
      have step : ∀ a b : Digit, digit a b = 0 ↔ a = 0 ∧ b ≠ 2 := by decide
      simp [step, ih, or_imp, forall_and]
  have one (s : List Digit) : x (read id s) = 1 →
      ∃ a b : List Digit, s = a ++ 2 :: b ∧ (∀ k ∈ a, k ≠ 2) ∧ (∀ k ∈ b, k ≠ 0) := by
    induction s using List.reverseRecOn with
    | nil => simp
    | append_singleton s d ih =>
      rw [read_snoc, x_digit]
      have step : ∀ a b : Digit, digit a b = 1 ↔ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b ≠ 0) := by decide
      rintro h
      rcases (step _ _).mp h with ⟨h₀,rfl⟩ | ⟨h₁,hd⟩
      · exact ⟨s,[],rfl,(zero s).mp h₀,by simp⟩
      · obtain ⟨a,b,rfl,ha,hb⟩ := ih h₁
        exact ⟨a,b++[d],by simp,ha,by simpa [or_imp, forall_and] using And.intro hb hd⟩
  have coding : ∀ a, pi a = 1 ↔ a = 1 := by decide
  rw [z, coding]
  refine ⟨one w, ?_⟩
  rintro ⟨a,b,rfl,ha,hb⟩
  induction b using List.reverseRecOn with
  | nil => rw [read_snoc, x_digit, (zero a).mpr ha]; decide
  | append_singleton b d ih =>
    have hb' : (∀ k ∈ b, k ≠ 0) ∧ d ≠ 0 := by simpa [or_imp, forall_and] using hb
    rw [show a ++ 2 :: (b ++ [d]) = (a ++ 2 :: b) ++ [d] by simp, read_snoc, x_digit, ih hb'.1]
    simp [digit,hb'.2]

theorem ratio_limit : Tendsto (fun n => (r z n : ℝ) / C z n) atTop (𝓝 (3/4)) := by
  have small : Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have num := (tendsto_const_nhds (x := (3:ℝ))).sub ((tendsto_const_nhds (x := (4:ℝ))).mul small)
  have den := (tendsto_const_nhds (x := (4:ℝ))).sub ((tendsto_const_nhds (x := (5:ℝ))).mul small)
  have lim := num.div den (by norm_num)
  apply (show Tendsto (fun n : ℕ => ((3:ℝ)-4*(1/n))/(4-5*(1/n))) atTop (𝓝 (3/4)) by
    simpa [Pi.div_def] using lim).congr'
  filter_upwards [eventually_ge_atTop 8] with n hn
  rw [reflection_complexity n hn, factor_complexity n (by omega),
    Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  have hp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  field_simp
  <;> ring

theorem not_BDPConjecture35 : ¬ BDPConjecture35 := by
  intro h
  have e := h (Fin 2) z z_aperiodic (3/4) ratio_limit
  norm_num at e

end ConjRes.Reflection23
