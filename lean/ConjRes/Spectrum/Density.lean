import ConjRes.Spectrum.Patterns

namespace ConjRes.Spectrum

open Finset
open scoped Classical
noncomputable section

/-- A set of separations whose prefix of length k has exactly floor(a*k) members. -/
def selected (a : ℝ) : Set ℕ := {d | ⌊a*d⌋₊ < ⌊a*(d+1)⌋₊}

theorem selected_count {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (k : ℕ) :
    Nat.count (· ∈ selected a) k = ⌊a*k⌋₊ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h₀ : 0 ≤ a*(k : ℝ) := by positivity
    have hl : ⌊a*k⌋₊ ≤ ⌊a*((k : ℝ)+1)⌋₊ := Nat.floor_mono (by linarith)
    have hu : ⌊a*((k : ℝ)+1)⌋₊ ≤ ⌊a*k⌋₊ + 1 := by
      rw [← Nat.floor_add_one h₀]
      apply Nat.floor_mono
      linarith
    rw [Nat.count_succ, ih, Nat.cast_succ]
    by_cases h : k ∈ selected a
    · rw [ite_eq_left h]
      change ⌊a*(k : ℝ)⌋₊ < ⌊a*((k : ℝ)+1)⌋₊ at h
      omega
    · rw [ite_eq_right h]
      change ¬⌊a*(k : ℝ)⌋₊ < ⌊a*((k : ℝ)+1)⌋₊ at h
      omega

theorem params_count (P : Set ℕ) (t : ℕ) :
    (params t P).card = ∑ k ∈ range t, Nat.count (· ∈ P) (k+1) := by
  classical
  have hrow (m : ℕ) :
      (univ.filter (fun d : Fin m => d.val ∈ P)).card = Nat.count (· ∈ P) m := by
    rw [Nat.count_eq_card_filter_range, card_filter, card_filter]
    exact Fin.sum_univ_eq_sum_range (fun d => if d ∈ P then 1 else 0) m
  rw [params, card_sigma]
  simp_rw [hrow]
  exact Fin.sum_univ_eq_sum_range (fun k => Nat.count (· ∈ P) (k+1)) t

theorem all_count (t : ℕ) :
    (params t Set.univ).card = ∑ k ∈ range t, (k+1) := by
  classical
  rw [params, card_sigma]
  simpa using Fin.sum_univ_eq_sum_range (fun k : ℕ => k+1) t

theorem all_count_twice (t : ℕ) :
    2*(params t Set.univ).card = t*(t+1) := by
  rw [all_count]
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, Nat.mul_add, ih]
    ring

theorem selected_bounds {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (t : ℕ) :
    let A : ℝ := (params t Set.univ).card
    let B : ℝ := (params t (selected a)).card
    B ≤ a*A ∧ a*A ≤ B+t := by
  classical
  dsimp only
  rw [params_count, all_count]
  simp_rw [selected_count ha ha']
  push_cast
  rw [mul_sum]
  refine ⟨sum_le_sum fun k _ => Nat.floor_le (by positivity), ?_⟩
  calc
    _ ≤ ∑ k ∈ range t, ((⌊a*((k : ℝ)+1)⌋₊ : ℝ)+1) :=
      sum_le_sum fun k _ => (Nat.lt_floor_add_one _).le
    _ = _ := by simp [sum_add_distrib]

end
end ConjRes.Spectrum
