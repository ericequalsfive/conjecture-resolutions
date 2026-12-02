import Mathlib

namespace ConjRes.Reflection

open Filter Topology

abbrev Letter := Fin 3
abbrev Digit := Fin 3

def factor {α : Type*} (u : ℕ → α) (n i : ℕ) : Fin n → α :=
  fun j => u (i + j.val)

def Fac {α : Type*} (u : ℕ → α) (n : ℕ) := Set.range (factor u n)

noncomputable def C {α : Type*} (u : ℕ → α) (n : ℕ) := Nat.card (Fac u n)

def rev {α : Type*} {n : ℕ} (w : Fin n → α) : Fin n → α := w ∘ Fin.rev

@[simp] theorem rev_rev {α : Type*} {n : ℕ} (w : Fin n → α) : rev (rev w) = w := by
  funext j
  simp [rev]

def reflSetoid {α : Type*} (u : ℕ → α) (n : ℕ) : Setoid (Fac u n) where
  r a b := b.val = a.val ∨ b.val = rev a.val
  iseqv := {
    refl := fun _ => Or.inl rfl
    symm := by
      rintro a b (h | h)
      · exact Or.inl h.symm
      · exact Or.inr (by simp [h])
    trans := by
      rintro a b c (h | h) (h' | h') <;> simp_all }

noncomputable def r {α : Type*} (u : ℕ → α) (n : ℕ) :=
  Nat.card (Quotient (reflSetoid u n))

def aperiodic {α : Type*} (u : ℕ → α) : Prop :=
  ¬ ∃ N p, 0 < p ∧ ∀ i ≥ N, u (i+p) = u i

def BDPConjecture35 : Prop :=
  ∀ (α : Type) [Fintype α] (u : ℕ → α), aperiodic u → ∀ L : ℝ,
    Tendsto (fun n => (r u n : ℝ) / C u n) atTop (𝓝 L) → L = 1/2 ∨ L = 1

def digit (a d : Digit) : Letter :=
  if a = 0 then (if d = 2 then 1 else 0)
  else if a = 1 then (if d = 0 then 2 else 1) else 2

def phi (a : Letter) := [digit a 0, digit a 1, digit a 2]

theorem phi_images : phi 0 = [0,0,1] ∧ phi 1 = [2,1,1] ∧ phi 2 = [2,2,2] := by decide

def rem3 (i : ℕ) : Digit := ⟨i%3, by omega⟩

def x (i : ℕ) : Letter :=
  if h : i = 0 then 0 else digit (x (i/3)) (rem3 i)
termination_by i
decreasing_by omega

@[simp] theorem x_zero : x 0 = 0 := by rw [x]; rfl

theorem x_digit (i : ℕ) (d : Digit) : x (3*i+d.val) = digit (x i) d := by
  rw [x]
  split_ifs with h
  · have hi : i = 0 := by omega
    have hd : d = 0 := Fin.ext (by omega)
    subst i; subst d; rw [x_zero]; rfl
  · have hq : (3*i+d.val)/3 = i := by omega
    have hr : rem3 (3*i+d.val) = d := Fin.ext (by dsimp [rem3]; omega)
    rw [hq,hr]

theorem x_fixed (i : ℕ) : [x (3*i), x (3*i+1), x (3*i+2)] = phi (x i) := by
  simpa [phi] using congrArg₂ List.cons (x_digit i 0)
    (congrArg₂ List.cons (x_digit i 1) (congrArg (fun a => [a]) (x_digit i 2)))

theorem x_unique (u : ℕ → Letter) (h₀ : u 0 = 0)
    (h : ∀ i d, u (3*i+(d : Digit).val) = digit (u i) d) : u = x := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simpa [hn] using h₀
    · have e : 3*(n/3)+(rem3 n).val = n := by dsimp [rem3]; omega
      simpa only [e] using (h (n/3) (rem3 n)).trans
        ((congrArg (fun a => digit a (rem3 n)) (ih (n/3) (by omega))).trans
          (x_digit (n/3) (rem3 n)).symm)

end ConjRes.Reflection

