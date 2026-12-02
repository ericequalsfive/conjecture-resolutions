import ConjRes.Reflection.Basic

namespace ConjRes.Reflection

/-- Value of a most-significant-first ternary track. -/
def read {A : Type*} (f : A → Digit) (w : List A) : ℕ :=
  w.foldl (fun v a => 3*v+(f a).val) 0

@[simp] theorem read_nil {A} (f : A → Digit) : read f [] = 0 := rfl

@[simp] theorem read_snoc {A} (f : A → Digit) (w : List A) (a : A) :
    read f (w ++ [a]) = 3 * read f w + (f a).val := by simp [read]

@[simp] theorem read_map {A B} (f : B → Digit) (g : A → B) (w : List A) :
    read f (w.map g) = read (fun a => f (g a)) w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih => simp [ih]

theorem read_lt {A} (f : A → Digit) (w : List A) : read f w < 3^w.length := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w a ih => simp [pow_succ]; omega

/-- Lift an observed track by adjoining the digits of an arbitrary bounded witness. -/
theorem lift_track {A : Type*} (w : List A) {k : ℕ} (hk : k < 3^w.length) :
    ∃ v : List (A × Digit), v.map Prod.fst = w ∧ read Prod.snd v = k := by
  induction w using List.reverseRecOn generalizing k with
  | nil =>
    have : k = 0 := by simpa using hk
    exact ⟨[], rfl, this.symm⟩
  | append_singleton w a ih =>
    simp [pow_succ] at hk
    obtain ⟨v,hv,hk'⟩ := ih (k := k/3) (by omega)
    exact ⟨v ++ [(a,rem3 k)], by simp [hv], by simp [hk', rem3]; omega⟩

/-- Reverse determinization with one existentially quantified digit track. -/
theorem project_track {A Q S : Type*} (p : Q → A × Digit → Q) (t : S → A → S)
    (m : S → Q → Bool) (s₀ : S)
    (step : ∀ s q a, m (t s a) q = true ↔ ∃ k, m s (p q (a,k)) = true)
    (w : List A) (q : Q) :
    m (w.reverse.foldl t s₀) q = true ↔
      ∃ v : List (A × Digit), v.map Prod.fst = w ∧ m s₀ (v.foldl p q) = true := by
  induction w generalizing q with
  | nil => simp
  | cons a w ih =>
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, step, ih]
    constructor
    · rintro ⟨k,v,hv,hm⟩
      exact ⟨(a,k)::v, by simp [hv], hm⟩
    · rintro ⟨v,hv,hm⟩
      cases v with
      | nil => simp at hv
      | cons b v =>
        obtain ⟨e,hv⟩ := List.cons.inj hv
        exact ⟨b.2,v,hv,by simpa [← e] using hm⟩

abbrev INd := Digit × Digit
abbrev IJN := INd × Digit
abbrev IJNK := IJN × Digit

def idig (a : IJN) := a.1.1
def ndig (a : IJN) := a.1.2
def jdig (a : IJN) := a.2

def eqWindow (revOrder : Bool) (i j n : ℕ) : Prop :=
  ∀ k < n, x (i+k) = x (j + (if revOrder then n-1-k else k))

def novel (reflection : Bool) (i n : ℕ) : Prop :=
  ¬ ∃ j < i, eqWindow false i j n ∨ (reflection = true ∧ eqWindow true i j n)

end ConjRes.Reflection

