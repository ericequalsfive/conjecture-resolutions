import ConjRes.Reflection.Windows

namespace ConjRes.Reflection

theorem read_cons {A} (f : A → Digit) (a : A) (w : List A) :
    read f (a::w) = (f a).val * 3^w.length + read f w := by
  induction w using List.reverseRecOn with
  | nil => simp [read]
  | append_singleton w b ih =>
    change read f ((a::w) ++ [b]) = _
    rw [read_snoc,ih]
    simp [pow_succ]
    ring

def cmpHigh (old a b : Digit) : Digit := if a = b then old else cmp3 a.val b.val

theorem cmp_cons (a : IJN) (w : List IJN) :
    cmp3 (read idig (a::w)) (read jdig (a::w)) =
      cmpHigh (cmp3 (read idig w) (read jdig w)) (idig a) (jdig a) := by
  rw [read_cons,read_cons]
  have hi := read_lt idig w
  have hj := read_lt jdig w
  unfold cmpHigh
  split_ifs with h
  · simp [h,cmp3]
  · have e : (idig a).val ≠ (jdig a).val := fun e => h (Fin.ext e)
    rcases lt_or_gt_of_ne e with e | e
    · have hle := Nat.mul_le_mul_right (3^w.length) (Nat.succ_le_of_lt e)
      rw [Nat.succ_mul] at hle
      simp [cmp3,e,show (idig a).val*3^w.length + read idig w <
        (jdig a).val*3^w.length + read jdig w by omega]
    · have hle := Nat.mul_le_mul_right (3^w.length) (Nat.succ_le_of_lt e)
      rw [Nat.succ_mul] at hle
      simp [cmp3, show ¬(idig a).val < (jdig a).val by omega,
        show (idig a).val ≠ (jdig a).val by omega,
        show ¬(idig a).val*3^w.length + read idig w <
          (jdig a).val*3^w.length + read jdig w by omega,
        show (idig a).val*3^w.length + read idig w ≠
          (jdig a).val*3^w.length + read jdig w by omega]

def earlier (v : Bool) (i n : ℕ) := ∃ j < i, eqWindow v i j n

/-- The second projection guesses an earlier starting position. -/
theorem earlier_run {S Q T : Type*} (v : Bool)
    (s₀ : S) (sstep : S → IJN → S) (bad : S → Bool)
    (hbad : ∀ w : List IJN, bad (w.reverse.foldl sstep s₀) = true ↔
      ¬ eqWindow v (read idig w) (read jdig w) (read ndig w))
    (q₀ : Q) (p : Q → IJN → Q) (st : Q → S) (cmp : Q → Digit)
    (hq : st q₀ = s₀ ∧ cmp q₀ = 1)
    (hp : ∀ q a, st (p q a) = sstep (st q) a ∧ cmp (p q a) = cmpHigh (cmp q) (idig a) (jdig a))
    (t₀ : T) (t : T → INd → T) (m : T → Q → Bool)
    (hm : ∀ q, m t₀ q = (!bad (st q) && cmp q == 2))
    (hs : ∀ s q a, m (t s a) q = true ↔ ∃ j, m s (p q (a,j)) = true)
    (w : List INd) :
    m (w.foldl t t₀) q₀ = true ↔ earlier v (read Prod.fst w) (read Prod.snd w) := by
  have run (u : List IJN) : st (u.reverse.foldl p q₀) = u.reverse.foldl sstep s₀ ∧
      cmp (u.reverse.foldl p q₀) = cmp3 (read idig u) (read jdig u) := by
    induction u with
    | nil => exact hq
    | cons a u ih =>
      simp only [List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,cmp_cons]
      exact ⟨(hp _ _).1.trans (by rw [ih.1]), (hp _ _).2.trans (by rw [ih.2])⟩
  have acc (u : List IJN) : m t₀ (u.reverse.foldl p q₀) = true ↔
      read jdig u < read idig u ∧ eqWindow v (read idig u) (read jdig u) (read ndig u) := by
    rw [hm,(run u).1,(run u).2,Bool.and_eq_true,beq_iff_eq,cmp3_gt]
    have hb := hbad u
    cases h : bad (u.reverse.foldl sstep s₀) <;> rw [h] at hb <;> simp at hb <;> simp [hb]
  have proj := project_track p t m t₀ hs w.reverse q₀
  rw [List.reverse_reverse] at proj
  rw [proj]
  constructor
  · rintro ⟨u,hu,h⟩
    have he : u.reverse.map Prod.fst = w := by rw [List.map_reverse,hu,List.reverse_reverse]
    have ha := (acc u.reverse).mp (by simpa using h)
    rw [← he,read_map,read_map]
    exact ⟨read jdig u.reverse,ha⟩
  · rintro ⟨j,hj,he⟩
    obtain ⟨u,hu,hr⟩ := lift_track w (hj.trans (read_lt Prod.fst w))
    refine ⟨u.reverse,by simp [List.map_reverse,hu],(acc u).mpr ⟨?_,?_⟩⟩
    · change read Prod.snd u < _
      rw [hr]
      rw [← hu,read_map] at hj
      exact hj
    · change eqWindow v _ (read Prod.snd u) _
      rw [hr]
      rw [← hu,read_map,read_map] at he
      exact he

end ConjRes.Reflection

