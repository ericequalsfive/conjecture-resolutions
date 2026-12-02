import ConjRes.Reflection.Digits

namespace ConjRes.Reflection

noncomputable def intervalCount (P : ℕ → Prop) (b l : ℕ) : ℕ := by
  classical exact ((List.range' b l).filter (fun i => decide (P i))).length

theorem interval_add (P : ℕ → Prop) (b l m : ℕ) :
    intervalCount P b (l+m) = intervalCount P b l + intervalCount P (b+l) m := by
  classical simp [intervalCount,← List.range'_append_1]

@[simp] theorem interval_one (P : ℕ → Prop) (b : ℕ) [Decidable (P b)] :
    intervalCount P b 1 = if P b then 1 else 0 := by
  classical by_cases h : P b <;> simp [intervalCount,List.range',h]

/-- In a finite quotient, every class eventually has its first representative
in the bounded interval used by a fixed-width digit calculation. -/
theorem first_card {β : Type*} [Finite β] (f : ℕ → β) (onto : Function.Surjective f)
    (P : ℕ → Prop) (hP : ∀ i, P i ↔ ¬∃ j < i, f j = f i) :
    ∃ B, ∀ b ≥ B, intervalCount P 0 b = Nat.card β := by
  classical
  letI := Fintype.ofFinite β
  let first (y : β) := Nat.find (onto y)
  have hf (y : β) : f (first y) = y := Nat.find_spec (onto y)
  have hfirst (i : ℕ) : P i ↔ first (f i) = i := by
    rw [hP]
    have le : first (f i) ≤ i := Nat.find_min' (onto (f i)) rfl
    constructor
    · intro h
      exact le_antisymm le (Nat.le_of_not_gt (fun hlt => h ⟨_,hlt,hf _⟩))
    · rintro e ⟨j,hj,he⟩
      have : first (f i) ≤ j := Nat.find_min' (onto (f i)) he
      omega
  refine ⟨Finset.univ.sup first + 1, fun b hb => ?_⟩
  let l := (List.range b).filter (fun i => decide (P i))
  have hl : l.toFinset = Finset.univ.image first := by
    ext i
    simp only [l,List.mem_toFinset,List.mem_filter,List.mem_range,decide_eq_true_eq,
      Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · intro h
      exact ⟨f i,(hfirst i).mp h.2⟩
    · rintro ⟨y,rfl⟩
      have := Finset.le_sup (f := first) (Finset.mem_univ y)
      exact ⟨by omega,(hfirst _).mpr (by rw [hf])⟩
  have hi : Function.Injective first := Function.LeftInverse.injective hf
  unfold intervalCount
  rw [← List.range_eq_range']
  change l.length = Nat.card β
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _),hl,
    Finset.card_image_of_injective _ hi,Finset.card_univ,Nat.card_eq_fintype_card]

def wordAt (n i : ℕ) : Fac x n := ⟨factor x n i, i, rfl⟩

theorem wordAt_onto (n : ℕ) : Function.Surjective (wordAt n) := by
  rintro ⟨_,i,rfl⟩
  exact ⟨i,rfl⟩

theorem same_word (i j n : ℕ) : factor x n i = factor x n j ↔ eqWindow false i j n := by
  constructor
  · exact fun h k hk => congrFun h ⟨k,hk⟩
  · exact fun h => funext fun k => h k k.isLt

theorem reverse_word (i j n : ℕ) : factor x n i = rev (factor x n j) ↔ eqWindow true i j n := by
  have e (k : Fin n) : k.rev.val = n-1-k.val := by change n - (k.val+1) = _; omega
  constructor
  · intro h k hk
    simpa only [factor,rev,Function.comp_apply,e,Bool.true_eq, ↓reduceIte] using congrFun h ⟨k,hk⟩
  · intro h
    funext k
    simpa only [factor,rev,Function.comp_apply,e,Bool.true_eq, ↓reduceIte] using h k k.isLt

theorem ordinary_card (n : ℕ) : ∃ B, ∀ b ≥ B,
    intervalCount (fun i => novel false i n) 0 b = C x n := by
  apply first_card (wordAt n) (wordAt_onto n)
  intro i
  simp only [novel,Bool.false_eq_true,false_and,or_false]
  apply not_congr
  apply exists_congr
  intro j
  apply and_congr_right
  intro _
  rw [← same_word]
  exact ⟨fun h => Subtype.ext h.symm, fun h => (congrArg Subtype.val h).symm⟩

theorem reflection_card (n : ℕ) : ∃ B, ∀ b ≥ B,
    intervalCount (fun i => novel true i n) 0 b = r x n := by
  let f := fun i => Quotient.mk (reflSetoid x n) (wordAt n i)
  have onto : Function.Surjective f := (Quotient.mk_surjective).comp (wordAt_onto n)
  apply first_card f onto
  intro i
  simp only [novel,true_and]
  apply not_congr
  apply exists_congr
  intro j
  apply and_congr_right
  intro _
  rw [← same_word,← reverse_word]
  change _ ↔ Quotient.mk (reflSetoid x n) (wordAt n j) = Quotient.mk _ (wordAt n i)
  rw [Quotient.eq]
  rfl

end ConjRes.Reflection

