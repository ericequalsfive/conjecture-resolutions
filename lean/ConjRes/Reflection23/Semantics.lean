import ConjRes.Reflection.Counting

open ConjRes.Reflection
namespace ConjRes.Reflection23

/-- The binary coding identifies the two even letters. -/
def pi (a : Letter) : Fin 2 := if a = 1 then 1 else 0

theorem pi_images : pi 0 = 0 ∧ pi 1 = 1 ∧ pi 2 = 0 := by decide

def z (i : ℕ) : Fin 2 := pi (x i)

def eqWindow (revOrder : Bool) (i j n : ℕ) : Prop :=
  ∀ k < n, z (i+k) = z (j + (if revOrder then n-1-k else k))

def novel (reflection : Bool) (i n : ℕ) : Prop :=
  ¬ ∃ j < i, eqWindow false i j n ∨ (reflection = true ∧ eqWindow true i j n)

def mismatch (c : Config) : Bool := c.cmp == 2 && pi (c.left 0) != pi (c.right 0)

theorem mismatch_spec (v : Bool) (i j n k : ℕ) :
    mismatch (config v i j n k) = true ↔
    k < n ∧ z (i+k) ≠ z (j + (if v then n-1-k else k)) := by
  simp only [mismatch,config,Bool.and_eq_true,beq_iff_eq,cmp3_gt,bne_iff_ne]
  apply and_congr_right
  intro h
  have e : base v j n k = ((j + (if v then n-1-k else k) : ℕ) : ℤ) := by
    cases v <;> dsimp [base] <;> omega
  rw [e]
  change (pi (xx (((i : ℤ) + k) + 0)) ≠ pi (xx ((_ : ℕ) + (0 : ℤ)))) ↔ _
  simp only [add_zero,← Nat.cast_add,xx_nat,z]

/-- The first projection guesses a position of disagreement. -/
theorem mismatch_run {Q S : Type*} (v : Bool) (p : Q → IJNK → Q) (obs : Q → Config) (q₀ : Q)
    (h₀ : obs q₀ = config v 0 0 0 0) (hp : ∀ q a, obs (p q a) = configStep v (obs q) a)
    (t : S → IJN → S) (m : S → Q → Bool) (s₀ : S)
    (hm : ∀ q, m s₀ q = mismatch (obs q))
    (hs : ∀ s q a, m (t s a) q = true ↔ ∃ k, m s (p q (a,k)) = true)
    (w : List IJN) :
    m (w.reverse.foldl t s₀) q₀ = true ↔
      ¬ eqWindow v (read idig w) (read jdig w) (read ndig w) := by
  rw [project_track p t m s₀ hs]
  simp only [hm,config_run v p obs q₀ h₀ hp,mismatch_spec,eqWindow,not_forall]
  constructor
  · rintro ⟨u,hu,hk,hn⟩
    subst w
    exact ⟨read Prod.snd u,by simpa using hk,by simpa using hn⟩
  · rintro ⟨k,hk,hn⟩
    obtain ⟨u,hu,he⟩ := lift_track w (hk.trans (read_lt ndig w))
    subst w
    exact ⟨u,rfl, by simpa [he] using hk,by simpa [he] using hn⟩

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

def wordAt (n i : ℕ) : Fac z n := ⟨factor z n i, i, rfl⟩

theorem wordAt_onto (n : ℕ) : Function.Surjective (wordAt n) := by
  rintro ⟨_,i,rfl⟩
  exact ⟨i,rfl⟩

theorem same_word (i j n : ℕ) : factor z n i = factor z n j ↔ eqWindow false i j n := by
  constructor
  · exact fun h k hk => congrFun h ⟨k,hk⟩
  · exact fun h => funext fun k => h k k.isLt

theorem reverse_word (i j n : ℕ) : factor z n i = rev (factor z n j) ↔ eqWindow true i j n := by
  have e (k : Fin n) : k.rev.val = n-1-k.val := by change n - (k.val+1) = _; omega
  constructor
  · intro h k hk
    simpa only [factor,rev,Function.comp_apply,e,Bool.true_eq, ↓reduceIte] using congrFun h ⟨k,hk⟩
  · intro h
    funext k
    simpa only [factor,rev,Function.comp_apply,e,Bool.true_eq, ↓reduceIte] using h k k.isLt

theorem ordinary_card (n : ℕ) : ∃ B, ∀ b ≥ B,
    intervalCount (fun i => novel false i n) 0 b = C z n := by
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
    intervalCount (fun i => novel true i n) 0 b = r z n := by
  let f := fun i => Quotient.mk (reflSetoid z n) (wordAt n i)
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
  change _ ↔ Quotient.mk (reflSetoid z n) (wordAt n j) = Quotient.mk _ (wordAt n i)
  rw [Quotient.eq]
  rfl

variable {Q : Type} (t : Q → INd → Q) (out : Q → Bool)

theorem weight_interval (q₀ : Q) (v : Bool) (spec : ∀ w : List INd,
    out (w.foldl t q₀) = true ↔ novel v (read Prod.fst w) (read Prod.snd w))
    (w : List Digit) (p : List INd) :
    weight t out (p.foldl t q₀) w =
    (intervalCount (fun i => novel v i (read Prod.snd p * 3^w.length + read id w))
      (read Prod.fst p * 3^w.length) (3^w.length) : ℤ) := by
  classical
  induction w generalizing p with
  | nil =>
    simp only [weight,List.length_nil,pow_zero,mul_one,read_nil,add_zero,interval_one]
    split_ifs <;> first | rfl | simp_all [spec]
  | cons a w ih =>
    let k := 3^w.length
    let b := read Prod.fst p * (3*k)
    let n := read Prod.snd p * (3*k) + a.val*k + read id w
    have child (d : Digit) :
        weight t out (t (p.foldl t q₀) (d,a)) w =
        (intervalCount (fun i => novel v i n) (b + d.val*k) k : ℤ) := by
      have h := ih (p ++ [(d,a)])
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,read_snoc] at h
      convert h using 2 <;> dsimp [n,b,k] <;> congr 1 <;> ring
    rw [weight,child,child,child]
    simp only [Fin.val_zero,Fin.val_one,Fin.val_two,zero_mul,one_mul,add_zero,
      List.length_cons,pow_succ,read_cons]
    have e : 3^w.length * 3 = 3*k := by dsimp [k]; ring
    rw [e]
    rw [← Nat.add_assoc]
    change _ = (intervalCount (fun i => novel v i n) b (3*k) : ℤ)
    rw [show 3*k = (k+k)+k by omega,interval_add,interval_add]
    push_cast
    congr 2 <;> congr 1 <;> omega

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

theorem count_width {Q : Type} (t : Q → INd → Q) (out : Q → Bool) (q : Q)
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

end ConjRes.Reflection23
