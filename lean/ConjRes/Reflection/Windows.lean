import ConjRes.Reflection.Digits

namespace ConjRes.Reflection

/-- The constant left extension lets a reflected window cross a ternary carry
at an intermediate prefix of its indices. -/
def xx (i : ℤ) : Letter := if i < 0 then 2 else x i.toNat

@[simp] theorem xx_nat (i : ℕ) : xx i = x i := by simp [xx]

theorem xx_digit (i : ℤ) (d : Digit) :
    xx (3*i+d.val) = digit (xx i) d := by
  cases i with
  | ofNat k => exact_mod_cast x_digit k d
  | negSucc k =>
    have h : 3*(Int.negSucc k)+(d.val : ℤ) < 0 := by omega
    simp [xx,h,digit]

abbrev Window := Fin 3 → Letter

def window (z : ℤ) : Window := fun t => xx (z + t.val)

def slide (w : Window) (d : Fin 7) : Window := fun t =>
  digit (w ⟨(d.val+t.val)/3, by omega⟩) (rem3 (d.val+t.val))

theorem window_step (z : ℤ) (d : Fin 7) :
    window (3*z+d.val) = slide (window z) d := by
  funext t
  dsimp [window, slide]
  rw [← xx_digit]
  congr 1
  dsimp [rem3]
  omega

def cmp3 (i j : ℕ) : Digit := if i < j then 0 else if i = j then 1 else 2

theorem cmp3_step (i j : ℕ) (a b : Digit) :
    cmp3 (3*i+a.val) (3*j+b.val) = if cmp3 i j = 1 then cmp3 a.val b.val else cmp3 i j := by
  by_cases h : i < j
  · have : 3*i+a.val < 3*j+b.val := by omega
    simp [cmp3,h,this]
  by_cases e : i = j
  · subst j
    simp [cmp3]
  · have h₁ : ¬ 3*i+a.val < 3*j+b.val := by omega
    have h₂ : 3*i+a.val ≠ 3*j+b.val := by omega
    simp [cmp3,h,e,h₁,h₂]

@[simp] theorem cmp3_gt (i j : ℕ) : cmp3 i j = 2 ↔ j < i := by
  unfold cmp3
  split_ifs <;> simp_all <;> omega

structure Config where
  left : Window
  right : Window
  cmp : Digit
deriving DecidableEq

def base (v : Bool) (j n k : ℕ) : ℤ :=
  if v then (j : ℤ) + n - k - 1 else (j : ℤ) + k

def config (v : Bool) (i j n k : ℕ) : Config :=
  ⟨window ((i : ℤ)+k), window (base v j n k), cmp3 n k⟩

def lshift (a : IJNK) : Fin 7 := ⟨(idig a.1).val+a.2.val, by have := (idig a.1).isLt; omega⟩
def rshift (v : Bool) (a : IJNK) : Fin 7 :=
  ⟨if v then (jdig a.1).val + (ndig a.1).val + 2 - a.2.val else (jdig a.1).val+a.2.val,
   by have := (jdig a.1).isLt; have := (ndig a.1).isLt; split <;> omega⟩

def configStep (v : Bool) (c : Config) (a : IJNK) : Config :=
  ⟨slide c.left (lshift a), slide c.right (rshift v a),
    if c.cmp = 1 then cmp3 (ndig a.1).val a.2.val else c.cmp⟩

theorem config_step (v : Bool) (i j n k : ℕ) (a : IJNK) :
    config v (3*i+(idig a.1).val) (3*j+(jdig a.1).val) (3*n+(ndig a.1).val) (3*k+a.2.val)
      = configStep v (config v i j n k) a := by
  unfold config configStep
  congr 1
  · rw [← window_step]
    congr 1
    dsimp [lshift]
    omega
  · rw [← window_step]
    congr 1
    cases v <;> dsimp [base,rshift] <;> omega
  · apply cmp3_step

def mismatch (c : Config) : Bool := c.cmp == 2 && c.left 0 != c.right 0

theorem mismatch_spec (v : Bool) (i j n k : ℕ) :
    mismatch (config v i j n k) = true ↔
    k < n ∧ x (i+k) ≠ x (j + (if v then n-1-k else k)) := by
  simp only [mismatch,config,Bool.and_eq_true,beq_iff_eq,cmp3_gt,bne_iff_ne]
  apply and_congr_right
  intro h
  have e : base v j n k = ((j + (if v then n-1-k else k) : ℕ) : ℤ) := by
    cases v <;> dsimp [base] <;> omega
  rw [e]
  change (xx (((i : ℤ) + k) + 0) ≠ xx ((_ : ℕ) + (0 : ℤ))) ↔ _
  simp only [add_zero,← Nat.cast_add,xx_nat]

theorem config_run {Q : Type*} (v : Bool) (p : Q → IJNK → Q) (obs : Q → Config) (q₀ : Q)
    (h₀ : obs q₀ = config v 0 0 0 0)
    (hp : ∀ q a, obs (p q a) = configStep v (obs q) a) (w : List IJNK) :
    obs (w.foldl p q₀) = config v (read (fun a => idig a.1) w) (read (fun a => jdig a.1) w)
      (read (fun a => ndig a.1) w) (read Prod.snd w) := by
  induction w using List.reverseRecOn with
  | nil => exact h₀
  | append_singleton w a ih => simp [hp,ih,config_step]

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

end ConjRes.Reflection

