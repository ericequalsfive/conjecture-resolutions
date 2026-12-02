import ConjRes.ReflectionX.Basics

/-! A recurrent word containing prescribed, widely separated three-point patterns. -/

namespace ConjRes.Spectrum

open ConjRes.Reflection
noncomputable section

abbrev Word (n : ℕ) := Fin n → Fin 2

def bit (p : Prop) : Fin 2 := by classical exact if p then 1 else 0

@[simp] theorem bit_eq_bit {p q : Prop} : bit p = bit q ↔ (p ↔ q) := by
  classical
  by_cases hp : p <;> by_cases hq : q <;> simp [bit, *]

def window (S : Set ℤ) (n : ℕ) (i : ℤ) : Word n :=
  fun j => bit (i + j.val ∈ S)

/-- The end points are separated by at least three. The third point adjoins one end. -/
def triple (d : ℕ) (b : Bool) : Set ℤ :=
  {x | x = 0 ∨ x = (if b then 1 else (d : ℤ) + 2) ∨ x = (d : ℤ) + 3}

theorem triple_bounds {d b x} (h : x ∈ triple d b) : 0 ≤ x ∧ x ≤ (d : ℤ) + 3 := by
  cases b <;> simp [triple] at h <;> omega

def size (k : ℕ) : ℕ := 8 ^ (k+1)

theorem size_step (k : ℕ) : size (k+1) = 8 * size k := by
  simp [size, pow_succ, Nat.mul_comm]

theorem size_large (k : ℕ) : k + 4 ≤ size k := by
  induction k with
  | zero => decide
  | succ k ih => rw [size_step]; omega

def gap (k : ℕ) := k.unpair.1.unpair.1

def side (P : Set ℕ) (k : ℕ) : Bool := by
  classical exact decide (gap k ∈ P ∧ k.unpair.1.unpair.2 = 1)

theorem gap_le (k) : gap k ≤ k :=
  (Nat.unpair_left_le _).trans (Nat.unpair_left_le _)

theorem allowed (P : Set ℕ) (k) : side P k = true → gap k ∈ P := by
  classical
  intro h
  exact (of_decide_eq_true h : gap k ∈ P ∧ _).1

theorem schedule (P : Set ℕ) (d : ℕ) (b : Bool) (hb : b = true → d ∈ P) (B : ℕ) :
    ∃ k ≥ B, gap k = d ∧ side P k = b := by
  classical
  cases b with
  | false =>
    refine ⟨Nat.pair (Nat.pair d 0) B, Nat.right_le_pair .., ?_, ?_⟩ <;>
      simp [gap, side, Nat.unpair_pair]
  | true =>
    refine ⟨Nat.pair (Nat.pair d 1) B, Nat.right_le_pair .., ?_, ?_⟩ <;>
      simp [gap, side, Nat.unpair_pair, hb]

/-- Two copies of the previous block flank a padded three-point pattern. -/
def block (P : Set ℕ) : ℕ → Set ℤ
  | 0 => ∅
  | k+1 => {x | x ∈ block P k ∨ x - 3 * (size k : ℤ) ∈ triple (gap k) (side P k)
                            ∨ x - 7 * (size k : ℤ) ∈ block P k}

theorem block_bounds {P k x} (h : x ∈ block P k) : 0 ≤ x ∧ x < (size k : ℤ) := by
  induction k generalizing x with
  | zero => exact False.elim h
  | succ k ih =>
    have hsize := size_large k
    have hgap := gap_le k
    rw [size_step, Nat.cast_mul]; norm_num
    rcases h with h | h | h
    · specialize ih h; omega
    · have := triple_bounds h; omega
    · specialize ih h; omega

theorem block_mono (P : Set ℕ) : Monotone (block P) :=
  monotone_nat_of_le_succ fun _ _ h => Or.inl h

theorem block_prefix {P k x} (hx : x < (size k : ℤ)) :
    x ∈ block P (k+1) ↔ x ∈ block P k := by
  constructor
  · rintro (h | h | h)
    · exact h
    · have := triple_bounds h; omega
    · have := block_bounds h; omega
  · exact Or.inl

theorem prefix_stable {P k t x} (h : k ≤ t) (hx : x < (size k : ℤ)) :
    x ∈ block P t ↔ x ∈ block P k := by
  induction t, h using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    have hs : Monotone size := monotone_nat_of_le_succ fun i => by rw [size_step]; omega
    have := hs ht
    exact (block_prefix (by omega)).trans ih

def marks (P : Set ℕ) := ⋃ k, block P k

theorem marks_prefix {P k x} (hx : x < (size k : ℤ)) :
    x ∈ marks P ↔ x ∈ block P k := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp h
    rcases le_total t k with h | h
    · exact block_mono P h ht
    · exact (prefix_stable h hx).mp ht
  · exact fun h => Set.mem_iUnion.mpr ⟨k, h⟩

def seq (P : Set ℕ) (i : ℕ) := bit ((i : ℤ) ∈ marks P)

theorem factor_prefix (P : Set ℕ) (i n k : ℕ) (h : i+n ≤ size k) :
    factor (seq P) n i = window (block P k) n i := by
  funext j
  simp only [factor, seq, window, Nat.cast_add, bit_eq_bit]
  exact marks_prefix (by omega)

theorem window_right (P : Set ℕ) (n i k : ℕ) (h : i+n ≤ size k) :
    factor (seq P) n (7*size k+i) = factor (seq P) n i := by
  rw [factor_prefix P i n k h, factor_prefix P _ n (k+1) (by rw [size_step]; omega)]
  funext j
  simp only [window, bit_eq_bit, block, Set.mem_ofPred_eq, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat]
  have hg := gap_le k
  have hs := size_large k
  constructor
  · rintro (h₁ | h₂ | h₃)
    · have := block_bounds h₁; omega
    · have := triple_bounds h₂; omega
    · convert h₃ using 1; ring_nf
  · intro hh
    right; right
    convert hh using 1; ring_nf

theorem seq_recurrent (P : Set ℕ) (n i B : ℕ) :
    ∃ j ≥ B, factor (seq P) n j = factor (seq P) n i := by
  let k := B+i+n
  have := size_large k
  refine ⟨7*size k+i, by dsimp [k] at *; omega, window_right P n i k (by dsimp [k] at *; omega)⟩

theorem triple_occurs (P : Set ℕ) (d : ℕ) (b : Bool) (hb : b = true → d ∈ P)
    (n : ℕ) (i : ℤ) : window (triple d b) n i ∈ Fac (seq P) n := by
  obtain ⟨k, hB, hd, hs⟩ := schedule P d b hb (i.natAbs + n)
  have H := size_large k
  have hi := Int.natCast_natAbs i
  let z := 3*(size k : ℤ)+i
  have hz : 0 ≤ z := by dsimp [z]; omega
  have hz' := Int.toNat_of_nonneg hz
  refine ⟨z.toNat, ?_⟩
  rw [factor_prefix P _ n (k+1) (by rw [size_step]; dsimp [z] at *; omega)]
  funext j
  simp only [window, bit_eq_bit, hz', block, Set.mem_ofPred_eq, hd, hs]
  dsimp [z]
  constructor
  · rintro (h | h | h)
    · have := block_bounds h; omega
    · convert h using 1; ring_nf
    · have := block_bounds h; omega
  · intro h
    right; left
    convert h using 1; ring_nf

/-- At scales smaller than a spacer a window sees only one of the three blocks. -/
theorem split_window (P : Set ℕ) (k n : ℕ) (hn : n ≤ size k) (i : ℤ) :
    (∃ j, window (block P (k+1)) n i = window (block P k) n j) ∨
    ∃ j, window (block P (k+1)) n i = window (triple (gap k) (side P k)) n j := by
  have hg := gap_le k
  have hs := size_large k
  by_cases h₁ : i < 2*(size k : ℤ)
  · left; refine ⟨i, ?_⟩
    funext j
    simp only [window, bit_eq_bit, block, Set.mem_ofPred_eq]
    constructor
    · rintro (h | h | h)
      · exact h
      · have := triple_bounds h; omega
      · have := block_bounds h; omega
    · exact Or.inl
  by_cases h₂ : i < 6*(size k : ℤ)
  · right; refine ⟨i-3*(size k : ℤ), ?_⟩
    funext j
    simp only [window, bit_eq_bit, block, Set.mem_ofPred_eq]
    rw [show i + ↑j.val - 3*(size k : ℤ) = i-3*(size k : ℤ)+j.val by ring]
    constructor
    · rintro (h | h | h)
      · have := block_bounds h; omega
      · exact h
      · have := block_bounds h; omega
    · exact fun h => Or.inr (Or.inl h)
  · left; refine ⟨i-7*(size k : ℤ), ?_⟩
    funext j
    simp only [window, bit_eq_bit, block, Set.mem_ofPred_eq]
    rw [show i + ↑j.val - 7*(size k : ℤ) = i-7*(size k : ℤ)+j.val by ring]
    constructor
    · rintro (h | h | h)
      · have := block_bounds h; omega
      · have := triple_bounds h; omega
      · exact h
    · exact fun h => Or.inr (Or.inr h)

theorem language_cover (P : Set ℕ) (n : ℕ) :
    ∃ k, size k ≤ 8*(n+1) ∧ ∀ w ∈ Fac (seq P) n,
      (∃ i, w = window (block P k) n i) ∨
      ∃ d b, (b = true → d ∈ P) ∧ ∃ i, w = window (triple d b) n i := by
  classical
  have ex : ∃ k, n ≤ size k := ⟨n, by have := size_large n; omega⟩
  let k := Nat.find ex
  have hk : n ≤ size k := Nat.find_spec ex
  refine ⟨k, ?_, ?_⟩
  · cases h : k with
    | zero => simp [size]
    | succ t =>
      have ht : t < Nat.find ex := by change t < k; omega
      have := Nat.find_min ex ht
      rw [size_step]; omega
  · rintro w ⟨i, rfl⟩
    let t := k+i+n
    have ht : k ≤ t := by dsimp [t]; omega
    rw [factor_prefix P _ _ t (by have := size_large t; dsimp [t] at *; omega)]
    generalize (i : ℤ) = z
    clear_value t
    induction t, ht using Nat.le_induction generalizing z with
    | base => exact Or.inl ⟨z, rfl⟩
    | succ t ht ih =>
      have hm : Monotone size := monotone_nat_of_le_succ fun i => by rw [size_step]; omega
      rcases split_window P t n (hk.trans (hm ht)) z with ⟨j, hj⟩ | ⟨j, hj⟩
      · rw [hj]; exact ih j
      · exact Or.inr ⟨_, _, allowed P t, j, hj⟩

end
end ConjRes.Spectrum
