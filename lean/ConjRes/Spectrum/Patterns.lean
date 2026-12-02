import ConjRes.Spectrum.Blocks

namespace ConjRes.Spectrum

open ConjRes.Reflection Finset
noncomputable section

def Fits (d n : ℕ) (i : ℤ) : Prop := i ≤ 0 ∧ (d : ℤ)+3-i < n

theorem reverse_window (d : ℕ) (b : Bool) (n : ℕ) (i : ℤ) :
    rev (window (triple d b) n i) =
      window (triple d (!b)) n ((d : ℤ)+4-n-i) := by
  funext j
  have hj := j.isLt
  have he : ((j.rev.val : ℕ) : ℤ) = (n : ℤ)-1-j.val := by
    simp only [Fin.val_rev]; omega
  change bit (_ ∈ _) = bit (_ ∈ _)
  rw [bit_eq_bit, he]
  cases b <;> simp [triple] <;> omega

theorem fits_reverse {d n i} (h : Fits d n i) : Fits d n ((d : ℤ)+4-n-i) := by
  unfold Fits at *; omega

theorem triple_unique {d e : ℕ} {b c : Bool} {n : ℕ} {i j : ℤ}
    (hi : Fits d n i) (hj : Fits e n j)
    (he : window (triple d b) n i = window (triple e c) n j) :
    i = j ∧ d = e ∧ b = c := by
  obtain ⟨hi₁, hi₂⟩ := hi
  obtain ⟨hj₁, hj₂⟩ := hj
  have eqAt (x : ℤ) (hx : 0 ≤ x) (hx' : x < n) :
      i+x ∈ triple d b ↔ j+x ∈ triple e c := by
    have h := congrFun he (⟨x.toNat, by omega⟩ : Fin n)
    simpa [window, Int.toNat_of_nonneg hx] using h
  have minBound (d : ℕ) (b : Bool) : (0 : ℤ) ∈ triple d b := Or.inl rfl
  have maxBound (d : ℕ) (b : Bool) : (d : ℤ)+3 ∈ triple d b := Or.inr (Or.inr rfl)
  have h₁ := (eqAt (-i) (by omega) (by omega)).mp (by simpa using minBound d b)
  have h₂ := (eqAt (-j) (by omega) (by omega)).mpr (by simpa using minBound e c)
  have := triple_bounds h₁
  have := triple_bounds h₂
  obtain rfl : i = j := by omega
  have h₃ := (eqAt ((d : ℤ)+3-i) (by omega) hi₂).mp (by simpa using maxBound d b)
  have h₄ := (eqAt ((e : ℤ)+3-i) (by omega) hj₂).mpr (by simpa using maxBound e c)
  have := triple_bounds h₃
  have := triple_bounds h₄
  obtain rfl : d = e := by omega
  have h₅ := eqAt (1-i) (by omega) (by omega)
  cases b <;> cases c <;> simp_all [triple] <;> omega

abbrev Index (t : ℕ) := (k : Fin t) × Fin (k.val+1)

def params (t : ℕ) (P : Set ℕ) : Finset (Index t) := by
  classical exact univ.sigma fun k => univ.filter (fun d : Fin (k.val+1) => d.val ∈ P)

def encode (t : ℕ) (p : Index t) : Word (t+3) :=
  window (triple p.2.val false) (t+3) ((p.2.val : ℤ) - p.1.val)

theorem encode_fits (t) (p : Index t) : Fits p.2.val (t+3) ((p.2.val : ℤ)-p.1.val) := by
  obtain ⟨k, d⟩ := p
  have := k.isLt
  have := d.isLt
  simp only [Fits, Nat.cast_add, Nat.cast_ofNat]
  omega

theorem encode_injective (t) : Function.Injective (encode t) := by
  rintro ⟨k,d⟩ ⟨j,e⟩ h
  obtain ⟨h₁,h₂,-⟩ := triple_unique (encode_fits t _) (encode_fits t _) h
  dsimp at h₁ h₂
  obtain rfl : k = j := Fin.ext (by omega)
  obtain rfl : d = e := Fin.ext h₂
  rfl

def family (t : ℕ) (P : Set ℕ) := (params t P).image (encode t)

@[simp] theorem family_card (t : ℕ) (P : Set ℕ) :
    (family t P).card = (params t P).card := card_image_of_injective _ (encode_injective t)

theorem mem_family {t P w} : w ∈ family t P ↔
    ∃ d ∈ P, ∃ i, Fits d (t+3) i ∧ w = window (triple d false) (t+3) i := by
  classical
  constructor
  · intro h
    obtain ⟨⟨k,d⟩, hm, rfl⟩ := mem_image.mp h
    exact ⟨d, by simpa [params] using hm, _, encode_fits t ⟨k,d⟩, rfl⟩
  · rintro ⟨d, hd, i, ⟨hi,hz⟩, rfl⟩
    let k : Fin t := ⟨((d : ℤ)-i).toNat, by omega⟩
    let e : Fin (k.val+1) := ⟨d, by dsimp [k]; omega⟩
    refine mem_image.mpr ⟨⟨k,e⟩, by simpa [params, e] using hd, ?_⟩
    unfold encode
    congr 1
    dsimp [e,k]
    omega

theorem family_mono {P Q : Set ℕ} (h : P ⊆ Q) (t) : family t P ⊆ family t Q := by
  intro w hw
  obtain ⟨d,hd,hs⟩ := mem_family.mp hw
  exact mem_family.mpr ⟨d,h hd,hs⟩

theorem family_disjoint (t : ℕ) (P Q : Set ℕ) :
    Disjoint (family t P) ((family t Q).image rev) := by
  apply disjoint_left.mpr
  intro w hw hr
  obtain ⟨d,_,i,hi,rfl⟩ := mem_family.mp hw
  obtain ⟨v,hv,h⟩ := mem_image.mp hr
  obtain ⟨e,_,j,hj,rfl⟩ := mem_family.mp hv
  rw [reverse_window] at h
  exact Bool.noConfusion (triple_unique (fits_reverse hj) hi h).2.2

def ideal (t : ℕ) (P : Set ℕ) := family t Set.univ ∪ (family t P).image rev

theorem ideal_card (t : ℕ) (P : Set ℕ) :
    (ideal t P).card = (params t Set.univ).card + (params t P).card := by
  rw [ideal, card_union_of_disjoint (family_disjoint ..),
    card_image_of_injective _ ReflectionX.rev_injective, family_card, family_card]

theorem ideal_occurs {t P w} (h : w ∈ ideal t P) : w ∈ Fac (seq P) (t+3) := by
  rcases mem_union.mp h with h | h
  · obtain ⟨d,_,i,_,rfl⟩ := mem_family.mp h
    exact triple_occurs P d false (by simp) _ i
  · obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    obtain ⟨d,hd,i,_,rfl⟩ := mem_family.mp hv
    rw [reverse_window]
    exact triple_occurs P d true (fun _ => hd) _ _

theorem full_mem_ideal {t P d b i} (hb : b = true → d ∈ P) (hi : Fits d (t+3) i) :
    window (triple d b) (t+3) i ∈ ideal t P := by
  cases b with
  | false => exact mem_union_left _ (mem_family.mpr ⟨d, Set.mem_univ _, i, hi, rfl⟩)
  | true =>
    apply mem_union_right
    refine mem_image.mpr ⟨rev _, ?_, rev_rev _⟩
    rw [reverse_window]
    exact mem_family.mpr ⟨d, hb rfl, _, fits_reverse hi, rfl⟩

/-- Windows containing at most two points of one triple. -/
def pairWord (n : ℕ) (p q : ℤ) : Word n :=
  fun j => bit ((j.val : ℤ) = p ∨ (j.val : ℤ) = q)

def fringe (n : ℕ) : Finset (Word n) :=
  (range (n+1)).biUnion fun a =>
    {pairWord n a a, pairWord n a (a+1), pairWord n a 0, pairWord n a ((n : ℤ)-1)}

theorem fringe_card (n : ℕ) : (fringe n).card ≤ 4*(n+1) := by
  unfold fringe
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _a ∈ range (n+1), 4 := sum_le_sum fun _ _ => card_le_four
    _ = _ := by simp [Nat.mul_comm]

theorem fringe_single (n : ℕ) (p : ℤ) : pairWord n p p ∈ fringe n := by
  by_cases h : 0 ≤ p ∧ p < n
  · refine mem_biUnion.mpr ⟨p.toNat, mem_range.mpr (by omega), ?_⟩
    simp [Int.toNat_of_nonneg h.1]
  · have he : pairWord n p p = pairWord n n n := by
      funext j; simp only [pairWord, bit_eq_bit]; have := j.isLt; omega
    rw [he]
    exact mem_biUnion.mpr ⟨n, mem_range.mpr (by omega), mem_insert_self ..⟩

theorem fringe_pair (n : ℕ) (p q : ℤ)
    (h : 0 ≤ p → p < n → 0 ≤ q → q < n → q = p+1 ∨ p = 0 ∨ q = (n : ℤ)-1) :
    pairWord n p q ∈ fringe n := by
  by_cases hp : 0 ≤ p ∧ p < n
  · by_cases hq : 0 ≤ q ∧ q < n
    · rcases h hp.1 hp.2 hq.1 hq.2 with rfl | rfl | rfl
      · exact mem_biUnion.mpr ⟨p.toNat, mem_range.mpr (by omega), by simp [Int.toNat_of_nonneg hp.1]⟩
      · have he : pairWord n 0 q = pairWord n q 0 := by funext j; simp [pairWord, or_comm]
        rw [he]
        exact mem_biUnion.mpr ⟨q.toNat, mem_range.mpr (by omega), by simp [Int.toNat_of_nonneg hq.1]⟩
      · exact mem_biUnion.mpr ⟨p.toNat, mem_range.mpr (by omega), by simp [Int.toNat_of_nonneg hp.1]⟩
    · convert fringe_single n p using 1
      funext j; simp only [pairWord, bit_eq_bit]; have := j.isLt; omega
  · convert fringe_single n q using 1
    funext j; simp only [pairWord, bit_eq_bit]; have := j.isLt; omega

theorem partial_mem_fringe {d n i b} (hi : ¬Fits d n i) :
    window (triple d b) n i ∈ fringe n := by
  unfold Fits at hi
  let m : ℤ := if b then 1 else (d : ℤ)+2
  by_cases h : 0 < i
  · have he : window (triple d b) n i = pairWord n (m-i) ((d : ℤ)+3-i) := by
      funext j; simp only [window, triple, Set.mem_ofPred_eq, pairWord, bit_eq_bit, m]
      omega
    rw [he]
    apply fringe_pair
    cases b <;> simp [m] <;> omega
  · have he : window (triple d b) n i = pairWord n (-i) (m-i) := by
      funext j; simp only [window, triple, Set.mem_ofPred_eq, pairWord, bit_eq_bit, m]
      have := j.isLt
      omega
    rw [he]
    apply fringe_pair
    cases b <;> simp [m] <;> omega

theorem cover_estimate (P : Set ℕ) (t : ℕ) :
    ∃ E : Finset (Word (t+3)), E.card ≤ 16*(t+4) ∧
      ∀ w ∈ Fac (seq P) (t+3), w ∈ ideal t P ∪ E := by
  let n := t+3
  obtain ⟨k, hk, hc⟩ := language_cover P n
  let J := Icc (-(n : ℤ)) (size k : ℤ)
  let E := fringe n ∪ J.image (window (block P k) n)
  refine ⟨E, ?_, ?_⟩
  · have hj : J.card ≤ size k+n+1 := by simp [J, Int.card_Icc]; omega
    have h := card_union_le (fringe n) (J.image (window (block P k) n))
    have h' := card_image_le (s := J) (f := window (block P k) n)
    have := fringe_card n
    dsimp [E]; dsimp [n] at *; omega
  · intro w hw
    rcases hc w hw with ⟨i,rfl⟩ | ⟨d,b,hb,i,rfl⟩
    · apply mem_union_right
      by_cases hi : i ∈ J
      · exact mem_union_right _ (mem_image.mpr ⟨i,hi,rfl⟩)
      · have he : window (block P k) n i = pairWord n n n := by
          funext j
          simp only [window, pairWord, bit_eq_bit]
          have := j.isLt
          simp only [J, mem_Icc] at hi
          constructor
          · intro h; have := block_bounds h; omega
          · omega
        exact mem_union_left _ (he ▸ fringe_single n n)
    · by_cases hf : Fits d n i
      · exact mem_union_left _ (full_mem_ideal hb hf)
      · exact mem_union_right _ (mem_union_left _ (partial_mem_fringe hf))

end
end ConjRes.Spectrum
