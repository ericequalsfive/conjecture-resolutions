import ConjRes.Reflection.Windows

namespace ConjRes.Reflection

/-- Rows of the finite transition certificates use fixed-width unsigned fields. -/
def field (row idx width : ℕ) := (row >>> (idx*width)) % (2^width)

def entry (n row idx width : ℕ) [NeZero n] : Fin n :=
  Fin.ofNat n (field row idx width)

def tripleIdx (a : IJN) := 9*(idig a).val + 3*(jdig a).val + (ndig a).val
def pairIdx (a : INd) := 3*a.1.val+a.2.val

/-- Split quantification into three explicit disjuncts in the transition check. -/
theorem any_digit (p : Digit → Bool) :
    (p 0 || p 1 || p 2) = true ↔ ∃ k, p k = true := by
  simp only [Bool.or_eq_true]
  constructor
  · rintro ((h|h)|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  · rintro ⟨k,h⟩
    fin_cases k <;> tauto

/-- Check an existential projection a whole row or column at a time.
The bit at Q * stride + S is the incidence of the two states. -/
theorem matrix_step {Q S A : Type*} (qi : Q → ℕ) (si : S → ℕ) (stride grid low baseM : ℕ)
    (mat : A → ℕ) (p : Q → A × Digit → Q) (t : S → A → S)
    (hg : ∀ q, grid.testBit (qi q * stride) = true)
    (hl : ∀ s, low.testBit (si s) = true)
    (hc : ∀ s a, ((mat a >>> si s) &&& grid) = ((baseM >>> si (t s a)) &&& grid))
    (hr : ∀ q a, ((mat a >>> (qi q * stride)) &&& low) =
      (((baseM >>> (qi (p q (a,0)) * stride)) |||
        (baseM >>> (qi (p q (a,1)) * stride)) |||
        (baseM >>> (qi (p q (a,2)) * stride))) &&& low))
    (s : S) (q : Q) (a : A) :
    baseM.testBit (qi q * stride + si (t s a)) = true ↔
      ∃ k, baseM.testBit (qi (p q (a,k)) * stride + si s) = true := by
  have c := congrArg (fun z : ℕ => z.testBit (qi q * stride)) (hc s a)
  have r' := congrArg (fun z : ℕ => z.testBit (si s)) (hr q a)
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,hg,Bool.and_true] at c
  simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftRight,hl,Bool.and_true] at r'
  simp only [Nat.add_comm (si s), Nat.add_comm (si (t s a))] at c
  rw [← c,r']
  exact any_digit (fun k => baseM.testBit (qi (p q (a,k)) * stride + si s))

end ConjRes.Reflection

