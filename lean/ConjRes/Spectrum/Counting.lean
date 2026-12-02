import ConjRes.Spectrum.Patterns

namespace ConjRes.Spectrum

open ConjRes.Reflection Finset
open scoped Classical
noncomputable section

def language (u : ℕ → Fin 2) (n : ℕ) : Finset (Word n) := by
  classical exact univ.image (Subtype.val : Fac u n → _)

@[simp] theorem mem_language {u n w} : w ∈ language u n ↔ w ∈ Fac u n := by
  classical simp [language]

theorem language_card (u : ℕ → Fin 2) (n : ℕ) : (language u n).card = C u n := by
  classical
  rw [language, card_image_of_injective _ Subtype.val_injective, card_univ, C,
    Nat.card_eq_fintype_card]

def projection (u : ℕ → Fin 2) (n : ℕ) (w : Word n) : Quotient (reflSetoid u n) := by
  classical exact if h : w ∈ Fac u n then Quotient.mk _ ⟨w,h⟩
    else Quotient.mk _ ⟨factor u n 0, ⟨0,rfl⟩⟩

theorem projection_eq {u n v w} (hv : v ∈ Fac u n) (hw : w ∈ Fac u n) :
    projection u n v = projection u n w ↔ v = w ∨ v = rev w := by
  classical simpa only [projection, dite_eq_left hv, dite_eq_left hw] using
    (ReflectionX.mk_eq_mk_iff (a := ⟨v,hv⟩) (b := ⟨w,hw⟩))

theorem projected_card (u : ℕ → Fin 2) (n : ℕ) :
    ((language u n).image (projection u n)).card = r u n := by
  classical
  let := Fintype.ofFinite (Quotient (reflSetoid u n))
  have h : (language u n).image (projection u n) = univ := by
    apply eq_univ_of_forall
    intro q
    induction q using Quotient.ind with
    | _ w => exact mem_image.mpr ⟨w.val, mem_language.mpr w.2, by simp [projection,w.2]⟩
  rw [h, card_univ, r, Nat.card_eq_fintype_card]

theorem complexity_bounds (P : Set ℕ) (t : ℕ) :
    let A := (params t Set.univ).card
    let B := (params t P).card
    let u := seq P
    A+B ≤ C u (t+3) ∧ C u (t+3) ≤ A+B+16*(t+4) ∧
    A ≤ r u (t+3) ∧ r u (t+3) ≤ A+16*(t+4) := by
  classical
  dsimp only
  let u := seq P
  let n := t+3
  let F := family t Set.univ
  let I := ideal t P
  let S := language u n
  let q := projection u n
  obtain ⟨E,hE,hcov⟩ := cover_estimate P t
  have hIS : I ⊆ S := fun w hw => mem_language.mpr (ideal_occurs hw)
  have hFI : F ⊆ I := subset_union_left
  have hFS := hFI.trans hIS
  have hSE : S ⊆ I ∪ E := fun w hw => hcov w (mem_language.mp hw)
  have hqF : (F.image q).card = F.card := by
    apply card_image_of_injOn
    intro v hv w hw h
    rcases (projection_eq (mem_language.mp (hFS hv)) (mem_language.mp (hFS hw))).mp h with e | e
    · exact e
    · exact False.elim (disjoint_left.mp (family_disjoint t Set.univ Set.univ) hv
        (mem_image.mpr ⟨w, hw, e.symm⟩))
  have hqI : I.image q ⊆ F.image q := by
    rintro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    rcases mem_union.mp hw with h | h
    · exact mem_image.mpr ⟨w,h,rfl⟩
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp h
      have hvF := family_mono (Set.subset_univ P) t hv
      refine mem_image.mpr ⟨v, hvF, ?_⟩
      exact (projection_eq (mem_language.mp (hFS hvF)) (mem_language.mp (hIS hw))).mpr
        (Or.inr (rev_rev _).symm)
  have hqSE : S.image q ⊆ F.image q ∪ E.image q := by
    intro w hw
    have h := image_subset_image (f := q) hSE hw
    rw [image_union] at h
    exact (union_subset_union hqI (Subset.rfl)) h
  have h₁ := card_le_card hIS
  have h₂ := (card_le_card hSE).trans (card_union_le ..)
  have h₃ := card_le_card (image_subset_image (f := q) hFS)
  have h₄ := (card_le_card hqSE).trans (card_union_le ..)
  have h₅ := card_image_le (s := E) (f := q)
  rw [hqF] at h₃ h₄
  dsimp [F,I,S,q,n,u] at h₁ h₂ h₃ h₄ h₅
  simp only [family_card, ideal_card, language_card, projected_card] at h₁ h₂ h₃ h₄
  omega

/-- A factor with a one followed by a prescribed number of zeros excludes that period. -/
theorem seq_aperiodic (P : Set ℕ) : aperiodic (seq P) := by
  rintro ⟨N,p,hp,hper⟩
  obtain ⟨i,hi⟩ := triple_occurs P p false (by simp) (p+1) 0
  obtain ⟨j,hj,he⟩ := seq_recurrent P (p+1) i N
  have h₀ := congrFun (he.trans hi) (⟨0, by omega⟩ : Fin (p+1))
  have h₁ := congrFun (he.trans hi) (⟨p, by omega⟩ : Fin (p+1))
  simp [factor, window, triple, bit] at h₀ h₁
  rw [hper j hj, h₀] at h₁
  split_ifs at h₁ <;> simp_all

end
end ConjRes.Spectrum
