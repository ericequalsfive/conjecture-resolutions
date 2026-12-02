import ConjRes.Reflection.Basic

/-!
# Elementary facts about reflection complexity

This file works with the definitions of `ConjRes/Reflection/Basic.lean`, which it only
imports:

* `factor u n i : Fin n → α` is the length-`n` factor of `u` at position `i`;
* `Fac u n = Set.range (factor u n)` is the set of length-`n` factors;
* `C u n = Nat.card (Fac u n)` is the factor complexity;
* `rev w = w ∘ Fin.rev` is the reversal of a finite word `w : Fin n → α`;
* `reflSetoid u n` relates two factors `a, b` iff `b = a ∨ b = rev a`;
* `r u n = Nat.card (Quotient (reflSetoid u n))` is the reflection complexity.

## Source definitions (Allouche-Campbell-Li-Shallit-Stipulanti, TOCS 69:31 (2025))

* ACLSS Def. 1 (paraphrased): the reversal of `u = u(1) ⋯ u(m)` is `u(m) ⋯ u(1)`; a palindrome is
  a word equal to its reversal; `u ~_r v` iff `v = u` or `v = u^R`.
* ACLSS Def. 3: for a sequence `x`, the reflection complexity function `r_x : ℕ₀ → ℕ` maps every
  `n ≥ 0` to "the number of distinct length-n factors of x, up to equivalence by ~_r".
  This is exactly `r u n` above: `Nat.card` of the quotient of `Fac u n` by `reflSetoid u n`
  (the reversal of a factor need not be a factor; if it is not, the class is a singleton).
* ACLSS Sec. 3 (paraphrased): `Unr_x(n)` counts the length-`n` factors whose reversal is not a
  factor, `Refl_x(n)` those whose reversal is also a factor, and `Pal_x(n)` the palindromic
  length-`n` factors.

## Main results

* `Refl`, `Pal`, `Unr`: the three counting functions above.
* `two_mul_r_add_Refl`: `2 r + Refl = 2 C + Pal` whenever `Fac u n` is finite
  (orbit counting for the involution `w ↦ rev w` restricted to the factor set).
* `two_mul_r_eq` (ℕ, truncated subtraction is harmless since `Refl ≤ C`) and
  `two_mul_r_eq_int` (ℤ): `2 r = 2 C - Refl + Pal`.
* `C_eq_Unr_add_Refl`, `two_mul_r_eq_C_add_Unr_add_Pal`: ACLSS equalities (3) / Lemma 8.
* `C_le_two_mul_r`, `r_le_C`, `trivial_bounds`: `C ≤ 2 r` and `r ≤ C`, for EVERY word and every
  `n` (if `Fac u n` is infinite then both `C u n` and `r u n` are `0`).
* `limit_mem_Icc`: over a finite alphabet, any limit of `r/C` lies in `[1/2, 1]`;
  `limit_mem_Icc_of_frequently_finite` is the version for arbitrary alphabets under the (necessary)
  hypothesis that `Fac u n` is finite for infinitely many `n`.
* `limit_id_ratio`, `not_limit_mem_Icc_unrestricted`: the finiteness hypothesis is necessary:
  for `u = id : ℕ → ℕ` the ratio tends to `0`.

The identity needs `Fac u n` finite as well (with `Nat.card` of an infinite type being `0`): for
`u = 0 0 1 0 2 0 3 ⋯` over `ℕ` and `n = 2`, `C = r = Refl = 0` but `Pal = 1` (only `00`).

No `sorry`, no new axioms, no `native_decide`.
-/

namespace ConjRes.ReflectionX

open ConjRes.Reflection
open Filter Topology

variable {α : Type*}

/-! ## Definitions -/

/-- `Refl_x(n)` (ACLSS Sec. 3 (b)): the number of length-`n` factors `w` of `u` whose reversal
`w^R` is also a factor of `u`. -/
noncomputable def Refl (u : ℕ → α) (n : ℕ) : ℕ :=
  Nat.card {w : Fac u n // rev w.val ∈ Fac u n}

/-- `Pal_x(n)` (ACLSS Sec. 3 (c)): the number of palindromic length-`n` factors of `u`. -/
noncomputable def Pal (u : ℕ → α) (n : ℕ) : ℕ :=
  Nat.card {w : Fac u n // rev w.val = w.val}

/-- `Unr_x(n)` (ACLSS Sec. 3 (a)): the number of length-`n` factors `w` of `u` whose reversal is
not a factor of `u`. -/
noncomputable def Unr (u : ℕ → α) (n : ℕ) : ℕ :=
  Nat.card {w : Fac u n // rev w.val ∉ Fac u n}

/-! ## Elementary facts about `Fac`, `rev` and the reflection relation -/

section Elementary

variable (u : ℕ → α) (n : ℕ)

theorem factor_mem_Fac (i : ℕ) : factor u n i ∈ Fac u n := ⟨i, rfl⟩

theorem Fac_nonempty : (Fac u n).Nonempty := ⟨_, factor_mem_Fac u n 0⟩

instance : Nonempty (Fac u n) := (Fac_nonempty u n).to_subtype

/-- Over a finite alphabet the set of length-`n` factors is finite. -/
theorem Fac_finite [Finite α] : (Fac u n).Finite := Set.toFinite _

variable {u n}

theorem rev_injective : Function.Injective (rev : (Fin n → α) → Fin n → α) := fun a b h => by
  simpa using congrArg rev h

theorem rev_eq_iff {a b : Fin n → α} : rev a = b ↔ a = rev b :=
  ⟨fun h => by rw [← h, rev_rev], fun h => by rw [h, rev_rev]⟩

/-- The reflection relation, in symmetric form. -/
theorem mk_eq_mk_iff {a b : Fac u n} :
    Quotient.mk (reflSetoid u n) a = Quotient.mk (reflSetoid u n) b ↔
      (a.val = b.val ∨ a.val = rev b.val) := by
  rw [Quotient.eq (r := reflSetoid u n)]
  change (b.val = a.val ∨ b.val = rev a.val) ↔ _
  rw [eq_comm (a := b.val) (b := a.val), eq_comm (a := b.val) (b := rev a.val), rev_eq_iff]

end Elementary

/-! ## Finite factor sets: `1 ≤ C` -/

section Positivity

variable (u : ℕ → α) (n : ℕ)

theorem one_le_C_of_finite (hfin : (Fac u n).Finite) : 1 ≤ C u n := by
  have : Finite (Fac u n) := hfin.to_subtype
  exact Nat.card_pos

theorem one_le_C [Finite α] : 1 ≤ C u n := one_le_C_of_finite u n (Fac_finite u n)

end Positivity

/-! ## Orbit counting for the involution `w ↦ rev w` on the factor set -/

section Counting

variable (u : ℕ → α) (n : ℕ)

/-- A factor lies in a two-element reflection class iff its reversal is a factor different from
itself. -/
def IsPair (w : Fac u n) : Prop := rev w.val ∈ Fac u n ∧ rev w.val ≠ w.val

variable {u n}

theorem isPair_rev {w : Fac u n} (hw : IsPair u n w) : IsPair u n ⟨rev w.val, hw.1⟩ := by
  refine ⟨?_, ?_⟩
  · simp only [rev_rev]; exact w.2
  · intro h
    exact hw.2 (by simpa using h.symm)

/-- Each reflection class contributes exactly `2` to the sum of `2 - [IsPair]` over its
members: either it is `{w}` with `¬ IsPair w`, or it is `{w, rev w}` with both members pairs. -/
theorem sum_fiber [Fintype (Fac u n)] [DecidablePred (IsPair u n)]
    [DecidableEq (Quotient (reflSetoid u n))] (w₀ : Fac u n) :
    ∑ w ∈ Finset.univ.filter
        (fun w => Quotient.mk (reflSetoid u n) w = Quotient.mk (reflSetoid u n) w₀),
      (2 - if IsPair u n w then 1 else 0) = 2 := by
  classical
  by_cases hp : IsPair u n w₀
  · set w₁ : Fac u n := ⟨rev w₀.val, hp.1⟩ with hw₁
    have hne : w₀ ≠ w₁ := fun h => hp.2 (congrArg Subtype.val h).symm
    have hset : Finset.univ.filter
        (fun w => Quotient.mk (reflSetoid u n) w = Quotient.mk (reflSetoid u n) w₀) =
          {w₀, w₁} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, mk_eq_mk_iff]
      constructor
      · rintro (h | h)
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Subtype.ext h)
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
    have h₁ : IsPair u n w₁ := isPair_rev hp
    rw [hset, Finset.sum_pair hne]
    simp [hp, h₁]
  · have hset : Finset.univ.filter
        (fun w => Quotient.mk (reflSetoid u n) w = Quotient.mk (reflSetoid u n) w₀) =
          {w₀} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        mk_eq_mk_iff]
      constructor
      · rintro (h | h)
        · exact Subtype.ext h
        · -- `w = rev w₀` is a factor, so `w₀` is a palindrome and `w = w₀`
          have hmem : rev w₀.val ∈ Fac u n := h ▸ w.2
          have hpal : rev w₀.val = w₀.val := by
            by_contra hne
            exact hp ⟨hmem, hne⟩
          exact Subtype.ext (h.trans hpal)
      · rintro rfl
        exact Or.inl rfl
    rw [hset, Finset.sum_singleton]
    simp [hp]

variable (u n)

/-- **Orbit counting.** If the set of length-`n` factors is finite, then
`2 r(n) + Refl(n) = 2 C(n) + Pal(n)`. -/
theorem two_mul_r_add_Refl (hfin : (Fac u n).Finite) :
    2 * r u n + Refl u n = 2 * C u n + Pal u n := by
  classical
  have : Finite (Fac u n) := hfin.to_subtype
  let : Fintype (Fac u n) := Fintype.ofFinite _
  set s : Fac u n → ℕ := fun w => if IsPair u n w then 1 else 0 with hs
  -- `Refl = Pal + #pairs`
  have hRefl : Refl u n = Pal u n + ∑ w, s w := by
    simp only [Refl, Pal, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases h1 : rev w.val = w.val
    · have h2 : rev w.val ∈ Fac u n := by rw [h1]; exact w.2
      have h3 : ¬ IsPair u n w := fun h => h.2 h1
      simp [hs, h1, h3]
    · by_cases h2 : rev w.val ∈ Fac u n
      · have h3 : IsPair u n w := ⟨h2, h1⟩
        simp [hs, h1, h2, h3]
      · have h3 : ¬ IsPair u n w := fun h => h2 h.1
        simp [hs, h1, h2, h3]
  -- `2 r = ∑ (2 - [pair])`, summing over reflection classes
  have hr : 2 * r u n = ∑ w, (2 - s w) := by
    rw [← Finset.sum_fiberwise Finset.univ (Quotient.mk (reflSetoid u n)) (fun w => 2 - s w)]
    have : ∀ q : Quotient (reflSetoid u n),
        ∑ w ∈ Finset.univ.filter (fun w => Quotient.mk (reflSetoid u n) w = q), (2 - s w) = 2 := by
      intro q
      induction q using Quotient.ind with
      | _ w₀ => exact sum_fiber w₀
    rw [Finset.sum_congr rfl fun q _ => this q, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      r, Nat.card_eq_fintype_card, mul_comm]
  -- `∑ (2 - [pair]) + ∑ [pair] = 2 C`
  have hC : ∑ w, (2 - s w) + ∑ w, s w = 2 * C u n := by
    rw [← Finset.sum_add_distrib]
    have : ∀ w, 2 - s w + s w = 2 := fun w => by
      have : s w ≤ 1 := by simp only [hs]; split_ifs <;> omega
      omega
    rw [Finset.sum_congr rfl fun w _ => this w, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      C, Nat.card_eq_fintype_card, mul_comm]
  omega

/-- `Pal ≤ Refl`: palindromic factors are reflected. -/
theorem Pal_le_Refl (hfin : (Fac u n).Finite) : Pal u n ≤ Refl u n := by
  have : Finite (Fac u n) := hfin.to_subtype
  have : Finite {w : Fac u n // rev w.val ∈ Fac u n} := Subtype.finite
  refine Nat.card_le_card_of_injective
    (fun w => ⟨w.1, by rw [w.2]; exact w.1.2⟩) ?_
  intro a b h
  apply Subtype.ext
  have := congrArg Subtype.val h
  exact this

/-- `Refl ≤ C`. -/
theorem Refl_le_C (hfin : (Fac u n).Finite) : Refl u n ≤ C u n := by
  have : Finite (Fac u n) := hfin.to_subtype
  exact Nat.card_le_card_of_injective _ Subtype.val_injective

/-- ACLSS equality (3), first line: `C = Unr + Refl`. -/
theorem C_eq_Unr_add_Refl (hfin : (Fac u n).Finite) : C u n = Unr u n + Refl u n := by
  classical
  have : Finite (Fac u n) := hfin.to_subtype
  let : Fintype (Fac u n) := Fintype.ofFinite _
  simp only [C, Unr, Refl, Nat.card_eq_fintype_card]
  rw [Fintype.card_subtype_compl, Nat.sub_add_cancel (Fintype.card_subtype_le _)]

/-- `2 r = 2 C - Refl + Pal` (in `ℕ`; the subtraction does not truncate since `Refl ≤ C`). -/
theorem two_mul_r_eq (hfin : (Fac u n).Finite) :
    2 * r u n = 2 * C u n - Refl u n + Pal u n := by
  have h := two_mul_r_add_Refl u n hfin
  have h1 := Refl_le_C u n hfin
  have h2 := Pal_le_Refl u n hfin
  omega

/-- `2 r = 2 C - Refl + Pal` in `ℤ`. -/
theorem two_mul_r_eq_int (hfin : (Fac u n).Finite) :
    (2 * r u n : ℤ) = 2 * C u n - Refl u n + Pal u n := by
  have h := two_mul_r_add_Refl u n hfin
  omega

/-- ACLSS Lemma 8 (second equality): `2 r - C = Unr + Pal`, i.e. `2 r = C + Unr + Pal`. -/
theorem two_mul_r_eq_C_add_Unr_add_Pal (hfin : (Fac u n).Finite) :
    2 * r u n = C u n + Unr u n + Pal u n := by
  have h := two_mul_r_add_Refl u n hfin
  have h1 := C_eq_Unr_add_Refl u n hfin
  omega

/-- ACLSS Thm. 9 (middle inequality): `C + Pal ≤ 2 r`. -/
theorem C_add_Pal_le_two_mul_r (hfin : (Fac u n).Finite) : C u n + Pal u n ≤ 2 * r u n := by
  have h := two_mul_r_eq_C_add_Unr_add_Pal u n hfin
  omega

/-- The identity `2 r = 2 C - Refl + Pal` in `ℤ`, over a finite alphabet. -/
theorem two_mul_r_eq_int' [Finite α] :
    (2 * r u n : ℤ) = 2 * C u n - Refl u n + Pal u n :=
  two_mul_r_eq_int u n (Fac_finite u n)

end Counting

/-! ## The trivial bounds `C ≤ 2 r` and `r ≤ C`, for every word -/

section Bounds

variable (u : ℕ → α) (n : ℕ)

/-- If the quotient is finite, so is the factor set (classes have at most two elements). -/
theorem finite_Fac_of_finite_quotient (hQ : Finite (Quotient (reflSetoid u n))) :
    (Fac u n).Finite := by
  classical
  let q : Fac u n → Quotient (reflSetoid u n) := Quotient.mk (reflSetoid u n)
  let f : Fac u n → Quotient (reflSetoid u n) × Bool := fun w => (q w, decide (w = (q w).out))
  have hf : Function.Injective f := by
    intro a b hab
    simp only [f, Prod.mk.injEq] at hab
    obtain ⟨hq, hd⟩ := hab
    have ha : q a = q (q a).out := (Quotient.out_eq _).symm
    have hb : q b = q (q b).out := (Quotient.out_eq _).symm
    have hiff : a = (q a).out ↔ b = (q b).out := decide_eq_decide.1 hd
    by_cases h : a = (q a).out
    · have h' : b = (q b).out := hiff.1 h
      rw [h, h', hq]
    · have h' : b ≠ (q b).out := fun e => h (hiff.2 e)
      -- both `a` and `b` are the reversal of the representative
      have ha' : a.val = rev (q a).out.val := by
        rcases (mk_eq_mk_iff.1 ha) with e | e
        · exact absurd (Subtype.ext e) h
        · exact e
      have hb' : b.val = rev (q b).out.val := by
        rcases (mk_eq_mk_iff.1 hb) with e | e
        · exact absurd (Subtype.ext e) h'
        · exact e
      exact Subtype.ext (by rw [ha', hb', hq])
  have : Finite (Fac u n) := Finite.of_injective f hf
  exact Set.toFinite _

theorem r_eq_zero_of_infinite (hinf : (Fac u n).Infinite) : r u n = 0 := by
  rw [r]
  have : Infinite (Quotient (reflSetoid u n)) := by
    rw [← not_finite_iff_infinite]
    exact fun h => hinf (finite_Fac_of_finite_quotient u n h)
  exact Nat.card_eq_zero_of_infinite

theorem C_eq_zero_of_infinite (hinf : (Fac u n).Infinite) : C u n = 0 := by
  rw [C]
  have : Infinite (Fac u n) := hinf.to_subtype
  exact Nat.card_eq_zero_of_infinite

/-- **Trivial lower bound** `C(n) ≤ 2 r(n)` (ACLSS Thm. 9), for every word `u` and every `n`. -/
theorem C_le_two_mul_r : C u n ≤ 2 * r u n := by
  by_cases hfin : (Fac u n).Finite
  · have := C_add_Pal_le_two_mul_r u n hfin
    omega
  · rw [C_eq_zero_of_infinite u n hfin]
    exact Nat.zero_le _

/-- **Trivial upper bound** `r(n) ≤ C(n)` (ACLSS Thm. 9), for every word `u` and every `n`. -/
theorem r_le_C : r u n ≤ C u n := by
  by_cases hfin : (Fac u n).Finite
  · have h := two_mul_r_add_Refl u n hfin
    have h2 := Pal_le_Refl u n hfin
    omega
  · rw [r_eq_zero_of_infinite u n hfin]
    exact Nat.zero_le _

/-- Both trivial bounds together: `C ≤ 2 r` and `r ≤ C`, for every word and every `n`. -/
theorem trivial_bounds : C u n ≤ 2 * r u n ∧ r u n ≤ C u n :=
  ⟨C_le_two_mul_r u n, r_le_C u n⟩

/-- The real ratio `r/C` lies in `[1/2, 1]` as soon as `Fac u n` is finite. -/
theorem ratio_mem_Icc (hfin : (Fac u n).Finite) :
    (r u n : ℝ) / C u n ∈ Set.Icc (1 / 2 : ℝ) 1 := by
  have hC : (0 : ℝ) < C u n := by exact_mod_cast one_le_C_of_finite u n hfin
  have h1 : (C u n : ℝ) ≤ 2 * r u n := by exact_mod_cast C_le_two_mul_r u n
  have h2 : (r u n : ℝ) ≤ C u n := by exact_mod_cast r_le_C u n
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hC]
    linarith
  · rw [div_le_one₀ hC]
    exact h2

end Bounds

/-! ## Limits of `r/C` -/

section Limits

/-- **Any limit of `r/C` lies in `[1/2, 1]`**, for an arbitrary alphabet, provided `Fac u n` is
finite for infinitely many `n`. (Some finiteness hypothesis is necessary: see
`limit_id_ratio`.) -/
theorem limit_mem_Icc_of_frequently_finite (u : ℕ → α)
    (hfin : ∃ᶠ n in atTop, (Fac u n).Finite) (L : ℝ)
    (h : Tendsto (fun n => (r u n : ℝ) / C u n) atTop (𝓝 L)) :
    1 / 2 ≤ L ∧ L ≤ 1 :=
  isClosed_Icc.mem_of_frequently_of_tendsto
    (hfin.mono fun n hn => ratio_mem_Icc u n hn) h

/-- **Any limit of `r/C` lies in `[1/2, 1]`** (finite alphabet; the form used in
`BDPConjecture35`). -/
theorem limit_mem_Icc [Finite α] (u : ℕ → α) (L : ℝ)
    (h : Tendsto (fun n => (r u n : ℝ) / C u n) atTop (𝓝 L)) :
    1 / 2 ≤ L ∧ L ≤ 1 :=
  limit_mem_Icc_of_frequently_finite u
    (Frequently.of_forall fun n => Fac_finite u n) L h

/-- Same statement with a `Fintype` instance, matching the binders of `BDPConjecture35`. -/
theorem limit_mem_Icc_fintype (β : Type) [Fintype β] (u : ℕ → β) (L : ℝ)
    (h : Tendsto (fun n => (r u n : ℝ) / C u n) atTop (𝓝 L)) :
    1 / 2 ≤ L ∧ L ≤ 1 :=
  limit_mem_Icc u L h

/-- For `u = id : ℕ → ℕ` (infinite alphabet), every `Fac u n` with `n ≥ 1` is infinite. -/
theorem Fac_id_infinite {n : ℕ} (hn : 1 ≤ n) : (Fac (id : ℕ → ℕ) n).Infinite := by
  refine Set.infinite_range_of_injective fun i j h => ?_
  have := congrFun h ⟨0, hn⟩
  simpa [factor] using this

/-- The finiteness hypothesis in `limit_mem_Icc_of_frequently_finite` cannot be dropped: for
`u = id : ℕ → ℕ` we have `C = r = 0` for `n ≥ 1`, so `r/C → 0 ∉ [1/2, 1]`. -/
theorem limit_id_ratio :
    Tendsto (fun n => (r (id : ℕ → ℕ) n : ℝ) / C (id : ℕ → ℕ) n) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [C_eq_zero_of_infinite _ _ (Fac_id_infinite hn)]
  simp

/-- Hence the unrestricted statement "for every word `u` (over any alphabet) and every `L`, if
`r/C → L` then `1/2 ≤ L ≤ 1`" is false; a finiteness hypothesis (e.g. a finite alphabet, as in
`limit_mem_Icc`) is needed. -/
theorem not_limit_mem_Icc_unrestricted :
    ¬ ∀ (u : ℕ → ℕ) (L : ℝ), Tendsto (fun n => (r u n : ℝ) / C u n) atTop (𝓝 L) →
      1 / 2 ≤ L ∧ L ≤ 1 := by
  intro h
  have := (h id 0 limit_id_ratio).1
  norm_num at this

end Limits

end ConjRes.ReflectionX
