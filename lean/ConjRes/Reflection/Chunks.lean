import ConjRes.Reflection.Tables

/-!
# Range-split finite checks

The automaton certificates are verified by kernel evaluation of statements `∀ q : Fin n, P q`
over a few hundred states. Evaluating such a statement in one `decide` keeps every intermediate
term of every state alive in a single kernel type-checking run, which needs many gigabytes of
memory.

Instead, each certificate is checked on consecutive ranges of states
`∀ q : Fin n, lo ≤ q.val → q.val < hi → P q` (one small declaration per range, each checked by
its own kernel run, so its caches are released before the next range starts), and the ranges are
glued back together with `fin_range_glue` and `fin_range_all`.

`MatrixRow` is the per-state form of the hypothesis `hr` of `matrix_step`; it unfolds
(reducibly) to exactly that hypothesis.
-/

namespace ConjRes.Reflection

/-- Glue the checks of two adjacent ranges `[lo, mid)` and `[mid, hi)` of states. -/
theorem fin_range_glue {n : ℕ} {P : Fin n → Prop} {lo mid hi : ℕ}
    (h₁ : ∀ q : Fin n, lo ≤ q.val → q.val < mid → P q)
    (h₂ : ∀ q : Fin n, mid ≤ q.val → q.val < hi → P q) :
    ∀ q : Fin n, lo ≤ q.val → q.val < hi → P q := fun q hl hh =>
  (Nat.lt_or_ge q.val mid).elim (h₁ q hl) (fun hm => h₂ q hm hh)

/-- A check of the full range `[0, n)` covers every state of `Fin n`. -/
theorem fin_range_all {n : ℕ} {P : Fin n → Prop}
    (h : ∀ q : Fin n, 0 ≤ q.val → q.val < n → P q) : ∀ q, P q := fun q =>
  h q (Nat.zero_le _) q.isLt

/-- The row hypothesis `hr` of `matrix_step` at one state `q`. -/
abbrev MatrixRow {Q A : Type*} (qi : Q → ℕ) (stride low baseM : ℕ) (mat : A → ℕ)
    (p : Q → A × Digit → Q) (q : Q) : Prop :=
  ∀ a, ((mat a >>> (qi q * stride)) &&& low) =
    (((baseM >>> (qi (p q (a,0)) * stride)) |||
      (baseM >>> (qi (p q (a,1)) * stride)) |||
      (baseM >>> (qi (p q (a,2)) * stride))) &&& low)

end ConjRes.Reflection
