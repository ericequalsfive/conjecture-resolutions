import ConjRes.BoylanSwati.Growth
import ConjRes.BoylanSwati.Certificate

/-!
# Boylan-Swati Conjecture 1.7: parts (2) and (3) from Table II

Source: M. Boylan, Swati, arXiv:2410.24182 v3, Sec. 1.3.1, Conjecture 1.7 (Acta Arith. 224 (2026),
Sec. 1.3.1: the Table 2 statement and (i)-(iii); the hypothesis `5 ∤ k` governs all parts).

**What is proved here (no axioms beyond `propext`, `Classical.choice`, `Quot.sound`):**
* `boylanSwati_parts_2_3`: for **every** `D : ℕ → WithBot ℕ` satisfying the hypothesis
  `TableII D` (Table II at all `k ≥ 1`, `5 ∤ k`), with `D'`, `S'` and `c_t = S'(5^t+1) - 1`
  defined as in the paper (formalization conventions — ℕ-truncated `d - 1`, `sInf ∅ = 0`,
  `D'(-∞) = -∞` — are never reached under `TableII D`: `D(k) ≥ 1` for `k ≥ 3`, `5 ∤ k`, and termination
  and minimality of `S'` are proved). The paper writes "iteration of `D_ℓ`"; the intended `D'_ℓ`
  is iterated here:
  - part (2): `c₀ = 0`, `c₁ = 2`, `cᵢ = 3cᵢ₋₁ + 2cᵢ₋₂` and
    `S'(k) = S'(a₀ + 5a₁) + Σ_{i ≥ 2} aᵢcᵢ` for `k = Σ aᵢ5ⁱ`, `5 ∤ k`;
  - part (3): `S'(k) ≤ 15 · k^α`, `α = log₅((3 + √17)/2)`, for `k ≥ 1`, `5 ∤ k`;
  - and the iteration defining `S'` terminates (`1 ≤ S'(k)`, `D'^{(S'(k))}(k) = -∞`).
* `boylanSwati_parts_2_3_trueD`: the same for the true degree function `D = Ddeg` (defined from
  `Δ̃ ∈ 𝔽₅⟦q⟧` and `T₁₉`), under the explicit hypothesis `TableII Ddeg`, which is part (1)
  (Table 2 of the paper) together with the values `D(1) = D(2) = -∞`, i.e.
  `T₁₉(Δ̃) = T₁₉(Δ̃²) = 0` mod 5 (Table 2 itself is undefined at `k = 1, 2`, where `v₅(0)`
  would be needed). This hypothesis is proved in `ConjRes.BoylanSwati.Final` (`tableII_Ddeg`).
* `part3_sharp` (in `Growth.lean`, a separate theorem): `(5^t+1)^α ≤ 2ρ·S'(5^t+1)`, so the
  exponent `α` cannot be lowered.
* `tableII_certificate` (in `Certificate.lean`): a kernel-checked sanity certificate that the
  degrees computed from truncated `q`-expansions mod 5 match Table II for `k ≤ 130`.

Part (1) (`TableII Ddeg`) and part (4) are proved in `ConjRes.BoylanSwati.Core`,
`ConjRes.BoylanSwati.Part4` and assembled, without hypotheses, in `ConjRes.BoylanSwati.Final`.
-/

namespace ConjRes.BoylanSwati

/-- **Boylan-Swati Conjecture 1.7, parts (2) and (3), for any `D` satisfying Table II.**

Hypothesis (explicit, not an axiom): `hD : TableII D`, i.e. `D k = tableII k` for all `k ≥ 1`
with `5 ∤ k`. For the true degree function this hypothesis is part (1) of the conjecture plus
the values `D(1) = D(2) = -∞` (see the module docstring).

Conclusions (`cS D t = S'(5^t + 1) - 1` is the paper's `c_t`):
1. the iteration defining `S'` terminates: `1 ≤ S'(k)` and `D'^{(S'(k))}(k) = -∞`;
2. part (2), recurrence: `c₀ = 0`, `c₁ = 2`, `cᵢ = 3cᵢ₋₁ + 2cᵢ₋₂` (`i ≥ 2`);
3. part (2), digit formula: `S'(k) = S'(s) + Σ_{i ≥ 2} aᵢ cᵢ`, `s = a₀ + 5a₁` (`aᵢ` the base-5 digits of `k`);
4. part (3): `S'(k) ≤ 15 k^α` with `α = log₅((3 + √17)/2)`. -/
theorem boylanSwati_parts_2_3 {D : ℕ → WithBot ℕ} (hD : TableII D) :
    (∀ k : ℕ, 1 ≤ k → ¬ 5 ∣ k →
      1 ≤ Sprime D k ∧ (Dprime D)^[Sprime D k] (k : WithBot ℕ) = ⊥) ∧
    (cS D 0 = 0 ∧ cS D 1 = 2 ∧ ∀ i, 2 ≤ i → cS D i = 3 * cS D (i - 1) + 2 * cS D (i - 2)) ∧
    (∀ k : ℕ, 1 ≤ k → ¬ 5 ∣ k →
      Sprime D k = Sprime D ((Nat.digits 5 k).getD 0 0 + 5 * (Nat.digits 5 k).getD 1 0) +
        ∑ i ∈ Finset.range (Nat.digits 5 k).length,
          if 2 ≤ i then (Nat.digits 5 k).getD i 0 * cS D i else 0) ∧
    (∀ k : ℕ, 1 ≤ k → ¬ 5 ∣ k →
      (Sprime D k : ℝ) ≤ 15 * (k : ℝ) ^ Real.logb 5 ((3 + Real.sqrt 17) / 2)) := by
  refine ⟨fun k hk h5 => ?_, (part2 hD).1, fun k hk h5 => ?_, fun k hk h5 => (part3 hD k hk h5).2⟩
  · obtain ⟨h1, h2, -⟩ := Sprime_spec hD k hk h5
    exact ⟨h1, h2⟩
  rw [digits_low_block]
  exact (part2 hD).2 k hk h5

/-- **Parts (2) and (3) for the true degree function `D₁₉ = Ddeg`, from part (1).**
The hypothesis `h1 : TableII Ddeg` is part (1) of Conjecture 1.7 (Table II for
`D₁₉(k,5) = deg_{Δ̃}(Δ̃^k | T₁₉)`, `5 ∤ k`, `k ≥ 3`) together with the values
`D₁₉(1,5) = D₁₉(2,5) = -∞`; it is proved as `tableII_Ddeg` in `ConjRes.BoylanSwati.Final`. -/
theorem boylanSwati_parts_2_3_trueD (h1 : TableII Ddeg) :
    (∀ k : ℕ, 1 ≤ k → ¬ 5 ∣ k →
      1 ≤ Sprime Ddeg k ∧ (Dprime Ddeg)^[Sprime Ddeg k] (k : WithBot ℕ) = ⊥) ∧
    (cS Ddeg 0 = 0 ∧ cS Ddeg 1 = 2 ∧
      ∀ i, 2 ≤ i → cS Ddeg i = 3 * cS Ddeg (i - 1) + 2 * cS Ddeg (i - 2)) ∧
    (∀ k : ℕ, 1 ≤ k → ¬ 5 ∣ k →
      Sprime Ddeg k = Sprime Ddeg ((Nat.digits 5 k).getD 0 0 + 5 * (Nat.digits 5 k).getD 1 0) +
        ∑ i ∈ Finset.range (Nat.digits 5 k).length,
          if 2 ≤ i then (Nat.digits 5 k).getD i 0 * cS Ddeg i else 0) ∧
    (∀ k : ℕ, 1 ≤ k → ¬ 5 ∣ k →
      (Sprime Ddeg k : ℝ) ≤ 15 * (k : ℝ) ^ Real.logb 5 ((3 + Real.sqrt 17) / 2)) :=
  boylanSwati_parts_2_3 h1

/-- Explicit values: under Table II, `S'(k) = W(k)`, e.g. `S'(5^t + 1) = c_t + 1` with
`c = 0, 2, 6, 22, 78, 278, …` (the closed form is `c_t = (2/√17)(ρ^t - ρ̄^t)`, not needed). -/
example {D : ℕ → WithBot ℕ} (hD : TableII D) : Sprime D 126 = 23 := by
  have := Sprime_pow_add_one hD 3
  norm_num at this
  rw [this]
  rfl

end ConjRes.BoylanSwati
