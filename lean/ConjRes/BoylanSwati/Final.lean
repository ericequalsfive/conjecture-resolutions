import ConjRes.BoylanSwati.Modular.EsymmMain
import ConjRes.BoylanSwati.Modular.ModEqProof
import ConjRes.BoylanSwati.Bridge.HeckeTrace
import ConjRes.BoylanSwati.Core.Main
import ConjRes.BoylanSwati.Part4.Main
import ConjRes.BoylanSwati.Main

/-!
# Boylan–Swati Conjecture 1.7, unconditionally

Numbering of parts as in arXiv:2410.24182 v3, Conjecture 1.7 (1)–(4). The published version
(Acta Arith. 224 (2026), 197–220) states the same conjecture as an unnumbered table statement
(= part (1)) followed by (i)–(iii) (= parts (2)–(4)), with the hypothesis `5 ∤ k` for all parts.

Assembly of the verified chain (no hypotheses):

* `Modular.esymmIdentity` — the elementary symmetric functions of the 20 conjugates of
  `19¹²Δ(19τ)` are explicit level-one forms (Newton + level-one Sturm bound);
* `Modular.modEq19_of_esymm` — hence the level-19 modular equation `E(Δ̃(q), Δ̃(q¹⁹)) = 0` mod 5;
* `Bridge.heckeTrace_of_modEq19` — hence `T₁₉(Δ̃^k) = -Tr_E(Y^k)(Δ̃)`;
* `tableII_of_heckeTrace`, `Core.pE_degree` — hence part (1) (Table II);
* `boylanSwati_parts_2_3_trueD` — parts (2), (3);
* `part4_nilpotencyIndex_le` — part (4).
-/

namespace ConjRes.BoylanSwati

/-- The level-19 modular equation mod 5. -/
theorem modEq19_holds : ModEq19Prop :=
  Modular.modEq19_of_esymm Modular.esymmIdentity

/-- `T₁₉(Δ̃^k) = -Tr(Y^k)(Δ̃)` for all `k ≥ 1`. -/
theorem heckeTraceHyp_holds : HeckeTraceHyp :=
  Bridge.heckeTrace_of_modEq19 modEq19_holds

/-- Table II holds for the true degree function (with `D(1) = D(2) = -∞`). -/
theorem tableII_Ddeg : TableII Ddeg :=
  tableII_of_heckeTrace heckeTraceHyp_holds

/-- **Part (1).** For `k ≥ 1`, `5 ∤ k`: `Δ̃^k | T₁₉` is a polynomial in `Δ̃` over `𝔽₅`, and every
such polynomial has degree `tableII k` (Table II of the paper; `-∞` for `k = 1, 2`). -/
theorem boylanSwati_part1 (k : ℕ) (hk : 1 ≤ k) (h5 : ¬ 5 ∣ k) :
    (∃ P : Polynomial (ZMod 5), Polynomial.aeval deltaT P = heckeT19 (deltaT ^ k)) ∧
      ∀ P : Polynomial (ZMod 5), Polynomial.aeval deltaT P = heckeT19 (deltaT ^ k) →
        P.degree = tableII k := by
  have hP : Polynomial.aeval deltaT (-(Core.pE k)) = heckeT19 (deltaT ^ k) := by
    rw [map_neg, heckeTraceHyp_holds k hk]
    rfl
  refine ⟨⟨_, hP⟩, fun P hQ => ?_⟩
  have hEq : P = -(Core.pE k) := Core.aeval_deltaT_injective (hQ.trans hP.symm)
  rw [hEq, Polynomial.degree_neg]
  exact Core.pE_degree k hk h5

/-- **Boylan–Swati Conjecture 1.7, all four parts, for every `k ≥ 1` with `5 ∤ k`.**
(1) Table II; (2) the recurrence for `c_t = S'(5^t+1) - 1` and the digit formula for `S'(k)`;
(3) `S'(k) ≤ 15 k^α`, `α = log₅((3+√17)/2)`; (4) `N₁₉(Δ̃^k, 5) ≤ S'(k)`, where `N₁₉` is the
least `u ≥ 1` with `T₁₉^u(Δ̃^k) = 0`. -/
theorem boylanSwati_conj17 :
    -- part (1)
    (∀ k : ℕ, 1 ≤ k → ¬ 5 ∣ k →
      (∃ P : Polynomial (ZMod 5), Polynomial.aeval deltaT P = heckeT19 (deltaT ^ k)) ∧
        ∀ P : Polynomial (ZMod 5), Polynomial.aeval deltaT P = heckeT19 (deltaT ^ k) →
          P.degree = tableII k) ∧
    -- the iteration defining `S'` terminates
    (∀ k : ℕ, 1 ≤ k → ¬ 5 ∣ k →
      1 ≤ Sprime Ddeg k ∧ (Dprime Ddeg)^[Sprime Ddeg k] (k : WithBot ℕ) = ⊥) ∧
    -- part (2)
    (cS Ddeg 0 = 0 ∧ cS Ddeg 1 = 2 ∧
      ∀ i, 2 ≤ i → cS Ddeg i = 3 * cS Ddeg (i - 1) + 2 * cS Ddeg (i - 2)) ∧
    (∀ k : ℕ, 1 ≤ k → ¬ 5 ∣ k →
      Sprime Ddeg k = Sprime Ddeg ((Nat.digits 5 k).getD 0 0 + 5 * (Nat.digits 5 k).getD 1 0) +
        ∑ i ∈ Finset.range (Nat.digits 5 k).length,
          if 2 ≤ i then (Nat.digits 5 k).getD i 0 * cS Ddeg i else 0) ∧
    -- part (3)
    (∀ k : ℕ, 1 ≤ k → ¬ 5 ∣ k →
      (Sprime Ddeg k : ℝ) ≤ 15 * (k : ℝ) ^ Real.logb 5 ((3 + Real.sqrt 17) / 2)) ∧
    -- part (4)
    (∀ k : ℕ, 1 ≤ k → ¬ 5 ∣ k →
      1 ≤ Nnil k ∧ Nnil k ≤ Sprime Ddeg k ∧ heckeT19^[Nnil k] (deltaT ^ k) = 0) := by
  obtain ⟨h1, h2, h3, h4⟩ := boylanSwati_parts_2_3_trueD tableII_Ddeg
  exact ⟨boylanSwati_part1, h1, h2, h3, h4,
    fun k hk h5 => part4_nilpotencyIndex_le heckeTraceHyp_holds k hk h5⟩

end ConjRes.BoylanSwati
