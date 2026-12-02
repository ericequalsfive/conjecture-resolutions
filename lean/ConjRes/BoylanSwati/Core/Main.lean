import ConjRes.BoylanSwati.Core.Degree
import ConjRes.BoylanSwati.Core.DeltaInj
import ConjRes.BoylanSwati.Main

/-!
# Boylan-Swati Conjecture 1.7, part (1), from the Hecke-trace hypothesis

Source: M. Boylan, Swati, Acta Arith. 224 (2026), 197-220, Sec. 1.3.1 (arXiv:2410.24182 v3,
Conjecture 1.7): the Table 2 statement for `D₁₉(k,5) = deg_{Δ̃}(Δ̃^k | T₁₉)`, `5 ∤ k`.

**Main results** (no axioms beyond `propext`, `Classical.choice`, `Quot.sound`):

* `traceDegree_tableII` (unconditional, purely algebraic): for `k ≥ 1`, `5 ∤ k`, the trace
  `Tr_{𝔽₅[X]}(Y^k)` of `Y^k` in `𝔽₅[X][Y]/(E)` (`E = modEq19`, the level-19 modular polynomial
  mod 5 as given by its coefficient table `eRows`) has degree `tableII k` (`⊥` for `k = 1, 2`).
* `tableII_of_heckeTrace`: `HeckeTraceHyp → TableII Ddeg`,
  i.e. part (1) of the conjecture (with `D(1) = D(2) = -∞`) for the true degree
  function `Ddeg k = deg_{Δ̃} T₁₉(Δ̃^k)`.
* `boylanSwati_parts_1_2_3_of_heckeTrace`: parts (1), (2), (3) from `HeckeTraceHyp`.

`HeckeTraceHyp` (in `ConjRes.BoylanSwati.ModEq`) states `T₁₉(Δ̃^k) = -Tr_E(Y^k)(Δ̃)` for all
`k ≥ 1`. It enters here as a hypothesis; it is proved as `heckeTraceHyp_holds` in
`ConjRes.BoylanSwati.Final`.

**Proof route** (see the module docstrings of `ConjRes.BoylanSwati.Core.*`):
1. `DeltaInj`: `Δ̃` is transcendental (`Δ̃ = q·g`, `g(0) = 1`), so `Ddeg k = deg Tr(Y^k)`.
2. `Bridge`: over `𝔽₅[u,u⁻¹]` with `X = u⁻³`, `Y ↦ u⁻³(1+uV)` is an isomorphism
   `𝔽₅[X][Y]/(E) ⊗ 𝔽₅[u,u⁻¹] ≅ 𝔽₅[u,u⁻¹][V]/(H)` (from the kernel-checked identity
   `u⁶⁰E(u⁻³,u⁻³(1+uV)) = u²⁰H(u,V)`), and traces commute with base change; hence
   `3·deg Tr(Y^k) + v_u(Tr(U^k)) = 3k`, `U = 1 + uV`.
3. `Model`, `ModelCorrect`: the traces `Tr(U^j V^n) mod u^N` needed below are computed by a
   kernel-checked model of `𝔽₅[u][V]/(H)` (coordinates `V^m mod H` via the companion shift).
4. `Degree`: Frobenius `U^{5^t} = 1 + u^{5^t}V^{5^t}`, the congruence
   `V^{5^t} ≡ V^{25 or 125} (mod u¹²)` from `(V²⁵ - V)² ∈ u·AH`, and the binomial expansion give
   `v_u(Tr(U^k)) = 5^t + 1` / `5^t + 5` (`k = j + 5^t m`, `j ∈ {1,2}`, `5 ∤ m`, `t` odd/even) and
   `6, 9, 12` (`k ≡ 3, 4 mod 5`; `9` for `k ≡ 13`, `12` for `k ≡ 14 mod 25`); `Tr(U) = Tr(U²) = 0`.
-/

namespace ConjRes.BoylanSwati

open Core

/-- **Part (1), algebraic core (unconditional).** For `k ≥ 1` with `5 ∤ k`, the degree of the
trace `Tr_{𝔽₅[X]}(Y^k) ∈ 𝔽₅[X]` of `Y^k` in `𝔽₅[X][Y]/(E)` is given by Table II
(`⊥ = -∞` for `k = 1, 2`). -/
theorem traceDegree_tableII (k : ℕ) (hk : 1 ≤ k) (h5 : ¬ 5 ∣ k) :
    (Algebra.trace (Polynomial (ZMod 5)) (AdjoinRoot modEq19) (AdjoinRoot.root modEq19 ^ k)).degree
      = tableII k :=
  pE_degree k hk h5

/-- **Boylan-Swati Conjecture 1.7, part (1), from the Hecke-trace hypothesis.**
If `T₁₉(Δ̃^k) = -Tr_E(Y^k)(Δ̃)` for all `k ≥ 1` (`HeckeTraceHyp`), then the true
degree function `D₁₉(k,5) = deg_{Δ̃}(Δ̃^k | T₁₉)` (`Ddeg`) satisfies Table II for every `k ≥ 1`
with `5 ∤ k` (with `D₁₉(1,5) = D₁₉(2,5) = -∞`). -/
theorem tableII_of_heckeTrace (h : HeckeTraceHyp) : TableII Ddeg := fun k hk h5 => by
  rw [Ddeg_eq_degree_pE h k hk]
  exact pE_degree k hk h5

/-- **Parts (1), (2), (3) of Conjecture 1.7 from the Hecke-trace hypothesis** (combining
`tableII_of_heckeTrace` with `boylanSwati_parts_2_3_trueD`). -/
theorem boylanSwati_parts_1_2_3_of_heckeTrace (h : HeckeTraceHyp) :
    TableII Ddeg ∧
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
  ⟨tableII_of_heckeTrace h, boylanSwati_parts_2_3_trueD (tableII_of_heckeTrace h)⟩

end ConjRes.BoylanSwati
