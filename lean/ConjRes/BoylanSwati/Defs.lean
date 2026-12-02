import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.List.GetD

/-!
# Boylan-Swati Conjecture 1.7: the combinatorial definitions

Source: M. Boylan, Swati, *Indices of nilpotency in certain spaces of modular forms*,
arXiv:2410.24182 v3, Sec. 1.3.1, Conjecture 1.7; Acta Arith. 224 (2026), 197-220, Sec. 1.3.1
(there: the Table 2 statement and parts (i)-(iii)).

Numbering used here (arXiv v3):
* **part (1)**: Table II, the formula for `D(k) = D₁₉(k,5) = deg_{Δ̃}(Δ̃^k | T₁₉)`, `5 ∤ k`;
* **part (2)**: `c_t := S'(5^t + 1) - 1` satisfies `c₀ = 0`, `c₁ = 2`, `cᵢ = 3cᵢ₋₁ + 2cᵢ₋₂`, and
  `S'(k) = S'(s) + Σ_{i ≥ 2} aᵢ cᵢ` for `k = Σ aᵢ 5ⁱ`, `s = a₀ + 5a₁`;
* **part (3)**: `S'(k) = O(k^α)` with `α = log₅((3 + √17)/2)`;
* **part (4)**: `N₁₉(Δ̃^k, 5) ≤ S'(k)`.

In this directory the degree function is an *arbitrary* function `D : ℕ → WithBot ℕ`
(`⊥` plays the role of `-∞ = deg 0`). Parts (2) and (3) are proved for every `D` satisfying the
hypothesis `TableII D` ("`D` agrees with Table II at every `k ≥ 1` with `5 ∤ k`"). Part (1)
(that the true degree function `D₁₉` satisfies `TableII`) and part (4) are proved from the
level-19 modular equation mod 5 in `ConjRes.BoylanSwati.Core`, `ConjRes.BoylanSwati.Part4`, and
assembled in `ConjRes.BoylanSwati.Final`.
-/

namespace ConjRes.BoylanSwati

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- Table II of Boylan-Swati as a function `ℕ → ℕ ∪ {-∞}` (`⊥ = -∞`), for `k ≥ 1`, `5 ∤ k`.
For `k ≡ j (mod 5)`, `j ∈ {1, 2}`, with `t = v₅(k - j)` (the *exponent* of `5`):
`k - (5^t + 1)/3` if `t` is odd and `k - (5^t + 5)/3` if `t` is even; for `k ≡ 3, 4 (mod 5)`:
`k - 2`, except `k - 3` if `k ≡ 13` and `k - 4` if `k ≡ 14 (mod 25)`.
The values `k = 1, 2` (where `v₅(0)` would be needed) are `-∞`: `T₁₉(Δ̃) = T₁₉(Δ̃²) = 0`.
Values at `5 ∣ k` are irrelevant. -/
def tableII (k : ℕ) : WithBot ℕ :=
  if k = 1 ∨ k = 2 then ⊥
  else if k % 5 = 1 ∨ k % 5 = 2 then
    (let t := padicValNat 5 (k - k % 5)
     if t % 2 = 1 then ((k - (5 ^ t + 1) / 3 : ℕ) : WithBot ℕ)
     else ((k - (5 ^ t + 5) / 3 : ℕ) : WithBot ℕ))
  else if k % 25 = 13 then ((k - 3 : ℕ) : WithBot ℕ)
  else if k % 25 = 14 then ((k - 4 : ℕ) : WithBot ℕ)
  else ((k - 2 : ℕ) : WithBot ℕ)

/-- **The hypothesis "Table II holds for `D`"** (for the true degree function `D = D₁₉(·, 5)`
this is part (1) of Conjecture 1.7 together with the values at `k = 1, 2`, see `tableII`;
here it is an assumption on an arbitrary `D`). -/
def TableII (D : ℕ → WithBot ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ¬ 5 ∣ k → D k = tableII k

/-- The modified degree step `D'` on `ℕ ∪ {-∞}` (Boylan-Swati, before Conj. 1.7):
`D'(k) = D(k) - 1` if `5 ∣ D(k)`, `D'(k) = D(k)` otherwise, and `D'(-∞) = -∞`. -/
def Dprime (D : ℕ → WithBot ℕ) : WithBot ℕ → WithBot ℕ
  | ⊥ => ⊥
  | (k : ℕ) =>
      match D k with
      | ⊥ => ⊥
      | (d : ℕ) => if 5 ∣ d then ((d - 1 : ℕ) : WithBot ℕ) else (d : WithBot ℕ)

/-- `S'(k) = S'₁₉(k,5) = min {t ≥ 1 : D'^{(t)}(k) = -∞}` (and `0` if the set is empty, which
never happens under `TableII D` for `5 ∤ k`, see `Sprime_spec`). -/
noncomputable def Sprime (D : ℕ → WithBot ℕ) (k : ℕ) : ℕ :=
  sInf {t : ℕ | 1 ≤ t ∧ (Dprime D)^[t] (k : WithBot ℕ) = ⊥}

/-- The paper's `c_t := S'(5^t + 1) - 1` (part (2) of Conj. 1.7). -/
noncomputable def cS (D : ℕ → WithBot ℕ) (t : ℕ) : ℕ := Sprime D (5 ^ t + 1) - 1

/-- The sequence `c₀ = 0`, `c₁ = 2`, `cᵢ = 3cᵢ₋₁ + 2cᵢ₋₂` (`0, 2, 6, 22, 78, 278, 990, …`). -/
def c : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | (i + 2) => 3 * c (i + 1) + 2 * c i

/-- The exponent `α = log₅((3 + √17)/2) ≈ 0.7892` of part (3). -/
noncomputable def alpha : ℝ := Real.logb 5 ((3 + Real.sqrt 17) / 2)

end ConjRes.BoylanSwati
