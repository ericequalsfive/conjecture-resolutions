import ConjRes.BoylanSwati.Certificate
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Trace.Defs

/-!
# The level-19 modular equation mod 5 and the Hecke-trace hypothesis (definitions only)

Definitions only, based on `deltaT`, `heckeT19` of `ConjRes.BoylanSwati.Certificate`.

* `eRows`, `eCoef`: the coefficients `e_{ij}` of `E(X,Y) = Σ e_{ij} X^i Y^j` over `𝔽₅`;
* `modEq19 : 𝔽₅[X][Y]`, monic of degree 20 in `Y`;
* `deltaT19 = Δ̃(q¹⁹)`;
* `ModEq19Prop`: the modular equation `E(Δ̃(q), Δ̃(q¹⁹)) = 0` in `𝔽₅⟦q⟧` (a `Prop`);
* `HeckeTraceHyp`: `T₁₉(Δ̃^k) = -Tr_{E}(Y^k)(Δ̃)` for all `k ≥ 1` (a `Prop`).
-/

namespace ConjRes.BoylanSwati

open PowerSeries

/-- Coefficient rows of `E(X,Y) = Σ e_{ij} X^i Y^j` over `𝔽₅`; row `j` lists `e_{0j}, e_{1j}, …`. -/
def eRows : List (List ℕ) :=
  [[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1], [0,4,1,0,3,3,1,4,0,3,3,3,2,0,4,4,1,4],
   [0,1,4,0,2,1,4,4,4,0,0,2,4,1,3,2,4], [0,0,0,4,1,2,3,2,0,3,1,2,0,2,2,3],
   [0,3,2,1,3,3,2,4,1,2,0,1,4,2,3], [0,3,1,2,3,2,3,2,1,2,0,1,2,3,0,1],
   [0,1,4,3,2,3,2,2,3,0,0,4,1], [0,4,4,2,4,2,2,3,4,3,1,1], [0,0,4,0,1,1,3,4,1,1,4],
   [0,3,0,3,2,2,0,3,1,4], [0,3,0,1,0,0,0,1,4,0,1], [0,3,2,2,1,1,4,1], [0,2,4,0,4,2,1],
   [0,0,1,2,2,3], [0,4,3,2,3], [0,4,2,3,0,1], [0,1,4], [0,4], [0], [0], [1]]

/-- `e_{ij}`. -/
def eCoef (i j : ℕ) : ℕ := (eRows.getD j []).getD i 0

/-- The level-19 modular polynomial mod 5 as an element of `𝔽₅[X][Y]` (monic of degree 20). -/
noncomputable def modEq19 : Polynomial (Polynomial (ZMod 5)) :=
  ∑ j ∈ Finset.range 21, ∑ i ∈ Finset.range 21,
    Polynomial.C (Polynomial.C (eCoef i j : ZMod 5) * Polynomial.X ^ i) * Polynomial.X ^ j

/-- `Δ̃(q¹⁹)`. -/
noncomputable def deltaT19 : PowerSeries (ZMod 5) :=
  PowerSeries.mk fun n => if 19 ∣ n then coeff (n / 19) deltaT else 0

/-- The level-19 modular equation mod 5, `E(Δ̃(q), Δ̃(q¹⁹)) = 0` in `𝔽₅⟦q⟧`, as a proposition
(proved as `modEq19_holds` in `ConjRes.BoylanSwati.Final`). -/
def ModEq19Prop : Prop :=
  ∑ j ∈ Finset.range 21, ∑ i ∈ Finset.range 21,
    (eCoef i j : ZMod 5) • (deltaT ^ i * deltaT19 ^ j) = 0

/-- The Hecke operator is minus the trace of `Y^k` over the correspondence `E`, as a proposition
(proved as `heckeTraceHyp_holds` in `ConjRes.BoylanSwati.Final`). -/
def HeckeTraceHyp : Prop :=
  ∀ k : ℕ, 1 ≤ k → heckeT19 (deltaT ^ k) =
    -Polynomial.aeval deltaT
      (Algebra.trace (Polynomial (ZMod 5)) (AdjoinRoot modEq19) (AdjoinRoot.root modEq19 ^ k))

end ConjRes.BoylanSwati
