import ConjRes.BoylanSwati.ModEq

/-!
# Elementary facts about the level-19 modular polynomial `E` mod 5

* `eCoef_symm`: `E(X,Y)` is symmetric, `e_{ij} = e_{ji}` (kernel `decide` on `eRows`);
* `modEq19_monic`, `modEq19_natDegree`: `modEq19 ∈ 𝔽₅[X][Y]` is monic of degree 20 in `Y`;
* `eval₂_modEq19`: `modEq19` evaluated at `X ↦ a`, `Y ↦ b` in any commutative ring;
* `map_modEqSum`: a ring hom applied to the double sum of `ModEq19Prop`;
* `modEq19_swap`: `ModEq19Prop` implies `E(Δ̃(q¹⁹), Δ̃(q)) = 0` (by symmetry).
-/

namespace ConjRes.BoylanSwati.Bridge

open ConjRes.BoylanSwati Polynomial Finset

/-- `E` is symmetric: `e_{ij} = e_{ji}` for `i, j ≤ 20`. -/
theorem eCoef_symm : ∀ i < 21, ∀ j < 21, eCoef i j = eCoef j i := by decide

/-- The coefficients of `Y^20` in `E`: `e_{i,20} = [i = 0]`. -/
theorem eCoef_row20 : ∀ i < 21, (eCoef i 20 : ZMod 5) = if i = 0 then 1 else 0 := by decide

/-- `modEq19 = Σ_j C(Σ_i e_{ij} X^i) Y^j`. -/
theorem modEq19_eq : modEq19 =
    ∑ j ∈ range 21, C (∑ i ∈ range 21, C (eCoef i j : ZMod 5) * X ^ i) * X ^ j := by
  unfold modEq19
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sum, Finset.sum_mul]

theorem modEq19_natDegree_le : modEq19.natDegree ≤ 20 := by
  rw [modEq19_eq]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
  have := Finset.mem_range.mp hj
  omega

theorem modEq19_coeff_20 : modEq19.coeff 20 = 1 := by
  rw [modEq19_eq, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq (range 21) 20]
  simp only [Finset.mem_range, show 20 < 21 by norm_num, ↓reduceIte]
  rw [Finset.sum_congr rfl fun i hi => by rw [eCoef_row20 i (Finset.mem_range.mp hi)]]
  simp

theorem modEq19_monic : modEq19.Monic :=
  Polynomial.monic_of_natDegree_le_of_coeff_eq_one 20 modEq19_natDegree_le modEq19_coeff_20

theorem modEq19_natDegree : modEq19.natDegree = 20 :=
  Polynomial.natDegree_eq_of_le_of_coeff_ne_zero modEq19_natDegree_le
    (by rw [modEq19_coeff_20]; exact one_ne_zero)

/-- `E(a, b)` for `modEq19` evaluated with `X ↦ a` (through any ring hom `c` on `𝔽₅`), `Y ↦ b`. -/
theorem eval₂_modEq19 {S : Type*} [CommRing S] (c : ZMod 5 →+* S) (a b : S) :
    modEq19.eval₂ (Polynomial.eval₂RingHom c a) b =
      ∑ j ∈ range 21, ∑ i ∈ range 21, (eCoef i j : S) * a ^ i * b ^ j := by
  unfold modEq19
  simp only [Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_X_pow, Polynomial.coe_eval₂RingHom, map_natCast, Polynomial.eval₂_natCast]

/-- A ring hom applied to the double sum `Σ_j Σ_i e_{ij} • (u^i v^j)`. -/
theorem map_modEqSum {T S : Type*} [CommRing T] [Algebra (ZMod 5) T] [CommRing S]
    (ψ : T →+* S) (u v : T) :
    ψ (∑ j ∈ range 21, ∑ i ∈ range 21, (eCoef i j : ZMod 5) • (u ^ i * v ^ j)) =
      ∑ j ∈ range 21, ∑ i ∈ range 21, (eCoef i j : S) * ψ u ^ i * ψ v ^ j := by
  simp only [map_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, map_mul, map_natCast, map_mul, map_pow, map_pow,
    mul_assoc]

/-- By symmetry of `E`, `ModEq19Prop` gives `E(Δ̃(q¹⁹), Δ̃(q)) = 0`. -/
theorem modEq19_swap (h : ModEq19Prop) :
    ∑ j ∈ range 21, ∑ i ∈ range 21,
      (eCoef i j : ZMod 5) • (deltaT19 ^ i * deltaT ^ j) = 0 := by
  rw [Finset.sum_comm]
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  rw [eCoef_symm a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb), mul_comm]

end ConjRes.BoylanSwati.Bridge
