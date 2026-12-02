import ConjRes.BoylanSwati.ModEq
import ConjRes.BoylanSwati.Core.Model
import Mathlib.Data.Nat.Choose.Lucas

/-!
# The polynomial `H(u,V)` at the supersingular point `X = ∞`

Write `X = u⁻³`, `Y = X(1 + uV)`. With `E(X,Y) = Σ e_{ij} X^i Y^j` (`modEq19`),
`H(u,V) := u⁴⁰ E(u⁻³, u⁻³(1+uV))` is a polynomial in `u` and `V`. We define `Hpoly ∈ 𝔽₅[u][V]`
from the table `Mdl.hTab` and *prove* (kernel check of all `21 × 81` coefficients) the identity

  `K = u²⁰ · H`,  `K(u,V) := Σ_{i,j} e_{ij} u^{3(20-i-j)} (1 + uV)^j = u⁶⁰ E(u⁻³, u⁻³(1+uV))`

in `𝔽₅[u][V]` (`Kpoly_eq`). Consequences:

* `modEq19_monic`, `Hpoly_monic`, natural degrees `20`;
* `key_eval`: in any commutative ring `B` with a ring hom `𝔽₅ → B` and `u ν = 1`:
  `E(ν³, ν³(1 + u v)) = ν⁴⁰ H(u, v)`.
-/

namespace ConjRes.BoylanSwati.Core

open Polynomial

/-- `𝔽₅[X]` (also used as `𝔽₅[u]`). -/
abbrev Rp := Polynomial (ZMod 5)


/-! ### Small coefficient lemmas -/

theorem coeff_sum_C_mul_X_pow {R : Type*} [Semiring R] (n : ℕ) (f : ℕ → R) (b : ℕ) :
    (∑ j ∈ Finset.range n, C (f j) * X ^ j).coeff b = if b < n then f b else 0 := by
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

theorem coeff_one_add_C_mul_X_pow {R : Type*} [CommRing R] (a : R) (j b : ℕ) :
    ((1 + C a * X) ^ j).coeff b = (j.choose b : R) * a ^ b := by
  rw [add_comm, add_pow, finsetSum_coeff]
  have : ∀ m ∈ Finset.range (j + 1),
      ((C a * X) ^ m * 1 ^ (j - m) * (j.choose m : R[X])).coeff b =
        if b = m then (j.choose m : R) * a ^ m else 0 := by
    intro m _
    rw [one_pow, mul_one, coeff_mul_natCast, mul_pow, ← C_pow, coeff_C_mul_X_pow]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Finset.mem_range, not_lt] at h
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]

/-! ### Binomial coefficients mod 5 (the model's `lucas`) -/

theorem binom_eq_choose : ∀ n k : ℕ, Mdl.binom n k = n.choose k
  | _, 0 => by simp [Mdl.binom]
  | 0, _ + 1 => by simp [Mdl.binom]
  | n + 1, k + 1 => by
    rw [Mdl.binom, binom_eq_choose n k, binom_eq_choose n (k + 1), Nat.choose_succ_succ]

theorem lucas_cast (j b : ℕ) : ((Mdl.lucas j b : ℕ) : ZMod 5) = (j.choose b : ZMod 5) := by
  rw [Mdl.lucas, binom_eq_choose, binom_eq_choose, ZMod.natCast_eq_natCast_iff]
  exact (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 5)).symm

/-! ### `E` in normal form -/

/-- The coefficient of `Y^j` in `E`: `Σ_i e_{ij} X^i`. -/
noncomputable def eA (j : ℕ) : Rp := ∑ i ∈ Finset.range 21, C (eCoef i j : ZMod 5) * X ^ i

theorem modEq19_eq : modEq19 = ∑ j ∈ Finset.range 21, C (eA j) * X ^ j := by
  unfold modEq19 eA
  simp only [map_sum, Finset.sum_mul]

theorem eCoef_20 : ∀ i < 21, (eCoef i 20 : ZMod 5) = if i = 0 then 1 else 0 := by decide

theorem eA_20 : eA 20 = 1 := by
  ext n
  rw [eA, coeff_sum_C_mul_X_pow, coeff_one]
  split_ifs with h1 h2 h2
  · subst h2; rfl
  · rw [eCoef_20 n h1, if_neg h2]
  · omega
  · rfl

theorem modEq19_coeff (j : ℕ) : modEq19.coeff j = if j < 21 then eA j else 0 := by
  rw [modEq19_eq, coeff_sum_C_mul_X_pow]

theorem modEq19_natDegree_le : modEq19.natDegree ≤ 20 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [modEq19_coeff, if_neg (by omega)]

theorem modEq19_monic : modEq19.Monic :=
  monic_of_natDegree_le_of_coeff_eq_one 20 modEq19_natDegree_le
    (by rw [modEq19_coeff, if_pos (by omega), eA_20])

theorem modEq19_natDegree : modEq19.natDegree = 20 :=
  natDegree_eq_of_le_of_coeff_ne_zero modEq19_natDegree_le
    (by rw [modEq19_coeff, if_pos (by omega), eA_20]; exact one_ne_zero)

/-! ### `H` -/

/-- The coefficient of `V^b` in `H`: `Σ_n hTab[b][n] u^n`. -/
noncomputable def hB (b : ℕ) : Rp := ∑ n ∈ Finset.range 36, C (Mdl.hc b n : ZMod 5) * X ^ n

/-- `H(u,V) = u⁴⁰ E(u⁻³, u⁻³(1+uV)) ∈ 𝔽₅[u][V]` (monic of degree 20 in `V`). -/
noncomputable def Hpoly : Polynomial Rp := ∑ b ∈ Finset.range 21, C (hB b) * X ^ b

theorem Hpoly_coeff (b : ℕ) : Hpoly.coeff b = if b < 21 then hB b else 0 := by
  rw [Hpoly, coeff_sum_C_mul_X_pow]

theorem Hpoly_coeff_coeff (b n : ℕ) :
    (Hpoly.coeff b).coeff n = if b < 21 ∧ n < 36 then (Mdl.hc b n : ZMod 5) else 0 := by
  rw [Hpoly_coeff]
  by_cases hb : b < 21
  · rw [if_pos hb, hB, coeff_sum_C_mul_X_pow]
    by_cases hn : n < 36
    · rw [if_pos hn, if_pos ⟨hb, hn⟩]
    · rw [if_neg hn, if_neg (fun h => hn h.2)]
  · rw [if_neg hb, coeff_zero, if_neg (fun h => hb h.1)]

theorem hc_20 : ∀ n < 36, (Mdl.hc 20 n : ZMod 5) = if n = 0 then 1 else 0 := by decide

theorem hB_20 : hB 20 = 1 := by
  ext n
  rw [hB, coeff_sum_C_mul_X_pow, coeff_one]
  split_ifs with h1 h2 h2
  · subst h2; rfl
  · rw [hc_20 n h1, if_neg h2]
  · omega
  · rfl

theorem Hpoly_natDegree_le : Hpoly.natDegree ≤ 20 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [Hpoly_coeff, if_neg (by omega)]

theorem Hpoly_monic : Hpoly.Monic :=
  monic_of_natDegree_le_of_coeff_eq_one 20 Hpoly_natDegree_le
    (by rw [Hpoly_coeff, if_pos (by omega), hB_20])

theorem Hpoly_natDegree : Hpoly.natDegree = 20 :=
  natDegree_eq_of_le_of_coeff_ne_zero Hpoly_natDegree_le
    (by rw [Hpoly_coeff, if_pos (by omega), hB_20]; exact one_ne_zero)

/-! ### The identity `K = u²⁰ H` -/

/-- `K(u,V) = Σ_{i,j} e_{ij} u^{3(20-i-j)} (1 + uV)^j`. -/
noncomputable def Kpoly : Polynomial Rp :=
  ∑ j ∈ Finset.range 21, ∑ i ∈ Finset.range 21,
    C (C (eCoef i j : ZMod 5) * X ^ (3 * (20 - i - j))) * (1 + C X * X) ^ j

theorem Kpoly_coeff_coeff (b m : ℕ) :
    (Kpoly.coeff b).coeff m = ∑ j ∈ Finset.range 21, ∑ i ∈ Finset.range 21,
      if 3 * (20 - i - j) + b = m then (eCoef i j : ZMod 5) * (j.choose b : ZMod 5) else 0 := by
  unfold Kpoly
  rw [finsetSum_coeff, finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [finsetSum_coeff, finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_C_mul, coeff_one_add_C_mul_X_pow]
  have : C (eCoef i j : ZMod 5) * X ^ (3 * (20 - i - j)) * ((j.choose b : Rp) * X ^ b) =
      C ((eCoef i j : ZMod 5) * (j.choose b : ZMod 5)) * X ^ (3 * (20 - i - j) + b) := by
    simp only [map_mul, map_natCast, pow_add]; ring
  rw [this, coeff_C_mul_X_pow]
  split_ifs with h1 h2 h2 <;> first | rfl | omega

/-- The coefficient check of `K = u²⁰ H` for one `b` (all `m ≤ 80`). -/
abbrev KchkB (b : ℕ) : Prop := ∀ m < 81,
    (∑ j ∈ Finset.range 21, ∑ i ∈ Finset.range 21,
      if 3 * (20 - i - j) + b = m then eCoef i j * Mdl.lucas j b else 0) % 5 =
      (if 20 ≤ m ∧ m - 20 < 36 then Mdl.hc b (m - 20) else 0)

/-! Kernel checks, one declaration per `b` (keeps the kernel cache, hence memory, small). -/
theorem K_check_0 : KchkB 0 := by decide +kernel
theorem K_check_1 : KchkB 1 := by decide +kernel
theorem K_check_2 : KchkB 2 := by decide +kernel
theorem K_check_3 : KchkB 3 := by decide +kernel
theorem K_check_4 : KchkB 4 := by decide +kernel
theorem K_check_5 : KchkB 5 := by decide +kernel
theorem K_check_6 : KchkB 6 := by decide +kernel
theorem K_check_7 : KchkB 7 := by decide +kernel
theorem K_check_8 : KchkB 8 := by decide +kernel
theorem K_check_9 : KchkB 9 := by decide +kernel
theorem K_check_10 : KchkB 10 := by decide +kernel
theorem K_check_11 : KchkB 11 := by decide +kernel
theorem K_check_12 : KchkB 12 := by decide +kernel
theorem K_check_13 : KchkB 13 := by decide +kernel
theorem K_check_14 : KchkB 14 := by decide +kernel
theorem K_check_15 : KchkB 15 := by decide +kernel
theorem K_check_16 : KchkB 16 := by decide +kernel
theorem K_check_17 : KchkB 17 := by decide +kernel
theorem K_check_18 : KchkB 18 := by decide +kernel
theorem K_check_19 : KchkB 19 := by decide +kernel
theorem K_check_20 : KchkB 20 := by decide +kernel

/-- The kernel check of the coefficients of `K = u²⁰ H` (`b ≤ 20`, `m ≤ 80`). -/
theorem K_check : ∀ b < 21, KchkB b := by
  intro b hb
  interval_cases b
  exacts [K_check_0, K_check_1, K_check_2, K_check_3, K_check_4, K_check_5, K_check_6, K_check_7,
    K_check_8, K_check_9, K_check_10, K_check_11, K_check_12, K_check_13, K_check_14, K_check_15,
    K_check_16, K_check_17, K_check_18, K_check_19, K_check_20]

/-- **`K = u²⁰ · H`** in `𝔽₅[u][V]`. -/
theorem Kpoly_eq : Kpoly = C (X ^ 20) * Hpoly := by
  ext b m
  rw [Kpoly_coeff_coeff, coeff_C_mul, coeff_X_pow_mul', Hpoly_coeff_coeff]
  by_cases hb : b < 21
  · by_cases hm : m < 81
    · have h := congrArg (fun x : ℕ => (x : ZMod 5)) (K_check b hb m hm)
      simp only [ZMod.natCast_mod, Nat.cast_sum, Nat.cast_ite, Nat.cast_mul, lucas_cast,
        Nat.cast_zero] at h
      rw [h]
      by_cases h20 : 20 ≤ m <;> by_cases h36 : m - 20 < 36 <;> simp [h20, h36, hb]
    · have h1 : (∑ j ∈ Finset.range 21, ∑ i ∈ Finset.range 21,
          if 3 * (20 - i - j) + b = m then (eCoef i j : ZMod 5) * (j.choose b : ZMod 5)
          else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ => by
          rw [ite_eq_right_iff]; intro h; omega
      rw [h1]
      have h36 : ¬ (m - 20 < 36) := by omega
      simp [h36]
  · have h1 : (∑ j ∈ Finset.range 21, ∑ i ∈ Finset.range 21,
        if 3 * (20 - i - j) + b = m then (eCoef i j : ZMod 5) * (j.choose b : ZMod 5)
        else 0) = 0 :=
      Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun i _ => by
        rw [Finset.mem_range] at hj
        rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, ite_self]
    rw [h1]
    simp [hb]

/-! ### Evaluation: `E(ν³, ν³(1 + u v)) = ν⁴⁰ H(u, v)` when `u ν = 1` -/

theorem eCoef_vanish : ∀ i < 21, ∀ j < 21, 20 < i + j → eCoef i j = 0 := by decide

section Eval

variable {B : Type*} [CommRing B] (ψ : ZMod 5 →+* B)

/-- `E(x, y)` in `B`. -/
noncomputable def evE (x y : B) : B := eval₂ (eval₂RingHom ψ x) y modEq19

/-- `H(u, v)` in `B`. -/
noncomputable def evH (u v : B) : B := eval₂ (eval₂RingHom ψ u) v Hpoly

theorem evE_eq (x y : B) :
    evE ψ x y = ∑ j ∈ Finset.range 21, ∑ i ∈ Finset.range 21,
      ψ (eCoef i j : ZMod 5) * x ^ i * y ^ j := by
  unfold evE modEq19
  rw [eval₂_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval₂_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [eval₂_mul, eval₂_C, eval₂_X_pow, coe_eval₂RingHom]

theorem evK_eq (u v : B) :
    eval₂ (eval₂RingHom ψ u) v Kpoly = ∑ j ∈ Finset.range 21, ∑ i ∈ Finset.range 21,
      ψ (eCoef i j : ZMod 5) * u ^ (3 * (20 - i - j)) * (1 + u * v) ^ j := by
  unfold Kpoly
  rw [eval₂_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval₂_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [eval₂_mul, eval₂_C, coe_eval₂RingHom, eval₂_X, eval₂_pow, eval₂_add,
    eval₂_one]

theorem key_eval (u ν v : B) (huν : u * ν = 1) :
    evE ψ (ν ^ 3) (ν ^ 3 * (1 + u * v)) = ν ^ 40 * evH ψ u v := by
  have hK : eval₂ (eval₂RingHom ψ u) v Kpoly = u ^ 20 * evH ψ u v := by
    rw [Kpoly_eq, eval₂_mul, eval₂_C, coe_eval₂RingHom, eval₂_X_pow]
    rfl
  have h40 : ν ^ 40 * evH ψ u v = ν ^ 60 * (u ^ 20 * evH ψ u v) := by
    have : ν ^ 60 * u ^ 20 = ν ^ 40 := by
      rw [show ν ^ 60 = ν ^ 40 * ν ^ 20 by ring, mul_assoc, ← mul_pow, mul_comm ν u, huν, one_pow,
        mul_one]
    rw [← mul_assoc, this]
  rw [h40, ← hK, evK_eq, evE_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi hj
  by_cases hij : i + j ≤ 20
  · have hν : ν ^ 60 * u ^ (3 * (20 - i - j)) = ν ^ (3 * i) * ν ^ (3 * j) := by
      have e : 60 = 3 * i + 3 * j + 3 * (20 - i - j) := by omega
      rw [e, pow_add, mul_assoc, ← mul_pow, mul_comm ν u, huν, one_pow, mul_one, pow_add]
    calc ψ (eCoef i j : ZMod 5) * (ν ^ 3) ^ i * (ν ^ 3 * (1 + u * v)) ^ j
        = ψ (eCoef i j : ZMod 5) * (ν ^ (3 * i) * ν ^ (3 * j)) * (1 + u * v) ^ j := by
          rw [mul_pow, ← pow_mul, ← pow_mul]; ring
      _ = ν ^ 60 * (ψ (eCoef i j : ZMod 5) * u ^ (3 * (20 - i - j)) * (1 + u * v) ^ j) := by
          rw [← hν]; ring
  · rw [eCoef_vanish i hi j hj (by omega), Nat.cast_zero, map_zero]
    ring

end Eval

end ConjRes.BoylanSwati.Core
