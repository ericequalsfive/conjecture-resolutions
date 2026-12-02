import ConjRes.BoylanSwati.Modular.KernelCore
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Kronecker substitution for integer power series (soundness of `KernelCore`)

For `f ∈ ℤ⟦q⟧`, `enc N b f = Σ_{i<N} coeff i f · b^i` encodes the first `N` coefficients of `f`
as one integer.

* `enc_mul`: `enc N b (f g) ≡ enc N b f · enc N b g (mod b^N)`; `enc` is additive and
  `ℤ`-linear, so `enc N b` is a ring homomorphism modulo `b^N`.
* `Bdd N f A`: `|coeff i f| ≤ A` for `i < N`, with the product rule `Bdd.mul`
  (`|coeff i (f g)| ≤ N A C`).
* `coeff_eq_dig`: if `enc N β f ≡ X (mod β^N)` with `β = 2^B` (`B = KCore.B`) and all
  `2 |coeff i f| < β` (`i < N`), then `coeff i f = KCore.dig N X i`.
* `stepE_modEq`, `etaEncK_modEq`, `mulM_modEq`, `powM_modEq`: the `Nat` computations of
  `KernelCore` are the corresponding operations modulo `β^N`.
-/

namespace ConjRes.BoylanSwati.Modular.Kron

open PowerSeries Finset

/-! ### The encoding -/

/-- The first `N` coefficients of `f`, evaluated at `b`. -/
noncomputable def enc (N : ℕ) (b : ℤ) (f : PowerSeries ℤ) : ℤ := ∑ i ∈ range N, coeff i f * b ^ i

theorem enc_eq_eval (N : ℕ) (b : ℤ) (f : PowerSeries ℤ) : enc N b f = (trunc N f).eval b := by
  rw [Polynomial.eval, eval₂_trunc_eq_sum_range]
  rfl

theorem eval_trunc_modEq (P : Polynomial ℤ) (N : ℕ) (b : ℤ) :
    (trunc N (P : PowerSeries ℤ)).eval b ≡ P.eval b [ZMOD b ^ N] := by
  have hD : P.natDegree < max N (P.natDegree + 1) := by omega
  have hND : N ≤ max N (P.natDegree + 1) := le_max_left _ _
  rw [Polynomial.eval_eq_sum_range' hD, ← enc_eq_eval, enc]
  simp only [Polynomial.coeff_coe]
  rw [← Finset.sum_range_add_sum_Ico _ hND]
  refine Int.modEq_iff_dvd.mpr ?_
  rw [add_sub_cancel_left]
  refine Finset.dvd_sum fun i hi => ?_
  exact Dvd.dvd.mul_left (pow_dvd_pow b (Finset.mem_Ico.mp hi).1) _

theorem enc_mul (N : ℕ) (b : ℤ) (f g : PowerSeries ℤ) :
    enc N b (f * g) ≡ enc N b f * enc N b g [ZMOD b ^ N] := by
  rw [enc_eq_eval, enc_eq_eval, enc_eq_eval, ← trunc_trunc_mul_trunc, ← Polynomial.coe_mul,
    ← Polynomial.eval_mul]
  exact eval_trunc_modEq _ N b

theorem enc_add (N : ℕ) (b : ℤ) (f g : PowerSeries ℤ) :
    enc N b (f + g) = enc N b f + enc N b g := by
  simp only [enc, map_add, add_mul, sum_add_distrib]

theorem enc_sub (N : ℕ) (b : ℤ) (f g : PowerSeries ℤ) :
    enc N b (f - g) = enc N b f - enc N b g := by
  simp only [enc, map_sub, sub_mul, sum_sub_distrib]

theorem enc_C_mul (N : ℕ) (b c : ℤ) (f : PowerSeries ℤ) :
    enc N b (C c * f) = c * enc N b f := by
  simp only [enc, coeff_C_mul, mul_sum, mul_assoc]

theorem enc_sum {ι : Type*} (s : Finset ι) (N : ℕ) (b : ℤ) (f : ι → PowerSeries ℤ) :
    enc N b (∑ i ∈ s, f i) = ∑ i ∈ s, enc N b (f i) := by
  simp only [enc, map_sum, sum_mul]
  exact Finset.sum_comm

theorem enc_congr {N : ℕ} {b : ℤ} {f g : PowerSeries ℤ} (h : ∀ i < N, coeff i f = coeff i g) :
    enc N b f = enc N b g :=
  Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]

theorem enc_one {N : ℕ} (hN : 0 < N) (b : ℤ) : enc N b 1 = 1 := by
  simp only [enc, coeff_one, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' (range N) 0 (fun i => b ^ i)]
  simp [hN]

theorem enc_X_pow (N : ℕ) (b : ℤ) (k : ℕ) : enc N b (X ^ k) ≡ b ^ k [ZMOD b ^ N] := by
  simp only [enc, coeff_X_pow, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' (range N) k (fun i => b ^ i)]
  split_ifs with hk
  · rfl
  · refine Int.modEq_iff_dvd.mpr ?_
    rw [sub_zero]
    exact pow_dvd_pow b (by simpa using hk)

theorem enc_pow (N : ℕ) (b : ℤ) (f : PowerSeries ℤ) :
    ∀ k : ℕ, enc N b (f ^ k) ≡ enc N b f ^ k [ZMOD b ^ N]
  | 0 => by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [Int.modEq_one]
    · rw [pow_zero, pow_zero, enc_one hN]
  | k + 1 => by
    rw [pow_succ, pow_succ]
    exact (enc_mul N b _ _).trans ((enc_pow N b f k).mul_right _)

theorem enc_prod_range (N : ℕ) (b : ℤ) (f : ℕ → PowerSeries ℤ) :
    ∀ K : ℕ, enc N b (∏ i ∈ range K, f i) ≡ ∏ i ∈ range K, enc N b (f i) [ZMOD b ^ N]
  | 0 => by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [Int.modEq_one]
    · rw [prod_range_zero, prod_range_zero, enc_one hN]
  | K + 1 => by
    rw [prod_range_succ, prod_range_succ]
    exact (enc_mul N b _ _).trans ((enc_prod_range N b f K).mul_right _)

/-! ### Coefficient bounds -/

/-- `|coeff i f| ≤ A` for all `i < N`. -/
def Bdd (N : ℕ) (f : PowerSeries ℤ) (A : ℤ) : Prop := ∀ i < N, |coeff i f| ≤ A

theorem Bdd.mono {N : ℕ} {f : PowerSeries ℤ} {A A' : ℤ} (h : Bdd N f A) (hA : A ≤ A') :
    Bdd N f A' :=
  fun i hi => (h i hi).trans hA

theorem Bdd.nonneg {N : ℕ} {f : PowerSeries ℤ} {A : ℤ} (h : Bdd N f A) (hN : 0 < N) : 0 ≤ A :=
  (abs_nonneg _).trans (h 0 hN)

theorem Bdd.mul {N : ℕ} {f g : PowerSeries ℤ} {A C : ℤ} (hf : Bdd N f A) (hg : Bdd N g C) :
    Bdd N (f * g) (N * (A * C)) := by
  intro i hi
  have hA : 0 ≤ A := hf.nonneg (by omega)
  have hC : 0 ≤ C := hg.nonneg (by omega)
  rw [coeff_mul]
  calc |∑ p ∈ antidiagonal i, coeff p.1 f * coeff p.2 g|
      ≤ ∑ p ∈ antidiagonal i, |coeff p.1 f * coeff p.2 g| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ antidiagonal i, A * C := by
        refine Finset.sum_le_sum fun p hp => ?_
        rw [mem_antidiagonal] at hp
        rw [abs_mul]
        exact mul_le_mul (hf _ (by omega)) (hg _ (by omega)) (abs_nonneg _) hA
    _ = ((i + 1 : ℕ) : ℤ) * (A * C) := by
        rw [sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
    _ ≤ N * (A * C) := by
        gcongr
        exact_mod_cast hi

theorem Bdd.one (N : ℕ) : Bdd N 1 1 := by
  intro i _
  rw [coeff_one]
  split_ifs <;> simp

theorem Bdd.X (N : ℕ) : Bdd N X 1 := by
  intro i _
  rw [coeff_X]
  split_ifs <;> simp

theorem Bdd.pow {N : ℕ} {f : PowerSeries ℤ} {A : ℤ} (hf : Bdd N f A) :
    ∀ k : ℕ, Bdd N (f ^ k) ((N : ℤ) ^ k * A ^ k)
  | 0 => by simpa using Bdd.one N
  | k + 1 => by
    rw [pow_succ]
    refine ((Bdd.pow hf k).mul hf).mono (le_of_eq ?_)
    ring

theorem Bdd.add {N : ℕ} {f g : PowerSeries ℤ} {A C : ℤ} (hf : Bdd N f A) (hg : Bdd N g C) :
    Bdd N (f + g) (A + C) := by
  intro i hi
  rw [map_add]
  exact (abs_add_le _ _).trans (add_le_add (hf i hi) (hg i hi))

theorem Bdd.C_mul {N : ℕ} {f : PowerSeries ℤ} {A : ℤ} (hf : Bdd N f A) (c : ℤ) :
    Bdd N (C c * f) (|c| * A) := by
  intro i hi
  rw [coeff_C_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hf i hi) (abs_nonneg c)

theorem Bdd.sum {ι : Type*} (s : Finset ι) {N : ℕ} {f : ι → PowerSeries ℤ} {A : ι → ℤ}
    (hf : ∀ j ∈ s, Bdd N (f j) (A j)) : Bdd N (∑ j ∈ s, f j) (∑ j ∈ s, A j) := by
  intro i hi
  rw [map_sum]
  exact (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => hf j hj i hi)

/-! ### Digits -/

theorem digit_sum (β : ℕ) (hβ : 0 < β) : ∀ (N : ℕ) (d : ℕ → ℕ), (∀ j < N, d j < β) →
    ∀ i < N, (∑ j ∈ range N, d j * β ^ j) / β ^ i % β = d i := by
  intro N
  induction N with
  | zero => intro d _ i hi; omega
  | succ N ih =>
    intro d hd i hi
    have hsum : ∑ j ∈ range (N + 1), d j * β ^ j =
        d 0 + β * ∑ j ∈ range N, d (j + 1) * β ^ j := by
      rw [sum_range_succ', mul_sum, add_comm]
      simp only [pow_zero, mul_one, pow_succ]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hsum]
    have hd0 : d 0 < β := hd 0 (by omega)
    rcases i with _ | i
    · rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd0]
    · rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hβ,
        Nat.div_eq_of_lt hd0, zero_add]
      exact ih (fun j => d (j + 1)) (fun j hj => hd (j + 1) (by omega)) i (by omega)

theorem sum_digits_lt (β : ℕ) : ∀ (N : ℕ) (d : ℕ → ℕ), (∀ j < N, d j < β) →
    ∑ j ∈ range N, d j * β ^ j < β ^ N := by
  intro N
  induction N with
  | zero => intro d _; simp
  | succ N ih =>
    intro d hd
    rw [sum_range_succ, pow_succ]
    have h1 := ih d (fun j hj => hd j (by omega))
    have h2 : d N + 1 ≤ β := hd N (by omega)
    calc ∑ j ∈ range N, d j * β ^ j + d N * β ^ N < β ^ N + d N * β ^ N := by omega
      _ = (d N + 1) * β ^ N := by ring
      _ ≤ β * β ^ N := Nat.mul_le_mul_right _ h2
      _ = β ^ N * β := by ring

/-- Digit extraction for a general even base `β = 2h`. -/
theorem coeff_eq_digit (β h N : ℕ) (hβh : β = 2 * h) {f : PowerSeries ℤ} {X : ℕ}
    (hX : enc N (β : ℤ) f ≡ X [ZMOD (β : ℤ) ^ N])
    (hb : ∀ i < N, 2 * |coeff i f| < β) {i : ℕ} (hi : i < N) :
    coeff i f = (((X + h * ∑ j ∈ range N, β ^ j) % β ^ N / β ^ i % β : ℕ) : ℤ) - h := by
  have hβpos : 0 < β := by
    have := hb 0 (by omega)
    have : (0 : ℤ) < β := lt_of_le_of_lt (by positivity) this
    exact_mod_cast this
  -- the shifted coefficients are digits
  have hrange : ∀ j < N, 0 ≤ coeff j f + h ∧ coeff j f + h < β := by
    intro j hj
    have h1 := hb j hj
    rw [hβh] at h1
    push_cast at h1
    have h2 : |coeff j f| < (h : ℤ) := by linarith
    rw [abs_lt] at h2
    constructor
    · linarith
    · rw [hβh]; push_cast; linarith
  let d : ℕ → ℕ := fun j => (coeff j f + h).toNat
  have hdZ : ∀ j < N, (d j : ℤ) = coeff j f + h := fun j hj =>
    Int.toNat_of_nonneg (hrange j hj).1
  have hdlt : ∀ j < N, d j < β := by
    intro j hj
    have := hdZ j hj
    have := (hrange j hj).2
    omega
  have hSlt : ∑ j ∈ range N, d j * β ^ j < β ^ N := sum_digits_lt β N d hdlt
  have hSZ : ((∑ j ∈ range N, d j * β ^ j : ℕ) : ℤ) =
      enc N (β : ℤ) f + ((h * ∑ j ∈ range N, β ^ j : ℕ) : ℤ) := by
    rw [enc]
    push_cast
    rw [mul_sum, ← sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hdZ j (Finset.mem_range.mp hj)]
    ring
  -- `(X + H) mod β^N = S`
  have hmod : (X + h * ∑ j ∈ range N, β ^ j) % β ^ N = ∑ j ∈ range N, d j * β ^ j := by
    have hc : ((X + h * ∑ j ∈ range N, β ^ j : ℕ) : ℤ) ≡ ((∑ j ∈ range N, d j * β ^ j : ℕ) : ℤ)
        [ZMOD ((β ^ N : ℕ) : ℤ)] := by
      rw [hSZ]
      push_cast
      exact hX.symm.add_right _
    have h1 : ((X + h * ∑ j ∈ range N, β ^ j : ℕ) : ℤ) % ((β ^ N : ℕ) : ℤ) =
        ((∑ j ∈ range N, d j * β ^ j : ℕ) : ℤ) := by
      rw [hc]
      exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hSlt)
    exact_mod_cast h1
  rw [hmod, digit_sum β hβpos N d hdlt i hi, hdZ i hi]
  ring

theorem B_pos : 0 < KCore.B := by norm_num [KCore.B]

theorem H_eq (N : ℕ) :
    KCore.H N = 2 ^ (KCore.B - 1) * ∑ j ∈ range N, (2 ^ KCore.B) ^ j := by
  have h2 : 2 ≤ 2 ^ KCore.B :=
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ KCore.B := Nat.pow_le_pow_right (by norm_num) B_pos
  rw [KCore.H, KCore.modN, Nat.geomSum_eq h2 N, pow_mul]

theorem two_pow_B : (2 : ℕ) ^ KCore.B = 2 * 2 ^ (KCore.B - 1) := by
  rw [← pow_succ', Nat.sub_add_cancel B_pos]

/-- **Digit extraction.** If `enc N β f ≡ X (mod β^N)` with `β = 2^B` and all first `N`
coefficients satisfy `2 |c| < β`, they are the balanced digits of `X`. -/
theorem coeff_eq_dig {N : ℕ} {f : PowerSeries ℤ} {X : ℕ}
    (hX : enc N ((2 : ℤ) ^ KCore.B) f ≡ X [ZMOD ((2 : ℤ) ^ KCore.B) ^ N])
    (hb : ∀ i < N, 2 * |coeff i f| < (2 : ℤ) ^ KCore.B) {i : ℕ} (hi : i < N) :
    coeff i f = KCore.dig N X i := by
  have hβ : ((2 : ℤ) ^ KCore.B) = ((2 ^ KCore.B : ℕ) : ℤ) := by push_cast; rfl
  rw [hβ] at hX hb
  rw [coeff_eq_digit (2 ^ KCore.B) (2 ^ (KCore.B - 1)) N two_pow_B hX hb hi, KCore.dig, H_eq,
    KCore.modN, pow_mul, pow_mul]

/-! ### The `Nat` computations of `KernelCore` -/

theorem modN_eq (N : ℕ) : ((KCore.modN N : ℕ) : ℤ) = ((2 : ℤ) ^ KCore.B) ^ N := by
  rw [KCore.modN, pow_mul]
  push_cast
  rfl

theorem modN_pos (N : ℕ) : 0 < KCore.modN N := by
  rw [KCore.modN]
  positivity

theorem mod_modEq (x : ℕ) (N : ℕ) :
    ((x % KCore.modN N : ℕ) : ℤ) ≡ x [ZMOD ((2 : ℤ) ^ KCore.B) ^ N] := by
  rw [← modN_eq]
  push_cast
  exact Int.mod_modEq _ _

theorem mulM_modEq (N x y : ℕ) :
    ((KCore.mulM N x y : ℕ) : ℤ) ≡ (x : ℤ) * y [ZMOD ((2 : ℤ) ^ KCore.B) ^ N] := by
  rw [KCore.mulM]
  exact_mod_cast mod_modEq (x * y) N

theorem powM_modEq (N x : ℕ) :
    ∀ m : ℕ, ((KCore.powM N x m : ℕ) : ℤ) ≡ (x : ℤ) ^ m [ZMOD ((2 : ℤ) ^ KCore.B) ^ N]
  | 0 => by simp [KCore.powM]
  | m + 1 => by
    rw [KCore.powM, pow_succ]
    exact (mulM_modEq N _ _).trans ((powM_modEq N x m).mul_right _)

theorem stepE_modEq (N y k : ℕ) :
    ((KCore.stepE N y k : ℕ) : ℤ) ≡ (y : ℤ) * (1 - ((2 : ℤ) ^ KCore.B) ^ k)
      [ZMOD ((2 : ℤ) ^ KCore.B) ^ N] := by
  have hlt : y * 2 ^ (KCore.B * k) % KCore.modN N < KCore.modN N :=
    Nat.mod_lt _ (modN_pos N)
  rw [KCore.stepE]
  refine (mod_modEq _ N).trans ?_
  push_cast [Nat.cast_sub hlt.le]
  rw [← modN_eq]
  have h1 : ((y * 2 ^ (KCore.B * k) % KCore.modN N : ℕ) : ℤ) ≡ (y : ℤ) * 2 ^ (KCore.B * k)
      [ZMOD (KCore.modN N : ℤ)] := by
    push_cast
    exact Int.mod_modEq _ _
  have h2 : ((KCore.modN N : ℕ) : ℤ) ≡ 0 [ZMOD (KCore.modN N : ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr dvd_rfl
  push_cast at h1
  calc (y : ℤ) + ((KCore.modN N : ℤ) - (y * 2 ^ (KCore.B * k) % KCore.modN N : ℤ))
      ≡ (y : ℤ) + (0 - (y : ℤ) * 2 ^ (KCore.B * k)) [ZMOD (KCore.modN N : ℤ)] :=
        Int.ModEq.add_left _ (h2.sub h1)
    _ = (y : ℤ) * (1 - ((2 : ℤ) ^ KCore.B) ^ k) := by rw [← pow_mul]; ring

theorem etaEncK_modEq (N : ℕ) :
    ∀ K : ℕ, ((KCore.etaEncK N K : ℕ) : ℤ) ≡ ∏ i ∈ range K, (1 - ((2 : ℤ) ^ KCore.B) ^ (i + 1))
      [ZMOD ((2 : ℤ) ^ KCore.B) ^ N]
  | 0 => by simp [KCore.etaEncK]
  | K + 1 => by
    have h : KCore.etaEncK N (K + 1) = KCore.stepE N (KCore.etaEncK N K) (K + 1) := by
      simp only [KCore.etaEncK, List.range_succ, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
    rw [h, prod_range_succ]
    exact (stepE_modEq N _ _).trans ((etaEncK_modEq N K).mul_right _)

end ConjRes.BoylanSwati.Modular.Kron
