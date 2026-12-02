import ConjRes.BoylanSwati.Modular.Kronecker
import ConjRes.BoylanSwati.Modular.Interface
import Mathlib.Algebra.BigOperators.ModEq

/-!
# The integer `q`-series behind `EsymmIdentity` and their first coefficients

Integer power series (`deltaZ = q ∏ (1 - qⁿ)²⁴`, `E4Z = 1 + 240 Σ σ₃(n) qⁿ`, from
`ConjRes.ModularBridge`):

* `TZ m`: the `q`-expansion of `T₁₉(Δ^m)` (for `m ≥ 1`), coefficientwise
  `c(19 n) + 19^(12m-1) c(n/19) [19 ∣ n]` where `Δ^m = Σ c(n) qⁿ`;
* `BZ r = Σ_{a ≤ r} c_{r,a} E4Z^{3(r-a)} deltaZ^a`, the `q`-expansion of the right-hand side of
  `EsymmIdentity`;
* `FZ r = r BZ r - (-1)^(r+1) Σ_{a<r} (-1)^a BZ a · 19 TZ (r - a)`, the `q`-expansion of the
  difference of the two sides of Newton's identity.

Main results:

* `coeff_deltaZ_pow`: the coefficients of `deltaZ ^ m` (`m ≤ 20`) below `q^381` are the digits
  computed by the kernel (Kronecker substitution, `KernelCore`);
* `coeff_TZ`, `coeff_BZ`: the first 21 coefficients of `TZ m` and `BZ r` are the table entries
  `KCore.tz m j`, `KCore.bz r i` (checked by `KCore.checkTZ_eq`, `KCore.checkBZ_eq`);
* `newtonTable` (kernel check on the tables) and `coeff_FZ`: `coeff n (FZ r) = 0` for
  `n ≤ r ≤ 20`, `r ≥ 1`.
-/

namespace ConjRes.BoylanSwati.Modular

open PowerSeries Finset ConjRes.ModularBridge ConjRes.BoylanSwati Kron

theorem list_sum_range {M : Type*} [AddCommMonoid M] (n : ℕ) (g : ℕ → M) :
    ((List.range n).map g).sum = ∑ i ∈ range n, g i := by
  rw [Finset.sum_eq_multiset_sum, Finset.range_val, Multiset.range, Multiset.map_coe,
    Multiset.sum_coe]

/-! ### `Δ^m` modulo `q^N` -/

theorem bdd_etaProd (N : ℕ) : Bdd N (etaProd ℤ 1) 1 := by
  intro i _
  rw [etaProd_one_eq_pentagonalSeries, pentagonalSeries, coeff_mk]
  split_ifs with h
  · rcases Int.units_eq_one_or (Int.negOnePow h.choose) with h1 | h1 <;> simp [h1]
  · simp

theorem bdd_deltaZ (N : ℕ) : Bdd N deltaZ ((N : ℤ) ^ 25) := by
  have := (Bdd.X N).mul ((bdd_etaProd N).pow 24)
  refine this.mono (le_of_eq ?_)
  ring

theorem enc_etaProd (N : ℕ) (hN : 0 < N) :
    enc N ((2 : ℤ) ^ KCore.B) (etaProd ℤ 1) ≡ (KCore.etaEncK N N : ℤ)
      [ZMOD ((2 : ℤ) ^ KCore.B) ^ N] := by
  have h1 : enc N ((2 : ℤ) ^ KCore.B) (etaProd ℤ 1) =
      enc N ((2 : ℤ) ^ KCore.B) (∏ i ∈ range N, (1 - X ^ (1 * (i + 1)))) :=
    enc_congr fun i hi => coeff_etaProd_eq 1 le_rfl i N hi.le
  rw [h1]
  refine (enc_prod_range N _ _ N).trans ?_
  refine Int.ModEq.trans ?_ (etaEncK_modEq N N).symm
  refine Int.ModEq.prod fun i _ => ?_
  rw [enc_sub, enc_one hN, one_mul]
  exact Int.ModEq.sub_left _ (enc_X_pow N _ (i + 1))

theorem enc_deltaZ (N : ℕ) (hN : 0 < N) :
    enc N ((2 : ℤ) ^ KCore.B) deltaZ ≡ (KCore.deltaEnc N : ℤ) [ZMOD ((2 : ℤ) ^ KCore.B) ^ N] := by
  have hX : enc N ((2 : ℤ) ^ KCore.B) X ≡ (2 : ℤ) ^ KCore.B [ZMOD ((2 : ℤ) ^ KCore.B) ^ N] := by
    simpa using enc_X_pow N ((2 : ℤ) ^ KCore.B) 1
  have hE := (enc_pow N ((2 : ℤ) ^ KCore.B) (etaProd ℤ 1) 24).trans ((enc_etaProd N hN).pow 24)
  have h := (enc_mul N ((2 : ℤ) ^ KCore.B) X (etaProd ℤ 1 ^ 24)).trans (hX.mul hE)
  unfold deltaZ
  refine h.trans ?_
  rw [KCore.deltaEnc]
  refine ((mulM_modEq N _ _).trans ?_).symm
  push_cast
  exact Int.ModEq.mul_left _ (powM_modEq N _ 24)

theorem enc_deltaZ_pow (N : ℕ) (hN : 0 < N) (m : ℕ) :
    enc N ((2 : ℤ) ^ KCore.B) (deltaZ ^ m) ≡ (KCore.powM N (KCore.deltaEnc N) m : ℤ)
      [ZMOD ((2 : ℤ) ^ KCore.B) ^ N] :=
  (enc_pow N _ _ m).trans (((enc_deltaZ N hN).pow m).trans (powM_modEq N _ m).symm)

theorem bound_big : (2 : ℤ) * (381 : ℤ) ^ 520 < (2 : ℤ) ^ KCore.B := by
  have h : (2 * 381 ^ 520 : ℕ) < 2 ^ KCore.B := by decide +kernel
  exact_mod_cast h

/-- The coefficients of `Δ^m` (`m ≤ 20`) below `q^381`, by Kronecker substitution. -/
theorem coeff_deltaZ_pow {m : ℕ} (hm : m ≤ 20) {i : ℕ} (hi : i < 381) :
    coeff i (deltaZ ^ m) = KCore.dig 381 (KCore.powM 381 (KCore.deltaEnc 381) m) i := by
  refine coeff_eq_dig (enc_deltaZ_pow 381 (by norm_num) m) (fun j hj => ?_) hi
  have hb := ((bdd_deltaZ 381).pow m) j hj
  simp only [Nat.cast_ofNat] at hb
  have h1 : (381 : ℤ) ^ m * ((381 : ℤ) ^ 25) ^ m ≤ (381 : ℤ) ^ 520 := by
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have := bound_big
  linarith

/-! ### `T₁₉(Δ^m)` -/

/-- The `q`-expansion of `T₁₉(Δ^m)` (for `m ≥ 1`), as an integer power series. -/
noncomputable def TZ (m : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => coeff (19 * n) (deltaZ ^ m) +
    19 ^ (12 * m - 1) * if 19 ∣ n then coeff (n / 19) (deltaZ ^ m) else 0

theorem coeff_TZ {m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ 20) {j : ℕ} (hj : j ≤ 20) :
    coeff j (TZ m) = KCore.tz m j := by
  have hc := KCore.checkTZ_eq
  simp only [KCore.checkTZ, List.all_eq_true, List.mem_range, beq_iff_eq] at hc
  have h := hc (m - 1) (by omega) j (by omega)
  rw [show m - 1 + 1 = m by omega] at h
  rw [← h, TZ, coeff_mk, KCore.tzVal, coeff_deltaZ_pow hm (by omega)]
  by_cases hd : 19 ∣ j
  · have hd' : j % 19 = 0 := Nat.mod_eq_zero_of_dvd hd
    have hd'' : ¬ (j % 19 = 0) → False := fun h => h hd'
    simp only [hd, hd', ↓reduceIte]
    rw [coeff_deltaZ_pow hm (by omega)]
    push_cast
    ring
  · have hd' : ¬ j % 19 = 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
    simp only [hd, hd', ↓reduceIte]
    simp

/-! ### `E₄` and `BZ r = Σ_a c_{r,a} E₄^{3(r-a)} Δ^a` -/

theorem sigma_three_eq : ∀ n < 21, ArithmeticFunction.sigma 3 n = KCore.sig3 n := by
  decide +kernel

theorem coeff_E4Z_eq {n : ℕ} (hn : n < 21) : coeff n E4Z = (KCore.e4c n : ℤ) := by
  rw [coeff_E4Z, KCore.e4c]
  split_ifs
  · simp
  · rw [sigma_three_eq n hn]
    push_cast
    rfl

theorem enc_E4Z : enc 21 ((2 : ℤ) ^ KCore.B) E4Z = (KCore.e4Enc 21 : ℤ) := by
  rw [enc, KCore.e4Enc, list_sum_range]
  push_cast
  refine sum_congr rfl fun n hn => ?_
  rw [coeff_E4Z_eq (mem_range.1 hn), pow_mul]

theorem bdd_E4Z : Bdd 21 E4Z 2207520 := by
  intro i hi
  rw [coeff_E4Z_eq hi, abs_of_nonneg (by positivity)]
  exact_mod_cast KCore.e4c_le i hi

theorem cK_eq (r a : ℕ) : KCore.cK r a = cCoef r a := rfl

/-- `Σ_{a ≤ r} c_{r,a} E₄^{3(r-a)} Δ^a` as an integer power series. -/
noncomputable def BZ (r : ℕ) : PowerSeries ℤ :=
  ∑ a ∈ range (r + 1), C (cCoef r a) * (E4Z ^ (3 * (r - a)) * deltaZ ^ a)

theorem enc_BZ (r : ℕ) :
    enc 21 ((2 : ℤ) ^ KCore.B) (BZ r) ≡ (KCore.KB r : ℤ) [ZMOD ((2 : ℤ) ^ KCore.B) ^ 21] := by
  have hKB : (KCore.KB r : ℤ) = KCore.KBi r :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast (modN_pos 21).ne'))
  rw [hKB, KCore.KBi, modN_eq]
  refine Int.ModEq.trans ?_ (Int.mod_modEq _ _).symm
  rw [list_sum_range, BZ, enc_sum]
  refine Int.ModEq.sum fun a _ => ?_
  rw [enc_C_mul, cK_eq]
  refine Int.ModEq.mul_left _ ?_
  refine (enc_mul 21 _ _ _).trans ?_
  refine Int.ModEq.trans ?_ (mulM_modEq 21 _ _).symm
  refine Int.ModEq.mul ?_ (enc_deltaZ_pow 21 (by norm_num) a)
  refine (enc_pow 21 _ _ _).trans ?_
  rw [enc_E4Z]
  exact (powM_modEq 21 _ _).symm

/-- An explicit bound for the coefficients of `BZ r` below `q^21`. -/
def bndB (r : ℕ) : ℤ :=
  ∑ a ∈ range (r + 1), |cCoef r a| *
    (21 * ((21 ^ (3 * (r - a)) * 2207520 ^ (3 * (r - a))) * (21 ^ a * (21 ^ 25) ^ a)))

theorem bdd_BZ (r : ℕ) : Bdd 21 (BZ r) (bndB r) := by
  unfold BZ bndB
  refine Bdd.sum _ fun a _ => ?_
  have := ((bdd_E4Z.pow (3 * (r - a))).mul ((bdd_deltaZ 21).pow a)).C_mul (cCoef r a)
  refine this.mono (le_of_eq ?_)
  push_cast
  ring

theorem bndB_lt : ∀ r < 21, 2 * bndB r < 2 ^ KCore.B := by
  decide +kernel

theorem coeff_BZ {r : ℕ} (hr : r ≤ 20) {i : ℕ} (hi : i < 21) : coeff i (BZ r) = KCore.bz r i := by
  have hb : ∀ j < 21, 2 * |coeff j (BZ r)| < (2 : ℤ) ^ KCore.B := fun j hj => by
    have h1 := bdd_BZ r j hj
    have h2 := bndB_lt r (by omega)
    linarith
  rw [coeff_eq_dig (enc_BZ r) hb hi]
  have hc := KCore.checkBZ_eq
  simp only [KCore.checkBZ, List.all_eq_true, List.mem_range, beq_iff_eq] at hc
  exact hc r (by omega) i hi

/-! ### Newton's identity on the `q`-expansions -/

/-- `r BZ r - (-1)^(r+1) Σ_{a<r} (-1)^a BZ a · 19 TZ (r - a)`. -/
noncomputable def FZ (r : ℕ) : PowerSeries ℤ :=
  C (r : ℤ) * BZ r -
    C ((-1) ^ (r + 1)) * ∑ a ∈ range r, C ((-1) ^ a) * (BZ a * (C 19 * TZ (r - a)))

/-- Newton's identities on the tables (kernel check). -/
theorem newtonTable : ∀ r : ℕ, r < 21 → 1 ≤ r → ∀ n : ℕ, n < r + 1 →
    (r : ℤ) * KCore.bz r n - (-1) ^ (r + 1) * ∑ a ∈ range r, (-1) ^ a *
      ∑ p ∈ antidiagonal n, KCore.bz a p.1 * (19 * KCore.tz (r - a) p.2) = 0 := by
  decide +kernel

theorem coeff_FZ {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ 20) {n : ℕ} (hn : n ≤ r) :
    coeff n (FZ r) = 0 := by
  rw [← newtonTable r (by omega) hr1 n (by omega), FZ, map_sub, coeff_C_mul, coeff_C_mul, map_sum,
    coeff_BZ hr (by omega)]
  congr 2
  refine sum_congr rfl fun a ha => ?_
  have ha' := mem_range.1 ha
  rw [coeff_C_mul, coeff_mul]
  congr 1
  refine sum_congr rfl fun p hp => ?_
  rw [mem_antidiagonal] at hp
  rw [coeff_C_mul, coeff_BZ (by omega) (by omega), coeff_TZ (by omega) (by omega) (by omega)]

end ConjRes.BoylanSwati.Modular
