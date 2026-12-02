import ConjRes.BoylanSwati.Core.ModelCorrect
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas

/-!
# Part (1): the `u`-valuation of `Tr(U^k)` and Table II for `deg Tr(Y^k)`

In `AH = 𝔽₅[u][V]/(H)` (characteristic 5), with `U = 1 + uV`:

* Frobenius: `U^{5^t} = 1 + u^{5^t} V^{5^t}`;
* `frob_cong` (Lemma 3.1, elementary version): `V^{5^t} ≡ V^{25}` (`t ≥ 2` even) or `V^{125}`
  (`t ≥ 3` odd) mod `u¹²`, from `(V²⁵ - V)² ∈ u·AH` and
  `V^{5^{s+2}} - V^{5^s} = (V²⁵ - V)^{5^s} = (V²⁵ - V)·((V²⁵ - V)²)^{(5^s-1)/2}`;
* `lead_caseA`: for `k = j + 5^t m` (`j ∈ {1,2}`, `t ≥ 1`, `5 ∤ m`), `Tr(U^k) ≡ c u^a`
  mod `u^{a+1}`, `c ≠ 0`, `a = 5^t + 1` (`t` odd) or `5^t + 5` (`t` even);
* `lead_caseB`: for `k ≡ 3, 4 (mod 5)`, `Tr(U^k) ≡ Tr(U^{k mod 25}) (mod u²⁵)`, whose leading
  term is at `u⁶`, `u⁹` (`k ≡ 13`) or `u¹²` (`k ≡ 14 mod 25`);
* `pE_degree`: with `degree_pE`, `deg Tr(Y^k) = tableII k` for `k ≥ 1`, `5 ∤ k`.
-/

namespace ConjRes.BoylanSwati.Core

open Polynomial AdjoinRoot

instance AH_nontrivial : Nontrivial AH :=
  AdjoinRoot.nontrivial Hpoly (by
    rw [degree_eq_natDegree Hpoly_monic.ne_zero, Hpoly_natDegree]; decide)

instance AH_charP : CharP AH 5 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 5) AH).injective 5

/-! ### Elementary identities in `AH` -/

theorem UH_pow_five_pow (t : ℕ) : UH ^ (5 ^ t) = 1 + uH ^ (5 ^ t) * vH ^ (5 ^ t) := by
  rw [UH_eq, add_pow_char_pow, one_pow, mul_pow]

theorem one_add_pow_eq (w : AH) (m : ℕ) : ∃ z : AH, (1 + w) ^ m = 1 + (m : AH) * w + w ^ 2 * z := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨(m : AH) + z + w * z, ?_⟩
    rw [pow_succ, hz]
    push_cast
    ring

theorem one_add_pow_eq' (w : AH) (m : ℕ) : ∃ z : AH, (1 + w) ^ m = 1 + w * z := by
  obtain ⟨z, hz⟩ := one_add_pow_eq w m
  exact ⟨(m : AH) + w * z, by rw [hz]; ring⟩

/-- `V^{5^{s+2}} - V^{5^s} ∈ u^{(5^s-1)/2} AH`. -/
theorem frob_step (s : ℕ) :
    ∃ y : AH, vH ^ (5 ^ (s + 2)) - vH ^ (5 ^ s) = uH ^ ((5 ^ s - 1) / 2) * y := by
  obtain ⟨w, hw⟩ := frob_base
  have hodd : 5 ^ s = 2 * ((5 ^ s - 1) / 2) + 1 := by
    have : 5 ^ s % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
    have hpos : 1 ≤ 5 ^ s := Nat.one_le_pow _ _ (by norm_num)
    omega
  refine ⟨w ^ ((5 ^ s - 1) / 2) * (vH ^ 25 - vH), ?_⟩
  have h1 : vH ^ (5 ^ (s + 2)) - vH ^ (5 ^ s) = (vH ^ 25 - vH) ^ (5 ^ s) := by
    rw [sub_pow_char_pow, ← pow_mul, show 25 * 5 ^ s = 5 ^ (s + 2) by ring]
  rw [h1]
  conv_lhs => rw [hodd, pow_succ, pow_mul, hw, mul_pow]
  ring

theorem frob_step12 (s : ℕ) :
    ∃ y : AH, vH ^ (5 ^ (s + 4)) = vH ^ (5 ^ (s + 2)) + uH ^ 12 * y := by
  obtain ⟨y', hy'⟩ := frob_step (s + 2)
  have h12 : 12 ≤ (5 ^ (s + 2) - 1) / 2 := by
    have : 25 ≤ 5 ^ (s + 2) := by
      calc 25 = 5 ^ 2 := by norm_num
        _ ≤ 5 ^ (s + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le h12
  rw [hr, pow_add uH 12 r] at hy'
  refine ⟨uH ^ r * y', ?_⟩
  have hy'' : vH ^ 5 ^ (s + 4) - vH ^ 5 ^ (s + 2) = uH ^ 12 * uH ^ r * y' := hy'
  linear_combination hy''

theorem frob_even (n : ℕ) : ∃ y : AH, vH ^ (5 ^ (2 * n + 2)) = vH ^ 25 + uH ^ 12 * y := by
  induction n with
  | zero => exact ⟨0, by norm_num⟩
  | succ n ih =>
    obtain ⟨y, hy⟩ := ih
    obtain ⟨y', hy'⟩ := frob_step12 (2 * n)
    refine ⟨y + y', ?_⟩
    rw [show 2 * (n + 1) + 2 = 2 * n + 4 by ring, hy', hy]
    ring

theorem frob_odd (n : ℕ) : ∃ y : AH, vH ^ (5 ^ (2 * n + 3)) = vH ^ 125 + uH ^ 12 * y := by
  induction n with
  | zero => exact ⟨0, by norm_num⟩
  | succ n ih =>
    obtain ⟨y, hy⟩ := ih
    obtain ⟨y', hy'⟩ := frob_step12 (2 * n + 1)
    refine ⟨y + y', ?_⟩
    rw [show 2 * (n + 1) + 3 = 2 * n + 1 + 4 by ring, hy', show 2 * n + 1 + 2 = 2 * n + 3 by ring,
      hy]
    ring

/-- **Frobenius congruence**: `V^{5^t} ≡ V^{25}` (`t ≥ 2` even), `V^{125}` (`t ≥ 3` odd)
mod `u¹²`. -/
theorem frob_cong (t : ℕ) (ht : 2 ≤ t) :
    ∃ y : AH, vH ^ (5 ^ t) = vH ^ (if t % 2 = 0 then 25 else 125) + uH ^ 12 * y := by
  by_cases hpar : t % 2 = 0
  · obtain ⟨y, hy⟩ := frob_even (t / 2 - 1)
    rw [show 2 * (t / 2 - 1) + 2 = t by omega] at hy
    exact ⟨y, by rw [if_pos hpar]; exact hy⟩
  · obtain ⟨y, hy⟩ := frob_odd (t / 2 - 1)
    rw [show 2 * (t / 2 - 1) + 3 = t by omega] at hy
    exact ⟨y, by rw [if_neg hpar]; exact hy⟩

/-! ### Linearity of the trace -/

theorem trH_add (x y : AH) : trH (x + y) = trH x + trH y := map_add _ x y

theorem trH_uH_pow_mul (n : ℕ) (y : AH) : trH (uH ^ n * y) = X ^ n * trH y := by
  rw [uH_eq, ← map_pow, trH_algebraMap_mul]

theorem trH_natCast_mul (m : ℕ) (y : AH) : trH ((m : AH) * y) = C (m : ZMod 5) * trH y := by
  rw [← map_natCast (algebraMap Rp AH), trH_algebraMap_mul, map_natCast]

/-! ### Leading-term arithmetic -/

theorem LeadTerm.add_dvd {p q : Rp} {a : ℕ} {c : ZMod 5} (h : LeadTerm p a c)
    (hq : X ^ (a + 1) ∣ q) : LeadTerm (p + q) a c := by
  unfold LeadTerm at *
  rw [show p + q - C c * X ^ a = (p - C c * X ^ a) + q by ring]
  exact dvd_add h hq

theorem LeadTerm.X_pow_mul {p : Rp} {a : ℕ} {c : ZMod 5} (h : LeadTerm p a c) (b : ℕ) :
    LeadTerm (X ^ b * p) (b + a) c := by
  unfold LeadTerm at *
  obtain ⟨q, hq⟩ := h
  refine ⟨q, ?_⟩
  rw [show X ^ b * p - C c * X ^ (b + a) = X ^ b * (p - C c * X ^ a) by ring, hq]
  ring

theorem LeadTerm.C_mul {p : Rp} {a : ℕ} {c : ZMod 5} (h : LeadTerm p a c) (m : ZMod 5) :
    LeadTerm (C m * p) a (m * c) := by
  unfold LeadTerm at *
  obtain ⟨q, hq⟩ := h
  refine ⟨C m * q, ?_⟩
  rw [map_mul, show C m * p - C m * C c * X ^ a = C m * (p - C c * X ^ a) by ring, hq]
  ring

/-! ### The two cases -/

/-- Leading term of `Tr(U^j V^{5^t})`, `t ≥ 1`. -/
theorem lead_V_five_pow (j t : ℕ) (hj : j = 1 ∨ j = 2) (ht : 1 ≤ t) :
    LeadTerm (trH (UH ^ j * vH ^ (5 ^ t))) (if t % 2 = 1 then 1 else 5)
      (if t % 2 = 1 then ((2 * j : ℕ) : ZMod 5) else 1) := by
  rcases Nat.eq_or_lt_of_le ht with h1 | h2
  · subst h1
    simpa using lead_V5 j hj
  · obtain ⟨y, hy⟩ := frob_cong t h2
    rw [hy, mul_add, trH_add, mul_left_comm, trH_uH_pow_mul]
    by_cases hpar : t % 2 = 0
    · rw [if_pos hpar, if_neg (by omega), if_neg (by omega)]
      exact (lead_V25 j hj).add_dvd (dvd_mul_of_dvd_left (pow_dvd_pow X (by norm_num)) _)
    · rw [if_neg hpar, if_pos (by omega), if_pos (by omega)]
      exact (lead_V125 j hj).add_dvd (dvd_mul_of_dvd_left (pow_dvd_pow X (by norm_num)) _)

/-- **Case A**: `k = j + 5^t m`, `j ∈ {1,2}`, `t ≥ 1`, `5 ∤ m`. -/
theorem lead_caseA (j t m : ℕ) (hj : j = 1 ∨ j = 2) (ht : 1 ≤ t) (hm : ¬ 5 ∣ m) :
    ∃ c : ZMod 5, c ≠ 0 ∧
      LeadTerm (tau (j + 5 ^ t * m)) (5 ^ t + if t % 2 = 1 then 1 else 5) c := by
  set c0 : ZMod 5 := if t % 2 = 1 then ((2 * j : ℕ) : ZMod 5) else 1 with hc0
  have hc0ne : c0 ≠ 0 := by
    rw [hc0]
    rcases hj with rfl | rfl <;> split_ifs <;> decide
  have hmne : (m : ZMod 5) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hm
  refine ⟨(m : ZMod 5) * c0, mul_ne_zero hmne hc0ne, ?_⟩
  obtain ⟨z, hz⟩ := one_add_pow_eq (uH ^ (5 ^ t) * vH ^ (5 ^ t)) m
  have hk : UH ^ (j + 5 ^ t * m) =
      UH ^ j + (m : AH) * (uH ^ (5 ^ t) * (UH ^ j * vH ^ (5 ^ t))) +
        uH ^ (2 * 5 ^ t) * (UH ^ j * vH ^ (2 * 5 ^ t) * z) := by
    rw [pow_add, pow_mul, UH_pow_five_pow, hz]
    ring
  have htj : tau j = 0 := by
    rcases hj with rfl | rfl
    · exact tau_one
    · exact tau_two
  rw [tau, hk, trH_add, trH_add, ← tau, htj, zero_add, trH_natCast_mul, trH_uH_pow_mul,
    trH_uH_pow_mul]
  have hlead := ((lead_V_five_pow j t hj ht).X_pow_mul (5 ^ t)).C_mul (m : ZMod 5)
  refine hlead.add_dvd (dvd_mul_of_dvd_left (pow_dvd_pow X ?_) _)
  have h5 : 5 ≤ 5 ^ t := by
    calc 5 = 5 ^ 1 := by norm_num
      _ ≤ 5 ^ t := Nat.pow_le_pow_right (by norm_num) ht
  rcases Nat.eq_or_lt_of_le ht with h1 | h2
  · subst h1; norm_num
  · have h25 : 25 ≤ 5 ^ t := by
      calc 25 = 5 ^ 2 := by norm_num
        _ ≤ 5 ^ t := Nat.pow_le_pow_right (by norm_num) h2
    split_ifs <;> omega

/-- **Case B**: `k ≡ 3, 4 (mod 5)`. -/
theorem lead_caseB (k : ℕ) (h34 : k % 5 = 3 ∨ k % 5 = 4) :
    ∃ c : ZMod 5, c ≠ 0 ∧ LeadTerm (tau k) (Mdl.lowA (k % 25)) c := by
  have hs : (k % 25) % 5 = 3 ∨ (k % 25) % 5 = 4 := by omega
  obtain ⟨c, hc, hlead⟩ := lead_low (k % 25) (Nat.mod_lt _ (by norm_num)) hs
  refine ⟨c, hc, ?_⟩
  obtain ⟨z, hz⟩ := one_add_pow_eq' (uH ^ 25 * vH ^ 25) (k / 25)
  have hk : UH ^ k = UH ^ (k % 25) + uH ^ 25 * (UH ^ (k % 25) * vH ^ 25 * z) := by
    have h25 := UH_pow_five_pow 2
    norm_num at h25
    rw [← Nat.mod_add_div k 25, pow_add, pow_mul, h25, hz, Nat.mod_add_div k 25]
    ring
  rw [tau, hk, trH_add, ← tau, trH_uH_pow_mul]
  have ha : Mdl.lowA (k % 25) + 1 ≤ 25 := by unfold Mdl.lowA; split_ifs <;> norm_num
  exact hlead.add_dvd (dvd_mul_of_dvd_left (pow_dvd_pow X ha) _)

/-! ### Table II for `deg Tr(Y^k)` -/

theorem pE_degree_of_lead {k a : ℕ} {c : ZMod 5} (hc : c ≠ 0) (h : LeadTerm (tau k) a c) :
    (pE k).degree = ((k - a / 3 : ℕ) : WithBot ℕ) := by
  obtain ⟨hτ, hntd⟩ := h.natTrailingDegree hc
  obtain ⟨hp, h3⟩ := (degree_pE k).2 hτ
  rw [degree_eq_natDegree hp, hntd] at *
  rw [hntd] at h3
  congr 1
  omega

/-- **Part (1) for the trace polynomial**: `deg Tr(Y^k) = tableII k` for `k ≥ 1`, `5 ∤ k`. -/
theorem pE_degree (k : ℕ) (hk : 1 ≤ k) (h5 : ¬ 5 ∣ k) : (pE k).degree = tableII k := by
  unfold tableII
  by_cases h12 : k = 1 ∨ k = 2
  · rw [if_pos h12]
    have : tau k = 0 := by
      rcases h12 with rfl | rfl
      · exact tau_one
      · exact tau_two
    rw [(degree_pE k).1 this, degree_zero]
  rw [if_neg h12]
  by_cases hj : k % 5 = 1 ∨ k % 5 = 2
  · rw [if_pos hj]
    simp only []
    set j := k % 5 with hjdef
    set t := padicValNat 5 (k - j) with htdef
    have hN0 : k - j ≠ 0 := by omega
    have hdvd : 5 ^ t ∣ k - j := pow_padicValNat_dvd
    have hndvd : ¬ 5 ^ (t + 1) ∣ k - j := pow_succ_padicValNat_not_dvd hN0
    have ht : 1 ≤ t := one_le_padicValNat_of_dvd hN0 (by omega)
    obtain ⟨m, hm⟩ := hdvd
    have hm5 : ¬ 5 ∣ m := by
      rintro ⟨q, rfl⟩
      exact hndvd ⟨q, by rw [hm, pow_succ]; ring⟩
    have hk : k = j + 5 ^ t * m := by omega
    obtain ⟨c, hc, hlead⟩ := lead_caseA j t m hj ht hm5
    rw [← hk] at hlead
    rw [pE_degree_of_lead hc hlead]
    split_ifs with hpar <;> rfl
  · rw [if_neg hj]
    have h34 : k % 5 = 3 ∨ k % 5 = 4 := by omega
    obtain ⟨c, hc, hlead⟩ := lead_caseB k h34
    rw [pE_degree_of_lead hc hlead]
    unfold Mdl.lowA
    by_cases h13 : k % 25 = 13
    · rw [if_pos h13, if_pos h13]
    · rw [if_neg h13, if_neg h13]
      by_cases h14 : k % 25 = 14
      · rw [if_pos h14, if_pos h14]
      · rw [if_neg h14, if_neg h14]

end ConjRes.BoylanSwati.Core
