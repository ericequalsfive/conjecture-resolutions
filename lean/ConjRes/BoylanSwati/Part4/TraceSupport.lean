import ConjRes.BoylanSwati.Core.Degree
import ConjRes.BoylanSwati.Part4.DigitIneq

/-!
# Part (4): the support of `Tr(Y^n)` (Lemma 7.3 of the written proof)

Let `A_E = 𝔽₅[X][Y]/(E)` (`E = modEq19`), `y = root E`, `pE n = Tr(y^n) ∈ 𝔽₅[X]`. For `5 ∤ n` we
prove (`support_pE`): every exponent `m` of `pE n` (`[X^m] pE n ≠ 0`) satisfies `W(m) < W(n)` and
`m < n`.

Route (written proof, Lemma 7.3):
1. `pE_expand` (Lucas expansion): in characteristic 5, with `n = 25M + s`,
   `y^n = y^s (X^{25} + (y - X)^{25})^M = Σ_{L ≤ M} C(M,L) X^{25(M-L)} y^s (y - X)^{25L}`, so
   `pE n = Σ_L C(M,L) X^{25(M-L)} P(s, 25L)` with `P(s,l) = Tr(y^s (y - X)^l)` (`pSL`).
2. `bridgeSL` (base change `X = u⁻³`, `y = u⁻³(1 + uV)`, via the isomorphism `isoEH` of the core):
   `P(s,l)(u⁻³) = u^{-(3s+2l)} τ(s,l)(u)` with `τ(s,l) = Tr_H(U^s V^l) ∈ 𝔽₅[u]` (`tauSL`); hence
   (`pSL_coeff`) `[X^i] P(s,l) = [u^{3s+2l-3i}] τ(s,l)` if `3i ≤ 3s + 2l` and `0` otherwise. In
   particular `deg P(s,l) ≤ s + ⌊2l/3⌋`.
3. Boundary coefficient (`tauSL_two_frob`, `tauSL_seven`): for `s ∈ {2, 7}` and `l = 25^{v+1}`,
   `[u²] τ(s,l) = 0`: `U⁷ ≡ U² (mod u⁵)`, `V^{5^{2v+2}} ≡ V^{25} (mod u¹²)` (`frob_cong`) and
   `Tr(U²V²⁵) ≡ u⁵ (mod u⁶)` (`lead_V25`).
4. `support_pSL`: `W(m') < B(s) + G₂(L)` for every exponent `m'` of `P(s, 25L)`: for `L = 0` from
   `deg pE s = tableII s` and a finite check; for `L ≥ 1` from Lemma 7.2 and step 3.
5. `support_pE`: carry bound `W(25K + m') ≤ G₂(K) + W(m')` and `G₂(M - L) + G₂(L) = G₂(M)` when
   `5 ∤ C(M, L)`.
-/

namespace ConjRes.BoylanSwati.Part4

open Polynomial AdjoinRoot ConjRes.BoylanSwati ConjRes.BoylanSwati.Core

local notation "T" => LaurentPolynomial.T

/-- `A_E = 𝔽₅[X][Y]/(E)`. -/
abbrev AE := AdjoinRoot modEq19

/-- `y = Y mod E`. -/
noncomputable abbrev yE : AE := AdjoinRoot.root modEq19

/-- `X ∈ A_E`. -/
noncomputable abbrev xE : AE := algebraMap Rp AE X

/-- `P(s, l) = Tr(y^s (y - X)^l) ∈ 𝔽₅[X]`. -/
noncomputable def pSL (s l : ℕ) : Rp := Algebra.trace Rp AE (yE ^ s * (yE - xE) ^ l)

/-- `τ(s, l) = Tr_H(U^s V^l) ∈ 𝔽₅[u]`. -/
noncomputable def tauSL (s l : ℕ) : Rp := trH (UH ^ s * vH ^ l)

/-! ### The bridge for `P(s, l)` -/

/-- **Bridge**: `P(s,l)(u⁻³) = u^{-3s} u^{-2l} τ(s,l)(u)` in `𝔽₅[u, u⁻¹]`. -/
theorem bridgeSL (s l : ℕ) : phi1 (pSL s l) = T (-3) ^ s * T (-2) ^ l * phi2 (tauSL s l) := by
  have h1 : phi1 (pSL s l) = Algebra.trace SL (AdjoinRoot E1)
      (root E1 ^ s * (root E1 - algebraMap SL (AdjoinRoot E1) (T (-3))) ^ l) := by
    have := trace_mk_map phi1 modEq19_monic (X ^ s * (X - C X) ^ l)
    have e1 : AdjoinRoot.mk modEq19 (X ^ s * (X - C X) ^ l) = yE ^ s * (yE - xE) ^ l := by
      rw [map_mul, map_pow, map_pow, map_sub, mk_X, mk_C, ← AdjoinRoot.algebraMap_eq]
    have e2 : AdjoinRoot.mk E1 ((X ^ s * (X - C X) ^ l : Rp[X]).map phi1) =
        root E1 ^ s * (root E1 - algebraMap SL (AdjoinRoot E1) (T (-3))) ^ l := by
      rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow, Polynomial.map_sub,
        Polynomial.map_X, Polynomial.map_C, map_mul, map_pow, map_pow, map_sub, mk_X, mk_C,
        ← AdjoinRoot.algebraMap_eq]
      congr 3
      simp [phi1]
    rw [e1, e2] at this
    exact this
  have h2 : phi2 (tauSL s l) = Algebra.trace SL (AdjoinRoot H2)
      ((1 + algebraMap SL (AdjoinRoot H2) (T 1) * root H2) ^ s * root H2 ^ l) := by
    have := trace_mk_map phi2 Hpoly_monic ((1 + Polynomial.C X * X) ^ s * X ^ l)
    have e1 : AdjoinRoot.mk Hpoly ((1 + Polynomial.C X * X) ^ s * X ^ l) = UH ^ s * vH ^ l := by
      rw [map_mul, map_pow, map_pow, mk_X]
      rfl
    have e2 : AdjoinRoot.mk H2 (((1 + Polynomial.C X * X) ^ s * X ^ l : Rp[X]).map phi2) =
        (1 + algebraMap SL (AdjoinRoot H2) (T 1) * root H2) ^ s * root H2 ^ l := by
      rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow, map_mul, map_pow, map_pow,
        Polynomial.map_X, mk_X]
      congr 2
      simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_X, map_add, map_one, map_mul, mk_C, mk_X, phi2, Polynomial.toLaurent_X]
      rfl
    rw [e1, e2] at this
    exact this
  rw [h1, h2, ← trace_eq_of_algEquiv' isoEH]
  have hy : isoEH (root E1 - algebraMap SL (AdjoinRoot E1) (T (-3))) =
      algebraMap SL (AdjoinRoot H2) (T (-2)) * root H2 := by
    rw [map_sub, isoEH_root, AlgEquiv.commutes, y2]
    have : algebraMap SL (AdjoinRoot H2) (T (-3)) * algebraMap SL (AdjoinRoot H2) (T 1) =
        algebraMap SL (AdjoinRoot H2) (T (-2)) := by
      rw [algebraMap_T_mul]
      norm_num
    linear_combination (root H2) * this
  have hiso : isoEH (root E1 ^ s * (root E1 - algebraMap SL (AdjoinRoot E1) (T (-3))) ^ l) =
      algebraMap SL (AdjoinRoot H2) (T (-3) ^ s * T (-2) ^ l) *
        ((1 + algebraMap SL (AdjoinRoot H2) (T 1) * root H2) ^ s * root H2 ^ l) := by
    rw [map_mul, map_pow, map_pow, isoEH_root, hy, y2, mul_pow, mul_pow, map_mul, map_pow, map_pow]
    ring
  rw [hiso, trace_algebraMap_mul]

/-! ### Coefficient extraction -/

theorem phi1_mul_T' (p : Rp) (N : ℕ) (hN : p.natDegree ≤ N) :
    phi1 p * T (3 * (N : ℤ)) = Polynomial.toLaurent
      (∑ i ∈ Finset.range (N + 1), Polynomial.C (p.coeff i) * X ^ (3 * (N - i))) := by
  rw [phi1, coe_eval₂RingHom, eval₂_eq_sum_range' _ (by omega : p.natDegree < N + 1),
    Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [Polynomial.toLaurent_C_mul_X_pow, mul_assoc, LaurentPolynomial.T_pow,
    ← LaurentPolynomial.T_add]
  congr 2
  push_cast [show i ≤ N by omega]
  ring

/-- If `p(u⁻³) = u^{-a} τ(u)` then `[X^i] p = [u^{a - 3i}] τ` for `3i ≤ a`, and `0` otherwise. -/
theorem coeff_of_bridge (p τ : Rp) (a : ℕ) (h : phi1 p = T (-(a : ℤ)) * phi2 τ) (i : ℕ) :
    p.coeff i = if 3 * i ≤ a then τ.coeff (a - 3 * i) else 0 := by
  set N := p.natDegree + a with hN
  have h1 := phi1_mul_T' p N (by omega)
  have h2 : (∑ k ∈ Finset.range (N + 1), Polynomial.C (p.coeff k) * X ^ (3 * (N - k))) =
      τ * X ^ (3 * N - a) := by
    apply Polynomial.toLaurent_injective
    rw [← h1, h, map_mul, Polynomial.toLaurent_X_pow, phi2, mul_comm (T _) _, mul_assoc,
      ← LaurentPolynomial.T_add]
    congr 2
    push_cast [show a ≤ 3 * N by omega]
    ring
  by_cases hi : i ≤ N
  · have h3 := congrArg (fun q : Rp => q.coeff (3 * (N - i))) h2
    rw [finsetSum_coeff, Finset.sum_eq_single i, coeff_C_mul_X_pow, ite_eq_left rfl,
      coeff_mul_X_pow'] at h3
    · rw [h3]
      by_cases ha : 3 * i ≤ a
      · rw [ite_eq_left (by omega), ite_eq_left ha]
        congr 1
        omega
      · rw [ite_eq_right (by omega), ite_eq_right ha]
    · intro k hk hki
      rw [Finset.mem_range] at hk
      rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]
    · intro hi'
      exact absurd (Finset.mem_range.mpr (by omega)) hi'
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), ite_eq_right (by omega)]

/-- **Coefficients of `P(s, l)`**: `[X^i] P(s,l) = [u^{3s+2l-3i}] τ(s,l)` for `3i ≤ 3s + 2l`, and
`0` otherwise (so `deg P(s,l) ≤ s + ⌊2l/3⌋`). -/
theorem pSL_coeff (s l i : ℕ) : (pSL s l).coeff i =
    if 3 * i ≤ 3 * s + 2 * l then (tauSL s l).coeff (3 * s + 2 * l - 3 * i) else 0 := by
  apply coeff_of_bridge
  rw [bridgeSL]
  congr 1
  rw [LaurentPolynomial.T_pow, LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add]
  congr 1
  push_cast
  ring

/-! ### The boundary coefficient -/

theorem leadTerm_coeff_lt {p : Rp} {a : ℕ} {c : ZMod 5} (h : LeadTerm p a c) {d : ℕ}
    (hd : d < a) : p.coeff d = 0 := by
  have := (X_pow_dvd_iff.mp h) d (by omega)
  rw [coeff_sub, coeff_C_mul_X_pow, ite_eq_right (by omega), sub_zero] at this
  exact this

/-- `U⁷ = U²(1 + u⁵V⁵)`, so `[u²] Tr(U⁷V^l) = [u²] Tr(U²V^l)`. -/
theorem tauSL_seven (l : ℕ) : (tauSL 7 l).coeff 2 = (tauSL 2 l).coeff 2 := by
  have h5 := UH_pow_five_pow 1
  rw [pow_one] at h5
  have e : UH ^ 7 * vH ^ l = UH ^ 2 * vH ^ l + uH ^ 5 * (UH ^ 2 * vH ^ (l + 5)) := by
    rw [show UH ^ 7 = UH ^ 2 * UH ^ 5 by ring, h5]
    ring
  rw [tauSL, tauSL, e, trH_add, trH_uH_pow_mul, coeff_add, coeff_X_pow_mul', ite_eq_right (by norm_num),
    add_zero]

/-- `[u²] Tr(U² V^{25^{v+1}}) = 0`. -/
theorem tauSL_two_frob (v : ℕ) : (tauSL 2 (25 ^ (v + 1))).coeff 2 = 0 := by
  obtain ⟨y, hy⟩ := frob_cong (2 * v + 2) (by omega)
  rw [ite_eq_left (by omega)] at hy
  have e : (25 : ℕ) ^ (v + 1) = 5 ^ (2 * v + 2) := by
    rw [show 2 * v + 2 = 2 * (v + 1) by ring, pow_mul]
    norm_num
  rw [tauSL, e, hy, mul_add, trH_add, mul_left_comm, trH_uH_pow_mul, coeff_add, coeff_X_pow_mul',
    ite_eq_right (by norm_num), add_zero]
  exact leadTerm_coeff_lt (lead_V25 2 (Or.inr rfl)) (by norm_num)

/-! ### The Lucas expansion of `y^n` -/

instance AE_nontrivial : Nontrivial AE :=
  AdjoinRoot.nontrivial modEq19 (by
    rw [degree_eq_natDegree modEq19_monic.ne_zero, modEq19_natDegree]; decide)

instance AE_charP : CharP AE 5 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 5) AE).injective 5

theorem yE_pow_25 : yE ^ 25 = xE ^ 25 + (yE - xE) ^ 25 := by
  have h := add_pow_char_pow (p := 5) (n := 2) xE (yE - xE)
  have e : xE + (yE - xE) = yE := by ring
  rw [e] at h
  simpa using h

theorem yE_pow_expand (s M : ℕ) : yE ^ (25 * M + s) = ∑ L ∈ Finset.range (M + 1),
    algebraMap Rp AE (C (M.choose L : ZMod 5) * X ^ (25 * (M - L))) *
      (yE ^ s * (yE - xE) ^ (25 * L)) := by
  rw [pow_add, pow_mul, yE_pow_25, add_comm (xE ^ 25), add_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [map_mul, map_pow, map_natCast C, map_natCast, ← pow_mul, ← pow_mul]
  generalize (yE - xE) ^ (25 * L) = w
  ring

theorem trE_algebraMap_mul (r : Rp) (x : AE) :
    Algebra.trace Rp AE (algebraMap Rp AE r * x) = r * Algebra.trace Rp AE x := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

/-- **Lucas expansion of the trace**: `Tr(y^{25M+s}) = Σ_{L ≤ M} C(M,L) X^{25(M-L)} P(s, 25L)`. -/
theorem pE_expand (s M : ℕ) : pE (25 * M + s) = ∑ L ∈ Finset.range (M + 1),
    C (M.choose L : ZMod 5) * X ^ (25 * (M - L)) * pSL s (25 * L) := by
  rw [pE, yE_pow_expand, map_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [trE_algebraMap_mul]
  rfl

/-! ### The support -/

theorem pE_eq_zero_of_le_two (s : ℕ) (h12 : s = 1 ∨ s = 2) : pE s = 0 := by
  rcases h12 with rfl | rfl
  · exact (degree_pE 1).1 tau_one
  · exact (degree_pE 2).1 tau_two

/-- **Support of `P(s, 25L)`**: for `1 ≤ s < 25`, `5 ∤ s`, every exponent `m'` of `P(s, 25L)`
has `W(m') < B(s) + G₂(L)` and `m' < s + 25L`. -/
theorem support_pSL (s L m : ℕ) (hs1 : 1 ≤ s) (hs : s < 25) (hs5 : ¬ 5 ∣ s)
    (hm : (pSL s (25 * L)).coeff m ≠ 0) : W m < B s + G 2 L ∧ m < s + 25 * L := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · have e : pSL s (25 * 0) = pE s := by
      rw [pSL, mul_zero, pow_zero, mul_one]
      rfl
    rw [e] at hm
    have hm' : m ≤ (pE s).natDegree := le_natDegree_of_ne_zero hm
    by_cases h12 : s = 1 ∨ s = 2
    · rw [pE_eq_zero_of_le_two s h12, coeff_zero] at hm
      exact absurd rfl hm
    · have hdeg := pE_degree s hs1 hs5
      rw [tableII_small s (by omega) (by omega) (by omega), Nat.mod_eq_of_lt hs] at hdeg
      have hnd : (pE s).natDegree = s - delta s := natDegree_eq_of_degree_eq_some hdeg
      have hd2 : 2 ≤ delta s := by unfold delta; split_ifs <;> omega
      have hlt := chkL0 s hs (by omega) (by omega) m (by omega)
      rw [W_lt_25 m (by omega), G_zero, add_zero]
      exact ⟨hlt, by omega⟩
  · rw [pSL_coeff] at hm
    split_ifs at hm with hle
    · obtain ⟨h1, h2⟩ := lemma72 s L m hs hs5 hL (by omega)
      refine ⟨lt_of_le_of_ne h1 fun heq => hm ?_, by omega⟩
      obtain ⟨hs27, ⟨v, rfl⟩, hm3⟩ := h2 heq
      rw [show 3 * s + 2 * (25 * 25 ^ v) - 3 * m = 2 by omega,
        show 25 * 25 ^ v = 25 ^ (v + 1) by ring]
      rcases hs27 with rfl | rfl
      · exact tauSL_two_frob v
      · rw [tauSL_seven]
        exact tauSL_two_frob v
    · exact absurd rfl hm

/-- **Lemma 7.3 (support)**: for `n ≥ 1`, `5 ∤ n`, every exponent `m` of `Tr(Y^n) ∈ 𝔽₅[X]` satisfies
`W(m) < W(n)` and `m < n`. -/
theorem support_pE (n m : ℕ) (hn : 1 ≤ n) (h5 : ¬ 5 ∣ n) (hm : (pE n).coeff m ≠ 0) :
    W m < W n ∧ m < n := by
  obtain ⟨M, s, hs, rfl⟩ : ∃ M s, s < 25 ∧ n = 25 * M + s :=
    ⟨n / 25, n % 25, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 25).symm⟩
  have hs1 : 1 ≤ s := by omega
  have hs5 : ¬ 5 ∣ s := by omega
  have hWn : W (25 * M + s) = B s + G 2 M := by
    unfold W
    rw [show (25 * M + s) % 25 = s by omega, show (25 * M + s) / 25 = M by omega]
  rw [pE_expand, finsetSum_coeff] at hm
  obtain ⟨L, hL, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [Finset.mem_range] at hL
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul'] at hne
  have hc : ((M.choose L : ℕ) : ZMod 5) ≠ 0 := left_ne_zero_of_mul hne
  have hne2 := right_ne_zero_of_mul hne
  split_ifs at hne2 with hle
  · obtain ⟨hW, hlt⟩ := support_pSL s L (m - 25 * (M - L)) hs1 hs hs5 hne2
    have hc5 : ¬ 5 ∣ M.choose L := fun hd => hc ((ZMod.natCast_eq_zero_iff _ _).mpr hd)
    have hG := G_lucas M L 2 (by omega) hc5
    have hWa := W_add_le (M - L) (m - 25 * (M - L))
    rw [show 25 * (M - L) + (m - 25 * (M - L)) = m by omega] at hWa
    rw [hWn]
    constructor
    · omega
    · omega
  · exact absurd rfl hne2

end ConjRes.BoylanSwati.Part4
