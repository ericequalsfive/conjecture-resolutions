import ConjRes.BoylanSwati.Core.Bridge

/-!
# Correctness of the model `Mdl` for traces in `𝔽₅[u][V]/(H)`

`Rel N x st` says that the state `st` is the coordinate vector of `x ∈ AH` (with respect to
`1, V, …, V¹⁹`) modulo `u^N`. We prove that `Mdl.shiftM` models multiplication by `V`
(`Rel_mul_vH`), hence `Mdl.iterM N m` models `V^m`, and that `Mdl.sigM`, `Mdl.trM` compute the
coefficients of `Tr(V^m)` and `Tr(U^j V^n)` below `u^N`. With the kernel facts of
`ConjRes.BoylanSwati.Core.Model` this gives the trace data of the proof:

* `tau_one`, `tau_two`: `Tr(U) = Tr(U²) = 0` (exactly; with the degree bound of `degree_pE`);
* `lead_V5`, `lead_V25`, `lead_V125`: the leading terms of `Tr(U^j V^{5^t})`, `t = 1, 2, 3`;
* `lead_low`: the leading terms of `Tr(U^s)`, `s < 25`, `s ≡ 3, 4 (mod 5)`;
* `frob_base`: `(V²⁵ - V)² ∈ u · AH`.
-/

namespace ConjRes.BoylanSwati.Core

open Polynomial AdjoinRoot

/-- Coordinates in `AH`. -/
noncomputable def mbm (x : AH) : Rp[X] := AdjoinRoot.modByMonicHom Hpoly_monic x

/-- `st` represents `x` modulo `u^N`. -/
def Rel (N : ℕ) (x : AH) (st : List (List ℕ)) : Prop :=
  ∀ l < 20, ∀ n < N, ((mbm x).coeff l).coeff n = (Mdl.get st l n : ZMod 5)

/-! ### List helpers -/

theorem lsum_range (n : ℕ) (f : ℕ → ℕ) : Mdl.lsum (List.range n) f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Mdl.lsum, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    rw [ih, Finset.sum_range_succ]

theorem getD_map_range {α : Type*} (n i : ℕ) (f : ℕ → α) (d : α) (h : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, h]

theorem get_table (N l n : ℕ) (f : ℕ → ℕ → ℕ) (hl : l < 20) (hn : n < N) :
    Mdl.get ((List.range 20).map fun l => (List.range N).map fun n => f l n) l n = f l n := by
  unfold Mdl.get
  rw [getD_map_range 20 l _ _ hl, getD_map_range N n _ _ hn]

theorem cast_mod5 (x : ℕ) : ((x % 5 : ℕ) : ZMod 5) = (x : ZMod 5) := ZMod.natCast_mod x 5

/-! ### Coordinates -/

theorem mbm_mk (f : Rp[X]) : mbm (AdjoinRoot.mk Hpoly f) = f %ₘ Hpoly := modByMonicHom_mk _ _

theorem mbm_coeff_eq_zero (x : AH) {l : ℕ} (hl : 20 ≤ l) : (mbm x).coeff l = 0 :=
  coeff_modByMonicHom_eq_zero Hpoly_monic x (by rw [Hpoly_natDegree]; exact hl)

theorem mbm_one : mbm 1 = 1 := by
  rw [← map_one (AdjoinRoot.mk Hpoly), mbm_mk, (modByMonic_eq_self_iff Hpoly_monic).mpr]
  rw [degree_one, degree_eq_natDegree Hpoly_monic.ne_zero, Hpoly_natDegree]
  decide

theorem mbm_mul_vH (x : AH) :
    mbm (x * vH) = X * mbm x - C ((mbm x).coeff 19) * Hpoly := by
  have := modByMonicHom_mul_root Hpoly_monic (by rw [Hpoly_natDegree]; norm_num) x
  rw [Hpoly_natDegree] at this
  exact this

theorem Rel_one (N : ℕ) : Rel N 1 (Mdl.st0 N) := by
  intro l hl n hn
  unfold Mdl.st0
  rw [get_table N l n _ hl hn, mbm_one, coeff_one]
  by_cases h0 : l = 0 <;> by_cases hn0 : n = 0 <;> simp [h0, hn0, coeff_one]

theorem coeff_X_mul_ite (r : Rp[X]) (l : ℕ) :
    (X * r).coeff l = if l = 0 then 0 else r.coeff (l - 1) := by
  rcases l with _ | l
  · simp
  · simp [coeff_X_mul]

theorem Rel_mul_vH {N : ℕ} (hN : N ≤ 36) {x : AH} {st : List (List ℕ)} (h : Rel N x st) :
    Rel N (x * vH) (Mdl.shiftM N st) := by
  intro l hl n hn
  unfold Mdl.shiftM
  rw [get_table N l n _ hl hn, cast_mod5, mbm_mul_vH, coeff_sub, coeff_C_mul, coeff_X_mul_ite,
    coeff_sub, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => ((mbm x).coeff 19).coeff a * (Hpoly.coeff l).coeff b)]
  have hconv : (∑ a ∈ Finset.range (n + 1), ((mbm x).coeff 19).coeff a * (Hpoly.coeff l).coeff (n - a))
      = ((Mdl.conv (st.getD 19 []) l n : ℕ) : ZMod 5) := by
    rw [Mdl.conv, lsum_range, Nat.cast_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_range] at ha
    rw [h 19 (by norm_num) a (by omega), Hpoly_coeff_coeff, if_pos ⟨by omega, by omega⟩,
      Nat.cast_mul]
    rfl
  rw [hconv]
  have h4 : ((4 : ℕ) : ZMod 5) = -1 := by decide
  by_cases h0 : l = 0
  · subst h0
    simp only [↓reduceIte, coeff_zero, zero_sub, Nat.cast_mul, h4,
      zero_add]
    ring
  · simp only [if_neg h0, Nat.cast_add, Nat.cast_mul, h4]
    rw [h (l - 1) (by omega) n hn]
    ring

theorem Rel_pow {N : ℕ} (hN : N ≤ 36) (m : ℕ) : Rel N (vH ^ m) (Mdl.iterM N m) := by
  induction m with
  | zero => rw [pow_zero]; exact Rel_one N
  | succ m ih => rw [pow_succ]; exact Rel_mul_vH hN ih

theorem statesRev_getD (N : ℕ) : ∀ M m, m ≤ M → (Mdl.statesRev N M).getD (M - m) [] = Mdl.iterM N m
  | 0, m, hm => by
    have : m = 0 := by omega
    subst this
    rfl
  | M + 1, m, hm => by
    have hhead : (Mdl.statesRev N M).headD [] = Mdl.iterM N M := by
      have := statesRev_getD N M M le_rfl
      rw [Nat.sub_self] at this
      rw [← this]
      cases Mdl.statesRev N M <;> rfl
    rcases Nat.eq_or_lt_of_le hm with h | h
    · subst h
      rw [Nat.sub_self, Mdl.statesRev, List.getD_cons_zero, hhead]
      rfl
    · rw [Mdl.statesRev, show M + 1 - m = (M - m) + 1 by omega, List.getD_cons_succ]
      exact statesRev_getD N M m (by omega)

/-! ### Traces -/

theorem trH_eq_sum (x : AH) : trH x = ∑ i ∈ Finset.range 20, (mbm (x * vH ^ i)).coeff i := by
  rw [trH, trace_eq_sum Hpoly_monic, Hpoly_natDegree]
  rfl

theorem trH_algebraMap_mul (r : Rp) (x : AH) : trH (algebraMap Rp AH r * x) = r * trH x := by
  rw [trH, trH, ← Algebra.smul_def, map_smul, smul_eq_mul]

theorem uH_eq : uH = algebraMap Rp AH X := by
  rw [uH, AdjoinRoot.algebraMap_eq]

theorem sigM_correct {N M m n : ℕ} (hN : N ≤ 36) (hn : n < N) (hm : m + 19 ≤ M) :
    (trH (vH ^ m)).coeff n = (Mdl.sigM N M m n : ZMod 5) := by
  rw [trH_eq_sum, finsetSum_coeff, Mdl.sigM, cast_mod5, lsum_range, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [← pow_add, statesRev_getD N M (m + i) (by omega), Rel_pow hN (m + i) i hi n hn]

theorem trH_UH_pow_mul (j n : ℕ) :
    trH (UH ^ j * vH ^ n) = ∑ b ∈ Finset.range (j + 1),
      C (j.choose b : ZMod 5) * (X ^ b * trH (vH ^ (n + b))) := by
  rw [UH_eq, add_comm, add_pow, Finset.sum_mul, trH, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have : (uH * vH) ^ b * 1 ^ (j - b) * (j.choose b : AH) * vH ^ n =
      algebraMap Rp AH (C (j.choose b : ZMod 5) * X ^ b) * vH ^ (n + b) := by
    rw [uH_eq, map_mul, map_pow, ← map_natCast (algebraMap Rp AH), ← map_natCast C, pow_add]
    ring
  rw [this, ← trH, trH_algebraMap_mul]
  ring

theorem trM_correct {N M j n c : ℕ} (hN : N ≤ 36) (hc : c < N) (hM : n + j + 19 ≤ M) :
    (trH (UH ^ j * vH ^ n)).coeff c = ((Mdl.trM N M j n).getD c 0 : ZMod 5) := by
  rw [Mdl.trM, getD_map_range N c _ _ hc, cast_mod5, lsum_range, Nat.cast_sum, trH_UH_pow_mul,
    finsetSum_coeff]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [Finset.mem_range] at hb
  rw [coeff_C_mul, coeff_X_pow_mul']
  by_cases hbc : b ≤ c
  · rw [if_pos hbc, if_pos hbc, Nat.cast_mul, lucas_cast,
      sigM_correct (M := M) hN (by omega) (by omega)]
  · rw [if_neg hbc, if_neg hbc, mul_zero, Nat.cast_zero]

/-! ### Leading terms -/

/-- `p ≡ c X^a (mod X^{a+1})`. -/
def LeadTerm (p : Rp) (a : ℕ) (c : ZMod 5) : Prop := X ^ (a + 1) ∣ p - C c * X ^ a

theorem LeadTerm.of_coeff {p : Rp} {a : ℕ} {c : ZMod 5}
    (h : ∀ d ≤ a, p.coeff d = if d = a then c else 0) : LeadTerm p a c := by
  rw [LeadTerm, X_pow_dvd_iff]
  intro d hd
  rw [coeff_sub, coeff_C_mul_X_pow, h d (by omega), sub_self]

theorem LeadTerm.natTrailingDegree {p : Rp} {a : ℕ} {c : ZMod 5} (h : LeadTerm p a c)
    (hc : c ≠ 0) : p ≠ 0 ∧ p.natTrailingDegree = a := by
  rw [LeadTerm, X_pow_dvd_iff] at h
  have hcoeff : ∀ d ≤ a, p.coeff d = if d = a then c else 0 := by
    intro d hd
    have := h d (by omega)
    rw [coeff_sub, coeff_C_mul_X_pow, sub_eq_zero] at this
    exact this
  have ha : p.coeff a = c := by rw [hcoeff a le_rfl, if_pos rfl]
  have hp : p ≠ 0 := fun h0 => hc (by rw [← ha, h0, coeff_zero])
  refine ⟨hp, le_antisymm (natTrailingDegree_le_of_ne_zero (by rw [ha]; exact hc)) ?_⟩
  exact le_natTrailingDegree hp fun m hm => by rw [hcoeff m hm.le, if_neg hm.ne]

/-- Model data → leading term. -/
theorem LeadTerm.of_trM {N M j n a : ℕ} {c : ZMod 5} (hN : N ≤ 36) (haN : a < N)
    (hM : n + j + 19 ≤ M) (h : ∀ d ≤ a, ((Mdl.trM N M j n).getD d 0 : ZMod 5) = if d = a then c else 0) :
    LeadTerm (trH (UH ^ j * vH ^ n)) a c :=
  LeadTerm.of_coeff fun d hd => by rw [trM_correct hN (by omega) hM, h d hd]

theorem tau_eq_trH (k : ℕ) : tau k = trH (UH ^ k * vH ^ 0) := by
  rw [pow_zero, mul_one]; rfl

/-- `Tr(U^j) = 0` for `j = 1, 2`: the model gives `Tr(U^j) ≡ 0 (mod u⁷)` and `degree_pE` gives
`v_u(Tr(U^j)) ≤ 3j` unless `Tr(U^j) = 0`. -/
theorem tau_zero_of_low {j : ℕ} (hj : (Mdl.trM 7 25 j 0) = [0, 0, 0, 0, 0, 0, 0]) (hj2 : j ≤ 2) :
    tau j = 0 := by
  by_contra hne
  obtain ⟨-, h3⟩ := (degree_pE j).2 hne
  have hle : (tau j).natTrailingDegree < 7 := by omega
  have hz : (tau j).coeff (tau j).natTrailingDegree = 0 := by
    have := trM_correct (N := 7) (M := 25) (j := j) (n := 0) (by norm_num) hle (by omega)
    rw [← tau_eq_trH, hj] at this
    rw [this]
    have h7 : ∀ d < 7, ([0, 0, 0, 0, 0, 0, 0] : List ℕ).getD d 0 = 0 := by decide
    rw [h7 _ hle, Nat.cast_zero]
  exact hne (coeff_natTrailingDegree_eq_zero.mp hz)

theorem tau_one : tau 1 = 0 := tau_zero_of_low Mdl.chk_tau12.1 (by norm_num)

theorem tau_two : tau 2 = 0 := tau_zero_of_low Mdl.chk_tau12.2 (by norm_num)

theorem lead_V5 (j : ℕ) (hj : j = 1 ∨ j = 2) :
    LeadTerm (trH (UH ^ j * vH ^ 5)) 1 (2 * j : ℕ) := by
  rcases hj with rfl | rfl
  · refine LeadTerm.of_trM (N := 2) (M := 30) (by norm_num) (by norm_num) (by norm_num) ?_
    intro d hd
    rw [Mdl.chk_V5.1]
    interval_cases d <;> rfl
  · refine LeadTerm.of_trM (N := 2) (M := 30) (by norm_num) (by norm_num) (by norm_num) ?_
    intro d hd
    rw [Mdl.chk_V5.2]
    interval_cases d <;> rfl

theorem lead_V25 (j : ℕ) (hj : j = 1 ∨ j = 2) : LeadTerm (trH (UH ^ j * vH ^ 25)) 5 1 := by
  rcases hj with rfl | rfl
  · refine LeadTerm.of_trM (N := 6) (M := 50) (by norm_num) (by norm_num) (by norm_num) ?_
    intro d hd
    rw [Mdl.chk_V25.1]
    interval_cases d <;> rfl
  · refine LeadTerm.of_trM (N := 6) (M := 50) (by norm_num) (by norm_num) (by norm_num) ?_
    intro d hd
    rw [Mdl.chk_V25.2]
    interval_cases d <;> rfl

theorem lead_V125 (j : ℕ) (hj : j = 1 ∨ j = 2) :
    LeadTerm (trH (UH ^ j * vH ^ 125)) 1 (2 * j : ℕ) := by
  rcases hj with rfl | rfl
  · refine LeadTerm.of_trM (N := 2) (M := 150) (by norm_num) (by norm_num) (by norm_num) ?_
    intro d hd
    rw [Mdl.chk_V125.1]
    interval_cases d <;> rfl
  · refine LeadTerm.of_trM (N := 2) (M := 150) (by norm_num) (by norm_num) (by norm_num) ?_
    intro d hd
    rw [Mdl.chk_V125.2]
    interval_cases d <;> rfl

theorem lead_low (s : ℕ) (hs : s < 25) (h34 : s % 5 = 3 ∨ s % 5 = 4) :
    ∃ c : ZMod 5, c ≠ 0 ∧ LeadTerm (tau s) (Mdl.lowA s) c := by
  obtain ⟨h0, hne⟩ := Mdl.chk_low s hs h34
  have ha : Mdl.lowA s < 13 := by unfold Mdl.lowA; split_ifs <;> norm_num
  refine ⟨((Mdl.trM 13 45 s 0).getD (Mdl.lowA s) 0 : ZMod 5), ?_, ?_⟩
  · rw [← cast_mod5]
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact hne (Nat.eq_zero_of_dvd_of_lt h (Nat.mod_lt _ (by norm_num)))
  · rw [tau_eq_trH]
    refine LeadTerm.of_trM (N := 13) (M := 45) (by norm_num) ha (by omega) ?_
    intro d hd
    rcases Nat.eq_or_lt_of_le hd with h | h
    · rw [if_pos h, h]
    · rw [if_neg h.ne, h0 d h, Nat.cast_zero]

/-! ### `(V²⁵ - V)² ∈ u · AH` -/

theorem frob_base : ∃ w : AH, (vH ^ 25 - vH) ^ 2 = uH * w := by
  set x := (vH ^ 25 - vH) ^ 2 with hx
  have hx' : x = vH ^ 50 - vH ^ 26 - vH ^ 26 + vH ^ 2 := by rw [hx]; ring
  have hcoeff : ∀ l, ((mbm x).coeff l).coeff 0 = 0 := by
    intro l
    by_cases hl : l < 20
    · have h50 := Rel_pow (N := 1) (by norm_num) 50 l hl 0 (by norm_num)
      have h26 := Rel_pow (N := 1) (by norm_num) 26 l hl 0 (by norm_num)
      have h2 := Rel_pow (N := 1) (by norm_num) 2 l hl 0 (by norm_num)
      have hF := congrArg (fun y : ℕ => (y : ZMod 5)) (Mdl.chk_F l hl)
      simp only [cast_mod5, Nat.cast_add, Nat.cast_mul, Nat.cast_zero] at hF
      rw [hx', mbm, map_add, map_sub, map_sub, ← mbm, ← mbm, ← mbm, coeff_add, coeff_sub,
        coeff_sub, coeff_add, coeff_sub, coeff_sub, h50, h26, h2]
      have h3 : ((3 : ℕ) : ZMod 5) = -2 := by decide
      rw [h3] at hF
      linear_combination hF
    · rw [mbm_coeff_eq_zero x (by omega), coeff_zero]
  have hdvd : C (X : Rp) ∣ mbm x := by
    rw [C_dvd_iff_dvd_coeff]
    intro l
    rw [X_dvd_iff]
    exact hcoeff l
  obtain ⟨q, hq⟩ := hdvd
  refine ⟨AdjoinRoot.mk Hpoly q, ?_⟩
  rw [← mk_modByMonicHom Hpoly_monic x]
  change AdjoinRoot.mk Hpoly (mbm x) = _
  rw [hq, map_mul, mk_C]
  rfl

end ConjRes.BoylanSwati.Core
