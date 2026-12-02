import ConjRes.BoylanSwati.Defs
import ConjRes.BoylanSwati.CertCore
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.ZMod.Basic

/-!
# The true degree function `D₁₉` and the Table II sanity certificate

* `deltaT`, `heckeT19`, `Ddeg` : `Δ̃ ∈ 𝔽₅⟦q⟧`, the Hecke operator `T₁₉` on `𝔽₅⟦q⟧` for
  weights `≡ 0 (mod 12)`, and the **true** degree function `D₁₉(k,5) = deg_{Δ̃}(Δ̃^k | T₁₉)`
  (`⊥` if `T₁₉(Δ̃^k)` is not a polynomial in `Δ̃`; it always is, see `boylanSwati_part1` in
  `ConjRes.BoylanSwati.Final`). `Ddeg` is noncomputable; part (1) of Conjecture 1.7 is the
  statement `TableII Ddeg`, proved as `tableII_Ddeg` in `ConjRes.BoylanSwati.Final`.
* `D19trunc k`: the degree computed by the kernel certificate `Cert.checkAll_eq_true` from
  `Δ̃^k` mod `(5, q^2471)`, i.e. from `T₁₉(Δ̃^k)` mod `(5, q^131)` (see
  `ConjRes.BoylanSwati.CertCore` for the algorithm).
* `tIIc_eq_tableII`: the core-only copy `Cert.tIIc` of Table II equals `tableII`.
* `tableII_certificate`: for `1 ≤ k ≤ 130`, `5 ∤ k`, `D19trunc k = tableII k`, and the
  elimination remainder vanishes (so `T₁₉(Δ̃^k) mod q^131` is a polynomial of degree `< k` in `Δ̃`).
  This certificate is not used in the proof of part (1). No theorem here identifies
  `D19trunc k` with `Ddeg k` directly (that would need a correctness proof of the packed
  arithmetic); for `5 ∤ k ≤ 130` both equal `tableII k`, by this certificate and by
  `tableII_Ddeg`.
-/

namespace ConjRes.BoylanSwati

open PowerSeries

/-! ### Definitions -/

/-- `∏_{i ≥ 1} (1 - q^{k i})` over any commutative ring, coefficientwise. -/
noncomputable def etaProd (R : Type*) [CommRing R] (k : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n => coeff n (∏ i ∈ Finset.range n, (1 - X ^ (k * (i + 1)) : PowerSeries R))

/-- `Δ̃ = q ∏ (1 - qⁿ)²⁴ ∈ 𝔽₅⟦q⟧`. -/
noncomputable def deltaT : PowerSeries (ZMod 5) := X * etaProd (ZMod 5) 1 ^ 24

/-- `T₁₉` on `𝔽₅⟦q⟧` for weights `≡ 0 mod 12`: `c(n) ↦ c(19n) - c(n/19)`
(`f | T_ℓ = Σ (c(ℓn) + ℓ^{w-1} c(n/ℓ)) qⁿ` and `19^{12k-1} ≡ -1 (mod 5)`). -/
noncomputable def heckeT19 (f : PowerSeries (ZMod 5)) : PowerSeries (ZMod 5) :=
  PowerSeries.mk fun n => coeff (19 * n) f - if 19 ∣ n then coeff (n / 19) f else 0

/-- The true degree function `D₁₉(k,5)`: the `Δ̃`-degree of `Δ̃^k | T₁₉` (`⊥ = -∞`). -/
noncomputable def Ddeg (k : ℕ) : WithBot ℕ :=
  open Classical in
  if h : ∃ P : Polynomial (ZMod 5), Polynomial.aeval deltaT P = heckeT19 (deltaT ^ k)
  then (Classical.choose h).degree else ⊥

/-! ### The computed (truncated) degree -/

/-- The degree of `T₁₉(Δ̃^k)` as a polynomial in `Δ̃`, computed from the expansions mod
`(5, q^131)` (for `1 ≤ k ≤ 130`; see `ConjRes.BoylanSwati.CertCore`). -/
def D19trunc (k : ℕ) : WithBot ℕ := (Cert.resultFor Cert.Pprec Cert.pw130 (k - 1)).2

/-- The elimination remainder for `k` (zero iff `T₁₉(Δ̃^k) mod q^131` is a polynomial in `Δ̃` of
degree `< k`). -/
def remTrunc (k : ℕ) : ℕ := (Cert.resultFor Cert.Pprec Cert.pw130 (k - 1)).1

/-! ### `Cert.tIIc = tableII` -/

theorem v5_eq_padicValNat : ∀ f n : ℕ, n ≤ f → Cert.v5 f n = padicValNat 5 n := by
  intro f
  induction f with
  | zero =>
    intro n hn
    have : n = 0 := by omega
    subst this
    simp [Cert.v5]
  | succ f ih =>
    intro n hn
    by_cases h : n ≠ 0 ∧ n % 5 = 0
    · have e : Cert.v5 (f + 1) n = Cert.v5 f (n / 5) + 1 := by
        simp only [Cert.v5, h, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      rw [e, ih (n / 5) (by omega)]
      have hn5 : n = 5 * (n / 5) := by omega
      have hq : n / 5 ≠ 0 := by omega
      conv_rhs => rw [hn5]
      rw [padicValNat.mul (by norm_num) hq, padicValNat_self]
      ring
    · have e : Cert.v5 (f + 1) n = 0 := by
        simp only [Cert.v5]
        rw [ite_eq_right h]
      rw [e]
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp
      · have : ¬ 5 ∣ n := by omega
        rw [padicValNat.eq_zero_of_not_dvd this]

theorem tIIc_eq_tableII (k : ℕ) : (Cert.tIIc k : WithBot ℕ) = tableII k := by
  unfold Cert.tIIc tableII
  rw [v5_eq_padicValNat k (k - k % 5) (Nat.sub_le _ _)]
  split_ifs <;> rfl

/-! ### The certificate -/

theorem checkOne_of_le (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ 130) :
    Cert.checkOne Cert.pw130 (k - 1) = true := by
  have h := Cert.checkAll_eq_true
  unfold Cert.checkAll at h
  rw [List.all_eq_true] at h
  exact h (k - 1) (List.mem_range.mpr (by simp [Cert.Kmax]; omega))

/-- **Sanity certificate for Table II** (kernel computation, `decide +kernel`): for
`1 ≤ k ≤ 130`, the expansion of `T₁₉(Δ̃^k)` mod `(5, q^131)` is a polynomial of degree `< k` in
`Δ̃` (zero remainder), and for `5 ∤ k` its degree is the Table II value. This checks the
transcription of Table II (all branches: `v₅(k - j) = 1, 2, 3`, `k ≡ 13, 14 (mod 25)`), but it is
not a proof of part (1) (see the module docstring). -/
theorem tableII_certificate (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ 130) :
    remTrunc k = 0 ∧ (¬ 5 ∣ k → D19trunc k = tableII k) := by
  have h := checkOne_of_le k hk1 hk
  unfold Cert.checkOne at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  have hk' : k - 1 + 1 = k := by omega
  rw [hk'] at h2
  refine ⟨h1, fun h5 => ?_⟩
  rcases h2 with h2 | h2
  · exact absurd (Nat.dvd_of_mod_eq_zero h2) h5
  · unfold D19trunc
    rw [← tIIc_eq_tableII]
    exact h2

/-- The hypothesis `TableII` is satisfiable (so `boylanSwati_parts_2_3`, which is stated for
every `D`, is not vacuous): `tableII` itself satisfies it. For the true degree function it is
proved as `tableII_Ddeg` in `ConjRes.BoylanSwati.Final`. -/
theorem tableII_satisfies_TableII : TableII tableII := fun _ _ _ => rfl

end ConjRes.BoylanSwati
