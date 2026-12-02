import ConjRes.BoylanSwati.Final

/-!
# Consequences of `boylanSwati_conj17`, and the link to the genuine Hecke operator

* `Ddeg_eq_tableII_of_final`: part (1) determines the degree function used in parts (2)–(4).
* `T19_delta_zero`, `T19_delta2_zero`: `T₁₉(Δ̃) = T₁₉(Δ̃²) = 0` (the values `D(1) = D(2) = -∞`).
* `reduce_iterate`, `reduce5_heckeT19_deltaPow`, `Nnil_eq_genuine`, `part1_genuine`: the operator
  `heckeT19` on `𝔽₅⟦q⟧` used in the statement is the reduction mod 5 of the genuine level-one Hecke
  operator `ConjRes.ModularHecke.heckeT 19` (defined from `ModularForm.trace`) acting on `Δ^k`,
  for all iterates; in particular `Nnil k` is the nilpotency index of the genuine `T₁₉` on `Δ^k` mod 5.
-/

namespace ConjRes.BoylanSwati


/-- (a) Part (1) pins down `Ddeg` (the degree function used in parts (2)-(4)). -/
theorem Ddeg_eq_tableII_of_final : ∀ k, 1 ≤ k → ¬ 5 ∣ k → Ddeg k = tableII k := by
  intro k hk h5
  obtain ⟨⟨P, hP⟩, huniq⟩ := boylanSwati_conj17.1 k hk h5
  have hex : ∃ P : Polynomial (ZMod 5), Polynomial.aeval deltaT P = heckeT19 (deltaT ^ k) :=
    ⟨P, hP⟩
  unfold Ddeg
  rw [dif_pos hex]
  exact huniq _ (Classical.choose_spec hex)

/-- The values at `k = 1, 2`: `T₁₉(Δ̃) = T₁₉(Δ̃²) = 0`. -/
theorem tableII_one : tableII 1 = ⊥ := by decide
theorem tableII_two : tableII 2 = ⊥ := by decide

theorem T19_delta_pow_zero_of_bot (k : ℕ) (hk : 1 ≤ k) (h5 : ¬ 5 ∣ k) (hb : tableII k = ⊥) :
    heckeT19 (deltaT ^ k) = 0 := by
  obtain ⟨⟨P, hP⟩, huniq⟩ := boylanSwati_conj17.1 k hk h5
  have h1 := huniq P hP
  rw [hb, Polynomial.degree_eq_bot] at h1
  rw [h1, map_zero] at hP
  exact hP.symm

theorem T19_delta_zero : heckeT19 deltaT = 0 := by
  simpa using T19_delta_pow_zero_of_bot 1 le_rfl (by norm_num) tableII_one

theorem T19_delta2_zero : heckeT19 (deltaT ^ 2) = 0 :=
  T19_delta_pow_zero_of_bot 2 (by norm_num) (by norm_num) tableII_two

/-- `tableII k = ⊥` only at `k = 1, 2` (on `k ≥ 1`). -/
theorem tableII_ne_bot (k : ℕ) (hk : 3 ≤ k) : tableII k ≠ ⊥ := by
  unfold tableII
  rw [if_neg (by omega)]
  dsimp only
  split_ifs <;> simp

section bridge
open ConjRes.ModularBridge ConjRes.ModularHecke UpperHalfPlane ModularForm PowerSeries
open scoped MatrixGroups ModularForm

/-- Integer `T19` on `Z[[q]]` in weight `w` with `e = w - 1`. -/
noncomputable def T19Z (e : ℕ) (G : PowerSeries ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => coeff (19 * n) G + 19 ^ e * if 19 ∣ n then coeff (n / 19) G else 0

theorem qExp_heckeT19_of_int {w : ℤ} (e : ℕ) (he : w - 1 = (e : ℤ)) (f : ModularForm 𝒮ℒ w)
    (G : PowerSeries ℤ) (hG : qExpansion 1 f = PowerSeries.map (Int.castRingHom ℂ) G) :
    qExpansion 1 (heckeT 19 f) = PowerSeries.map (Int.castRingHom ℂ) (T19Z e G) := by
  ext n
  rw [heckeT19_qExpansion_coeff, he, zpow_natCast, hG]
  simp only [coeff_map, T19Z, coeff_mk]
  split_ifs <;> simp

theorem map_T19Z_of_odd (e : ℕ) (he : Odd e) (G : PowerSeries ℤ) :
    PowerSeries.map (Int.castRingHom (ZMod 5)) (T19Z e G) =
      heckeT19 (PowerSeries.map (Int.castRingHom (ZMod 5)) G) := by
  have h19 : (19 : ZMod 5) ^ e = -1 := by
    have : (19 : ZMod 5) = -1 := by decide
    rw [this, he.neg_one_pow]
  ext n
  rw [coeff_map, T19Z, coeff_mk, heckeT19, coeff_mk]
  split_ifs with h
  · simp only [map_add, map_mul, map_pow, coeff_map, eq_intCast, Int.cast_ofNat, h19]
    ring
  · simp [coeff_map]

/-- **Iterates**: for `k ≥ 1` and every `u`, the `q`-expansion of the genuine `T19^u(Delta^k)` is
integral and reduces mod 5 to `heckeT19^[u] (deltaT ^ k)`. -/
theorem reduce_iterate (k : ℕ) (hk : 1 ≤ k) : ∀ u : ℕ, ∃ G : PowerSeries ℤ,
    qExpansion 1 ((heckeT 19)^[u] (deltaMF.pow k)) = PowerSeries.map (Int.castRingHom ℂ) G ∧
    PowerSeries.map (Int.castRingHom (ZMod 5)) G = heckeT19^[u] (deltaT ^ k) := by
  intro u
  induction u with
  | zero =>
    exact ⟨deltaZ ^ k, qExpansion_deltaMF_pow k, by rw [map_pow, map_deltaZ_zmod5]; rfl⟩
  | succ u ih =>
    obtain ⟨G, hG1, hG2⟩ := ih
    refine ⟨T19Z (12 * k - 1) G, ?_, ?_⟩
    · rw [Function.iterate_succ_apply']
      exact qExp_heckeT19_of_int (12 * k - 1) (by omega) _ G hG1
    · rw [Function.iterate_succ_apply', map_T19Z_of_odd _ ⟨6 * k - 1, by omega⟩, hG2]

/-- `u = 1`: `reduce5 (qExpansion (T19 Delta^k)) = heckeT19 (deltaT ^ k)` (with `reduce5` of
`ConjRes.ModularBridge`). -/
theorem reduce5_heckeT19_deltaPow (k : ℕ) (hk : 1 ≤ k) :
    ∃ h : qExpansion 1 (heckeT 19 (deltaMF.pow k)) ∈ intSeries,
      reduce5 ⟨_, h⟩ = heckeT19 (deltaT ^ k) := by
  obtain ⟨G, hG1, hG2⟩ := reduce_iterate k hk 1
  simp only [Function.iterate_one] at hG1 hG2
  have hmem : qExpansion 1 (heckeT 19 (deltaMF.pow k)) ∈ intSeries :=
    RingHom.mem_range.mpr ⟨G, hG1.symm⟩
  exact ⟨hmem, (reduce5_eq _ hmem G hG1.symm).trans hG2⟩

/-- `Nnil k` is the nilpotency index of the genuine `T19` on `Delta^k` mod 5. -/
theorem Nnil_eq_genuine (k : ℕ) (hk : 1 ≤ k) :
    Nnil k = sInf {u : ℕ | 1 ≤ u ∧ ∃ G : PowerSeries ℤ,
      qExpansion 1 ((heckeT 19)^[u] (deltaMF.pow k)) = PowerSeries.map (Int.castRingHom ℂ) G ∧
      PowerSeries.map (Int.castRingHom (ZMod 5)) G = 0} := by
  unfold Nnil
  congr 1
  ext u
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨G, hG1, hG2⟩ := reduce_iterate k hk u
    exact ⟨h1, G, hG1, hG2.trans h2⟩
  · rintro ⟨h1, G, hG1, hG2⟩
    obtain ⟨G', hG1', hG2'⟩ := reduce_iterate k hk u
    have : G = G' := PowerSeries.map_injective _ Int.cast_injective (hG1.symm.trans hG1')
    subst this
    exact ⟨h1, hG2'.symm.trans hG2⟩

/-- Part (1) restated with the genuine operator. -/
theorem part1_genuine (k : ℕ) (hk : 1 ≤ k) (h5 : ¬ 5 ∣ k) :
    ∃ G : PowerSeries ℤ,
      qExpansion 1 (heckeT 19 (deltaMF.pow k)) = PowerSeries.map (Int.castRingHom ℂ) G ∧
      ∃ P : Polynomial (ZMod 5),
        Polynomial.aeval deltaT P = PowerSeries.map (Int.castRingHom (ZMod 5)) G ∧
        P.degree = tableII k := by
  obtain ⟨G, hG1, hG2⟩ := reduce_iterate k hk 1
  simp only [Function.iterate_one] at hG1 hG2
  obtain ⟨⟨P, hP⟩, huniq⟩ := boylanSwati_conj17.1 k hk h5
  exact ⟨G, hG1, P, hP.trans hG2.symm, huniq P hP⟩

end bridge


end ConjRes.BoylanSwati
