# Lean 4 formalization

Lean 4 **v4.35.0** with Mathlib **v4.35.0** (pinned in `lean-toolchain`, `lakefile.toml` and `lake-manifest.json`).

This project formalizes the results of this repository, with the numbering of their PROOF.md files.

**Result 1** ([results/blazek-dvorakova-pelantova-reflection-spectrum/](../results/blazek-dvorakova-pelantova-reflection-spectrum/), [PROOF.md](../results/blazek-dvorakova-pelantova-reflection-spectrum/PROOF.md)):

* Blažek–Dvořáková–Pelantová's Conjecture 35 is false, even for binary, recurrent, 3-automatic words of linear complexity (Theorems A and B, Corollary 1).
* The set of limits of $`r(n)/\mathcal C(n)`$ over aperiodic words over finite alphabets is exactly $`[\tfrac12,1]`$, and every value is attained by a binary, recurrent, aperiodic word (Corollary 2.3, Theorem C, Corollary 2).

**Result 2** ([results/boylan-swati-hecke-nilpotency-mod5/](../results/boylan-swati-hecke-nilpotency-mod5/), [PROOF.md](../results/boylan-swati-hecke-nilpotency-mod5/PROOF.md)):

* Boylan–Swati's Conjecture 1.7 holds: all four parts, for every $`k\ge1`$ with $`5\nmid k`$, with no hypotheses (Theorem; Lemmas 1.1, 1.2, 2.1 and the lemmas of Sections 3–7).

Everything below is in the namespace `ConjRes`.

## Result 1: definitions

The basic definitions are in [`ConjRes/Reflection/Basic.lean`](ConjRes/Reflection/Basic.lean) and are shared by all result-1 modules (`Refl` and `Pal` are added in `ConjRes/ReflectionX/Basics.lean`).

| Lean | Meaning |
|---|---|
| `factor u n i : Fin n → α` | the factor of length `n` of `u : ℕ → α` at position `i` |
| `Fac u n` | `Set.range (factor u n)`, the set of factors of length `n` |
| `C u n` | `Nat.card (Fac u n)`, the factor complexity |
| `rev w` | `w ∘ Fin.rev`, the reversal of a finite word `w : Fin n → α` |
| `reflSetoid u n` | the relation on `Fac u n`: `b.val = a.val ∨ b.val = rev a.val` |
| `r u n` | `Nat.card (Quotient (reflSetoid u n))`, the reflection complexity |
| `ReflectionX.Refl u n`, `ReflectionX.Pal u n` | the numbers of factors of length `n` whose reversal is a factor, and of palindromic factors of length `n` |
| `aperiodic u` | `¬ ∃ N p, 0 < p ∧ ∀ i ≥ N, u (i+p) = u i` |
| `BDPConjecture35` | `∀ (α : Type) [Fintype α] (u : ℕ → α), aperiodic u → ∀ L : ℝ, Tendsto (fun n => (r u n : ℝ) / C u n) atTop (𝓝 L) → L = 1/2 ∨ L = 1` |

## Result 1: theorems

### General bounds: `ConjRes.ReflectionX` ([`ConjRes/ReflectionX/Basics.lean`](ConjRes/ReflectionX/Basics.lean), 1 file, 424 lines)

| Lean name | Statement | PROOF.md |
|---|---|---|
| `two_mul_r_add_Refl` | `(Fac u n).Finite → 2 * r u n + Refl u n = 2 * C u n + Pal u n` | Lemma 2.1 ([ACLSS25, Lemma 8]) |
| `C_le_two_mul_r` | `C u n ≤ 2 * r u n` (every word, every `n`) | Proposition 2.2 ([ACLSS25, Theorem 9]) |
| `r_le_C` | `r u n ≤ C u n` (every word, every `n`) | Proposition 2.2 |
| `limit_mem_Icc` | `[Finite α] (u : ℕ → α) (L : ℝ) : Tendsto (fun n => (r u n : ℝ) / C u n) atTop (𝓝 L) → 1/2 ≤ L ∧ L ≤ 1` | Corollary 2.3 |
| `limit_mem_Icc_fintype` | the same for `(β : Type) [Fintype β] (u : ℕ → β)`, the binders of `BDPConjecture35` | Corollary 2.3 |
| `not_limit_mem_Icc_unrestricted` | `¬ ∀ (u : ℕ → ℕ) (L : ℝ), Tendsto (fun n => (r u n : ℝ) / C u n) atTop (𝓝 L) → 1/2 ≤ L ∧ L ≤ 1` | remark after Corollary 2.3 |

The bounds `C_le_two_mul_r` and `r_le_C` are stated for every word. When `Fac u n` is infinite, `Nat.card` gives `C u n = r u n = 0`, so they hold trivially there; the same convention makes the ratio `0` for `u = id : ℕ → ℕ`, which is why a finite alphabet is needed in `limit_mem_Icc`.

### Theorem A: `ConjRes.Reflection` ([`ConjRes/Reflection/`](ConjRes/Reflection/), 16 files, 1,582 lines)

`x : ℕ → Fin 3` is defined by `x 0 = 0` and `x i = digit (x (i/3)) (i % 3)` for `i ≠ 0`, where `digit a d` is the letter at position `d` of the image of `a` under $`0\mapsto001`$, $`1\mapsto211`$, $`2\mapsto222`$.

| Lean name | Statement |
|---|---|
| `phi_images` | `phi 0 = [0,0,1] ∧ phi 1 = [2,1,1] ∧ phi 2 = [2,2,2]` |
| `x_fixed` | `[x (3*i), x (3*i+1), x (3*i+2)] = phi (x i)` |
| `x_unique` | `u 0 = 0 → (∀ i d, u (3*i+d.val) = digit (u i) d) → u = x` |
| `factor_complexity` | `1 ≤ n → C x n = 4*n - 1` |
| `reflection_complexity` | `8 ≤ n → r x n = 3*n` |
| `x_aperiodic` | `aperiodic x` |
| `ratio_limit` | `Tendsto (fun n => (r x n : ℝ) / C x n) atTop (𝓝 (3/4))` |
| `not_BDPConjecture35` | `¬ BDPConjecture35` (witness `x` over `Fin 3`) |

### Theorem B: `ConjRes.Reflection23` ([`ConjRes/Reflection23/`](ConjRes/Reflection23/), 8 files, 752 lines)

`z : ℕ → Fin 2` is `z i = pi (x i)`, where `pi` sends $`0,2\mapsto0`$ and $`1\mapsto1`$. `read id w` is the number with base-3 digits `w`, most significant digit first.

| Lean name | Statement |
|---|---|
| `pi_images` | `pi 0 = 0 ∧ pi 1 = 1 ∧ pi 2 = 0` |
| `z_digits` | `z (read id w) = 1 ↔ ∃ a b : List Digit, w = a ++ 2 :: b ∧ (∀ k ∈ a, k ≠ 2) ∧ (∀ k ∈ b, k ≠ 0)`, for every list `w` of base-3 digits (leading zeros allowed) |
| `z_recurrent` | `∀ n i B, ∃ j ≥ B, factor z n j = factor z n i` |
| `z_aperiodic` | `aperiodic z` |
| `factor_complexity` | `7 ≤ n → C z n = 4*n - 5` |
| `reflection_complexity` | `8 ≤ n → r z n = 3*n - 4` |
| `ratio_limit` | `Tendsto (fun n => (r z n : ℝ) / C z n) atTop (𝓝 (3/4))` |
| `not_BDPConjecture35` | `¬ BDPConjecture35` (witness `z` over `Fin 2`) |
| `bounded_complexity_of_period` | `0 < p → (∀ i ≥ N, u (i+p) = u i) → C u n ≤ N+p` (Lemma 2.4) |

`z_recurrent` is derived from the private lemma `prefix_copy` in `Theorem2.lean`, which proves `x (3^t + k) = x k` for `k < 3^t`.

### Theorem C and the limit set: `ConjRes.Spectrum` ([`ConjRes/Spectrum/`](ConjRes/Spectrum/), 5 files, 734 lines)

`seq P : ℕ → Fin 2` is the word $`\mathbf y_P`$ of PROOF.md, Section 4.2 (the characteristic word of `marks P`), and `selected a` is the set $`P_a=\{d:\lfloor ad\rfloor\lt\lfloor a(d+1)\rfloor\}`$.

| Lean name | Statement | PROOF.md |
|---|---|---|
| `seq_recurrent` | `∀ n i B, ∃ j ≥ B, factor (seq P) n j = factor (seq P) n i` | Lemma 4.6 |
| `seq_aperiodic` | `aperiodic (seq P)` | Lemma 4.8 |
| `complexity_bounds` | with `A = (params t Set.univ).card`, `B = (params t P).card`, `u = seq P`: `A+B ≤ C u (t+3) ∧ C u (t+3) ≤ A+B+16*(t+4) ∧ A ≤ r u (t+3) ∧ r u (t+3) ≤ A+16*(t+4)` | Proposition 4.10 |
| `selected_count` | `0 ≤ a → a ≤ 1 → Nat.count (· ∈ selected a) k = ⌊a*k⌋₊` | Lemma 4.11 |
| `selected_bounds` | for `0 ≤ a ≤ 1`, with `A`, `B` as above for `P = selected a` (as reals): `B ≤ a*A ∧ a*A ≤ B+t` | Lemma 4.12 |
| `seq_ratio_limit` | `0 ≤ a → a ≤ 1 → Tendsto (fun n => (r (seq (selected a)) n : ℝ) / C (seq (selected a)) n) atTop (𝓝 (1/(1+a)))` | Proposition 4.13 |
| `spectrum_surj_recurrent` | `1/2 ≤ L → L ≤ 1 → ∃ u : ℕ → Fin 2, aperiodic u ∧ (∀ n i B, ∃ j ≥ B, factor u n j = factor u n i) ∧ Tendsto (fun n => (r u n : ℝ) / C u n) atTop (𝓝 L)` | Theorem C |
| `spectrum_surj` | `1/2 ≤ L → L ≤ 1 → ∃ u : ℕ → Fin 2, aperiodic u ∧ Tendsto (fun n => (r u n : ℝ) / C u n) atTop (𝓝 L)` | Theorem C |
| `limit_set_eq_finite`, `limit_set_eq`, `limit_set_eq_recurrent` | see below | Corollary 2 |

```lean
theorem limit_set_eq_finite :
    {L : ℝ | ∃ (α : Type) (_ : Finite α) (u : ℕ → α), aperiodic u ∧
      Tendsto (fun n => (r u n : ℝ) / C u n) atTop (𝓝 L)} = Set.Icc (1/2) 1

theorem limit_set_eq :
    {L : ℝ | ∃ u : ℕ → Fin 2, aperiodic u ∧
      Tendsto (fun n => (r u n : ℝ) / C u n) atTop (𝓝 L)} = Set.Icc (1/2) 1

theorem limit_set_eq_recurrent :
    {L : ℝ | ∃ u : ℕ → Fin 2, aperiodic u ∧
      (∀ n i B, ∃ j ≥ B, factor u n j = factor u n i) ∧
      Tendsto (fun n => (r u n : ℝ) / C u n) atTop (𝓝 L)} = Set.Icc (1/2) 1
```

The supporting lemmas named in Section 4 of PROOF.md (`schedule`, `block_bounds`, `prefix_stable`, `marks_prefix`, `window_right`, `triple_occurs`, `split_window`, `language_cover`, `reverse_window`, `triple_unique`, `partial_mem_fringe`, `cover_estimate`, `ideal_card`, `params_count`, `all_count_twice`, …) are in `Blocks.lean`, `Patterns.lean`, `Counting.lean` and `Density.lean`.

## Result 2: definitions

The definitions of the statement are in [`ConjRes/BoylanSwati/Certificate.lean`](ConjRes/BoylanSwati/Certificate.lean), [`ConjRes/BoylanSwati/Defs.lean`](ConjRes/BoylanSwati/Defs.lean), [`ConjRes/BoylanSwati/ModEq.lean`](ConjRes/BoylanSwati/ModEq.lean) and [`ConjRes/BoylanSwati/Part4/Main.lean`](ConjRes/BoylanSwati/Part4/Main.lean) (namespace `ConjRes.BoylanSwati`); the level-one Hecke operator is in [`ConjRes/ModularHecke/Defs.lean`](ConjRes/ModularHecke/Defs.lean). `⊥ : WithBot ℕ` plays the role of $`-\infty=\deg0`$.

| Lean | Meaning |
|---|---|
| `deltaT : PowerSeries (ZMod 5)` | `X * etaProd (ZMod 5) 1 ^ 24`, i.e. $`\widetilde\Delta=q\prod_{n\ge1}(1-q^n)^{24}`$ over $`\mathbb F_5`$ |
| `heckeT19 f` | `PowerSeries.mk fun n => coeff (19 * n) f - if 19 ∣ n then coeff (n / 19) f else 0`, the operator $`T_{19}`$ modulo 5 on forms of weight $`\equiv0\pmod{12}`$ |
| `Ddeg k : WithBot ℕ` | `(Classical.choose h).degree` if `h : ∃ P : Polynomial (ZMod 5), Polynomial.aeval deltaT P = heckeT19 (deltaT ^ k)`, and `⊥` otherwise: the degree $`D_{19}(k,5)`$ of $`\widetilde\Delta^k\mid T_{19}`$ in $`\widetilde\Delta`$ |
| `tableII k : WithBot ℕ` | Table 2: `⊥` for `k = 1, 2`; for `k % 5 ∈ {1, 2}`, with `t = padicValNat 5 (k - k % 5)`, `k - (5^t + 1)/3` if `t` is odd and `k - (5^t + 5)/3` if `t` is even; otherwise `k - 3` if `k % 25 = 13`, `k - 4` if `k % 25 = 14`, and `k - 2` |
| `TableII D` | `∀ k, 1 ≤ k → ¬ 5 ∣ k → D k = tableII k` |
| `Dprime D : WithBot ℕ → WithBot ℕ` | `⊥ ↦ ⊥`; `k ↦ ⊥` if `D k = ⊥`, `d - 1` if `D k = d` with `5 ∣ d`, and `d` otherwise |
| `Sprime D k` | `sInf {t \| 1 ≤ t ∧ (Dprime D)^[t] k = ⊥}`, i.e. $`S'_{19}(k,5)`$ for `D = Ddeg` |
| `cS D t` | `Sprime D (5 ^ t + 1) - 1`, the $`c_t`$ of part (2) |
| `Nnil k` | `sInf {u \| 1 ≤ u ∧ heckeT19^[u] (deltaT ^ k) = 0}`, the index of nilpotency $`N_{19}(\widetilde\Delta^k,5)`$ |
| `eRows`, `eCoef i j`, `modEq19` | the coefficients $`e_{ij}`$ of the level-19 modular polynomial $`E`$ modulo 5 (PROOF.md, Section 1), and $`E\in\mathbb F_5[X][Y]`$ |
| `ModEq19Prop` | `∑ j ∈ range 21, ∑ i ∈ range 21, (eCoef i j : ZMod 5) • (deltaT ^ i * deltaT19 ^ j) = 0`, with `deltaT19` $`=\widetilde\Delta(q^{19})`$ (Lemma 1.1) |
| `HeckeTraceHyp` | `∀ k, 1 ≤ k → heckeT19 (deltaT ^ k) = -Polynomial.aeval deltaT (Algebra.trace (Polynomial (ZMod 5)) (AdjoinRoot modEq19) (AdjoinRoot.root modEq19 ^ k))` (Lemma 2.1) |
| `ModularHecke.heckeT p f` | `ModularForm.trace 𝒮ℒ (ModularForm.translate f (gR p))` with `gR p` $`=\mathrm{diag}(p,1)`$: the level-one Hecke operator $`T_p`$ on `ModularForm 𝒮ℒ k` |

## Result 2: theorems

### The conjecture: `ConjRes.BoylanSwati` ([`ConjRes/BoylanSwati/`](ConjRes/BoylanSwati/), 34 files, 5,821 lines; with [`ConjRes/ModularHecke/`](ConjRes/ModularHecke/), 5 files, 590 lines, and [`ConjRes/ModularBridge/`](ConjRes/ModularBridge/), 6 files, 653 lines)

```lean
theorem boylanSwati_conj17 :
    -- part (1)
    (∀ k : ℕ, 1 ≤ k → ¬ 5 ∣ k →
      (∃ P : Polynomial (ZMod 5), Polynomial.aeval deltaT P = heckeT19 (deltaT ^ k)) ∧
        ∀ P : Polynomial (ZMod 5), Polynomial.aeval deltaT P = heckeT19 (deltaT ^ k) →
          P.degree = tableII k) ∧
    -- the iteration defining `S'` terminates
    (∀ k : ℕ, 1 ≤ k → ¬ 5 ∣ k →
      1 ≤ Sprime Ddeg k ∧ (Dprime Ddeg)^[Sprime Ddeg k] (k : WithBot ℕ) = ⊥) ∧
    -- part (2)
    (cS Ddeg 0 = 0 ∧ cS Ddeg 1 = 2 ∧
      ∀ i, 2 ≤ i → cS Ddeg i = 3 * cS Ddeg (i - 1) + 2 * cS Ddeg (i - 2)) ∧
    (∀ k : ℕ, 1 ≤ k → ¬ 5 ∣ k →
      Sprime Ddeg k = Sprime Ddeg ((Nat.digits 5 k).getD 0 0 + 5 * (Nat.digits 5 k).getD 1 0) +
        ∑ i ∈ Finset.range (Nat.digits 5 k).length,
          if 2 ≤ i then (Nat.digits 5 k).getD i 0 * cS Ddeg i else 0) ∧
    -- part (3)
    (∀ k : ℕ, 1 ≤ k → ¬ 5 ∣ k →
      (Sprime Ddeg k : ℝ) ≤ 15 * (k : ℝ) ^ Real.logb 5 ((3 + Real.sqrt 17) / 2)) ∧
    -- part (4)
    (∀ k : ℕ, 1 ≤ k → ¬ 5 ∣ k →
      1 ≤ Nnil k ∧ Nnil k ≤ Sprime Ddeg k ∧ heckeT19^[Nnil k] (deltaT ^ k) = 0)
```

| Lean name | Statement | PROOF.md |
|---|---|---|
| `boylanSwati_conj17` | above: all four parts, no hypotheses | Theorem |
| `boylanSwati_part1` | `1 ≤ k → ¬ 5 ∣ k →` part (1) for `k` (existence of the polynomial, and every such polynomial has degree `tableII k`) | Theorem (1), Section 4 |
| `modEq19_holds` | `ModEq19Prop` | Lemma 1.1 |
| `heckeTraceHyp_holds` | `HeckeTraceHyp` | Lemma 2.1 |
| `tableII_Ddeg` | `TableII Ddeg` | Section 4 |
| `part3_sharp` | `TableII D → ((5 ^ t + 1 : ℕ) : ℝ) ^ alpha ≤ 2 * rho * (Sprime D (5 ^ t + 1) : ℝ)` | Section 6 |
| `boylanSwati_parts_2_3` | parts (2), (3) and termination for every `D` with `TableII D` | Sections 5–6 |
| `Modular.esymmIdentity` | the elementary symmetric functions of the 20 conjugates `Modular.G τ` are $`\sum_a c_{r,a}E_4^{3(r-a)}\Delta^a`$ for `r ≤ 20` (`Modular.EsymmIdentity`) | Lemma 1.2 |
| `Modular.modEq19_of_esymm` | `EsymmIdentity → ModEq19Prop` | Section 1.3 |
| `Bridge.heckeTrace_of_modEq19` | `ModEq19Prop → HeckeTraceHyp` | Lemma 2.1 |
| `Core.pE_degree` | the trace of $`Y^k`$ in $`\mathbb F_5[X][Y]/(E)`$ has degree `tableII k` (`1 ≤ k`, `5 ∤ k`) | Sections 3–4 |
| `Core.frob_cong` | $`V^{5^t}\equiv V^{25}`$ or $`V^{125}\pmod{u^{12}}`$ in $`\mathbb F_5[u][V]/(H)`$, `2 ≤ t` | Lemma 3.1 |
| `step_spec`, `Sprime_eq_W`, `part2` | Lemma 5.1 and part (2) under `TableII D` | Section 5 |
| `W_le`, `part3` | $`W(n)\le9+6\,n^\alpha`$; $`S'(k)\le15\,k^\alpha`$ under `TableII D` | Section 6 |
| `Part4.lemma71`, `Part4.lemma72`, `Part4.support_pE`, `Part4.W_le_W_five_mul` | Lemmas 7.1–7.4 | Section 7 |
| `kill_W` | `HeckeTraceHyp → ∀ n, 1 ≤ n → heckeT19^[W n] (deltaT ^ n) = 0` | Section 7 |
| `tableII_certificate` | for `1 ≤ k ≤ 130`, `5 ∤ k`, the degree `D19trunc k`, computed in the kernel from truncated $`q`$-expansions by packed arithmetic that is not itself proved correct, equals `tableII k` (a consistency check of the table, not used in the proof) | Section 8.2 |

### The genuine Hecke operator

| Lean name | Statement | PROOF.md |
|---|---|---|
| `ModularHecke.heckeT_qExpansion_coeff` | `(qExpansion 1 (heckeT p f)).coeff n = (qExpansion 1 f).coeff (p * n) + (p : ℂ) ^ (k - 1) * if p ∣ n then (qExpansion 1 f).coeff (n / p) else 0` | Section 1.1 |
| `ModularBridge.qExpansion_discriminant` | `qExpansion 1 CuspForm.discriminant = PowerSeries.map (Int.castRingHom ℂ) deltaZ`, with `deltaZ` $`=q\prod_{n\ge1}(1-q^n)^{24}`$ over $`\mathbb Z`$ | Section 1.3 |
| `BoylanSwati.reduce_iterate` | `1 ≤ k → ∀ u, ∃ G : PowerSeries ℤ, qExpansion 1 ((heckeT 19)^[u] (deltaMF.pow k)) = PowerSeries.map (Int.castRingHom ℂ) G ∧ PowerSeries.map (Int.castRingHom (ZMod 5)) G = heckeT19^[u] (deltaT ^ k)` | Section 8.1 |
| `BoylanSwati.Nnil_eq_genuine` | `1 ≤ k → Nnil k = sInf {u \| 1 ≤ u ∧ ∃ G : PowerSeries ℤ, qExpansion 1 ((heckeT 19)^[u] (deltaMF.pow k)) = PowerSeries.map (Int.castRingHom ℂ) G ∧ PowerSeries.map (Int.castRingHom (ZMod 5)) G = 0}` | Section 8.1 |
| `BoylanSwati.part1_genuine` | `1 ≤ k → ¬ 5 ∣ k →` the $`q`$-expansion of `heckeT 19 (deltaMF.pow k)` is integral, and its reduction is `aeval deltaT P` for a polynomial `P` of degree `tableII k` | Section 8.1 |

Here `deltaMF.pow k` is $`\Delta^k`$ as a level-one modular form of weight $`12k`$, built from Mathlib's `CuspForm.discriminant`.

## Axiom audit

[`ProofAudit.lean`](ProofAudit.lean) is a default build target; it runs `#print axioms` on the main theorems. Output of `lake build`:

```text
'conjres_smoke' depends on axioms: [propext]
'ConjRes.Reflection.factor_complexity' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConjRes.Reflection.reflection_complexity' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConjRes.Reflection.x_aperiodic' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConjRes.Reflection.ratio_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConjRes.Reflection.not_BDPConjecture35' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConjRes.Reflection23.pi_images' depends on axioms: [propext]
'ConjRes.Reflection23.z_digits' depends on axioms: [propext, Quot.sound]
'ConjRes.Reflection23.z_recurrent' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConjRes.Reflection23.z_aperiodic' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConjRes.Reflection23.factor_complexity' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConjRes.Reflection23.reflection_complexity' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConjRes.Reflection23.ratio_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConjRes.Reflection23.not_BDPConjecture35' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConjRes.ReflectionX.two_mul_r_add_Refl' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConjRes.ReflectionX.C_le_two_mul_r' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConjRes.ReflectionX.r_le_C' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConjRes.ReflectionX.limit_mem_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConjRes.ReflectionX.limit_mem_Icc_fintype' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConjRes.ReflectionX.not_limit_mem_Icc_unrestricted' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConjRes.Spectrum.seq_ratio_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConjRes.Spectrum.spectrum_surj_recurrent' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConjRes.Spectrum.spectrum_surj' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConjRes.Spectrum.limit_set_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConjRes.Spectrum.limit_set_eq_recurrent' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConjRes.Spectrum.limit_set_eq_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConjRes.BoylanSwati.boylanSwati_conj17' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConjRes.BoylanSwati.boylanSwati_part1' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConjRes.BoylanSwati.modEq19_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConjRes.BoylanSwati.heckeTraceHyp_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConjRes.BoylanSwati.tableII_Ddeg' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConjRes.BoylanSwati.part3_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConjRes.ModularHecke.heckeT_qExpansion_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConjRes.ModularBridge.qExpansion_discriminant' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConjRes.BoylanSwati.part1_genuine' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConjRes.BoylanSwati.Nnil_eq_genuine' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConjRes.BoylanSwati.reduce_iterate' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Only the three standard axioms of Lean and Mathlib (or a subset of them) occur. The sources contain no `sorry`, `admit`, `native_decide`, `axiom` declarations, `implemented_by` or `extern`; finite certificates are checked by the kernel's `decide`. `conjres_smoke` (`(2 : ℕ) + 2 = 4`) only checks that the project and Mathlib build.

## Faithfulness of the formal statements

### Result 1

* **Words and alphabets.** A sequence is `u : ℕ → α`. `BDPConjecture35` quantifies over every `α : Type` with `[Fintype α]`, that is, over every finite alphabet, as in [ACLSS25] and [BDP26]. Refuting it for one finite alphabet refutes the conjecture as stated; `Reflection23.not_BDPConjecture35` does so with the binary witness `z : ℕ → Fin 2`. Its statement is the same `¬ BDPConjecture35`; the refutation of the reading of [BDP26] restricted to the binary alphabet is given by `Reflection23.z_aperiodic` and `Reflection23.ratio_limit`, which are stated for `z` (with `Reflection23.z_recurrent`, `Reflection23.z_digits` and `Reflection23.factor_complexity` for the further properties of Corollary 1).
* **Factors and factor complexity.** `factor u n i` is the window of length `n` at position `i`; `Fac u n` is the set of all such windows; `C u n` is the number of distinct factors of length `n` ($`\rho_{\mathbf x}(n)`$ in [ACLSS25], $`\mathcal C(n)`$ in [BDP26]).
* **Reflection complexity.** `reflSetoid u n` relates two factors `a`, `b` iff `b = a` or `b = rev a`, and `r u n` is the number of classes. A factor whose reversal is not a factor is a class by itself. This is [ACLSS25, Definitions 1 and 3] ($`u\sim_r v`$ iff $`v=u`$ or $`v=u^R`$, counted on the length-$`n`$ factors) and the classes $`\{w,w^R\}\cap\mathcal L_n(\mathbf u)`$ of [BDP26].
* **`Refl` and `Pal`** count the length-`n` factors whose reversal is also a factor, and the palindromic length-`n` factors ([ACLSS25, Section 3]).
* **Aperiodic** means not eventually periodic, as in [ACLSS25] and [BDP26].
* **The limit.** "The limit exists and equals $`L`$" is `Tendsto (fun n => (r u n : ℝ) / C u n) atTop (𝓝 L)`. Over a finite alphabet `C u n ≥ 1`, so the real division never divides by zero. `BDPConjecture35` is [BDP26, Section 6.3, Conjecture 35]: "If $`\mathbf u`$ is an aperiodic sequence such that $`L:=\lim_{n\to+\infty} r(n)/\mathcal C(n)`$ exists, then $`L=\frac12`$ or $`L=1`$."
* **The word `x`.** `x` is defined by a base-3 digit recursion, which is the output of a 3-state automaton reading the base-3 expansion most significant digit first; so `x` is 3-automatic by definition. `phi_images`, `x_fixed` and `x_unique` show that it is the fixed point of $`0\mapsto001`$, $`1\mapsto211`$, $`2\mapsto222`$ beginning with $`0`$.
* **Recurrent** is stated directly: `∀ n i B, ∃ j ≥ B, factor u n j = factor u n i`, that is, every factor occurs at positions beyond every bound, equivalently infinitely often.
* **3-automatic** is formalized for `z` through the explicit automaton description `z_digits` ($`\mathbf z[i]=1`$ iff the base-3 expansion of $`i`$ lies in $`\{0,1\}^*2\{1,2\}^*`$, with any number of leading zeros), not through a general library predicate for automatic sequences. **Linear complexity** is the exact formula `C z n = 4*n - 5`.
* **Theorem C and the limit set.** Binary means `Fin 2`. `spectrum_surj_recurrent` and `limit_set_eq_recurrent` include recurrence in the form above. `limit_set_eq_finite` quantifies over every `α : Type` with `Finite α`, that is, over every finite alphabet (every finite alphabet is in bijection with some `Fin k : Type`), and equates the set of limits with `Set.Icc (1/2) 1`; `limit_set_eq` and `limit_set_eq_recurrent` show that binary words, respectively binary recurrent words, already give the whole interval. The inclusion in $`[\tfrac12,1]`$ comes from `ReflectionX.limit_mem_Icc_fintype`, the reverse inclusion from `spectrum_surj` and `spectrum_surj_recurrent`.
* **Infinite alphabets.** In Lean, `Nat.card` of an infinite set is `0`. This never happens over a finite alphabet; `not_limit_mem_Icc_unrestricted` records that the finiteness hypothesis cannot be dropped from `limit_mem_Icc` in this formalization.

### Result 2

* **The source.** [BS], arXiv v3, §1.3.1, Conjecture 1.7; the journal version (Acta Arith. 224 (2026), §1.3.1) has the same Table 2, formulas and definitions, leaves the Table 2 statement unnumbered, numbers the remaining parts (i)–(iii), and states the hypothesis $`5\nmid k`$ in the preamble, so that it governs all parts (arXiv v3 states it at the start of part (1)). Every conjunct of `boylanSwati_conj17` that quantifies over `k` assumes `1 ≤ k` and `¬ 5 ∣ k`; the numbering (1)–(4) follows arXiv v3.
* **$`\widetilde\Delta`$.** `deltaT = X * etaProd (ZMod 5) 1 ^ 24` is the reduction modulo 5 of $`\Delta=q\prod_{n\ge1}(1-q^n)^{24}`$. `ModularBridge.qExpansion_discriminant` shows that Mathlib's `CuspForm.discriminant` has this integer $`q`$-expansion.
* **The Hecke operator.** [BS] define $`T_\ell`$ on $`q`$-expansions by $`f\mid T_\ell=\sum_n\bigl(c(\ell n)+\ell^{w-1}c(n/\ell)\bigr)q^n`$ for $`f`$ of weight $`w`$ (their (2.8)), and use $`T'_\ell`$, which equals $`T_\ell`$ when $`\ell\equiv-1\pmod p`$. For $`\ell=19`$, $`p=5`$ and $`w=12k`$, $`19^{w-1}\equiv-1\pmod5`$, which gives `heckeT19`. It is defined on all of $`\mathbb F_5[[q]]`$, but the statement applies it only to $`\widetilde\Delta^k`$ and its iterates, which all come from weight $`12k`$; there `reduce_iterate` identifies it with the reduction modulo 5 of the level-one Hecke operator `ModularHecke.heckeT 19` (the trace from $`\Gamma_0(19)`$ of the slash by $`\mathrm{diag}(19,1)`$, with the classical $`q`$-expansion formula `heckeT_qExpansion_coeff`).
* **The degree function.** `Ddeg k` is the degree of a polynomial $`P`$ with $`P(\widetilde\Delta)=T(\widetilde\Delta^k)`$, with `Polynomial.degree 0 = ⊥`. The choice of $`P`$ is irrelevant: part (1) of `boylanSwati_conj17` states that such a $`P`$ exists and that every such $`P`$ has degree `tableII k` (and `Core.aeval_deltaT_injective` shows that $`P`$ is unique).
* **Table 2 and $`v_5`$.** `tableII` transcribes Table 2. [BS] describe $`v_5(n)`$ as "the largest power of 5 dividing $`n`$"; the formulas need the exponent, which `tableII` uses (`padicValNat 5`). For $`k\equiv j\pmod5`$, $`j\in\{1,2\}`$, `k - k % 5` is $`k-j`$. The natural-number subtractions in `tableII` do not truncate for $`k\ge3`$. At $`k=1,2`$, where Table 2 would need $`v_5(0)`$, `tableII` is `⊥`, that is $`D(1)=D(2)=-\infty`$, i.e. $`T(\widetilde\Delta)=T(\widetilde\Delta^2)=0`$; part (1) proves this (`T19_delta_zero`, `T19_delta2_zero`). These values are also forced by the conjecture's own formulas ($`c_0=S'(2)-1=0`$ needs $`D(2)=-\infty`$; for $`t\ge2`$ the digit formula at $`k=5^t+1`$ gives $`S'(5^t+1)=S'(1)+c_t`$, which with $`c_t=S'(5^t+1)-1`$ needs $`S'(1)=1`$, i.e. $`D(1)=-\infty`$).
* **$`D'`$, $`S'`$ and the iteration.** `Dprime D` is $`D'`$, with $`D'(-\infty)=-\infty`$. [BS] define $`S'`$ through "the $`t`$-th iteration of $`D_\ell(k,p)`$", written $`D'^{(t)}_\ell(k,p)`$; the prime is missing in the text, and iterating $`D'`$ is what the notation and part (2) require (iterating $`D`$ would give $`c_2=3`$ instead of $`6`$). `Sprime` is an `sInf`, with `sInf ∅ = 0`, and `Dprime` uses truncated subtraction `d - 1`; neither convention is reached, since the second conjunct of `boylanSwati_conj17` proves $`1\le S'(k)`$ and $`D'^{(S'(k))}(k)=-\infty`$, and $`D(k)\ge1`$ for $`k\ge3`$, $`5\nmid k`$.
* **$`c_t`$ and the digit formula.** `cS D t = Sprime D (5 ^ t + 1) - 1`; $`5\nmid5^t+1`$ for every $`t`$, and $`S'(5^t+1)\ge1`$, so the subtraction does not truncate. `Nat.digits 5 k` lists the base-5 digits least significant first, so `(Nat.digits 5 k).getD i 0` is $`a_i`$, the first argument of `Sprime` is $`s=a_0+5a_1`$, and the sum over `i < (Nat.digits 5 k).length` with `2 ≤ i` is $`\sum_{i\ge2}a_ic_i`$.
* **Part (3).** $`S'(k)=O(k^\alpha)`$ is stated with an explicit constant, $`S'(k)\le15\,k^\alpha`$ in `ℝ`, with $`\alpha`$ = `Real.logb 5 ((3 + Real.sqrt 17) / 2)`.
* **Part (4).** `Nnil k` is an `sInf`, with `sInf ∅ = 0`; part (4) of `boylanSwati_conj17` proves $`1\le N(k)`$, $`T^{N(k)}(\widetilde\Delta^k)=0`$ and $`N(k)\le S'(k)`$, so the set is nonempty and $`N(k)`$ is its least element. `Nnil_eq_genuine` expresses $`N(k)`$ through the genuine $`T_{19}`$.
* **No hypotheses.** `ModEq19Prop`, `HeckeTraceHyp` and `Modular.EsymmIdentity` are intermediate propositions; all three are proved (`modEq19_holds`, `heckeTraceHyp_holds`, `Modular.esymmIdentity`), and `boylanSwati_conj17` has no hypotheses.

## How the formal proofs work

**Theorems A and B.** The digit recursion of `x` turns "the factor of length $`n`$ at position $`i`$ does not occur at any earlier position" into a regular property of the base-3 digits of $`i`$ and $`n`$. Each such first occurrence represents one distinct factor; for reflection complexity, the first occurrence of either orientation represents one class (also when the reversal never occurs). In `ConjRes/Reflection/`, `Digits` and `Windows` handle the digit tracks and the comparison of forward and reflected windows, `Representatives` produces earlier starting positions, and `Cardinality` shows that the counts of first occurrences in long enough intervals equal the cardinality of the factor set and of its quotient by reversal. The counting automata are stored as finite tables (`Tables`, `Reduced`) and their properties are checked by the kernel's `decide` (`Forward`, `Backward`, `Joint`, with the range-split checks of `Chunks`); `Counting`, `OrdCount` and `ReflCount` turn them into the weighted counts $`4n-1`$ and $`3n`$. `Aperiodic` rules out an eventual period, and `Theorem1` transfers the counts to `C x n` and `r x n`, computes the limit and refutes the conjecture. `ConjRes/Reflection23/` repeats the scheme for the binary coding `z`, with its own semantics (`Semantics`), tables and certificates, and `Theorem2` collects the results. The tables were generated by small programs that are not part of the repository; they are not needed to check the proofs, since the kernel checks the tables.

**General bounds.** `ConjRes/ReflectionX/Basics.lean` counts the orbits of the involution `w ↦ rev w` on the factor set.

**Theorem C.** `ConjRes/Spectrum/` follows Section 4 of PROOF.md: `Blocks` builds the word from three-point patterns placed in blocks of length $`8^{k+1}`$ and proves recurrence, the occurrence of every admitted pattern and the description of all factors; `Patterns` counts complete patterns and bounds the exceptional factors; `Counting` gives the bounds on `C` and `r` and aperiodicity; `Density` constructs the set of displacements of density `a`; `Limits` proves the limit and the descriptions of the limit set.

**Result 2.** The development follows PROOF.md section by section. `ConjRes/BoylanSwati/Modular/` proves Lemmas 1.2 and 1.1: `KernelCore`, which imports only Lean core, computes in the kernel the first 21 coefficients of $`T_{19}(\Delta^m)`$ ($`m\le20`$) and of the right-hand sides $`B_a`$ by Kronecker substitution (a truncated integer power series is encoded as one integer in base $`2^{4608}`$, so that a product of series is one multiplication of integers); `Kronecker` and `QCoeffs` prove that these computations give the coefficients of the corresponding power series; `EsymmForms` and `EsymmMain` prove the identities with Newton's identities and Mathlib's `ModularForm.sturm_bound_levelOne`; `ModPoly`, `EvalSeries` and `ModEqProof` pass to $`q`$-expansions (absolute convergence and uniqueness of $`q`$-expansions) and reduce modulo 5. `ConjRes/ModularHecke/` defines $`T_p`$ at level one for every prime $`p`$ from `ModularForm.trace`, with explicit coset representatives and the $`q`$-expansion formula; `ConjRes/ModularBridge/` identifies Mathlib's $`q`$-expansions of $`\Delta`$ and $`E_4`$ with integer power series and their reductions. `ConjRes/BoylanSwati/Bridge/` proves Lemma 2.1, with the roots in `GaloisField 5 9`$`[[t]]`$ and the trace as a sum over distinct roots (`TraceRoots`, a Vandermonde argument). `ConjRes/BoylanSwati/Core/` proves Sections 3–4: `HPoly` checks the polynomial $`H`$ by a kernel computation, `Bridge` proves the base change and the degree relation, `Model` and `ModelCorrect` give a kernel-checked model of $`\mathbb F_5[u][V]/(H)`$ modulo $`u^N`$ for the finite trace data, `Degree` proves the Frobenius congruence and Table 2, and `DeltaInj` the uniqueness. `Weight`, `Digits`, `Growth` and `Main` prove Sections 5–6 for every degree function satisfying Table 2; `ConjRes/BoylanSwati/Part4/` proves Section 7; `Final` assembles the chain without hypotheses, and `Genuine` links the operator to `ModularHecke.heckeT 19`. `Certificate` contains the definitions `deltaT`, `heckeT19`, `Ddeg` and, with `CertCore`, the consistency certificate for $`k\le130`$. The tables `cTable` (the integers $`c_{r,a}`$), `eRows` and the coefficient table of $`H`$ were computed by programs that are not part of the repository; they are not needed to check the proofs, since the kernel checks every identity in which the tables enter.

## Build

Requires [elan](https://github.com/leanprover/elan) (the Lean toolchain manager); it installs the pinned toolchain automatically.

```sh
cd lean
lake exe cache get      # download prebuilt Mathlib (strongly recommended; building Mathlib takes hours)
lake build              # builds ConjRes and ProofAudit (which prints the axiom audit)
```

`lake build` writes to `_build/` (set in `lakefile.toml`); dependencies go to `.lake/`. Both are ignored by git. Building a module needs roughly 4 GB of memory (importing Mathlib alone takes about 3.2 GB). The largest certificate modules can be built first, one at a time:

```sh
for m in ConjRes.Reflection.Forward ConjRes.Reflection.Backward ConjRes.Reflection23.Forward ConjRes.Reflection23.Backward \
         ConjRes.BoylanSwati.CertCore ConjRes.BoylanSwati.Modular.KernelCore ConjRes.BoylanSwati.Core.Model \
         ConjRes.BoylanSwati.Core.HPoly ConjRes.BoylanSwati.Modular.QCoeffs; do lake build "$m"; done
lake build
```

The compiled declarations can additionally be replayed by the kernel checker `leanchecker` that ships with the Lean toolchain, for example `lake env leanchecker ConjRes.Spectrum.Limits` after `lake build`.

**Continuous integration** ([`../.github/workflows/lean.yml`](../.github/workflows/lean.yml)) runs on every push and pull request that changes files under `lean/`, and on manual dispatch. It fetches the Mathlib cache, builds the largest certificate modules (those listed above) one at a time and then runs `lake build`. It fails if any declaration uses `sorry`, if one of the main theorems printed by `ProofAudit.lean` (those of `Reflection`, `Reflection23`, `ReflectionX`, `Spectrum`, `BoylanSwati`, `ModularHecke` and `ModularBridge`) is missing from the axiom report, if any theorem in the report depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`, or if [`tools/scan_forbidden.py`](tools/scan_forbidden.py) finds `sorry`, `admit`, `native_decide`, an `axiom` declaration, `implemented_by`, `extern` or a kernel-bypassing option in the sources (comments are ignored).

## Layout

| Path | Content |
|---|---|
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | pinned Lean and Mathlib versions; build configuration (default targets `ConjRes` and `ProofAudit`) |
| `ConjRes.lean` | library root: imports `ConjRes.Basic`, `ConjRes.Reflection.Theorem1`, `ConjRes.Reflection23.Theorem2`, `ConjRes.ReflectionX.Basics`, `ConjRes.Spectrum.Limits`, `ConjRes.BoylanSwati.Final`, `ConjRes.BoylanSwati.Genuine` |
| `ConjRes/Basic.lean` | smoke test `conjres_smoke` |
| `ConjRes/Reflection/` | Theorem A: `Basic` (definitions, `x`, `BDPConjecture35`), `Digits`, `Windows`, `Representatives`, `Cardinality`, `Counting`, `Tables`, `Chunks`, `Reduced`, `Forward`, `Backward`, `Joint`, `OrdCount`, `ReflCount`, `Aperiodic`, `Theorem1` |
| `ConjRes/Reflection23/` | Theorem B: `Semantics` (`pi`, `z`), `Reduced`, `Forward`, `Backward`, `Joint`, `OrdCount`, `ReflCount`, `Theorem2` |
| `ConjRes/ReflectionX/Basics.lean` | `Refl`, `Pal`, the identity $`2r+\mathrm{Refl}=2\mathcal C+\mathrm{Pal}`$, the bounds and the inclusion of every limit in $`[\tfrac12,1]`$ |
| `ConjRes/Spectrum/` | Theorem C and the limit set: `Blocks`, `Patterns`, `Counting`, `Density`, `Limits` |
| `ConjRes/BoylanSwati/` | Result 2: `Defs`, `Certificate`, `ModEq` (definitions); `Modular/` (Lemmas 1.1 and 1.2), `Bridge/` (Lemma 2.1), `Core/` (Sections 3–4), `Weight`, `Digits`, `Growth`, `Main` (Sections 5–6), `Part4/` (Section 7), `Final` (the assembled theorem), `Genuine` (the genuine Hecke operator), `CertCore` (consistency certificate) |
| `ConjRes/ModularHecke/` | level-one Hecke operators $`T_p`$: `Defs`, `Cosets`, `Formula`, `QExpansion`, `Main` |
| `ConjRes/ModularBridge/` | $`q`$-expansions of $`\Delta`$ and $`E_4`$ as integer power series, and their reductions: `EtaSeries`, `QExpDelta`, `QExpE4`, `Reduction`, `Z5Reduction`, `Main` |
| `ProofAudit.lean` | `#print axioms` for the main theorems |
| `tools/scan_forbidden.py` | comment-aware scan of the sources for forbidden constructs (used by CI) |

## Authorship

The Lean formalizations of Theorems A and B (`ConjRes/Reflection/`, `ConjRes/Reflection23/`) and of Theorem C and the limit set, including the construction used for Theorem C (`ConjRes/Spectrum/`), were written by GPT-6.2 Astra (OpenAI). The general bounds (`ConjRes/ReflectionX/Basics.lean`) were written by Claude Opus 5.5 (Anthropic), who also wrote this README, the library root and smoke test (`ConjRes.lean`, `ConjRes/Basic.lean`), the axiom-audit file `ProofAudit.lean` and the forbidden-construct scan `tools/scan_forbidden.py`. The formalization of result 2 (`ConjRes/BoylanSwati/`, `ConjRes/ModularHecke/`, `ConjRes/ModularBridge/`) was written by Claude Opus 5.5 (Anthropic). See [docs/attribution.md](../docs/attribution.md).

## References

* [ACLSS25] J.-P. Allouche, J. M. Campbell, S. Li, J. Shallit, M. Stipulanti, *The reflection complexity of sequences over finite alphabets*, Theory Comput. Syst. 69 (2025), Paper 31; arXiv:2406.09302.
* [BDP26] A. Blažek, L. Dvořáková, E. Pelantová, *Generalized reflection complexity*, arXiv:2610.14637 (2026).
* [BS] M. Boylan, Swati, *Indices of nilpotency in certain spaces of modular forms*, arXiv:2410.24182 (v3, 2026); Acta Arith. 224 (2026), 197–220.
