# Catalogue of results

[Home](README.md) · [Verification standard](docs/verification.md) · [Lean project](lean/README.md) · [Prior work](docs/prior-work.md) · [Attribution](docs/attribution.md)

Each entry gives the conjecture as stated in its source, the resolution, the Lean theorems that prove it, the related prior work, and links. The status of every entry is **formally verified in Lean** in the sense of [docs/verification.md](docs/verification.md); no entry has been refereed by a human.

---

## 1. Blažek–Dvořáková–Pelantová's reflection-complexity conjecture (Conjecture 35)

**Result.** Conjecture 35 is false, even for binary, recurrent, 3-automatic words of linear complexity; and the set of limits of $`r(n)/\mathcal C(n)`$ over aperiodic words over finite alphabets is exactly $`[\tfrac12,1]`$, every value attained by a binary, recurrent, aperiodic word. ✅

**Folder:** [results/blazek-dvorakova-pelantova-reflection-spectrum/](results/blazek-dvorakova-pelantova-reflection-spectrum/) · **Area:** combinatorics on words

**Original conjecture.** A. Blažek, L. Dvořáková, E. Pelantová, *Generalized reflection complexity*, [arXiv:2610.14637](https://arxiv.org/abs/2610.14637) (2026), §6.3, Conjecture 35. For an infinite word $`\mathbf u`$:

* $`\mathcal C(n)`$ is the number of factors of length $`n`$ of $`\mathbf u`$;
* $`r(n)`$, its reflection complexity, is the number of these factors counted up to reversal.

The conjecture states:

> If $`\mathbf u`$ is an aperiodic sequence such that $`L:=\lim_{n\to+\infty} r(n)/\mathcal C(n)`$ exists, then $`L=\tfrac12`$ or $`L=1`$.

It recalls Conjecture 29 of J.-P. Allouche, J. M. Campbell, S. Li, J. Shallit, M. Stipulanti, *The reflection complexity of sequences over finite alphabets*, Theory Comput. Syst. 69 (2025), Paper 31, [doi:10.1007/s00224-025-10234-x](https://doi.org/10.1007/s00224-025-10234-x), [arXiv:2406.09302](https://arxiv.org/abs/2406.09302): "Let $`\mathbf x`$ be a sequence. If the limit $`\lim_{n\to\infty} r_{\mathbf x}(n)/\rho_{\mathbf x}(n)`$ exists, then it is either equal to $`\tfrac12`$ or to $`1`$." (There $`\rho_{\mathbf x}=\mathcal C`$.) It adds the aperiodicity hypothesis that L. Dvořáková and E. Pelantová showed to be necessary (Theory Comput. Syst. 70 (2026), Paper 35, [doi:10.1007/s00224-026-10278-7](https://doi.org/10.1007/s00224-026-10278-7), §6: the periodic word $`(233)^\omega`$ gives $`\tfrac23`$).

**Resolution.**

* **Theorem A.** The fixed point $`\mathbf x`$ of the 3-uniform morphism $`0\mapsto001`$, $`1\mapsto211`$, $`2\mapsto222`$ is aperiodic and 3-automatic, with $`\mathcal C(n)=4n-1`$ ($`n\ge1`$) and $`r(n)=3n`$ ($`n\ge8`$), so $`r/\mathcal C\to\tfrac34`$.
* **Theorem B.** Its binary coding $`\mathbf z`$ ($`0,2\mapsto0`$, $`1\mapsto1`$) is a binary, recurrent, aperiodic, 3-automatic word with $`\mathcal C(n)=4n-5`$ ($`n\ge7`$), $`r(n)=3n-4`$ ($`n\ge8`$) and the same limit.
* **Corollary 1.** The conjecture is false over an arbitrary finite alphabet and over the binary alphabet, also under the additional hypotheses of recurrence, linear complexity and automaticity.
* **General bounds.** Every limit of $`r/\mathcal C`$ for a word over a finite alphabet lies in $`[\tfrac12,1]`$, by the bounds $`\tfrac12\mathcal C\le r\le\mathcal C`$ of Allouche et al.
* **Theorem C.** Conversely, for every $`L\in[\tfrac12,1]`$ a binary, recurrent, aperiodic word with limit $`L`$ is obtained from isolated three-point patterns $`1\,0^{d+1}\,11`$ and their reversals, placed in self-similar blocks, with the reversed pattern for displacement $`d`$ admitted iff $`\lfloor ad\rfloor\lt\lfloor a(d+1)\rfloor`$, $`a=1/L-1`$.
* **Corollary 2.** The set of limits is exactly $`[\tfrac12,1]`$.

**Lean theorems.** Lean 4 and Mathlib v4.35.0; axioms `propext`, `Classical.choice`, `Quot.sound` only; namespace `ConjRes`. [lean/README.md](lean/README.md)

* Ternary counterexample $`\mathbf x`$: `Reflection.phi_images`, `Reflection.x_fixed`, `Reflection.x_unique` ($`\mathbf x`$ is the fixed point of the morphism), `Reflection.factor_complexity`, `Reflection.reflection_complexity`, `Reflection.x_aperiodic`, `Reflection.ratio_limit`, `Reflection.not_BDPConjecture35`.
* Binary counterexample $`\mathbf z`$ (alphabet `Fin 2`): `Reflection23.z_digits` (the base-3 automaton description of $`\mathbf z`$), `Reflection23.z_recurrent`, `Reflection23.z_aperiodic`, `Reflection23.factor_complexity`, `Reflection23.reflection_complexity`, `Reflection23.ratio_limit`, `Reflection23.not_BDPConjecture35`.
* Set of limits: `ReflectionX.two_mul_r_add_Refl`, `ReflectionX.C_le_two_mul_r`, `ReflectionX.r_le_C`, `ReflectionX.limit_mem_Icc` (every limit lies in $`[\tfrac12,1]`$); `Spectrum.spectrum_surj_recurrent`, `Spectrum.spectrum_surj` (every value is attained); `Spectrum.limit_set_eq_finite` (all finite alphabets), `Spectrum.limit_set_eq` (binary words), `Spectrum.limit_set_eq_recurrent` (binary recurrent words).

**Prior work.** As of 2026-11-30 we know of no earlier counterexample, no aperiodic word with a limit other than $`\tfrac12`$ or $`1`$, and no determination of the set of limits. [Details](docs/prior-work.md)

* Related prior work, credited: the periodic counterexample of Dvořáková–Pelantová to the literal Conjecture 29; the results of Allouche et al. for uniformly recurrent words and for aperiodic primitive morphic words; the reversal-closed case (Blažek–Dvořáková–Pelantová, Remark 37, via a theorem of Shallit).

**Links.** [README](results/blazek-dvorakova-pelantova-reflection-spectrum/README.md) · [Proof](results/blazek-dvorakova-pelantova-reflection-spectrum/PROOF.md) · [Lean](lean/README.md) · [Attribution](docs/attribution.md)

---

## 2. Boylan–Swati's conjecture on $`\widetilde\Delta^k\mid T_{19}`$ modulo 5 (Conjecture 1.7)

**Result.** Conjecture 1.7 is true: all four parts hold for every $`k\ge1`$ with $`5\nmid k`$. ✅

**Folder:** [results/boylan-swati-hecke-nilpotency-mod5/](results/boylan-swati-hecke-nilpotency-mod5/) · **Area:** modular forms modulo $`p`$, Hecke operators

**Original conjecture.** M. Boylan, Swati, *Indices of nilpotency in certain spaces of modular forms*, [arXiv:2410.24182](https://arxiv.org/abs/2410.24182) v3 (2026), §1.3.1, Conjecture 1.7; Acta Arith. 224 (2026), 197–220, [doi:10.4064/aa250318-15-12](https://doi.org/10.4064/aa250318-15-12). Notation:

* $`\widetilde\Delta`$ is the reduction modulo 5 of $`\Delta`$, and $`T=T_{19}`$;
* $`D(k)=D_{19}(k,5)`$ is the degree of $`\widetilde\Delta^k\mid T`$ as a polynomial in $`\widetilde\Delta`$, and $`D'(k)=D(k)-[5\mid D(k)]`$;
* $`S'(k)`$ is the number of iterations of $`D'`$ from $`k`$ to $`-\infty`$;
* $`N(k)=N_{19}(\widetilde\Delta^k,5)`$ is the index of nilpotency of $`T`$ on $`\widetilde\Delta^k`$.

For $`k\ge1`$ with $`5\nmid k`$ the conjecture states (formulas as in the source, prose paraphrased, numbering of arXiv v3):

> **(1)** If $`k\equiv j\pmod5`$, $`j\in\{1,2\}`$:
>
> ```math
> D(k)=\begin{cases}k-\frac{5^{v_5(k-j)}+1}3 & \text{if } v_5(k-j) \text{ is odd, and}\\ k-\frac{5^{v_5(k-j)}+5}3 & \text{if it is even.}\end{cases}
> ```
>
> If $`k\equiv3,4\pmod5`$: $`D(k)=k-2`$, except $`k-3`$ for $`k\equiv13`$ and $`k-4`$ for $`k\equiv14\pmod{25}`$ (Table 2).
>
> **(2)** With $`k=\sum a_i5^i`$, $`s=a_0+5a_1`$ and $`c_t=S'(5^t+1)-1`$: $`c_0=0`$, $`c_1=2`$, $`c_i=3c_{i-1}+2c_{i-2}`$, and
>
> ```math
> S'(k)=S'(s)+\sum_{i\ge2}a_ic_i.
> ```
>
> **(3)** $`S'(k)=O(k^\alpha)`$, $`\alpha=\log_5\frac{3+\sqrt{17}}2\approx0.7892`$.
>
> **(4)** $`N(k)\le S'(k)`$.

The journal version numbers the parts as an unnumbered Table 2 statement followed by (i)–(iii) and states $`5\nmid k`$ once for all parts. The authors verified the conjecture by computer for $`k\le8\times10^4`$.

**Resolution.**

* **Theorem.** All four parts hold, with the explicit bound $`S'(k)\le15\,k^\alpha`$ in part (3); the exponent $`\alpha`$ cannot be lowered for $`S'`$.
* **Corollary.** $`N_{19}(\widetilde\Delta^k,5)\le S'(k)\le15\,k^\alpha`$ ($`\alpha\approx0.7892`$) for $`5\nmid k`$.
* **Proof.** The level-19 modular equation $`E(\widetilde\Delta(q),\widetilde\Delta(q^{19}))=0`$ modulo 5 is derived from level-one identities: the elementary symmetric functions of the 20 conjugates of $`19^{12}\Delta(19\tau)`$ are explicit polynomials in $`E_4^3`$ and $`\Delta`$, by Newton's identities and Sturm's bound. Then $`\widetilde\Delta^k\mid T_{19}`$ is identified with minus the trace of $`Y^k`$ in $`\mathbb F_5[X][Y]/(E)`$, and Table 2 is read off from an expansion at the supersingular point $`X=\infty`$, where a Frobenius congruence reduces all $`5`$-adic depths to finitely many traces. The digit formula and the growth bound follow from Table 2 by a digit analysis with explicit weights; the nilpotency bound combines this analysis with the trace description.

**Lean theorems.** Lean 4 and Mathlib v4.35.0; axioms `propext`, `Classical.choice`, `Quot.sound` only; namespace `ConjRes`. [lean/README.md](lean/README.md)

* The conjecture: `BoylanSwati.boylanSwati_conj17` (all four parts, no hypotheses), `BoylanSwati.boylanSwati_part1` (part (1) with uniqueness of the polynomial's degree).
* Steps: `BoylanSwati.modEq19_holds` (the modular equation modulo 5), `BoylanSwati.heckeTraceHyp_holds` ($`T_{19}`$ as minus a trace), `BoylanSwati.tableII_Ddeg` (Table 2 for the true degree function), `BoylanSwati.part3_sharp` (the exponent cannot be lowered).
* The genuine Hecke operator: `BoylanSwati.reduce_iterate`, `BoylanSwati.Nnil_eq_genuine`, `BoylanSwati.part1_genuine` (the operator on $`\mathbb F_5[[q]]`$ is the reduction of the level-one Hecke operator `ModularHecke.heckeT 19`, defined with Mathlib's `ModularForm.trace`, on $`\Delta^k`$, for all iterates); `ModularHecke.heckeT_qExpansion_coeff` (its $`q`$-expansion formula).

**Prior work.** As of 2026-12-01 we know of no earlier proof or disproof of any of the four parts. [Details](docs/prior-work.md#result-2-boylanswatis-conjecture-17)

* Related prior work, credited: A. Medvedovsky's Hecke recursion, including the polynomial $`E`$ (her $`P_{19,y}`$), the bound $`D_{19}(k,5)\le k-2`$ and an earlier sublinear bound for $`N_{19}`$ with exponent $`\log_{25}23`$; Boylan–Swati's own bound $`N_{19}\le1+\lfloor2k/5\rfloor`$; P. Monsky's MathOverflow question 153787 on traces at the supersingular point.

**Links.** [README](results/boylan-swati-hecke-nilpotency-mod5/README.md) · [Proof](results/boylan-swati-hecke-nilpotency-mod5/PROOF.md) · [Lean](lean/README.md) · [Attribution](docs/attribution.md)
