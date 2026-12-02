# Boylan–Swati's conjecture on $`\widetilde\Delta^k\mid T_{19}`$ modulo $`5`$ (Conjecture 1.7)

**Proved, all four parts. Status: formally verified in Lean** ([lean/README.md](../../lean/README.md)). Result 2 of the [catalogue](../../CONTENTS.md):

* For every $`k\ge1`$ with $`5\nmid k`$: the degree formula of Table 2 for $`D_{19}(k,5)`$, the recurrence for $`c_t`$ and the base-$`5`$ digit formula for $`S'_{19}(k,5)`$, the growth bound $`S'_{19}(k,5)\le15\,k^\alpha`$ with $`\alpha=\log_5\tfrac{3+\sqrt{17}}2`$, and the nilpotency bound $`N_{19}(\widetilde\Delta^k,5)\le S'_{19}(k,5)`$. ✅

## The conjecture

Let $`\widetilde\Delta\in\mathbb F_5[[q]]`$ be the reduction modulo $`5`$ of $`\Delta=q\prod_{n\ge1}(1-q^n)^{24}`$ and $`T=T_{19}`$ the Hecke operator of index $`19`$, which on the reductions of $`\Delta^k`$ and their images acts on $`\mathbb F_5[[q]]`$ by
```math
\sum_n f_nq^n\mapsto\sum_n\bigl(f_{19n}-[19\mid n]\,f_{n/19}\bigr)q^n.
```
For $`k\ge1`$:

* $`D(k)=D_{19}(k,5)`$ is the degree of $`\widetilde\Delta^k\mid T`$ as a polynomial in $`\widetilde\Delta`$ ($`-\infty`$ for $`0`$);
* $`D'(k)=D(k)-1`$ if $`5\mid D(k)`$ and $`D'(k)=D(k)`$ otherwise, $`D'(-\infty)=-\infty`$; $`S'(k)=S'_{19}(k,5)`$ is the least $`t\ge1`$ with $`D'^{(t)}(k)=-\infty`$;
* $`N(k)=N_{19}(\widetilde\Delta^k,5)`$ is the least $`u\ge1`$ with $`T^u(\widetilde\Delta^k)=0`$, the index of nilpotency.

M. Boylan and Swati, *Indices of nilpotency in certain spaces of modular forms*, [arXiv:2410.24182](https://arxiv.org/abs/2410.24182) v3 (2026), §1.3.1, Conjecture 1.7; Acta Arith. 224 (2026), 197–220, [doi:10.4064/aa250318-15-12](https://doi.org/10.4064/aa250318-15-12), pp. 204–205. Formulas as in the source, prose paraphrased, numbering of arXiv v3 (the journal version has an unnumbered Table 2 statement followed by (i)–(iii), our (2)–(4), and states $`5\nmid k`$ once, in the preamble, for all parts; arXiv v3 states it at the start of part (1)):

> Let $`k\ge1`$ with $`5\nmid k`$.
>
> **(1)** If $`k\equiv j\pmod5`$, $`j\in\{1,2\}`$: $`D(k)=k-\frac{5^{v_5(k-j)}+1}3`$ if $`v_5(k-j)`$ is odd, and $`k-\frac{5^{v_5(k-j)}+5}3`$ if it is even. If $`k\equiv3,4\pmod5`$: $`D(k)=k-2`$, except $`k-3`$ for $`k\equiv13`$ and $`k-4`$ for $`k\equiv14\pmod{25}`$ (Table 2).
>
> **(2)** With $`k=\sum a_i5^i`$, $`s=a_0+5a_1`$ and $`c_t=S'(5^t+1)-1`$: $`c_0=0`$, $`c_1=2`$, $`c_i=3c_{i-1}+2c_{i-2}`$, and $`S'(k)=S'(s)+\sum_{i\ge2}a_ic_i`$.
>
> **(3)** $`S'(k)=O(k^\alpha)`$, $`\alpha=\log_5\frac{3+\sqrt{17}}2\approx0.7892`$.
>
> **(4)** $`N(k)\le S'(k)`$.

Here $`v_5`$ is the exponent of $`5`$. At $`k=1,2`$, Table 2 would need $`v_5(0)`$; there $`D(1)=D(2)=-\infty`$. The authors verified the conjecture by computer for $`k\le8\times10^4`$.

## What is proved

Numbering as in [PROOF.md](PROOF.md); all names in the Lean column are in the namespace `ConjRes`.

| Statement | Lean |
|---|---|
| **Theorem.** All four parts of Conjecture 1.7, for every $`k\ge1`$ with $`5\nmid k`$: (1) $`\widetilde\Delta^k\mid T_{19}`$ is a polynomial in $`\widetilde\Delta`$ whose degree is given by Table 2 ($`-\infty`$ for $`k=1,2`$); (2) the iteration defining $`S'`$ terminates, $`c_0=0`$, $`c_1=2`$, $`c_i=3c_{i-1}+2c_{i-2}`$, and the digit formula holds; (3) $`S'(k)\le15\,k^\alpha`$; (4) $`1\le N(k)\le S'(k)`$. No hypotheses. | `BoylanSwati.boylanSwati_conj17` |
| **Part (1).** The polynomial exists, and every polynomial $`P`$ with $`P(\widetilde\Delta)=\widetilde\Delta^k\mid T_{19}`$ has degree given by Table 2. | `BoylanSwati.boylanSwati_part1` |
| **Lemma 1.1.** The level-$`19`$ modular equation $`E(\widetilde\Delta(q),\widetilde\Delta(q^{19}))=0`$ in $`\mathbb F_5[[q]]`$, for an explicit $`E\in\mathbb F_5[X,Y]`$ of degree $`20`$. | `BoylanSwati.modEq19_holds` |
| **Lemma 2.1.** $`\widetilde\Delta^k\mid T_{19}=-\mathrm{Tr}(Y^k)(\widetilde\Delta)`$, the trace of $`Y^k`$ in $`\mathbb F_5[X][Y]/(E)`$, for every $`k\ge1`$. | `BoylanSwati.heckeTraceHyp_holds` |
| **Sharpness.** $`(5^t+1)^\alpha\le2\rho\,S'(5^t+1)`$ for all $`t`$, $`\rho=\tfrac{3+\sqrt{17}}2`$: the exponent $`\alpha`$ cannot be lowered. | `BoylanSwati.part3_sharp` with `BoylanSwati.tableII_Ddeg` |
| **The genuine operator.** The operator on $`\mathbb F_5[[q]]`$ is the reduction modulo $`5`$ of the level-one Hecke operator $`T_{19}`$ (defined with Mathlib's `ModularForm.trace`) on $`\Delta^k`$, for all iterates; so $`N(k)`$ is the nilpotency index of the genuine $`T_{19}`$ on $`\Delta^k`$ modulo $`5`$, and part (1) holds for the reduction of the genuine $`\Delta^k\mid T_{19}`$. | `BoylanSwati.reduce_iterate`, `BoylanSwati.Nnil_eq_genuine`, `BoylanSwati.part1_genuine` |

**Corollary** (parts (3) and (4)). $`N_{19}(\widetilde\Delta^k,5)\le S'(k)\le15\,k^\alpha`$, $`\alpha\approx0.7892`$, for every $`k\ge1`$ with $`5\nmid k`$. The general bound of Medvedovsky gives exponent $`\log_{25}23\approx0.974`$ in this case.

The proof derives the modular equation from level-one identities (the elementary symmetric functions of the $`20`$ conjugates of $`19^{12}\Delta(19\tau)`$ are explicit polynomials in $`E_4^3`$ and $`\Delta`$, by Newton's identities and Sturm's bound), writes $`T_{19}`$ as a trace over the roots of the equation, and reads off Table 2 from an expansion at the supersingular point $`X=\infty`$, where a Frobenius congruence reduces all $`5`$-adic depths to finitely many traces. Parts (2) and (3) follow from Table 2 by a digit analysis with explicit weights; part (4) combines this analysis with the trace description.

## Files

| File | Content |
|---|---|
| [PROOF.md](PROOF.md) | Self-contained mathematical exposition following the Lean development: the modular equation, $`T_{19}`$ as a trace, the expansion at $`X=\infty`$, proofs of parts (1)–(4), and the Lean names of all formalized statements |
| [lean/](../../lean/) | The Lean 4 / Mathlib proofs; [lean/README.md](../../lean/README.md) gives the formal statements, the axiom audit, build instructions and notes on how the formal definitions match the source |

Prior work: as of 2026-12-01 we know of no earlier proof or disproof of any of the four parts. The polynomial $`E`$ itself was known: it coincides with the Hecke recursion polynomial $`P_{19,y}`$ of A. Medvedovsky's published tables. See [docs/prior-work.md](../../docs/prior-work.md). Priority is provisional. Attribution: [docs/attribution.md](../../docs/attribution.md).
