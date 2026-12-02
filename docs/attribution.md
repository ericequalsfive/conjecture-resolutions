# Attribution

[Home](../README.md) · [Catalogue](../CONTENTS.md) · [Verification standard](verification.md) · [Lean project](../lean/README.md) · [Prior work](prior-work.md)

## AI systems

The mathematical results, the Lean proofs and the written documentation in this repository were produced by AI systems.

### Result 1: Blažek–Dvořáková–Pelantová's Conjecture 35

* **Claude Opus 5.5 (Anthropic)** discovered the counterexample $`\mathbf x`$, the fixed point of $`0\mapsto001`$, $`1\mapsto211`$, $`2\mapsto222`$, and its binary coding $`\mathbf z`$ ($`0,2\mapsto0`$, $`1\mapsto1`$); wrote the Lean proof of the general bounds and of the identity $`2r+\mathrm{Refl}=2\mathcal C+\mathrm{Pal}`$ ([`lean/ConjRes/ReflectionX/Basics.lean`](../lean/ConjRes/ReflectionX/Basics.lean)); and wrote the mathematical exposition ([PROOF.md](../results/blazek-dvorakova-pelantova-reflection-spectrum/PROOF.md)) and the documentation, the CI workflow, the forbidden-construct scan `lean/tools/scan_forbidden.py`, the axiom-audit file `lean/ProofAudit.lean` and the library root and smoke test (`lean/ConjRes.lean`, `lean/ConjRes/Basic.lean`).
* **GPT-6.2 Astra (OpenAI)** wrote the Lean formalizations of Theorems A and B ([`lean/ConjRes/Reflection/`](../lean/ConjRes/Reflection/), [`lean/ConjRes/Reflection23/`](../lean/ConjRes/Reflection23/)), and devised and formalized the construction proving that every value in $`[\tfrac12,1]`$ is attained (Theorem C and the description of the limit set, [`lean/ConjRes/Spectrum/`](../lean/ConjRes/Spectrum/)). The written proof of Theorem C in PROOF.md, Section 4, is an exposition of this construction and its formal proof.
* **Contributions to the written proofs of Theorems A and B** (PROOF.md, Section 3): the derivation of Lemma 3.8(a) and the case $`k=0`$ in the proof of Lemma 3.12 were contributed by **Claude Fable 5.2 (Anthropic)**; the telescoping evaluation in part (d) of the proof of Proposition 3.3 was contributed by **Claude Fable 5.2 (Anthropic)** and **GPT-6.2 Astra (OpenAI)**.

### Result 2: Boylan–Swati's Conjecture 1.7

* **GPT-6.2 Astra (OpenAI)** found the proof of the conjecture: the modular equation $`E`$ of $`\widetilde\Delta`$ modulo 5 (which had appeared earlier; see "Credit to others"), the description of $`T_{19}`$ as a trace over its roots, the expansion at the supersingular point $`X=\infty`$ with the Frobenius congruence and the finite trace data, the derivation of Table 2, the digit weight $`W`$, Lemma 5.1 and the growth bound $`S'(k)=O(k^\alpha)`$, and the digit inequalities and the support lemma for part (4) ([PROOF.md](../results/boylan-swati-hecke-nilpotency-mod5/PROOF.md), Sections 2–7).
* **Claude Opus 5.5 (Anthropic)** devised the level-one proof of the modular equation (Lemma 1.2: the elementary symmetric functions of the 20 conjugates as explicit polynomials in $`E_4^3`$ and $`\Delta`$, via Newton's identities and Sturm's bound) and contributed the elementary proof of the Frobenius congruence (Lemma 3.1), the explicit constant in part (3), $`S'(k)\le15k^\alpha`$ (hence $`N_{19}\le15k^\alpha`$), and the proof that the exponent $`\alpha`$ cannot be lowered (`part3_sharp`); wrote the complete Lean formalization ([`lean/ConjRes/BoylanSwati/`](../lean/ConjRes/BoylanSwati/), the level-one Hecke operators in [`lean/ConjRes/ModularHecke/`](../lean/ConjRes/ModularHecke/) and the $`q`$-expansion bridges in [`lean/ConjRes/ModularBridge/`](../lean/ConjRes/ModularBridge/)), including the link to the genuine Hecke operator ([`lean/ConjRes/BoylanSwati/Genuine.lean`](../lean/ConjRes/BoylanSwati/Genuine.lean)); and wrote the mathematical exposition ([PROOF.md](../results/boylan-swati-hecke-nilpotency-mod5/PROOF.md)), based on the written proof by GPT-6.2 Astra, and the documentation.

## Human contributor

* **[ericequalsfive](https://github.com/ericequalsfive)** (repository owner) directed the project and is responsible for its publication.

No human has refereed the written expositions. The correctness of the formal results rests on the Lean kernel; see [verification.md](verification.md).

## Credit to others

### Result 1

* **The conjecture.** Conjecture 35 is due to A. Blažek, L. Dvořáková and E. Pelantová (*Generalized reflection complexity*, arXiv:2610.14637). It is the aperiodic form of Conjecture 29 of J.-P. Allouche, J. M. Campbell, S. Li, J. Shallit and M. Stipulanti (*The reflection complexity of sequences over finite alphabets*, Theory Comput. Syst. 69 (2025)), who also introduced reflection complexity.
* **The aperiodicity hypothesis.** The observation that the literal Conjecture 29 fails for the periodic word $`(233)^\omega`$, and that aperiodicity has to be assumed, is due to L. Dvořáková and E. Pelantová (*Reflection on the reflection complexity*, Theory Comput. Syst. 70 (2026), Section 6 of the journal version).
* **Published results used.** The identity $`2r+\mathrm{Refl}=2\mathcal C+\mathrm{Pal}`$ and the bounds $`\tfrac12\mathcal C\le r\le\mathcal C`$ are Lemma 8 and Theorem 9 of Allouche et al.; the formalization re-proves them. The ternary counterexample extends the word of Example 32 of Blažek–Dvořáková–Pelantová. The partial results of Allouche et al., Dvořáková–Pelantová, Blažek–Dvořáková–Pelantová and Shallit are described in PROOF.md, Section 1.1, and in [prior-work.md](prior-work.md).

### Result 2

* **The conjecture.** Conjecture 1.7, with Table 2 and the definitions of $`D'`$, $`S'`$ and $`c_t`$, is due to M. Boylan and Swati (*Indices of nilpotency in certain spaces of modular forms*, arXiv:2410.24182; Acta Arith. 224 (2026), 197–220).
* **The modular equation and the Hecke recursion.** The polynomial $`E`$ coincides with the Hecke recursion polynomial $`P_{19,y}`$ in A. Medvedovsky's published table of recursion polynomials modulo 5; the Hecke recursion, the degree-lowering bound $`D_{19}(k,5)\le k-2`$ and the earlier sublinear bound for $`N_{19}`$ are hers (PhD thesis, Brandeis University, 2015; corrected proof of the underlying growth theorem in Algebra Number Theory 12 (2018), 693–722). The view of $`T_N(F^k)`$ as a trace over the roots of the level-$`N`$ equation, with the supersingular point $`j=0`$ in characteristic 5, appears in P. Monsky's MathOverflow question 153787. See PROOF.md, Section 8.3, and [prior-work.md](prior-work.md).
* **Published results used.** Sturm's bound in level one (J. Sturm, LNM 1240, 1987), as formalized in Mathlib; Mathlib's modular forms library ($`E_4`$, $`\Delta`$, $`q`$-expansions, the trace of modular forms).

### Both results

* **Software.** The formalizations are built on Lean 4 and Mathlib.
