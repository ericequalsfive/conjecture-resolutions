# Proof: automatic counterexamples to Conjecture 35, and every limit in $`[\tfrac12,1]`$

> **Status: formally verified in Lean 4.** Theorems A, B and C, Corollaries 1 and 2, and every lemma and proposition of Sections 2 and 4 have Lean 4 / Mathlib proofs in [`lean/`](../../lean/), named next to the statements; see [lean/README.md](../../lean/README.md) for the exact formal statements, the axiom audit and notes on how the formal definitions match the sources. This document is a human-readable exposition of the same results. For the general bounds (Section 2) and for Theorem C (Section 4) the written proofs follow the Lean development step by step. For Theorems A and B the written proof (Section 3) follows a different route from the Lean proofs, which count first occurrences of factors with finite automata checked by the Lean kernel; the lemmas and propositions of Section 3 (including the general statements about hierarchical words in Section 3.1) are steps of this human-readable proof only; they are not stated or proved in Lean. The written exposition has not been refereed by a human.

**Abstract.** For an infinite word $`\mathbf u`$ over a finite alphabet let $`\mathcal C(n)`$ be the number of its factors of length $`n`$ and let $`r(n)`$ be its reflection complexity, the number of such factors counted up to reversal. Allouche, Campbell, Li, Shallit and Stipulanti conjectured that whenever $`\lim_n r(n)/\mathcal C(n)`$ exists it equals $`\tfrac12`$ or $`1`$ (Conjecture 29 of their paper). Dvořáková and Pelantová observed that the periodic word $`(233)^\omega`$ gives the limit $`\tfrac23`$, so aperiodicity has to be assumed; with that hypothesis the statement is Conjecture 35 of Blažek, Dvořáková and Pelantová. We show that Conjecture 35 is false, already for binary, recurrent, $`3`$-automatic words of linear complexity: the fixed point $`\mathbf x`$ of $`0\mapsto001`$, $`1\mapsto211`$, $`2\mapsto222`$ has $`\mathcal C(n)=4n-1`$ and $`r(n)=3n`$ for $`n\ge8`$, and its binary coding $`\mathbf z`$ ($`0,2\mapsto0`$, $`1\mapsto1`$) has $`\mathcal C(n)=4n-5`$ and $`r(n)=3n-4`$; both ratios tend to $`\tfrac34`$. We also show that the set of values of $`\lim r(n)/\mathcal C(n)`$ over aperiodic words over finite alphabets is exactly the interval $`[\tfrac12,1]`$, every value being attained by a binary, recurrent, aperiodic word.

**Keywords:** reflection complexity, factor complexity, reversal, automatic sequence, recurrence. **MSC 2020:** 68R15.

---

## 1. Introduction

### 1.1 The conjecture

Let $`\mathbf u`$ be a one-sided infinite word over a finite alphabet. Its *factor complexity* $`\mathcal C_{\mathbf u}(n)`$ is the number of distinct factors (contiguous blocks) of length $`n`$ of $`\mathbf u`$. Two finite words $`v,w`$ are *reflectively equivalent* if $`w\in\{v,v^R\}`$, where $`v^R`$ is the reversal of $`v`$. The *reflection complexity* $`r_{\mathbf u}(n)`$, introduced by Allouche, Campbell, Li, Shallit and Stipulanti [ACLSS25, Definition 3], is the number of distinct length-$`n`$ factors of $`\mathbf u`$ counted up to this equivalence. A factor whose reversal is not a factor forms a class by itself. Since every class has one or two elements, we have ([ACLSS25, Theorem 9]; Proposition 2.2 below)
```math
\frac12\mathcal C_{\mathbf u}(n)\le r_{\mathbf u}(n)\le\mathcal C_{\mathbf u}(n).
```

In [ACLSS25] the authors computed $`r`$ for many classical words and proposed several conjectures. One of them is about the ratio $`r/\mathcal C`$.

> **Conjecture 29 of [ACLSS25].** *Let $`\mathbf x`$ be a sequence. If the limit $`\lim_{n\to\infty} r_{\mathbf x}(n)/\rho_{\mathbf x}(n)`$ exists, then it is either equal to $`\tfrac12`$ or to $`1`$.*

Here $`\rho_{\mathbf x}=\mathcal C_{\mathbf x}`$; theorem numbers of [ACLSS25] refer to arXiv:2406.09302v4. The evidence cited in [ACLSS25] consists of numerical experiments and the following results. For a uniformly recurrent word, either the language is closed under reversal or, from some length on, no factor has its reversal as a factor ([ACLSS25, Theorem 11]). For an aperiodic word whose language is closed under reversal, $`r(n)\sim\mathcal C(n)/2`$ whenever $`\mathcal C(n+1)\sim\mathcal C(n)`$ or $`\mathcal C(2n)/\mathcal C(n)=o(n)`$ ([ACLSS25, Corollary 22]). Together these give the conjecture for aperiodic primitive morphic words ([ACLSS25, Corollary 26]).

In the journal version of [DP26, Section 6], Dvořáková and Pelantová noted that the assumption of aperiodicity is missing, since $`\lim r(n)/\mathcal C(n)=\tfrac23`$ for the periodic word $`(233)^\omega`$. They also showed that the conjecture holds for aperiodic words whose language is closed under reversal and whose complexity is $`O(n^\alpha)`$ for some $`\alpha\ge1`$. Blažek, Dvořáková and Pelantová [BDP26, Section 6.3] recall the conjecture in the corrected form:

> **Conjecture 35 of [BDP26].** *If $`\mathbf u`$ is an aperiodic sequence such that $`L:=\lim_{n\to+\infty} r(n)/\mathcal C(n)`$ exists, then $`L=\frac12`$ or $`L=1`$.*

In [BDP26, Remark 37] they deduce from a theorem of Shallit [Sha26] (for every aperiodic word the number of palindromic factors of length $`n`$ is small compared with $`\mathcal C(n)`$) that Conjecture 35 holds for aperiodic words whose language is closed under reversal.

So, before this work, the conjecture was known for aperiodic words whose language is closed under reversal (limit $`\tfrac12`$) and for aperiodic primitive morphic words; and by [ACLSS25, Theorem 11], a uniformly recurrent word whose language is not closed under reversal has $`r(n)=\mathcal C(n)`$ for all large $`n`$. Words whose language is not closed under reversal and which are not uniformly recurrent were not covered by these results, and in particular automatic words of this kind.

### 1.2 Results

Throughout, $`\mathrm{Refl}(n)`$ denotes the number of factors of length $`n`$ whose reversal is also a factor, and $`\mathrm{Pal}(n)`$ the number of palindromic factors of length $`n`$ (Section 2).

> **Theorem A.** *Let $`\mu`$ be the morphism $`0\mapsto001`$, $`1\mapsto211`$, $`2\mapsto222`$, and let*
> ```math
> \mathbf x=\mu^\omega(0)=001\,001\,211\,001\,001\,211\,222\,211\,211\,001\cdots
> ```
> *be its fixed point beginning with $`0`$. Then $`\mathbf x`$ is $`3`$-automatic and aperiodic, and*
> ```math
> \mathcal C_{\mathbf x}(n)=4n-1\quad(n\ge1),\qquad r_{\mathbf x}(n)=3n\quad(n\ge8).
> ```
> *Hence $`r_{\mathbf x}(n)/\mathcal C_{\mathbf x}(n)\to\tfrac34`$.*

The word $`\mathbf x`$ is a one-letter extension of an example of [BDP26]. The factors of $`\mathbf x`$ that do not contain $`0`$ are exactly the factors of the fixed point of $`1\mapsto112`$, $`2\mapsto222`$ (Section 3.3), and after renaming $`1,2`$ as $`0,1`$ this is the fixed point of $`0\mapsto001`$, $`1\mapsto111`$ studied in [BDP26, Example 32]. That word has factor complexity $`2n`$, its language is closed under reversal and it has two palindromes of each length $`n\ge5`$, so its limit is $`\tfrac12`$. Adjoining the letter $`0`$, with image $`001`$, adds exactly $`2n-1`$ factors of each length $`n`$, none of which is reflected once $`n\ge8`$; so the number of classes becomes $`(n+1)+(2n-1)=3n`$, and the limit $`\tfrac34`$.

The mechanism is hierarchical. In $`\mathbf x`$ the letter $`0`$ occurs only in blocks $`00\,1\,00`$, which separate longer and longer words over $`\{1,2\}`$ arranged in a ruler pattern, and inside these words the letter $`1`$ plays the same role with respect to the letter $`2`$. Each level of this kind contributes exactly $`2n-1`$ factors of length $`n`$ (Proposition 3.3). The bottom level is closed under reversal. The top level is not symmetric: around each block $`00100`$ other than the initial one the word $`\mathbf x`$ reads $`11\,00100\,12`$, so a long factor that contains $`0`$ has a reversal containing $`2100`$ or $`0011`$ (or beginning with $`011`$, or ending with $`210`$), and these words do not occur.

> **Theorem B.** *Let $`\pi`$ be the coding $`0,2\mapsto0`$, $`1\mapsto1`$ and $`\mathbf z=\pi(\mathbf x)=001001011001001011000011011\cdots`$; equivalently, $`\mathbf z[i]=1`$ if and only if the base-$`3`$ expansion of $`i`$ (with any number of leading zeros) belongs to $`\{0,1\}^*2\{1,2\}^*`$. Then $`\mathbf z`$ is a binary, $`3`$-automatic, recurrent and aperiodic word, and*
> ```math
> \mathcal C_{\mathbf z}(n)=4n-5\quad(n\ge7),\qquad r_{\mathbf z}(n)=3n-4\quad(n\ge8).
> ```
> *Hence $`r_{\mathbf z}(n)/\mathcal C_{\mathbf z}(n)\to\tfrac34`$.*

> **Corollary 1.** *Conjecture 35 of [BDP26], that is, Conjecture 29 of [ACLSS25] with the aperiodicity hypothesis added as in [DP26], is false. It is false over an arbitrary finite alphabet and over the binary alphabet, and it stays false under the additional hypotheses that the word is recurrent, has linear factor complexity and is automatic, all at once: the word $`\mathbf z`$ of Theorem B has all of these properties.*

The readings matter for the following reasons. Section 5 of [BDP26] begins with the sentence "In the rest of the article, we will restrict our attention to the binary alphabet $`\{0,1\}`$", and Conjecture 35 appears later in that paper. The conjecture is introduced there as a recalled conjecture of [ACLSS25], whose setting is an arbitrary finite alphabet, so the natural reading is the general one; Corollary 1 covers both. Recurrence is the hypothesis one would add first to exclude degenerate examples, and linear complexity and automaticity are the setting of many examples in [ACLSS25]. Since Conjecture 29 of [ACLSS25] has no aperiodicity hypothesis, the words $`\mathbf x`$ and $`\mathbf z`$ refute it as well; for that literal form, the periodic counterexample of [DP26] came first.

The second main result determines all possible limits.

> **Theorem C.** *For every $`L\in[\tfrac12,1]`$ there is a binary word $`\mathbf u`$ that is aperiodic and recurrent and satisfies*
> ```math
> \lim_{n\to\infty}\frac{r_{\mathbf u}(n)}{\mathcal C_{\mathbf u}(n)}=L.
> ```

The word is built from isolated three-point patterns $`1\,0^{d+1}\,11`$ and their reversals $`11\,0^{d+1}\,1`$, placed in a self-similar arrangement of blocks that makes the word recurrent; the reversed pattern with displacement $`d`$ is admitted for a set of displacements $`d`$ of density $`a=1/L-1`$ (Section 4).

> **Corollary 2.** *Let $`\mathfrak L`$ be the set of real numbers $`L`$ such that some aperiodic infinite word $`\mathbf u`$ over a finite alphabet satisfies*
> ```math
> \lim_{n\to\infty}\frac{r_{\mathbf u}(n)}{\mathcal C_{\mathbf u}(n)}=L.
> ```
> *Then $`\mathfrak L=[\tfrac12,1]`$. The same set is obtained when only binary words, or only binary recurrent words, are allowed.*

The inclusion $`\mathfrak L\subseteq[\tfrac12,1]`$ is the elementary inequality above (Corollary 2.3); the content of Corollary 2 is the reverse inclusion, Theorem C.

### 1.3 Formal verification

Theorems A, B and C, Corollaries 1 and 2 and the results of Sections 2 and 4 are proved in Lean 4 with Mathlib (version v4.35.0 of both), in the project in [`lean/`](../../lean/). The table lists the main formal names (all in the namespace `ConjRes`); exact formal statements, build instructions and the axiom audit are in [lean/README.md](../../lean/README.md).

| Statement | Lean |
|---|---|
| Lemma 2.1: $`2r+\mathrm{Refl}=2\mathcal C+\mathrm{Pal}`$ | `ReflectionX.two_mul_r_add_Refl` |
| Proposition 2.2: $`\mathcal C\le2r`$, $`r\le\mathcal C`$ | `ReflectionX.C_le_two_mul_r`, `ReflectionX.r_le_C` |
| Corollary 2.3: every limit lies in $`[\tfrac12,1]`$ | `ReflectionX.limit_mem_Icc`, `ReflectionX.limit_mem_Icc_fintype` |
| Lemma 2.4: eventually periodic words have bounded complexity | `Reflection23.bounded_complexity_of_period` |
| Theorem A: $`\mathcal C_{\mathbf x}`$, $`r_{\mathbf x}`$, aperiodicity, limit | `Reflection.factor_complexity`, `Reflection.reflection_complexity`, `Reflection.x_aperiodic`, `Reflection.ratio_limit` |
| Theorem A: $`\mathbf x`$ is the fixed point of $`\mu`$ and is given by a base-3 automaton | `Reflection.x` (definition), `Reflection.phi_images`, `Reflection.x_fixed`, `Reflection.x_unique` |
| Theorem B | `Reflection23.pi_images`, `Reflection23.z_digits`, `Reflection23.z_recurrent`, `Reflection23.z_aperiodic`, `Reflection23.factor_complexity`, `Reflection23.reflection_complexity`, `Reflection23.ratio_limit` |
| Corollary 1 | `Reflection.not_BDPConjecture35` (ternary witness), `Reflection23.not_BDPConjecture35` (binary witness); binary form: `Reflection23.z_aperiodic`, `Reflection23.ratio_limit`, `Reflection23.z_recurrent`, `Reflection23.z_digits`, `Reflection23.factor_complexity` |
| Theorem C | `Spectrum.spectrum_surj_recurrent`, `Spectrum.spectrum_surj`; the construction and its estimates in `ConjRes/Spectrum/` (Section 4) |
| Corollary 2 | `Spectrum.limit_set_eq_finite` (all finite alphabets), `Spectrum.limit_set_eq` (binary), `Spectrum.limit_set_eq_recurrent` (binary, recurrent) |

### 1.4 Prior work and organization

As of 2026-11-30 we know of no earlier counterexample to Conjecture 35, no aperiodic word for which a limit other than $`\tfrac12`$ and $`1`$ had been reported, and no determination of the set of possible limits; the related literature is listed in [docs/prior-work.md](../../docs/prior-work.md). Priority is provisional.

Section 2 fixes notation and proves the general bounds. Section 3 proves Theorems A and B and Corollary 1. Section 4 proves Theorem C and Corollary 2.

---

## 2. Definitions and general bounds

Infinite words are indexed from $`0`$; for an infinite word $`\mathbf u`$, $`\mathbf u[i]`$ is its letter at position $`i`$ and $`\mathbf u[i,j]`$ the factor occupying the positions $`i,\dots,j`$. A finite word is written $`w=w_1\cdots w_m`$; then $`|w|=m`$ and $`w^R=w_m\cdots w_1`$. A *palindrome* is a word with $`w=w^R`$. For an infinite word $`\mathbf u`$ let $`\mathcal L(\mathbf u)`$ be its set of factors, $`\mathcal L_n(\mathbf u)`$ the set of factors of length $`n`$, and $`\mathcal C_{\mathbf u}(n)=|\mathcal L_n(\mathbf u)|`$. For a set $`S`$ of words, $`S^R=\{w^R:w\in S\}`$. We write $`\mathrm{pref}_\ell(w)`$ and $`\mathrm{suff}_\ell(w)`$ for the prefix and the suffix of length $`\ell`$ of $`w`$, and $`[P]\in\{0,1\}`$ for the truth value of a statement $`P`$.

The *reflection complexity* $`r_{\mathbf u}(n)`$ is the number of classes of $`\mathcal L_n(\mathbf u)`$ under the equivalence $`v\sim w\iff w\in\{v,v^R\}`$; the class of $`w`$ is $`\{w,w^R\}\cap\mathcal L_n(\mathbf u)`$ [ACLSS25, Definitions 1 and 3]. A factor $`w\in\mathcal L_n(\mathbf u)`$ is *reflected* if $`w^R\in\mathcal L_n(\mathbf u)`$ and *unreflected* otherwise. Put
```math
\mathrm{Refl}_{\mathbf u}(n)=\#\{w\in\mathcal L_n(\mathbf u):w^R\in\mathcal L_n(\mathbf u)\},\qquad \mathrm{Pal}_{\mathbf u}(n)=\#\{w\in\mathcal L_n(\mathbf u):w=w^R\}.
```

A word $`\mathbf u`$ is *eventually periodic* if there are $`N\ge0`$ and $`p\ge1`$ with $`\mathbf u[i+p]=\mathbf u[i]`$ for all $`i\ge N`$, and *aperiodic* otherwise. It is *recurrent* if each factor occurs infinitely often; equivalently, for all $`n,i,B`$ there is $`j\ge B`$ with $`\mathbf u[j,j+n-1]=\mathbf u[i,i+n-1]`$. These are the conventions of [ACLSS25, BDP26, DP26].

*Morphisms and automatic words.* A morphism $`\psi`$ of the free monoid over an alphabet is *$`k`$-uniform* if $`|\psi(b)|=k`$ for every letter $`b`$, and *prolongable on* a letter $`a`$ if $`\psi(a)`$ begins with $`a`$ and $`|\psi^t(a)|\to\infty`$. Then each $`\psi^t(a)`$ is a prefix of $`\psi^{t+1}(a)`$, and the limit $`\psi^\omega(a)`$ is a fixed point of $`\psi`$. A word $`\mathbf u`$ is *$`k`$-automatic* if there is a deterministic finite automaton with output which, reading the base-$`k`$ expansion of $`i`$ (most significant digit first), outputs $`\mathbf u[i]`$ [AS03]. For the words of Section 3 we exhibit the automata explicitly; they give the same output when the expansion is padded with leading zeros.

**Lemma 2.1** ([ACLSS25, Lemma 8])**.** *For every infinite word $`\mathbf u`$ over a finite alphabet and every $`n\ge0`$,*
```math
2\,r_{\mathbf u}(n)+\mathrm{Refl}_{\mathbf u}(n)=2\,\mathcal C_{\mathbf u}(n)+\mathrm{Pal}_{\mathbf u}(n).\tag{2.1}
```
*Equivalently,*
```math
r_{\mathbf u}(n)=\mathcal C_{\mathbf u}(n)-\frac12\bigl(\mathrm{Refl}_{\mathbf u}(n)-\mathrm{Pal}_{\mathbf u}(n)\bigr).
```

*Proof.* The class of $`w\in\mathcal L_n(\mathbf u)`$ is $`\{w,w^R\}\cap\mathcal L_n(\mathbf u)`$. It has two elements exactly when $`w`$ is reflected and not a palindrome. There are $`\mathrm{Refl}-\mathrm{Pal}`$ such words, and they fall into pairs, so the number of classes is $`\mathcal C-(\mathrm{Refl}-\mathrm{Pal})/2`$. $`\square`$

In [ACLSS25] the identity is written with $`\mathrm{Unr}=\mathcal C-\mathrm{Refl}`$, the number of unreflected factors.

*Lean:* `ConjRes.ReflectionX.two_mul_r_add_Refl`, stated for every word whose set of length-$`n`$ factors is finite (which holds over a finite alphabet) and proved by counting the orbits of the involution $`w\mapsto w^R`$.

**Proposition 2.2** ([ACLSS25, Theorem 9])**.** *For every infinite word $`\mathbf u`$ over a finite alphabet and every $`n\ge0`$, $`\mathcal C_{\mathbf u}(n)\le2\,r_{\mathbf u}(n)`$ and $`r_{\mathbf u}(n)\le\mathcal C_{\mathbf u}(n)`$.*

*Proof.* Palindromes are reflected, so $`\mathrm{Pal}\le\mathrm{Refl}\le\mathcal C`$; insert this into (2.1). $`\square`$

*Lean:* `ConjRes.ReflectionX.C_le_two_mul_r`, `ConjRes.ReflectionX.r_le_C`.

**Corollary 2.3.** *If $`\mathbf u`$ is an infinite word over a finite alphabet and $`r_{\mathbf u}(n)/\mathcal C_{\mathbf u}(n)\to L`$, then $`\tfrac12\le L\le1`$.*

*Proof.* Over a finite alphabet $`\mathcal C_{\mathbf u}(n)\ge1`$, so by Proposition 2.2 every ratio $`r_{\mathbf u}(n)/\mathcal C_{\mathbf u}(n)`$ lies in the closed interval $`[\tfrac12,1]`$, and so does the limit. $`\square`$

*Lean:* `ConjRes.ReflectionX.limit_mem_Icc` (any type with a `Finite` instance as alphabet) and `ConjRes.ReflectionX.limit_mem_Icc_fintype` (the same with a `Fintype` instance, matching the formal statement of Conjecture 35). The finiteness of the alphabet is used: in Lean the cardinality of an infinite set is $`0`$, and for the word $`0\,1\,2\,3\cdots`$ over $`\mathbb N`$ the formal ratio is $`0`$ for every $`n\ge1`$ (`ConjRes.ReflectionX.not_limit_mem_Icc_unrestricted`).

**Lemma 2.4.** *If $`\mathbf u[i+p]=\mathbf u[i]`$ for all $`i\ge N`$, with $`p\ge1`$, then $`\mathcal C_{\mathbf u}(n)\le N+p`$ for every $`n`$. Hence a word whose factor complexity is unbounded is aperiodic.*

*Proof.* The factor of length $`n`$ at a position $`i\ge N+p`$ equals the factor at position $`i-p`$. By induction every factor of length $`n`$ occurs at one of the positions $`0,\dots,N+p-1`$. $`\square`$

*Lean:* `ConjRes.Reflection23.bounded_complexity_of_period`.

---

## 3. Automatic counterexamples: proofs of Theorems A and B

In this section the notation is local. For $`t\ge0`$ put
```math
\ell_t=\frac{3^{t+1}-1}{2},\qquad\text{so that}\qquad \ell_0=1,\quad \ell_1=4,\quad \ell_2=13,\quad \ell_{t+1}=3\ell_t+1,\quad \ell_{t+2}=9\ell_t+4 .
```
For an integer $`i\ge1`$ let $`\nu(i)`$ be the exponent of $`2`$ in $`i`$.

The Lean proofs of Theorems A and B (in `ConjRes/Reflection/` and `ConjRes/Reflection23/`) take a different route from the argument below: they express "the factor at position $`i`$ occurs here for the first time" (and its analogue up to reversal) through the base-$`3`$ digits of $`i`$, check finite automata for these properties in the kernel, and count their accepted inputs; see [lean/README.md](../../lean/README.md#how-the-formal-proofs-work).

### 3.1 Hierarchical words

**Setting (H).** Let $`g`$ be a letter, $`\Sigma`$ an alphabet with $`g\notin\Sigma`$, and $`u_0,u_1,u_2,\dots`$ nonempty words over $`\Sigma`$ such that
* **(H1)** $`u_t`$ is a proper prefix and a suffix of $`u_{t+1}`$, for every $`t\ge0`$;
* **(H2)** $`|u_t|=\ell_t`$ for every $`t\ge0`$.

Put $`w_0=gg`$ and $`w_{t+1}=w_t\,u_t\,w_t`$. Each $`w_t`$ is a prefix of $`w_{t+1}`$, and we let $`\mathbf H=\lim_tw_t`$. By (H1) the words $`u_t`$ also converge, to an infinite word $`\mathbf u_\infty`$ over $`\Sigma`$. By induction $`|w_t|=\ell_t+1`$, since $`2(\ell_t+1)+\ell_t=\ell_{t+1}+1`$. By (H1), for each $`\alpha\ge0`$ all the words $`u_t`$ with $`\ell_t\ge\alpha`$ have the same suffix of length $`\alpha`$, which we call $`S_\alpha`$, and all of them have the prefix $`\mathrm{pref}_\alpha(\mathbf u_\infty)`$. Finally put $`M_t=|w_t|+\ell_{t+1}=4\ell_t+2`$, so that $`2M_t=\ell_{t+2}-\ell_t`$.

**Lemma 3.1 (ruler structure).**\
(a) *For every $`t\ge0`$,*
```math
w_t=gg\,u_{\nu(1)}\,gg\,u_{\nu(2)}\,gg\cdots u_{\nu(2^t-1)}\,gg.
```
*Hence $`\mathbf H=G_0E_1G_1E_2G_2\cdots`$ with $`G_i=gg`$ for $`i\ge0`$ and $`E_i=u_{\nu(i)}`$ for $`i\ge1`$.*\
(b) *The maximal runs of the letter $`g`$ in $`\mathbf H`$ are exactly the words $`G_i`$ (the* markers), *and the maximal runs of letters of $`\Sigma`$ are exactly the blocks $`E_i`$.*\
(c) *Let $`i=2^j(2r+1)`$ with $`j,r\ge0`$. The $`|w_j|`$ letters that follow $`E_i`$ in $`\mathbf H`$ form $`w_j`$, and they are followed by $`E_{i+2^j}=u_{j+1+\nu(r+1)}`$. The $`|w_j|`$ letters that precede $`E_i`$ form $`w_j`$ as well; if $`r\ge1`$ they are preceded by $`E_{i-2^j}=u_{j+1+\nu(r)}`$, and if $`r=0`$ they are the prefix of $`\mathbf H`$.*

*Proof.* (a) By induction on $`t`$: in $`w_{t+1}=w_tu_tw_t`$ the first copy of $`w_t`$ contributes the blocks $`1,\dots,2^t-1`$, the middle block is $`u_t=u_{\nu(2^t)}`$, and block $`2^t+s`$ with $`1\le s\lt 2^t`$ is block $`s`$ of the second copy, which is $`u_{\nu(s)}=u_{\nu(2^t+s)}`$. (b) holds because the $`u_t`$ are nonempty words over $`\Sigma`$. (c) For $`1\le s\lt 2^j`$ we have $`\nu(i+s)=\nu(i-s)=\nu(2^j-s)=\nu(s)`$, because $`\nu(s)\lt j\le\nu(i)`$. By (a), the stretch $`G_iE_{i+1}G_{i+1}\cdots E_{i+2^j-1}G_{i+2^j-1}`$ is therefore $`w_j`$, and so is $`G_{i-2^j}E_{i-2^j+1}\cdots E_{i-1}G_{i-1}`$ if $`r\ge1`$, and $`G_0E_1\cdots E_{2^j-1}G_{2^j-1}`$ if $`r=0`$. Finally $`i+2^j=2^{j+1}(r+1)`$ and $`i-2^j=2^{j+1}r`$. $`\square`$

**Lemma 3.2.** *$`\mathbf H`$ is recurrent.*

*Proof.* Since $`w_{T+1}`$ ends with $`w_T`$, the word $`w_t`$ is a suffix of $`w_T`$ for every $`T\ge t`$, so it occurs in $`\mathbf H`$ at the positions $`|w_T|-|w_t|`$, which are unbounded. Every factor of $`\mathbf H`$ lies in some $`w_t`$. $`\square`$

**Proposition 3.3 (factor complexity).** *For every $`n\ge1`$,*
```math
\mathcal C_{\mathbf H}(n)=\mathcal C_{\mathbf u_\infty}(n)+2n-1.
```

*Proof.* For $`n=1`$ the letters of $`\mathbf H`$ are $`g`$ and the letters of $`\mathbf u_\infty`$. Let $`n\ge2`$. For a word $`w`$ let $`\mathrm{run}_g(w)`$ be the number of maximal runs of $`g`$ in $`w`$, and split $`\mathcal L_n(\mathbf H)`$ into the sets $`\mathcal I_n`$, $`\mathcal O_n`$ and $`\mathcal T_n`$ of factors with $`\mathrm{run}_g=0`$, $`\mathrm{run}_g=1`$ and $`\mathrm{run}_g\ge2`$.

*(a) $`\mathcal I_n=\mathcal L_n(\mathbf u_\infty)`$.* A window without $`g`$ lies in one block $`E_i`$, which is a prefix of $`\mathbf u_\infty`$. Conversely, every factor of $`\mathbf u_\infty`$ lies in some $`u_t=E_{2^t}`$.

*(b) $`|\mathcal O_n|=\min(n-1,4)+2`$.* Let $`w\in\mathcal O_n`$, and write $`w=p\varrho s`$ where $`\varrho`$ is the run of $`g`$ and $`p,s\in\Sigma^*`$. In an occurrence of $`w`$, $`\varrho`$ is the intersection of the window with some marker $`G_i`$.\
(i) $`\varrho=gg`$. Then $`p`$ is a suffix of $`E_i`$ (and $`p=\varepsilon`$ if $`i=0`$), and $`s`$ is a prefix of $`E_{i+1}`$. One of $`i,i+1`$ is odd, and the corresponding block is $`u_0`$, of length $`1`$. Hence $`w=S_\alpha\,gg\,\mathrm{pref}_\beta(\mathbf u_\infty)`$ with $`\alpha+\beta=n-2`$ and $`\min(\alpha,\beta)\le1`$. Conversely, each such word occurs with a single run of $`g`$: if $`\alpha\le1`$ take $`i=2^e-1`$ with $`e\ge1`$ and $`\ell_e\ge\beta`$ (then $`E_i=u_0`$ and $`E_{i+1}=u_e`$), and if $`\beta\le1`$ take $`i=2^e`$ with $`\ell_e\ge\alpha`$ (then $`E_i=u_e`$ and $`E_{i+1}=u_0`$). The number of $`\alpha\in[0,n-2]`$ with $`\alpha\le1`$ or $`n-2-\alpha\le1`$ is $`\min(n-1,4)`$, and different values of $`\alpha`$ give different words.\
(ii) $`\varrho=g`$. The window contains one letter of $`G_i`$ but not the other, so it ends with the first letter of $`G_i`$ or begins with the second one. Hence $`w=S_{n-1}\,g`$ or $`w=g\,\mathrm{pref}_{n-1}(\mathbf u_\infty)`$. Both words occur, around a block $`u_e`$ with $`\ell_e\ge n-1`$, and they differ from each other and from the words in (i).

*(c) The size of $`\mathcal T_n`$ is*
```math
|\mathcal T_n|=\sum_{\substack{j\ge0\\ \ell_j\le n-2}}\min(n-\ell_j-1,\ 2M_j).
```
Let $`w\in\mathcal T_n`$ and fix an occurrence of $`w`$. Call a run of letters of $`\Sigma`$ in $`w`$ *inner* if it is neither a prefix nor a suffix of $`w`$. An inner run is bordered inside the window by letters $`g`$ on both sides, so by Lemma 3.1(b) it is a complete block $`E_i`$; since $`\mathrm{run}_g(w)\ge2`$, there is at least one inner run. Let $`\ell_j`$ be the largest length of an inner run. *This run is unique:* if $`E_i`$ and $`E_{i'}`$ with $`i\lt i'`$ were inner runs with $`\nu(i)=\nu(i')=j`$, write $`i=2^jo`$ and $`i'=2^jo'`$ with odd $`o\lt o'`$; then $`i''=2^j(o+1)`$ lies strictly between $`i`$ and $`i'`$, and $`\nu(i'')\gt j`$, so $`E_{i''}`$ would be an inner run longer than $`\ell_j`$. Let $`a,b\ge1`$ be the numbers of letters of $`w`$ before and after this run, so that $`a+\ell_j+b=n`$. The pair $`(j,a)`$ is determined by the word $`w`$; we call it the *parameter* of $`w`$. For $`a,b\ge1`$ let $`\lambda_j(a)`$ be the suffix of length $`a`$ of $`S_a\,w_j`$, and $`\rho_j(b)`$ the prefix of length $`b`$ of $`w_j\,\mathrm{pref}_b(\mathbf u_\infty)`$.

*Claim 1: $`w=\lambda_j(a)\,u_j\,\rho_j(b)`$, and $`\min(a,b)\le M_j`$.* In the occurrence, the longest inner run is a block $`E_i`$ with $`i=2^j(2r+1)`$. By Lemma 3.1(c) the $`|w_j|`$ letters before $`E_i`$ form $`w_j`$. If $`r=0`$, this $`w_j`$ is the prefix of $`\mathbf H`$, so $`a\le|w_j|`$, and the $`a`$ letters before $`E_i`$ form the suffix of length $`a`$ of $`w_j`$, which is $`\lambda_j(a)`$. If $`r\ge1`$, this $`w_j`$ is preceded by the block $`E_{i-2^j}=u_{j'}`$ with $`j'=j+1+\nu(r)\gt j`$, which in turn is preceded by a letter $`g`$. If $`a\ge|w_j|+\ell_{j'}+1`$, the window would contain $`E_{i-2^j}`$ together with the letters $`g`$ on both sides of it, an inner run longer than $`\ell_j`$. So $`a\le|w_j|+\ell_{j'}`$, and the $`a`$ letters before $`E_i`$ form the suffix of length $`a`$ of $`u_{j'}w_j`$, which is $`\lambda_j(a)`$ by (H1). Symmetrically, $`b\le|w_j|+\ell_{j''}`$ with $`j''=j+1+\nu(r+1)`$, and the $`b`$ letters after $`E_i`$ form $`\rho_j(b)`$. Finally, if $`r=0`$ then $`a\le|w_j|\le M_j`$; if $`r`$ is odd then $`j'=j+1`$ and $`a\le M_j`$; and if $`r\ge2`$ is even then $`r+1`$ is odd, $`j''=j+1`$ and $`b\le M_j`$.

*Claim 2: if $`\ell_j\le n-2`$, $`1\le a\le n-\ell_j-1`$, $`b=n-\ell_j-a`$ and $`\min(a,b)\le M_j`$, then $`\lambda_j(a)u_j\rho_j(b)\in\mathcal T_n`$, with parameter $`(j,a)`$.* Suppose $`a\le M_j`$. Choose $`s\ge1`$ with $`|w_j|+\ell_{j+1+s}\ge b`$, let $`r=2^s-1`$ and $`i=2^j(2r+1)`$. By Lemma 3.1(c), around $`E_i=u_j`$ the word $`\mathbf H`$ reads $`g\,u_{j+1}\,w_j\,u_j\,w_j\,u_{j+1+s}\,g`$. The window formed by the last $`a`$ letters before $`E_i`$, the block $`E_i`$ and the first $`b`$ letters after it lies inside $`u_{j+1}w_jE_iw_ju_{j+1+s}`$, so by (H1) it reads $`\lambda_j(a)u_j\rho_j(b)`$. The run $`E_i`$ is inner in this window, because $`w_j`$ begins and ends with $`g`$ and $`a,b\ge1`$. The other inner runs lie inside the two copies of $`w_j`$, so they are blocks $`u_{\nu(s')}`$ with $`s'\lt 2^j`$, which are shorter than $`u_j`$; and the blocks $`u_{j+1}`$ and $`u_{j+1+s}`$ are not inner, since the window does not reach the letters $`g`$ beyond them. So the parameter is $`(j,a)`$. If $`b\le M_j`$, use $`r=2^s`$ with $`|w_j|+\ell_{j+1+s}\ge a`$ instead.

By the two claims, $`w\mapsto(j,a)`$ is a bijection from $`\mathcal T_n`$ onto the set of pairs $`(j,a)`$ with $`\ell_j\le n-2`$, $`1\le a\le n-\ell_j-1`$ and $`\min(a,n-\ell_j-a)\le M_j`$. For fixed $`j`$ put $`n'=n-\ell_j\ge2`$; the excluded values of $`a`$ are those with $`M_j\lt a\lt n'-M_j`$, so the number of admissible $`a`$ is $`(n'-1)-\max(0,n'-1-2M_j)=\min(n'-1,2M_j)`$.

*(d) Evaluation.* Write $`y_+=\max(y,0)`$. For $`c\ge0`$ and $`y\ge0`$ we have $`\min(y,c)=y-(y-c)_+`$. With $`y=n-1-\ell_j`$ and $`c=2M_j=\ell_{j+2}-\ell_j`$, the term of index $`j`$ in (c) equals $`(n-1-\ell_j)_+-(n-1-\ell_{j+2})_+`$, and this expression also vanishes for the indices $`j`$ with $`\ell_j\gt n-2`$. The sum over all $`j\ge0`$ telescopes:
```math
|\mathcal T_n|=\sum_{j\ge0}\bigl[(n-1-\ell_j)_+-(n-1-\ell_{j+2})_+\bigr]=(n-1-\ell_0)_++(n-1-\ell_1)_+=(n-2)+(n-5)_+ .
```
Together with (b),
```math
|\mathcal O_n|+|\mathcal T_n|=\min(n-1,4)+2+(n-2)+(n-5)_+=2n-1\qquad(n\ge2).
```
Adding (a) proves the proposition. $`\square`$

**Proposition 3.4 (the symmetric case).** *If every $`u_t`$ is a palindrome, then every $`w_t`$ is a palindrome, $`\mathcal L(\mathbf H)`$ is closed under reversal, and*
```math
\mathrm{Pal}_{\mathbf H}(n)=\mathrm{Pal}_{\mathbf u_\infty}(n)+1\qquad(n\ge5).
```

*Proof.* By induction $`w_{t+1}^R=w_t^Ru_t^Rw_t^R=w_{t+1}`$, and every factor of $`\mathbf H`$ lies in some $`w_t`$. We count palindromes in the decomposition of the previous proof. Those of $`\mathcal I_n`$ are the palindromes of $`\mathcal L_n(\mathbf u_\infty)`$. A palindrome $`p\varrho s`$ in $`\mathcal O_n`$ needs $`|p|=|s|`$; this is impossible in case (ii) and forces $`n\le4`$ in case (i). Let $`w\in\mathcal T_n`$ have parameter $`(j,a)`$. Its reversal lies in $`\mathcal T_n`$ and has parameter $`(j,b)`$, so, by injectivity of the parametrization, $`w`$ is a palindrome iff $`a=b`$. Thus the palindromes of $`\mathcal T_n`$ correspond to the indices $`j`$ with $`n-\ell_j`$ even and $`1\le(n-\ell_j)/2\le M_j`$, that is, with $`\ell_j+2\le n\le\ell_{j+2}`$ and $`n\equiv\ell_j\pmod2`$. Since $`\ell_{t+1}=3\ell_t+1`$, consecutive numbers $`\ell_t`$ have different parities, so $`\ell_j\equiv j+1\pmod2`$. For $`j`$ in a fixed residue class modulo $`2`$, the intervals $`[\ell_j+2,\ell_{j+2}]`$ follow each other without gaps or overlaps among the integers of the parity of $`\ell_j`$ (the next one starts at $`\ell_{j+2}+2`$). Hence every odd $`n\ge\ell_0+2=3`$ and every even $`n\ge\ell_1+2=6`$ has exactly one such index $`j`$, and in particular every $`n\ge5`$ does. $`\square`$

**The bottom level.** Take $`g=1`$, $`\Sigma=\{2\}`$ and $`u_t=2^{\ell_t}`$. This gives the word $`\mathbf c=\lim_tc_t`$ with $`c_0=11`$ and $`c_{t+1}=c_t2^{\ell_t}c_t`$,
```math
\mathbf c=11\,2\,11\,2222\,11\,2\,11\,2^{13}\,11\,2\,11\cdots .
```
Here $`\mathbf u_\infty=2^\omega`$ has one factor of each length, which is a palindrome, so Propositions 3.3 and 3.4 give
```math
\mathcal C_{\mathbf c}(n)=2n\ \ (n\ge1),\qquad \mathcal L(\mathbf c)\ \text{is closed under reversal},\qquad \mathrm{Pal}_{\mathbf c}(n)=2\ \ (n\ge5). \tag{3.1}
```
The word $`\mathbf c`$ is the fixed point of the morphism $`\psi:1\mapsto112`$, $`2\mapsto222`$: indeed $`\psi^{t+1}(1)=c_t2^{\ell_t}`$ by induction, because
```math
\psi^{t+2}(1)=\psi^{t+1}(1)\psi^{t+1}(1)\psi^{t+1}(2)=c_t2^{\ell_t}c_t2^{\ell_t}2^{3^{t+1}}
```
and $`\ell_t+3^{t+1}=\ell_{t+1}`$. After renaming $`1,2`$ as $`0,1`$ it is the fixed point of $`0\mapsto001`$, $`1\mapsto111`$ of [BDP26, Example 32].

### 3.2 The levels of $`\mathbf x`$

Let $`\mu`$ be the morphism $`0\mapsto001`$, $`1\mapsto211`$, $`2\mapsto222`$ and $`P^{(j)}_t=\mu^t(j)`$ for $`j\in\{0,1,2\}`$ and $`t\ge0`$. Then $`P^{(2)}_t=2^{3^t}`$, and since $`\mu^{t+1}(j)=\mu^t(\mu(j))`$,
```math
P^{(0)}_{t+1}=P^{(0)}_t\,P^{(0)}_t\,P^{(1)}_t,\qquad P^{(1)}_{t+1}=P^{(2)}_t\,P^{(1)}_t\,P^{(1)}_t. \tag{3.2}
```
Define the blocks
```math
U^{(0)}_t=P^{(1)}_0P^{(1)}_1\cdots P^{(1)}_t,\qquad U^{(1)}_t=P^{(2)}_t\cdots P^{(2)}_1P^{(2)}_0=2^{\ell_t},
```
for $`j\in\{0,1\}`$ the words $`w^{(j)}_0=jj`$ and $`w^{(j)}_{t+1}=w^{(j)}_t\,U^{(j)}_t\,w^{(j)}_t`$, and the infinite words $`\mathbf A_j=\lim_tw^{(j)}_t`$; put $`\mathbf A_2=2^\omega`$. So $`w^{(1)}_t=c_t`$ and $`\mathbf A_1=\mathbf c`$. Let $`\mathcal L_j=\bigcup_t\mathcal L(P^{(j)}_t)`$ be the set of factors of the words $`\mu^t(j)`$, $`t\ge0`$.

**Lemma 3.5.** *Let $`j\in\{0,1\}`$.*\
(a) *$`|U^{(j)}_t|=\ell_t`$, $`P^{(0)}_{t+1}=w^{(0)}_tU^{(0)}_t`$ and $`P^{(1)}_{t+1}=U^{(1)}_tw^{(1)}_t`$.*\
(b) *$`U^{(j)}_t`$ is a proper prefix and a suffix of $`U^{(j)}_{t+1}`$, and a factor of $`P^{(j+1)}_{t+1}`$.*\
(c) *$`\mathbf A_j`$ satisfies (H) with $`g=j`$, $`\Sigma=\{j+1,\dots,2\}`$ and $`u_t=U^{(j)}_t`$. Moreover $`\mathcal L(\mathbf A_j)=\mathcal L_j`$, and the limit $`\mathbf u_\infty`$ of the blocks $`U^{(j)}_t`$ has the language $`\mathcal L(\mathbf A_{j+1})`$.*\
(d) *$`\mathbf A_0=\mu^\omega(0)=\mathbf x`$.*

*Proof.* (a) $`|U^{(j)}_t|=\sum_{s\le t}3^s=\ell_t`$. For $`t=0`$ the identities read $`\mu(0)=00\,1`$ and $`\mu(1)=2\,11`$. Suppose they hold for $`t`$. Then by (3.2)
```math
P^{(0)}_{t+2}=P^{(0)}_{t+1}P^{(0)}_{t+1}P^{(1)}_{t+1}=w^{(0)}_tU^{(0)}_tw^{(0)}_tU^{(0)}_tP^{(1)}_{t+1}=w^{(0)}_{t+1}U^{(0)}_{t+1},
```
because $`U^{(0)}_{t+1}=U^{(0)}_tP^{(1)}_{t+1}`$; and
```math
P^{(1)}_{t+2}=P^{(2)}_{t+1}P^{(1)}_{t+1}P^{(1)}_{t+1}=P^{(2)}_{t+1}U^{(1)}_tw^{(1)}_tU^{(1)}_tw^{(1)}_t=U^{(1)}_{t+1}w^{(1)}_{t+1},
```
because $`U^{(1)}_{t+1}=P^{(2)}_{t+1}U^{(1)}_t`$.\
(b) For $`j=1`$, $`U^{(1)}_t=2^{\ell_t}`$ and $`P^{(2)}_{t+1}=2^{3^{t+1}}`$, and the claims are clear. Let $`j=0`$ and write $`P_t=P^{(1)}_t`$, $`U_t=U^{(0)}_t`$. Then $`U_{t+1}=U_tP_{t+1}`$, so $`U_t`$ is a prefix of $`U_{t+1}`$, and a proper one because $`\ell_t\lt\ell_{t+1}`$. By (3.2), $`P_{s+1}=P^{(2)}_sP_sP_s`$, and by induction on $`s`$ the word $`P_{s+1}`$ ends with $`P_0P_1\cdots P_s=U_s`$: for $`s=0`$, $`P_1=211`$ ends with $`P_0=1`$; for $`s\ge1`$, $`P_{s+1}`$ ends with $`P_sP_s`$, and the first of these two copies ends with $`U_{s-1}`$. So $`U_t`$ is a factor of $`P_{t+1}`$ and a suffix of $`U_{t+1}=U_tP_{t+1}`$.\
(c) (H2) is (a) and (H1) is (b), and $`j\notin\Sigma`$. By (a), $`w^{(j)}_t`$ is a factor of $`P^{(j)}_{t+1}`$, which is a factor of $`w^{(j)}_{t+1}=w^{(j)}_tU^{(j)}_tw^{(j)}_t`$; hence $`\mathcal L(\mathbf A_j)=\mathcal L_j`$. The word $`P^{(j+1)}_t`$ is a factor of $`U^{(j)}_t`$, which by (b) is a factor of $`P^{(j+1)}_{t+1}`$; hence
```math
\mathcal L(\mathbf u_\infty)=\bigcup_t\mathcal L(U^{(j)}_t)=\mathcal L_{j+1},
```
which equals $`\mathcal L(\mathbf A_1)`$ by the first part if $`j=0`$, and $`\{2^n:n\ge0\}=\mathcal L(\mathbf A_2)`$ if $`j=1`$.\
(d) By (a), $`w^{(0)}_t`$ is a prefix of $`P^{(0)}_{t+1}=\mu^{t+1}(0)`$. $`\square`$

From now on write $`U_t=U^{(0)}_t`$, so that $`\mathbf x=\mathbf A_0=G_0E_1G_1E_2\cdots`$ with $`G_i=00`$ and $`E_i=U_{\nu(i)}`$, and $`U_0=1`$, $`U_1=1211`$, $`U_2=1211222211211`$.

**Lemma 3.6 (local shape).** *In $`\mathbf x`$:*\
(i) *the letter $`0`$ occurs only in the markers $`G_i=00`$, and the blocks $`E_i`$ with odd $`i`$ are $`U_0=1`$;*\
(ii) *for $`t\ge1`$ the block $`U_t`$ begins with $`12`$ and ends with $`11`$;*\
(iii) *every marker $`G_i`$ with $`i\ge1`$ is immediately preceded by $`01`$ or by $`11`$, and every marker is immediately followed by $`10`$ or by $`12`$;*\
(iv) *none of the words $`0011`$, $`2100`$, $`011`$, $`210`$ is a factor of $`\mathbf x`$.*

*Proof.* (i) is Lemma 3.1(a),(b), and $`U_0=P^{(1)}_0=1`$. (ii) Write $`P_t=P^{(1)}_t`$; then $`P_1=211`$. The block $`U_t=P_0P_1\cdots P_t`$ begins with $`P_0P_1=1\,211`$, and $`P_t`$ ends with $`P_{t-1}`$ by (3.2), hence with $`P_1`$, hence with $`11`$. (iii) By Lemma 3.1(a): for odd $`i`$, $`G_i`$ is preceded by $`E_i=1`$, which is preceded by $`G_{i-1}=00`$, and it is followed by $`E_{i+1}=U_{\nu(i+1)}`$ with $`\nu(i+1)\ge1`$; for even $`i\ge2`$, $`G_i`$ is preceded by $`E_i=U_{\nu(i)}`$ with $`\nu(i)\ge1`$ and followed by $`E_{i+1}=1`$ and $`G_{i+1}`$; and $`G_0`$ is followed by $`E_1=1`$ and $`G_1`$. Now use (ii). (iv) By (i), every occurrence of $`00`$ is a marker, so $`0011`$ and $`2100`$ are not factors, by (iii). In $`011`$ the letter $`0`$ is followed by a letter $`\ne0`$, so it is the last letter of a marker, and by (iii) a marker is not followed by $`11`$. In $`210`$ the letter $`0`$ is preceded by a letter $`\ne0`$, so it is the first letter of a marker $`G_i`$ with $`i\ge1`$, which by (iii) is not preceded by $`21`$. $`\square`$

**Lemma 3.7 (non-reflectability).** *Let $`w\in\mathcal L(\mathbf x)`$ contain the letter $`0`$ and have length $`|w|\ge8`$. Then $`w^R\notin\mathcal L(\mathbf x)`$.*

*Proof.* By Lemma 3.1(a) and Lemma 3.6(i) the markers come in pairs: for odd $`i`$ the word $`G_{i-1}E_iG_i=00100`$ occupies an interval $`[q,q+4]`$, and every letter $`0`$ of $`\mathbf x`$ lies in exactly one such interval. By Lemma 3.6(ii),(iii), $`\mathbf x[q+5,q+6]=12`$, and if $`q\gt 0`$, then $`\mathbf x[q-2,q-1]=11`$. Take an occurrence $`[p,e]`$ of $`w`$ that contains a position of $`[q,q+4]`$ carrying the letter $`0`$. If $`e\ge q+6`$, then either $`p\le q+3`$ and $`w`$ contains $`\mathbf x[q+3,q+6]=0012`$, or $`p=q+4`$ and $`w`$ begins with $`012`$. If $`e\le q+5`$, $`q\gt 0`$ and $`p\le q-2`$, then either $`e\ge q+1`$ and $`w`$ contains $`\mathbf x[q-2,q+1]=1100`$, or $`e=q`$ and $`w`$ ends with $`110`$. In the remaining cases $`[p,e]\subseteq[q-1,q+5]`$, or $`q=0`$ and $`[p,e]\subseteq[0,5]`$; both contradict $`|w|\ge8`$. Correspondingly, $`w^R`$ contains $`2100`$ or $`0011`$, or ends with $`210`$, or begins with $`011`$, and none of these is possible in a factor of $`\mathbf x`$, by Lemma 3.6(iv). $`\square`$

### 3.3 Proof of Theorem A

By Lemma 3.5(c) and Proposition 3.3, for $`n\ge1`$,
```math
\mathcal C_{\mathbf A_1}(n)=\mathcal C_{\mathbf A_2}(n)+2n-1=2n\quad\text{(as in (3.1))},\qquad \mathcal C_{\mathbf x}(n)=\mathcal C_{\mathbf A_1}(n)+2n-1=4n-1.
```

By Proposition 3.3(a) and Lemma 3.5(c), the factors of $`\mathbf x`$ in which the letter $`0`$ does not occur are exactly the factors of $`\mathbf c=\mathbf A_1`$. Let $`n\ge8`$. A factor of length $`n`$ that contains $`0`$ is unreflected, by Lemma 3.7. Every factor of $`\mathbf c`$ is reflected, by (3.1). Therefore the reflected factors of $`\mathbf x`$ of length $`n`$ are exactly the elements of $`\mathcal L_n(\mathbf c)`$, which gives $`\mathrm{Refl}_{\mathbf x}(n)=2n`$ and, since palindromes are reflected, $`\mathrm{Pal}_{\mathbf x}(n)=\mathrm{Pal}_{\mathbf c}(n)=2`$. By (2.1),
```math
r_{\mathbf x}(n)=4n-1-\frac12(2n-2)=3n\qquad(n\ge8).
```
The word $`\mathbf x`$ is aperiodic by Lemma 2.4 because $`\mathcal C_{\mathbf x}`$ is unbounded (it is also recurrent, by Lemma 3.2; this is used below for $`\mathbf z`$). It is $`3`$-automatic: the automaton with states $`0,1,2`$, initial state $`0`$, transitions $`\delta(q,c)=\mu(q)[c]`$ (the letter at position $`c`$ of $`\mu(q)`$) for the digits $`c\in\{0,1,2\}`$, and output equal to the state, reads the base-$`3`$ expansion of $`i`$, most significant digit first, and outputs $`\mathbf x[i]`$, because $`\mathbf x[3i+c]=\mu(\mathbf x[i])[c]`$ and $`\delta(0,0)=0`$. Finally $`r_{\mathbf x}(n)/\mathcal C_{\mathbf x}(n)=3n/(4n-1)\to\tfrac34`$. $`\square`$

*Lean:* `ConjRes.Reflection.x` is defined by the recursion $`\mathbf x[0]=0`$, $`\mathbf x[i]=\delta(\mathbf x[\lfloor i/3\rfloor],\,i\bmod3)`$ for $`i\ge1`$, with $`\delta`$ given by `digit`; this is the automaton above. `phi_images`, `x_fixed` and `x_unique` show that it is the fixed point of $`\mu`$ beginning with $`0`$. `factor_complexity` ($`\mathcal C_{\mathbf x}(n)=4n-1`$, $`n\ge1`$), `reflection_complexity` ($`r_{\mathbf x}(n)=3n`$, $`n\ge8`$), `x_aperiodic` (proved directly from $`\mathbf x[3^t]=0`$ and $`\mathbf x[6\cdot3^t+k]=2`$ for $`k\lt 3^t`$) and `ratio_limit`. The recurrence of $`\mathbf z`$ (`ConjRes.Reflection23.z_recurrent`) is proved from the identity $`\mathbf x[3^t+k]=\mathbf x[k]`$ for $`k\lt 3^t`$ (private lemma `prefix_copy` in `ConjRes/Reflection23/Theorem2.lean`): the factor of length $`n`$ at position $`i`$ reappears at position $`3^t+i`$ whenever $`3^t\gt i+n`$.

### 3.4 The binary coding: proof of Theorem B

In this subsection $`\mathbf x=\mathbf A_0`$, $`\mathbf c=\mathbf A_1`$ and $`U_t=U^{(0)}_t`$, so that $`\mathbf x=G_0E_1G_1E_2\cdots`$ with $`G_i=00`$ and $`E_i=U_{\nu(i)}`$.

**Lemma 3.8.**\
(a) *$`U_t=1^{-1}c_t`$ (that is, $`c_t`$ without its first letter) and $`U_{t+1}=U_t\,2^{\ell_t}\,c_t`$ for every $`t\ge0`$. Every $`U_t`$ begins and ends with $`1`$, and for $`t\ge1`$ it begins and ends with $`1211`$.*\
(b) *The maximal runs of $`0`$ in $`\mathbf x`$ are the markers $`G_i=00`$. Every $`0`$ of $`\mathbf x`$ lies in a block $`G_{i-1}E_iG_i=00100`$ with $`i`$ odd. If this block occupies $`[q,q+4]`$, then $`\mathbf x[q+5,q+8]=1211`$, and if $`q\gt 0`$, then $`\mathbf x[q-4,q-1]=1211`$. Every marker is followed by $`10`$ or by $`12`$, and every marker other than $`G_0`$ is preceded by $`1`$.*\
(c) *The maximal runs of $`2`$ in $`\mathbf x`$ have lengths in $`\{\ell_t:t\ge0\}=\{1,4,13,\dots\}`$, and each of them is preceded by $`1`$ and followed by $`11`$.*\
(d) *The words $`02`$ and $`20`$ are not factors of $`\mathbf x`$, and the factors of $`\mathbf x`$ that do not contain $`0`$ are exactly the factors of $`\mathbf c`$.*

*Proof.* (a) By Lemma 3.5(a), $`P^{(1)}_{t+1}=U^{(1)}_tw^{(1)}_t=2^{\ell_t}c_t`$. As $`U_{t+1}=U_tP^{(1)}_{t+1}`$, this is the second identity, and the first follows by induction from $`U_0=1=1^{-1}c_0`$ and $`1^{-1}c_{t+1}=1^{-1}c_t\,2^{\ell_t}c_t`$. Every $`c_t`$ begins and ends with $`11`$, and for $`t\ge1`$ it begins and ends with $`c_1=11211`$; this gives the last statement.\
(b) The first statement is Lemma 3.1(b). The blocks $`E_i`$ with odd $`i`$ equal $`U_0=1`$, so the markers come in the pairs $`G_{i-1}E_iG_i`$ with $`i`$ odd. Such a block is followed by $`E_{i+1}=U_t`$ with $`t=\nu(i+1)\ge1`$, and if $`i\ge3`$ (equivalently $`q\gt 0`$) it is preceded by $`E_{i-1}=U_{t'}`$ with $`t'=\nu(i-1)\ge1`$; now use (a). So the first marker of a pair is followed by $`10`$, the second one by $`12`$, and every marker $`G_i`$ with $`i\ge1`$ is preceded by the last letter $`1`$ of $`E_i`$.\
(c) The letter $`2`$ occurs only in the blocks $`E_i`$, which begin and end with $`1`$ by (a). So a maximal run of $`2`$ in $`\mathbf x`$ lies inside some $`U_t=1^{-1}c_t`$, where it is a maximal run of $`2`$ in $`c_t`$. In $`\mathbf c`$ these runs are the blocks $`2^{\ell_s}`$, each preceded and followed by the marker $`11`$ of $`\mathbf c`$ (Lemma 3.1 for $`\mathbf c`$). Inside $`1^{-1}c_t`$ such a run is still followed by $`11`$, as $`c_t`$ ends with $`11`$, and it is preceded at least by $`1`$.\
(d) By (b), a letter $`0`$ is adjacent only to the letters $`0`$ and $`1`$. The second statement was shown in Section 3.3. $`\square`$

Let $`\pi`$ be the coding $`0,2\mapsto0`$, $`1\mapsto1`$, and $`\mathbf z=\pi(\mathbf x)`$.

**Lemma 3.9 (decoding).** *Let $`n\ge4`$ and $`v\in\mathcal L_n(\mathbf z)`$. Then $`v`$ has at most two preimages $`u\in\mathcal L_n(\mathbf x)`$, $`\pi(u)=v`$. If it has two, they are $`S0^k`$ and $`S2^k`$ for some $`k\in\{1,2\}`$ and some word $`S`$ that ends with $`1`$.*

*Proof.* Let $`u\in\mathcal L_n(\mathbf x)`$ with $`\pi(u)=v`$. The letters $`1`$ of $`u`$ are at the positions of the letters $`1`$ of $`v`$. Let $`R`$ be a maximal run of $`0`$ in $`v`$. The corresponding part of $`u`$ is a run over $`\{0,2\}`$, hence, by Lemma 3.8(d), a run of a single letter, which we call the letter of $`R`$. We show that the letter of $`R`$ is determined by $`v`$, unless $`R`$ is a final run of length at most $`2`$ preceded by $`1`$.
* If $`R`$ is preceded and followed by $`1`$ inside $`v`$, the corresponding run of $`u`$ is a maximal run of $`\mathbf x`$. If $`|R|=2`$, its letter is $`0`$, since runs of $`2`$ have lengths in $`\{1,4,13,\dots\}`$; otherwise its letter is $`2`$, since runs of $`0`$ have length $`2`$ (Lemma 3.8(b),(c)).
* If $`|R|\ge3`$, the letter of $`R`$ is $`2`$. In particular, if $`v=0^n`$, then $`u=2^n`$.
* If $`R`$ is an initial run of length $`k\le2`$ and $`v\ne0^n`$, then $`R`$ is followed in $`v`$ by a letter $`1`$ and then by a further letter $`v[k+1]`$, which exists because $`n\ge4`$. If the letter of $`R`$ is $`0`$, the run is the end of a marker, which is followed by $`10`$ or $`12`$, so $`v[k+1]=0`$; if it is $`2`$, the run is the end of a run of $`2`$, which is followed by $`11`$, so $`v[k+1]=1`$.

So $`u`$ is determined by $`v`$, except for the letter of a final run $`0^k`$ with $`k\le2`$ that is preceded by $`1`$. $`\square`$

For $`m\ge1`$ and $`k\in\{1,2\}`$ let $`\mathrm{Amb}_k(m)`$ be the number of words $`S\in\mathcal L_m(\mathbf x)`$ that end with $`1`$ and satisfy $`S0^k\in\mathcal L(\mathbf x)`$ and $`S2^k\in\mathcal L(\mathbf x)`$. By Lemma 3.9, $`\pi`$ maps $`\mathcal L_n(\mathbf x)`$ onto $`\mathcal L_n(\mathbf z)`$, and a word $`v\in\mathcal L_n(\mathbf z)`$ has two preimages exactly when $`v=\pi(S)0^k`$ for a word $`S`$ counted by $`\mathrm{Amb}_k(n-k)`$; the pair $`(k,S)`$ is determined by $`v`$, since $`k`$ is the length of the final run of $`0`$ in $`v`$ and $`S`$ is the common part of the two preimages. Hence
```math
\mathcal C_{\mathbf z}(n)=\mathcal C_{\mathbf x}(n)-\mathrm{Amb}_1(n-1)-\mathrm{Amb}_2(n-2)\qquad(n\ge4). \tag{3.3}
```
For a word $`S`$ that ends with $`1`$ we have $`S00\in\mathcal L(\mathbf x)`$ iff $`S0\in\mathcal L(\mathbf x)`$, because a $`0`$ preceded by $`1`$ is the first letter of a marker.

**Lemma 3.10.** *For $`m\ge1`$, $`\mathrm{Amb}_1(m)=1+[m\ge2]`$ and $`\mathrm{Amb}_2(m)=1+[m\ge5]`$.*

*Proof.* Let $`S\in\mathcal L_m(\mathbf x)`$ end with $`1`$ and satisfy $`S0\in\mathcal L(\mathbf x)`$.

*$`S`$ does not contain $`0`$.* In an occurrence of $`S0`$, the final $`0`$ is the first letter of a marker $`G_i`$, and $`S`$ lies in the block $`E_i`$. So $`S`$ is the suffix of length $`m`$ of a block $`U_t`$ with $`\ell_t\ge m`$, that is, $`S=S_m`$ in the notation of Section 3.1. Conversely, $`S_m0\in\mathcal L(\mathbf x)`$ (take $`i=2^t`$ with $`\ell_t\ge m`$), and $`S_m2^k\in\mathcal L(\mathbf c)\subseteq\mathcal L(\mathbf x)`$ for $`k\le2`$: choose $`t\ge1`$ with $`\ell_t\ge m`$; then $`S_m`$ is a suffix of $`U_t`$, hence of $`c_t`$, and $`c_t`$ is followed by $`2^{\ell_t}`$ in $`c_{t+1}=c_t2^{\ell_t}c_t`$. So exactly one such word $`S`$ exists, and it is counted both by $`\mathrm{Amb}_1(m)`$ and by $`\mathrm{Amb}_2(m)`$.

*$`S`$ contains $`0`$.* Let $`V`$ be the part of $`S`$ after its last $`0`$; it is nonempty because $`S`$ ends with $`1`$. In an occurrence of $`S0`$, the last $`0`$ of $`S`$ is followed by a letter $`\ne0`$, so it is the last letter of a marker $`G_{i-1}`$, and $`V`$ is followed by the first letter of the next marker $`G_i`$; hence $`V=E_i=U_t`$ with $`t=\nu(i)`$. In an occurrence of $`S2`$, the last $`0`$ of $`S`$ is again the last letter of a marker $`G_{i'-1}`$, and $`V2`$ is a prefix of $`E_{i'}G_{i'}`$, so $`V`$ is a proper prefix of $`E_{i'}=U_{t'}`$. Since $`U_t`$ is a prefix of $`U_{t'}`$ only if $`t'\ge t`$, we get $`t'\gt t`$, and by Lemma 3.8(a) the prefix $`U_t`$ of $`U_{t'}`$ is followed in $`U_{t'}`$ by exactly $`\ell_t`$ letters $`2`$ and then by $`1`$.

Now compare the left contexts. Let $`i=2^t(2r+1)`$ and let $`w_t=w^{(0)}_t`$. By Lemma 3.1(c), $`E_i`$ is preceded by $`w_t`$. If $`r\ge1`$, this $`w_t`$ is preceded by the block $`U_{t+1+\nu(r)}`$, which is longer than $`U_t`$ and ends with $`U_t`$; so the word before $`E_i`$ ends with $`y\,U_t\,w_t`$ for a letter $`y\ne0`$. If $`r=0`$, the word before $`E_i`$ is exactly $`w_t`$. On the other side, $`E_{i'}`$ is preceded by $`w_{t'}`$, which ends with $`w_{t+1}=w_tU_tw_t`$, and in $`w_{t+1}`$ the block $`U_t`$ is preceded by the last letter $`0`$ of $`w_t`$; so the word before $`E_{i'}`$ ends with $`0\,U_t\,w_t`$. Since $`S`$ is a suffix of the word before $`E_i`$ followed by $`U_t`$, and also of the word before $`E_{i'}`$ followed by $`U_t`$, it is a suffix of $`U_tw_tU_t`$, a word of length $`\ell_{t+1}`$; and $`m\ge\ell_t+1`$ because $`S`$ contains a $`0`$. Conversely, let $`t\ge0`$ and $`\ell_t+1\le m\le\ell_{t+1}`$, and let $`S`$ be the suffix of length $`m`$ of $`U_tw_tU_t`$. Then $`S0\in\mathcal L(\mathbf x)`$ (take $`r=1`$: the block $`E_{3\cdot2^t}`$ is preceded by $`w_t`$ and by $`U_{t+1}`$, which ends with $`U_t`$), and $`S2^k\in\mathcal L(\mathbf x)`$ exactly for $`k\le\ell_t`$ (take any block $`U_{t'}`$ with $`t'\gt t`$). The intervals $`[\ell_t+1,\ell_{t+1}]`$, $`t\ge0`$, partition the set of integers $`m\ge2`$. So for each $`m\ge2`$ there is exactly one such word $`S`$; it is counted by $`\mathrm{Amb}_1(m)`$, and it is counted by $`\mathrm{Amb}_2(m)`$ iff $`\ell_t\ge2`$, that is, iff $`t\ge1`$, that is, iff $`m\ge\ell_1+1=5`$. For $`m=1`$ there is no such word. $`\square`$

By (3.3), Lemma 3.10 and $`\mathcal C_{\mathbf x}(n)=4n-1`$, we get $`\mathcal C_{\mathbf z}(n)=4n-1-2-(1+[n\ge7])`$ for $`n\ge4`$, which is $`4n-5`$ for $`n\ge7`$.

**Lemma 3.11 (witnesses).**\
(a) *The words $`1010`$, $`10011`$ and $`0100100`$ are not factors of $`\mathbf z`$.*\
(b) *If $`u\in\mathcal L_8(\mathbf x)`$ contains the factor $`01`$, then $`\pi(u)`$ contains $`0101`$, $`11001`$ or $`0010010`$.*

*Proof.* (a) By Lemma 3.8(d), a factor $`10^k1`$ of $`\mathbf z`$ is the image of a factor $`1y^k1`$ of $`\mathbf x`$ for a single letter $`y\in\{0,2\}`$, and $`y^k`$ is then a maximal run of $`\mathbf x`$; by Lemma 3.8(b),(c), $`y=0`$ iff $`k=2`$. In $`1010`$ the first $`0`$ would thus be the image of a run $`2`$ of length $`1`$, which is followed by $`11`$ in $`\mathbf x`$, hence by $`11`$ in $`\mathbf z`$, and not by $`10`$. In $`10011`$ the run $`00`$ would be a marker, which is followed by $`10`$ or $`12`$, whose images are $`10`$, and not by $`11`$. In $`0100100`$ the run $`00`$ at the positions $`2,3`$ would be a marker $`G`$. If $`G`$ is the first marker of a block $`00100`$, this block is not at the beginning of $`\mathbf x`$, since two letters precede it, so it is preceded by $`1211`$ and the letter at position $`0`$ would be $`\pi(1)=1`$. If $`G`$ is the second marker of a block $`00100`$, it is followed by $`1211`$, and the letter at position $`6`$ would be $`\pi(1)=1`$. Both conclusions contradict the word $`0100100`$.\
(b) Fix an occurrence $`[s,s+7]`$ of $`u`$ and an occurrence of $`01`$ inside it. This $`01`$ consists of the last letter of a marker and the letter after it. Let the block $`00100`$ containing this marker occupy $`[q,q+4]`$. The first marker of the block ends at $`q+1`$ and the second at $`q+4`$. By Lemma 3.8(b), $`\mathbf z`$ reads $`1011\,00100\,1011`$ on $`[q-4,q+8]`$ if $`q\gt 0`$, and $`00100\,1011`$ on $`[0,8]`$ if $`q=0`$. If the window contains $`q+4`$ and $`q+5`$, then $`q-2\le s\le q+4`$: for $`s\ge q`$ it contains $`[q+4,q+7]`$, which reads $`0101`$; for $`s=q-1`$ it contains $`[q,q+6]`$, which reads $`0010010`$; for $`s=q-2`$ it contains $`[q-2,q+2]`$, which reads $`11001`$. Otherwise the window contains $`q+1`$ and $`q+2`$ but not $`q+5`$, so $`q-5\le s\le q-3`$; then $`q\gt 0`$, and the window contains $`[q-2,q+2]`$, which reads $`11001`$. $`\square`$

**Lemma 3.12.** *For $`n\ge8`$, a factor $`v\in\mathcal L_n(\mathbf z)`$ is reflected iff $`v\in\pi(\mathcal L_n(\mathbf c))`$.*

*Proof.* Since $`\pi`$ is injective on $`\{1,2\}^*`$ and commutes with reversal, $`\pi(\mathcal L(\mathbf c))`$ is closed under reversal by (3.1), and it is contained in $`\mathcal L(\mathbf z)`$ by Lemma 3.8(d); this proves "if". Conversely, let $`v`$ be reflected and let $`u\in\mathcal L_n(\mathbf x)`$ with $`\pi(u)=v`$. If $`u`$ contains $`01`$, take a factor $`u'`$ of length $`8`$ of $`u`$ that contains this occurrence of $`01`$; by Lemma 3.11(b), $`\pi(u')`$, a factor of $`v`$, contains $`0101`$, $`11001`$ or $`0010010`$, so $`v^R`$ contains $`1010`$, $`10011`$ or $`0100100`$, which is impossible by Lemma 3.11(a). So $`u`$ does not contain $`01`$. Since every $`0`$ of $`\mathbf x`$ is followed by $`0`$ or $`1`$, and every run of $`0`$ has length $`2`$, all letters $`0`$ of $`u`$ are then among its last two letters, and $`u=S0^k`$ with $`k\in\{0,1,2\}`$ and $`S`$ free of $`0`$. If $`k=0`$, then $`u\in\mathcal L(\mathbf c)`$ by Lemma 3.8(d). If $`k\ge1`$, then $`S`$ ends with $`1`$ (by Lemma 3.8(d), as $`|S|\ge6`$) and $`S0\in\mathcal L(\mathbf x)`$, so the first part of the proof of Lemma 3.10 gives $`S2^k\in\mathcal L(\mathbf c)`$; as $`\pi(S2^k)=\pi(S0^k)=v`$, again $`v\in\pi(\mathcal L_n(\mathbf c))`$. $`\square`$

*Proof of Theorem B.* By Lemma 3.12 and (3.1), for $`n\ge8`$,
```math
\mathrm{Refl}_{\mathbf z}(n)=|\pi(\mathcal L_n(\mathbf c))|=\mathcal C_{\mathbf c}(n)=2n.
```
Palindromes are reflected, and $`\pi`$ is injective on $`\{1,2\}^*`$ and commutes with reversal, so $`\mathrm{Pal}_{\mathbf z}(n)=\mathrm{Pal}_{\mathbf c}(n)=2`$. With $`\mathcal C_{\mathbf z}(n)=4n-5`$ and (2.1), $`r_{\mathbf z}(n)=4n-5-(n-1)=3n-4`$, and $`r_{\mathbf z}(n)/\mathcal C_{\mathbf z}(n)\to\tfrac34`$. The word $`\mathbf z`$ is recurrent because $`\mathbf x`$ is, and aperiodic by Lemma 2.4 because $`\mathcal C_{\mathbf z}`$ is unbounded. It is $`3`$-automatic: compose the automaton of Section 3.3 with $`\pi`$. That automaton stays in state $`0`$ on the digits $`0,1`$, goes from $`0`$ to $`1`$ on the digit $`2`$, stays in $`1`$ on the digits $`1,2`$, and goes from $`1`$ to the absorbing state $`2`$ on the digit $`0`$; so the output is $`1`$ exactly on the expansions in $`\{0,1\}^*2\{1,2\}^*`$. $`\square`$

*Lean:* `ConjRes.Reflection23.z` is defined as $`\pi\circ\mathbf x`$ (`pi_images`: $`\pi(0)=0`$, $`\pi(1)=1`$, $`\pi(2)=0`$). `z_digits` is the automaton description: for every list $`w`$ of base-$`3`$ digits, read most significant digit first and with leading zeros allowed, the letter of $`\mathbf z`$ at the position that $`w`$ denotes is $`1`$ iff $`w=a\,2\,b`$ with no $`2`$ in $`a`$ and no $`0`$ in $`b`$. Further `z_recurrent`, `z_aperiodic` (from `bounded_complexity_of_period` and the complexity formula, as above), `factor_complexity` ($`\mathcal C_{\mathbf z}(n)=4n-5`$, $`n\ge7`$), `reflection_complexity` ($`r_{\mathbf z}(n)=3n-4`$, $`n\ge8`$) and `ratio_limit`.

*Proof of Corollary 1.* The words $`\mathbf x`$ (ternary) and $`\mathbf z`$ (binary) are aperiodic, and $`r/\mathcal C\to\tfrac34\notin\{\tfrac12,1\}`$ for both, by Theorems A and B. The word $`\mathbf z`$ is moreover recurrent and $`3`$-automatic, and $`\mathcal C_{\mathbf z}(n)=4n-5`$ for $`n\ge7`$ is linear. $`\square`$

*Lean:* `ConjRes.Reflection.BDPConjecture35` states Conjecture 35 for every finite alphabet: for every `α : Type` with `[Fintype α]`, every aperiodic `u : ℕ → α` and every real `L`, if `r u n / C u n → L` then `L = 1/2 ∨ L = 1`. `ConjRes.Reflection.not_BDPConjecture35` refutes it with $`\mathbf x`$ over `Fin 3`, and `ConjRes.Reflection23.not_BDPConjecture35` with $`\mathbf z`$ over `Fin 2`; both state `¬ BDPConjecture35`. The restriction of the statement to binary words is refuted by `ConjRes.Reflection23.z_aperiodic` and `ConjRes.Reflection23.ratio_limit`, which are stated for $`\mathbf z`$ (with `z_recurrent`, `z_digits` and `Reflection23.factor_complexity` for the further properties in Corollary 1).

---

## 4. Every limit in $`[\tfrac12,1]`$ is attained: proof of Theorem C

This section follows the Lean development in `ConjRes/Spectrum/` (files `Blocks.lean`, `Patterns.lean`, `Counting.lean`, `Density.lean`, `Limits.lean`); the formal name of each statement is given after it. All words in this section are binary.

*Windows.* For a set $`S\subseteq\mathbb Z`$, an integer $`i`$ and $`n\ge0`$, let $`W_n(S,i)`$ be the binary word of length $`n`$ whose letter at index $`j\in\{0,\dots,n-1\}`$ is $`1`$ iff $`i+j\in S`$ (`window S n i`). If $`\mathbf u`$ is the characteristic word of a set $`S\subseteq\mathbb N`$, that is, $`\mathbf u[i]=1`$ iff $`i\in S`$, then the factor of length $`n`$ of $`\mathbf u`$ at position $`i`$ is $`W_n(S,i)`$.

### 4.1 Three-point patterns

For $`d\ge0`$ let
```math
T_d=\{0,\ d+2,\ d+3\}\quad(\text{forward}),\qquad T'_d=\{0,\ 1,\ d+3\}\quad(\text{backward})
```
(`triple d false` and `triple d true`). So $`W_{d+4}(T_d,0)=1\,0^{d+1}\,11`$ and $`W_{d+4}(T'_d,0)=11\,0^{d+1}\,1`$, and $`T'_d=(d+3)-T_d`$. We call $`d`$ the *displacement* of the pattern.

**Lemma 4.1 (reversal).** *For all $`n\ge0`$ and $`i\in\mathbb Z`$, $`W_n(T_d,i)^R=W_n(T'_d,\,d+4-n-i)`$ and $`W_n(T'_d,i)^R=W_n(T_d,\,d+4-n-i)`$.*

*Proof.* The letter at index $`j`$ of $`W_n(T,i)^R`$ is the letter at index $`n-1-j`$ of $`W_n(T,i)`$, which is $`1`$ iff $`i+n-1-j\in T`$, iff $`(d+3)-(i+n-1-j)=(d+4-n-i)+j\in(d+3)-T`$. $`\square`$

*Lean:* `reverse_window`.

A window $`W_n(T,i)`$ with $`T\in\{T_d,T'_d\}`$ is *complete* if it contains all three points of $`T`$, that is, if $`i\le0`$ and $`d+3-i\lt n`$ (`Fits d n i`). By Lemma 4.1 the reversal of a complete window is complete (`fits_reverse`): with $`i'=d+4-n-i`$, the conditions $`i'\le0`$ and $`d+3-i'\lt n`$ are again $`d+3-i\lt n`$ and $`i\le0`$.

**Lemma 4.2 (a complete window determines its pattern).** *Let $`T\in\{T_d,T'_d\}`$ and $`T^\ast\in\{T_e,T'_e\}`$. If $`W_n(T,i)=W_n(T^\ast,j)`$ and both windows are complete, then $`i=j`$, $`d=e`$, and $`T,T^\ast`$ are both forward or both backward.*

*Proof.* The first letter $`1`$ of the word is at index $`-i=-j`$, the last one at index $`d+3-i=e+3-j`$, and the middle one at index $`1-i`$ for a backward and $`d+2-i`$ for a forward pattern; these differ because $`d+2\ge2\gt 1`$. $`\square`$

*Lean:* `triple_unique`.

For $`n\ge0`$ and integers $`p,q`$ let $`\varpi_n(p,q)`$ be the word of length $`n`$ with letters $`1`$ exactly at the indices in $`\{p,q\}\cap[0,n-1]`$, and let
```math
\Phi_n=\{\varpi_n(p,q):\ 0\le p\le n,\ q\in\{p,\ p+1,\ 0,\ n-1\}\},\qquad|\Phi_n|\le4(n+1)
```
(`pairWord`, `fringe`, `fringe_card`). It contains the word $`0^n`$ (take $`p=q=n`$), every word of length $`n`$ with exactly one letter $`1`$, and every word with exactly two letters $`1`$ that are adjacent or one of which is at index $`0`$ or $`n-1`$.

**Lemma 4.3 (incomplete windows).** *If $`W_n(T,i)`$ with $`T\in\{T_d,T'_d\}`$ is not complete, then $`W_n(T,i)\in\Phi_n`$.*

*Proof.* Let $`m\in\{1,d+2\}`$ be the middle point of $`T`$. If $`i\gt 0`$, the point $`0`$ is outside the window, and the window shows at most the indices $`m-i`$ and $`d+3-i`$. For a forward pattern these are adjacent. For a backward pattern $`m-i=1-i\le0`$, so the index $`m-i`$ is visible only if it is $`0`$. If $`i\le0`$, then $`d+3-i\ge n`$, the point $`d+3`$ is outside the window, and the window shows at most the indices $`-i`$ and $`m-i`$. For a backward pattern these are adjacent. For a forward pattern $`m-i=d+2-i\ge n-1`$, so it is visible only if it is $`n-1`$. In every case the word has at most one letter $`1`$, or two letters $`1`$ that are adjacent or one of which is at index $`0`$ or $`n-1`$. $`\square`$

*Lean:* `partial_mem_fringe` (with `fringe_single`, `fringe_pair`).

### 4.2 The word $`\mathbf y_P`$

Fix a set $`P\subseteq\mathbb N`$: the displacements for which backward patterns are admitted. Let $`\langle\cdot,\cdot\rangle:\mathbb N\times\mathbb N\to\mathbb N`$ be the pairing bijection of Mathlib [Mathlib] (`Nat.pair`, with inverse `Nat.unpair`); it satisfies $`\langle p,q\rangle\ge p`$ and $`\langle p,q\rangle\ge q`$. For $`k\in\mathbb N`$ write $`k=\langle\langle d_k,e_k\rangle,f_k\rangle`$, and let the *scheduled pattern* of $`k`$ be
```math
\tau_k=T'_{d_k}\ \text{ if }d_k\in P\text{ and }e_k=1,\qquad \tau_k=T_{d_k}\ \text{ otherwise}
```
(`gap k` $`=d_k`$; `side P k` selects the orientation). Then $`d_k\le k`$ (`gap_le`), and a backward pattern is scheduled only for displacements in $`P`$ (`allowed`).

**Lemma 4.4 (scheduling).** *Let $`T=T_d`$, or $`T=T'_d`$ with $`d\in P`$. For every $`B`$ there is $`k\ge B`$ with $`\tau_k=T`$.*

*Proof.* Take $`k=\langle\langle d,e\rangle,B\rangle`$ with $`e=1`$ for $`T'_d`$ and $`e=0`$ for $`T_d`$. $`\square`$

*Lean:* `schedule`.

Let $`s_k=8^{k+1}`$ (`size`), so that $`s_{k+1}=8s_k`$ and $`s_k\ge k+4`$. Define sets $`M_k\subseteq\mathbb Z`$ by
```math
M_0=\varnothing,\qquad M_{k+1}=M_k\ \cup\ (3s_k+\tau_k)\ \cup\ (7s_k+M_k)
```
(`block P k`), let $`M=\bigcup_kM_k`$ (`marks P`), and let $`\mathbf y_P`$ be the characteristic word of $`M`$: $`\mathbf y_P[i]=1`$ iff $`i\in M`$ (`seq P`).

**Lemma 4.5 (block structure).** *$`M_k\subseteq[0,s_k)`$ and $`M_{k+1}\cap(-\infty,s_k)=M_k`$ for every $`k`$; hence $`M\cap(-\infty,s_k)=M_k`$. Consequently, if $`B_k=W_{s_k}(M_k,0)`$, then $`B_0=0^8`$,*
```math
B_{k+1}=B_k\;0^{2s_k}\;W_{d_k+4}(\tau_k,0)\;0^{4s_k-d_k-4}\;B_k,
```
*and $`B_k`$ is a prefix of $`\mathbf y_P`$ for every $`k`$.*

*Proof.* By induction on $`k`$: $`3s_k+\tau_k\subseteq[3s_k,\,3s_k+d_k+3]\subseteq[3s_k,4s_k)`$ because $`d_k+4\le k+4\le s_k`$, and $`7s_k+M_k\subseteq[7s_k,8s_k)`$. $`\square`$

*Lean:* `block_bounds`, `block_prefix`, `prefix_stable`, `marks_prefix`, `factor_prefix`.

**Lemma 4.6 (recurrence).** *For all $`n,i,B\ge0`$ there is $`j\ge B`$ such that the factors of length $`n`$ of $`\mathbf y_P`$ at the positions $`i`$ and $`j`$ coincide. So $`\mathbf y_P`$ is recurrent.*

*Proof.* Let $`k=B+i+n`$, so that $`i+n\le s_k`$. On $`[7s_k,8s_k)`$ the word $`\mathbf y_P`$ is a copy of $`B_k`$ (Lemma 4.5), and $`B_k`$ is a prefix of $`\mathbf y_P`$; so $`j=7s_k+i\ge B`$ works. $`\square`$

*Lean:* `window_right`, `seq_recurrent`.

**Lemma 4.7 (isolated patterns occur).** *Let $`T=T_d`$, or $`T=T'_d`$ with $`d\in P`$. Then every window $`W_n(T,i)`$, $`n\ge0`$, $`i\in\mathbb Z`$, is a factor of $`\mathbf y_P`$.*

*Proof.* By Lemma 4.4 there is $`k\ge|i|+n`$ with $`\tau_k=T`$. By Lemma 4.5, on $`[s_k,7s_k)`$ the set $`M`$ coincides with $`3s_k+T`$. The window of length $`n`$ at position $`3s_k+i`$ lies in $`[s_k,7s_k)`$, because $`|i|+n\le k\lt s_k`$, so the factor there is $`W_n(T,i)`$. $`\square`$

*Lean:* `triple_occurs`.

**Lemma 4.8 (aperiodicity).** *$`\mathbf y_P`$ is aperiodic.*

*Proof.* Suppose that $`\mathbf y_P[i+p]=\mathbf y_P[i]`$ for all $`i\ge N`$, with $`p\ge1`$. The window $`W_{p+1}(T_p,0)=1\,0^p`$ is a factor of $`\mathbf y_P`$ by Lemma 4.7, and by Lemma 4.6 it occurs at some position $`j\ge N`$. Then $`\mathbf y_P[j]=1`$ and $`\mathbf y_P[j+p]=0`$, a contradiction. $`\square`$

*Lean:* `seq_aperiodic`.

**Lemma 4.9 (where the factors come from).** *Let $`n\ge0`$ and let $`k`$ be the least index with $`n\le s_k`$. Then $`s_k\le8(n+1)`$, and every factor of length $`n`$ of $`\mathbf y_P`$ is of one of the forms $`W_n(M_k,i)`$ with $`i\in\mathbb Z`$, or $`W_n(T,i)`$ with $`i\in\mathbb Z`$ and $`T=T_d`$, or $`T=T'_d`$ with $`d\in P`$.*

*Proof.* If $`k=0`$, then $`s_k=8`$; otherwise $`s_{k-1}\lt n`$ and $`s_k=8s_{k-1}\lt 8n`$. *Splitting step:* if $`n\le s_t`$, then every window $`W_n(M_{t+1},i)`$ equals a window of $`M_t`$ or of $`\tau_t`$. Indeed, if $`i\lt 2s_t`$, the window lies in $`(-\infty,3s_t)`$, where $`M_{t+1}`$ agrees with $`M_t`$; if $`2s_t\le i\lt 6s_t`$, it lies in $`[2s_t,7s_t)`$, where $`M_{t+1}`$ agrees with $`3s_t+\tau_t`$, so it equals $`W_n(\tau_t,i-3s_t)`$; if $`i\ge6s_t`$, it lies in $`[6s_t,\infty)`$, where $`M_{t+1}`$ agrees with $`7s_t+M_t`$, so it equals $`W_n(M_t,i-7s_t)`$. Now the factor of length $`n`$ at position $`i`$ equals $`W_n(M_t,i)`$ for $`t=k+i+n`$ (Lemma 4.5, as $`i+n\le s_t`$), and applying the splitting step at the levels $`t-1,t-2,\dots,k`$ (where $`n\le s_k\le s_{t'}`$) proves the claim, since each $`\tau_{t'}`$ is $`T_d`$, or $`T'_d`$ with $`d\in P`$. $`\square`$

*Lean:* `split_window`, `language_cover`.

### 4.3 Counting the factors of length $`t+3`$

Fix $`t\ge0`$ and put $`n=t+3`$. For $`Q\subseteq\mathbb N`$ let
```math
I_t(Q)=\{(k,d):\ 0\le d\le k\lt t,\ d\in Q\}
```
(`params t Q`), and $`A=|I_t(\mathbb N)|=t(t+1)/2`$, $`B=|I_t(P)|`$. Let $`F(k,d)=W_n(T_d,\,d-k)`$ (`encode`). In this window the first letter $`1`$ is at index $`k-d\ge0`$ and the last one at index $`k+3\le n-1`$, so the window is complete.

*The complete forward windows of length $`n`$ are exactly the words $`F(k,d)`$, $`(k,d)\in I_t(\mathbb N)`$:* a complete window $`W_n(T_d,i)`$ has $`i\le0`$ and $`d+3-i\le t+2`$, so $`k=d-i`$ satisfies $`d\le k\lt t`$, and $`W_n(T_d,i)=F(k,d)`$. By Lemma 4.2, $`F`$ is injective. Let $`\mathcal F(Q)=F(I_t(Q))`$ (`family t Q`); so $`|\mathcal F(Q)|=|I_t(Q)|`$, and $`\mathcal F(Q)`$ is the set of complete forward windows of length $`n`$ with displacement in $`Q`$ (`family_card`, `mem_family`). By Lemmas 4.1 and 4.2, $`\mathcal F(Q)^R`$ is the set of complete backward windows with displacement in $`Q`$, and it is disjoint from $`\mathcal F(\mathbb N)`$ (`family_disjoint`). Put
```math
\mathcal I=\mathcal F(\mathbb N)\cup\mathcal F(P)^R,\qquad|\mathcal I|=A+B
```
(`ideal`, `ideal_card`).

**Proposition 4.10.** *For every $`P\subseteq\mathbb N`$ and $`t\ge0`$, with $`n=t+3`$, $`A=t(t+1)/2`$ and $`B=|I_t(P)|`$, the word $`\mathbf y_P`$ satisfies*
```math
A+B\le\mathcal C(n)\le A+B+16(t+4),\qquad A\le r(n)\le A+16(t+4).
```

*Proof.* *Lower inclusion.* $`\mathcal I\subseteq\mathcal L_n(\mathbf y_P)`$ by Lemma 4.7: forward windows of every displacement occur, and backward windows of displacement $`d\in P`$ occur (`ideal_occurs`).

*Upper inclusion.* Let $`k`$ be as in Lemma 4.9 and $`E=\Phi_n\cup\{W_n(M_k,i):-n\le i\le s_k\}`$. Then
```math
|E|\le4(n+1)+s_k+n+1\le13(n+1)\le16(t+4).
```
By Lemma 4.9 every factor of length $`n`$ is a window of $`M_k`$ or of an admitted pattern. A window $`W_n(M_k,i)`$ with $`i\lt -n`$ or $`i\gt s_k`$ does not meet $`[0,s_k)\supseteq M_k`$, so it is $`0^n\in\Phi_n`$. A complete window of an admitted pattern lies in $`\mathcal I`$: a forward one lies in $`\mathcal F(\mathbb N)`$, and a backward one with displacement $`d\in P`$ is the reversal of a complete forward window with displacement $`d`$, so it lies in $`\mathcal F(P)^R`$ (`full_mem_ideal`). An incomplete one lies in $`\Phi_n`$ by Lemma 4.3. Hence $`\mathcal L_n(\mathbf y_P)\subseteq\mathcal I\cup E`$ (`cover_estimate`), and $`A+B\le\mathcal C(n)\le A+B+|E|`$.

*Reflection classes.* Two distinct elements of $`\mathcal F(\mathbb N)`$ are not reversals of each other, because the reversal of a complete forward window is a backward window (Lemma 4.2). So the $`A`$ elements of $`\mathcal F(\mathbb N)\subseteq\mathcal L_n(\mathbf y_P)`$ lie in $`A`$ distinct classes, and $`r(n)\ge A`$. Every element of $`\mathcal F(P)^R`$ is in the class of an element of $`\mathcal F(P)\subseteq\mathcal F(\mathbb N)`$. So the classes of $`\mathcal L_n(\mathbf y_P)\subseteq\mathcal I\cup E`$ are among the $`A`$ classes of $`\mathcal F(\mathbb N)`$ and the at most $`|E|`$ classes of elements of $`E`$, and $`r(n)\le A+16(t+4)`$. $`\square`$

*Lean:* `complexity_bounds`, with `language_card` and `projected_card`, which identify $`\mathcal C(n)`$ and $`r(n)`$ with the cardinalities of the finite set of factors and of its image in the set of reflection classes.

### 4.4 A set of displacements with prescribed density

For $`0\le a\le1`$ let
```math
P_a=\{d\in\mathbb N:\ \lfloor ad\rfloor\lt\lfloor a(d+1)\rfloor\}
```
(`selected a`).

**Lemma 4.11.** *For $`0\le a\le1`$ and every $`k\ge0`$, $`\#\{d\lt k:\ d\in P_a\}=\lfloor ak\rfloor`$.*

*Proof.* Induction on $`k`$: since $`0\le a\le1`$, $`\lfloor a(k+1)\rfloor-\lfloor ak\rfloor\in\{0,1\}`$, and it is $`1`$ exactly when $`k\in P_a`$. $`\square`$

*Lean:* `selected_count`.

**Lemma 4.12.** *For $`0\le a\le1`$, $`t\ge0`$, $`A=|I_t(\mathbb N)|`$ and $`B=|I_t(P_a)|`$: $`2A=t(t+1)`$, and $`B\le aA\le B+t`$.*

*Proof.* The pairs of $`I_t(Q)`$ with first coordinate $`k`$ are the $`(k,d)`$ with $`d\lt k+1`$ and $`d\in Q`$. So
```math
A=\sum_{k\lt t}(k+1)=t(t+1)/2\qquad\text{and, by Lemma 4.11,}\qquad B=\sum_{k\lt t}\lfloor a(k+1)\rfloor.
```
Now use $`\lfloor a(k+1)\rfloor\le a(k+1)\lt\lfloor a(k+1)\rfloor+1`$ and sum over $`k\lt t`$. $`\square`$

*Lean:* `params_count`, `all_count`, `all_count_twice`, `selected_bounds`.

### 4.5 Proof of Theorem C and of Corollary 2

**Proposition 4.13.** *Let $`0\le a\le1`$ and $`\mathbf y=\mathbf y_{P_a}`$. For every $`t\ge4`$ and $`n=t+3`$,*
```math
\Bigl|\frac{r_{\mathbf y}(n)}{\mathcal C_{\mathbf y}(n)}-\frac1{1+a}\Bigr|\le\frac{130}{t+1}.
```
*In particular $`r_{\mathbf y}(n)/\mathcal C_{\mathbf y}(n)\to1/(1+a)`$.*

*Proof.* Write $`R=r_{\mathbf y}(n)`$ and $`D=\mathcal C_{\mathbf y}(n)`$. By Proposition 4.10 and Lemma 4.12,
```math
R(1+a)-D\ \ge\ A(1+a)-A-B-16(t+4)\ =\ (aA-B)-16(t+4)\ \ge\ -16(t+4),
```
```math
R(1+a)-D\ \le\ \bigl(A+16(t+4)\bigr)(1+a)-A-B\ =\ (aA-B)+16(t+4)(1+a)\ \le\ t+32(t+4).
```
For $`t\ge4`$ we have $`16(t+4)\le32t`$, so $`|R(1+a)-D|\le t+64t=65t`$. Since $`D\ge A=t(t+1)/2\gt 0`$ and $`1+a\ge1`$,
```math
\Bigl|\frac RD-\frac1{1+a}\Bigr|=\frac{|R(1+a)-D|}{D(1+a)}\le\frac{65t}{A}=\frac{130}{t+1}.\qquad\square
```

*Lean:* `seq_ratio_limit` (the inequality is the private lemma `ratio_error` in `Limits.lean`).

*Proof of Theorem C.* Let $`L\in[\tfrac12,1]`$ and $`a=1/L-1`$. Then $`0\le a\le1`$ and $`1/(1+a)=L`$. The word $`\mathbf y_{P_a}`$ is binary, aperiodic (Lemma 4.8) and recurrent (Lemma 4.6), and $`r(n)/\mathcal C(n)\to L`$ (Proposition 4.13). $`\square`$

*Lean:* `ConjRes.Spectrum.spectrum_surj_recurrent`: for every real $`L`$ with $`1/2\le L\le1`$ there is `u : ℕ → Fin 2` that is aperiodic, recurrent (`∀ n i B, ∃ j ≥ B, factor u n j = factor u n i`) and satisfies `r u n / C u n → L`; `spectrum_surj` is the same statement without the recurrence clause.

For example, $`a=0`$ gives $`P_0=\varnothing`$ (only forward patterns occur) and the limit $`1`$; $`a=1`$ gives $`P_1=\mathbb N`$ and the limit $`\tfrac12`$; and $`a=\tfrac13`$ gives the limit $`\tfrac34`$.

*Proof of Corollary 2.* By Corollary 2.3 every limit of $`r/\mathcal C`$ for a word over a finite alphabet lies in $`[\tfrac12,1]`$; by Theorem C every point of $`[\tfrac12,1]`$ is the limit for a binary, recurrent, aperiodic word. $`\square`$

*Lean:* `ConjRes.Spectrum.limit_set_eq_finite` (the set of $`L`$ for which some aperiodic `u : ℕ → α`, over some `α : Type` with `Finite α`, satisfies `r u n / C u n → L` is `Set.Icc (1/2) 1`), `limit_set_eq` (binary words, `u : ℕ → Fin 2`) and `limit_set_eq_recurrent` (binary recurrent words).

---

## References

* [ACLSS25] J.-P. Allouche, J. M. Campbell, S. Li, J. Shallit, M. Stipulanti, *The reflection complexity of sequences over finite alphabets*, Theory Comput. Syst. **69** (2025), Paper No. 31, doi:10.1007/s00224-025-10234-x; arXiv:2406.09302 (theorem numbers as in v4).
* [AS03] J.-P. Allouche, J. Shallit, *Automatic Sequences: Theory, Applications, Generalizations*, Cambridge Univ. Press, 2003.
* [BDP26] A. Blažek, L. Dvořáková, E. Pelantová, *Generalized reflection complexity*, arXiv:2610.14637 (2026).
* [DP26] L. Dvořáková, E. Pelantová, *Reflection on the reflection complexity*, Theory Comput. Syst. **70** (2026), Paper No. 35, doi:10.1007/s00224-026-10278-7; arXiv:2511.12358. (The remark on Conjecture 29 appears in Section 6 of the journal version.)
* [Sha26] J. Shallit, *Palindrome complexity versus factor complexity*, arXiv:2606.08127 (2026).
* [Mathlib] The Mathlib Community, *The Lean mathematical library*, https://github.com/leanprover-community/mathlib4 (used at version v4.35.0).
