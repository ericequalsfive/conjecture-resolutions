# Proof: Boylan–Swati's Conjecture 1.7 on $`\widetilde\Delta^k\mid T_{19}`$ modulo $`5`$

> **Status: formally verified in Lean 4.** The main theorem below, all four parts of the conjecture for every $`k\ge1`$ with $`5\nmid k`$, is the Lean theorem `ConjRes.BoylanSwati.boylanSwati_conj17`, which has no hypotheses; every lemma of Sections 1–7 has a Lean 4 / Mathlib proof in [`lean/`](../../lean/), named next to the statement. See [lean/README.md](../../lean/README.md) for the exact formal statements, the axiom audit and notes on how the formal definitions match the source. This document is a human-readable exposition that follows the structure of the Lean development; where a written argument differs in detail from the formal one (the estimate in Section 6, the bound $`m\lt n`$ in Lemma 7.3), the Lean proof is the verified one. It has not been refereed by a human.

**Abstract.** Let $`\widetilde\Delta\in\mathbb F_5[[q]]`$ be the reduction modulo $`5`$ of the discriminant $`\Delta=q\prod_{n\ge1}(1-q^n)^{24}`$, and let $`T=T_{19}`$ be the Hecke operator of index $`19`$. Boylan and Swati conjectured an explicit formula (their Table 2) for the degree $`D(k)`$ of $`T(\widetilde\Delta^k)`$ as a polynomial in $`\widetilde\Delta`$ ($`5\nmid k`$), a base-$`5`$ digit formula with a linear recurrence for the associated iteration count $`S'(k)`$, the growth $`S'(k)=O(k^\alpha)`$ with $`\alpha=\log_5\tfrac{3+\sqrt{17}}2`$, and the bound $`N(k)\le S'(k)`$ for the index of nilpotency of $`T`$ on $`\widetilde\Delta^k`$. We prove all four parts. The proof uses the level-$`19`$ modular equation of $`\widetilde\Delta`$ modulo $`5`$, which we derive from level-one identities, the description of $`T`$ as a trace over the roots of this equation, an expansion at the supersingular point, a Frobenius congruence that reduces all $`5`$-adic depths to finitely many traces, and a digit analysis with explicit weights.

**Keywords:** Hecke operators, modular forms modulo $`p`$, nilpotency, modular equation. **MSC 2020:** 11F33, 11F25.

---

## 0. The statement

**Source.** M. Boylan and Swati, *Indices of nilpotency in certain spaces of modular forms*, [arXiv:2410.24182](https://arxiv.org/abs/2410.24182) v3 (11 Feb 2026), §1.3.1, Conjecture 1.7; published in Acta Arith. 224 (2026), 197–220, [doi:10.4064/aa250318-15-12](https://doi.org/10.4064/aa250318-15-12), §1.3.1, pp. 204–205 (below [BS]). Conjecture 1.7 is identical in arXiv v2 and v3. The journal text has the same Table 2, formulas and definitions; it states the hypothesis $`5\nmid k`$ once, in the preamble of the conjecture (arXiv v3 states it at the start of part (1)), and numbers the parts differently: its unnumbered Table 2 statement and its parts (i), (ii), (iii) are our parts (1), (2), (3), (4), which follow arXiv v3.

**Notation** ([BS], with their equation numbers). For a modular form $`f=\sum c(n)q^n`$ with integer coefficients, $`\widetilde f`$ is its reduction modulo $`5`$. Write $`X:=\widetilde\Delta\in\mathbb F_5[[q]]`$. For $`f`$ of weight $`w`$ and a prime $`\ell`$, (2.8) gives
```math
f\mid T_\ell=\sum_n\bigl(c(\ell n)+\ell^{w-1}c(n/\ell)\bigr)q^n,
```
with $`c(n/\ell)=0`$ if $`\ell\nmid n`$. Since $`19\equiv-1\pmod5`$, $`19^{12k-1}\equiv-1\pmod5`$ for every $`k\ge1`$, so on the reductions of the forms $`\Delta^k`$ (weight $`12k`$) and their Hecke images, $`T=T_{19}`$ acts by the single $`\mathbb F_5`$-linear operator
```math
T\Bigl(\sum_nf_nq^n\Bigr)=\sum_n\bigl(f_{19n}-[19\mid n]\,f_{n/19}\bigr)q^n\qquad\text{on }\mathbb F_5[[q]]
```
(Lean: `heckeT19`). ([BS] use $`T'_\ell`$, which equals $`T_\ell`$ when $`\ell\equiv-1\pmod p`$.) Section 8.1 shows that this operator is the reduction of the genuine Hecke operator $`T_{19}`$ on $`\Delta^k`$, for all iterates.

* (1.1) $`N(k)=N_{19}(\widetilde\Delta^k,5)=\min\{u\ge1:T^u(X^k)=0\}`$, the index of nilpotency.
* (1.5) $`D(k)=D_{19}(k,5)=\deg_XT(X^k)`$, with $`\deg0=-\infty`$ (that $`T(X^k)`$ is a polynomial in $`X`$, with a well-defined degree, is part of Theorem (1) below).
* $`D'(k)=D(k)-1`$ if $`5\mid D(k)`$, $`D'(k)=D(k)`$ otherwise, and $`D'(-\infty)=-\infty`$; $`S'(k)=S'_{19}(k,5)=\min\{t\ge1:D'^{(t)}(k)=-\infty\}`$.
* $`v_5(n)`$ is the exponent of $`5`$ in $`n`$ ([BS] say "the largest power of 5 dividing $`n`$"; the formulas of Table 2 need the exponent).

**Conjecture 1.7** (formulas as in [BS]; prose paraphrased). Let $`k\ge1`$ with $`5\nmid k`$.

* **(1)** If $`k\equiv j\pmod5`$ with $`j\in\{1,2\}`$, then $`D(k)=k-\tfrac{5^{v_5(k-j)}+1}3`$ if $`v_5(k-j)`$ is odd and $`D(k)=k-\tfrac{5^{v_5(k-j)}+5}3`$ if it is even. If $`k\equiv3,4\pmod5`$, then $`D(k)=k-2`$, except $`D(k)=k-3`$ for $`k\equiv13`$ and $`D(k)=k-4`$ for $`k\equiv14\pmod{25}`$ (Table 2).
* **(2)** Let $`k=\sum_ia_i5^i`$ in base $`5`$, $`s=a_0+5a_1`$, and $`c_t=S'(5^t+1)-1`$. Then $`c_0=0`$, $`c_1=2`$, $`c_i=3c_{i-1}+2c_{i-2}`$ for $`i\ge2`$, and $`S'(k)=S'(s)+\sum_{i\ge2}a_ic_i`$.
* **(3)** $`S'(k)=O(k^\alpha)`$ with $`\alpha=\log_5\tfrac{3+\sqrt{17}}2\approx0.7892`$.
* **(4)** $`N(k)\le S'(k)`$.

Table 2 needs $`v_5(0)`$ at $`k=1,2`$; there $`D(1)=D(2)=-\infty`$, because $`T(X)=T(X^2)=0`$ (Section 4). The authors report a computer verification of the conjecture for $`k\le8\times10^4`$.

> **Theorem.** For every $`k\ge1`$ with $`5\nmid k`$:
> 1. $`T(X^k)`$ is a polynomial in $`X`$ over $`\mathbb F_5`$, of degree given by Table 2 ($`-\infty`$ for $`k=1,2`$); the polynomial is unique (`Core.aeval_deltaT_injective`).
> 2. The iteration of $`D'`$ from $`k`$ reaches $`-\infty`$, so $`S'(k)\ge1`$ is well defined; $`c_0=0`$, $`c_1=2`$, $`c_i=3c_{i-1}+2c_{i-2}`$ for $`i\ge2`$; and $`S'(k)=S'(a_0+5a_1)+\sum_{i\ge2}a_ic_i`$.
> 3. $`S'(k)\le15\,k^\alpha`$.
> 4. $`1\le N(k)\le S'(k)`$ and $`T^{N(k)}(X^k)=0`$.
>
> Lean: `ConjRes.BoylanSwati.boylanSwati_conj17` (all parts), `ConjRes.BoylanSwati.boylanSwati_part1` (part 1).

**Corollary** (parts 3 and 4). $`N(k)\le S'(k)\le15\,k^\alpha`$ for every $`k\ge1`$ with $`5\nmid k`$, where $`\alpha=0.78921\dots`$. For comparison, the general bound of A. Medvedovsky gives, for $`(p,\ell)=(5,19)`$, a bound of order $`k^{\log_{25}23}\approx k^{0.974}`$ ([BS], Table 1). The exponent $`\alpha`$ cannot be lowered for $`S'`$: $`(5^t+1)^\alpha\le2\rho\,S'(5^t+1)`$ for all $`t`$, with $`\rho=\tfrac{3+\sqrt{17}}2`$ (Lean: `part3_sharp`, applied with `tableII_Ddeg`).

**Plan.** Section 1 proves the level-$`19`$ modular equation $`E(X(q),X(q^{19}))=0`$ of $`X`$ modulo $`5`$. Section 2 identifies $`T(X^k)`$ with minus the trace of $`Y^k`$ in $`\mathbb F_5[X][Y]/(E)`$. Section 3 expands at $`X=\infty`$ and proves the Frobenius congruence. Sections 4–7 prove parts (1)–(4). Section 8 links the operator to the genuine Hecke operator and discusses related work.

## 1. The level-19 modular equation modulo 5

Let $`E(X,Y)=\sum_{i,j}e_{ij}X^iY^j\in\mathbb F_5[X,Y]`$ be given by the following 21 rows, $`j=0,\dots,20`$; row $`j`$ lists $`e_{0j},e_{1j},e_{2j},\dots`$ (omitted entries are $`0`$; Lean: `eRows`, `modEq19`):

```
j= 0: 000000000000000000001      j= 7: 044242234311      j=14: 04323
j= 1: 041033140333204414         j= 8: 00401134114       j=15: 042301
j= 2: 01402144400241324          j= 9: 0303220314        j=16: 014
j= 3: 0004123203120223           j=10: 03010001401       j=17: 04
j= 4: 032133241201423            j=11: 03221141          j=18: 0
j= 5: 0312323212012301           j=12: 0240421           j=19: 0
j= 6: 0143232230041              j=13: 001223            j=20: 1
```

$`E`$ is symmetric ($`e_{ij}=e_{ji}`$, `eCoef_symm`), monic of degree $`20`$ in $`Y`$ (`modEq19_monic`), and has no $`Y^{19}`$ or $`Y^{18}`$ terms.

**Lemma 1.1** (`modEq19_holds`). $`E\bigl(X(q),X(q^{19})\bigr)=0`$ in $`\mathbb F_5[[q]]`$.

The proof works over $`\mathbb C`$ at level one and reduces modulo $`5`$ at the end.

### 1.1 The Hecke operator and the conjugates

For a prime $`p`$ and a level-one modular form $`f`$ of weight $`w`$, let $`T_pf`$ be the trace from $`\Gamma_0(p)`$ to $`\mathrm{SL}_2(\mathbb Z)`$ of $`f\mid_w\mathrm{diag}(p,1)`$ (Lean: `ModularHecke.heckeT`, defined with Mathlib's `ModularForm.trace`). With the explicit coset representatives of $`\mathrm{SL}_2(\mathbb Z)/\Gamma_0(p)`$ this is
```math
p\,(T_pf)(\tau)=p^{w}f(p\tau)+\sum_{j=0}^{p-1}f\Bigl(\frac{\tau+j}p\Bigr)
```
(`natCast_mul_heckeT_apply`), and its $`q`$-expansion is the classical $`a_{T_pf}(n)=a(pn)+p^{w-1}[p\mid n]\,a(n/p)`$ (`heckeT_qExpansion_coeff`).

For $`\tau`$ in the upper half-plane put
```math
\Delta_\infty(\tau)=19^{12}\Delta(19\tau),\qquad \Delta_j(\tau)=\Delta\Bigl(\frac{\tau+j}{19}\Bigr)\quad(0\le j\lt 19).
```
These are the $`20`$ conjugates of $`19^{12}\Delta(19\tau)`$ under $`\mathrm{SL}_2(\mathbb Z)`$ (Lean: `Modular.G`). By the coset formula with $`f=\Delta^k`$ (weight $`12k`$), the power sums are
```math
P_k:=\sum_i\Delta_i^k=19\,T_{19}(\Delta^k)
```
(`Pfun_eq`), a level-one modular form of weight $`12k`$.

### 1.2 The elementary symmetric functions

**Lemma 1.2** (`Modular.esymmIdentity`). There are integers $`c_{r,a}`$ ($`0\le a\le r\le20`$), listed in `lean/ConjRes/BoylanSwati/Modular/Interface.lean` (`cTable`; up to $`98`$ digits), such that for every $`\tau`$ and every $`r\le20`$
```math
e_r\bigl(\Delta_\infty(\tau),\Delta_0(\tau),\dots,\Delta_{18}(\tau)\bigr)=\sum_{a=0}^{r}c_{r,a}\,E_4(\tau)^{3(r-a)}\Delta(\tau)^a .
```

For example $`c_{0,0}=1`$, $`c_{1,0}=0`$, $`c_{1,1}=19\,\tau_{\mathrm R}(19)=202566980`$ (since $`e_1=P_1=19\,T_{19}\Delta=19\,\tau_{\mathrm R}(19)\Delta`$, with Ramanujan's $`\tau_{\mathrm R}(19)=10661420`$), and $`c_{20,20}=19^{12}`$.

*Proof.* Let $`B_r`$ denote the right-hand side; it is a level-one modular form of weight $`12r`$. We show $`e_r=B_r`$ by strong induction on $`r`$. For $`r=0`$ both sides are $`1`$. Let $`1\le r\le20`$. Newton's identities (`newton_G`) give
```math
r\,e_r=(-1)^{r+1}\sum_{a\lt r}(-1)^ae_aP_{r-a}.
```
By induction $`e_a=B_a`$ for $`a\lt r`$, so it suffices that
```math
F_r:=r\,B_r-(-1)^{r+1}\sum_{a\lt r}(-1)^aB_a\,P_{r-a}=0 .
```
$`F_r`$ is a level-one modular form of weight $`12r`$ (each $`B_aP_{r-a}`$ has weight $`12a+12(r-a)`$). By Sturm's bound in level one (Mathlib's `ModularForm.sturm_bound_levelOne`), a modular form of weight $`12r`$ whose $`q`$-expansion coefficients of $`q^0,\dots,q^r`$ vanish is zero. The coefficients of $`q^0,\dots,q^{20}`$ of $`B_a`$ ($`a\le20`$) and of $`T_{19}(\Delta^m)`$ ($`m\le20`$; this needs $`\Delta^m`$ up to $`q^{380}`$) are integers that the Lean kernel computes exactly, from $`\Delta=q\prod(1-q^n)^{24}`$ and $`E_4=1+240\sum\sigma_3(n)q^n`$, by Kronecker substitution: a truncated integer power series is encoded as one integer in base $`2^{4608}`$, so that each product of series is one multiplication of integers (`KernelCore`, with the soundness proof in `Kronecker` and `QCoeffs`). With these tables the kernel checks that the coefficients of $`q^0,\dots,q^r`$ of $`F_r`$ vanish (`newtonTable`, `coeff_FZ`). Hence $`F_r=0`$ (`Ffun_eq_zero`) and $`e_r=B_r`$. $`\square`$

### 1.3 Proof of Lemma 1.1

By Vieta's formulas,
```math
\prod_i(Y-\Delta_i)=\sum_{r=0}^{20}(-1)^re_rY^{20-r}
```
vanishes at $`Y=\Delta_\infty`$. With Lemma 1.2,
```math
\Psi(e,d,d_{19}):=\sum_{r=0}^{20}(-1)^r\Bigl(\sum_{a\le r}c_{r,a}e^{3(r-a)}d^a\Bigr)(19^{12}d_{19})^{20-r}
```
satisfies $`\Psi\bigl(E_4(\tau),\Delta(\tau),\Delta(19\tau)\bigr)=0`$ for every $`\tau`$ (`modPoly_eval_eq_zero`). Let $`E_{4,\mathbb Z},\Delta_{\mathbb Z}\in\mathbb Z[[q]]`$ be the integer $`q`$-expansions of $`E_4`$ and $`\Delta`$ (Lean: `E4Z`, `deltaZ`; `ModularBridge` proves that Mathlib's `qExpansion` of $`E_4`$ and of `CuspForm.discriminant` are these series). The three series $`E_{4,\mathbb Z}(q)`$, $`\Delta_{\mathbb Z}(q)`$, $`\Delta_{\mathbb Z}(q^{19})`$ converge absolutely at $`q=e^{2\pi i\tau}`$ to $`E_4(\tau)`$, $`\Delta(\tau)`$, $`\Delta(19\tau)`$, and evaluation at $`q`$ is a ring homomorphism on absolutely convergent series. So the integer power series
```math
\Psi\bigl(E_{4,\mathbb Z},\Delta_{\mathbb Z},\Delta_{\mathbb Z}(q^{19})\bigr)
```
sums to $`0`$ at every $`q=e^{2\pi i\tau}`$, and by uniqueness of $`q`$-expansions it is $`0`$ in $`\mathbb Z[[q]]`$ (`psiZ_eq_zero`).

Reduce modulo $`5`$: $`E_{4,\mathbb Z}\mapsto1`$ (as $`240\equiv0`$), $`\Delta_{\mathbb Z}\mapsto X`$, $`19^{12}\mapsto1`$, and the kernel checks $`(-1)^rc_{r,a}\equiv e_{a,20-r}\pmod5`$ for all $`0\le a,r\le20`$, where $`c_{r,a}:=0`$ for $`a\gt r`$ (`cCoef_congr_int`; for $`a\gt r`$ this says $`e_{a,j}\equiv0`$ when $`a+j\gt 20`$). So the reduction of this power series is
```math
\sum_{a,j}e_{aj}X(q)^aX(q^{19})^j=E\bigl(X(q),X(q^{19})\bigr),
```
which is therefore $`0`$ (`modEq19_of_esymm`). $`\square`$

## 2. $`T`$ as a trace over the roots

Let $`A_E=\mathbb F_5[X][Y]/(E)`$, free of rank $`20`$ over $`\mathbb F_5[X]`$ since $`E`$ is monic in $`Y`$, and let $`\mathrm{Tr}_E:A_E\to\mathbb F_5[X]`$ be the trace.

**Lemma 2.1** (`heckeTraceHyp_holds`). For every $`k\ge1`$, $`T(X^k)=-\mathrm{Tr}_E(Y^k)(X)`$.

*Proof* (`Bridge.heckeTrace_of_modEq19`). Let $`K=\mathbb F_{5^9}`$ (`GaloisField 5 9`); since $`19\mid5^9-1`$, $`K`$ contains a primitive $`19`$th root of unity $`\zeta`$. Work in $`K[[t]]`$, where $`t`$ plays the role of $`q^{1/19}`$: let $`\iota:\mathbb F_5[[q]]\to K[[t]]`$, $`q\mapsto t^{19}`$ (injective), and $`\sigma_j:\mathbb F_5[[q]]\to K[[t]]`$, $`q\mapsto\zeta^jt`$. Let $`\varphi:\mathbb F_5[X]\to K[[t]]`$ send $`X`$ to $`\iota(X)=X(t^{19})`$. Applying $`\iota`$ to Lemma 1.1 shows that $`X(t^{361})`$ is a root of $`E(X(t^{19}),Y)`$. Applying $`\sigma_j`$ to the symmetric form $`E(X(q^{19}),X(q))=0`$, and using $`\sigma_j(X(q^{19}))=X(t^{19})`$ (as $`\zeta^{19}=1`$), shows that $`X(\zeta^jt)`$ is a root for each $`j\lt 19`$. These $`20`$ roots are pairwise distinct (their coefficients of $`t^1`$ are $`0`$ and $`\zeta^j`$), and $`K[[t]]`$ is an integral domain, so the trace of $`Y^k`$ is the sum of the $`k`$th powers of the roots (`trace_root_pow_eq_sum`, a general lemma proved with a Vandermonde matrix and its adjugate):
```math
\varphi\bigl(\mathrm{Tr}_E(Y^k)\bigr)=X(t^{361})^k+\sum_{j\lt 19}X(\zeta^jt)^k .
```
Write $`X^k=\sum_nc_k(n)q^n`$. Then $`X(t^{361})^k=\sum_nc_k(n)t^{361n}`$ and, since $`\sum_{j\lt 19}\zeta^{jm}=19\,[19\mid m]=-[19\mid m]`$ in $`\mathbb F_5`$, $`\sum_jX(\zeta^jt)^k=-\sum_nc_k(19n)t^{19n}`$. On the other hand
```math
\iota\bigl(T(X^k)\bigr)=\sum_n\bigl(c_k(19n)-[19\mid n]\,c_k(n/19)\bigr)t^{19n}.
```
Comparing,
```math
\iota\bigl(T(X^k)\bigr)=-\varphi\bigl(\mathrm{Tr}_E(Y^k)\bigr)=\iota\bigl(-\mathrm{Tr}_E(Y^k)(X)\bigr),
```
and $`\iota`$ is injective. $`\square`$

**Uniqueness.** $`X=q\cdot g`$ with $`g(0)=1`$, so for a nonzero polynomial $`P`$ the lowest coefficient of $`P(X)`$ is the lowest coefficient of $`P`$; hence $`P\mapsto P(X)`$ is injective (`aeval_deltaT_injective`). So $`-\mathrm{Tr}_E(Y^k)`$ is the only polynomial $`P`$ with $`P(X)=T(X^k)`$, and $`D(k)=\deg_X\mathrm{Tr}_E(Y^k)`$ (`Ddeg_eq_degree_pE`).

Since $`\mathrm{Tr}_E(Y^k)`$ is a power sum of the roots of $`E(X,\cdot)`$, Lemma 2.1 says that $`k\mapsto T(X^k)`$ satisfies a linear recurrence of order $`20`$ over $`\mathbb F_5[X]`$ with characteristic polynomial $`E(X,\cdot)`$; this is the Hecke recursion of Medvedovsky (Section 8.3).

## 3. The expansion at $`X=\infty`$

In characteristic $`5`$, $`j=E_4^3/\Delta\equiv1/X`$, so $`X=\infty`$ is the supersingular point $`j=0`$. Put $`X=u^{-3}`$, $`Y=X(1+uV)`$ and
```math
H(u,V)=u^{40}E\bigl(u^{-3},u^{-3}(1+uV)\bigr)=\sum_{i,j,b}e_{ij}\binom jb\,u^{40-3(i+j)+b}V^b\in\mathbb F_5[u][V].
```
No negative power of $`u`$ occurs: the Lean development defines $`H`$ by its coefficient table and proves $`u^{60}E\bigl(u^{-3},u^{-3}(1+uV)\bigr)=u^{20}H(u,V)`$ by a kernel check of all coefficients (`Kpoly_eq`). $`H`$ is monic of degree $`20`$ in $`V`$, and
```math
H(0,V)=V^{20}+3V^{14}+V^8+3V^2=V^2(V^6-2)^2(V^6-3),
```
which divides $`(V^{25}-V)^2`$ (its roots lie in $`\mathbb F_{25}`$, with multiplicity at most $`2`$).

Let $`A_H=\mathbb F_5[u][V]/(H)`$, $`U=1+uV`$, and $`\tau(k)=\mathrm{Tr}_H(U^k)\in\mathbb F_5[u]`$.

**Lemma 3.0** (the base change; `bridge`, `degree_pE`). Over the Laurent polynomials $`\mathbb F_5[u,u^{-1}]`$, with $`X\mapsto u^{-3}`$, the map $`Y\mapsto u^{-3}(1+uV)`$ is an isomorphism
```math
A_E\otimes\mathbb F_5[u,u^{-1}]\cong A_H\otimes\mathbb F_5[u,u^{-1}],
```
and traces commute with base change. Hence $`\mathrm{Tr}_E(Y^k)(u^{-3})=u^{-3k}\tau(k)(u)`$, so $`\mathrm{Tr}_E(Y^k)=0`$ iff $`\tau(k)=0`$, and otherwise
```math
3\deg_X\mathrm{Tr}_E(Y^k)+v_u(\tau(k))=3k,\qquad\text{i.e.}\qquad D(k)=k-v_u(\tau(k))/3 .
```

**Lemma 3.1** (Frobenius congruence; `frob_cong`). In $`A_H`$, for every $`t\ge2`$: $`V^{5^t}\equiv V^{25}\pmod{u^{12}A_H}`$ if $`t`$ is even, and $`V^{5^t}\equiv V^{125}\pmod{u^{12}A_H}`$ if $`t`$ is odd.

*Proof.* Since $`H(0,V)\mid(V^{25}-V)^2`$, $`(V^{25}-V)^2\in uA_H`$ (`frob_base`; checked in the model below). In characteristic $`5`$, for $`s\ge0`$,
```math
V^{5^{s+2}}-V^{5^s}=(V^{25}-V)^{5^s}=(V^{25}-V)\cdot\bigl((V^{25}-V)^2\bigr)^{(5^s-1)/2}\in u^{(5^s-1)/2}A_H,
```
and $`(5^s-1)/2\ge12`$ for $`s\ge2`$. Telescoping from $`t`$ down to $`2`$ ($`t`$ even) or $`3`$ ($`t`$ odd) gives the claim. $`\square`$

**Finite trace data** (`tau_one`, `tau_two`, `lead_V5`, `lead_V25`, `lead_V125`, `lead_low`). $`\tau(1)=\tau(2)=0`$ (the $`Y^{19}`$, $`Y^{18}`$ coefficients of $`E`$ vanish). The leading terms (lowest powers of $`u`$) of the following traces are:

| | $`\mathrm{Tr}_H(U^jV^5)`$ | $`\mathrm{Tr}_H(U^jV^{25})`$ | $`\mathrm{Tr}_H(U^jV^{125})`$ |
|---|---|---|---|
| $`j=1`$ | $`2u`$ | $`u^5`$ | $`2u`$ |
| $`j=2`$ | $`4u`$ | $`u^5`$ | $`4u`$ |

and, for $`s\lt 25`$ with $`s\equiv3,4\pmod5`$, $`v_u(\tau(s))=6`$, except $`v_u(\tau(13))=9`$ and $`v_u(\tau(14))=12`$.

These are finite computations in $`(\mathbb F_5[u]/u^N)[V]/(H)`$. The Lean development computes them with a small model of this ring (coordinates of $`V^m\bmod H`$ in the basis $`1,V,\dots,V^{19}`$, truncated modulo $`u^N`$, with multiplication by $`V`$ as the companion shift; `Core.Model`), checked by the kernel, and proves that the model computes $`\mathrm{Tr}_H`$ (`Core.ModelCorrect`).

## 4. Part (1): Table 2

By Lemmas 2.1 and 3.0, $`D(k)=k-v_u(\tau(k))/3`$. For $`k=1,2`$, $`\tau(k)=0`$, so $`T(X)=T(X^2)=0`$ and $`D(1)=D(2)=-\infty`$.

*Case* $`k=j+5^tm`$, $`j\in\{1,2\}`$, $`t\ge1`$, $`5\nmid m`$ (`lead_caseA`). In characteristic $`5`$, $`U^{5^t}=1+u^{5^t}V^{5^t}`$, so
```math
U^k=U^j\sum_r\binom mr u^{r5^t}V^{r5^t}.
```
The term $`r=0`$ has trace $`\tau(j)=0`$. The term $`r=1`$ is $`m\,u^{5^t}\mathrm{Tr}_H(U^jV^{5^t})`$; by the table (for $`t=1`$) and by Lemma 3.1 (for $`t\ge2`$; the leading exponents $`1`$ and $`5`$ are below $`12`$), its valuation is exactly $`5^t+1`$ for odd $`t`$ and $`5^t+5`$ for even $`t`$. The terms with $`r\ge2`$ have valuation $`\ge2\cdot5^t`$, which is larger. Since $`v_5(k-j)=t`$, this gives the first line of Table 2.

*Case* $`k\equiv3,4\pmod5`$ (`lead_caseB`). Write $`k=25m+s`$, $`0\le s\lt 25`$. Then $`U^k=U^s(1+u^{25}V^{25})^m\equiv U^s\pmod{u^{25}}`$, and $`v_u(\tau(s))\in\{6,9,12\}`$ is below $`25`$. This gives $`D(k)=k-2`$, $`k-3`$ ($`s=13`$), $`k-4`$ ($`s=14`$). $`\square`$

Lean: `pE_degree` ($`\deg\mathrm{Tr}_E(Y^k)=`$ Table 2 for $`k\ge1`$, $`5\nmid k`$), `tableII_Ddeg`, and `boylanSwati_part1` (existence of the polynomial, and the degree of every such polynomial).

## 5. Part (2): the digit formula

Let $`c_0=0`$, $`c_1=2`$, $`c_i=3c_{i-1}+2c_{i-2}`$ ($`c=0,2,6,22,78,278,990,\dots`$; Lean: `c`), and let $`B`$ be the function on $`0\le s\lt 25`$:

| $`s`$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| $`B(s)`$ | 0 | 1 | 1 | 2 | 2 | 1 | 3 | 3 | 4 | 4 | 1 | 5 | 5 | 5 | 5 | 2 | 6 | 6 | 7 | 7 | 2 | 8 | 8 | 9 | 9 |

For $`5\nmid s\lt 25`$, $`B(s)=S'(s)`$ (from Table 2); the values $`B(5a)`$ are auxiliary and used only in part (4). For $`n=\sum a_i5^i`$ put
```math
W(n)=B(n\bmod25)+\sum_{i\ge2}a_ic_i
```
(Lean: `W`), and $`W(-\infty)=0`$.

In this section and the next, Table 2 is the only input: the Lean theorems hold for every function $`D`$ satisfying Table 2 at all $`k\ge1`$ with $`5\nmid k`$ (`boylanSwati_parts_2_3`), and are applied to the true $`D`$ by Section 4.

**Lemma 5.1** (`step_spec`, `Sprime_eq_W`). For $`5\nmid n`$: $`D'(n)`$ is $`-\infty`$ or prime to $`5`$ and less than $`n`$, and $`W(n)-W(D'(n))=1`$. Hence $`S'(n)=W(n)`$.

*Proof.* $`D'(n)`$ is never a multiple of $`5`$, by definition. Let $`s=n\bmod25`$.
* If $`s\notin\{1,2\}`$: for $`s\equiv1,2\pmod5`$ (that is, $`s\in\{6,7,11,12,16,17,21,22\}`$), $`v_5(n-j)=1`$ and $`D(n)=n-2`$; for $`s\equiv3,4\pmod5`$, $`D(n)=n-\delta(s)`$ with $`\delta(s)\in\{2,3,4\}`$ according to $`s`$, and $`s-\delta(s)\ge1`$; subtracting $`1`$ at a multiple of $`5`$ leaves a block value $`\ge4`$. So the step acts only inside the low two-digit block, without borrow, and $`W`$ drops by $`B(s)-B(D'(s))=S'(s)-S'(D'(s))=1`$.
* If $`s=j\in\{1,2\}`$ and $`n\gt 2`$: $`n=5^tm+j`$ with $`t\ge2`$, $`5\nmid m`$. Then $`D'(n)=5^t(m-1)+R_{t,j}`$ with $`R_{t,j}=\tfrac{2\cdot5^t-\delta}3+j-\epsilon`$, where $`\delta=1`$ ($`t`$ odd) or $`5`$ ($`t`$ even), and $`\epsilon=1`$ exactly when $`t`$ is odd and $`j=2`$ (because $`(5^t+1)/3\equiv2`$ for odd $`t`$ and $`(5^t+5)/3\equiv0\pmod5`$ for even $`t`$). Here $`0\lt R_{t,j}\lt 5^t`$ and the digit of $`n`$ at position $`t`$ is $`m\bmod5\ne0`$, so the step removes one unit at position $`t`$ (weight $`c_t`$), replaces the low part $`j`$ (weight $`B(j)=1`$) by $`R_{t,j}`$, and causes no other carry. Now $`R_{2,j}=16,17`$ with $`W=6=c_2`$; $`R_{3,j}=84=3\cdot25+9`$ with $`W=3c_2+B(9)=22=c_3`$; and for $`t\ge4`$, $`R_{t,j}=16\cdot5^{t-2}+R_{t-2,j}`$ (since $`\tfrac23(5^t-5^{t-2})=16\cdot5^{t-2}`$ and $`16=(31)_5`$), so by induction $`W(R_{t,j})=3c_{t-1}+c_{t-2}+c_{t-2}=c_t`$. In all cases $`W`$ drops by exactly $`1`$.
* If $`n\in\{1,2\}`$: $`D'(n)=-\infty`$ and $`W(n)=1`$.

Strong induction on $`n`$ gives that the iteration reaches $`-\infty`$ and $`S'(n)=W(n)`$. $`\square`$

Consequently $`S'(5^t+1)=c_t+B(1)=c_t+1`$ for $`t\ge2`$, while $`S'(2)=1`$ and $`S'(6)=3`$ give the values for $`t=0,1`$ (`Sprime_pow_add_one`); and, for $`5\nmid k`$,
```math
S'(k)=W(k)=S'(a_0+5a_1)+\sum_{i\ge2}a_ic_i.
```
This is part (2) (`part2`).

## 6. Part (3): growth

Let $`\rho=\tfrac{3+\sqrt{17}}2\approx3.5616`$, the larger root of $`x^2=3x+2`$, and $`\alpha=\log_5\rho`$. By induction, $`\rho^{i-1}\le c_i\le\rho^i`$ for $`i\ge1`$ (`rho_pow_le_c`, `c_le_rho_pow`). If $`5^t\le n\lt 5^{t+1}`$, then $`n`$ has at most $`4`$ units in each position $`2,\dots,t`$ and $`B\le9`$, so
```math
W(n)\le9+4\sum_{i=2}^{t}\rho^i\le9+\frac{4\rho}{\rho-1}\rho^t\le9+6\,n^\alpha,
```
using $`\rho^t=(5^t)^\alpha\le n^\alpha`$ and $`4\rho/(\rho-1)\lt 5.57`$ (`W_le`). For $`k\ge1`$, $`5\nmid k`$, Lemma 5.1 gives $`S'(k)=W(k)\le9+6\,k^\alpha\le15\,k^\alpha`$ (`part3`). Conversely $`S'(5^t+1)=c_t+1\ge\rho^{t-1}`$, which gives $`(5^t+1)^\alpha\le2\rho\,S'(5^t+1)`$ (`part3_sharp`). $`\square`$

## 7. Part (4): the nilpotency bound

For $`i\ge2`$ and $`M=\sum_jd_j5^j`$ put $`G_i(M)=\sum_jd_jc_{i+j}`$; thus $`W(25M+r)=G_2(M)+B(r)`$ for $`0\le r\lt 25`$. For $`A=c_i`$, $`C=c_{i-1}`$ define $`F_i(g)`$ for $`g=-3,\dots,2`$ by $`(-A-2C,\ -A,\ -2C,\ -2C,\ 0,\ A-2C)`$.

Two elementary facts are used below. *Carry bound* (`G_add_le`): $`G_i(K+J)\le G_i(K)+G_i(J)`$, because a carry replaces $`5c_j`$ by $`c_{j+1}=3c_j+2c_{j-1}\le5c_j`$; hence $`W(25K+m)\le G_2(K)+W(m)`$. *Additivity* (`G_lucas`): if $`L\preceq M`$ digitwise (equivalently, by Lucas' theorem, $`5\nmid\tbinom ML`$), then $`G_i(M-L)+G_i(L)=G_i(M)`$.

**Lemma 7.1** (digit inequality; `lemma71`). If $`L\ge1`$, $`J\ge0`$, $`i\ge2`$ and $`3J\le2L+g`$ with $`g\in\{-3,\dots,2\}`$, then $`G_i(J)-G_i(L)\le F_i(g)`$. For $`g=-2`$, equality forces $`L=25^v`$ and $`3J+2=2L`$, and for $`g=-1`$ it forces $`L=5\cdot25^v`$ and $`3J+1=2L`$, for some $`v\ge0`$.

*Proof.* Induction on the number of digits of $`L`$, proving the inequality and both equality clauses together. Write $`L=5L'+d`$, $`J=5J'+e`$. Then $`G_i(J)-G_i(L)=(e-d)c_i+G_{i+1}(J')-G_{i+1}(L')`$ and $`3J'\le2L'+g'`$ with $`g'=\lfloor(g+2d-3e)/5\rfloor\in[-3,2]`$. If $`L'\gt 0`$, it suffices that $`(e-d)A+F_{i+1}(g')\le F_i(g)`$, where $`F_{i+1}`$ uses $`(c_{i+1},c_i)=(3A+2C,A)`$. If $`L'=0`$, then $`d\gt 0`$, and $`3J'\le g'\le2`$ forces $`J'=0`$ and $`g'\ge0`$, so it suffices that $`(e-d)A\le F_i(g)`$. These finitely many inequalities ($`g\in[-3,2]`$, $`d,e\in[0,4]`$) are linear in $`(A,C)`$; they hold for all $`(A,C)`$ with $`C\ge1`$ and $`3C\le A\le4C`$, which is the case for $`(c_i,c_{i-1})`$, $`i\ge2`$.

The equality analysis is part of the same case check: from $`g=-2`$ the only equality steps are the continuing step $`(d,e,g')=(0,1,-1)`$ and the terminal step $`(d,e)=(1,0)`$, and from $`g=-1`$ only the continuing step $`(0,3,-2)`$. So equality at $`g=-2`$ with $`L'\gt 0`$ forces $`(d,e)=(0,1)`$ and equality at $`g'=-1`$ for $`(L',J')`$, hence by induction $`L=5L'=25^{v+1}`$ and $`3J+2=5(3J'+1)=2L`$; the terminal equality step gives $`L=1`$, $`J=0`$. Equality at $`g=-1`$ forces $`(d,e)=(0,3)`$, $`L'\gt 0`$ and equality at $`g'=-2`$ for $`(L',J')`$, hence $`L=5\cdot25^v`$ and $`3J+1=5(3J'+2)=2L`$. For $`g=-2`$ this means $`L=(10\cdots0)_5`$ with $`2v`$ zeros and $`J=(31\cdots31)_5`$ with $`v`$ blocks $`31`$, i.e. $`J=16(25^v-1)/24=(2L-2)/3`$. $`\square`$

**Lemma 7.2** (`lemma72`). Let $`1\le s\lt 25`$, $`5\nmid s`$, $`L\ge1`$, and $`0\le m`$ with $`3m\le3s+50L`$ (that is, $`m\le s+\lfloor2l/3\rfloor`$, $`l=25L`$). Then $`W(m)\le B(s)+G_2(L)`$, with equality only if $`s\in\{2,7\}`$, $`L=25^v`$ and $`3m+2=3s+50L`$.

*Proof.* Write $`m=25J+r`$. Then $`3J\le2L+g`$ with $`g=\lfloor3(s-r)/25\rfloor\in[-3,2]`$, so by Lemma 7.1, $`W(m)=G_2(J)+B(r)\le G_2(L)+F_2(g)+B(r)`$. A finite check gives $`B(r)+F_2(g)\le B(s)`$ for all such $`(s,r,g)`$, with equality only at $`(s,r,g)=(2,18,-2)`$ and $`(7,23,-2)`$; equality overall needs equality in Lemma 7.1 at $`g=-2`$. $`\square`$

**Lemma 7.3** (support; `support_pE`). For $`5\nmid n`$, every exponent $`m`$ occurring in $`\mathrm{Tr}_E(Y^n)`$ satisfies $`m\lt n`$ and $`W(m)\lt W(n)`$.

*Proof.* Write $`n=25M+s`$ with $`5\nmid s`$. In characteristic $`5`$, $`Y^n=Y^s\bigl(X^{25}+(Y-X)^{25}\bigr)^M`$, so
```math
\mathrm{Tr}_E(Y^n)=\sum_{L\preceq M}\binom ML\,X^{25(M-L)}P_{s,25L},\qquad P_{s,l}=\mathrm{Tr}_E\bigl(Y^s(Y-X)^l\bigr)
```
(`pE_expand`). Under the base change of Lemma 3.0, $`P_{s,l}(u^{-3})=u^{-(3s+2l)}\mathrm{Tr}_H(U^sV^l)`$, so $`[X^i]P_{s,l}=[u^{3s+2l-3i}]\mathrm{Tr}_H(U^sV^l)`$ for $`3i\le3s+2l`$ and $`0`$ otherwise; in particular $`\deg P_{s,l}\le s+\lfloor2l/3\rfloor`$.
* For $`L\gt 0`$, Lemma 7.2 gives $`W(m')\lt B(s)+G_2(L)`$ for every exponent $`m'`$ of $`P_{s,25L}`$, except possibly at the boundary $`s\in\{2,7\}`$, $`25L=25^{v+1}`$, $`3m'+2=3s+50L`$. There the coefficient of $`X^{m'}`$ is $`[u^2]\mathrm{Tr}_H(U^sV^{25L})`$. Since $`U^7=U^2(1+u^5V^5)\equiv U^2\pmod{u^5}`$ and, by Lemma 3.1 and the table, $`\mathrm{Tr}_H(U^2V^{25^{v+1}})\equiv\mathrm{Tr}_H(U^2V^{25})\equiv u^5\pmod{u^6}`$, this coefficient is $`0`$.
* For $`L=0`$, $`P_{s,0}=\mathrm{Tr}_E(Y^s)`$ has degree $`D(s)`$ by Section 4, and a finite check shows $`B(m')\lt B(s)`$ for every $`m'\le D(s)`$, $`s\lt 25`$.

Finally, by the carry bound, $`W(25(M-L)+m')\le G_2(M-L)+W(m')`$, and $`G_2(M-L)+G_2(L)=G_2(M)`$ for $`L\preceq M`$. So every exponent of every summand has weight $`\lt G_2(M)+B(s)=W(n)`$. The bound $`m\lt n`$ follows from $`\deg\mathrm{Tr}_E(Y^n)=D(n)\lt n`$. $`\square`$

**Lemma 7.4** (`W_le_W_five_mul`). $`W(n)\le W(5n)`$ for all $`n\ge0`$.

*Proof.* With low digits $`n\bmod25=5b+a`$:
```math
W(5n)=B(5a)+6b+\sum_{i\ge2}a_ic_{i+1}\quad\text{and}\quad W(n)=B(5b+a)+\sum_{i\ge2}a_ic_i;
```
a finite check gives $`B(5a)+6b\ge B(5b+a)`$, and $`c_{i+1}\ge c_i`$. $`\square`$

**Proof of part (4)** (`kill_W`, `part4_nilpotencyIndex_le`). We show $`T^{W(n)}(X^n)=0`$ for every $`n\ge1`$, by strong induction. If $`5\mid n`$: $`T(F^5)=T(F)^5`$ on $`\mathbb F_5[[q]]`$ (`heckeT19_pow_five`), so $`T^{u}(X^n)=T^{u}(X^{n/5})^5`$, and $`W(n/5)\le W(n)`$ by Lemma 7.4. If $`5\nmid n`$: by Lemma 2.1, $`T(X^n)=-\mathrm{Tr}_E(Y^n)(X)`$; its constant term is $`0`$ (as $`T`$ kills constant terms), so every exponent $`m`$ satisfies $`1\le m\lt n`$ and $`W(m)\le W(n)-1`$ by Lemma 7.3; by induction $`T^{W(n)-1}(X^m)=0`$ for each of them, so $`T^{W(n)}(X^n)=T^{W(n)-1}(T(X^n))=0`$. For $`5\nmid k`$, $`W(k)=S'(k)`$ (Lemma 5.1), so the nilpotency index satisfies $`1\le N(k)\le S'(k)`$. $`\square`$

## 8. Remarks

### 8.1 The genuine Hecke operator

The operator $`T`$ of Section 0 is defined on $`\mathbb F_5[[q]]`$ by a formula. The Lean development also proves that it is the reduction of the genuine Hecke operator: for every $`k\ge1`$ and $`u\ge0`$, the $`q`$-expansion of $`T_{19}^u(\Delta^k)`$, with $`T_{19}`$ the level-one Hecke operator of Section 1.1 (defined from Mathlib's `ModularForm.trace`), has integer coefficients and reduces modulo $`5`$ to $`T^u(X^k)`$ (`reduce_iterate`). Consequently $`N(k)`$ is the least $`u\ge1`$ for which the $`q`$-expansion of $`T_{19}^u(\Delta^k)`$ is $`\equiv0\pmod5`$ (`Nnil_eq_genuine`), and part (1) holds verbatim for the reduction of $`\Delta^k\mid T_{19}`$ (`part1_genuine`).

### 8.2 A consistency check

Independently of the proof, a Lean function (`D19trunc`) computes $`T(X^k)`$ from truncated $`q`$-expansions modulo $`(5,q^{2471})`$ for $`1\le k\le130`$ with packed integer arithmetic and eliminates powers of $`X`$; the kernel checks that the resulting degree agrees with Table 2 for every $`5\nmid k\le130`$ (`tableII_certificate`). The packed arithmetic is not itself proved correct in Lean, so this is only a check of the transcription of Table 2. It is not used in the proof, where Table 2 is the theorem `tableII_Ddeg`.

### 8.3 Related work

* **The Hecke recursion and the modular equation.** A. Medvedovsky [Med15] studied the linear recursion through which $`T_\ell`$ acts on powers of $`\Delta`$ modulo $`p`$ (the Hecke recursion, governed by the level-$`\ell`$ modular equation) and tabulated its polynomials. Her published table of Hecke recursion polynomials modulo $`5`$ [Med-data] contains $`P_{19,y}(X)`$, and $`P_{19,y}(X)=E(y,X)`$ coefficient by coefficient (a comparison made outside the formal development; see [docs/prior-work.md](../../docs/prior-work.md)): the polynomial $`E`$ of Lemma 1.1 was known. Since $`j\equiv1/X\pmod5`$, the classical modular polynomial $`\Phi_{19}`$ (tabulated by A. V. Sutherland; algorithm of R. Bröker, K. Lauter and A. V. Sutherland, arXiv:1001.0402) describes the same correspondence in the coordinate $`j`$. [Med15, §8.5] also shows that $`T_{19}`$ lowers the degree in $`\Delta`$ by at least two modulo $`5`$ and gives a sublinear bound for $`N(k)`$, with exponent $`\log_{25}23`$. [BS] (v3) discuss this recursion and report that they did not obtain Table 2 from it. Our proof of Lemma 1.1 is independent of these sources and formalized.
* **Traces at the supersingular point.** P. Monsky's MathOverflow question 153787 [Mon] (2014–2015) studies the level-$`N`$ modular equation for $`\Delta`$ in small characteristics, notes that in characteristic $`5`$ the only supersingular value is $`j=0`$, and observes that $`T_N(F^k)`$ is a trace in the degree-$`(N+1)`$ extension, controlled by Newton's identities. This is the viewpoint of Sections 2–3. It contains no degree formula, digit formula or nilpotency bound for $`p=5`$.
* **Other primes.** In characteristic $`2`$, J.-L. Nicolas and J.-P. Serre determined the nilpotency order of Hecke operators on level-one forms exactly [NS12].

## References

* [BS] M. Boylan, Swati, *Indices of nilpotency in certain spaces of modular forms*, arXiv:2410.24182 (v1 2024, v2 2025, v3 2026); Acta Arith. 224 (2026), 197–220, doi:10.4064/aa250318-15-12.
* [Med15] A. Medvedovsky, *Lower bounds on dimensions of mod-$`p`$ Hecke algebras: the nilpotence method*, PhD thesis, Brandeis University, 2015 (Proposition 6.2, §8.5); see also A. Medvedovsky, *Nilpotence order growth of recursion operators in characteristic* $`p`$, Algebra Number Theory 12 (2018), 693–722 (with a corrected proof of the thesis's general growth theorem).
* [Med-data] A. Medvedovsky, Hecke recursion polynomials modulo $`5`$, data file `HeckeRecursion_mod5`, https://math.bu.edu/people/medved/Mathdata/RecursionPolys/HeckeRecursion_mod5 (conventions: https://math.bu.edu/people/medved/recursionpoly.html).
* [Mon] P. Monsky, MathOverflow question 153787 (2014–2015), https://mathoverflow.net/q/153787.
* [NS12] J.-L. Nicolas, J.-P. Serre, *Formes modulaires modulo 2 : l'ordre de nilpotence des opérateurs de Hecke*, C. R. Math. Acad. Sci. Paris 350 (2012); arXiv:1204.1036.
* J. Sturm, *On the congruence of modular forms*, in: Number Theory (New York, 1984–1985), LNM 1240, Springer, 1987, 275–280 (the level-one Sturm bound, as formalized in Mathlib).
