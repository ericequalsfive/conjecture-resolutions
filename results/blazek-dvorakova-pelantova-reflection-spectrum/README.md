# Blažek–Dvořáková–Pelantová's reflection-complexity conjecture (Conjecture 35)

**Disproved, and the full set of limits determined. Status: formally verified in Lean** ([lean/README.md](../../lean/README.md)). Result 1 of the [catalogue](../../CONTENTS.md):

* Conjecture 35 is false, even for binary, recurrent, $`3`$-automatic words of linear complexity; and the set of limits $`\lim r(n)/\mathcal C(n)`$ over aperiodic words over finite alphabets is exactly $`[\tfrac12,1]`$, every value attained by a binary, recurrent, aperiodic word. ✅

## The conjecture

For an infinite word $`\mathbf u`$ over a finite alphabet, $`\mathcal C(n)`$ is the number of factors of length $`n`$ and $`r(n)`$ (the *reflection complexity*) is the number of factors of length $`n`$ counted up to reversal. Always $`\tfrac12\mathcal C(n)\le r(n)\le\mathcal C(n)`$.

A. Blažek, L. Dvořáková, E. Pelantová, *Generalized reflection complexity*, [arXiv:2610.14637](https://arxiv.org/abs/2610.14637) (2026), §6.3, Conjecture 35 (verbatim from the arXiv source):

> If $`\mathbf u`$ is an aperiodic sequence such that $`L:=\lim_{n\to+\infty} r(n)/\mathcal C(n)`$ exists, then $`L=\frac12`$ or $`L=1`$.

This is Conjecture 29 of J.-P. Allouche, J. M. Campbell, S. Li, J. Shallit, M. Stipulanti, *The reflection complexity of sequences over finite alphabets*, Theory Comput. Syst. 69 (2025), Paper 31, [doi:10.1007/s00224-025-10234-x](https://doi.org/10.1007/s00224-025-10234-x), [arXiv:2406.09302](https://arxiv.org/abs/2406.09302) (numbering of v4), with the aperiodicity hypothesis added. The literal Conjecture 29 has no such hypothesis and is refuted by the periodic word $`(233)^\omega`$, as observed by L. Dvořáková and E. Pelantová, *Reflection on the reflection complexity*, Theory Comput. Syst. 70 (2026), Paper 35, [doi:10.1007/s00224-026-10278-7](https://doi.org/10.1007/s00224-026-10278-7), §6 of the journal version. That observation is theirs and is not claimed here.

## What is proved

Numbering as in [PROOF.md](PROOF.md); all names in the Lean column are in the namespace `ConjRes`.

| Statement | Lean |
|---|---|
| **General bounds.** For every word over a finite alphabet, $`2r(n)+\mathrm{Refl}(n)=2\mathcal C(n)+\mathrm{Pal}(n)`$, $`\mathcal C(n)\le2r(n)`$ and $`r(n)\le\mathcal C(n)`$ (due to Allouche et al.), so every limit of $`r/\mathcal C`$ lies in $`[\tfrac12,1]`$. | `ReflectionX.two_mul_r_add_Refl`, `ReflectionX.C_le_two_mul_r`, `ReflectionX.r_le_C`, `ReflectionX.limit_mem_Icc` |
| **Theorem A.** The fixed point $`\mathbf x`$ of $`0\mapsto001`$, $`1\mapsto211`$, $`2\mapsto222`$ is $`3`$-automatic and aperiodic, with $`\mathcal C(n)=4n-1`$ ($`n\ge1`$) and $`r(n)=3n`$ ($`n\ge8`$); so $`r/\mathcal C\to\tfrac34`$. | `Reflection.phi_images`, `Reflection.x_fixed`, `Reflection.x_unique`, `Reflection.factor_complexity`, `Reflection.reflection_complexity`, `Reflection.x_aperiodic`, `Reflection.ratio_limit` |
| **Theorem B.** Its binary coding $`\mathbf z`$ ($`0,2\mapsto0`$, $`1\mapsto1`$; $`\mathbf z[i]=1`$ iff the base-$`3`$ expansion of $`i`$ lies in $`\{0,1\}^*2\{1,2\}^*`$) is binary, $`3`$-automatic, recurrent and aperiodic, with $`\mathcal C(n)=4n-5`$ ($`n\ge7`$) and $`r(n)=3n-4`$ ($`n\ge8`$); so $`r/\mathcal C\to\tfrac34`$. | `Reflection23.z_digits`, `Reflection23.z_recurrent`, `Reflection23.z_aperiodic`, `Reflection23.factor_complexity`, `Reflection23.reflection_complexity`, `Reflection23.ratio_limit` |
| **Corollary 1.** Conjecture 35 is false, over an arbitrary finite alphabet and over the binary alphabet, also for words that are in addition recurrent, of linear complexity and automatic. | `Reflection.not_BDPConjecture35`, `Reflection23.not_BDPConjecture35`; binary form: `Reflection23.z_aperiodic`, `Reflection23.ratio_limit`, `Reflection23.z_recurrent`, `Reflection23.z_digits`, `Reflection23.factor_complexity` |
| **Theorem C.** For every $`L\in[\tfrac12,1]`$ there is a binary, recurrent, aperiodic word with $`r(n)/\mathcal C(n)\to L`$. | `Spectrum.spectrum_surj_recurrent`, `Spectrum.spectrum_surj` |
| **Corollary 2.** The set of limits of $`r/\mathcal C`$ over aperiodic words over finite alphabets is $`[\tfrac12,1]`$; binary words, and binary recurrent words, already give every value. | `Spectrum.limit_set_eq_finite`, `Spectrum.limit_set_eq`, `Spectrum.limit_set_eq_recurrent` |

The word of Theorem C is built from isolated binary patterns $`1\,0^{d+1}\,11`$ and their reversals $`11\,0^{d+1}\,1`$, arranged in self-similar blocks that make the word recurrent; the reversed pattern with displacement $`d`$ is included exactly when $`\lfloor ad\rfloor\lt\lfloor a(d+1)\rfloor`$, where $`a=1/L-1`$.

## Files

| File | Content |
|---|---|
| [PROOF.md](PROOF.md) | Self-contained mathematical exposition: definitions, the general bounds, Theorems A and B with human-readable proofs, Theorem C with the construction and proof that the Lean development formalizes, and the Lean names of the formalized statements |
| [lean/](../../lean/) | The Lean 4 / Mathlib proofs; [lean/README.md](../../lean/README.md) gives the formal statements, the axiom audit, build instructions and notes on how the formal definitions match the sources |

Prior work: as of 2026-11-30 we know of no earlier counterexample and no earlier determination of the set of limits; see [docs/prior-work.md](../../docs/prior-work.md). Priority is provisional. Attribution: [docs/attribution.md](../../docs/attribution.md).
