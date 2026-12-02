# Conjecture resolutions: AI-produced proofs, formally verified in Lean

[![Lean](https://github.com/ericequalsfive/conjecture-resolutions/actions/workflows/lean.yml/badge.svg)](https://github.com/ericequalsfive/conjecture-resolutions/actions/workflows/lean.yml)

This repository contains complete resolutions of published open conjectures. The results were produced by AI systems (see [attribution](docs/attribution.md)) and are fully formalized and verified in Lean 4 with Mathlib: the Lean proofs contain no `sorry`, use only the standard axioms, and are rebuilt and re-checked by continuous integration. Correctness of the formal results rests on the Lean kernel; the written expositions have not been refereed by a human. Curated by [ericequalsfive](https://github.com/ericequalsfive).

[Catalogue](CONTENTS.md) · [Verification standard](docs/verification.md) · [Lean project](lean/README.md) · [Prior work](docs/prior-work.md) · [Attribution](docs/attribution.md)

## Results

| # | Result | Area | Lean |
|---:|---|---|:---:|
| 1 | [Blažek–Dvořáková–Pelantová's Conjecture 35](results/blazek-dvorakova-pelantova-reflection-spectrum/) is **false**; the set of limits of $`r(n)/\mathcal C(n)`$ over aperiodic words over finite alphabets is exactly $`[\tfrac12,1]`$ | Combinatorics on words | ✅ |
| 2 | [Boylan–Swati's Conjecture 1.7](results/boylan-swati-hecke-nilpotency-mod5/) is **true**: all four parts hold for every $`k\ge1`$ with $`5\nmid k`$ | Modular forms modulo $`p`$ | ✅ |

**Result 1.** Lean proves that the fixed point $`\mathbf x`$ of $`0\mapsto001`$, $`1\mapsto211`$, $`2\mapsto222`$ (Theorem A) and its binary coding $`\mathbf z`$ (Theorem B) are aperiodic counterexamples with $`r(n)/\mathcal C(n)\to\tfrac34`$, the binary one being recurrent, 3-automatic and of linear complexity. It also proves that every limit lies in $`[\tfrac12,1]`$ for every word over a finite alphabet, and that every value in $`[\tfrac12,1]`$ is the limit for a binary, recurrent, aperiodic word (Theorem C).

**Result 2.** Lean proves all four parts of the conjecture on $`\widetilde\Delta^k\mid T_{19}`$ modulo 5 for every $`k\ge1`$ with $`5\nmid k`$, with no hypotheses: the degree formula of Table 2, the recurrence and base-5 digit formula for $`S'(k)`$, the bound $`S'(k)\le15k^{\log_5((3+\sqrt{17})/2)}`$, and the nilpotency bound $`N_{19}(\widetilde\Delta^k,5)\le S'(k)`$. The proof derives the level-19 modular equation of $`\widetilde\Delta`$ modulo 5 from level-one identities, identifies $`T_{19}`$ with minus a trace over its roots, and obtains Table 2 from an expansion at the supersingular point; the digit formula and the growth bound follow from Table 2, and the nilpotency bound uses in addition the trace description and a digit analysis of the support of $`T_{19}(\widetilde\Delta^k)`$. The operator is shown to be the reduction modulo 5 of the genuine level-one Hecke operator $`T_{19}`$, defined from Mathlib's modular forms library.

**Lean column.** ✅ fully formalized and verified in Lean 4 (Lean and Mathlib v4.35.0) in the sense of [docs/verification.md](docs/verification.md). The Lean project lives in [`lean/`](lean/); theorem list, axiom audit, build instructions and notes on how the formal statements match the sources are in [`lean/README.md`](lean/README.md).

## How to read a result folder

| File | Content |
|---|---|
| `README.md` | the conjecture as stated in the source (quoted, or with the formulas as in the source and the prose paraphrased) with citation, what is proved, and the Lean theorems |
| `PROOF.md` | a self-contained written proof, with the Lean names of the formalized statements and the references |

## Licensing

* **Code** — the Lean sources in `lean/`, the script in `lean/tools/`, and the CI workflow — is licensed under the **MIT License**: [LICENSE](LICENSE).
* **Text** — the proofs, catalogue and documentation (all Markdown files) — is licensed under **CC BY 4.0**: [LICENSE-TEXT.md](LICENSE-TEXT.md).
* Short quotations of conjecture statements from the cited sources remain under their authors' or publishers' terms.

Copyright © 2026 [ericequalsfive](https://github.com/ericequalsfive) and contributors.

## Citing

Please cite the original sources of the conjectures, the published results each proof relies on (listed in each PROOF.md), and this repository with its commit hash. Priority claims are provisional: the prior work known to us is listed in [docs/prior-work.md](docs/prior-work.md), but earlier work elsewhere cannot be excluded.
