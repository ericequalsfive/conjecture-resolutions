# Verification standard

[Home](../README.md) · [Catalogue](../CONTENTS.md) · [Lean project](../lean/README.md) · [Prior work](prior-work.md) · [Attribution](attribution.md)

Every result in this repository carries one status: **formally verified in Lean**. This page says what that means, what it does not mean, and how to check it yourself.

## What "formally verified in Lean" means

A result is formally verified when all of the following hold.

1. **A complete Lean proof.** The statement of the result is a theorem of the Lean 4 project in [`lean/`](../lean/), built with Lean **v4.35.0** and Mathlib **v4.35.0** (pinned in `lean/lean-toolchain`, `lean/lakefile.toml` and `lean/lake-manifest.json`). The theorems are listed, with their formal statements (some abbreviated), in [lean/README.md](../lean/README.md).
2. **No gaps and no shortcuts.** The sources contain no `sorry` or `admit`, no `native_decide`, no `axiom` declarations, no `implemented_by` or `extern`, and no option that bypasses the kernel. This is checked by [`lean/tools/scan_forbidden.py`](../lean/tools/scan_forbidden.py), which ignores comments. Finite certificates are checked by the kernel's `decide`.
3. **Only the standard axioms.** `#print axioms`, run on every main theorem in [`lean/ProofAudit.lean`](../lean/ProofAudit.lean), reports only `propext`, `Classical.choice` and `Quot.sound` (or a subset of them). The output is reproduced in [lean/README.md](../lean/README.md#axiom-audit).
4. **Kernel replay (not part of CI).** The compiled declarations of every module have also been replayed by `leanchecker`, the kernel checker shipped with the Lean toolchain; see "Checking it yourself" below to repeat this.
5. **Continuous integration.** The workflow [`.github/workflows/lean.yml`](../.github/workflows/lean.yml) rebuilds the project from the pinned versions on every push and pull request that changes files under `lean/`. It fails if a declaration uses `sorry`, if a main theorem is missing from the axiom report, if any reported axiom is not one of the three standard ones, or if the forbidden-construct scan finds anything.
6. **Faithful statements.** The formal definitions (for result 1: factors, factor complexity, reflection complexity, aperiodicity, recurrence, the automaton description, the limit; for result 2: $`\widetilde\Delta`$, the Hecke operator $`T_{19}`$ modulo 5, the degree function, $`D'`$, $`S'`$, $`c_t`$, the index of nilpotency, Table 2) and the formal statements of the conjectures are compared with the sources. The comparison is written out, definition by definition, in the section "Faithfulness of the formal statements" of [lean/README.md](../lean/README.md#faithfulness-of-the-formal-statements).

## What it does not mean

* **No human refereeing.** No human has refereed the written exposition in `results/*/PROOF.md`. The correctness of the formal results rests on the Lean kernel (together with the pinned Lean toolchain and the Mathlib definitions used in the statements, such as real numbers, limits along `atTop`, `Nat.card`, power series and polynomials over `ZMod 5`, and modular forms with their $`q`$-expansions).
* **The written proofs are not machine-checked.** Each `PROOF.md` is a human-readable exposition of the formally verified statements. Where its argument differs from the Lean proof (for result 1, the written proofs of Theorems A and B; for result 2, two details noted at the top of its PROOF.md), the Lean proof is the verified one; the written argument is offered for understanding.
* **Faithfulness is a matter of reading.** Lean checks that the formal theorems are proved; whether they say what the sources say depends on the definitions, which are short and documented in [lean/README.md](../lean/README.md). Please report any mismatch.
* **Priority is provisional.** The prior work known to us is listed, with dates, in [prior-work.md](prior-work.md); earlier work elsewhere cannot be excluded.

## Checking it yourself

With [elan](https://github.com/leanprover/elan) installed:

```sh
cd lean
lake exe cache get      # prebuilt Mathlib
lake build              # builds ConjRes and ProofAudit; prints the axiom audit
python3 tools/scan_forbidden.py .
```

The build output must contain no warning "declaration uses 'sorry'", and every "depends on axioms" line must list only `propext`, `Classical.choice` and `Quot.sound`. After the build, `lake env leanchecker <Module>` replays the declarations of a module (for example `ConjRes.Spectrum.Limits` or `ConjRes.BoylanSwati.Final`) in the kernel checker.

## Corrections

If you find an error, in particular a mismatch between a formal statement and its source, please open an issue on the repository with the result, the Lean name or the location in `PROOF.md`, and, if possible, a counterexample or a reference.
