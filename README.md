# LeanLandslide — a research reproducibility snapshot

**Formalizing mechanical reasoning in landslide analysis using Lean 4**

LeanLandslide explores a research paradigm in which mechanical knowledge is represented as explicit assumptions, mathematical statements, machine-checkable proofs, and counterexamples. The goal is to make prior reasoning inspectable and reusable when a mechanical model is refined, and to investigate how future scientific foundation models might retrieve and combine such knowledge with verifiable reasoning.

This release is a frozen reproducibility snapshot associated with a manuscript being prepared for journal submission. It does not claim peer review, acceptance, operational landslide prediction performance, or field validation.

## Scientific example

The paper studies downslope load redistribution between idealized blocks. For independent transfer paths, the source deficit must not exceed the sum of the available path-specific reserves and capacities. Adding moment balance preserves the necessity of that upper bound but not its sufficiency; the two-contact model supplies a counterexample and a revised exact criterion for positive moment arms. The value is not a new friction law or a new numerical solver, but a representation of which conclusions follow from which assumptions and how a proof can be reused when those assumptions change.

The examples are constructed. This software is **not** validated for engineering design or safety-critical prediction. The prospective integration with scientific foundation models is a research direction, not a demonstrated capability.

## Version and reproduction

- Original pinned Lean source commit: `95fccfb41cecfed687f79c0e2dd05e4ec3fa540e`
- Lean 4.19.0; Mathlib v4.19.0 (pinned in the dependency manifest).
- `README_REVIEW.md`: reproduction commands and figure provenance.
- `Supplement_S1.md`: mapping from the manuscript equations and examples to proof declarations.
- `lean/`: Lean source, build configuration, examples, numerical checks and archived audit declarations.
- `axioms.txt`: archived axiom audit; `verify.sh` checks that archive and independently recomputes examples. A fresh Lean build requires the pinned toolchain and dependencies.
- `art/` and `fonts/`: figure reproduction sources and third-party font license.

The snapshot is deliberately separate from the development repository and does not include submission correspondence or its Git history. The audit contains declarations beyond the main manuscript. No site data or full field model is claimed.

## Citation and license

Please cite this version when reusing the code or research example. See `CITATION.cff`.

The original project material is source-available for noncommercial research under the LeanLandslide Noncommercial Research License 1.0, subject to the licensors' rights. See [LICENSE](LICENSE), [licensing history](lean/docs/LICENSING.md), and the separate third-party license notices. This is not an OSI-approved open-source license.

Maintainer: Zhengjing Ma.
