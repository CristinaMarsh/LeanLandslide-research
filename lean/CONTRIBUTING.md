# Contribution policy

- Use small, reviewable statements; explain units, sign conventions and physical assumptions.
- Add source edition and page or equation number when available; mark unverified references explicitly.
- Do not add `sorry`, `admit`, project-specific axioms, or assume the target proposition as a hypothesis to evade proof obligations. Ordinary standard foundational dependencies of Lean/Mathlib are not banned; audit them transparently.
- Run `lake build` and `lake env lean docs/Audit.lean`; add every published theorem to the audit file.
- A passing CI checks formal correctness only. Review physical interpretation separately.
- Document AI-assisted code and unresolved issues; distinguish a draft from a compiled proof and from a scientifically reviewed result.
- Use English in public code and documentation. Criticism and corrections are welcome.

## Independent review

Use the [formal-science review protocol](docs/FORMAL_REVIEW.md). Automated
reviewers should work on pinned revisions in read-only mode by default;
changes require maintainer review and a separately authorized branch. Do not
access unrelated projects or alter prior results to resolve proof failures.

## Licensing

Contribute only material that can legitimately be shared under the project's
noncommercial research license. Identify third-party material and its license,
and confirm any relevant institutional or collaborator permissions. Do not
change the licensing policy without explicit maintainer authorization.
