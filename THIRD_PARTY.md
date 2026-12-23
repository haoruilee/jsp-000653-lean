# Third-Party Notices

This repository (`jsp-000653-lean`) is licensed under the Apache License, Version 2.0 (see `LICENSE`).

## Dependencies

- **Mathlib** (`leanprover-community/mathlib4`, pinned at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, Lean `v4.36.0`), Apache-2.0 license, and its standard transitive dependencies (`plausible`, `LeanSearchClient`, `importGraph`, `proofwidgets`, `aesop`, `Qq`, `batteries`, `Cli`).

No third-party Lean proof libraries or external repositories are vendored in this repository.

## Statement & Mathematical Attribution

- Canonical problem statement: Erdős Problem #795 (`https://www.erdosproblems.com/795`; `FormalConjectures/ErdosProblems/795.lean` is not yet present upstream).
- Clean-room pure-Mathlib Lean 4 formalization of Rushil Raghavan, *Sharp Bounds for Sets with Distinct Subset Products*, `arXiv:2501.02695v2` (*Acta Math. Hungar.*), covering Example 1.1, Question 1.2, Theorem 1.3, Theorem 1.5, Theorem 1.6 (squarefree bound), and Erdős Problem #795.
