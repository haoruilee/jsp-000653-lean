# JSP-000653 — Formal Proof of Erdős Problem #795 (Distinct Subset Products)

A complete, clean-room, zero-`sorry` Lean 4 formalization of **Erdős Problem #795** (`JSP-000653`, Rushil Raghavan `arXiv:2501.02695v2`, *Acta Math. Hungar.*):

> Let $g(N)$ be the maximum cardinality of a subset $A \subseteq \{1, \dots, N\}$ whose subset products $\prod_{a \in S} a$ ($S \subseteq A$) are all distinct. Is $g(N) \le \pi(N) + \pi(\lfloor\sqrt{N}\rfloor) + o(\sqrt{N}/\log N)$?

The answer is **yes**. In fact, Raghavan proved the stronger sharp bound $|g(N) - (\pi(N) + \pi(\lfloor\sqrt{N}\rfloor))| \le C \cdot N^{5/12}$, which implies both Erdős Problem #795 and the stronger asymptotic $g(N) = \pi(N) + \pi(\lfloor\sqrt{N}\rfloor) + o(\pi(\lfloor\sqrt{N}\rfloor))$ (Question 1.2). This formalization proves all three unconditionally using **pure Mathlib4** (`leanprover/lean4:v4.36.0`, `mathlib@fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, zero vendored third-party proof libraries, zero `native_decide`).

## Main Theorems

In [`Challenge.lean`](Challenge.lean), [`Solution.lean`](Solution.lean), [`verification/SemanticBridge.lean`](verification/SemanticBridge.lean), and [`JSP000653/Main.lean`](JSP000653/Main.lean) (since `FormalConjectures/ErdosProblems/795.lean` is not yet present upstream, `Challenge.lean` gives the canonical pure-Mathlib statement matching `https://www.erdosproblems.com/795` and `arXiv:2501.02695v2`):

- `Erdos795.erdos_795`: `(fun N => g(N) - (π(N) + π(⌊√N⌋))) =o[atTop] (fun N => √N / log N)`
- `Erdos795.raghavan_theorem_1_3`: `∃ C > 0, ∀ N, |g(N) - (π(N) + π(⌊√N⌋))| ≤ C · N^(5/12)` (Theorem 1.3)
- `Erdos795.raghavan_question_1_2`: `(fun N => g(N) - (π(N) + π(⌊√N⌋))) =o[atTop] (fun N => π(⌊√N⌋))` (Question 1.2)
- `JSP000653Audit.erdos_795_upper_bound`: explicit `∀ ε > 0, ∀ᶠ N, g(N) ≤ π(N) + π(⌊√N⌋) + ε · (√N / log N)` form matching `erdosproblems.com/795`
- Internal corollaries proved in `JSP000653/Main.lean`:
  - `Erdos795.raghavan_theorem_1_5`: `|A| ≤ π(N) + (1/2)π(⌊√N⌋) + (1/2)|Psq A| + C · N^(5/12)` *(Theorem 2.5 in `arXiv:2501.02695v2`; identifier kept as locked in Commit A)*
  - `Erdos795.raghavan_squarefree`: squarefree upper bound `h(N) ≤ π(N) + (1/2)π(⌊√N⌋) + C · N^(5/12)` *(Theorem 1.5 in `arXiv:2501.02695v2`; Theorem 1.6 is the squarefree lower bound, not formalized here)*

## Proof Architecture

| Module | Lines | Role |
|---|---:|---|
| `JSP000653/Defs.lean` | 213 | `HasDistinctSubsetProducts`, `maxDistinctSubsetProducts`, factorization identity, and `example_1_1_lower_bound` (Example 1.1: `g(N) ≥ π(N) + π(⌊√N⌋)`). |
| `JSP000653/Chebyshev.lean` | 343 | Pure-Mathlib Chebyshev bounds on `π(n)` (`≤ 5n / log n` and `≥ log 2 · n / log n`), small-prime log bound (`≤ 65 · N^{1/3}`), `natCbrt`, `natRoot12`, and `o(·)` comparisons. |
| `JSP000653/SmallPrimes.lean` | 724 | Integer `p³ ≤ N` / `p² ≤ N` prime partition (`Psmall`, `Pmed`, `Plarge`), small-prime product-set bound (Prop. 2.1), injective nonzero subset extraction (Prop. 2.2 / Cor. 2.3), and valuation classification. |
| `JSP000653/GraphGirth.lean` | 1,398 | Vertex-disjointness of short odd cycles (Prop. 3.3) and BFS tree-doubling girth-density lemma (Lemma 4.1, with corrected `|E| ≥ (1+c)|V|` direction). |
| `JSP000653/CycleRemoval.lean` | 1,434 | Prime factorization graph `G(A')`, cardinality decomposition, valuation pairings for even circuits and `Psq`-incident odd cycles (Cor. 3.2, Lemmas 3.4 & 3.5), and Lemma 4.2 bounding degree-`≥ 2` large primes (selecting exactly two neighbors per `q ∈ Q`). |
| `JSP000653/Main.lean` | 504 | Threshold assembly proving `raghavan_theorem_1_5` (Theorem 2.5), `raghavan_squarefree` (Theorem 1.5), `raghavan_theorem_1_3` (Theorem 1.3), `erdos_795`, and `raghavan_question_1_2` (Question 1.2). |
| `JSP000653.lean` | 38 | Umbrella module re-exporting the three main theorems. |
| `verification/SemanticBridge.lean` | 65 | Semantic bridge, explicit upper-bound form `erdos_795_upper_bound`, and `#guard_msgs in #print axioms`. |
| `Challenge.lean` / `Solution.lean` | 52 / 10 | Palomar comparator pair (`comparator.json`, `enable_nanoda: true`) targeting `erdos_795`, `raghavan_theorem_1_3`, and `raghavan_question_1_2`. |

## Build & Verification

- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Dependencies**: pure 9-package `mathlib4` pinned to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Immutable Proof Commit A**: `2af62b91012a3f9f1822b9d8d11a0c749f475e09` (PR #1 server-signed merge `dbcff8dadf97d868f84f99f4c103692cd79e0fe6`, born-immutable release [`v1.0.0-proof`](https://github.com/haoruilee/jsp-000653-lean/releases/tag/v1.0.0-proof))
- **Reports**: [`verification/lean-verify-report.md`](verification/lean-verify-report.md) and [`verification/multi-kernel-report.md`](verification/multi-kernel-report.md)

```bash
lake build JSP000653 Solution Challenge verification.SemanticBridge
lake env lean --trust=0 -DwarningAsError=true JSP000653.lean Solution.lean verification/SemanticBridge.lean
```

*(Note: post-Commit-A updates on `main` add only documentation, verification reports, the CI workflow, and Palomar v0.4 metadata updates in `formalization.yaml`; every `.lean` file, `comparator.json`, `lakefile.toml`, `lake-manifest.json`, and `lean-toolchain` remains bit-for-bit identical to immutable Proof Commit A `2af62b91012a3f9f1822b9d8d11a0c749f475e09`.)*

All 6 target and auxiliary declarations depend strictly on `[propext, Classical.choice, Quot.sound]` and passed `leanchecker` (8/8 leaf modules), `audit.py` (`standard_axioms_only`), `con-ron --verified --jobs=8` (`30,855` declarations, `7.82s`), and `nanoda_bin 0.4.17` (`32,429` declarations with no typechecker errors, `9.74s`).

## Attribution

- **Mathematical proof**: Rushil Raghavan, *Sharp Bounds for Sets with Distinct Subset Products*, `arXiv:2501.02695v2` (*Acta Math. Hungar.*, `https://arxiv.org/abs/2501.02695`).
- **Problem origin**: Erdős Problem #795 (`https://www.erdosproblems.com/795`; `JSP-000653`).
- **Lean 4 formalization**: `@haoruilee` (clean-room pure-Mathlib formalization; no code read or copied from any existing Lean formalization).
- **License**: Apache-2.0 (see [`LICENSE`](LICENSE) and [`THIRD_PARTY.md`](THIRD_PARTY.md)).
