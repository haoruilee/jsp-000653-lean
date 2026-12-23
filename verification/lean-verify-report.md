# Pre-Submission `lean-verify` Report — JSP-000653 (Erdős Problem #795)

## Verdict

**Verification passed.**

At immutable proof commit **`2af62b91012a3f9f1822b9d8d11a0c749f475e09`** (`https://github.com/haoruilee/jsp-000653-lean`, PR #1 server-signed merge `dbcff8dadf97d868f84f99f4c103692cd79e0fe6`, identical git tree `aed51823d1ec75d2ce95084b6d41090033cdf8e0`, born-immutable release tag `v1.0.0-proof`), the pure-Mathlib Lean 4 (`v4.36.0`) formalization completely and unconditionally proves **Erdős Problem #795** (`JSP-000653`, Rushil Raghavan, `arXiv:2501.02695v2`, *Acta Math. Hungar.*):

1. **Exact Palomar comparator targets (`Challenge.lean` / `Solution.lean`)**:
   - `Erdos795.erdos_795`: `g(N) = π(N) + π(⌊√N⌋) + o(√N / log N)`
   - `Erdos795.raghavan_theorem_1_3`: `∃ C > 0, ∀ N, |g(N) - (π(N) + π(⌊√N⌋))| ≤ C · N^(5/12)` (Theorem 1.3)
   - `Erdos795.raghavan_question_1_2`: `g(N) = π(N) + π(⌊√N⌋) + o(π(⌊√N⌋))` (Question 1.2)
2. **Pure-Mathlib Semantic Bridge (`verification/SemanticBridge.lean`)**:
   - `JSP000653Audit.erdos_795_upper_bound`: explicit `∀ ε > 0, ∀ᶠ N, g(N) ≤ π(N) + π(⌊√N⌋) + ε · (√N / log N)` form matching `https://www.erdosproblems.com/795`.
3. **Internal Paper Theorems (`JSP000653/Main.lean`)**:
   - `Erdos795.raghavan_theorem_1_5`: `|A| ≤ π(N) + (1/2)π(⌊√N⌋) + (1/2)|Psq A| + C · N^(5/12)` *(Theorem 2.5 in `arXiv:2501.02695v2`; identifier kept as frozen in Commit A)*
   - `Erdos795.raghavan_squarefree`: squarefree upper bound `h(N) ≤ π(N) + (1/2)π(⌊√N⌋) + C · N^(5/12)` *(Theorem 1.5 in `arXiv:2501.02695v2`)*

All targets build cleanly (`lake build JSP000653 Solution Challenge verification.SemanticBridge`, `18,272` jobs; zero errors, zero warnings outside the 3 intended `Challenge.lean` `sorry` warnings), pass `lake env lean --trust=0 -DwarningAsError=true` across all 9 non-Challenge `.lean` files, pass strict `Expr` equality (`Challenge` vs `Solution`, 5/5 `ok=true` across 3 theorem types and both helper definition bodies), pass independent `leanchecker` replay across all 8 non-Challenge leaf modules (exit code `0`), pass `skills/lean-verify/scripts/audit.py` (`exit_code = 0`, `mechanical_status = "standard_axioms_only"`, `inputs_stable = true` across all 6 declarations), and depend strictly on `[propext, Classical.choice, Quot.sound]`.

*(Note: commits on `main` after `dbcff8dadf97d868f84f99f4c103692cd79e0fe6` add only documentation, verification reports, the CI workflow, and Palomar v0.4 metadata schema fixes in `formalization.yaml`; every `.lean` file, `comparator.json`, `lakefile.toml`, `lake-manifest.json`, and `lean-toolchain` remains bit-for-bit identical to immutable Proof Commit A `2af62b91012a3f9f1822b9d8d11a0c749f475e09`.)*

## Explicit Conclusions

1. **Does the proof address the specified original problem?** **Yes.**
   - Catalog entry `JSP-000653` (`problems/catalog-0601-0700.md`) records Erdős Problem #795 (*"How large can a subset of an integer interval be if all subset products are distinct?"*, solved by `[Ra25]`, `arXiv:2501.02695`).
   - `FormalConjectures/ErdosProblems/795.lean` is not yet present upstream; `Challenge.lean` gives the canonical pure-Mathlib statement matching `https://www.erdosproblems.com/795` and `arXiv:2501.02695v2` (with `JSP000653Audit.erdos_795_upper_bound` giving the exact explicit upper-bound form).
2. **Did the specified commit actually pass verification?** **Yes.**
   - Checked exact proof tree: Commit A `2af62b91012a3f9f1822b9d8d11a0c749f475e09` and server-signed PR #1 merge `dbcff8dadf97d868f84f99f4c103692cd79e0fe6` (identical tree `aed51823d1ec75d2ce95084b6d41090033cdf8e0`).
   - `lake build JSP000653 Solution Challenge verification.SemanticBridge` (`18,272` jobs) succeeded with 0 errors and only the 3 intended `Challenge.lean` `sorry` warnings (zero `manifest out of date` warnings).
   - `lake env lean --trust=0 -DwarningAsError=true` exited with code `0` on all 9 non-Challenge `.lean` files.
   - `leanchecker` exited with code `0` on all 8 non-Challenge leaf modules (`Defs` `2.85s`, `Chebyshev` `2.79s`, `SmallPrimes` `2.86s`, `GraphGirth` `3.90s`, `CycleRemoval` `3.08s`, `Main` `2.82s`, `verification.SemanticBridge` `2.69s`, `Solution` `2.68s`).
   - `skills/lean-verify/scripts/audit.py` (`script_sha256: 5db45dddcb4d588bc27e7c7161fbca5cedaa3e73e1c40843d21f5a214323cd07`, `manifest_sha256: 6668ed225b89ead88fad2ef81aacf522d826b0d5657032409207377abbe63aeb`, run against PR #1 merge `dbcff8dadf97d868f84f99f4c103692cd79e0fe6`) passed (`exit_code = 0`, `mechanical_status = "standard_axioms_only"`, `inputs_stable = true`) for all 6 declarations.
   - Independent 3-kernel replay (`con-ron --verified --jobs=8` and `nanoda_bin 0.4.17`) also passed; see [`multi-kernel-report.md`](multi-kernel-report.md).
3. **Does it fully prove the target theorem?** **Yes.**
   - Zero `sorry`, zero `admit`, zero custom `axiom` declarations, and zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` dependencies exist anywhere outside `Challenge.lean`.
4. **Does it meet the Lean completeness requirements for this verification?** **Meets.**

## Target & File Hashes (Commit `2af62b91012a3f9f1822b9d8d11a0c749f475e09`)

- `lean-toolchain` (`leanprover/lean4:v4.36.0`): `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a`
- `lakefile.toml`: `edfb573019aac7da39ccb49075d5807fe2ac1501963922eed4e1606e0f0b576d`
- `lake-manifest.json`: `f0d3ab01b06a32f40e56d73da7d363a05a3dc9f3867a2683b0ae97ee3a5c9be3`
- `JSP000653.lean`: `6f70d322aad69a807fa4af41aa872c99fc9e08bab6ca466f2c28903f1bac594d`
- `JSP000653/Defs.lean`: `e7cb958240c8752a3fb7ec9458c99f35c3524dc6d544aef4b095cea3371030b1`
- `JSP000653/Chebyshev.lean`: `5bf6e1257f557c4a6d37cb8acae441dd302fd4910e056cdb39454a6305b72835`
- `JSP000653/SmallPrimes.lean`: `ce3ca1b62ed096c11cb79ccf80e40ba021b32bd445bd4b9ed720f4ce3d8711e9`
- `JSP000653/GraphGirth.lean`: `a9d915ea9b5c47bf1ec444568413dc7be8cb2a3ee4ffa7ed729b2e73de06d48e`
- `JSP000653/CycleRemoval.lean`: `95a9c8d6f9f0a04f6cdd0a7ea53509c0f1e699c4598870cd451a9bef5215e641`
- `JSP000653/Main.lean`: `d871c98c0cb8b2e537252c187b37d6deb5f29499c96b9c0b4a9bd4497235259d`
- `verification/SemanticBridge.lean`: `aa4289c2f341b69175c8cc01bc2878e4bc517fe3b3adcc4cd662f1f7e0fc1f63`
- `Challenge.lean`: `507104becd4f9bb1032efaa73f968f3b70bb95afdbc30dcf75353b6e1b05627d`
- `Solution.lean`: `31d8b0373ea0f97a58d0b9c09eeb276c79031536a1b1b59d806d442e5b62f3dc`
- `comparator.json`: `964fdfca74d7281b29de76a372043ea5082f10cd9b8d0476bac382deeee52eaa`
- `THIRD_PARTY.md`: `454c6eae716edc79a2eb725783ae87d6c5890817294e0910cb04a95daa02103f`
- `formalization.yaml` *(at Commit A; updated in post-Commit-A `main` for Palomar v0.4 schema)*: `363c4a151c74667ea1794a72f4057a28c224aa9bea9e35eb53bb5e806310f5d9`

| Target Declaration | Role | Status | Transitive Axioms |
| --- | --- | --- | --- |
| `Erdos795.erdos_795` | `theorem` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `Erdos795.raghavan_theorem_1_3` | `theorem` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `Erdos795.raghavan_question_1_2` | `theorem` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000653Audit.erdos_795_upper_bound` | `bridge` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `Erdos795.raghavan_theorem_1_5` *(Theorem 2.5 in v2)* | `theorem` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `Erdos795.raghavan_squarefree` *(Theorem 1.5 in v2)* | `theorem` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
