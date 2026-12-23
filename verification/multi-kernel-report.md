# Independent 3-Kernel Verification Report — JSP-000653 (Exact Commit `2af62b91012a`)

This report records independent multi-kernel verification of **exact, unmodified Proof Commit A** (`2af62b91012a3f9f1822b9d8d11a0c749f475e09`, identical tree `aed51823d1ec75d2ce95084b6d41090033cdf8e0` to server-signed PR #1 merge `dbcff8dadf97d868f84f99f4c103692cd79e0fe6`, born-immutable release `v1.0.0-proof`, Lean `v4.36.0`, `JSP-000653` / Erdős Problem #795 / Raghavan `arXiv:2501.02695v2`).

- **Proof Commit A**: `2af62b91012a3f9f1822b9d8d11a0c749f475e09`
- **Exporter**: `leanexport` (`lean4export` `3.1.0`) built on `leanprover/lean4:v4.36.0`
- **Export format**: `3.1.0` NDJSON (`Solution verification.SemanticBridge -- Erdos795.erdos_795 Erdos795.raghavan_theorem_1_3 Erdos795.raghavan_question_1_2 Erdos795.raghavan_theorem_1_5 Erdos795.raghavan_squarefree JSP000653Audit.erdos_795_upper_bound`, **6/6** target declarations present)
- **Export artifact**: `193,548,764` bytes (`3,599,168` lines), deterministic SHA-256 `2fb24793018a0ad0336a13addcc5388163a8bb65c8facbeb8ec4cb99180051d5` (verified identical across two exports: `6.69s` / `6,875,872 KB` RSS and `6.65s` / `6,876,324 KB` RSS; temporary NDJSON deleted after verification)
- **All axioms in export**: `['Classical.choice', 'Quot.sound', 'propext']` (exactly 3 axiom declarations)
- **Kernel 1 (`Lean v4.36.0` + `leanchecker`)**: **PASS** — `lake env lean --trust=0 -DwarningAsError=true` exit `0` (`0` warnings) on all **9/9** non-Challenge `.lean` files; per-leaf `leanchecker` exit `0` on all **8/8** non-Challenge leaf modules:
  - `JSP000653.Defs`: `2.85s`, `6,437,820 KB` RSS
  - `JSP000653.Chebyshev`: `2.79s`, `6,440,472 KB` RSS
  - `JSP000653.SmallPrimes`: `2.86s`, `6,441,792 KB` RSS
  - `JSP000653.GraphGirth`: `3.90s`, `6,461,244 KB` RSS
  - `JSP000653.CycleRemoval`: `3.08s`, `6,451,688 KB` RSS
  - `JSP000653.Main`: `2.82s`, `6,463,728 KB` RSS
  - `verification.SemanticBridge`: `2.69s`, `6,439,224 KB` RSS
  - `Solution`: `2.68s`, `6,438,820 KB` RSS
- **Kernel 2 (`con-ron --verified --jobs=8`)**: **PASS** — exit `0`, **`7.82s`**, peak RSS **`811,244 KB`** (~792 MiB), **`con-ron: accepted 30855 declarations (--verified)`**.
- **Kernel 3 (`nanoda_bin 0.4.17`)**: **PASS** — exit `0`, **`9.74s`**, peak RSS **`214,840 KB`** (~210 MiB) (`nat_extension: true`, `string_extension: true`, `unpermitted_axiom_hard_error: true`, `permitted_axioms: ["propext", "Classical.choice", "Quot.sound"]`, `print_success_message: true`; **`Checked 32429 declarations with no typechecker errors, 1 pretty printer errors: ["Unable to print axioms"]`**).

## Verified Declarations (6/6 Present in Export)

1. `Erdos795.erdos_795`
2. `Erdos795.raghavan_theorem_1_3`
3. `Erdos795.raghavan_question_1_2`
4. `Erdos795.raghavan_theorem_1_5` *(Theorem 2.5 in `arXiv:2501.02695v2`)*
5. `Erdos795.raghavan_squarefree` *(Theorem 1.5 in `arXiv:2501.02695v2`)*
6. `JSP000653Audit.erdos_795_upper_bound`

## Raw External Kernel Outputs

```text
con-ron: 1 inductive blocks modelled in-process: Lean.Syntax (30 generated records, checked by the fold as declarations and not counted as records of the file)
con-ron: accepted 30855 declarations (--verified)
con_ron_time=7.82s rss=811244KB
```

```text
Checked 32429 declarations with no typechecker errors, 1 pretty printer errors: [
    "Unable to print axioms",
]
nanoda_time=9.74s rss=214840KB
(exit code 0)
```
