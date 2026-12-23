module

public import JSP000653.Main

/-!
# JSP-000653: Erdős Problem #795 (Sharp Bounds for Sets with Distinct Subset Products)

Root entry point exporting the clean-room pure-Mathlib proof of Erdős Problem #795
(Rushil Raghavan, arXiv:2501.02695v2).
-/

@[expose] public section

namespace JSP000653

/-- Re-export of Erdős Problem #795 (`g(N) = π(N) + π(⌊√N⌋) + o(√N / log N)`). -/
theorem erdos_795_proof :
    (fun N : ℕ => (Erdos795.maxDistinctSubsetProducts N : ℝ) -
      ((Nat.primeCounting N : ℝ) + (Nat.primeCounting (Nat.sqrt N) : ℝ))) =o[Filter.atTop]
    (fun N : ℕ => (N : ℝ) ^ (1 / 2 : ℝ) / Real.log (N : ℝ)) :=
  Erdos795.erdos_795

/-- Re-export of Raghavan Theorem 1.3 (`|g(N) - (π(N) + π(⌊√N⌋))| ≤ C · N^{5/12}`). -/
theorem raghavan_theorem_1_3_proof :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      |(Erdos795.maxDistinctSubsetProducts N : ℝ) -
        ((Nat.primeCounting N : ℝ) + (Nat.primeCounting (Nat.sqrt N) : ℝ))| ≤
        C * (N : ℝ) ^ (5 / 12 : ℝ) :=
  Erdos795.raghavan_theorem_1_3

/-- Re-export of Raghavan Question 1.2 (`g(N) = π(N) + π(⌊√N⌋) + o(π(⌊√N⌋))`). -/
theorem raghavan_question_1_2_proof :
    (fun N : ℕ => (Erdos795.maxDistinctSubsetProducts N : ℝ) -
      ((Nat.primeCounting N : ℝ) + (Nat.primeCounting (Nat.sqrt N) : ℝ))) =o[Filter.atTop]
    (fun N : ℕ => (Nat.primeCounting (Nat.sqrt N) : ℝ)) :=
  Erdos795.raghavan_question_1_2

end JSP000653
