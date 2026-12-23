module

public import Mathlib

/-!
# Challenge Statement — JSP-000653 (Erdős Problem #795)

Canonical pure-Mathlib statement of Erdős Problem #795
(`https://www.erdosproblems.com/795`; `FormalConjectures/ErdosProblems/795.lean`
is not yet present upstream) and Rushil Raghavan's Theorem 1.3 / Question 1.2
(`arXiv:2501.02695v2`).
-/

@[expose] public section

namespace Erdos795

/-- A finite set of natural numbers has distinct subset products if distinct
subsets have distinct products. -/
def HasDistinctSubsetProducts (A : Finset ℕ) : Prop :=
  Set.InjOn (fun S : Finset ℕ => S.prod id) (A.powerset : Set (Finset ℕ))

/-- Maximum cardinality `g(N)` of a subset `A ⊆ {1, ..., N}` with distinct
subset products. -/
noncomputable def maxDistinctSubsetProducts (N : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ A ⊆ Finset.Icc 1 N, HasDistinctSubsetProducts A ∧ A.card = k}

/-- Erdős Problem #795: `g(N) = π(N) + π(⌊√N⌋) + o(√N / log N)`. -/
theorem erdos_795 :
    (fun N : ℕ => (maxDistinctSubsetProducts N : ℝ) -
      ((Nat.primeCounting N : ℝ) + (Nat.primeCounting (Nat.sqrt N) : ℝ))) =o[Filter.atTop]
    (fun N : ℕ => (N : ℝ) ^ (1 / 2 : ℝ) / Real.log (N : ℝ)) := by
  sorry

/-- Raghavan Theorem 1.3 (arXiv:2501.02695v2):
`|g(N) - (π(N) + π(⌊√N⌋))| ≤ C · N^{5/12}` for all `N : ℕ`. -/
theorem raghavan_theorem_1_3 :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      |(maxDistinctSubsetProducts N : ℝ) -
        ((Nat.primeCounting N : ℝ) + (Nat.primeCounting (Nat.sqrt N) : ℝ))| ≤
        C * (N : ℝ) ^ (5 / 12 : ℝ) := by
  sorry

/-- Raghavan Question 1.2 (arXiv:2501.02695v2):
`g(N) = π(N) + π(⌊√N⌋) + o(π(⌊√N⌋))`. -/
theorem raghavan_question_1_2 :
    (fun N : ℕ => (maxDistinctSubsetProducts N : ℝ) -
      ((Nat.primeCounting N : ℝ) + (Nat.primeCounting (Nat.sqrt N) : ℝ))) =o[Filter.atTop]
    (fun N : ℕ => (Nat.primeCounting (Nat.sqrt N) : ℝ)) := by
  sorry

end Erdos795
