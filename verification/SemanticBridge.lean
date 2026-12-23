module

public import JSP000653

/-!
# Semantic Bridge & Axiom Audit — JSP-000653 (Erdős Problem #795)

Verifies definitional equality of the proof theorems with the canonical
pure-Mathlib statement of Erdős Problem #795 and checks axioms depend strictly
on `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace JSP000653Audit

theorem erdos_795_bridge :
    (fun N : ℕ => (Erdos795.maxDistinctSubsetProducts N : ℝ) -
      ((Nat.primeCounting N : ℝ) + (Nat.primeCounting (Nat.sqrt N) : ℝ))) =o[Filter.atTop]
    (fun N : ℕ => (N : ℝ) ^ (1 / 2 : ℝ) / Real.log (N : ℝ)) :=
  Erdos795.erdos_795

theorem raghavan_theorem_1_3_bridge :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      |(Erdos795.maxDistinctSubsetProducts N : ℝ) -
        ((Nat.primeCounting N : ℝ) + (Nat.primeCounting (Nat.sqrt N) : ℝ))| ≤
        C * (N : ℝ) ^ (5 / 12 : ℝ) :=
  Erdos795.raghavan_theorem_1_3

theorem raghavan_question_1_2_bridge :
    (fun N : ℕ => (Erdos795.maxDistinctSubsetProducts N : ℝ) -
      ((Nat.primeCounting N : ℝ) + (Nat.primeCounting (Nat.sqrt N) : ℝ))) =o[Filter.atTop]
    (fun N : ℕ => (Nat.primeCounting (Nat.sqrt N) : ℝ)) :=
  Erdos795.raghavan_question_1_2

/-- Explicit upper-bound form matching `https://www.erdosproblems.com/795`. -/
theorem erdos_795_upper_bound :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in Filter.atTop,
      (Erdos795.maxDistinctSubsetProducts N : ℝ) ≤
        (Nat.primeCounting N : ℝ) + (Nat.primeCounting (Nat.sqrt N) : ℝ) +
          ε * ((N : ℝ) ^ (1 / 2 : ℝ) / Real.log (N : ℝ)) := by
  intro ε hε
  filter_upwards [Erdos795.erdos_795.def hε, Filter.eventually_ge_atTop (2 : ℕ)] with N hN hN2
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN2)
  have hrp : 0 < (N : ℝ) ^ (1 / 2 : ℝ) := by positivity
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (div_pos hrp hlog).le] at hN
  linarith [(abs_le.mp hN).2]

/-- info: 'Erdos795.erdos_795' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos795.erdos_795

/-- info: 'Erdos795.raghavan_theorem_1_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos795.raghavan_theorem_1_3

/-- info: 'Erdos795.raghavan_question_1_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos795.raghavan_question_1_2

/-- info: 'JSP000653Audit.erdos_795_upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JSP000653Audit.erdos_795_upper_bound

end JSP000653Audit
