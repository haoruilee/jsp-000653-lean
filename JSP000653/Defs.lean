module

public import Mathlib

/-!
# Definitions and Lower Bound for Erdős Problem #795 (JSP-000653)

Defines `HasDistinctSubsetProducts` and `maxDistinctSubsetProducts`, and proves
Example 1.1 of Raghavan (arXiv:2501.02695v2):
`π(N) + π(⌊√N⌋) ≤ maxDistinctSubsetProducts N`.
-/

@[expose] public section

open scoped BigOperators

namespace Erdos795

/-- A finite set of natural numbers has distinct subset products if distinct
subsets have distinct products. -/
def HasDistinctSubsetProducts (A : Finset ℕ) : Prop :=
  Set.InjOn (fun S : Finset ℕ => S.prod id) (A.powerset : Set (Finset ℕ))

/-- Maximum cardinality `g(N)` of a subset `A ⊆ {1, ..., N}` with distinct
subset products. -/
noncomputable def maxDistinctSubsetProducts (N : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ A ⊆ Finset.Icc 1 N, HasDistinctSubsetProducts A ∧ A.card = k}

lemma hasDistinctSubsetProducts_empty : HasDistinctSubsetProducts ∅ := by
  intro S hS T hT _
  simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff] at hS hT
  have h1 : S = ∅ := Finset.subset_empty.mp hS
  have h2 : T = ∅ := Finset.subset_empty.mp hT
  rw [h1, h2]

lemma maxDistinctSubsetProducts_bddAbove (N : ℕ) :
    BddAbove {k : ℕ | ∃ A ⊆ Finset.Icc 1 N, HasDistinctSubsetProducts A ∧ A.card = k} := by
  refine ⟨N, ?_⟩
  rintro k ⟨A, hA, _, rfl⟩
  calc A.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hA
    _ = N := by simp

lemma maxDistinctSubsetProducts_nonempty (N : ℕ) :
    {k : ℕ | ∃ A ⊆ Finset.Icc 1 N, HasDistinctSubsetProducts A ∧ A.card = k}.Nonempty :=
  ⟨0, ∅, Finset.empty_subset _, hasDistinctSubsetProducts_empty, Finset.card_empty⟩

lemma card_le_maxDistinctSubsetProducts {N : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (hd : HasDistinctSubsetProducts A) :
    A.card ≤ maxDistinctSubsetProducts N :=
  le_csSup (maxDistinctSubsetProducts_bddAbove N) ⟨A, hA, hd, rfl⟩

lemma maxDistinctSubsetProducts_le {N m : ℕ}
    (h : ∀ A ⊆ Finset.Icc 1 N, HasDistinctSubsetProducts A → A.card ≤ m) :
    maxDistinctSubsetProducts N ≤ m :=
  csSup_le (maxDistinctSubsetProducts_nonempty N) (by rintro k ⟨A, hA, hd, rfl⟩; exact h A hA hd)

lemma exists_maxDistinctSubsetProducts (N : ℕ) :
    ∃ A ⊆ Finset.Icc 1 N, HasDistinctSubsetProducts A ∧ A.card = maxDistinctSubsetProducts N :=
  Nat.sSup_mem (maxDistinctSubsetProducts_nonempty N) (maxDistinctSubsetProducts_bddAbove N)

lemma hasDistinctSubsetProducts_subset {A B : Finset ℕ}
    (hBA : B ⊆ A) (hA : HasDistinctSubsetProducts A) :
    HasDistinctSubsetProducts B := by
  intro S hS T hT heq
  simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff] at hS hT
  exact hA (Finset.mem_powerset.mpr (hS.trans hBA)) (Finset.mem_powerset.mpr (hT.trans hBA)) heq

lemma primesLE_eq_filter_Icc (n : ℕ) :
    Nat.primesBelow (n + 1) = (Finset.Icc 1 n).filter Nat.Prime := by
  ext p
  simp only [Nat.mem_primesBelow, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hlt, hp⟩; exact ⟨⟨hp.one_le, Nat.lt_succ_iff.mp hlt⟩, hp⟩
  · rintro ⟨⟨_, hle⟩, hp⟩; exact ⟨Nat.lt_succ_iff.mpr hle, hp⟩

lemma card_filter_prime_Icc (n : ℕ) :
    ((Finset.Icc 1 n).filter Nat.Prime).card = Nat.primeCounting n := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, hle⟩, hp⟩; exact ⟨Nat.lt_succ_iff.mpr hle, hp⟩
  · rintro ⟨hlt, hp⟩; exact ⟨⟨hp.one_le, Nat.lt_succ_iff.mp hlt⟩, hp⟩

lemma factorization_prod_id {S : Finset ℕ} {p : ℕ}
    (h0 : ∀ a ∈ S, a ≠ 0) :
    (S.prod id).factorization p = ∑ a ∈ S, a.factorization p := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have ha0 : a ≠ 0 := h0 a (Finset.mem_cons_self a s)
    have hs0 : s.prod id ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun b hb =>
      h0 b (Finset.mem_cons_of_mem hb))
    rw [Finset.prod_cons, Finset.sum_cons]
    change (a * s.prod id).factorization p = a.factorization p + ∑ x ∈ s, x.factorization p
    rw [Nat.factorization_mul ha0 hs0, Finsupp.add_apply]
    exact congrArg (a.factorization p + ·) (ih (fun b hb => h0 b (Finset.mem_cons_of_mem hb)))

/-- Example 1.1 of Raghavan (arXiv:2501.02695v2):
the set of all primes `p ≤ N` together with all prime squares `p^2 ≤ N` has
distinct subset products, giving `π(N) + π(⌊√N⌋) ≤ g(N)`. -/
theorem example_1_1_lower_bound (N : ℕ) :
    Nat.primeCounting N + Nat.primeCounting (Nat.sqrt N) ≤ maxDistinctSubsetProducts N := by
  let P₁ : Finset ℕ := (Finset.Icc 1 N).filter Nat.Prime
  let P₂ : Finset ℕ := ((Finset.Icc 1 (Nat.sqrt N)).filter Nat.Prime).image (fun p => p ^ 2)
  have hdisj : Disjoint P₁ P₂ := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have hxp : x.Prime := (Finset.mem_filter.mp hx₁).2
    rcases Finset.mem_image.mp hx₂ with ⟨q, hq, rfl⟩
    have hqp : q.Prime := (Finset.mem_filter.mp hq).2
    exact Nat.Prime.not_prime_pow (by norm_num : 2 ≤ 2) hxp
  have hsub : P₁ ∪ P₂ ⊆ Finset.Icc 1 N := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx₁ | hx₂
    · exact (Finset.mem_filter.mp hx₁).1
    · rcases Finset.mem_image.mp hx₂ with ⟨q, hq, rfl⟩
      have ⟨hqI, hqp⟩ := Finset.mem_filter.mp hq
      have hqle : q ≤ Nat.sqrt N := (Finset.mem_Icc.mp hqI).2
      refine Finset.mem_Icc.mpr ⟨by nlinarith [hqp.one_le], ?_⟩
      simpa [sq] using Nat.le_sqrt.mp hqle
  have hcard : (P₁ ∪ P₂).card = Nat.primeCounting N + Nat.primeCounting (Nat.sqrt N) := by
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injOn (fun a _ b _ hab => by nlinarith),
      card_filter_prime_Icc, card_filter_prime_Icc]
  have hne0 : ∀ a ∈ P₁ ∪ P₂, a ≠ 0 := fun a ha =>
    Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp (hsub ha)).1
  have hdist : HasDistinctSubsetProducts (P₁ ∪ P₂) := by
    intro B hB C hC heq
    have hBsub : B ⊆ P₁ ∪ P₂ := Finset.mem_powerset.mp hB
    have hCsub : C ⊆ P₁ ∪ P₂ := Finset.mem_powerset.mp hC
    have hval_eq : ∀ p : ℕ,
        ∑ a ∈ B, a.factorization p = ∑ a ∈ C, a.factorization p := by
      intro p
      have h := factorization_prod_id (p := p) (fun a ha => hne0 a (hBsub ha))
      have h' := factorization_prod_id (p := p) (fun a ha => hne0 a (hCsub ha))
      dsimp only at heq
      rw [← h, ← h', heq]
    have hval_elem : ∀ p : ℕ, p.Prime → ∀ a ∈ P₁ ∪ P₂,
        a.factorization p = (if a = p then 1 else 0) + (if a = p ^ 2 then 2 else 0) := by
      intro p hp a ha
      rcases Finset.mem_union.mp ha with ha₁ | ha₂
      · have hap : a.Prime := (Finset.mem_filter.mp ha₁).2
        have hne_sq : a ≠ p ^ 2 := fun h => by
          rw [h] at hap; exact Nat.Prime.not_prime_pow (by norm_num : 2 ≤ 2) hap
        rw [ite_eq_right hne_sq, add_zero]
        by_cases h : a = p
        · subst h; simp [hp.factorization_self]
        · rw [ite_eq_right h]
          exact Nat.factorization_eq_zero_of_not_dvd (fun hd =>
            h ((Nat.prime_dvd_prime_iff_eq hp hap).mp hd).symm)
      · rcases Finset.mem_image.mp ha₂ with ⟨q, hq, rfl⟩
        have hqp : q.Prime := (Finset.mem_filter.mp hq).2
        have hne_p : q ^ 2 ≠ p := fun h => by
          rw [← h] at hp; exact Nat.Prime.not_prime_pow (by norm_num : 2 ≤ 2) hp
        rw [ite_eq_right hne_p, zero_add]
        by_cases h : q ^ 2 = p ^ 2
        · have hqp' : q = p := by nlinarith
          subst hqp'
          rw [ite_eq_left rfl, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
            hp.factorization_self, mul_one]
        · rw [ite_eq_right h]
          have hne : q ≠ p := fun he => h (by rw [he])
          refine Nat.factorization_eq_zero_of_not_dvd (fun hd => ?_)
          exact hne ((Nat.prime_dvd_prime_iff_eq hp hqp).mp (hp.dvd_of_dvd_pow hd)).symm
    have hsum_val : ∀ p : ℕ, p.Prime → ∀ S ⊆ P₁ ∪ P₂,
        ∑ a ∈ S, a.factorization p =
          (if p ∈ S then 1 else 0) + 2 * (if p ^ 2 ∈ S then 1 else 0) := by
      intro p hp S hS
      calc ∑ a ∈ S, a.factorization p
          = ∑ a ∈ S, ((if a = p then 1 else 0) + (if a = p ^ 2 then 2 else 0)) :=
            Finset.sum_congr rfl (fun a ha => hval_elem p hp a (hS ha))
        _ = (∑ a ∈ S, if a = p then 1 else 0) + (∑ a ∈ S, if a = p ^ 2 then 2 else 0) :=
            Finset.sum_add_distrib
        _ = (if p ∈ S then 1 else 0) + 2 * (if p ^ 2 ∈ S then 1 else 0) := by
            simp [Finset.sum_ite_eq']
    ext x
    constructor <;> intro hx
    · have hxu : x ∈ P₁ ∪ P₂ := (if h : x ∈ B then hBsub h else absurd hx h)
      rcases Finset.mem_union.mp hxu with hx₁ | hx₂
      · have hxp : x.Prime := (Finset.mem_filter.mp hx₁).2
        have hv := hval_eq x
        rw [hsum_val x hxp B hBsub, hsum_val x hxp C hCsub] at hv
        by_contra hxc
        simp only [ite_eq_left hx, ite_eq_right hxc] at hv
        split_ifs at hv <;> omega
      · rcases Finset.mem_image.mp hx₂ with ⟨p, hp, rfl⟩
        have hpp : p.Prime := (Finset.mem_filter.mp hp).2
        have hv := hval_eq p
        rw [hsum_val p hpp B hBsub, hsum_val p hpp C hCsub] at hv
        by_contra hxc
        simp only [ite_eq_left hx, ite_eq_right hxc] at hv
        split_ifs at hv <;> omega
    · have hxu : x ∈ P₁ ∪ P₂ := hCsub hx
      rcases Finset.mem_union.mp hxu with hx₁ | hx₂
      · have hxp : x.Prime := (Finset.mem_filter.mp hx₁).2
        have hv := hval_eq x
        rw [hsum_val x hxp B hBsub, hsum_val x hxp C hCsub] at hv
        by_contra hxb
        simp only [ite_eq_right hxb, ite_eq_left hx] at hv
        split_ifs at hv <;> omega
      · rcases Finset.mem_image.mp hx₂ with ⟨p, hp, rfl⟩
        have hpp : p.Prime := (Finset.mem_filter.mp hp).2
        have hv := hval_eq p
        rw [hsum_val p hpp B hBsub, hsum_val p hpp C hCsub] at hv
        by_contra hxb
        simp only [ite_eq_right hxb, ite_eq_left hx] at hv
        split_ifs at hv <;> omega
  rw [← hcard]
  exact card_le_maxDistinctSubsetProducts hsub hdist

end Erdos795
