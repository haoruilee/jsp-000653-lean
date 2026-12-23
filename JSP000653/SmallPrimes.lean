module

public import JSP000653.Defs
public import JSP000653.Chebyshev

/-!
# Small, Medium, and Large Primes & Valuation Bounds (Section 2)

Implements the prime partition `Psmall`, `Pmed`, `Plarge` using exact integer
cube/square inequalities and `Nat.factorization`, proves Proposition 2.1
(`Vsmall` range bound), Proposition 2.2, and Corollary 2.3 (removing
`O(N^{1/3})` elements so `VmedLarge` is injective and nonzero).
-/

@[expose] public section

open scoped BigOperators

namespace Erdos795

/-- Small primes: `p ≤ N^{1/3}` (exact integer condition `p^3 ≤ N`). -/
def Psmall (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun p => p.Prime ∧ p ^ 3 ≤ N)

/-- Medium primes: `N^{1/3} < p ≤ N^{1/2}` (`N < p^3 ∧ p^2 ≤ N`). -/
def Pmed (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun p => p.Prime ∧ N < p ^ 3 ∧ p ^ 2 ≤ N)

/-- Large primes: `N^{1/2} < p ≤ N` (`N < p^2 ∧ p ≤ N`). -/
def Plarge (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun p => p.Prime ∧ N < p ^ 2)

/-- Combined medium and large primes: `N^{1/3} < p ≤ N`. -/
def PmedLarge (N : ℕ) : Finset ℕ := Pmed N ∪ Plarge N

lemma Psmall_eq_filter_natCbrt (N : ℕ) :
    Psmall N = (Finset.Icc 1 (natCbrt N)).filter Nat.Prime := by
  ext p
  simp only [Psmall, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, _⟩, hp, h3⟩
    refine ⟨⟨h1, ?_⟩, hp⟩
    have hbdd : BddAbove {m : ℕ | m ^ 3 ≤ N} :=
      ⟨N, fun m hm => by
        by_contra hlt; push Not at hlt
        have : m ≤ m ^ 3 := Nat.le_self_pow (by norm_num : 3 ≠ 0) m
        exact absurd (this.trans hm) (not_le_of_gt hlt)⟩
    exact le_csSup hbdd h3
  · rintro ⟨⟨h1, hle⟩, hp⟩
    have h3 : p ^ 3 ≤ N := (Nat.pow_le_pow_left hle 3).trans (natCbrt_pow_three_le N)
    refine ⟨⟨h1, ?_⟩, hp, h3⟩
    have : p ≤ p ^ 3 := Nat.le_self_pow (by norm_num : 3 ≠ 0) p
    omega

lemma card_Psmall (N : ℕ) : (Psmall N).card = Nat.primeCounting (natCbrt N) := by
  rw [Psmall_eq_filter_natCbrt, card_filter_prime_Icc]

lemma Pmed_disjoint_Plarge (N : ℕ) : Disjoint (Pmed N) (Plarge N) := by
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  have h1 := (Finset.mem_filter.mp hp₁).2.2.2
  have h2 := (Finset.mem_filter.mp hp₂).2.2
  omega

lemma Psmall_disjoint_PmedLarge (N : ℕ) : Disjoint (Psmall N) (PmedLarge N) := by
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  have h1 := (Finset.mem_filter.mp hp₁).2.2
  rcases Finset.mem_union.mp hp₂ with hm | hl
  · have h2 := (Finset.mem_filter.mp hm).2.2.1; omega
  · have ⟨_, hpp, h2⟩ := Finset.mem_filter.mp hl
    have : p ^ 2 ≤ p ^ 3 := by nlinarith [hpp.two_le]
    omega

lemma Psmall_union_PmedLarge (N : ℕ) :
    Psmall N ∪ PmedLarge N = (Finset.Icc 1 N).filter Nat.Prime := by
  ext p
  simp only [PmedLarge, Psmall, Pmed, Plarge, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (⟨hI, hp, _⟩ | ⟨hI, hp, _⟩ | ⟨hI, hp, _⟩) <;> exact ⟨hI, hp⟩
  · rintro ⟨hI, hp⟩
    by_cases h3 : p ^ 3 ≤ N
    · left; exact ⟨hI, hp, h3⟩
    · by_cases h2 : p ^ 2 ≤ N
      · right; left; exact ⟨hI, hp, by omega, h2⟩
      · right; right; exact ⟨hI, hp, by omega⟩

lemma card_PmedLarge (N : ℕ) :
    (Psmall N).card + (PmedLarge N).card = Nat.primeCounting N := by
  rw [← Finset.card_union_of_disjoint (Psmall_disjoint_PmedLarge N),
    Psmall_union_PmedLarge, card_filter_prime_Icc]

lemma card_Pmed_le_primeCounting_sqrt (N : ℕ) :
    (Pmed N).card ≤ Nat.primeCounting (Nat.sqrt N) := by
  rw [← card_filter_prime_Icc]
  refine Finset.card_le_card (fun p hp => ?_)
  have ⟨hI, hpp, _, h2⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, Nat.le_sqrt.mpr (by simpa [sq] using h2)⟩, hpp⟩

lemma card_Pmed_add_Plarge (N : ℕ) :
    (Pmed N).card + (Plarge N).card ≤ Nat.primeCounting N := by
  rw [← Finset.card_union_of_disjoint (Pmed_disjoint_Plarge N)]
  have := card_PmedLarge N
  change (PmedLarge N).card ≤ _
  omega

lemma prime_of_mem_PmedLarge {N p : ℕ} (hp : p ∈ PmedLarge N) : p.Prime := by
  rcases Finset.mem_union.mp hp with h | h <;> exact (Finset.mem_filter.mp h).2.1

/-- Valuation vector on small primes. -/
def Vsmall (N n : ℕ) : Psmall N → ℕ :=
  fun p => n.factorization p.1

/-- Valuation vector on medium and large primes. -/
def VmedLarge (N n : ℕ) : PmedLarge N → ℕ :=
  fun p => n.factorization p.1

lemma Vsmall_eq_and_VmedLarge_eq_imp_eq {N x y : ℕ}
    (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hxp : ∀ p, p.Prime → p ∣ x → p ≤ N)
    (hyp : ∀ p, p.Prime → p ∣ y → p ≤ N)
    (hs : Vsmall N x = Vsmall N y)
    (hml : VmedLarge N x = VmedLarge N y) :
    x = y := by
  refine Nat.eq_of_factorization_eq hx0 hy0 (fun p => ?_)
  by_cases hp : p.Prime
  · by_cases hle : p ≤ N
    · have hmem : p ∈ Psmall N ∪ PmedLarge N := by
        rw [Psmall_union_PmedLarge]
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_le, hle⟩, hp⟩
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact congr_fun hs ⟨p, h1⟩
      · exact congr_fun hml ⟨p, h2⟩
    · have hdx : ¬ p ∣ x := fun hd => hle (hxp p hp hd)
      have hdy : ¬ p ∣ y := fun hd => hle (hyp p hp hd)
      rw [Nat.factorization_eq_zero_of_not_dvd hdx, Nat.factorization_eq_zero_of_not_dvd hdy]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

lemma factorization_le_log2 {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    a.factorization p ≤ Nat.log 2 a := by
  have hpow : p ^ a.factorization p ∣ a := Nat.ordProj_dvd a p
  have hle1 : 2 ^ a.factorization p ≤ p ^ a.factorization p :=
    Nat.pow_le_pow_left hp.two_le _
  have hle2 : p ^ a.factorization p ≤ a := Nat.le_of_dvd ha hpow
  exact Nat.le_log_of_pow_le (by norm_num) (hle1.trans hle2)

lemma Vsmall_prod_bound {N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N) (p : Psmall N) :
    Vsmall N (S.prod id) p < N * Nat.log 2 N + 1 := by
  have hp : p.1.Prime := (Finset.mem_filter.mp p.2).2.1
  have hne0 : ∀ a ∈ S, a ≠ 0 := fun a ha =>
    Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp (hS ha)).1
  change (S.prod id).factorization p.1 < _
  rw [factorization_prod_id hne0]
  have hle : ∑ a ∈ S, a.factorization p.1 ≤ S.card * Nat.log 2 N := by
    calc ∑ a ∈ S, a.factorization p.1
        ≤ ∑ _a ∈ S, Nat.log 2 N := Finset.sum_le_sum (fun a ha => by
            have hI := Finset.mem_Icc.mp (hS ha)
            exact (factorization_le_log2 hp hI.1).trans (Nat.log_mono_right hI.2))
      _ = S.card * Nat.log 2 N := by simp
  have hcard : S.card ≤ N := by
    calc S.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hS
      _ = N := by simp
  have hmul : S.card * Nat.log 2 N ≤ N * Nat.log 2 N := Nat.mul_le_mul_right _ hcard
  omega

/-- Proposition 2.1: The number of distinct `Vsmall` tuples on `Π([N])` is at most
`(N * log_2 N + 1) ^ π(⌊N^{1/3}⌋)`. -/
theorem card_Vsmall_image_le (N : ℕ) :
    ((Finset.Icc 1 N).powerset.image (fun S : Finset ℕ => Vsmall N (S.prod id))).card ≤
      (N * Nat.log 2 N + 1) ^ (Psmall N).card := by
  let B : Finset (Psmall N → ℕ) :=
    Fintype.piFinset (fun _ : Psmall N => Finset.range (N * Nat.log 2 N + 1))
  have hsub : (Finset.Icc 1 N).powerset.image (fun S : Finset ℕ => Vsmall N (S.prod id)) ⊆ B := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨S, hS, rfl⟩
    rw [Fintype.mem_piFinset]
    intro p
    rw [Finset.mem_range]
    exact Vsmall_prod_bound (Finset.mem_powerset.mp hS) p
  calc ((Finset.Icc 1 N).powerset.image (fun S : Finset ℕ => Vsmall N (S.prod id))).card
      ≤ B.card := Finset.card_le_card hsub
    _ = ∏ _p : Psmall N, (Finset.range (N * Nat.log 2 N + 1)).card := Fintype.card_piFinset _
    _ = (N * Nat.log 2 N + 1) ^ (Psmall N).card := by simp

lemma prod_card_le_Vsmall_range {N : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (hd : HasDistinctSubsetProducts A)
    {k : ℕ} (F : Fin k → Finset ℕ)
    (hFsub : ∀ i, F i ⊆ A)
    (hFdisj : Pairwise (fun i j => Disjoint (F i) (F j)))
    (P : Fin k → Finset (Finset ℕ))
    (hPsub : ∀ i, ∀ T ∈ P i, T ⊆ F i)
    (hPval : ∀ i, ∀ T₁ ∈ P i, ∀ T₂ ∈ P i,
      VmedLarge N (T₁.prod id) = VmedLarge N (T₂.prod id)) :
    ∏ i : Fin k, (P i).card ≤ (N * Nat.log 2 N + 1) ^ (Psmall N).card := by
  let dom : Finset (∀ i : Fin k, Finset ℕ) := Fintype.piFinset P
  let mkSet : (∀ i : Fin k, Finset ℕ) → Finset ℕ :=
    fun f => Finset.univ.biUnion f
  have hmk_sub : ∀ f ∈ dom, mkSet f ⊆ A := by
    intro f hf x hx
    rcases Finset.mem_biUnion.mp hx with ⟨i, _, hxi⟩
    exact hFsub i (hPsub i (f i) (Fintype.mem_piFinset.mp hf i) hxi)
  have hmk_inj : Set.InjOn mkSet (dom : Set (∀ i : Fin k, Finset ℕ)) := by
    intro f hf g hg heq
    funext i
    ext x
    constructor <;> intro hx
    · have hxF : x ∈ F i := hPsub i (f i) (Fintype.mem_piFinset.mp hf i) hx
      have hxU : x ∈ mkSet f := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩
      rw [heq] at hxU
      rcases Finset.mem_biUnion.mp hxU with ⟨j, _, hxj⟩
      have hxjF : x ∈ F j := hPsub j (g j) (Fintype.mem_piFinset.mp hg j) hxj
      by_cases hij : i = j
      · subst hij; exact hxj
      · exact absurd hxjF (Finset.disjoint_left.mp (hFdisj hij) hxF)
    · have hxF : x ∈ F i := hPsub i (g i) (Fintype.mem_piFinset.mp hg i) hx
      have hxU : x ∈ mkSet g := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩
      rw [← heq] at hxU
      rcases Finset.mem_biUnion.mp hxU with ⟨j, _, hxj⟩
      have hxjF : x ∈ F j := hPsub j (f j) (Fintype.mem_piFinset.mp hf j) hxj
      by_cases hij : i = j
      · subst hij; exact hxj
      · exact absurd hxjF (Finset.disjoint_left.mp (hFdisj hij) hxF)
  have hprod_eq : ∀ f ∈ dom, ∀ g ∈ dom,
      VmedLarge N ((mkSet f).prod id) = VmedLarge N ((mkSet g).prod id) := by
    intro f hf g hg
    funext p
    have hdisj_f : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint f :=
      fun i _ j _ hij =>
        (hFdisj hij).mono (hPsub i _ (Fintype.mem_piFinset.mp hf i))
          (hPsub j _ (Fintype.mem_piFinset.mp hf j))
    have hdisj_g : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint g :=
      fun i _ j _ hij =>
        (hFdisj hij).mono (hPsub i _ (Fintype.mem_piFinset.mp hg i))
          (hPsub j _ (Fintype.mem_piFinset.mp hg j))
    have hne0 : ∀ a ∈ A, a ≠ 0 := fun a ha =>
      Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp (hA ha)).1
    have hsum_f : ((mkSet f).prod id).factorization p.1 = ∑ i : Fin k, ∑ a ∈ f i, a.factorization p.1 := by
      rw [factorization_prod_id (fun a ha => hne0 a (hmk_sub f hf ha))]
      exact Finset.sum_biUnion hdisj_f
    have hsum_g : ((mkSet g).prod id).factorization p.1 = ∑ i : Fin k, ∑ a ∈ g i, a.factorization p.1 := by
      rw [factorization_prod_id (fun a ha => hne0 a (hmk_sub g hg ha))]
      exact Finset.sum_biUnion hdisj_g
    change ((mkSet f).prod id).factorization p.1 = ((mkSet g).prod id).factorization p.1
    rw [hsum_f, hsum_g]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hfi := Fintype.mem_piFinset.mp hf i
    have hgi := Fintype.mem_piFinset.mp hg i
    have hve := congr_fun (hPval i (f i) hfi (g i) hgi) p
    change ((f i).prod id).factorization p.1 = ((g i).prod id).factorization p.1 at hve
    rwa [factorization_prod_id (fun a ha => hne0 a (hFsub i (hPsub i _ hfi ha))),
         factorization_prod_id (fun a ha => hne0 a (hFsub i (hPsub i _ hgi ha)))] at hve
  have hvs_inj : Set.InjOn (fun f => Vsmall N ((mkSet f).prod id))
      (dom : Set (∀ i : Fin k, Finset ℕ)) := by
    intro f hf g hg heq
    have hfA := hmk_sub f hf
    have hgA := hmk_sub g hg
    have hne0_f : (mkSet f).prod id ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun a ha =>
      Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp (hA (hfA ha))).1)
    have hne0_g : (mkSet g).prod id ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun a ha =>
      Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp (hA (hgA ha))).1)
    have hpf_le : ∀ {S : Finset ℕ}, S ⊆ Finset.Icc 1 N →
        ∀ p, p.Prime → p ∣ S.prod id → p ≤ N := by
      intro S hS p hp hd
      induction S using Finset.cons_induction with
      | empty =>
        simp only [Finset.prod_empty] at hd
        exact absurd (Nat.le_of_dvd (by norm_num) hd) (not_le_of_gt hp.one_lt)
      | cons a s ha ih =>
        rw [Finset.prod_cons, id_eq] at hd
        rcases hp.dvd_mul.mp hd with hpa | hps
        · have hI := Finset.mem_Icc.mp (hS (Finset.mem_cons_self a s))
          exact (Nat.le_of_dvd hI.1 hpa).trans hI.2
        · exact ih (fun x hx => hS (Finset.mem_cons_of_mem hx)) hps
    have hprod_id : (mkSet f).prod id = (mkSet g).prod id :=
      Vsmall_eq_and_VmedLarge_eq_imp_eq hne0_f hne0_g
        (hpf_le (hfA.trans hA)) (hpf_le (hgA.trans hA)) heq (hprod_eq f hf g hg)
    exact hmk_inj hf hg (hd (Finset.mem_powerset.mpr hfA) (Finset.mem_powerset.mpr hgA) hprod_id)
  have hcard_dom : dom.card = ∏ i : Fin k, (P i).card := Fintype.card_piFinset P
  calc ∏ i : Fin k, (P i).card
      = dom.card := hcard_dom.symm
    _ = (dom.image (fun f => Vsmall N ((mkSet f).prod id))).card :=
        (Finset.card_image_of_injOn hvs_inj).symm
    _ ≤ ((Finset.Icc 1 N).powerset.image (fun S : Finset ℕ => Vsmall N (S.prod id))).card := by
        refine Finset.card_le_card (fun v hv => ?_)
        rcases Finset.mem_image.mp hv with ⟨f, hf, rfl⟩
        exact Finset.mem_image.mpr
          ⟨mkSet f, Finset.mem_powerset.mpr ((hmk_sub f hf).trans hA), rfl⟩
    _ ≤ (N * Nat.log 2 N + 1) ^ (Psmall N).card := card_Vsmall_image_le N

/-- Clean specialization for `k` pairwise disjoint pairs `(A₀ i, A₁ i)` of distinct
subsets of `A` with matching `VmedLarge` products: `2^k ≤ (N * log₂ N + 1)^|Psmall N|`. -/
lemma two_pow_le_of_disjoint_pairs {N : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (hd : HasDistinctSubsetProducts A)
    {k : ℕ} (A₀ A₁ : Fin k → Finset ℕ)
    (hsub₀ : ∀ i, A₀ i ⊆ A) (hsub₁ : ∀ i, A₁ i ⊆ A)
    (hdisj : Pairwise (fun i j => Disjoint (A₀ i ∪ A₁ i) (A₀ j ∪ A₁ j)))
    (hne : ∀ i, A₀ i ≠ A₁ i)
    (hval : ∀ i, VmedLarge N ((A₀ i).prod id) = VmedLarge N ((A₁ i).prod id)) :
    2 ^ k ≤ (N * Nat.log 2 N + 1) ^ (Psmall N).card := by
  let F : Fin k → Finset ℕ := fun i => A₀ i ∪ A₁ i
  let P : Fin k → Finset (Finset ℕ) := fun i => {A₀ i, A₁ i}
  have hres := prod_card_le_Vsmall_range hA hd F
    (fun i => Finset.union_subset (hsub₀ i) (hsub₁ i)) hdisj P
    (fun i T hT => by
      rcases Finset.mem_insert.mp hT with rfl | hT
      · exact Finset.subset_union_left
      · rw [Finset.mem_singleton.mp hT]; exact Finset.subset_union_right)
    (fun i T₁ hT₁ T₂ hT₂ => by
      rcases Finset.mem_insert.mp hT₁ with rfl | hT₁ <;>
        rcases Finset.mem_insert.mp hT₂ with rfl | hT₂
      · rfl
      · rw [Finset.mem_singleton.mp hT₂]; exact hval i
      · rw [Finset.mem_singleton.mp hT₁]; exact (hval i).symm
      · rw [Finset.mem_singleton.mp hT₁, Finset.mem_singleton.mp hT₂])
  have hcard : ∏ i : Fin k, (P i).card = 2 ^ k := by
    calc ∏ i : Fin k, (P i).card
        = ∏ _i : Fin k, 2 := Finset.prod_congr rfl (fun i _ => Finset.card_pair (hne i))
      _ = 2 ^ k := by simp
  rwa [hcard] at hres

/-- Real-valued corollary of `two_pow_le_of_disjoint_pairs` combined with `small_primes_log_bound`. -/
lemma nat_le_small_primes_bound {N k : ℕ}
    (h : 2 ^ k ≤ (N * Nat.log 2 N + 1) ^ (Psmall N).card) :
    (k : ℝ) ≤ (65 / Real.log 2) * (N : ℝ) ^ (1 / 3 : ℝ) := by
  have hlog := Real.log_le_log (by positivity)
    (by exact_mod_cast h : (2 : ℝ) ^ k ≤ ((N * Nat.log 2 N + 1 : ℕ) : ℝ) ^ (Psmall N).card)
  rw [Real.log_pow, Real.log_pow, card_Psmall] at hlog
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsb := small_primes_log_bound N
  rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
  linarith

/-- Clean elementary bound: `2^n ≤ choose(n, n/2)^2` for all `n ≥ 2`. -/
lemma two_pow_le_choose_half_sq {n : ℕ} (hn : 2 ≤ n) :
    2 ^ n ≤ (Nat.choose n (n / 2)) ^ 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => omega
    | 1 => omega
    | 2 => norm_num
    | 3 => norm_num
    | m + 4 =>
      have hm2 : 2 ≤ m + 2 := by omega
      have hih := ih (m + 2) (by omega) hm2
      have hhalf : (m + 4) / 2 = (m + 2) / 2 + 1 := by omega
      rw [hhalf]
      set k := (m + 2) / 2
      have hstep : (k + 1) * (m + 3 - k) * Nat.choose (m + 4) (k + 1) =
          (m + 4) * (m + 3) * Nat.choose (m + 2) k := by
        have hk_le : k ≤ m + 2 := Nat.div_le_self (m + 2) 2
        have h1 : Nat.choose (m + 3) (k + 1) * (k + 1) = (m + 3) * Nat.choose (m + 2) k :=
          (Nat.add_one_mul_choose_eq (m + 2) k).symm
        have h2 : Nat.choose (m + 4) (k + 1) * (m + 3 - k) =
            (m + 4) * Nat.choose (m + 3) (k + 1) := by
          have hs1 : Nat.choose (m + 4) (k + 1) = Nat.choose (m + 4) (m + 3 - k) := by
            rw [← Nat.choose_symm (by omega : k + 1 ≤ m + 4)]
            congr 1; omega
          have hs2 : Nat.choose (m + 3) (k + 1) = Nat.choose (m + 3) (m + 2 - k) := by
            rw [← Nat.choose_symm (by omega : k + 1 ≤ m + 3)]
            congr 1; omega
          rw [hs1, hs2]
          have h4 := Nat.add_one_mul_choose_eq (m + 3) (m + 2 - k)
          have hmeq : m + 2 - k + 1 = m + 3 - k := by omega
          rw [hmeq] at h4
          exact h4.symm
        calc (k + 1) * (m + 3 - k) * Nat.choose (m + 4) (k + 1)
            = (k + 1) * (Nat.choose (m + 4) (k + 1) * (m + 3 - k)) := by ring
          _ = (k + 1) * ((m + 4) * Nat.choose (m + 3) (k + 1)) := by rw [h2]
          _ = (m + 4) * (Nat.choose (m + 3) (k + 1) * (k + 1)) := by ring
          _ = (m + 4) * ((m + 3) * Nat.choose (m + 2) k) := by rw [h1]
          _ = (m + 4) * (m + 3) * Nat.choose (m + 2) k := by ring
      have hineq : 2 * ((k + 1) * (m + 3 - k)) ≤ (m + 4) * (m + 3) := by
        have hk2 : 2 * k ≤ m + 2 := Nat.mul_div_le (m + 2) 2
        have hkm : m + 2 ≤ 2 * k + 1 := by omega
        have hsub_le : m + 3 - k ≤ k + 2 := by omega
        nlinarith
      have hpos : 0 < (k + 1) * (m + 3 - k) :=
        Nat.mul_pos (Nat.succ_pos k) (by omega)
      have hch : 2 * Nat.choose (m + 2) k ≤ Nat.choose (m + 4) (k + 1) := by
        have : 2 * ((k + 1) * (m + 3 - k)) * Nat.choose (m + 2) k ≤
            (m + 4) * (m + 3) * Nat.choose (m + 2) k := Nat.mul_le_mul_right _ hineq
        rw [← hstep] at this
        have : (k + 1) * (m + 3 - k) * (2 * Nat.choose (m + 2) k) ≤
            (k + 1) * (m + 3 - k) * Nat.choose (m + 4) (k + 1) := by linarith
        exact Nat.le_of_mul_le_mul_left this hpos
      calc 2 ^ (m + 4) = 4 * 2 ^ (m + 2) := by ring
        _ ≤ 4 * (Nat.choose (m + 2) k) ^ 2 := by nlinarith
        _ = (2 * Nat.choose (m + 2) k) ^ 2 := by ring
        _ ≤ (Nat.choose (m + 4) (k + 1)) ^ 2 := Nat.pow_le_pow_left hch 2

/-- Proposition 2.2 + Corollary 2.3: pass to `A' ⊆ A` on which `VmedLarge` is
injective and nonzero, losing at most `(130 / log 2) * N^{1/3} + 1` elements. -/
theorem exists_injective_nonzero_subset {N : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (hd : HasDistinctSubsetProducts A) :
    ∃ A' ⊆ A,
      Set.InjOn (VmedLarge N) (A' : Set ℕ) ∧
      (∀ a ∈ A', VmedLarge N a ≠ 0) ∧
      ((A.card - A'.card : ℕ) : ℝ) ≤ (130 / Real.log 2) * (N : ℝ) ^ (1 / 3 : ℝ) + 1 := by
  let vals : Finset (PmedLarge N → ℕ) := A.image (VmedLarge N)
  let R : Finset (PmedLarge N → ℕ) :=
    vals.filter (fun r => 2 ≤ (A.filter (fun a => VmedLarge N a = r)).card)
  let bad : Finset ℕ := R.biUnion (fun r => A.filter (fun a => VmedLarge N a = r))
  let zeroSet : Finset ℕ := A.filter (fun a => VmedLarge N a = 0)
  have hzero_card : (zeroSet \ bad).card ≤ 1 := by
    by_cases h : (zeroSet \ bad).card ≤ 1
    · exact h
    · exfalso
      push Not at h
      have h0mem : (0 : PmedLarge N → ℕ) ∈ R := by
        have h2 : 2 ≤ zeroSet.card := (by omega : 2 ≤ (zeroSet \ bad).card).trans
          (Finset.card_le_card Finset.sdiff_subset)
        rcases Finset.card_pos.mp (by omega : 0 < zeroSet.card) with ⟨a, ha⟩
        have ⟨haA, ha0⟩ := Finset.mem_filter.mp ha
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨a, haA, ha0⟩, h2⟩
      rcases Finset.card_pos.mp (by omega : 0 < (zeroSet \ bad).card) with ⟨a, ha⟩
      have ⟨haz, hnb⟩ := Finset.mem_sdiff.mp ha
      exact hnb (Finset.mem_biUnion.mpr ⟨0, h0mem, haz⟩)
  let A' : Finset ℕ := (A \ bad) \ zeroSet
  have hA'sub : A' ⊆ A := Finset.sdiff_subset.trans Finset.sdiff_subset
  have hA'nz : ∀ a ∈ A', VmedLarge N a ≠ 0 := fun a ha h0 =>
    (Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mpr ⟨hA'sub ha, h0⟩)
  have hA'inj : Set.InjOn (VmedLarge N) (A' : Set ℕ) := by
    intro a ha b hb hab
    by_contra hne
    have haA : a ∈ A := hA'sub ha
    have hbA : b ∈ A := hA'sub hb
    have hfib : 2 ≤ (A.filter (fun x => VmedLarge N x = VmedLarge N a)).card := by
      have hsub : ({a, b} : Finset ℕ) ⊆ A.filter (fun x => VmedLarge N x = VmedLarge N a) := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Finset.mem_filter.mpr ⟨haA, rfl⟩
        · rw [Finset.mem_singleton.mp hx]; exact Finset.mem_filter.mpr ⟨hbA, hab.symm⟩
      calc 2 = ({a, b} : Finset ℕ).card := by simp [hne]
        _ ≤ _ := Finset.card_le_card hsub
    have hRmem : VmedLarge N a ∈ R :=
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨a, haA, rfl⟩, hfib⟩
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ha).1).2
      (Finset.mem_biUnion.mpr ⟨VmedLarge N a, hRmem, Finset.mem_filter.mpr ⟨haA, rfl⟩⟩)
  have hbad_bound : ((bad.card : ℕ) : ℝ) ≤ (130 / Real.log 2) * (N : ℝ) ^ (1 / 3 : ℝ) := by
    let e := R.equivFin
    let F : Fin R.card → Finset ℕ := fun i => A.filter (fun a => VmedLarge N a = (e.symm i).1)
    let P : Fin R.card → Finset (Finset ℕ) := fun i => (F i).powersetCard ((F i).card / 2)
    have hFsub : ∀ i, F i ⊆ A := fun i => Finset.filter_subset _ _
    have hFdisj : Pairwise (fun i j => Disjoint (F i) (F j)) := by
      intro i j hij
      rw [Finset.disjoint_left]
      intro a hai haj
      exact hij (e.symm.injective (Subtype.ext
        ((Finset.mem_filter.mp hai).2.symm.trans (Finset.mem_filter.mp haj).2)))
    have hPsub : ∀ i, ∀ T ∈ P i, T ⊆ F i := fun i T hT => (Finset.mem_powersetCard.mp hT).1
    have hPval : ∀ i, ∀ T₁ ∈ P i, ∀ T₂ ∈ P i,
        VmedLarge N (T₁.prod id) = VmedLarge N (T₂.prod id) := by
      intro i T₁ hT₁ T₂ hT₂
      funext p
      have hne0 : ∀ a ∈ A, a ≠ 0 := fun a ha =>
        Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp (hA ha)).1
      change (T₁.prod id).factorization p.1 = (T₂.prod id).factorization p.1
      rw [factorization_prod_id (fun a ha => hne0 a (hFsub i (hPsub i _ hT₁ ha))),
          factorization_prod_id (fun a ha => hne0 a (hFsub i (hPsub i _ hT₂ ha)))]
      have hc1 : ∀ a ∈ T₁, a.factorization p.1 = (e.symm i).1 p := fun a ha =>
        congr_fun (Finset.mem_filter.mp (hPsub i _ hT₁ ha)).2 p
      have hc2 : ∀ a ∈ T₂, a.factorization p.1 = (e.symm i).1 p := fun a ha =>
        congr_fun (Finset.mem_filter.mp (hPsub i _ hT₂ ha)).2 p
      rw [Finset.sum_congr rfl hc1, Finset.sum_congr rfl hc2,
          Finset.sum_const, Finset.sum_const,
          (Finset.mem_powersetCard.mp hT₁).2, (Finset.mem_powersetCard.mp hT₂).2]
    have hprod := prod_card_le_Vsmall_range hA hd F hFsub hFdisj P hPsub hPval
    have h2pow : 2 ^ bad.card ≤ ((N * Nat.log 2 N + 1) ^ (Psmall N).card) ^ 2 := by
      have hbad_eq : bad.card = ∑ i : Fin R.card, (F i).card := by
        have hdisjR : (R : Set (PmedLarge N → ℕ)).PairwiseDisjoint
            (fun r => A.filter (fun a => VmedLarge N a = r)) := by
          intro r₁ _ r₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro a ha₁ ha₂
          exact hne ((Finset.mem_filter.mp ha₁).2.symm.trans (Finset.mem_filter.mp ha₂).2)
        have hb : bad.card = ∑ r ∈ R, (A.filter (fun a => VmedLarge N a = r)).card :=
          Finset.card_biUnion hdisjR
        rw [hb]
        symm
        exact (Fintype.sum_equiv e.symm (fun i => (F i).card)
          (fun r => (A.filter (fun a => VmedLarge N a = r.1)).card) (fun _ => rfl)).trans
          (Finset.sum_coe_sort R (fun r => (A.filter (fun a => VmedLarge N a = r)).card))
      rw [hbad_eq, ← Finset.prod_pow_eq_pow_sum]
      have hple : ∀ (s : Finset (Fin R.card)),
          ∏ i ∈ s, 2 ^ (F i).card ≤ ∏ i ∈ s, (Nat.choose (F i).card ((F i).card / 2)) ^ 2 := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons i s hi ih =>
          rw [Finset.prod_cons, Finset.prod_cons]
          exact Nat.mul_le_mul (two_pow_le_choose_half_sq (Finset.mem_filter.mp (e.symm i).2).2) ih
      calc ∏ i : Fin R.card, 2 ^ (F i).card
          ≤ ∏ i : Fin R.card, (Nat.choose (F i).card ((F i).card / 2)) ^ 2 := hple Finset.univ
        _ = (∏ i : Fin R.card, (P i).card) ^ 2 := by
            rw [Finset.prod_pow]
            simp [P, Finset.card_powersetCard]
        _ ≤ ((N * Nat.log 2 N + 1) ^ (Psmall N).card) ^ 2 := Nat.pow_le_pow_left hprod 2
    have hlog := Real.log_le_log (by positivity) (by exact_mod_cast h2pow :
      (2 : ℝ) ^ bad.card ≤ (((N * Nat.log 2 N + 1 : ℕ) : ℝ) ^ (Psmall N).card) ^ 2)
    rw [Real.log_pow, Real.log_pow, Real.log_pow, card_Psmall] at hlog
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hsb := small_primes_log_bound N
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
    push_cast at hlog hsb ⊢
    linarith
  have hdiff : A.card - A'.card ≤ bad.card + 1 := by
    have hsub : A \ A' ⊆ bad ∪ (zeroSet \ bad) := by
      intro a ha
      have ⟨haA, ha'⟩ := Finset.mem_sdiff.mp ha
      by_cases hb : a ∈ bad
      · exact Finset.mem_union_left _ hb
      · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨?_, hb⟩)
        by_contra hnz
        exact ha' (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨haA, hb⟩, hnz⟩)
    have hcard_eq : A.card - A'.card = (A \ A').card := by
      rw [← Finset.card_sdiff_add_card_eq_card hA'sub]; omega
    rw [hcard_eq]
    calc (A \ A').card ≤ (bad ∪ (zeroSet \ bad)).card := Finset.card_le_card hsub
      _ ≤ bad.card + (zeroSet \ bad).card := Finset.card_union_le _ _
      _ ≤ bad.card + 1 := Nat.add_le_add_left hzero_card _
  refine ⟨A', hA'sub, hA'inj, hA'nz, ?_⟩
  have hdiff_r : ((A.card - A'.card : ℕ) : ℝ) ≤ (bad.card : ℝ) + 1 := by exact_mod_cast hdiff
  linarith

/-- Sum of `VmedLarge N a` over all `p ∈ PmedLarge N` is at most `2` for `a ∈ [1, N]`. -/
lemma sum_VmedLarge_le_two {N a : ℕ} (ha : a ∈ Finset.Icc 1 N) :
    ∑ p : PmedLarge N, VmedLarge N a p ≤ 2 := by
  have ⟨ha1, haN⟩ := Finset.mem_Icc.mp ha
  have ha0 : a ≠ 0 := Nat.pos_iff_ne_zero.mp ha1
  have hprod_dvd : (∏ p : PmedLarge N, p.1 ^ VmedLarge N a p) ∣ a := by
    have hfact' : ∏ p ∈ a.factorization.support, p ^ a.factorization p = a :=
      Nat.prod_factorization_pow_eq_self ha0
    let S := (PmedLarge N).filter (fun p => p ∈ a.factorization.support)
    have heq : ∏ p : PmedLarge N, p.1 ^ VmedLarge N a p =
        ∏ p ∈ S, p ^ a.factorization p := by
      have h1 : ∏ p : PmedLarge N, p.1 ^ VmedLarge N a p =
          ∏ p ∈ PmedLarge N, p ^ a.factorization p :=
        Finset.prod_coe_sort (PmedLarge N) (fun p => p ^ a.factorization p)
      rw [h1]
      symm
      refine Finset.prod_subset (Finset.filter_subset _ _) (fun p hp hnot => ?_)
      have h0 : a.factorization p = 0 := by
        simp only [S, Finset.mem_filter, Finsupp.mem_support_iff, not_and, not_not] at hnot
        exact hnot hp
      rw [h0, pow_zero]
    rw [heq]
    have hd := Finset.prod_dvd_prod_of_subset S a.factorization.support
      (fun p => p ^ a.factorization p) (fun p hp => (Finset.mem_filter.mp hp).2)
    rwa [hfact'] at hd
  have hpow_le : ∀ p : PmedLarge N, N < p.1 ^ 3 := by
    intro p
    rcases Finset.mem_union.mp p.2 with hm | hl
    · exact (Finset.mem_filter.mp hm).2.2.1
    · have ⟨_, hpp, h2⟩ := Finset.mem_filter.mp hl
      have : p.1 ^ 2 ≤ p.1 ^ 3 := by nlinarith [hpp.two_le]
      omega
  by_contra hgt
  push Not at hgt
  have hex : ∃ p : PmedLarge N, 0 < VmedLarge N a p := by
    by_contra hall; push Not at hall
    have : ∑ p : PmedLarge N, VmedLarge N a p = 0 :=
      Finset.sum_eq_zero (fun p _ => Nat.eq_zero_of_le_zero (hall p))
    omega
  have hN_pow_lt : N ^ 3 < (∏ p : PmedLarge N, p.1 ^ VmedLarge N a p) ^ 3 := by
    calc N ^ 3
        ≤ N ^ (∑ p : PmedLarge N, VmedLarge N a p) :=
          Nat.pow_le_pow_right (ha1.trans haN) (by omega)
      _ = ∏ p : PmedLarge N, N ^ VmedLarge N a p := by
          rw [Finset.prod_pow_eq_pow_sum]
      _ < ∏ p : PmedLarge N, (p.1 ^ 3) ^ VmedLarge N a p := by
          rcases hex with ⟨p₀, hp₀⟩
          rw [← Finset.mul_prod_erase Finset.univ (fun p => N ^ VmedLarge N a p) (Finset.mem_univ p₀),
              ← Finset.mul_prod_erase Finset.univ (fun p => (p.1 ^ 3) ^ VmedLarge N a p) (Finset.mem_univ p₀)]
          exact Nat.mul_lt_mul_of_lt_of_le'
            (Nat.pow_lt_pow_left (hpow_le p₀) (by omega))
            (by gcongr with p; exact (hpow_le p).le)
            (Finset.prod_pos (fun p _ => Nat.pow_pos (by have := hpow_le p; omega)))
      _ = (∏ p : PmedLarge N, p.1 ^ VmedLarge N a p) ^ 3 := by
          rw [← Finset.prod_pow]
          refine Finset.prod_congr rfl (fun p _ => ?_)
          rw [← pow_mul, ← pow_mul, mul_comm]
  have hle : ∏ p : PmedLarge N, p.1 ^ VmedLarge N a p ≤ N :=
    (Nat.le_of_dvd ha1 hprod_dvd).trans haN
  have hle3 := Nat.pow_le_pow_left hle 3
  omega

lemma VmedLarge_large_le_one {N a p : ℕ} (ha : a ∈ Finset.Icc 1 N) (hp : p ∈ Plarge N) :
    a.factorization p ≤ 1 := by
  have ⟨ha1, haN⟩ := Finset.mem_Icc.mp ha
  have ⟨_, _, hgt⟩ := Finset.mem_filter.mp hp
  by_contra h
  push Not at h
  have hd : p ^ 2 ∣ a := (Nat.pow_dvd_pow p h).trans (Nat.ordProj_dvd a p)
  have := Nat.le_of_dvd ha1 hd
  omega

lemma not_two_large_dvd {N a p q : ℕ} (ha : a ∈ Finset.Icc 1 N)
    (hp : p ∈ Plarge N) (hq : q ∈ Plarge N) (hne : p ≠ q)
    (hpd : p ∣ a) (hqd : q ∣ a) : False := by
  have ⟨ha1, haN⟩ := Finset.mem_Icc.mp ha
  have ⟨_, hpp, hp2⟩ := Finset.mem_filter.mp hp
  have ⟨_, hqp, hq2⟩ := Finset.mem_filter.mp hq
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hpp hqp).mpr hne
  have hd : p * q ∣ a := hcop.mul_dvd_of_dvd_of_dvd hpd hqd
  have hle : p * q ≤ N := (Nat.le_of_dvd ha1 hd).trans haN
  have : N ^ 2 < (p * q) ^ 2 := by nlinarith
  have : (p * q) ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hle 2
  omega

lemma two_le_Vmed_implies_unique {N a p : ℕ} (ha : a ∈ Finset.Icc 1 N)
    (hp : p ∈ Pmed N) (h2 : 2 ≤ a.factorization p) :
    VmedLarge N a = Pi.single ⟨p, Finset.mem_union_left _ hp⟩ 2 := by
  have hsum := sum_VmedLarge_le_two ha
  let ps : PmedLarge N := ⟨p, Finset.mem_union_left _ hp⟩
  have hle2 : VmedLarge N a ps ≤ 2 := by
    have := Finset.single_le_sum (f := VmedLarge N a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ ps)
    omega
  have heq2 : VmedLarge N a ps = 2 := by
    change a.factorization p = 2
    change a.factorization p ≤ 2 at hle2
    omega
  funext q
  by_cases hqp : q = ps
  · subst hqp
    have hs : (Pi.single ps 2 : PmedLarge N → ℕ) ps = 2 := Pi.single_eq_same ps 2
    exact heq2.trans hs.symm
  · have hne' : q ≠ ⟨p, Finset.mem_union_left _ hp⟩ := hqp
    rw [Pi.single_eq_of_ne hne']
    have hsum2 := Finset.add_le_sum (f := VmedLarge N a) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ ps) (Finset.mem_univ q) (Ne.symm hqp)
    omega

/-- Exact classification of nonzero `VmedLarge N a` for `a ∈ [1, N]`:
either `2` at a single medium prime, or `1` at a single prime in `PmedLarge`,
or `1` at each of two distinct primes in `PmedLarge` (not both in `Plarge`). -/
lemma classify_VmedLarge {N a : ℕ} (ha : a ∈ Finset.Icc 1 N) (hnz : VmedLarge N a ≠ 0) :
    (∃ (p : ℕ) (hp : p ∈ Pmed N), VmedLarge N a = Pi.single ⟨p, Finset.mem_union_left _ hp⟩ 2) ∨
    (∃ p : PmedLarge N, VmedLarge N a = Pi.single p 1) ∨
    (∃ p q : PmedLarge N, p ≠ q ∧ ¬ (p.1 ∈ Plarge N ∧ q.1 ∈ Plarge N) ∧
      VmedLarge N a = Pi.single p 1 + Pi.single q 1) := by
  have hsum := sum_VmedLarge_le_two ha
  have hsupp_ne : (Finset.univ.filter (fun p : PmedLarge N => 0 < VmedLarge N a p)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hnz
    funext p
    have : ¬ 0 < VmedLarge N a p := fun h => by
      have hm : p ∈ Finset.univ.filter (fun p : PmedLarge N => 0 < VmedLarge N a p) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩
      rw [hemp] at hm; exact Finset.notMem_empty _ hm
    have h0 : VmedLarge N a p = 0 := by omega
    exact h0
  set supp := Finset.univ.filter (fun p : PmedLarge N => 0 < VmedLarge N a p)
  have hsum_supp : ∑ p ∈ supp, VmedLarge N a p = ∑ p : PmedLarge N, VmedLarge N a p := by
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun p _ hp => ?_)
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hp
    exact hp
  have hcard_le : supp.card ≤ 2 := by
    calc supp.card = ∑ _p ∈ supp, 1 := by simp
      _ ≤ ∑ p ∈ supp, VmedLarge N a p :=
          Finset.sum_le_sum (fun p hp => (Finset.mem_filter.mp hp).2)
      _ = ∑ p : PmedLarge N, VmedLarge N a p := hsum_supp
      _ ≤ 2 := hsum
  have hcard_pos : 1 ≤ supp.card := hsupp_ne.card_pos
  interval_cases hc : supp.card
  · rcases Finset.card_eq_one.mp hc with ⟨p, hpeq⟩
    have hv_eq : ∀ q : PmedLarge N, q ≠ p → VmedLarge N a q = 0 := fun q hq => by
      by_contra h0
      have : q ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ q, Nat.pos_of_ne_zero h0⟩
      rw [hpeq, Finset.mem_singleton] at this; exact hq this
    have hv_pos : 1 ≤ VmedLarge N a p := by
      have : p ∈ supp := by rw [hpeq]; simp
      exact (Finset.mem_filter.mp this).2
    have hv_le : VmedLarge N a p ≤ 2 := by
      rw [← hsum_supp, hpeq, Finset.sum_singleton] at hsum; exact hsum
    interval_cases hv : VmedLarge N a p
    · right; left; refine ⟨p, ?_⟩
      funext q
      by_cases hq : q = p
      · subst hq; simp [Pi.single_eq_same, hv]
      · simp [Pi.single_eq_of_ne hq, hv_eq q hq]
    · left
      have hpm : p.1 ∈ Pmed N := by
        rcases Finset.mem_union.mp p.2 with hm | hl
        · exact hm
        · have := VmedLarge_large_le_one ha hl
          change VmedLarge N a p ≤ 1 at this; omega
      refine ⟨p.1, hpm, ?_⟩
      have h2 : 2 ≤ a.factorization p.1 := by change 2 ≤ VmedLarge N a p; omega
      exact two_le_Vmed_implies_unique ha hpm h2
  · rcases Finset.card_eq_two.mp hc with ⟨p, q, hpq, hpeq⟩
    have hp_pos : 1 ≤ VmedLarge N a p := by
      have hm : p ∈ supp := by rw [hpeq]; simp
      exact (Finset.mem_filter.mp hm).2
    have hq_pos : 1 ≤ VmedLarge N a q := by
      have hm : q ∈ supp := by rw [hpeq]; simp
      exact (Finset.mem_filter.mp hm).2
    have hsum2 : VmedLarge N a p + VmedLarge N a q ≤ 2 := by
      rw [← hsum_supp, hpeq, Finset.sum_pair hpq] at hsum; exact hsum
    have hp1 : VmedLarge N a p = 1 := by omega
    have hq1 : VmedLarge N a q = 1 := by omega
    have hnot_both : ¬ (p.1 ∈ Plarge N ∧ q.1 ∈ Plarge N) := by
      rintro ⟨hpl, hql⟩
      have hpd : p.1 ∣ a := Nat.dvd_of_factorization_pos (by change 1 ≤ a.factorization p.1 at hp_pos; omega)
      have hqd : q.1 ∣ a := Nat.dvd_of_factorization_pos (by change 1 ≤ a.factorization q.1 at hq_pos; omega)
      exact not_two_large_dvd ha hpl hql (fun h => hpq (Subtype.ext h)) hpd hqd
    right; right; refine ⟨p, q, hpq, hnot_both, ?_⟩
    funext r
    simp only [Pi.add_apply]
    by_cases hrp : r = p
    · subst hrp; simp [Pi.single_eq_same, Pi.single_eq_of_ne hpq, hp1]
    · by_cases hrq : r = q
      · subst hrq; simp [Pi.single_eq_of_ne (Ne.symm hpq), Pi.single_eq_same, hq1]
      · simp only [Pi.single_eq_of_ne hrp, Pi.single_eq_of_ne hrq, add_zero]
        by_contra h0
        have : r ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ r, Nat.pos_of_ne_zero h0⟩
        rw [hpeq] at this
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        exact this.elim hrp hrq

end Erdos795
