module

public import Mathlib

/-!
# Chebyshev Bounds and Asymptotics for Erdős Problem #795

Derives elementary upper and lower bounds on `Nat.primeCounting` directly from
`Mathlib.NumberTheory.Chebyshev`, plus the `O(N^{1/3})` small-prime valuation
bound (Proposition 2.1) and the `o(√N / log N)` / `o(π(⌊√N⌋))` comparisons.
-/

@[expose] public section

open scoped Chebyshev Real
open Filter Asymptotics

namespace Erdos795

/-- Integer cube root `⌊N^{1/3}⌋`. -/
noncomputable def natCbrt (N : ℕ) : ℕ :=
  sSup {m : ℕ | m ^ 3 ≤ N}

lemma natCbrt_pow_three_le (N : ℕ) : natCbrt N ^ 3 ≤ N := by
  have hne : {m : ℕ | m ^ 3 ≤ N}.Nonempty := ⟨0, by simp⟩
  have hbdd : BddAbove {m : ℕ | m ^ 3 ≤ N} :=
    ⟨N, fun m hm => by
      by_contra hlt
      push Not at hlt
      have hm1 : 1 ≤ m := by omega
      have : m ≤ m ^ 3 := by
        simpa [pow_one] using Nat.le_self_pow (by norm_num : 3 ≠ 0) m
      exact absurd (this.trans hm) (not_le_of_gt hlt)⟩
  exact Nat.sSup_mem hne hbdd

lemma lt_succ_natCbrt_pow_three (N : ℕ) : N < (natCbrt N + 1) ^ 3 := by
  by_contra hle
  push Not at hle
  have hbdd : BddAbove {m : ℕ | m ^ 3 ≤ N} :=
    ⟨N, fun m hm => by
      by_contra hlt
      push Not at hlt
      have : m ≤ m ^ 3 := Nat.le_self_pow (by norm_num : 3 ≠ 0) m
      exact absurd (this.trans hm) (not_le_of_gt hlt)⟩
  have hmem : natCbrt N + 1 ≤ natCbrt N := le_csSup hbdd hle
  omega

lemma natCbrt_le_rpow (N : ℕ) : (natCbrt N : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by
  have h1 : ((natCbrt N : ℝ) ^ (3 : ℝ)) ≤ (N : ℝ) := by
    norm_cast
    exact natCbrt_pow_three_le N
  have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [← Real.rpow_mul (by positivity)] at h2
  norm_num at h2
  exact h2

/-- Integer 12th root `⌊N^{1/12}⌋`. -/
noncomputable def natRoot12 (N : ℕ) : ℕ :=
  sSup {m : ℕ | m ^ 12 ≤ N}

lemma natRoot12_pow_le (N : ℕ) : natRoot12 N ^ 12 ≤ N := by
  have hne : {m : ℕ | m ^ 12 ≤ N}.Nonempty := ⟨0, by simp⟩
  have hbdd : BddAbove {m : ℕ | m ^ 12 ≤ N} :=
    ⟨N, fun m hm => by
      by_contra hlt
      push Not at hlt
      have : m ≤ m ^ 12 := Nat.le_self_pow (by norm_num) m
      exact absurd (this.trans hm) (not_le_of_gt hlt)⟩
  exact Nat.sSup_mem hne hbdd

lemma lt_succ_natRoot12_pow (N : ℕ) : N < (natRoot12 N + 1) ^ 12 := by
  by_contra hle
  push Not at hle
  have hbdd : BddAbove {m : ℕ | m ^ 12 ≤ N} :=
    ⟨N, fun m hm => by
      by_contra hlt
      push Not at hlt
      have : m ≤ m ^ 12 := Nat.le_self_pow (by norm_num) m
      exact absurd (this.trans hm) (not_le_of_gt hlt)⟩
  have hmem : natRoot12 N + 1 ≤ natRoot12 N := le_csSup hbdd hle
  omega

lemma natRoot12_le_rpow (N : ℕ) : (natRoot12 N : ℝ) ≤ (N : ℝ) ^ (1 / 12 : ℝ) := by
  have h1 : ((natRoot12 N : ℝ) ^ (12 : ℝ)) ≤ (N : ℝ) := by
    norm_cast
    exact natRoot12_pow_le N
  have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 12)
  rw [← Real.rpow_mul (by positivity)] at h2
  norm_num at h2
  exact h2

lemma rpow_one_twelfth_le_two_mul_natRoot12 {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) ^ (1 / 12 : ℝ) ≤ 2 * (natRoot12 N : ℝ) := by
  have hL : 1 ≤ natRoot12 N := by
    have hbdd : BddAbove {m : ℕ | m ^ 12 ≤ N} :=
      ⟨N, fun m hm => by
        by_contra hlt
        push Not at hlt
        have : m ≤ m ^ 12 := Nat.le_self_pow (by norm_num) m
        exact absurd (this.trans hm) (not_le_of_gt hlt)⟩
    exact le_csSup hbdd (by simpa using hN)
  have h1 : (N : ℝ) ≤ ((natRoot12 N + 1 : ℕ) : ℝ) ^ (12 : ℝ) := by
    norm_cast
    exact (lt_succ_natRoot12_pow N).le
  have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 12)
  rw [← Real.rpow_mul (by positivity)] at h2
  norm_num at h2
  have h3 : (natRoot12 N + 1 : ℝ) ≤ 2 * (natRoot12 N : ℝ) := by
    exact_mod_cast (by omega : natRoot12 N + 1 ≤ 2 * natRoot12 N)
  exact h2.trans (by linarith)

lemma primeCounting_eq_card_primesLE (n : ℕ) :
    Nat.primeCounting n = ((Finset.Icc 1 n).filter Nat.Prime).card := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨hlt, hp⟩; exact ⟨⟨hp.one_le, Nat.lt_succ_iff.mp hlt⟩, hp⟩
  · rintro ⟨⟨_, hle⟩, hp⟩; exact ⟨Nat.lt_succ_iff.mpr hle, hp⟩

/-- Chebyshev upper bound: `π(n) ≤ 5 n / log n` for all `n ≥ 2`. -/
theorem primeCounting_le_five_mul_div_log {n : ℕ} (hn : 2 ≤ n) :
    (Nat.primeCounting n : ℝ) ≤ 5 * (n : ℝ) / Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  rw [le_div_iff₀ hlog_pos]
  let P : Finset ℕ := (Finset.Icc 1 n).filter Nat.Prime
  let P₁ : Finset ℕ := P.filter (fun p => p ≤ Nat.sqrt n)
  let P₂ : Finset ℕ := P.filter (fun p => Nat.sqrt n < p)
  have hsplit : P.card = P₁.card + P₂.card := by
    have := Finset.card_filter_add_card_filter_not (s := P) (p := fun p => p ≤ Nat.sqrt n)
    have heq : P.filter (fun p => ¬p ≤ Nat.sqrt n) = P₂ := by
      ext p; simp [P₂, not_le]
    rw [heq] at this
    exact this.symm
  have hP₁ : P₁.card ≤ Nat.sqrt n := by
    calc P₁.card ≤ (Finset.Icc 1 (Nat.sqrt n)).card := Finset.card_le_card (fun p hp => by
          have ⟨hpP, hple⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hpP).1).1, hple⟩)
      _ = Nat.sqrt n := by simp
  have hsq_bound : (Nat.sqrt n : ℝ) * Real.log (n : ℝ) ≤ 2 * (n : ℝ) := by
    let s := Real.sqrt (n : ℝ)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hn_pos
    have hlog_n : Real.log (n : ℝ) = 2 * Real.log s := by
      have : (n : ℝ) = s ^ 2 := (Real.sq_sqrt hn_pos.le).symm
      rw [this, Real.log_pow]
      norm_num
    have hlog_s : Real.log s ≤ s := by
      linarith [Real.log_le_sub_one_of_pos hs_pos]
    have hns : (Nat.sqrt n : ℝ) ≤ s := by
      have : ((Nat.sqrt n : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) := by
        exact_mod_cast Nat.sqrt_le' n
      exact Real.le_sqrt_of_sq_le this
    calc (Nat.sqrt n : ℝ) * Real.log (n : ℝ)
        ≤ s * Real.log (n : ℝ) := by gcongr
      _ = 2 * (s * Real.log s) := by rw [hlog_n]; ring
      _ ≤ 2 * (s * s) := by gcongr
      _ = 2 * (n : ℝ) := by rw [← sq, Real.sq_sqrt hn_pos.le]
  have hP₂_sum : (P₂.card : ℝ) * (Real.log (n : ℝ) / 2) ≤ θ (n : ℝ) := by
    calc (P₂.card : ℝ) * (Real.log (n : ℝ) / 2)
        = ∑ _p ∈ P₂, (Real.log (n : ℝ) / 2) := by simp
      _ ≤ ∑ p ∈ P₂, Real.log (p : ℝ) := by
          refine Finset.sum_le_sum (fun p hp => ?_)
          have ⟨hpP, hgt⟩ := Finset.mem_filter.mp hp
          have hpp : p.Prime := (Finset.mem_filter.mp hpP).2
          have hsq_gt : n < p ^ 2 := Nat.sqrt_lt'.mp hgt
          have hsq_r : (n : ℝ) < (p : ℝ) ^ 2 := by exact_mod_cast hsq_gt
          have hlog_lt : Real.log (n : ℝ) ≤ 2 * Real.log (p : ℝ) := by
            have h := Real.log_le_log hn_pos hsq_r.le
            rw [Real.log_pow] at h
            norm_num at h
            exact h
          linarith
      _ ≤ ∑ p ∈ P, Real.log (p : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun p hp _ => ?_)
          exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)
      _ = θ (n : ℝ) := by
          rw [Chebyshev.theta_eq_sum_primesLE_log]
          congr 1
          ext p
          simp only [P, Finset.mem_filter, Finset.mem_Icc]
          change _ ↔ p ∈ (List.range (n + 1)).filter (fun b => decide b.Prime)
          rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
          exact ⟨fun ⟨⟨_, hle⟩, hp⟩ => ⟨Nat.lt_succ_iff.mpr hle, hp⟩,
            fun ⟨hlt, hp⟩ => ⟨⟨hp.one_le, Nat.lt_succ_iff.mp hlt⟩, hp⟩⟩
  have htheta : θ (n : ℝ) ≤ Real.log 4 * (n : ℝ) := Chebyshev.theta_le_log4_mul_x hn_pos.le
  have hlog4 : Real.log (4 : ℝ) ≤ 3 / 2 := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have hP₂ : (P₂.card : ℝ) * Real.log (n : ℝ) ≤ 3 * (n : ℝ) := by
    nlinarith
  have hP_card : Nat.primeCounting n = P.card := primeCounting_eq_card_primesLE n
  rw [hP_card, hsplit]
  push_cast
  have hP₁_r : (P₁.card : ℝ) ≤ (Nat.sqrt n : ℝ) := by exact_mod_cast hP₁
  nlinarith

/-- Chebyshev lower bound: `log 2 * n / log n ≤ π(n)` for all `n ≥ 7`. -/
theorem primeCounting_ge_log2_mul_div_log {n : ℕ} (hn : 7 ≤ n) :
    Real.log 2 * (n : ℝ) / Real.log (n : ℝ) ≤ (Nat.primeCounting n : ℝ) := by
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  rw [div_le_iff₀ hlog_pos]
  have h1 : (2 : ℝ) ^ n ≤ (Nat.lcmUpto n : ℝ) := by
    exact_mod_cast Chebyshev.two_pow_le_lcmUpto hn
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow, ← Chebyshev.psi_eq_log_lcmUpto] at h2
  have h3 := Chebyshev.psi_le_primeCounting_mul_log n
  linarith

/-- Quantitative small-prime valuation log bound used in Proposition 2.1:
`π(⌊N^{1/3}⌋) * log(N * log_2(N) + 1) ≤ 65 * N^{1/3}` for all `N ≥ 1`. -/
theorem small_primes_log_bound (N : ℕ) :
    (Nat.primeCounting (natCbrt N) : ℝ) *
      Real.log (((N * Nat.log 2 N + 1 : ℕ) : ℝ)) ≤ 65 * (N : ℝ) ^ (1 / 3 : ℝ) := by
  set m := natCbrt N
  by_cases hm : m ≤ 1
  · have hpi : Nat.primeCounting m = 0 := by
      rw [primeCounting_eq_card_primesLE]
      simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p hp
      have hp1 := (Finset.mem_Icc.mp hp).2
      intro hpp
      linarith [hpp.two_le]
    rw [hpi]
    simp only [Nat.cast_zero, zero_mul]
    positivity
  · push Not at hm
    have hm2 : 2 ≤ m := hm
    have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    have hpi := primeCounting_le_five_mul_div_log hm2
    have hN_lt : N < (m + 1) ^ 3 := lt_succ_natCbrt_pow_three N
    have hN_le : N ≤ 8 * m ^ 3 := by
      have : m + 1 ≤ 2 * m := by omega
      calc N ≤ (m + 1) ^ 3 := hN_lt.le
        _ ≤ (2 * m) ^ 3 := Nat.pow_le_pow_left this 3
        _ = 8 * m ^ 3 := by ring
    have harg_le : N * Nat.log 2 N + 1 ≤ m ^ 13 := by
      have hlogN : Nat.log 2 N ≤ N := Nat.log_le_self 2 N
      have h1 : N * Nat.log 2 N + 1 ≤ 2 * N ^ 2 := by
        have hN1 : 1 ≤ N := by
          have := natCbrt_pow_three_le N
          nlinarith
        nlinarith
      have h2 : 2 * N ^ 2 ≤ 128 * m ^ 6 := by nlinarith
      have h3 : 128 ≤ m ^ 7 := by
        calc 128 = 2 ^ 7 := by norm_num
          _ ≤ m ^ 7 := Nat.pow_le_pow_left hm2 7
      have h4 : 128 * m ^ 6 ≤ m ^ 13 := by
        calc 128 * m ^ 6 ≤ m ^ 7 * m ^ 6 := Nat.mul_le_mul_right _ h3
          _ = m ^ 13 := by ring
      omega
    have hlog_le : Real.log (((N * Nat.log 2 N + 1 : ℕ) : ℝ)) ≤ 13 * Real.log (m : ℝ) := by
      have h := Real.log_le_log (by positivity) (by exact_mod_cast harg_le :
        ((N * Nat.log 2 N + 1 : ℕ) : ℝ) ≤ (m : ℝ) ^ 13)
      rw [Real.log_pow] at h
      simpa using h
    have hm_rpow : (m : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := natCbrt_le_rpow N
    have hstep1 : (Nat.primeCounting m : ℝ) *
        Real.log (((N * Nat.log 2 N + 1 : ℕ) : ℝ)) ≤
        (5 * (m : ℝ) / Real.log (m : ℝ)) * (13 * Real.log (m : ℝ)) := by
      have hlog_nonneg : 0 ≤ Real.log (((N * Nat.log 2 N + 1 : ℕ) : ℝ)) :=
        Real.log_nonneg (by exact_mod_cast Nat.succ_pos _)
      exact mul_le_mul hpi hlog_le hlog_nonneg (by positivity)
    have hstep2 : (5 * (m : ℝ) / Real.log (m : ℝ)) * (13 * Real.log (m : ℝ)) = 65 * (m : ℝ) := by
      field_simp [hlogm_pos.ne']
      ring
    linarith

lemma isLittleO_five_twelfths_sqrt_div_log :
    (fun N : ℕ => (N : ℝ) ^ (5 / 12 : ℝ)) =o[atTop]
      (fun N : ℕ => (N : ℝ) ^ (1 / 2 : ℝ) / Real.log (N : ℝ)) := by
  have h0 : (fun x : ℝ => Real.log x) =o[atTop] (fun x : ℝ => x ^ (1 / 12 : ℝ)) :=
    isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 12)
  have h1 : (fun N : ℕ => Real.log (N : ℝ)) =o[atTop]
      (fun N : ℕ => (N : ℝ) ^ (1 / 12 : ℝ)) :=
    h0.comp_tendsto tendsto_natCast_atTop_atTop
  rw [Asymptotics.isLittleO_iff] at h1 ⊢
  intro c hc
  filter_upwards [h1 hc, eventually_ge_atTop (2 : ℕ)] with N hN hN2
  have hN_pos : (0 : ℝ) < N := by positivity
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN2)
  have hrp12_pos : 0 < (N : ℝ) ^ (1 / 12 : ℝ) := Real.rpow_pos_of_pos hN_pos _
  have hrp512_pos : 0 < (N : ℝ) ^ (5 / 12 : ℝ) := Real.rpow_pos_of_pos hN_pos _
  have hrp12_split : (N : ℝ) ^ (5 / 12 : ℝ) * (N : ℝ) ^ (1 / 12 : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hN_pos]
    norm_num
  rw [Real.norm_of_nonneg hlog_pos.le, Real.norm_of_nonneg hrp12_pos.le] at hN
  rw [Real.norm_of_nonneg hrp512_pos.le, Real.norm_of_nonneg (div_pos (Real.rpow_pos_of_pos hN_pos _) hlog_pos).le]
  rw [mul_div_assoc', le_div_iff₀ hlog_pos]
  calc (N : ℝ) ^ (5 / 12 : ℝ) * Real.log (N : ℝ)
      ≤ (N : ℝ) ^ (5 / 12 : ℝ) * (c * (N : ℝ) ^ (1 / 12 : ℝ)) := by gcongr
    _ = c * ((N : ℝ) ^ (5 / 12 : ℝ) * (N : ℝ) ^ (1 / 12 : ℝ)) := by ring
    _ = c * (N : ℝ) ^ (1 / 2 : ℝ) := by rw [hrp12_split]

lemma isLittleO_five_twelfths_primeCounting_sqrt :
    (fun N : ℕ => (N : ℝ) ^ (5 / 12 : ℝ)) =o[atTop]
      (fun N : ℕ => (Nat.primeCounting (Nat.sqrt N) : ℝ)) := by
  refine isLittleO_five_twelfths_sqrt_div_log.trans_isBigO ?_
  rw [Asymptotics.isBigO_iff]
  refine ⟨4 / Real.log 2, ?_⟩
  filter_upwards [eventually_ge_atTop (49 : ℕ)] with N hN
  have hsqrt7 : 7 ≤ Nat.sqrt N := by
    exact Nat.le_sqrt.mpr (by omega)
  have hsqrt_ge : (N : ℝ) ^ (1 / 2 : ℝ) / 2 ≤ (Nat.sqrt N : ℝ) := by
    have hlt : N ≤ (Nat.sqrt N + 1) ^ 2 := by
      have := Nat.lt_succ_sqrt N
      rw [sq]
      exact this.le
    have hlt_r : (N : ℝ) ≤ ((Nat.sqrt N + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hlt
    have hs : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (Nat.sqrt N : ℝ) + 1 := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_iff.mpr ⟨by positivity, by push_cast at hlt_r; exact hlt_r⟩
    have h1 : (1 : ℝ) ≤ (Nat.sqrt N : ℝ) := by exact_mod_cast (by omega : 1 ≤ Nat.sqrt N)
    linarith
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlog_sqrt_pos : 0 < Real.log (Nat.sqrt N : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < Nat.sqrt N))
  have hlog_sqrt_le : Real.log (Nat.sqrt N : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.sqrt_le_self N)
  have hlow := primeCounting_ge_log2_mul_div_log hsqrt7
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hlow2 : Real.log 2 / 2 * ((N : ℝ) ^ (1 / 2 : ℝ) / Real.log (N : ℝ)) ≤
      (Nat.primeCounting (Nat.sqrt N) : ℝ) := by
    calc Real.log 2 / 2 * ((N : ℝ) ^ (1 / 2 : ℝ) / Real.log (N : ℝ))
        = Real.log 2 * ((N : ℝ) ^ (1 / 2 : ℝ) / 2) / Real.log (N : ℝ) := by ring
      _ ≤ Real.log 2 * (Nat.sqrt N : ℝ) / Real.log (N : ℝ) := by gcongr
      _ ≤ Real.log 2 * (Nat.sqrt N : ℝ) / Real.log (Nat.sqrt N : ℝ) := by
          gcongr
      _ ≤ (Nat.primeCounting (Nat.sqrt N) : ℝ) := hlow
  have hpos : 0 < Real.log 2 := hlog2_pos
  calc (N : ℝ) ^ (1 / 2 : ℝ) / Real.log (N : ℝ)
      = (2 / Real.log 2) * (Real.log 2 / 2 * ((N : ℝ) ^ (1 / 2 : ℝ) / Real.log (N : ℝ))) := by
        field_simp [hpos.ne']
    _ ≤ (2 / Real.log 2) * (Nat.primeCounting (Nat.sqrt N) : ℝ) := by gcongr
    _ ≤ (4 / Real.log 2) * (Nat.primeCounting (Nat.sqrt N) : ℝ) := by
        have : 2 / Real.log 2 ≤ 4 / Real.log 2 := by gcongr; norm_num
        gcongr

end Erdos795
