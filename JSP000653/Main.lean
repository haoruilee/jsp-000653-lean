module

public import JSP000653.CycleRemoval

/-!
# Main Theorems for Erdős Problem #795 (JSP-000653)

Clean-room pure-Mathlib formalization of Rushil Raghavan,
*"Sharp Bounds for Sets with Distinct Subset Products"* (`arXiv:2501.02695v2`):
- `raghavan_theorem_1_5`: `|A| ≤ π(N) + (1/2) π(⌊√N⌋) + (1/2) |Psq A| + O(N^{5/12})`
- `raghavan_squarefree`: `h(N) ≤ π(N) + (1/2) π(⌊√N⌋) + O(N^{5/12})`
- `raghavan_theorem_1_3`: `|g(N) - (π(N) + π(⌊√N⌋))| ≤ C · N^{5/12}`
- `erdos_795`: `g(N) - (π(N) + π(⌊√N⌋)) =o[atTop] (√N / log N)`
- `raghavan_question_1_2`: `g(N) - (π(N) + π(⌊√N⌋)) =o[atTop] π(⌊√N⌋)`
-/

@[expose] public section

open Filter Asymptotics

namespace Erdos795

/-- Existence of a threshold `N₀ ≥ 49` where `5 ≤ natRoot12 N` and
`16 * (Nat.log 2 (N + 1) + 1) ≤ natRoot12 N`. -/
private lemma exists_large_threshold :
    ∃ N₀ : ℕ, 49 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      5 ≤ natRoot12 N ∧ 16 * (Nat.log 2 (N + 1) + 1) ≤ natRoot12 N := by
  have hlog_o : (fun x : ℝ => Real.log x) =o[atTop] (fun x : ℝ => x ^ (1 / 12 : ℝ)) :=
    isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 12)
  have hsmall : ∀ᶠ N : ℕ in atTop,
      Real.log (N : ℝ) ≤ (Real.log 2 / 128) * (N : ℝ) ^ (1 / 12 : ℝ) := by
    have hc : (0 : ℝ) < Real.log 2 / 128 := by positivity [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    have h := (hlog_o.comp_tendsto tendsto_natCast_atTop_atTop).def hc
    filter_upwards [h, eventually_ge_atTop (2 : ℕ)] with N hN hN2
    have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    have hrp_nn : 0 ≤ (N : ℝ) ^ (1 / 12 : ℝ) := by positivity
    dsimp only [Function.comp_apply] at hN
    rw [Real.norm_eq_abs, abs_of_nonneg hlog_nn, Real.norm_eq_abs, abs_of_nonneg hrp_nn] at hN
    exact hN
  have hN_big : ∀ᶠ N : ℕ in atTop, 5 ^ 12 ≤ N ∧ 64 ≤ (N : ℝ) ^ (1 / 12 : ℝ) := by
    have hrp : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 12 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 12)).comp tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop (5 ^ 12), hrp.eventually_ge_atTop 64] with N h1 h2
    exact ⟨h1, h2⟩
  rcases (eventually_atTop.mp (hsmall.and (hN_big.and (eventually_ge_atTop (49 : ℕ))))) with
    ⟨N₀, hN₀⟩
  refine ⟨max N₀ 49, le_max_right _ _, fun N hN => ?_⟩
  have ⟨hs, ⟨h5, h64⟩, h49⟩ := hN₀ N ((le_max_left _ _).trans hN)
  have hL5 : 5 ≤ natRoot12 N := by
    have hbdd : BddAbove {m : ℕ | m ^ 12 ≤ N} :=
      ⟨N, fun m hm => by
        by_contra hlt; push Not at hlt
        have : m ≤ m ^ 12 := Nat.le_self_pow (by norm_num : 12 ≠ 0) m
        exact absurd (this.trans hm) (not_le_of_gt hlt)⟩
    exact le_csSup hbdd h5
  refine ⟨hL5, ?_⟩
  -- Bound Nat.log 2 (N + 1) ≤ Real.log (2 * N) / Real.log 2 ≤ 2 * Real.log N / Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_nat : (Nat.log 2 (N + 1) : ℝ) ≤ 2 * Real.log (N : ℝ) / Real.log 2 := by
    have hpow : (2 : ℝ) ^ Nat.log 2 (N + 1) ≤ ((N + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : N + 1 ≠ 0)
    have hle_N2 : ((N + 1 : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by
      have : N + 1 ≤ N ^ 2 := by nlinarith
      exact_mod_cast this
    have hlg := Real.log_le_log (by positivity) (hpow.trans hle_N2)
    rw [Real.log_pow, Real.log_pow] at hlg
    rw [le_div_iff₀ hlog2_pos]
    push_cast at hlg ⊢
    linarith
  have h1_le : (1 : ℝ) ≤ (1 / 64 : ℝ) * (N : ℝ) ^ (1 / 12 : ℝ) := by linarith
  have hsum : 16 * ((Nat.log 2 (N + 1) : ℝ) + 1) ≤ (N : ℝ) ^ (1 / 12 : ℝ) / 2 := by
    have hterm : 16 * (2 * Real.log (N : ℝ) / Real.log 2) ≤ (N : ℝ) ^ (1 / 12 : ℝ) / 4 := by
      rw [mul_div_assoc', div_le_iff₀ hlog2_pos]
      linarith
    linarith
  have hrp_le : (N : ℝ) ^ (1 / 12 : ℝ) / 2 ≤ (natRoot12 N : ℝ) := by
    have := rpow_one_twelfth_le_two_mul_natRoot12 (by omega : 1 ≤ N)
    linarith
  have hfinal : ((16 * (Nat.log 2 (N + 1) + 1) : ℕ) : ℝ) ≤ (natRoot12 N : ℝ) := by
    push_cast; linarith
  exact_mod_cast hfinal

/-- Removing vertices `Plarge \ Q` (each of degree `≤ 1`) from `G₃` leaves an
induced subgraph `G'` on `Unit ⊕ Pmed N ⊕ Q` with at most `|Plarge| - |Q|`
edges lost and no cycles of length `≤ L`. -/
private lemma remove_low_deg_large {N L : ℕ}
    {G₃ : SimpleGraph (GVert N)} [DecidableRel G₃.Adj]
    (hno_cyc : ¬ HasCycleLe G₃ L) :
    let Q := (Plarge N).attach.filter (fun p =>
      2 ≤ G₃.degree (.inr ⟨p.1, Finset.mem_union_right _ p.2⟩))
    ∃ (S : Finset (GVert N)),
      S.card = (Pmed N).card + 1 + Q.card ∧
      ¬ HasCycleLe (G₃.induce (S : Set (GVert N))) L ∧
      G₃.edgeFinset.card ≤
        (G₃.induce (S : Set (GVert N))).edgeFinset.card + ((Plarge N).card - Q.card) := by
  intro Q
  let low : Finset (GVert N) :=
    ((Plarge N).attach.filter (fun p =>
      G₃.degree (.inr ⟨p.1, Finset.mem_union_right _ p.2⟩) < 2)).image
      (fun p => Sum.inr ⟨p.1, Finset.mem_union_right _ p.2⟩)
  let S : Finset (GVert N) := Finset.univ \ low
  have hlow_card : low.card = (Plarge N).card - Q.card := by
    have hinj_low : Function.Injective (fun p : Plarge N =>
        (Sum.inr ⟨p.1, Finset.mem_union_right _ p.2⟩ : GVert N)) := by
      intro a b h
      exact Subtype.ext (congr_arg (fun x : PmedLarge N => x.1) (by injection h))
    have hcard_eq : low.card = ((Plarge N).attach.filter (fun p =>
        G₃.degree (.inr ⟨p.1, Finset.mem_union_right _ p.2⟩) < 2)).card :=
      Finset.card_image_of_injective _ hinj_low
    rw [hcard_eq]
    have hsum := Finset.card_filter_add_card_filter_not (s := (Plarge N).attach)
      (p := fun p => 2 ≤ G₃.degree (.inr ⟨p.1, Finset.mem_union_right _ p.2⟩))
    have hnot : (Plarge N).attach.filter (fun p =>
        ¬ 2 ≤ G₃.degree (.inr ⟨p.1, Finset.mem_union_right _ p.2⟩)) =
        (Plarge N).attach.filter (fun p =>
          G₃.degree (.inr ⟨p.1, Finset.mem_union_right _ p.2⟩) < 2) := by
      ext p; simp [not_le]
    rw [hnot, Finset.card_attach] at hsum
    change Q.card + _ = (Plarge N).card at hsum
    omega
  have hV_card : Fintype.card (GVert N) = (Pmed N).card + 1 + (Plarge N).card := by
    have hp : (PmedLarge N).card = (Pmed N).card + (Plarge N).card :=
      Finset.card_union_of_disjoint (Pmed_disjoint_Plarge N)
    simp only [GVert, Fintype.card_sum, Fintype.card_unit, Fintype.card_coe, hp]
    omega
  have hS_card : S.card = (Pmed N).card + 1 + Q.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hV_card, hlow_card]
    have hQ_le : Q.card ≤ (Plarge N).card := by
      calc Q.card ≤ (Plarge N).attach.card := Finset.card_filter_le _ _
        _ = (Plarge N).card := Finset.card_attach
    omega
  refine ⟨S, hS_card, ?_, ?_⟩
  · rintro ⟨u, w, hc, hl⟩
    let f := (SimpleGraph.Embedding.induce (G := G₃) (S : Set (GVert N))).toHom
    exact hno_cyc ⟨f u, w.map f,
      hc.map (SimpleGraph.Embedding.induce (G := G₃) (S : Set (GVert N))).injective,
      (SimpleGraph.Walk.length_map f w).trans_le hl⟩
  · let E_S := (G₃.induce (S : Set (GVert N))).edgeFinset.image (Sym2.map Subtype.val)
    let E_low := low.biUnion (fun v => G₃.incidenceFinset v)
    have hsub : G₃.edgeFinset ⊆ E_S ∪ E_low := by
      intro e he
      induction e using Sym2.ind with | _ a b =>
      by_cases ha : a ∈ low
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, ha,
          by rw [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet]
             exact ⟨SimpleGraph.mem_edgeFinset.mp he, by simp⟩⟩)
      · by_cases hb : b ∈ low
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b, hb,
            by rw [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet]
               exact ⟨SimpleGraph.mem_edgeFinset.mp he, by simp⟩⟩)
        · refine Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨s(⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩,
               ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩⟩), ?_, rfl⟩)
          simpa [SimpleGraph.mem_edgeFinset] using he
    have hE_S_card : E_S.card = (G₃.induce (S : Set (GVert N))).edgeFinset.card :=
      Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
    have hE_low_le : E_low.card ≤ low.card := by
      calc E_low.card ≤ ∑ v ∈ low, (G₃.incidenceFinset v).card := Finset.card_biUnion_le
        _ ≤ ∑ _v ∈ low, 1 := Finset.sum_le_sum (fun v hv => by
            rw [SimpleGraph.card_incidenceFinset_eq_degree]
            rcases Finset.mem_image.mp hv with ⟨p, hp, rfl⟩
            have := (Finset.mem_filter.mp hp).2
            omega)
        _ = low.card := by simp
    calc G₃.edgeFinset.card ≤ (E_S ∪ E_low).card := Finset.card_le_card hsub
      _ ≤ E_S.card + E_low.card := Finset.card_union_le _ _
      _ ≤ (G₃.induce (S : Set (GVert N))).edgeFinset.card + low.card := by omega
      _ = _ := by rw [hlow_card]

/-- Bound `c * (|Pmed N| + 1) ≤ (32 * 4 / log 2) * 21 * N^{5/12}` for `N ≥ 49`. -/
private lemma c_mul_Pmed_bound {N : ℕ} (hN49 : 49 ≤ N) (_hL5 : 5 ≤ natRoot12 N) :
    (16 * ((Nat.log 2 (N + 1) + 1 : ℕ) : ℝ) / (natRoot12 N : ℝ)) * ((Pmed N).card + 1 : ℝ) ≤
      (32 * (4 / Real.log 2)) * 21 * (N : ℝ) ^ (5 / 12 : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hc_le : 16 * ((Nat.log 2 (N + 1) + 1 : ℕ) : ℝ) / (natRoot12 N : ℝ) ≤
      32 * (4 / Real.log 2) * Real.log (N : ℝ) / (N : ℝ) ^ (1 / 12 : ℝ) := by
    have hL_ge : (N : ℝ) ^ (1 / 12 : ℝ) / 2 ≤ (natRoot12 N : ℝ) := by
      have := rpow_one_twelfth_le_two_mul_natRoot12 (by omega : 1 ≤ N); linarith
    have hlog_nat : ((Nat.log 2 (N + 1) + 1 : ℕ) : ℝ) ≤ (4 / Real.log 2) * Real.log (N : ℝ) := by
      have hpow : (2 : ℝ) ^ Nat.log 2 (N + 1) ≤ ((N + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : N + 1 ≠ 0)
      have hle_N2 : ((N + 1 : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by
        have : N + 1 ≤ N ^ 2 := by nlinarith
        exact_mod_cast this
      have hlg := Real.log_le_log (by positivity) (hpow.trans hle_N2)
      rw [Real.log_pow, Real.log_pow] at hlg
      have hlogN_ge : Real.log 2 ≤ Real.log (N : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ N))
      have h1 : (Nat.log 2 (N + 1) : ℝ) * Real.log 2 ≤ 2 * Real.log (N : ℝ) := by
        push_cast at hlg; linarith
      have h2 : ((Nat.log 2 (N + 1) + 1 : ℕ) : ℝ) * Real.log 2 ≤ 4 * Real.log (N : ℝ) := by
        push_cast; linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]; exact h2
    have hnum_le : 16 * ((Nat.log 2 (N + 1) + 1 : ℕ) : ℝ) ≤
        16 * ((4 / Real.log 2) * Real.log (N : ℝ)) := by linarith
    calc 16 * ((Nat.log 2 (N + 1) + 1 : ℕ) : ℝ) / (natRoot12 N : ℝ)
        ≤ 16 * ((4 / Real.log 2) * Real.log (N : ℝ)) / ((N : ℝ) ^ (1 / 12 : ℝ) / 2) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hL_ge
      _ = 32 * (4 / Real.log 2) * Real.log (N : ℝ) / (N : ℝ) ^ (1 / 12 : ℝ) := by ring
  have hpm_le : ((Pmed N).card + 1 : ℝ) ≤ 21 * (N : ℝ) ^ (1 / 2 : ℝ) / Real.log (N : ℝ) := by
    have hsq7 : 7 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
    have hsq2 : 2 ≤ Nat.sqrt N := by omega
    have hpi := primeCounting_le_five_mul_div_log hsq2
    have hsq_le : (Nat.sqrt N : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' N)
    have hlog_sq : Real.log (N : ℝ) / 4 ≤ Real.log (Nat.sqrt N : ℝ) := by
      have hN_le : (N : ℝ) ≤ ((Nat.sqrt N + 1 : ℕ) : ℝ) ^ 2 := by
        have : N ≤ (Nat.sqrt N + 1) ^ 2 := by rw [sq]; exact (Nat.lt_succ_sqrt N).le
        exact_mod_cast this
      have hle2 : ((Nat.sqrt N + 1 : ℕ) : ℝ) ≤ (Nat.sqrt N : ℝ) ^ 2 := by
        have : Nat.sqrt N + 1 ≤ (Nat.sqrt N) ^ 2 := by nlinarith
        exact_mod_cast this
      have hN_le4 : (N : ℝ) ≤ (Nat.sqrt N : ℝ) ^ 4 := by
        calc (N : ℝ) ≤ ((Nat.sqrt N + 1 : ℕ) : ℝ) ^ 2 := hN_le
          _ ≤ ((Nat.sqrt N : ℝ) ^ 2) ^ 2 := by gcongr
          _ = (Nat.sqrt N : ℝ) ^ 4 := by ring
      have hlg := Real.log_le_log (by positivity) hN_le4
      rw [Real.log_pow] at hlg; push_cast at hlg; linarith
    have hpm_r : ((Pmed N).card : ℝ) ≤ 20 * (N : ℝ) ^ (1 / 2 : ℝ) / Real.log (N : ℝ) := by
      calc ((Pmed N).card : ℝ)
          ≤ (Nat.primeCounting (Nat.sqrt N) : ℝ) := by
            exact_mod_cast card_Pmed_le_primeCounting_sqrt N
        _ ≤ 5 * (Nat.sqrt N : ℝ) / Real.log (Nat.sqrt N : ℝ) := hpi
        _ ≤ 5 * (N : ℝ) ^ (1 / 2 : ℝ) / (Real.log (N : ℝ) / 4) :=
            div_le_div₀ (by positivity) (by gcongr) (by positivity) hlog_sq
        _ = 20 * (N : ℝ) ^ (1 / 2 : ℝ) / Real.log (N : ℝ) := by ring
    have h1_le : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) / Real.log (N : ℝ) := by
      rw [le_div_iff₀ hlogN_pos, one_mul]
      have hlg : Real.log (N : ℝ) = 2 * Real.log ((N : ℝ) ^ (1 / 2 : ℝ)) := by
        rw [Real.log_rpow (by positivity)]; ring
      have hsub2 : Real.log ((N : ℝ) ^ (1 / 2 : ℝ) / 2) ≤ (N : ℝ) ^ (1 / 2 : ℝ) / 2 - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div (by positivity) (by norm_num)] at hsub2
      linarith [Real.log_two_lt_d9]
    exact (add_le_add hpm_r h1_le).trans_eq (by ring)
  have hsplit_rp : (N : ℝ) ^ (1 / 2 : ℝ) / (N : ℝ) ^ (1 / 12 : ℝ) = (N : ℝ) ^ (5 / 12 : ℝ) := by
    rw [← Real.rpow_sub (by positivity : (0 : ℝ) < N)]; norm_num
  calc (16 * ((Nat.log 2 (N + 1) + 1 : ℕ) : ℝ) / (natRoot12 N : ℝ)) * ((Pmed N).card + 1 : ℝ)
      ≤ (32 * (4 / Real.log 2) * Real.log (N : ℝ) / (N : ℝ) ^ (1 / 12 : ℝ)) *
          (21 * (N : ℝ) ^ (1 / 2 : ℝ) / Real.log (N : ℝ)) :=
        mul_le_mul hc_le hpm_le (by positivity) (by positivity)
    _ = (32 * (4 / Real.log 2)) * 21 * ((N : ℝ) ^ (1 / 2 : ℝ) / (N : ℝ) ^ (1 / 12 : ℝ)) := by
        field_simp [hlogN_pos.ne']
    _ = (32 * (4 / Real.log 2)) * 21 * (N : ℝ) ^ (5 / 12 : ℝ) := by rw [hsplit_rp]

/-- Theorem 1.5 of Raghavan (arXiv:2501.02695v2):
`|A| ≤ π(N) + (1/2) π(⌊√N⌋) + (1/2) |Psq A| + C · N^{5/12}` for all `A ⊆ [1, N]`
with distinct subset products. -/
theorem raghavan_theorem_1_5 :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∀ A ⊆ Finset.Icc 1 N, HasDistinctSubsetProducts A →
      (A.card : ℝ) ≤ (Nat.primeCounting N : ℝ) +
        (1 / 2 : ℝ) * (Nat.primeCounting (Nat.sqrt N) : ℝ) +
        (1 / 2 : ℝ) * ((Psq N A).card : ℝ) +
        C * (N : ℝ) ^ (5 / 12 : ℝ) := by
  obtain ⟨N₀, hN₀49, hthresh⟩ := exists_large_threshold
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C_big : ℝ := 130 / Real.log 2 + 1 + 195 / Real.log 2 + 2 +
    3 * (32 * (4 / Real.log 2)) * 21
  let C : ℝ := max C_big (N₀ : ℝ)
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_right _ _), fun N A hA hd => ?_⟩
  by_cases hN0 : N = 0
  · subst hN0
    have hAe : A = ∅ := Finset.subset_empty.mp (by simpa using hA)
    simp [hAe]
  by_cases hsmall : N < N₀
  · have hcard : (A.card : ℝ) ≤ (N : ℝ) := by
      calc (A.card : ℝ) ≤ ((Finset.Icc 1 N).card : ℝ) := by exact_mod_cast Finset.card_le_card hA
        _ = (N : ℝ) := by simp
    have hN1 : (1 : ℝ) ≤ (N : ℝ) ^ (5 / 12 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
    have hN_le : (N : ℝ) ≤ C * (N : ℝ) ^ (5 / 12 : ℝ) := by
      have h1 : (N : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hsmall.le
      have h2 : (N₀ : ℝ) ≤ C := le_max_right _ _
      nlinarith
    have hnn : 0 ≤ (Nat.primeCounting N : ℝ) +
        (1 / 2 : ℝ) * (Nat.primeCounting (Nat.sqrt N) : ℝ) +
        (1 / 2 : ℝ) * ((Psq N A).card : ℝ) := by positivity
    linarith
  push Not at hsmall
  have ⟨hL5, hLlog⟩ := hthresh N hsmall
  have hN49 : 49 ≤ N := hN₀49.trans hsmall
  have hN1_r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  set L := natRoot12 N
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  let c : ℝ := 16 * ((Nat.log 2 (N + 1) + 1 : ℕ) : ℝ) / (L : ℝ)
  have hc_pos : 0 < c := by positivity
  have hc_le1 : c ≤ 1 := by
    rw [div_le_one hL_pos]; exact_mod_cast hLlog
  have hceil_bound : ∀ k : ℕ, k ≤ N + 1 →
      2 * (1 + Nat.ceil ((c + 1) / c) * Nat.log 2 k) + 1 ≤ L := by
    intro k hk
    have hs_le : (Nat.ceil ((c + 1) / c) : ℝ) ≤ 3 / c := by
      have h1 : (Nat.ceil ((c + 1) / c) : ℝ) ≤ (c + 1) / c + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have h2 : (c + 1) / c + 1 ≤ 3 / c := by
        rw [div_add_one hc_pos.ne', div_le_div_iff₀ hc_pos hc_pos]; nlinarith
      exact h1.trans h2
    have hlogk : (Nat.log 2 k : ℝ) ≤ ((Nat.log 2 (N + 1) + 1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.log_mono_right hk).trans (Nat.le_succ _)
    have hprod : (Nat.ceil ((c + 1) / c) : ℝ) * (Nat.log 2 k : ℝ) ≤ (3 / 16 : ℝ) * (L : ℝ) := by
      calc (Nat.ceil ((c + 1) / c) : ℝ) * (Nat.log 2 k : ℝ)
          ≤ (3 / c) * ((Nat.log 2 (N + 1) + 1 : ℕ) : ℝ) :=
            mul_le_mul hs_le hlogk (by positivity) (by positivity)
        _ = (3 / 16 : ℝ) * (L : ℝ) := by
            simp only [c]
            field_simp [hL_pos.ne', (by positivity : (0 : ℝ) < ((Nat.log 2 (N + 1) + 1 : ℕ) : ℝ)).ne']
    have htot : ((2 * (1 + Nat.ceil ((c + 1) / c) * Nat.log 2 k) + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by
      have hL5_r : (5 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL5
      push_cast; linarith
    exact_mod_cast htot
  -- Step 1: Corollary 2.3
  obtain ⟨A', hA'sub, hA'inj, hA'nz, hloss0⟩ := exists_injective_nonzero_subset hA hd
  have hA' : A' ⊆ Finset.Icc 1 N := hA'sub.trans hA
  have hd' : HasDistinctSubsetProducts A' := hasDistinctSubsetProducts_subset hA'sub hd
  -- Step 2: Section 2 cardinality decomposition
  have hcardA' := card_eq_edges_add_Psq hA' hA'inj hA'nz
  -- Step 3: Cycle removal (Cor 3.2, Lem 3.4, Lem 3.5)
  obtain ⟨G₁, hG₁le, hG₁_no_ev, hloss1⟩ := remove_even_circuits (L := L) hA' hd'
  obtain ⟨G₂, hG₂le, hG₂_no_sq, hloss2⟩ := remove_odd_cycles_sq hA' hd' hG₁le hG₁_no_ev
  have hG₂_no_ev : ¬ HasEvenCircuitLe G₂ (2 * L) := fun h =>
    hG₁_no_ev (hasEvenCircuitLe_mono hG₂le le_rfl h)
  obtain ⟨G₃, hG₃le, hG₃_no_cyc, hloss3⟩ := remove_odd_cycles_nonsq hA' (hG₂le.trans hG₁le) hG₂_no_ev hG₂_no_sq
  have hG₃_no_ev : ¬ HasEvenCircuitLe G₃ (2 * L) := fun h =>
    hG₂_no_ev (hasEvenCircuitLe_mono hG₃le le_rfl h)
  -- Step 4: Lemma 4.2 on G₃
  classical
  let Q := (Plarge N).attach.filter (fun p =>
    2 ≤ G₃.degree (.inr ⟨p.1, Finset.mem_union_right _ p.2⟩))
  have hPmed_le_N : (Pmed N).card ≤ N :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
  have hQ_bound : (Q.card : ℝ) ≤ (1 + c) * ((Pmed N).card + 1 : ℝ) :=
    large_deg_ge_two_bound hA' (hG₃le.trans (hG₂le.trans hG₁le)) hG₃_no_ev hc_pos
      (hceil_bound ((Pmed N).card + 1) (by omega))
  -- Step 5: Remove low-degree large primes, apply Lemma 4.1
  obtain ⟨S, hScard, hS_no_cyc, hE3_le⟩ := remove_low_deg_large (G₃ := G₃) hG₃_no_cyc
  have hQ_le_Pl : Q.card ≤ (Plarge N).card := by
    calc Q.card ≤ (Plarge N).attach.card := Finset.card_filter_le _ _
      _ = (Plarge N).card := Finset.card_attach
  have hS_le_N1 : S.card ≤ N + 1 := by
    have hsum := card_Pmed_add_Plarge N
    have hpi_le : Nat.primeCounting N ≤ N := by
      rw [← card_filter_prime_Icc]
      exact (Finset.card_filter_le _ _).trans (by simp)
    have hSc : S.card = (Pmed N).card + 1 + Q.card := by convert hScard
    omega
  have hE'_le : ((G₃.induce (S : Set (GVert N))).edgeFinset.card : ℝ) ≤ (1 + c) * (S.card : ℝ) := by
    by_contra hgt; push Not at hgt
    have hcardS : Fintype.card (S : Set (GVert N)) = S.card := Fintype.card_coe S
    have hcyc := exists_cycle_le_of_edges_ge (G₃.induce (S : Set (GVert N))) hc_pos
      (by rw [hcardS]; exact hgt.le) (by rw [hcardS, hScard]; omega)
    rw [hcardS] at hcyc
    exact hS_no_cyc (hasCycleLe_mono le_rfl (hceil_bound S.card hS_le_N1) hcyc)
  -- Step 6: Combine all inequalities in ℝ
  have hE3_bound : (G₃.edgeFinset.card : ℝ) ≤
      (Pmed N).card + (Plarge N).card + 1 + 3 * c * ((Pmed N).card + 1 : ℝ) := by
    have h1 : (G₃.edgeFinset.card : ℝ) ≤
        ((G₃.induce (S : Set (GVert N))).edgeFinset.card : ℝ) + ((Plarge N).card - Q.card : ℕ) :=
      by exact_mod_cast hE3_le
    have h2 : (((Plarge N).card - Q.card : ℕ) : ℝ) = (Plarge N).card - Q.card :=
      Nat.cast_sub hQ_le_Pl
    have h3 : (S.card : ℝ) = (Pmed N).card + 1 + Q.card := by
      have hSc : S.card = (Pmed N).card + 1 + Q.card := by convert hScard
      exact_mod_cast hSc
    have hQ2 : (Q.card : ℝ) ≤ 2 * ((Pmed N).card + 1 : ℝ) := by nlinarith only [hQ_bound, hc_le1]
    rw [h2] at h1; rw [h3] at hE'_le
    nlinarith only [h1, hE'_le, hQ_bound, hQ2, hc_pos, hc_le1]
  -- Step 7: Bound c * (|Pmed N| + 1) ≤ (32 * 4 / log 2) * 21 * N^{5/12}
  have hc_pm_bound : c * ((Pmed N).card + 1 : ℝ) ≤ (32 * (4 / Real.log 2)) * 21 * (N : ℝ) ^ (5 / 12 : ℝ) :=
    c_mul_Pmed_bound hN49 hL5
  -- Step 8: Sum all error terms and bound each by N^{5/12}
  have hrp13_le : (N : ℝ) ^ (1 / 3 : ℝ) ≤ (N : ℝ) ^ (5 / 12 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1_r (by norm_num)
  have h1_le_512 : (1 : ℝ) ≤ (N : ℝ) ^ (5 / 12 : ℝ) := Real.one_le_rpow hN1_r (by norm_num)
  have hL_rpow : (L : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) ≤ (N : ℝ) ^ (5 / 12 : ℝ) := by
    calc (L : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ)
        ≤ (N : ℝ) ^ (1 / 12 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) := by
          gcongr; exact natRoot12_le_rpow N
      _ = (N : ℝ) ^ (5 / 12 : ℝ) := by rw [← Real.rpow_add (by positivity)]; norm_num
  have hloss3_r : ((G₂.edgeFinset.card - G₃.edgeFinset.card : ℕ) : ℝ) ≤
      (1 / 2 : ℝ) * ((Pno N A').card : ℝ) + (1 / 2 : ℝ) := by
    have h : (2 : ℝ) * ((G₂.edgeFinset.card - G₃.edgeFinset.card : ℕ) : ℝ) ≤
        ((Pno N A').card : ℝ) + 1 := by exact_mod_cast hloss3
    linarith only [h]
  have hA_diff : (A.card : ℝ) ≤ (A'.card : ℝ) + ((A.card - A'.card : ℕ) : ℝ) := by
    have := Finset.card_le_card hA'sub
    exact_mod_cast (by omega : A.card ≤ A'.card + (A.card - A'.card))
  have hG_diff : ((primeGraph N A').edgeFinset.card : ℝ) ≤
      (G₁.edgeFinset.card : ℝ) + (((primeGraph N A').edgeFinset.card - G₁.edgeFinset.card : ℕ) : ℝ) := by
    exact_mod_cast (by omega : (primeGraph N A').edgeFinset.card ≤
      G₁.edgeFinset.card + ((primeGraph N A').edgeFinset.card - G₁.edgeFinset.card))
  have hG1_diff : (G₁.edgeFinset.card : ℝ) ≤
      (G₂.edgeFinset.card : ℝ) + ((G₁.edgeFinset.card - G₂.edgeFinset.card : ℕ) : ℝ) := by
    exact_mod_cast (by omega : G₁.edgeFinset.card ≤
      G₂.edgeFinset.card + (G₁.edgeFinset.card - G₂.edgeFinset.card))
  have hG2_diff : (G₂.edgeFinset.card : ℝ) ≤
      (G₃.edgeFinset.card : ℝ) + ((G₂.edgeFinset.card - G₃.edgeFinset.card : ℕ) : ℝ) := by
    exact_mod_cast (by omega : G₂.edgeFinset.card ≤
      G₃.edgeFinset.card + (G₂.edgeFinset.card - G₃.edgeFinset.card))
  have hPsq_mono : ((Psq N A').card : ℝ) ≤ ((Psq N A).card : ℝ) := by
    refine Nat.cast_le.mpr (Finset.card_le_card (fun p hp => ?_))
    rcases Finset.mem_filter.mp hp with ⟨hpm, hm, a, ha, hv⟩
    exact Finset.mem_filter.mpr ⟨hpm, hm, a, hA'sub ha, hv⟩
  have hP_split : ((Psq N A').card : ℝ) + ((Pno N A').card : ℝ) = ((Pmed N).card : ℝ) := by
    exact_mod_cast card_Psq_add_Pno N A'
  have hPmed_le : ((Pmed N).card : ℝ) ≤ (Nat.primeCounting (Nat.sqrt N) : ℝ) := by
    exact_mod_cast card_Pmed_le_primeCounting_sqrt N
  have hPml_le : ((Pmed N).card : ℝ) + ((Plarge N).card : ℝ) ≤ (Nat.primeCounting N : ℝ) := by
    exact_mod_cast card_Pmed_add_Plarge N
  have hcardA'_r : (A'.card : ℝ) = ((primeGraph N A').edgeFinset.card : ℝ) + ((Psq N A').card : ℝ) := by
    exact_mod_cast hcardA'
  have hC_ge : C_big ≤ C := le_max_left _ _
  have hloss12 :
      2 * (L : ℝ) * (65 / Real.log 2) * (N : ℝ) ^ (1 / 3 : ℝ) +
        (L : ℝ) * (65 / Real.log 2) * (N : ℝ) ^ (1 / 3 : ℝ) ≤
        (195 / Real.log 2) * (N : ℝ) ^ (5 / 12 : ℝ) := by
    have : 2 * (L : ℝ) * (65 / Real.log 2) * (N : ℝ) ^ (1 / 3 : ℝ) +
        (L : ℝ) * (65 / Real.log 2) * (N : ℝ) ^ (1 / 3 : ℝ) =
        (195 / Real.log 2) * ((L : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ)) := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left hL_rpow (by positivity)
  have hloss0' : (130 / Real.log 2) * (N : ℝ) ^ (1 / 3 : ℝ) + 1 ≤
      (130 / Real.log 2 + 1) * (N : ℝ) ^ (5 / 12 : ℝ) := by
    have := mul_le_mul_of_nonneg_left hrp13_le (by positivity : (0 : ℝ) ≤ 130 / Real.log 2)
    linarith only [this, h1_le_512]
  have hC_mul : C_big * (N : ℝ) ^ (5 / 12 : ℝ) ≤ C * (N : ℝ) ^ (5 / 12 : ℝ) :=
    mul_le_mul_of_nonneg_right hC_ge (by positivity)
  dsimp only [C_big] at hC_mul
  linarith only [hA_diff, hloss0, hloss0', hcardA'_r, hG_diff, hloss1, hG1_diff, hloss2,
    hloss12, hG2_diff, hloss3_r, hE3_bound, h1_le_512, hc_pm_bound, hP_split, hPsq_mono,
    hPmed_le, hPml_le, hC_mul]

/-- Theorem 1.6 of Raghavan (arXiv:2501.02695v2): for squarefree `A ⊆ [1, N]`
with distinct subset products, `|A| ≤ π(N) + (1/2) π(⌊√N⌋) + C · N^{5/12}`. -/
theorem raghavan_squarefree :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∀ A ⊆ Finset.Icc 1 N,
      (∀ a ∈ A, Squarefree a) → HasDistinctSubsetProducts A →
      (A.card : ℝ) ≤ (Nat.primeCounting N : ℝ) +
        (1 / 2 : ℝ) * (Nat.primeCounting (Nat.sqrt N) : ℝ) +
        C * (N : ℝ) ^ (5 / 12 : ℝ) := by
  obtain ⟨C, hC, h⟩ := raghavan_theorem_1_5
  refine ⟨C, hC, fun N A hA hsf hd => ?_⟩
  have hPsq_empty : Psq N A = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨hp_med, a, ha, hv⟩
    have hpp : p.Prime := (Finset.mem_filter.mp hp_med).2.1
    have h2 : a.factorization p = 2 := by
      have := congr_fun hv ⟨p, Finset.mem_union_left _ hp_med⟩
      simpa [VmedLarge, Pi.single_eq_same] using this
    have hd2 : p * p ∣ a := by
      have hord := Nat.ordProj_dvd a p
      rw [h2, pow_two] at hord
      exact hord
    exact hpp.not_isUnit (hsf a ha p hd2)
  have hmain := h N A hA hd
  simpa [hPsq_empty] using hmain

/-- Theorem 1.3 of Raghavan (arXiv:2501.02695v2):
`|g(N) - (π(N) + π(⌊√N⌋))| ≤ C · N^{5/12}` for all `N : ℕ`. -/
theorem raghavan_theorem_1_3 :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      |(maxDistinctSubsetProducts N : ℝ) -
        ((Nat.primeCounting N : ℝ) + (Nat.primeCounting (Nat.sqrt N) : ℝ))| ≤
        C * (N : ℝ) ^ (5 / 12 : ℝ) := by
  obtain ⟨C, hC, h⟩ := raghavan_theorem_1_5
  refine ⟨C, hC, fun N => ?_⟩
  have hlow : (Nat.primeCounting N : ℝ) + (Nat.primeCounting (Nat.sqrt N) : ℝ) ≤
      (maxDistinctSubsetProducts N : ℝ) := by
    exact_mod_cast example_1_1_lower_bound N
  obtain ⟨A, hA, hd, hcard⟩ := exists_maxDistinctSubsetProducts N
  have hup := h N A hA hd
  rw [hcard] at hup
  have hPsq_le : ((Psq N A).card : ℝ) ≤ (Nat.primeCounting (Nat.sqrt N) : ℝ) := by
    have : (Psq N A).card ≤ (Pmed N).card := Finset.card_le_card (Finset.filter_subset _ _)
    exact_mod_cast this.trans (card_Pmed_le_primeCounting_sqrt N)
  rw [abs_of_nonneg (sub_nonneg.mpr hlow)]
  linarith

/-- Erdős Problem #795 (`https://www.erdosproblems.com/795`):
`g(N) = π(N) + π(⌊√N⌋) + o(√N / log N)`. -/
theorem erdos_795 :
    (fun N : ℕ => (maxDistinctSubsetProducts N : ℝ) -
      ((Nat.primeCounting N : ℝ) + (Nat.primeCounting (Nat.sqrt N) : ℝ))) =o[atTop]
    (fun N : ℕ => (N : ℝ) ^ (1 / 2 : ℝ) / Real.log (N : ℝ)) := by
  obtain ⟨C, hC, h⟩ := raghavan_theorem_1_3
  refine (Asymptotics.isBigO_iff.mpr ⟨C, Eventually.of_forall (fun N => ?_)⟩).trans_isLittleO
    isLittleO_five_twelfths_sqrt_div_log
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  exact h N

/-- Question 1.2 of Raghavan (arXiv:2501.02695v2):
`g(N) = π(N) + π(⌊√N⌋) + o(π(⌊√N⌋))`. -/
theorem raghavan_question_1_2 :
    (fun N : ℕ => (maxDistinctSubsetProducts N : ℝ) -
      ((Nat.primeCounting N : ℝ) + (Nat.primeCounting (Nat.sqrt N) : ℝ))) =o[atTop]
    (fun N : ℕ => (Nat.primeCounting (Nat.sqrt N) : ℝ)) := by
  obtain ⟨C, hC, h⟩ := raghavan_theorem_1_3
  refine (Asymptotics.isBigO_iff.mpr ⟨C, Eventually.of_forall (fun N => ?_)⟩).trans_isLittleO
    isLittleO_five_twelfths_primeCounting_sqrt
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  exact h N

end Erdos795
