module

public import JSP000653.SmallPrimes
public import JSP000653.GraphGirth

/-!
# Prime Factorization Graph and Cycle Removal (Sections 2–4)

Implements:
- The prime factorization graph `primeGraph N A'` on `Unit ⊕ PmedLarge N`.
- Cardinality decomposition `A'.card = |E(G)| + |Psq A'|`.
- Corollary 3.2 (`remove_even_circuits`): delete `O(N^{5/12})` edges to remove
  all even circuits of length `≤ 2 * L`.
- Lemma 3.4 (`remove_odd_cycles_sq`): delete `O(N^{5/12})` edges to remove all
  odd cycles of length `≤ L` containing a vertex of `Psq A'`.
- Lemma 3.5 (`remove_odd_cycles_nonsq`): delete at most `(|Pno| + 1) / 2` edges
  to remove all cycles of length `≤ L`.
- Lemma 4.2 (`large_deg_ge_two_bound`): bound `|Q|` (large primes of degree
  `≥ 2`) via edge contraction onto `Unit ⊕ Pmed N` and `exists_cycle_le_of_edges_ge`.
-/

@[expose] public section

open scoped BigOperators Classical

namespace Erdos795

/-- Vertex type of the prime factorization graph: `inl ()` represents `1`,
and `inr p` represents the prime `p ∈ PmedLarge N`. -/
abbrev GVert (N : ℕ) := Unit ⊕ PmedLarge N

/-- Basis vector of a graph vertex in `PmedLarge N → ℕ`. -/
def vertVec {N : ℕ} : GVert N → (PmedLarge N → ℕ)
  | .inl () => 0
  | .inr p => Pi.single p 1

/-- Valuation vector associated to an undirected pair of vertices. -/
def edgeVec {N : ℕ} : Sym2 (GVert N) → (PmedLarge N → ℕ) :=
  Sym2.lift ⟨fun u v => vertVec u + vertVec v, fun _ _ => add_comm _ _⟩

lemma edgeVec_mk {N : ℕ} (u v : GVert N) : edgeVec s(u, v) = vertVec u + vertVec v := rfl

lemma edgeVec_inj_offDiag {N : ℕ} {e₁ e₂ : Sym2 (GVert N)}
    (h₁ : ¬ e₁.IsDiag) (h₂ : ¬ e₂.IsDiag) (heq : edgeVec e₁ = edgeVec e₂) :
    e₁ = e₂ := by
  induction e₁ using Sym2.ind with | _ u₁ v₁ =>
  induction e₂ using Sym2.ind with | _ u₂ v₂ =>
  have h₁' : u₁ ≠ v₁ := fun h => h₁ (by subst h; exact Sym2.mk_isDiag_iff.mpr rfl)
  have h₂' : u₂ ≠ v₂ := fun h => h₂ (by subst h; exact Sym2.mk_isDiag_iff.mpr rfl)
  change vertVec u₁ + vertVec v₁ = vertVec u₂ + vertVec v₂ at heq
  have hval : ∀ (u v : GVert N) (p : PmedLarge N),
      (vertVec u + vertVec v) p = (if u = .inr p then 1 else 0) + (if v = .inr p then 1 else 0) := by
    intro u v p
    simp only [Pi.add_apply]
    congr 1
    · cases u with
      | inl _ => simp [vertVec]
      | inr q =>
        by_cases h : q = p
        · subst h; simp [vertVec]
        · simp [vertVec, h]
    · cases v with
      | inl _ => simp [vertVec]
      | inr q =>
        by_cases h : q = p
        · subst h; simp [vertVec]
        · simp [vertVec, h]
  have hmem : ∀ (p : PmedLarge N),
      (u₁ = .inr p ∨ v₁ = .inr p) ↔ (u₂ = .inr p ∨ v₂ = .inr p) := by
    intro p
    have hp := congr_fun heq p
    rw [hval u₁ v₁ p, hval u₂ v₂ p] at hp
    by_cases a1 : u₁ = .inr p <;> by_cases b1 : v₁ = .inr p <;>
      by_cases a2 : u₂ = .inr p <;> by_cases b2 : v₂ = .inr p <;>
      simp [a1, b1, a2, b2] at hp ⊢
  cases u₁ with
  | inl _ =>
    have hv₁_eq : ∃ p, v₁ = .inr p := by
      cases v₁ with
      | inl _ => exact absurd rfl h₁'
      | inr p => exact ⟨p, rfl⟩
    rcases hv₁_eq with ⟨p, rfl⟩
    have hsum : ∀ q : PmedLarge N, q ≠ p → ¬ (u₂ = .inr q ∨ v₂ = .inr q) := fun q hq => by
      rw [← hmem q]; simp [hq.symm]
    have hpin : u₂ = .inr p ∨ v₂ = .inr p := (hmem p).mp (Or.inr rfl)
    cases u₂ with
    | inl _ =>
      rcases hpin with h | h
      · cases h
      · subst h; rfl
    | inr q =>
      have hqp : q = p := by by_contra hne; exact hsum q hne (Or.inl rfl)
      subst hqp
      cases v₂ with
      | inl _ => exact Sym2.eq_swap
      | inr r =>
        have hrp : r = q := by by_contra hne; exact hsum r hne (Or.inr rfl)
        subst hrp; exact absurd rfl h₂'
  | inr p =>
    cases v₁ with
    | inl _ =>
      have hsum : ∀ q : PmedLarge N, q ≠ p → ¬ (u₂ = .inr q ∨ v₂ = .inr q) := fun q hq => by
        rw [← hmem q]; simp [hq.symm]
      have hpin : u₂ = .inr p ∨ v₂ = .inr p := (hmem p).mp (Or.inl rfl)
      cases u₂ with
      | inl _ =>
        rcases hpin with h | h
        · cases h
        · subst h; exact Sym2.eq_swap
      | inr q =>
        have hqp : q = p := by by_contra hne; exact hsum q hne (Or.inl rfl)
        subst hqp
        cases v₂ with
        | inl _ => rfl
        | inr r =>
          have hrp : r = q := by by_contra hne; exact hsum r hne (Or.inr rfl)
          subst hrp; exact absurd rfl h₂'
    | inr q =>
      have hpq : p ≠ q := fun h => h₁' (by rw [h])
      have h1 : u₂ = .inr p ∨ v₂ = .inr p := (hmem p).mp (Or.inl rfl)
      have h2 : u₂ = .inr q ∨ v₂ = .inr q := (hmem q).mp (Or.inr rfl)
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact absurd (by injection h1.symm.trans h2) hpq
      · rw [h1, h2]
      · rw [h1, h2, Sym2.eq_swap]
      · exact absurd (by injection h1.symm.trans h2) hpq

/-- Prime factorization graph `G(A')` on `Unit ⊕ PmedLarge N`. -/
def primeGraph (N : ℕ) (A' : Finset ℕ) : SimpleGraph (GVert N) where
  Adj u v := u ≠ v ∧ ∃ a ∈ A', VmedLarge N a = vertVec u + vertVec v
  symm := ⟨fun _ _ ⟨hne, a, ha, hv⟩ => ⟨hne.symm, a, ha, by rwa [add_comm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

instance instDecidableRelPrimeGraph (N : ℕ) (A' : Finset ℕ) :
    DecidableRel (primeGraph N A').Adj := by
  intro u v; unfold primeGraph; exact inferInstanceAs (Decidable (_ ∧ _))

/-- Medium primes whose square divides some element of `A'`. -/
def Psq (N : ℕ) (A' : Finset ℕ) : Finset ℕ :=
  (Pmed N).filter (fun p => ∃ (hp : p ∈ Pmed N) (a : ℕ), a ∈ A' ∧
    VmedLarge N a = Pi.single ⟨p, Finset.mem_union_left _ hp⟩ 2)

/-- Medium primes not in `Psq N A'`. -/
def Pno (N : ℕ) (A' : Finset ℕ) : Finset ℕ :=
  Pmed N \ Psq N A'

lemma card_Psq_add_Pno (N : ℕ) (A' : Finset ℕ) :
    (Psq N A').card + (Pno N A').card = (Pmed N).card := by
  have := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset
    (fun p => ∃ (hp : p ∈ Pmed N) (a : ℕ), a ∈ A' ∧
      VmedLarge N a = Pi.single ⟨p, Finset.mem_union_left _ hp⟩ 2) (Pmed N))
  change (Pno N A').card + (Psq N A').card = (Pmed N).card at this
  omega

lemma primeGraph_not_adj_large {N : ℕ} {A' : Finset ℕ} (hA' : A' ⊆ Finset.Icc 1 N)
    {p q : PmedLarge N} (hp : p.1 ∈ Plarge N) (hq : q.1 ∈ Plarge N) :
    ¬ (primeGraph N A').Adj (.inr p) (.inr q) := by
  rintro ⟨hne, a, ha, hv⟩
  have hpd : p.1 ∣ a := Nat.dvd_of_factorization_pos (by
    have h := congr_fun hv p
    change a.factorization p.1 = _ at h
    rw [h]; simp [vertVec])
  have hqd : q.1 ∣ a := Nat.dvd_of_factorization_pos (by
    have h := congr_fun hv q
    change a.factorization q.1 = _ at h
    rw [h]; simp [vertVec])
  exact not_two_large_dvd (hA' ha) hp hq (fun h => hne (by rw [Subtype.ext h])) hpd hqd

/-- Chosen element of `A'` corresponding to an edge of `primeGraph N A'`. -/
noncomputable def edgeElem {N : ℕ} {A' : Finset ℕ} (e : Sym2 (GVert N)) : ℕ :=
  if h : ∃ a ∈ A', VmedLarge N a = edgeVec e then h.choose else 0

lemma edgeElem_mem {N : ℕ} {A' : Finset ℕ} {e : Sym2 (GVert N)}
    (he : e ∈ (primeGraph N A').edgeSet) : edgeElem (N := N) (A' := A') e ∈ A' := by
  induction e using Sym2.ind with | _ u v =>
  have hex : ∃ a ∈ A', VmedLarge N a = edgeVec s(u, v) := he.2
  unfold edgeElem
  rw [dite_eq_left hex]
  exact hex.choose_spec.1

lemma VmedLarge_edgeElem {N : ℕ} {A' : Finset ℕ} {e : Sym2 (GVert N)}
    (he : e ∈ (primeGraph N A').edgeSet) : VmedLarge N (edgeElem (N := N) (A' := A') e) = edgeVec e := by
  induction e using Sym2.ind with | _ u v =>
  have hex : ∃ a ∈ A', VmedLarge N a = edgeVec s(u, v) := he.2
  unfold edgeElem
  rw [dite_eq_left hex]
  exact hex.choose_spec.2

lemma edgeElem_injOn {N : ℕ} {A' : Finset ℕ} :
    Set.InjOn (edgeElem (N := N) (A' := A')) (primeGraph N A').edgeSet := by
  intro e₁ h₁ e₂ h₂ heq
  have hv1 := VmedLarge_edgeElem h₁
  have hv2 := VmedLarge_edgeElem h₂
  rw [heq] at hv1
  exact edgeVec_inj_offDiag ((primeGraph N A').not_isDiag_of_mem_edgeSet h₁)
    ((primeGraph N A').not_isDiag_of_mem_edgeSet h₂) (hv1.symm.trans hv2)

/-- Chosen element of `A'` whose `VmedLarge` is `2` at `p ∈ Psq N A'`. -/
noncomputable def sqElem {N : ℕ} {A' : Finset ℕ} (p : ℕ) : ℕ :=
  if h : ∃ (hp : p ∈ Pmed N) (a : ℕ), a ∈ A' ∧
      VmedLarge N a = Pi.single ⟨p, Finset.mem_union_left _ hp⟩ 2 then h.choose_spec.choose else 0

lemma sqElem_mem {N : ℕ} {A' : Finset ℕ} {p : ℕ} (hp : p ∈ Psq N A') :
    sqElem (N := N) (A' := A') p ∈ A' := by
  have h := (Finset.mem_filter.mp hp).2
  simp only [sqElem, dite_eq_left h]
  exact h.choose_spec.choose_spec.1

lemma VmedLarge_sqElem {N : ℕ} {A' : Finset ℕ} {p : ℕ} (hp : p ∈ Psq N A') :
    VmedLarge N (sqElem (N := N) (A' := A') p) =
      Pi.single ⟨p, Finset.mem_union_left _ (Finset.mem_filter.mp hp).1⟩ 2 := by
  have h := (Finset.mem_filter.mp hp).2
  simp only [sqElem, dite_eq_left h]
  exact h.choose_spec.choose_spec.2

lemma edgeElem_ne_sqElem {N : ℕ} {A' : Finset ℕ} {e : Sym2 (GVert N)} {p : ℕ}
    (he : e ∈ (primeGraph N A').edgeSet) (hp : p ∈ Psq N A') :
    edgeElem (N := N) (A' := A') e ≠ sqElem (N := N) (A' := A') p := by
  intro heq
  have hv1 := VmedLarge_edgeElem he
  have hv2 := VmedLarge_sqElem hp
  rw [heq, hv2] at hv1
  induction e using Sym2.ind with | _ u v =>
  have hne : u ≠ v := he.1
  let ps : PmedLarge N := ⟨p, Finset.mem_union_left _ (Finset.mem_filter.mp hp).1⟩
  have hval := congr_fun hv1 ps
  simp only [edgeVec_mk, Pi.add_apply] at hval
  have hps2 : (Pi.single ps 2 : PmedLarge N → ℕ) ps = 2 := Pi.single_eq_same ps 2
  rw [hps2] at hval
  have hle_u : vertVec u ps ≤ 1 := by
    cases u with
    | inl _ => simp [vertVec]
    | inr q =>
      by_cases h : q = ps
      · subst h; simp [vertVec]
      · simp [vertVec, Pi.single_eq_of_ne (Ne.symm h)]
  have hle_v : vertVec v ps ≤ 1 := by
    cases v with
    | inl _ => simp [vertVec]
    | inr q =>
      by_cases h : q = ps
      · subst h; simp [vertVec]
      · simp [vertVec, Pi.single_eq_of_ne (Ne.symm h)]
  have h1u : vertVec u ps = 1 := by omega
  have h1v : vertVec v ps = 1 := by omega
  have hu_eq : u = .inr ps := by
    cases u with
    | inl _ => simp [vertVec] at h1u
    | inr q =>
      by_contra h
      have : q ≠ ps := fun hq => h (by rw [hq])
      simp [vertVec, Pi.single_eq_of_ne (Ne.symm this)] at h1u
  have hv_eq : v = .inr ps := by
    cases v with
    | inl _ => simp [vertVec] at h1v
    | inr q =>
      by_contra h
      have : q ≠ ps := fun hq => h (by rw [hq])
      simp [vertVec, Pi.single_eq_of_ne (Ne.symm this)] at h1v
  exact hne (hu_eq.trans hv_eq.symm)

lemma sqElem_injOn {N : ℕ} {A' : Finset ℕ} :
    Set.InjOn (sqElem (N := N) (A' := A')) (Psq N A' : Set ℕ) := by
  intro p hp q hq heq
  have hv1 := VmedLarge_sqElem hp
  have hv2 := VmedLarge_sqElem hq
  rw [heq, hv2] at hv1
  let ps : PmedLarge N := ⟨p, Finset.mem_union_left _ (Finset.mem_filter.mp hp).1⟩
  have hval := congr_fun hv1 ps
  have hps2 : (Pi.single ps 2 : PmedLarge N → ℕ) ps = 2 := Pi.single_eq_same ps 2
  rw [hps2] at hval
  by_contra hne
  have hne' : ps ≠ ⟨q, Finset.mem_union_left _ (Finset.mem_filter.mp hq).1⟩ :=
    fun h => hne (congr_arg Subtype.val h)
  simp [Pi.single_eq_of_ne hne'] at hval

/-- Exact cardinality decomposition: `A'.card = |E(G(A'))| + |Psq(A')|`. -/
theorem card_eq_edges_add_Psq {N : ℕ} {A' : Finset ℕ}
    (hA' : A' ⊆ Finset.Icc 1 N)
    (hinj : Set.InjOn (VmedLarge N) (A' : Set ℕ))
    (hnz : ∀ a ∈ A', VmedLarge N a ≠ 0) :
    A'.card = (primeGraph N A').edgeFinset.card + (Psq N A').card := by
  let E_A := (primeGraph N A').edgeFinset.image (edgeElem (N := N) (A' := A'))
  let S_A := (Psq N A').image (sqElem (N := N) (A' := A'))
  have hdisj : Disjoint E_A S_A := by
    rw [Finset.disjoint_left]
    intro a haE haS
    rcases Finset.mem_image.mp haE with ⟨e, he, rfl⟩
    rcases Finset.mem_image.mp haS with ⟨p, hp, heq⟩
    exact edgeElem_ne_sqElem (SimpleGraph.mem_edgeFinset.mp he) hp heq.symm
  have hunion : A' = E_A ∪ S_A := by
    ext a
    constructor
    · intro ha
      rcases classify_VmedLarge (hA' ha) (hnz a ha) with
        ⟨p, hp, hv⟩ | ⟨p, hv⟩ | ⟨p, q, hpq, _, hv⟩
      · have hpm : p ∈ Psq N A' := Finset.mem_filter.mpr ⟨hp, hp, a, ha, hv⟩
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hpm,
          hinj (sqElem_mem hpm) ha ((VmedLarge_sqElem hpm).trans hv.symm)⟩)
      · have he : s((Sum.inl () : GVert N), Sum.inr p) ∈ (primeGraph N A').edgeSet :=
          ⟨by simp, a, ha, by simpa [vertVec] using hv⟩
        exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨s((Sum.inl () : GVert N), Sum.inr p), SimpleGraph.mem_edgeFinset.mpr he,
          hinj (edgeElem_mem he) ha
            ((VmedLarge_edgeElem he).trans (by simpa [edgeVec_mk, vertVec] using hv.symm))⟩)
      · have he : s((Sum.inr p : GVert N), Sum.inr q) ∈ (primeGraph N A').edgeSet :=
          ⟨fun h => hpq (by injection h), a, ha, by simpa [vertVec] using hv⟩
        exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨s((Sum.inr p : GVert N), Sum.inr q), SimpleGraph.mem_edgeFinset.mpr he,
          hinj (edgeElem_mem he) ha
            ((VmedLarge_edgeElem he).trans (by simpa [edgeVec_mk, vertVec] using hv.symm))⟩)
    · intro ha
      rcases Finset.mem_union.mp ha with hE | hS
      · rcases Finset.mem_image.mp hE with ⟨e, he, rfl⟩
        exact edgeElem_mem (SimpleGraph.mem_edgeFinset.mp he)
      · rcases Finset.mem_image.mp hS with ⟨p, hp, rfl⟩
        exact sqElem_mem hp
  conv_lhs => rw [hunion]
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injOn (fun e₁ h₁ e₂ h₂ h =>
      edgeElem_injOn (SimpleGraph.mem_edgeFinset.mp h₁) (SimpleGraph.mem_edgeFinset.mp h₂) h),
    Finset.card_image_of_injOn sqElem_injOn]

/-! ### Valuation pairing identities for even circuits and odd cycles -/

private lemma VmedLarge_prod_edgeSet {N : ℕ} {A' : Finset ℕ}
    (hA' : A' ⊆ Finset.Icc 1 N)
    {E : Finset (Sym2 (GVert N))} (hE : E ⊆ (primeGraph N A').edgeFinset) :
    VmedLarge N ((E.image (edgeElem (N := N) (A' := A'))).prod id) =
      ∑ e ∈ E, edgeVec e := by
  have hne0 : ∀ a ∈ A', a ≠ 0 := fun a ha =>
    Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp (hA' ha)).1
  funext p
  change ((E.image (edgeElem (N := N) (A' := A'))).prod id).factorization p.1 = _
  rw [factorization_prod_id (fun a ha => by
    rcases Finset.mem_image.mp ha with ⟨e, he, rfl⟩
    exact hne0 _ (edgeElem_mem (SimpleGraph.mem_edgeFinset.mp (hE he))))]
  rw [Finset.sum_image (fun e₁ h₁ e₂ h₂ h =>
    edgeElem_injOn (SimpleGraph.mem_edgeFinset.mp (hE h₁))
      (SimpleGraph.mem_edgeFinset.mp (hE h₂)) h)]
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl (fun e he => ?_)
  exact congr_fun (VmedLarge_edgeElem (SimpleGraph.mem_edgeFinset.mp (hE he))) p

private lemma even_circuit_pair {N : ℕ} {A' : Finset ℕ}
    (hA' : A' ⊆ Finset.Icc 1 N)
    {u : GVert N} {w : (primeGraph N A').Walk u u}
    (hc : w.IsCircuit) (hev : Even w.length) :
    ∃ A₀ A₁ : Finset ℕ,
      A₀ ⊆ w.edges.toFinset.image (edgeElem (N := N) (A' := A')) ∧
      A₁ ⊆ w.edges.toFinset.image (edgeElem (N := N) (A' := A')) ∧
      A₀ ≠ A₁ ∧
      VmedLarge N (A₀.prod id) = VmedLarge N (A₁.prod id) := by
  rcases hev with ⟨r, hr⟩
  have h2r : w.length = 2 * r := by omega
  have hr_pos : 1 ≤ r := by
    have hl : 0 < w.length := by
      cases w with
      | nil => exact absurd rfl hc.ne_nil
      | cons _ _ => simp
    omega
  have hget_inj : ∀ i j : ℕ, (hi : i < w.edges.length) → (hj : j < w.edges.length) →
      w.edges[i]'hi = w.edges[j]'hj → i = j := by
    intro i j hi hj heq
    have := List.nodup_iff_injective_getElem.mp hc.edges_nodup (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
    exact congr_arg Fin.val this
  let e₀ : Fin r → Sym2 (GVert N) := fun j =>
    w.edges[2 * j.1]'(by rw [SimpleGraph.Walk.length_edges]; omega)
  let e₁ : Fin r → Sym2 (GVert N) := fun j =>
    w.edges[2 * j.1 + 1]'(by rw [SimpleGraph.Walk.length_edges]; omega)
  let F₀ : Finset (Sym2 (GVert N)) := Finset.univ.image e₀
  let F₁ : Finset (Sym2 (GVert N)) := Finset.univ.image e₁
  have hF₀_sub : F₀ ⊆ w.edges.toFinset := fun e he => by
    rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩
    exact List.mem_toFinset.mpr (List.getElem_mem _)
  have hF₁_sub : F₁ ⊆ w.edges.toFinset := fun e he => by
    rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩
    exact List.mem_toFinset.mpr (List.getElem_mem _)
  have hw_sub : w.edges.toFinset ⊆ (primeGraph N A').edgeFinset := fun e he =>
    SimpleGraph.mem_edgeFinset.mpr (w.edges_subset_edgeSet (List.mem_toFinset.mp he))
  have he₀_inj : Function.Injective e₀ := fun j₁ j₂ h => by
    apply Fin.ext
    have h1 := hget_inj (2 * j₁.1) (2 * j₂.1)
      (by rw [SimpleGraph.Walk.length_edges]; omega)
      (by rw [SimpleGraph.Walk.length_edges]; omega) h
    omega
  have he₁_inj : Function.Injective e₁ := fun j₁ j₂ h => by
    apply Fin.ext
    have h1 := hget_inj (2 * j₁.1 + 1) (2 * j₂.1 + 1)
      (by rw [SimpleGraph.Walk.length_edges]; omega)
      (by rw [SimpleGraph.Walk.length_edges]; omega) h
    omega
  have hF₀_ne_F₁ : F₀ ≠ F₁ := by
    intro heq
    have hm : e₀ ⟨0, hr_pos⟩ ∈ F₁ := heq ▸ Finset.mem_image_of_mem e₀ (Finset.mem_univ _)
    rcases Finset.mem_image.mp hm with ⟨j, _, hj⟩
    have := hget_inj (2 * j.1 + 1) 0 (by rw [SimpleGraph.Walk.length_edges]; omega)
      (by rw [SimpleGraph.Walk.length_edges]; omega) hj
    omega
  refine ⟨F₀.image (edgeElem (N := N) (A' := A')), F₁.image (edgeElem (N := N) (A' := A')),
    Finset.image_subset_image hF₀_sub, Finset.image_subset_image hF₁_sub, ?_, ?_⟩
  · intro heq
    have hF_eq : F₀ = F₁ := by
      ext e
      have hiff : edgeElem (N := N) (A' := A') e ∈ F₀.image (edgeElem (N := N) (A' := A')) ↔
          edgeElem (N := N) (A' := A') e ∈ F₁.image (edgeElem (N := N) (A' := A')) := by rw [heq]
      constructor <;> intro hm
      · rcases Finset.mem_image.mp (hiff.mp (Finset.mem_image_of_mem _ hm)) with ⟨e', he', hee⟩
        rwa [edgeElem_injOn (SimpleGraph.mem_edgeFinset.mp (hw_sub (hF₁_sub he')))
          (SimpleGraph.mem_edgeFinset.mp (hw_sub (hF₀_sub hm))) hee] at he'
      · rcases Finset.mem_image.mp (hiff.mpr (Finset.mem_image_of_mem _ hm)) with ⟨e', he', hee⟩
        rwa [edgeElem_injOn (SimpleGraph.mem_edgeFinset.mp (hw_sub (hF₀_sub he')))
          (SimpleGraph.mem_edgeFinset.mp (hw_sub (hF₁_sub hm))) hee] at he'
    exact hF₀_ne_F₁ hF_eq
  · rw [VmedLarge_prod_edgeSet hA' (hF₀_sub.trans hw_sub),
        VmedLarge_prod_edgeSet hA' (hF₁_sub.trans hw_sub)]
    rw [Finset.sum_image (fun j₁ _ j₂ _ h => he₀_inj h),
        Finset.sum_image (fun j₁ _ j₂ _ h => he₁_inj h)]
    have hsum0 : ∑ j : Fin r, edgeVec (e₀ j) =
        ∑ j : Fin r, (vertVec (w.getVert (2 * j.1)) + vertVec (w.getVert (2 * j.1 + 1))) :=
      Finset.sum_congr rfl (fun j _ => by
        simp only [e₀, w.getElem_edges, edgeVec_mk])
    have hsum1 : ∑ j : Fin r, edgeVec (e₁ j) =
        ∑ j : Fin r, (vertVec (w.getVert (2 * j.1 + 1)) + vertVec (w.getVert (2 * j.1 + 2))) :=
      Finset.sum_congr rfl (fun j _ => by
        simp only [e₁, w.getElem_edges, edgeVec_mk])
    rw [hsum0, hsum1, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hshift : ∑ j : Fin r, vertVec (w.getVert (2 * j.1 + 2)) =
        ∑ j : Fin r, vertVec (w.getVert (2 * j.1)) := by
      let σ : Fin r ≃ Fin r :=
        { toFun := fun j => ⟨(j.1 + 1) % r, Nat.mod_lt _ hr_pos⟩
          invFun := fun j => ⟨(j.1 + r - 1) % r, Nat.mod_lt _ hr_pos⟩
          left_inv := fun j => Fin.ext (by
            by_cases h : j.1 + 1 < r
            · dsimp only
              rw [Nat.mod_eq_of_lt h, show j.1 + 1 + r - 1 = j.1 + r by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
            · have heq : j.1 + 1 = r := by omega
              dsimp only
              rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : r - 1 < r)]
              omega)
          right_inv := fun j => Fin.ext (by
            by_cases h : j.1 = 0
            · dsimp only
              rw [h, zero_add, Nat.mod_eq_of_lt (by omega : r - 1 < r),
                show r - 1 + 1 = r by omega, Nat.mod_self]
            · dsimp only
              rw [show j.1 + r - 1 = r + (j.1 - 1) by omega, Nat.add_mod_left,
                Nat.mod_eq_of_lt (by omega : j.1 - 1 < r),
                show j.1 - 1 + 1 = j.1 by omega, Nat.mod_eq_of_lt j.2]) }
      refine Fintype.sum_equiv σ _ _ (fun j => ?_)
      change vertVec (w.getVert (2 * j.1 + 2)) = vertVec (w.getVert (2 * ((j.1 + 1) % r)))
      by_cases h : j.1 + 1 < r
      · rw [Nat.mod_eq_of_lt h]; congr 2
      · have heq : j.1 + 1 = r := by omega
        rw [heq, Nat.mod_self]
        have hlast : 2 * j.1 + 2 = w.length := by omega
        rw [hlast, SimpleGraph.Walk.getVert_length, show 2 * 0 = 0 by rfl,
          SimpleGraph.Walk.getVert_zero]
    rw [hshift, add_comm]

private lemma odd_cycle_sq_pair {N : ℕ} {A' : Finset ℕ}
    (hA' : A' ⊆ Finset.Icc 1 N)
    {p : ℕ} (hp : p ∈ Psq N A')
    {w : (primeGraph N A').Walk (.inr ⟨p, Finset.mem_union_left _ (Finset.mem_filter.mp hp).1⟩)
      (.inr ⟨p, Finset.mem_union_left _ (Finset.mem_filter.mp hp).1⟩)}
    (hc : w.IsCycle) (ho : Odd w.length) :
    ∃ A₀ A₁ : Finset ℕ,
      A₀ ⊆ insert (sqElem (N := N) (A' := A') p)
        (w.edges.toFinset.image (edgeElem (N := N) (A' := A'))) ∧
      A₁ ⊆ insert (sqElem (N := N) (A' := A') p)
        (w.edges.toFinset.image (edgeElem (N := N) (A' := A'))) ∧
      A₀ ≠ A₁ ∧
      VmedLarge N (A₀.prod id) = VmedLarge N (A₁.prod id) := by
  let ps : PmedLarge N := ⟨p, Finset.mem_union_left _ (Finset.mem_filter.mp hp).1⟩
  rcases ho with ⟨r, hr⟩
  have hlen3 : 3 ≤ w.length := hc.three_le_length
  have hr_pos : 1 ≤ r := by omega
  have hget_inj : ∀ i j : ℕ, (hi : i < w.edges.length) → (hj : j < w.edges.length) →
      w.edges[i]'hi = w.edges[j]'hj → i = j := by
    intro i j hi hj heq
    have := List.nodup_iff_injective_getElem.mp hc.edges_nodup (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
    exact congr_arg Fin.val this
  let e₀ : Fin (r + 1) → Sym2 (GVert N) := fun j =>
    w.edges[2 * j.1]'(by rw [SimpleGraph.Walk.length_edges]; omega)
  let e₁ : Fin r → Sym2 (GVert N) := fun j =>
    w.edges[2 * j.1 + 1]'(by rw [SimpleGraph.Walk.length_edges]; omega)
  let F₀ : Finset (Sym2 (GVert N)) := Finset.univ.image e₀
  let F₁ : Finset (Sym2 (GVert N)) := Finset.univ.image e₁
  have hF₀_sub : F₀ ⊆ w.edges.toFinset := fun e he => by
    rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩
    exact List.mem_toFinset.mpr (List.getElem_mem _)
  have hF₁_sub : F₁ ⊆ w.edges.toFinset := fun e he => by
    rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩
    exact List.mem_toFinset.mpr (List.getElem_mem _)
  have hw_sub : w.edges.toFinset ⊆ (primeGraph N A').edgeFinset := fun e he =>
    SimpleGraph.mem_edgeFinset.mpr (w.edges_subset_edgeSet (List.mem_toFinset.mp he))
  have he₀_inj : Function.Injective e₀ := fun j₁ j₂ h => by
    apply Fin.ext
    have h1 := hget_inj (2 * j₁.1) (2 * j₂.1)
      (by rw [SimpleGraph.Walk.length_edges]; omega)
      (by rw [SimpleGraph.Walk.length_edges]; omega) h
    omega
  have he₁_inj : Function.Injective e₁ := fun j₁ j₂ h => by
    apply Fin.ext
    have h1 := hget_inj (2 * j₁.1 + 1) (2 * j₂.1 + 1)
      (by rw [SimpleGraph.Walk.length_edges]; omega)
      (by rw [SimpleGraph.Walk.length_edges]; omega) h
    omega
  let A₀ := F₀.image (edgeElem (N := N) (A' := A'))
  let A₁ := insert (sqElem (N := N) (A' := A') p) (F₁.image (edgeElem (N := N) (A' := A')))
  have hsq_not : sqElem (N := N) (A' := A') p ∉ F₁.image (edgeElem (N := N) (A' := A')) := by
    intro hm
    rcases Finset.mem_image.mp hm with ⟨e, he, heq⟩
    exact edgeElem_ne_sqElem (SimpleGraph.mem_edgeFinset.mp (hw_sub (hF₁_sub he))) hp heq
  have hne : A₀ ≠ A₁ := by
    intro heq
    have hm : sqElem (N := N) (A' := A') p ∈ A₀ := heq ▸ Finset.mem_insert_self _ _
    rcases Finset.mem_image.mp hm with ⟨e, he, hee⟩
    exact edgeElem_ne_sqElem (SimpleGraph.mem_edgeFinset.mp (hw_sub (hF₀_sub he))) hp hee
  refine ⟨A₀, A₁,
    (Finset.image_subset_image hF₀_sub).trans (Finset.subset_insert _ _),
    Finset.insert_subset_insert _ (Finset.image_subset_image hF₁_sub), hne, ?_⟩
  have hne0_A₁ : ∀ a ∈ A₁, a ≠ 0 := fun a ha => by
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp (hA' (sqElem_mem hp))).1
    · rcases Finset.mem_image.mp ha' with ⟨e, he, rfl⟩
      exact Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp (hA'
        (edgeElem_mem (SimpleGraph.mem_edgeFinset.mp (hw_sub (hF₁_sub he)))))).1
  have hV_A₁ : VmedLarge N (A₁.prod id) =
      VmedLarge N (sqElem (N := N) (A' := A') p) +
        VmedLarge N ((F₁.image (edgeElem (N := N) (A' := A'))).prod id) := by
    funext q
    change ((insert (sqElem (N := N) (A' := A') p)
      (F₁.image (edgeElem (N := N) (A' := A')))).prod id).factorization q.1 = _
    rw [Finset.prod_insert hsq_not]
    simp only [id_eq]
    rw [Nat.factorization_mul (Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp (hA' (sqElem_mem hp))).1)
        (Finset.prod_ne_zero_iff.mpr (fun a ha => hne0_A₁ a (Finset.mem_insert_of_mem ha))),
      Finsupp.add_apply, Pi.add_apply]
    simp only [VmedLarge]
  rw [VmedLarge_prod_edgeSet hA' (hF₀_sub.trans hw_sub), hV_A₁,
      VmedLarge_prod_edgeSet hA' (hF₁_sub.trans hw_sub), VmedLarge_sqElem hp]
  rw [Finset.sum_image (fun j₁ _ j₂ _ h => he₀_inj h),
      Finset.sum_image (fun j₁ _ j₂ _ h => he₁_inj h)]
  have hsq_vec : Pi.single ps 2 = vertVec (Sum.inr ps : GVert N) + vertVec (Sum.inr ps) := by
    funext q
    by_cases h : q = ps
    · subst h; simp [vertVec]
    · simp [vertVec, h]
  rw [hsq_vec]
  -- Split F₀ sum into j < r and j = r (last edge connects getVert (2*r) to getVert (2*r+1) = inr ps)
  rw [Fin.sum_univ_castSucc]
  have hlast : edgeVec (e₀ (Fin.last r)) =
      vertVec (w.getVert (2 * r)) + vertVec (Sum.inr ps) := by
    simp only [e₀, Fin.val_last, w.getElem_edges, edgeVec_mk]
    have : 2 * r + 1 = w.length := by omega
    rw [this, SimpleGraph.Walk.getVert_length]
  have h0_sum : ∑ j : Fin r, edgeVec (e₀ j.castSucc) =
      ∑ j : Fin r, (vertVec (w.getVert (2 * j.1)) + vertVec (w.getVert (2 * j.1 + 1))) :=
    Finset.sum_congr rfl (fun j _ => by simp only [e₀, Fin.val_castSucc, w.getElem_edges, edgeVec_mk])
  have h1_sum : ∑ j : Fin r, edgeVec (e₁ j) =
      ∑ j : Fin r, (vertVec (w.getVert (2 * j.1 + 1)) + vertVec (w.getVert (2 * j.1 + 2))) :=
    Finset.sum_congr rfl (fun j _ => by simp only [e₁, w.getElem_edges, edgeVec_mk])
  rw [hlast, h0_sum, h1_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
  -- Telescoping shift: ∑_{j<r} v(2j+2) + v(0) = v(2r) + ∑_{j<r} v(2j)
  have htele : ∑ j : Fin r, vertVec (w.getVert (2 * j.1 + 2)) + vertVec (Sum.inr ps) =
      ∑ j : Fin r, vertVec (w.getVert (2 * j.1)) + vertVec (w.getVert (2 * r)) := by
    have hL : ∑ j ∈ Finset.range (r + 1), vertVec (w.getVert (2 * j)) =
        ∑ j : Fin r, vertVec (w.getVert (2 * j.1)) + vertVec (w.getVert (2 * r)) := by
      rw [Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range]
    have hR : ∑ j ∈ Finset.range (r + 1), vertVec (w.getVert (2 * j)) =
        vertVec (Sum.inr ps) + ∑ j : Fin r, vertVec (w.getVert (2 * j.1 + 2)) := by
      rw [Finset.sum_range_succ', ← Fin.sum_univ_eq_sum_range,
        show 2 * 0 = 0 by rfl, SimpleGraph.Walk.getVert_zero, add_comm]
      congr 1
    rw [← hL, hR, add_comm]
  calc (∑ j : Fin r, vertVec (w.getVert (2 * j.1)) +
          ∑ j : Fin r, vertVec (w.getVert (2 * j.1 + 1))) +
        (vertVec (w.getVert (2 * r)) + vertVec (Sum.inr ps))
      = (∑ j : Fin r, vertVec (w.getVert (2 * j.1)) + vertVec (w.getVert (2 * r))) +
          (vertVec (Sum.inr ps) + ∑ j : Fin r, vertVec (w.getVert (2 * j.1 + 1))) := by abel
    _ = (∑ j : Fin r, vertVec (w.getVert (2 * j.1 + 2)) + vertVec (Sum.inr ps)) +
          (vertVec (Sum.inr ps) + ∑ j : Fin r, vertVec (w.getVert (2 * j.1 + 1))) := by rw [← htele]
    _ = (vertVec (Sum.inr ps) + vertVec (Sum.inr ps)) +
          (∑ j : Fin r, vertVec (w.getVert (2 * j.1 + 1)) +
            ∑ j : Fin r, vertVec (w.getVert (2 * j.1 + 2))) := by abel

/-! ### Cycle removal lemmas (Section 3) -/

/-- Corollary 3.2: delete at most `2 * L * (65 / log 2) * N^{1/3}` edges from
`primeGraph N A'` to obtain a subgraph with no even circuits of length `≤ 2 * L`. -/
theorem remove_even_circuits {N L : ℕ} {A' : Finset ℕ}
    (hA' : A' ⊆ Finset.Icc 1 N) (hd : HasDistinctSubsetProducts A') :
    ∃ G₁ ≤ primeGraph N A',
      ¬ HasEvenCircuitLe G₁ (2 * L) ∧
      (((primeGraph N A').edgeFinset.card - G₁.edgeFinset.card : ℕ) : ℝ) ≤
        2 * (L : ℝ) * (65 / Real.log 2) * (N : ℝ) ^ (1 / 3 : ℝ) := by
  let G := primeGraph N A'
  classical
  -- Valid finite sets of pairwise edge-disjoint even circuits (represented by edge finsets)
  let isEC : Finset (Sym2 (GVert N)) → Prop := fun E =>
    ∃ (u : GVert N) (w : G.Walk u u), w.IsCircuit ∧ Even w.length ∧ w.length ≤ 2 * L ∧
      w.edges.toFinset = E
  let valid : ℕ → Prop := fun n =>
    ∃ (C : Fin n → Finset (Sym2 (GVert N))),
      (∀ i, isEC (C i)) ∧ Pairwise (fun i j => Disjoint (C i) (C j))
  have hbdd : BddAbove {n : ℕ | valid n} := by
    refine ⟨G.edgeFinset.card, ?_⟩
    rintro n ⟨C, hC, hdisj⟩
    have hsub : Finset.univ.biUnion C ⊆ G.edgeFinset := by
      intro e he
      rcases Finset.mem_biUnion.mp he with ⟨i, _, hi⟩
      rcases hC i with ⟨_, w, _, _, _, hEw⟩
      exact SimpleGraph.mem_edgeFinset.mpr (w.edges_subset_edgeSet (List.mem_toFinset.mp (hEw.symm ▸ hi)))
    have hpos : ∀ i, 1 ≤ (C i).card := fun i => by
      rcases hC i with ⟨_, w, hc, _, _, hEw⟩
      have hl : 0 < w.length := by
        cases w with
        | nil => exact absurd rfl hc.ne_nil
        | cons _ _ => simp
      have : w.edges[0]'(by rw [SimpleGraph.Walk.length_edges]; omega) ∈ C i := by
        rw [← hEw]; exact List.mem_toFinset.mpr (List.getElem_mem _)
      exact Finset.card_pos.mpr ⟨_, this⟩
    calc n = ∑ _i : Fin n, 1 := by simp
      _ ≤ ∑ i : Fin n, (C i).card := Finset.sum_le_sum (fun i _ => hpos i)
      _ = (Finset.univ.biUnion C).card :=
          (Finset.card_biUnion (fun i _ j _ hij => hdisj hij)).symm
      _ ≤ G.edgeFinset.card := Finset.card_le_card hsub
  have hne : {n : ℕ | valid n}.Nonempty := ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  let n := sSup {n : ℕ | valid n}
  obtain ⟨C, hC, hdisj⟩ := Nat.sSup_mem hne hbdd
  -- Bound n via Proposition 2.1
  have hn_bound : (n : ℝ) ≤ (65 / Real.log 2) * (N : ℝ) ^ (1 / 3 : ℝ) := by
    have hpair : ∀ i : Fin n, ∃ A₀ A₁ : Finset ℕ,
        A₀ ⊆ (C i).image (edgeElem (N := N) (A' := A')) ∧
        A₁ ⊆ (C i).image (edgeElem (N := N) (A' := A')) ∧
        A₀ ≠ A₁ ∧
        VmedLarge N (A₀.prod id) = VmedLarge N (A₁.prod id) := by
      intro i
      rcases hC i with ⟨u, w, hc, hev, _, hEw⟩
      simpa [hEw] using even_circuit_pair hA' hc hev
    let A₀ : Fin n → Finset ℕ := fun i => (hpair i).choose
    let A₁ : Fin n → Finset ℕ := fun i => (hpair i).choose_spec.choose
    have hsub₀ : ∀ i, A₀ i ⊆ (C i).image (edgeElem (N := N) (A' := A')) :=
      fun i => (hpair i).choose_spec.choose_spec.1
    have hsub₁ : ∀ i, A₁ i ⊆ (C i).image (edgeElem (N := N) (A' := A')) :=
      fun i => (hpair i).choose_spec.choose_spec.2.1
    have hA_sub : ∀ i, (C i).image (edgeElem (N := N) (A' := A')) ⊆ A' := fun i a ha => by
      rcases Finset.mem_image.mp ha with ⟨e, he, rfl⟩
      rcases hC i with ⟨_, w, _, _, _, hEw⟩
      exact edgeElem_mem (w.edges_subset_edgeSet (List.mem_toFinset.mp (hEw.symm ▸ he)))
    have hdisj_A : Pairwise (fun i j => Disjoint (A₀ i ∪ A₁ i) (A₀ j ∪ A₁ j)) := by
      intro i j hij
      refine Finset.disjoint_left.mpr (fun a ha₁ ha₂ => ?_)
      have hm₁ : a ∈ (C i).image (edgeElem (N := N) (A' := A')) :=
        (Finset.union_subset (hsub₀ i) (hsub₁ i)) ha₁
      have hm₂ : a ∈ (C j).image (edgeElem (N := N) (A' := A')) :=
        (Finset.union_subset (hsub₀ j) (hsub₁ j)) ha₂
      rcases Finset.mem_image.mp hm₁ with ⟨e₁, he₁, rfl⟩
      rcases Finset.mem_image.mp hm₂ with ⟨e₂, he₂, heq⟩
      have h1G : e₁ ∈ G.edgeSet := by
        rcases hC i with ⟨_, w, _, _, _, hEw⟩
        exact w.edges_subset_edgeSet (List.mem_toFinset.mp (hEw.symm ▸ he₁))
      have h2G : e₂ ∈ G.edgeSet := by
        rcases hC j with ⟨_, w, _, _, _, hEw⟩
        exact w.edges_subset_edgeSet (List.mem_toFinset.mp (hEw.symm ▸ he₂))
      have hee := edgeElem_injOn h2G h1G heq
      exact Finset.disjoint_left.mp (hdisj hij) he₁ (hee ▸ he₂)
    exact nat_le_small_primes_bound (two_pow_le_of_disjoint_pairs hA' hd A₀ A₁
      (fun i => (hsub₀ i).trans (hA_sub i))
      (fun i => (hsub₁ i).trans (hA_sub i))
      hdisj_A
      (fun i => (hpair i).choose_spec.choose_spec.2.2.1)
      (fun i => (hpair i).choose_spec.choose_spec.2.2.2))
  let del : Finset (Sym2 (GVert N)) := Finset.univ.biUnion C
  let G₁ := G.deleteEdges (del : Set (Sym2 (GVert N)))
  refine ⟨G₁, G.deleteEdges_le _, ?_, ?_⟩
  · rintro ⟨u, w, hc, hev, hlen⟩
    let hwG := w.mapLe (G.deleteEdges_le (del : Set (Sym2 (GVert N))))
    have hE_disj : ∀ i : Fin n, Disjoint (C i) hwG.edges.toFinset := fun i => by
      rw [Finset.disjoint_left]
      intro e heC heW
      have he_mem : e ∈ w.edges := by
        have := List.mem_toFinset.mp heW
        rwa [SimpleGraph.Walk.edges_mapLe_eq_edges] at this
      have he_edge := w.edges_subset_edgeSet he_mem
      rw [SimpleGraph.edgeSet_deleteEdges] at he_edge
      exact he_edge.2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, heC⟩)
    let C' : Fin (n + 1) → Finset (Sym2 (GVert N)) :=
      Fin.snoc C hwG.edges.toFinset
    have hvalid' : valid (n + 1) := by
      refine ⟨C', ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simp only [C', Fin.snoc_last]
          have hne_G : hwG ≠ .nil := fun hnil => by
            have h0 : hwG.length = 0 := by rw [hnil]; rfl
            rw [SimpleGraph.Walk.length_mapLe] at h0
            cases w with
            | nil => exact hc.ne_nil rfl
            | cons _ _ => simp at h0
          have hev_G : Even hwG.length := by
            change Even (w.mapLe _).length; rw [SimpleGraph.Walk.length_mapLe]; exact hev
          have hlen_G : hwG.length ≤ 2 * L := by
            change (w.mapLe _).length ≤ 2 * L; rw [SimpleGraph.Walk.length_mapLe]; exact hlen
          refine ⟨u, hwG, ⟨⟨by
            change (w.mapLe _).edges.Nodup
            rw [SimpleGraph.Walk.edges_mapLe_eq_edges]; exact hc.edges_nodup⟩, hne_G⟩,
            hev_G, hlen_G, rfl⟩
        · intro j; simp only [C', Fin.snoc_castSucc]; exact hC j
      · intro i j hij
        revert hij
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · refine Fin.lastCases (fun h => absurd rfl h) (fun j' _ => ?_) j
          simp only [C', Fin.snoc_last, Fin.snoc_castSucc]
          exact (hE_disj j').symm
        · refine Fin.lastCases (fun _ => ?_) (fun j' h => ?_) j
          · simp only [C', Fin.snoc_last, Fin.snoc_castSucc]
            exact hE_disj i'
          · simp only [C', Fin.snoc_castSucc]
            exact hdisj (fun he => h (congr_arg Fin.castSucc he))
    have hle : n + 1 ≤ n := le_csSup hbdd hvalid'
    omega
  · have hdel_card : del.card ≤ 2 * L * n := by
      calc del.card ≤ ∑ i : Fin n, (C i).card := Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin n, 2 * L := Finset.sum_le_sum (fun i _ => by
            rcases hC i with ⟨_, w, _, _, hl, hEw⟩
            rw [← hEw]
            exact (List.toFinset_card_le _).trans (by rw [SimpleGraph.Walk.length_edges]; exact hl))
        _ = 2 * L * n := by simp [mul_comm]
    have hsub_card : G.edgeFinset.card - G₁.edgeFinset.card ≤ del.card := by
      have hG_sub : G.edgeFinset ⊆ G₁.edgeFinset ∪ del := by
        intro e he
        by_cases hd_mem : e ∈ del
        · exact Finset.mem_union_right _ hd_mem
        · refine Finset.mem_union_left _ ?_
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges]
          exact ⟨SimpleGraph.mem_edgeFinset.mp he, hd_mem⟩
      have := (Finset.card_le_card hG_sub).trans (Finset.card_union_le _ _)
      omega
    have hdiff_r : ((G.edgeFinset.card - G₁.edgeFinset.card : ℕ) : ℝ) ≤ (2 * (L : ℝ)) * (n : ℝ) := by
      exact_mod_cast (hsub_card.trans hdel_card)
    have hstep := hdiff_r.trans
      (mul_le_mul_of_nonneg_left hn_bound (by positivity : (0 : ℝ) ≤ 2 * (L : ℝ)))
    have hfin : ((G.edgeFinset.card - G₁.edgeFinset.card : ℕ) : ℝ) ≤
        2 * (L : ℝ) * (65 / Real.log 2) * (N : ℝ) ^ (1 / 3 : ℝ) :=
      hstep.trans_eq (by ring)
    convert hfin

/-- Lemma 3.4: given `G₁ ≤ primeGraph N A'` with no even circuits of length
`≤ 2 * L`, delete at most `L * (65 / log 2) * N^{1/3}` edges to obtain `G₂ ≤ G₁`
with no odd cycles of length `≤ L` touching `Psq N A'`. -/
theorem remove_odd_cycles_sq {N L : ℕ} {A' : Finset ℕ}
    (hA' : A' ⊆ Finset.Icc 1 N) (hd : HasDistinctSubsetProducts A')
    {G₁ : SimpleGraph (GVert N)} (hG₁ : G₁ ≤ primeGraph N A')
    (hno_ev : ¬ HasEvenCircuitLe G₁ (2 * L)) :
    ∃ G₂ ≤ G₁,
      (∀ (u : GVert N) (w : G₂.Walk u u), w.IsCycle → Odd w.length → w.length ≤ L →
        ∀ (p : ℕ) (hp : p ∈ Psq N A'),
          Sum.inr ⟨p, Finset.mem_union_left _ (Finset.mem_filter.mp hp).1⟩ ∉ w.support) ∧
      ((G₁.edgeFinset.card - G₂.edgeFinset.card : ℕ) : ℝ) ≤
        (L : ℝ) * (65 / Real.log 2) * (N : ℝ) ^ (1 / 3 : ℝ) := by
  let isSqCyc : Finset (Sym2 (GVert N)) → Prop := fun E =>
    ∃ (p : ℕ) (hp : p ∈ Psq N A')
      (w : G₁.Walk (.inr ⟨p, Finset.mem_union_left _ (Finset.mem_filter.mp hp).1⟩)
        (.inr ⟨p, Finset.mem_union_left _ (Finset.mem_filter.mp hp).1⟩)),
      w.IsCycle ∧ Odd w.length ∧ w.length ≤ L ∧ w.edges.toFinset = E
  let valid : ℕ → Prop := fun n =>
    ∃ (C : Fin n → Finset (Sym2 (GVert N))),
      (∀ i, isSqCyc (C i)) ∧ Pairwise (fun i j => Disjoint (C i) (C j))
  have hbdd : BddAbove {n : ℕ | valid n} := by
    refine ⟨G₁.edgeFinset.card, ?_⟩
    rintro n ⟨C, hC, hdisj⟩
    have hsub : Finset.univ.biUnion C ⊆ G₁.edgeFinset := by
      intro e he
      rcases Finset.mem_biUnion.mp he with ⟨i, _, hi⟩
      rcases hC i with ⟨_, _, w, _, _, _, hEw⟩
      exact SimpleGraph.mem_edgeFinset.mpr (w.edges_subset_edgeSet (List.mem_toFinset.mp (hEw.symm ▸ hi)))
    have hpos : ∀ i, 1 ≤ (C i).card := fun i => by
      rcases hC i with ⟨_, _, w, hc, _, _, hEw⟩
      have hl := hc.three_le_length
      exact Finset.card_pos.mpr ⟨w.edges[0]'(by rw [SimpleGraph.Walk.length_edges]; omega),
        hEw ▸ List.mem_toFinset.mpr (List.getElem_mem _)⟩
    calc n = ∑ _i : Fin n, 1 := by simp
      _ ≤ ∑ i : Fin n, (C i).card := Finset.sum_le_sum (fun i _ => hpos i)
      _ = (Finset.univ.biUnion C).card :=
          (Finset.card_biUnion (fun i _ j _ hij => hdisj hij)).symm
      _ ≤ G₁.edgeFinset.card := Finset.card_le_card hsub
  have hne : {n : ℕ | valid n}.Nonempty := ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  let n := sSup {n : ℕ | valid n}
  obtain ⟨C, hC, hdisj⟩ := Nat.sSup_mem hne hbdd
  -- Distinct cycles are vertex-disjoint by Proposition 3.3 => their Psq primes are distinct!
  have hn_bound : (n : ℝ) ≤ (65 / Real.log 2) * (N : ℝ) ^ (1 / 3 : ℝ) := by
    let p_of : Fin n → ℕ := fun i => (hC i).choose
    have hp_mem : ∀ i, p_of i ∈ Psq N A' := fun i => (hC i).choose_spec.choose
    have hp_inj : Function.Injective p_of := by
      intro i j hij
      by_contra hne_ij
      rcases (hC i).choose_spec.choose_spec with ⟨w₁, hc₁, ho₁, hl₁, hE₁⟩
      rcases (hC j).choose_spec.choose_spec with ⟨w₂, hc₂, ho₂, hl₂, hE₂⟩
      have hdiff_E : w₁.edges.toFinset ≠ w₂.edges.toFinset := by
        intro heq
        rw [hE₁, hE₂] at heq
        have hpos : (C i).Nonempty := by
          rw [← hE₁]; have := hc₁.three_le_length
          exact ⟨w₁.edges[0]'(by rw [SimpleGraph.Walk.length_edges]; omega),
            List.mem_toFinset.mpr (List.getElem_mem _)⟩
        rcases hpos with ⟨e, he⟩
        exact Finset.disjoint_left.mp (hdisj hne_ij) he (heq ▸ he)
      have hshared : Sum.inr ⟨p_of i, Finset.mem_union_left _ (Finset.mem_filter.mp (hp_mem i)).1⟩ ∈ w₁.support ∧
          Sum.inr ⟨p_of i, Finset.mem_union_left _ (Finset.mem_filter.mp (hp_mem i)).1⟩ ∈ w₂.support := by
        refine ⟨w₁.start_mem_support, ?_⟩
        have hveq : (Sum.inr ⟨p_of i, Finset.mem_union_left _ (Finset.mem_filter.mp (hp_mem i)).1⟩ : GVert N) =
            Sum.inr ⟨p_of j, Finset.mem_union_left _ (Finset.mem_filter.mp (hp_mem j)).1⟩ := by
          congr 1; exact Subtype.ext hij
        rw [hveq]; exact w₂.start_mem_support
      exact odd_cycles_vertex_disjoint hno_ev hc₁ hc₂ ho₁ ho₂ hl₁ hl₂ hdiff_E hshared.1 hshared.2
    have hpair : ∀ i : Fin n, ∃ A₀ A₁ : Finset ℕ,
        A₀ ⊆ insert (sqElem (N := N) (A' := A') (p_of i))
          ((C i).image (edgeElem (N := N) (A' := A'))) ∧
        A₁ ⊆ insert (sqElem (N := N) (A' := A') (p_of i))
          ((C i).image (edgeElem (N := N) (A' := A'))) ∧
        A₀ ≠ A₁ ∧
        VmedLarge N (A₀.prod id) = VmedLarge N (A₁.prod id) := by
      intro i
      rcases (hC i).choose_spec.choose_spec with ⟨w, hc, ho, _, hE⟩
      let wG := w.mapLe hG₁
      have hcG : wG.IsCycle :=
        ⟨⟨⟨by rw [SimpleGraph.Walk.edges_mapLe_eq_edges]; exact hc.edges_nodup⟩,
          fun hnil => by
            have h0 : wG.length = 0 := by rw [hnil]; rfl
            have := hc.three_le_length
            rw [SimpleGraph.Walk.length_mapLe] at h0; omega⟩,
          by rw [SimpleGraph.Walk.support_mapLe_eq_support]; exact hc.support_nodup⟩
      have hoG : Odd wG.length := by
        change Odd (w.mapLe hG₁).length
        rw [SimpleGraph.Walk.length_mapLe]; exact ho
      have heG : wG.edges.toFinset = C i := by
        rw [SimpleGraph.Walk.edges_mapLe_eq_edges, hE]
      simpa [heG] using odd_cycle_sq_pair hA' (hp_mem i) hcG hoG
    let A₀ : Fin n → Finset ℕ := fun i => (hpair i).choose
    let A₁ : Fin n → Finset ℕ := fun i => (hpair i).choose_spec.choose
    let F : Fin n → Finset ℕ := fun i =>
      insert (sqElem (N := N) (A' := A') (p_of i)) ((C i).image (edgeElem (N := N) (A' := A')))
    have hsub₀ : ∀ i, A₀ i ⊆ F i := fun i => (hpair i).choose_spec.choose_spec.1
    have hsub₁ : ∀ i, A₁ i ⊆ F i := fun i => (hpair i).choose_spec.choose_spec.2.1
    have hC_G : ∀ i e, e ∈ C i → e ∈ (primeGraph N A').edgeSet := fun i e he => by
      rcases hC i with ⟨_, _, w, _, _, _, hEw⟩
      exact SimpleGraph.edgeSet_mono hG₁ (w.edges_subset_edgeSet (List.mem_toFinset.mp (hEw.symm ▸ he)))
    have hF_sub : ∀ i, F i ⊆ A' := fun i a ha => by
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · exact sqElem_mem (hp_mem i)
      · rcases Finset.mem_image.mp ha' with ⟨e, he, rfl⟩
        exact edgeElem_mem (hC_G i e he)
    have hF_disj : Pairwise (fun i j => Disjoint (F i) (F j)) := by
      intro i j hij
      refine Finset.disjoint_left.mpr (fun a ha₁ ha₂ => ?_)
      rcases Finset.mem_insert.mp ha₁ with rfl | ha₁ <;>
        rcases Finset.mem_insert.mp ha₂ with heq | ha₂
      · exact hij (hp_inj (sqElem_injOn (hp_mem i) (hp_mem j) heq))
      · rcases Finset.mem_image.mp ha₂ with ⟨e, he, hee⟩
        exact edgeElem_ne_sqElem (hC_G j e he) (hp_mem i) hee
      · rcases Finset.mem_image.mp ha₁ with ⟨e, he, hee⟩
        exact edgeElem_ne_sqElem (hC_G i e he) (hp_mem j) (hee.trans heq)
      · rcases Finset.mem_image.mp ha₁ with ⟨e₁, he₁, rfl⟩
        rcases Finset.mem_image.mp ha₂ with ⟨e₂, he₂, hee⟩
        have he_eq := edgeElem_injOn (hC_G j e₂ he₂) (hC_G i e₁ he₁) hee
        exact Finset.disjoint_left.mp (hdisj hij) he₁ (he_eq ▸ he₂)
    exact nat_le_small_primes_bound (two_pow_le_of_disjoint_pairs hA' hd A₀ A₁
      (fun i => (hsub₀ i).trans (hF_sub i))
      (fun i => (hsub₁ i).trans (hF_sub i))
      (fun i j hij => (hF_disj hij).mono (Finset.union_subset (hsub₀ i) (hsub₁ i))
        (Finset.union_subset (hsub₀ j) (hsub₁ j)))
      (fun i => (hpair i).choose_spec.choose_spec.2.2.1)
      (fun i => (hpair i).choose_spec.choose_spec.2.2.2))
  let del : Finset (Sym2 (GVert N)) := Finset.univ.biUnion C
  let G₂ := G₁.deleteEdges (del : Set (Sym2 (GVert N)))
  refine ⟨G₂, G₁.deleteEdges_le _, ?_, ?_⟩
  · intro u w hc ho hlen p hp hmem
    let w₁ := w.mapLe (G₁.deleteEdges_le (del : Set (Sym2 (GVert N))))
    have hc₁ : w₁.IsCycle :=
      ⟨⟨⟨by rw [SimpleGraph.Walk.edges_mapLe_eq_edges]; exact hc.edges_nodup⟩,
        fun hnil => by
          have h0 : w₁.length = 0 := by rw [hnil]; rfl
          have := hc.three_le_length
          rw [SimpleGraph.Walk.length_mapLe] at h0; omega⟩,
        by rw [SimpleGraph.Walk.support_mapLe_eq_support]; exact hc.support_nodup⟩
    have hmem₁ : Sum.inr ⟨p, Finset.mem_union_left _ (Finset.mem_filter.mp hp).1⟩ ∈ w₁.support := by
      change _ ∈ (w.mapLe _).support
      rwa [SimpleGraph.Walk.support_mapLe_eq_support]
    let wr := w₁.rotate _ hmem₁
    have hcr : wr.IsCycle := (w₁.isCycle_rotate hmem₁).mpr hc₁
    have hperm : wr.edges.Perm w₁.edges := (SimpleGraph.Walk.rotate_edges w₁ _ hmem₁).perm
    have hwr_len : wr.length = w.length := by
      have := hperm.length_eq
      rw [SimpleGraph.Walk.length_edges, SimpleGraph.Walk.length_edges, SimpleGraph.Walk.length_mapLe] at this
      exact this
    have hor : Odd wr.length := by rwa [hwr_len]
    have hlr : wr.length ≤ L := by rwa [hwr_len]
    have hE_disj : ∀ i : Fin n, Disjoint (C i) wr.edges.toFinset := fun i => by
      rw [Finset.disjoint_left]
      intro e heC heW
      have he_mem : e ∈ w.edges := by
        have := hperm.mem_iff.mp (List.mem_toFinset.mp heW)
        rwa [SimpleGraph.Walk.edges_mapLe_eq_edges] at this
      have he_edge := w.edges_subset_edgeSet he_mem
      rw [SimpleGraph.edgeSet_deleteEdges] at he_edge
      exact he_edge.2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, heC⟩)
    let C' : Fin (n + 1) → Finset (Sym2 (GVert N)) := Fin.snoc C wr.edges.toFinset
    have hvalid' : valid (n + 1) := by
      refine ⟨C', ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simp only [C', Fin.snoc_last]; exact ⟨p, hp, wr, hcr, hor, hlr, rfl⟩
        · intro j; simp only [C', Fin.snoc_castSucc]; exact hC j
      · intro i j hij
        revert hij
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · refine Fin.lastCases (fun h => absurd rfl h) (fun j' _ => ?_) j
          simp only [C', Fin.snoc_last, Fin.snoc_castSucc]; exact (hE_disj j').symm
        · refine Fin.lastCases (fun _ => ?_) (fun j' h => ?_) j
          · simp only [C', Fin.snoc_last, Fin.snoc_castSucc]; exact hE_disj i'
          · simp only [C', Fin.snoc_castSucc]
            exact hdisj (fun he => h (congr_arg Fin.castSucc he))
    have hle : n + 1 ≤ n := le_csSup hbdd hvalid'
    omega
  · have hdel_card : del.card ≤ L * n := by
      calc del.card ≤ ∑ i : Fin n, (C i).card := Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin n, L := Finset.sum_le_sum (fun i _ => by
            rcases hC i with ⟨_, _, w, _, _, hl, hEw⟩
            rw [← hEw]
            exact (List.toFinset_card_le _).trans (by rw [SimpleGraph.Walk.length_edges]; exact hl))
        _ = L * n := by simp [mul_comm]
    have hsub_card : G₁.edgeFinset.card - G₂.edgeFinset.card ≤ del.card := by
      have hG_sub : G₁.edgeFinset ⊆ G₂.edgeFinset ∪ del := by
        intro e he
        by_cases hd_mem : e ∈ del
        · exact Finset.mem_union_right _ hd_mem
        · refine Finset.mem_union_left _ ?_
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges]
          exact ⟨SimpleGraph.mem_edgeFinset.mp he, hd_mem⟩
      have := (Finset.card_le_card hG_sub).trans (Finset.card_union_le _ _)
      omega
    have hdiff_r : ((G₁.edgeFinset.card - G₂.edgeFinset.card : ℕ) : ℝ) ≤ (L : ℝ) * (n : ℝ) := by
      exact_mod_cast (hsub_card.trans hdel_card)
    have hstep := hdiff_r.trans (mul_le_mul_of_nonneg_left hn_bound (by positivity : (0 : ℝ) ≤ L))
    have hfin : ((G₁.edgeFinset.card - G₂.edgeFinset.card : ℕ) : ℝ) ≤
        (L : ℝ) * (65 / Real.log 2) * (N : ℝ) ^ (1 / 3 : ℝ) :=
      hstep.trans_eq (by ring)
    convert hfin

/-- Lemma 3.5: given `G₂ ≤ primeGraph N A'` with no even circuits of length
`≤ 2 * L` and no odd cycles of length `≤ L` touching `Psq N A'`, delete at most
`((Pno N A').card + 1) / 2` edges to eliminate ALL cycles of length `≤ L`. -/
theorem remove_odd_cycles_nonsq {N L : ℕ} {A' : Finset ℕ}
    (hA' : A' ⊆ Finset.Icc 1 N)
    {G₂ : SimpleGraph (GVert N)} (hG₂ : G₂ ≤ primeGraph N A')
    (hno_ev : ¬ HasEvenCircuitLe G₂ (2 * L))
    (hno_sq : ∀ (u : GVert N) (w : G₂.Walk u u), w.IsCycle → Odd w.length → w.length ≤ L →
      ∀ (p : ℕ) (hp : p ∈ Psq N A'),
        Sum.inr ⟨p, Finset.mem_union_left _ (Finset.mem_filter.mp hp).1⟩ ∉ w.support) :
    ∃ G₃ ≤ G₂,
      ¬ HasCycleLe G₃ L ∧
      2 * (G₂.edgeFinset.card - G₃.edgeFinset.card) ≤ (Pno N A').card + 1 := by
  let isOddC : Finset (Sym2 (GVert N)) → Prop := fun E =>
    ∃ (u : GVert N) (w : G₂.Walk u u), w.IsCycle ∧ Odd w.length ∧ w.length ≤ L ∧
      w.edges.toFinset = E
  let valid : ℕ → Prop := fun n =>
    ∃ (C : Fin n → Finset (Sym2 (GVert N))),
      (∀ i, isOddC (C i)) ∧ Pairwise (fun i j => Disjoint (C i) (C j))
  have hbdd : BddAbove {n : ℕ | valid n} := by
    refine ⟨G₂.edgeFinset.card, ?_⟩
    rintro n ⟨C, hC, hdisj⟩
    have hsub : Finset.univ.biUnion C ⊆ G₂.edgeFinset := by
      intro e he
      rcases Finset.mem_biUnion.mp he with ⟨i, _, hi⟩
      rcases hC i with ⟨_, w, _, _, _, hEw⟩
      exact SimpleGraph.mem_edgeFinset.mpr (w.edges_subset_edgeSet (List.mem_toFinset.mp (hEw.symm ▸ hi)))
    have hpos : ∀ i, 1 ≤ (C i).card := fun i => by
      rcases hC i with ⟨_, w, hc, _, _, hEw⟩
      have hl := hc.three_le_length
      exact Finset.card_pos.mpr ⟨w.edges[0]'(by rw [SimpleGraph.Walk.length_edges]; omega),
        hEw ▸ List.mem_toFinset.mpr (List.getElem_mem _)⟩
    calc n = ∑ _i : Fin n, 1 := by simp
      _ ≤ ∑ i : Fin n, (C i).card := Finset.sum_le_sum (fun i _ => hpos i)
      _ = (Finset.univ.biUnion C).card :=
          (Finset.card_biUnion (fun i _ j _ hij => hdisj hij)).symm
      _ ≤ G₂.edgeFinset.card := Finset.card_le_card hsub
  have hne : {n : ℕ | valid n}.Nonempty := ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  let n := sSup {n : ℕ | valid n}
  obtain ⟨C, hC, hdisj⟩ := Nat.sSup_mem hne hbdd
  -- Each cycle contains at least 2 vertices in {1} ∪ Pno, and cycles are vertex-disjoint!
  let target : Finset (GVert N) :=
    insert (.inl ()) ((Pno N A').attach.image (fun p =>
      Sum.inr ⟨p.1, Finset.mem_union_left _ (Finset.mem_sdiff.mp p.2).1⟩))
  have htarget_card : target.card ≤ (Pno N A').card + 1 := by
    calc target.card
        ≤ ((Pno N A').attach.image _).card + 1 := Finset.card_insert_le _ _
      _ ≤ (Pno N A').attach.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = (Pno N A').card + 1 := by simp
  let V_of : Fin n → Finset (GVert N) := fun i =>
    (hC i).choose_spec.choose.support.toFinset ∩ target
  have hV_ge2 : ∀ i : Fin n, 2 ≤ (V_of i).card := by
    intro i
    set u := (hC i).choose
    set w := (hC i).choose_spec.choose
    have ⟨hc, ho, hl, _⟩ := (hC i).choose_spec.choose_spec
    have hmem_t : ∀ v ∈ w.support, v ∉ target → ∃ q ∈ Plarge N, ∃ hq, v = .inr ⟨q, hq⟩ := by
      intro v hv hnt
      cases v with
      | inl _ => exact absurd (Finset.mem_insert_self _ _) hnt
      | inr p =>
        rcases Finset.mem_union.mp p.2 with hm | hl_p
        · by_cases hsq : p.1 ∈ Psq N A'
          · exact absurd hv (hno_sq u w hc ho hl p.1 hsq)
          · exfalso; apply hnt
            exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
              ⟨⟨p.1, Finset.mem_sdiff.mpr ⟨hm, hsq⟩⟩, Finset.mem_attach _ _, rfl⟩)
        · exact ⟨p.1, hl_p, p.2, rfl⟩
    by_contra hlt; push Not at hlt
    -- At most 1 vertex of w (among its ≥ 3 distinct vertices) is in target!
    -- Thus among consecutive vertices 0, 1, 2 (indices mod w.length), at least one adjacent pair
    -- has neither vertex in target => both in Plarge => impossible!
    have h3 : 3 ≤ w.length := hc.three_le_length
    have hget_inj : ∀ a b, 1 ≤ a → a ≤ w.length → 1 ≤ b → b ≤ w.length →
        w.getVert a = w.getVert b → a = b := fun a b ha1 ha2 hb1 hb2 h =>
      @SimpleGraph.Walk.IsCycle.getVert_injOn _ _ _ w hc a ⟨ha1, ha2⟩ b ⟨hb1, hb2⟩ h
    let v0 := w.getVert 0
    let v1 := w.getVert 1
    let v2 := w.getVert 2
    have h01 : v0 ≠ v1 := fun h => by
      have h' : w.getVert w.length = w.getVert 1 :=
        (SimpleGraph.Walk.getVert_length w).trans ((SimpleGraph.Walk.getVert_zero w).symm.trans h)
      have := hget_inj w.length 1 (by omega) le_rfl le_rfl (by omega) h'; omega
    have h12 : v1 ≠ v2 := fun h => by
      have := hget_inj 1 2 le_rfl (by omega) (by omega) (by omega) h; omega
    have h02 : v0 ≠ v2 := fun h => by
      have h' : w.getVert w.length = w.getVert 2 :=
        (SimpleGraph.Walk.getVert_length w).trans ((SimpleGraph.Walk.getVert_zero w).symm.trans h)
      have := hget_inj w.length 2 (by omega) le_rfl (by omega) (by omega) h'; omega
    have hn_both : ∀ a b, G₂.Adj a b → a ∈ w.support → b ∈ w.support →
        a ∈ target ∨ b ∈ target := by
      intro a b hab ha hb
      by_contra hneither; push Not at hneither
      rcases hmem_t a ha hneither.1 with ⟨p, hp, hpm, rfl⟩
      rcases hmem_t b hb hneither.2 with ⟨q, hq, hqm, rfl⟩
      exact primeGraph_not_adj_large hA' hp hq (hG₂ hab)
    have h01_t := hn_both v0 v1 (w.adj_getVert_succ (by omega)) (w.getVert_mem_support 0) (w.getVert_mem_support 1)
    have h12_t := hn_both v1 v2 (w.adj_getVert_succ (by omega)) (w.getVert_mem_support 1) (w.getVert_mem_support 2)
    have h23_t : v2 ∈ target ∨ w.getVert 3 ∈ target :=
      hn_both v2 (w.getVert 3) (w.adj_getVert_succ (by omega)) (w.getVert_mem_support 2) (w.getVert_mem_support 3)
    have hpair_ge2 : ∀ a b, a ≠ b → a ∈ w.support → b ∈ w.support → a ∈ target → b ∈ target → False :=
      fun a b hne ha hb hat hbt => by
        have hsub : ({a, b} : Finset (GVert N)) ⊆ V_of i := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr ha, hat⟩
          · rw [Finset.mem_singleton.mp hx]
            exact Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hb, hbt⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_pair hne] at hle; omega
    rcases h01_t with h0t | h1t
    · rcases h12_t with h1t | h2t
      · exact hpair_ge2 v0 v1 h01 (w.getVert_mem_support 0) (w.getVert_mem_support 1) h0t h1t
      · exact hpair_ge2 v0 v2 h02 (w.getVert_mem_support 0) (w.getVert_mem_support 2) h0t h2t
    · rcases h23_t with h2t | h3t
      · exact hpair_ge2 v1 v2 h12 (w.getVert_mem_support 1) (w.getVert_mem_support 2) h1t h2t
      · have h13 : v1 ≠ w.getVert 3 := by
          by_cases hlen3 : w.length = 3
          · have h3eq : w.getVert 3 = v0 := by
              rw [← hlen3, SimpleGraph.Walk.getVert_length]
              exact (SimpleGraph.Walk.getVert_zero w).symm
            rw [h3eq]; exact h01.symm
          · intro h
            have := hget_inj 1 3 le_rfl (by omega) (by omega) (by omega) h; omega
        exact hpair_ge2 v1 (w.getVert 3) h13 (w.getVert_mem_support 1) (w.getVert_mem_support 3) h1t h3t
  have hV_disj : Pairwise (fun i j => Disjoint (V_of i) (V_of j)) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have hm₁ := (Finset.mem_inter.mp hx₁).1
    have hm₂ := (Finset.mem_inter.mp hx₂).1
    have ⟨hc₁, ho₁, hl₁, hE₁⟩ := (hC i).choose_spec.choose_spec
    have ⟨hc₂, ho₂, hl₂, hE₂⟩ := (hC j).choose_spec.choose_spec
    have hdiff_E : (hC i).choose_spec.choose.edges.toFinset ≠
        (hC j).choose_spec.choose.edges.toFinset := by
      intro heq
      have h3 := hc₁.three_le_length
      have h0 : (hC i).choose_spec.choose.edges[0]'(by rw [SimpleGraph.Walk.length_edges]; omega) ∈
          (hC i).choose_spec.choose.edges.toFinset :=
        List.mem_toFinset.mpr (List.getElem_mem _)
      have he : _ ∈ C i := hE₁ ▸ h0
      have he2 : _ ∈ C j := hE₂ ▸ (heq ▸ h0)
      exact Finset.disjoint_left.mp (hdisj hij) he he2
    exact odd_cycles_vertex_disjoint hno_ev hc₁ hc₂ ho₁ ho₂ hl₁ hl₂ hdiff_E
      (List.mem_toFinset.mp hm₁) (List.mem_toFinset.mp hm₂)
  have h2n : 2 * n ≤ (Pno N A').card + 1 := by
    calc 2 * n = ∑ _i : Fin n, 2 := by simp [mul_comm]
      _ ≤ ∑ i : Fin n, (V_of i).card := Finset.sum_le_sum (fun i _ => hV_ge2 i)
      _ = (Finset.univ.biUnion V_of).card :=
          (Finset.card_biUnion (fun i _ j _ hij => hV_disj hij)).symm
      _ ≤ target.card := Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
      _ ≤ (Pno N A').card + 1 := htarget_card
  -- Pick one edge from each cycle and delete it!
  let pickEdge : Fin n → Sym2 (GVert N) := fun i =>
    let w := (hC i).choose_spec.choose
    w.edges[0]'(by
      rw [SimpleGraph.Walk.length_edges]
      exact lt_of_lt_of_le (by norm_num : 0 < 3) (hC i).choose_spec.choose_spec.1.three_le_length)
  have hpick_mem : ∀ i : Fin n, pickEdge i ∈ C i := fun i => by
    rw [← (hC i).choose_spec.choose_spec.2.2.2]
    exact List.mem_toFinset.mpr (List.getElem_mem _)
  let del : Finset (Sym2 (GVert N)) := Finset.univ.image pickEdge
  let G₃ := G₂.deleteEdges (del : Set (Sym2 (GVert N)))
  refine ⟨G₃, G₂.deleteEdges_le _, ?_, ?_⟩
  · rintro ⟨u, w, hc, hlen⟩
    let w₂ := w.mapLe (G₂.deleteEdges_le (del : Set (Sym2 (GVert N))))
    have hc₂ : w₂.IsCycle :=
      ⟨⟨⟨by rw [SimpleGraph.Walk.edges_mapLe_eq_edges]; exact hc.edges_nodup⟩,
        fun hnil => by
          have h0 : w₂.length = 0 := by rw [hnil]; rfl
          have := hc.three_le_length
          rw [SimpleGraph.Walk.length_mapLe] at h0; omega⟩,
        by rw [SimpleGraph.Walk.support_mapLe_eq_support]; exact hc.support_nodup⟩
    have hl₂ : w₂.length ≤ L := by
      change (w.mapLe _).length ≤ L; rw [SimpleGraph.Walk.length_mapLe]; exact hlen
    by_cases hev : Even w₂.length
    · exact hno_ev ⟨u, w₂, hc₂.isCircuit, hev, by omega⟩
    · have ho₂ : Odd w₂.length := Nat.not_even_iff_odd.mp hev
      have hdisj_all : ∀ i : Fin n, Disjoint (C i) w₂.edges.toFinset := fun i => by
        rw [Finset.disjoint_left]
        intro e heC heW
        have he_mem : e ∈ w.edges := by
          have := List.mem_toFinset.mp heW
          rwa [SimpleGraph.Walk.edges_mapLe_eq_edges] at this
        have hdiff_E : w₂.edges.toFinset ≠ (hC i).choose_spec.choose.edges.toFinset := by
          intro heq
          have hp_in : pickEdge i ∈ w₂.edges.toFinset := by
            rw [heq, (hC i).choose_spec.choose_spec.2.2.2]; exact hpick_mem i
          have hp_w : pickEdge i ∈ w.edges := by
            have := List.mem_toFinset.mp hp_in
            rwa [SimpleGraph.Walk.edges_mapLe_eq_edges] at this
          have he_edge := w.edges_subset_edgeSet hp_w
          rw [SimpleGraph.edgeSet_deleteEdges] at he_edge
          exact he_edge.2 (Finset.mem_image_of_mem pickEdge (Finset.mem_univ i))
        induction e using Sym2.ind with | _ ea eb =>
        have hx₁ : ea ∈ w₂.support :=
          SimpleGraph.Walk.fst_mem_support_of_mem_edges w₂ (List.mem_toFinset.mp heW)
        have hx₂ : ea ∈ (hC i).choose_spec.choose.support := by
          have : s(ea, eb) ∈ (hC i).choose_spec.choose.edges := by
            rw [← List.mem_toFinset, (hC i).choose_spec.choose_spec.2.2.2]; exact heC
          exact SimpleGraph.Walk.fst_mem_support_of_mem_edges _ this
        exact odd_cycles_vertex_disjoint hno_ev hc₂
          (hC i).choose_spec.choose_spec.1 ho₂ (hC i).choose_spec.choose_spec.2.1
          hl₂ (hC i).choose_spec.choose_spec.2.2.1 hdiff_E hx₁ hx₂
      let C' : Fin (n + 1) → Finset (Sym2 (GVert N)) := Fin.snoc C w₂.edges.toFinset
      have hvalid' : valid (n + 1) := by
        refine ⟨C', ?_, ?_⟩
        · intro i
          refine Fin.lastCases ?_ ?_ i
          · simp only [C', Fin.snoc_last]; exact ⟨u, w₂, hc₂, ho₂, hl₂, rfl⟩
          · intro j; simp only [C', Fin.snoc_castSucc]; exact hC j
        · intro i j hij
          revert hij
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · refine Fin.lastCases (fun h => absurd rfl h) (fun j' _ => ?_) j
            simp only [C', Fin.snoc_last, Fin.snoc_castSucc]; exact (hdisj_all j').symm
          · refine Fin.lastCases (fun _ => ?_) (fun j' h => ?_) j
            · simp only [C', Fin.snoc_last, Fin.snoc_castSucc]; exact hdisj_all i'
            · simp only [C', Fin.snoc_castSucc]
              exact hdisj (fun he => h (congr_arg Fin.castSucc he))
      have hle : n + 1 ≤ n := le_csSup hbdd hvalid'
      omega
  · have hsub_card : G₂.edgeFinset.card - G₃.edgeFinset.card ≤ del.card := by
      have hG_sub : G₂.edgeFinset ⊆ G₃.edgeFinset ∪ del := by
        intro e he
        by_cases hd_mem : e ∈ del
        · exact Finset.mem_union_right _ hd_mem
        · refine Finset.mem_union_left _ ?_
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges]
          exact ⟨SimpleGraph.mem_edgeFinset.mp he, hd_mem⟩
      have hcard := (Finset.card_le_card hG_sub).trans (Finset.card_union_le _ _)
      omega
    have hdel_le : del.card ≤ n := by
      calc del.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
        _ = n := by simp
    have hfin : 2 * (G₂.edgeFinset.card - G₃.edgeFinset.card) ≤ (Pno N A').card + 1 :=
      (Nat.mul_le_mul_left 2 (hsub_card.trans hdel_le)).trans h2n
    convert hfin

/-! ### Lemma 4.2: Bounding large primes of degree ≥ 2 -/

/-- Vertex type for the contracted graph on `{1} ∪ Pmed N`. -/
abbrev MVert (N : ℕ) := Unit ⊕ Pmed N

/-- Embed a vertex of `{1} ∪ Pmed N` into `GVert N = {1} ∪ PmedLarge N`. -/
def embedMVert {N : ℕ} : MVert N → GVert N
  | .inl () => .inl ()
  | .inr p => .inr ⟨p.1, Finset.mem_union_left _ p.2⟩

lemma embedMVert_inj {N : ℕ} : Function.Injective (embedMVert (N := N)) := by
  intro a b h
  cases a with
  | inl _ => cases b with | inl _ => rfl | inr _ => cases h
  | inr p => cases b with | inl _ => cases h | inr q =>
    congr 1; exact Subtype.ext (congr_arg (fun x : PmedLarge N => x.1) (by injection h))

/-- Lift a simple cycle of length `k` in a graph `H₂` on `MVert N` whose edges
correspond injectively to vertices `q ∈ Q ⊆ Plarge N` (adjacent in `G` to both
endpoints) into an even circuit of length `2 * k` in `G`. -/
private lemma lift_cycle_to_even_circuit {N : ℕ} {G : SimpleGraph (GVert N)}
    {Q : Finset (PmedLarge N)}
    (uQ wQ : Q → MVert N)
    (hadj_u : ∀ q : Q, G.Adj (.inr q.1) (embedMVert (uQ q)))
    (hadj_w : ∀ q : Q, G.Adj (.inr q.1) (embedMVert (wQ q)))
    (_hpair_inj : Function.Injective (fun q : Q => s(uQ q, wQ q)))
    {H₂ : SimpleGraph (MVert N)}
    (hH₂_adj : ∀ x y, H₂.Adj x y → ∃ q : Q, s(x, y) = s(uQ q, wQ q))
    (hQ_large : ∀ q : Q, q.1.1 ∈ Plarge N)
    {x₀ : MVert N} {w : H₂.Walk x₀ x₀} (hc : w.IsCycle) :
    ∃ (y₀ : GVert N) (cw : G.Walk y₀ y₀), cw.IsCircuit ∧ Even cw.length ∧ cw.length = 2 * w.length := by
  -- For any walk p in H₂, build a doubled walk in G with length 2 * p.length
  -- whose edges are precisely {s(q(e), embedMVert a), s(q(e), embedMVert b)} for e = s(a, b) ∈ p.edges!
  have hQ_not_M : ∀ (q : Q) (x : MVert N), Sum.inr q.1 ≠ embedMVert x := by
    intro q x heq
    cases x with
    | inl _ => cases heq
    | inr p =>
      have hpq : q.1.1 = p.1 := congr_arg (fun x : PmedLarge N => x.1) (by injection heq)
      have h1 := (Finset.mem_filter.mp (hQ_large q)).2.2
      have h2 := (Finset.mem_filter.mp p.2).2.2.2
      rw [hpq] at h1
      omega
  have hmk : ∀ {a b : MVert N} (p : H₂.Walk a b),
      ∃ (cp : G.Walk (embedMVert a) (embedMVert b)),
        cp.length = 2 * p.length ∧
        (∀ e ∈ cp.edges, ∃ (q : Q) (x : MVert N),
          s(uQ q, wQ q) ∈ p.edges ∧ e = s(Sum.inr q.1, embedMVert x)) ∧
        (p.edges.Nodup → cp.edges.Nodup) := by
    intro a b p
    induction p with
    | nil => exact ⟨.nil, rfl, by simp, fun _ => List.nodup_nil⟩
    | @cons a b c hab rest ih =>
      rcases ih with ⟨crest, hlen, hinv, hnd⟩
      rcases hH₂_adj a b hab with ⟨q, hq⟩
      have hqa : G.Adj (embedMVert a) (.inr q.1) := by
        rcases Sym2.eq_iff.mp hq with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact (hadj_u q).symm
        · exact (hadj_w q).symm
      have hqb : G.Adj (.inr q.1) (embedMVert b) := by
        rcases Sym2.eq_iff.mp hq with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact hadj_w q
        · exact hadj_u q
      let step : G.Walk (embedMVert a) (embedMVert c) := .cons hqa (.cons hqb crest)
      refine ⟨step, by simp [step, hlen]; omega, ?_, ?_⟩
      · intro e he
        simp only [step, SimpleGraph.Walk.edges_cons, List.mem_cons] at he
        rcases he with rfl | rfl | he'
        · exact ⟨q, a, by simp [hq.symm], Sym2.eq_swap⟩
        · exact ⟨q, b, by simp [hq.symm], rfl⟩
        · rcases hinv e he' with ⟨q', x, hq'm, hq'e⟩
          exact ⟨q', x, List.mem_cons_of_mem _ hq'm, hq'e⟩
      · intro hnod
        rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnod
        simp only [step, SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons, not_or]
        have hq_not_rest : ∀ e ∈ crest.edges, Sum.inr q.1 ∉ e := by
          intro e he hm
          rcases hinv e he with ⟨q', x, hq'm, hq'e⟩
          rw [hq'e, Sym2.mem_iff] at hm
          rcases hm with h1 | h2
          · have hqq' : q = q' := Subtype.ext (by injection h1)
            subst hqq'
            exact hnod.1 (hq ▸ hq'm)
          · exact hQ_not_M q x h2
        have hne12 : s(embedMVert a, Sum.inr q.1) ≠ s(Sum.inr q.1, embedMVert b) := by
          intro heq
          rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
          · exact hQ_not_M q a h1.symm
          · exact hab.ne (embedMVert_inj h1)
        exact ⟨⟨hne12, fun h => hq_not_rest _ h (by simp)⟩,
          fun h => hq_not_rest _ h (by simp), hnd hnod.2⟩
  rcases hmk w with ⟨cw, hlen, _, hnd⟩
  refine ⟨embedMVert x₀, cw, ⟨⟨hnd hc.edges_nodup⟩, ?_⟩, ⟨w.length, by omega⟩, hlen⟩
  intro hnil
  have h0 : cw.length = 0 := by rw [hnil]; rfl
  have := hc.three_le_length; omega

/-- Lemma 4.2: if `G ≤ primeGraph N A'` has no even circuits of length `≤ 2 * L`,
and `L` exceeds the BFS girth threshold for `1 + (Pmed N).card` vertices with
parameter `c > 0`, then the set `Q` of large primes of degree `≥ 2` in `G`
satisfies `Q.card ≤ (1 + c) * (1 + (Pmed N).card)`. -/
theorem large_deg_ge_two_bound {N L : ℕ} {A' : Finset ℕ}
    (hA' : A' ⊆ Finset.Icc 1 N)
    {G : SimpleGraph (GVert N)} (hG : G ≤ primeGraph N A')
    [DecidableRel G.Adj]
    (hno_ev : ¬ HasEvenCircuitLe G (2 * L))
    {c : ℝ} (hc : 0 < c)
    (hL : 2 * (1 + Nat.ceil ((c + 1) / c) * Nat.log 2 ((Pmed N).card + 1)) + 1 ≤ L) :
    (((Plarge N).attach.filter (fun p =>
        2 ≤ G.degree (.inr ⟨p.1, Finset.mem_union_right _ p.2⟩))).card : ℝ) ≤
      (1 + c) * ((Pmed N).card + 1 : ℝ) := by
  let Q : Finset (PmedLarge N) :=
    ((Plarge N).attach.filter (fun p =>
        2 ≤ G.degree (.inr ⟨p.1, Finset.mem_union_right _ p.2⟩))).image
      (fun p => ⟨p.1, Finset.mem_union_right _ p.2⟩)
  have hQ_card : Q.card = ((Plarge N).attach.filter (fun p =>
      2 ≤ G.degree (.inr ⟨p.1, Finset.mem_union_right _ p.2⟩))).card :=
    Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congr_arg (fun x : PmedLarge N => x.1) h))
  have hQ_large : ∀ q : Q, q.1.1 ∈ Plarge N := fun q => by
    rcases Finset.mem_image.mp q.2 with ⟨p, _, hp⟩
    rw [← hp]; exact p.2
  have hQ_deg : ∀ q : Q, 2 ≤ G.degree (.inr q.1) := fun q => by
    rcases Finset.mem_image.mp q.2 with ⟨p, hp, hpeq⟩
    rw [← hpeq]; exact (Finset.mem_filter.mp hp).2
  -- For each q ∈ Q, pick two distinct neighbors in MVert N = {1} ∪ Pmed N
  have hpick : ∀ q : Q, ∃ u w : MVert N, u ≠ w ∧
      G.Adj (.inr q.1) (embedMVert u) ∧ G.Adj (.inr q.1) (embedMVert w) := by
    intro q
    have hnb_card : 2 ≤ (G.neighborFinset (.inr q.1)).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hQ_deg q
    rcases Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset (.inr q.1)).card) with
      ⟨v₁, hv₁, v₂, hv₂, hne⟩
    have hlift : ∀ v : GVert N, G.Adj (.inr q.1) v → ∃ x : MVert N, embedMVert x = v := by
      intro v hv
      cases v with
      | inl _ => exact ⟨.inl (), rfl⟩
      | inr p =>
        rcases Finset.mem_union.mp p.2 with hm | hl
        · exact ⟨.inr ⟨p.1, hm⟩, rfl⟩
        · exact absurd (hG hv) (primeGraph_not_adj_large hA' (hQ_large q) hl)
    rcases hlift v₁ ((G.mem_neighborFinset _ _).mp hv₁) with ⟨u, rfl⟩
    rcases hlift v₂ ((G.mem_neighborFinset _ _).mp hv₂) with ⟨w, rfl⟩
    exact ⟨u, w, fun h => hne (by rw [h]),
      (G.mem_neighborFinset _ _).mp hv₁, (G.mem_neighborFinset _ _).mp hv₂⟩
  let uQ : Q → MVert N := fun q => (hpick q).choose
  let wQ : Q → MVert N := fun q => (hpick q).choose_spec.choose
  have hne_Q : ∀ q : Q, uQ q ≠ wQ q := fun q => (hpick q).choose_spec.choose_spec.1
  have hadj_u : ∀ q : Q, G.Adj (.inr q.1) (embedMVert (uQ q)) :=
    fun q => (hpick q).choose_spec.choose_spec.2.1
  have hadj_w : ∀ q : Q, G.Adj (.inr q.1) (embedMVert (wQ q)) :=
    fun q => (hpick q).choose_spec.choose_spec.2.2
  -- Pair map is injective because G has no 4-cycles (4 ≤ 2 * L)!
  have hpair_inj : Function.Injective (fun q : Q => s(uQ q, wQ q)) := by
    intro q₁ q₂ heq
    by_contra hne_q
    have hL2 : 2 ≤ L := by omega
    have h4 : 4 ≤ 2 * L := by omega
    let x := embedMVert (uQ q₁)
    let y := embedMVert (wQ q₁)
    have hxy_ne : x ≠ y := fun h => hne_Q q₁ (embedMVert_inj h)
    have h1x : G.Adj x (.inr q₁.1) := (hadj_u q₁).symm
    have h1y : G.Adj (.inr q₁.1) y := hadj_w q₁
    have h2y : G.Adj y (.inr q₂.1) := by
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩
      · dsimp only [y]; rw [h]; exact (hadj_w q₂).symm
      · dsimp only [y]; rw [h]; exact (hadj_u q₂).symm
    have h2x : G.Adj (.inr q₂.1) x := by
      rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
      · dsimp only [x]; rw [h]; exact hadj_u q₂
      · dsimp only [x]; rw [h]; exact hadj_w q₂
    have hq_ne : (Sum.inr q₁.1 : GVert N) ≠ .inr q₂.1 := fun h =>
      hne_q (Subtype.ext (by injection h))
    let c4 : G.Walk x x := .cons h1x (.cons h1y (.cons h2y (.cons h2x .nil)))
    refine hno_ev ⟨x, c4, ⟨⟨?_⟩, by simp [c4]⟩, ⟨2, by simp [c4]⟩, by simp [c4]; omega⟩
    simp only [c4, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    have hx_not : ∀ q : Q, x ≠ .inr q.1 := fun q h => by
      cases hu : uQ q₁ with
      | inl _ => simp [x, embedMVert, hu] at h
      | inr p =>
        simp only [x, embedMVert, hu] at h
        have hpq : p.1 = q.1.1 := congr_arg (fun z : PmedLarge N => z.1) (by injection h)
        have h1 := (Finset.mem_filter.mp (hQ_large q)).2.2
        have h2 := (Finset.mem_filter.mp p.2).2.2.2
        rw [hpq] at h2; omega
    have hy_not : ∀ q : Q, y ≠ .inr q.1 := fun q h => by
      cases hw : wQ q₁ with
      | inl _ => simp [y, embedMVert, hw] at h
      | inr p =>
        simp only [y, embedMVert, hw] at h
        have hpq : p.1 = q.1.1 := congr_arg (fun z : PmedLarge N => z.1) (by injection h)
        have h1 := (Finset.mem_filter.mp (hQ_large q)).2.2
        have h2 := (Finset.mem_filter.mp p.2).2.2.2
        rw [hpq] at h2; omega
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, by simp⟩
    · intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hx_not q₁ h1
      · exact hxy_ne h1
    · intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hxy_ne h1
      · exact hx_not q₂ h1
    · intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hx_not q₂ h1
      · exact hq_ne h2
    · intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hy_not q₁ h1.symm
      · exact hq_ne h1
    · intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hq_ne h1
      · exact hx_not q₁ h1.symm
    · intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hy_not q₂ h1
      · exact hxy_ne h1.symm
  -- Build contracted simple graph H₂ on MVert N
  let H₂ : SimpleGraph (MVert N) :=
    { Adj := fun x y => x ≠ y ∧ ∃ q : Q, s(x, y) = s(uQ q, wQ q)
      symm := ⟨fun _ _ ⟨hne, q, hq⟩ => ⟨hne.symm, q, by rwa [Sym2.eq_swap]⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  classical
  have hQ_le_H₂ : Q.card ≤ H₂.edgeFinset.card := by
    have heq : (Finset.univ.image (fun q : Q => s(uQ q, wQ q))).card = Q.card := by
      rw [Finset.card_image_of_injective _ hpair_inj, Finset.card_univ, Fintype.card_coe]
    rw [← heq]
    refine Finset.card_le_card (fun e he => ?_)
    rcases Finset.mem_image.mp he with ⟨q, _, rfl⟩
    exact SimpleGraph.mem_edgeFinset.mpr ⟨hne_Q q, q, rfl⟩
  have hcard_M : Fintype.card (MVert N) = (Pmed N).card + 1 := by
    simp [MVert, add_comm]
  by_contra hgt
  push Not at hgt
  have hE_ge : (1 + c) * (Fintype.card (MVert N) : ℝ) ≤ (H₂.edgeFinset.card : ℝ) := by
    rw [hcard_M]
    have h1 : (Q.card : ℝ) ≤ (H₂.edgeFinset.card : ℝ) := by exact_mod_cast hQ_le_H₂
    rw [hQ_card] at h1
    push_cast; linarith
  have hcyc := exists_cycle_le_of_edges_ge H₂ hc hE_ge (by rw [hcard_M]; omega)
  rw [hcard_M] at hcyc
  rcases hcyc with ⟨x₀, w, hw_cy, hw_len⟩
  rcases lift_cycle_to_even_circuit uQ wQ hadj_u hadj_w hpair_inj
    (fun _ _ (h : _ ∧ _) => h.2) hQ_large hw_cy with ⟨y₀, cw, hcw_ci, hcw_ev, hcw_len⟩
  exact hno_ev ⟨y₀, cw, hcw_ci, hcw_ev, by omega⟩

end Erdos795
