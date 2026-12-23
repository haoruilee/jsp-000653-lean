module

public import Mathlib

/-!
# Pure Graph Theory: Odd-Cycle Disjointness and Girth–Density Bound

Implements:
- Proposition 3.3 (`odd_cycles_vertex_disjoint`): in a simple graph with no
  edge-distinct even circuit of length `≤ 2 * M`, any two simple odd cycles of
  length `≤ M` with distinct edge sets are vertex-disjoint.
- Lemma 4.1 (`exists_cycle_le_of_edges_ge`): in a finite simple graph with
  `|E| ≥ (1 + c) |V|` (`c > 0`), there is a simple cycle of length at most
  `2 * (1 + ⌈(c + 1) / c⌉ * ⌊log₂ |V|⌋) + 1`.
-/

@[expose] public section

namespace Erdos795

/-- Existence of an edge-distinct even circuit of length `≤ M` in `G`. -/
def HasEvenCircuitLe {V : Type*} (G : SimpleGraph V) (M : ℕ) : Prop :=
  ∃ (u : V) (w : G.Walk u u), w.IsCircuit ∧ Even w.length ∧ w.length ≤ M

/-- Existence of a simple cycle of length `≤ M` in `G`. -/
def HasCycleLe {V : Type*} (G : SimpleGraph V) (M : ℕ) : Prop :=
  ∃ (u : V) (w : G.Walk u u), w.IsCycle ∧ w.length ≤ M

/-- Existence of a simple odd cycle of length `≤ M` in `G`. -/
def HasOddCycleLe {V : Type*} (G : SimpleGraph V) (M : ℕ) : Prop :=
  ∃ (u : V) (w : G.Walk u u), w.IsCycle ∧ Odd w.length ∧ w.length ≤ M

lemma hasEvenCircuitLe_mono {V : Type*} {G₁ G₂ : SimpleGraph V} {M₁ M₂ : ℕ}
    (hG : G₁ ≤ G₂) (hM : M₁ ≤ M₂) (h : HasEvenCircuitLe G₁ M₁) :
    HasEvenCircuitLe G₂ M₂ := by
  rcases h with ⟨u, w, hc, he, hl⟩
  refine ⟨u, w.mapLe hG, ?_, by simpa [SimpleGraph.Walk.length_mapLe] using he,
    by simpa [SimpleGraph.Walk.length_mapLe] using hl.trans hM⟩
  refine ⟨⟨by rw [SimpleGraph.Walk.edges_mapLe_eq_edges]; exact hc.edges_nodup⟩, ?_⟩
  intro hnil
  exact hc.ne_nil (by cases w <;> simp at hnil ⊢)

lemma hasCycleLe_mono {V : Type*} {G₁ G₂ : SimpleGraph V} {M₁ M₂ : ℕ}
    (hG : G₁ ≤ G₂) (hM : M₁ ≤ M₂) (h : HasCycleLe G₁ M₁) :
    HasCycleLe G₂ M₂ := by
  rcases h with ⟨u, w, hc, hl⟩
  refine ⟨u, w.mapLe hG, ?_, by simpa [SimpleGraph.Walk.length_mapLe] using hl.trans hM⟩
  refine ⟨⟨⟨by rw [SimpleGraph.Walk.edges_mapLe_eq_edges]; exact hc.edges_nodup⟩, ?_⟩,
    by rw [SimpleGraph.Walk.support_mapLe_eq_support]; exact hc.support_nodup⟩
  intro hnil
  exact hc.ne_nil (by cases w <;> simp at hnil ⊢)

lemma mem_edges_rotate_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V} {v : V}
    (c : G.Walk v v) (u : V) (h : u ∈ c.support) {e : Sym2 V} :
    e ∈ (c.rotate u h).edges ↔ e ∈ c.edges :=
  (c.rotate_edges u h).perm.mem_iff

/-! ### Walk slicing utilities (`walkTake`, `walkDrop`, `walkRot`, `takeUntilPred`) -/

def walkTake {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (w : G.Walk u v) (k : ℕ), G.Walk u (w.getVert k)
  | _, _, .nil, 0 => .nil
  | _, _, .nil, _ + 1 => .nil
  | _, _, .cons _ _, 0 => .nil
  | _, _, .cons h p, k + 1 => .cons h (walkTake p k)

def walkDrop {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (w : G.Walk u v) (k : ℕ), G.Walk (w.getVert k) v
  | _, _, .nil, 0 => .nil
  | _, _, .nil, _ + 1 => .nil
  | _, _, .cons h p, 0 => .cons h p
  | _, _, .cons _ p, k + 1 => walkDrop p k

lemma length_walkTake {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (k : ℕ) : (walkTake w k).length = min k w.length := by
  induction w generalizing k with
  | nil => cases k <;> simp [walkTake]
  | cons _ p ih =>
    cases k with
    | zero => simp [walkTake]; rfl
    | succ k => simp [walkTake, ih k]

lemma length_walkDrop {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (k : ℕ) : (walkDrop w k).length = w.length - k := by
  induction w generalizing k with
  | nil => cases k <;> simp [walkDrop]
  | cons _ p ih =>
    cases k with
    | zero => simp [walkDrop]; rfl
    | succ k => simp [walkDrop, ih k]

lemma getVert_walkTake {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (k j : ℕ) (hj : j ≤ k) :
    (walkTake w k).getVert j = w.getVert j := by
  induction w generalizing k j with
  | nil => cases k <;> simp [walkTake]
  | cons _ p ih =>
    cases k with
    | zero =>
      have : j = 0 := by omega
      subst this; simp [walkTake]; rfl
    | succ k =>
      cases j with
      | zero => simp [walkTake]
      | succ j => simp [walkTake, ih k j (by omega)]

lemma getVert_walkDrop {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (k j : ℕ) :
    (walkDrop w k).getVert j = w.getVert (k + j) := by
  induction w generalizing k j with
  | nil => cases k <;> simp [walkDrop]
  | cons _ p ih =>
    cases k with
    | zero => simp [walkDrop]; rfl
    | succ k =>
      simp only [walkDrop, ih k j, SimpleGraph.Walk.getVert_cons_succ, Nat.succ_add]

lemma edges_walkTake {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (k : ℕ) : (walkTake w k).edges = w.edges.take k := by
  induction w generalizing k with
  | nil => cases k <;> simp [walkTake]
  | cons _ p ih =>
    cases k with
    | zero => simp [walkTake]; rfl
    | succ k => simp [walkTake, ih k]

lemma edges_walkDrop {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (k : ℕ) : (walkDrop w k).edges = w.edges.drop k := by
  induction w generalizing k with
  | nil => cases k <;> simp [walkDrop]
  | cons _ p ih =>
    cases k with
    | zero => simp [walkDrop]; rfl
    | succ k => simp [walkDrop, ih k]

lemma support_walkTake {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (k : ℕ) : (walkTake w k).support = w.support.take (k + 1) := by
  induction w generalizing k with
  | nil => cases k <;> simp [walkTake]
  | cons _ p ih =>
    cases k with
    | zero => simp [walkTake]; rfl
    | succ k => simp [walkTake, ih k]

lemma support_walkDrop {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (k : ℕ) (hk : k ≤ w.length) :
    (walkDrop w k).support = w.support.drop k := by
  induction w generalizing k with
  | nil =>
    have hk0 : k = 0 := by simpa using hk
    subst hk0; simp [walkDrop]
  | cons _ p ih =>
    cases k with
    | zero => simp [walkDrop]; rfl
    | succ k =>
      simp only [walkDrop, SimpleGraph.Walk.support_cons, List.drop_succ_cons]
      exact ih k (by simpa using hk)

lemma isPath_walkTake {V : Type*} {G : SimpleGraph V} {u v : V}
    {w : G.Walk u v} (hw : w.IsPath) (k : ℕ) : (walkTake w k).IsPath :=
  SimpleGraph.Walk.IsPath.mk' (by rw [support_walkTake]; exact hw.support_nodup.take)

lemma isPath_walkDrop {V : Type*} {G : SimpleGraph V} {u v : V}
    {w : G.Walk u v} (hw : w.IsPath) (k : ℕ) (hk : k ≤ w.length) : (walkDrop w k).IsPath :=
  SimpleGraph.Walk.IsPath.mk' (by rw [support_walkDrop w k hk]; exact hw.support_nodup.drop)

/-- Cyclic rotation of a closed walk by `k` steps. -/
def walkRot {V : Type*} {G : SimpleGraph V} {u : V} (w : G.Walk u u) (k : ℕ) :
    G.Walk (w.getVert k) (w.getVert k) :=
  (walkDrop w k).append (walkTake w k)

lemma length_walkRot {V : Type*} {G : SimpleGraph V} {u : V}
    (w : G.Walk u u) {k : ℕ} (hk : k ≤ w.length) :
    (walkRot w k).length = w.length := by
  simp only [walkRot, SimpleGraph.Walk.length_append, length_walkDrop, length_walkTake]
  omega

lemma edges_walkRot {V : Type*} {G : SimpleGraph V} {u : V}
    (w : G.Walk u u) (k : ℕ) :
    (walkRot w k).edges = w.edges.drop k ++ w.edges.take k := by
  simp [walkRot, SimpleGraph.Walk.edges_append, edges_walkDrop, edges_walkTake]

lemma mem_edges_walkRot {V : Type*} {G : SimpleGraph V} {u : V}
    (w : G.Walk u u) (k : ℕ) (e : Sym2 V) :
    e ∈ (walkRot w k).edges ↔ e ∈ w.edges := by
  rw [edges_walkRot, List.mem_append, List.mem_iff_getElem, List.mem_iff_getElem,
    List.mem_iff_getElem]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · rw [List.length_drop] at hi
      exact ⟨k + i, by omega, by simp⟩
    · rw [List.length_take] at hi
      exact ⟨i, by omega, by simp⟩
  · rintro ⟨i, hi, rfl⟩
    by_cases h : i < k
    · right
      refine ⟨i, by rw [List.length_take]; omega, by simp⟩
    · left
      refine ⟨i - k, by rw [List.length_drop]; omega, by
        have : k + (i - k) = i := by omega
        simp [this]⟩

lemma getVert_walkRot {V : Type*} {G : SimpleGraph V} {u : V}
    (w : G.Walk u u) {k j : ℕ} (hk : k ≤ w.length) (hj : j ≤ w.length) :
    (walkRot w k).getVert j = w.getVert ((k + j) % w.length) := by
  by_cases h0 : w.length = 0
  · have hk0 : k = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hk0 hj0; simp [walkRot]
  · by_cases hkw : k = w.length
    · subst hkw
      simp only [walkRot, SimpleGraph.Walk.getVert_append, length_walkDrop, Nat.sub_self,
        Nat.add_mod_left]
      by_cases hj0 : j = 0
      · subst hj0
        simp [SimpleGraph.Walk.getVert_zero]
      · rw [ite_eq_right (by omega), Nat.sub_zero, getVert_walkTake w w.length j hj]
        by_cases hjl : j < w.length
        · rw [Nat.mod_eq_of_lt hjl]
        · have : j = w.length := by omega
          subst this
          rw [Nat.mod_self, SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
    · simp only [walkRot, SimpleGraph.Walk.getVert_append, length_walkDrop]
      split_ifs with hlt
      · rw [getVert_walkDrop]
        by_cases hsum : k + j < w.length
        · rw [Nat.mod_eq_of_lt hsum]
        · have heq : k + j = w.length := by omega
          rw [heq, Nat.mod_self, SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
      · rw [getVert_walkTake w k (j - (w.length - k)) (by omega)]
        have hmod : (k + j) % w.length = j - (w.length - k) := by
          have h1 : k + j = w.length + (j - (w.length - k)) := by omega
          have h2 : j - (w.length - k) < w.length := by omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt h2]
        rw [hmod]

lemma isCycle_walkRot {V : Type*} {G : SimpleGraph V} {u : V}
    {w : G.Walk u u} (hw : w.IsCycle) {k : ℕ} (hk : k ≤ w.length) :
    (walkRot w k).IsCycle := by
  have hlen : (walkRot w k).length = w.length := length_walkRot w hk
  have hn3 : 3 ≤ w.length := hw.three_le_length
  have hne : (walkRot w k) ≠ .nil := by
    intro h; have hl := congr_arg SimpleGraph.Walk.length h
    rw [hlen, SimpleGraph.Walk.length_nil] at hl; omega
  have htrail : (walkRot w k).IsTrail := by
    refine ⟨?_⟩
    rw [edges_walkRot]
    have hperm : (w.edges.drop k ++ w.edges.take k).Perm w.edges :=
      (List.perm_append_comm).trans (by rw [List.take_append_drop])
    exact hperm.nodup_iff.mpr hw.edges_nodup
  refine ⟨⟨htrail, hne⟩, ?_⟩
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq
  simp only [Fin.mk.injEq]
  have hlen_t : (walkRot w k).support.tail.length = w.length := by
    simp [SimpleGraph.Walk.length_support, hlen]
  rw [hlen_t] at hi hj
  have hgi : (walkRot w k).support.tail[i]'(by rwa [hlen_t]) =
      w.getVert ((k + (i + 1)) % w.length) := by
    rw [List.getElem_tail, SimpleGraph.Walk.support_getElem_eq_getVert,
      getVert_walkRot w hk (by omega)]
  have hgj : (walkRot w k).support.tail[j]'(by rwa [hlen_t]) =
      w.getVert ((k + (j + 1)) % w.length) := by
    rw [List.getElem_tail, SimpleGraph.Walk.support_getElem_eq_getVert,
      getVert_walkRot w hk (by omega)]
  have hveq : w.getVert ((k + (i + 1)) % w.length) = w.getVert ((k + (j + 1)) % w.length) := by
    have := heq; simpa only [hgi, hgj] using this
  let normIdx : ℕ → ℕ := fun t => if t % w.length = 0 then w.length else t % w.length
  have hnorm_eq : ∀ t, w.getVert (normIdx t) = w.getVert (t % w.length) := fun t => by
    dsimp [normIdx]
    split_ifs with h0
    · rw [h0, SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
    · rfl
  have hnorm_mem : ∀ t, 1 ≤ normIdx t ∧ normIdx t ≤ w.length := fun t => by
    dsimp [normIdx]
    have hlt := Nat.mod_lt t (by omega : 0 < w.length)
    split_ifs with h0 <;> omega
  have hinj_res := hw.getVert_injOn (hnorm_mem (k + (i + 1))) (hnorm_mem (k + (j + 1)))
    (by rw [hnorm_eq, hnorm_eq]; exact hveq)
  have hmod_eq : (k + (i + 1)) % w.length = (k + (j + 1)) % w.length := by
    dsimp [normIdx] at hinj_res
    split_ifs at hinj_res with h1 h2
    · rw [h1, h2]
    · have := Nat.mod_lt (k + (j + 1)) (by omega : 0 < w.length); omega
    · have := Nat.mod_lt (k + (i + 1)) (by omega : 0 < w.length); omega
    · exact hinj_res
  have hcongr : (k + (i + 1)) ≡ (k + (j + 1)) [MOD w.length] := hmod_eq
  have : (i + 1) % w.length = (j + 1) % w.length := Nat.ModEq.add_left_cancel' k hcongr
  have hpos1 : i + 1 = (i + 1) % w.length ∨ i + 1 = w.length := by
    by_cases h : i + 1 < w.length
    · left; exact (Nat.mod_eq_of_lt h).symm
    · right; omega
  have hpos2 : j + 1 = (j + 1) % w.length ∨ j + 1 = w.length := by
    by_cases h : j + 1 < w.length
    · left; exact (Nat.mod_eq_of_lt h).symm
    · right; omega
  rcases hpos1 with h1 | h1 <;> rcases hpos2 with h2 | h2
  · omega
  · rw [h2, Nat.mod_self] at this; rw [this] at h1; omega
  · rw [h1, Nat.mod_self] at this; rw [← this] at h2; omega
  · omega

/-- Prefix of a walk up to the first vertex satisfying a decidable predicate `Q`. -/
def takeUntilPred {V : Type*} {G : SimpleGraph V} (Q : V → Prop) [DecidablePred Q] :
    ∀ {u v : V} (p : G.Walk u v), Q v →
      Σ z : V, {q : G.Walk u z // Q z ∧ q.length ≤ p.length ∧
        (∀ x ∈ q.support.dropLast, ¬ Q x) ∧
        (∀ x ∈ q.support, x ∈ p.support) ∧
        (∀ e ∈ q.edges, e ∈ p.edges) ∧
        (p.IsPath → q.IsPath)}
  | _, _, .nil, hv => ⟨_, .nil, hv, le_rfl, by simp, by simp, by simp, fun h => h⟩
  | u, _, .cons h q', hv =>
    if hu : Q u then
      ⟨u, .nil, hu, Nat.zero_le _, by simp, by simp, by simp, fun _ => SimpleGraph.Walk.IsPath.nil⟩
    else
      let ⟨z, r, hz, hlen, hdrop, hsupp, hedges, hpath⟩ := takeUntilPred Q q' hv
      ⟨z, .cons h r, hz, Nat.succ_le_succ hlen, by
          intro x hx
          have hne_s : r.support ≠ [] := SimpleGraph.Walk.support_ne_nil r
          rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil hne_s, List.mem_cons] at hx
          rcases hx with rfl | hx'
          · exact hu
          · exact hdrop x hx',
        by
          intro x hx
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx ⊢
          rcases hx with rfl | hx'
          · left; rfl
          · right; exact hsupp x hx',
        by
          intro e he
          simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he ⊢
          rcases he with rfl | he'
          · left; rfl
          · right; exact hedges e he',
        by
          intro hp
          rw [SimpleGraph.Walk.cons_isPath_iff] at hp ⊢
          exact ⟨hpath hp.1, fun hmem => hp.2 (hsupp u hmem)⟩⟩

private lemma cycle_has_edge_not_mem {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u₁ u₂ : V} {w₁ : G.Walk u₁ u₁} {w₂ : G.Walk u₂ u₂}
    (hc₁ : w₁.IsCycle) (hc₂ : w₂.IsCycle)
    (hdiff : w₁.edges.toFinset ≠ w₂.edges.toFinset) :
    ∃ e ∈ w₁.edges, e ∉ w₂.edges.toFinset := by
  by_contra hall; push Not at hall
  have hsub : w₁.edges.toFinset ⊆ w₂.edges.toFinset := fun e he => hall e (List.mem_toFinset.mp he)
  have hhex : ∃ e ∈ w₂.edges, e ∉ w₁.edges := by
    by_contra hall₂; push Not at hall₂
    exact hdiff (Finset.Subset.antisymm hsub (fun e he =>
      List.mem_toFinset.mpr (hall₂ e (List.mem_toFinset.mp he))))
  rcases hhex with ⟨e₀, he₀, he₀_not⟩
  rcases List.getElem_of_mem he₀ with ⟨k₀, hk₀, rfl⟩
  have hn₂ : 3 ≤ w₂.length := hc₂.three_le_length
  have hk₀' : k₀ < w₂.length := by rwa [SimpleGraph.Walk.length_edges] at hk₀
  -- Rotate w₂ so that e₀ is its last edge (at index n₂ - 1), then take its first n₂ - 1 edges.
  let r₂ := walkRot w₂ ((k₀ + 1) % w₂.length)
  have hr₂_cy : r₂.IsCycle := isCycle_walkRot hc₂ (Nat.mod_lt _ (by omega) |> le_of_lt)
  have hr₂_len : r₂.length = w₂.length := length_walkRot w₂ (Nat.mod_lt _ (by omega) |> le_of_lt)
  let p := walkTake r₂ (r₂.length - 1)
  have hp_len : p.length = r₂.length - 1 := by rw [length_walkTake]; omega
  have hp_path : p.IsPath := by
    refine SimpleGraph.Walk.IsPath.mk' ?_
    rw [support_walkTake]
    have hlen_s : r₂.support.length = r₂.length + 1 := r₂.length_support
    have hdl_eq : r₂.support.take (r₂.length - 1 + 1) = r₂.support.dropLast := by
      have : r₂.length - 1 + 1 = r₂.support.length - 1 := by omega
      rw [this, List.dropLast_eq_take]
    rw [hdl_eq]
    have hperm := SimpleGraph.Walk.tail_support_perm_dropLast_support r₂
    exact hperm.nodup_iff.mp hr₂_cy.support_nodup
  have he₀_last : r₂.edges[r₂.length - 1]'(by rw [SimpleGraph.Walk.length_edges]; omega) =
      w₂.edges[k₀]'hk₀ := by
    have hrot_e : r₂.edges = w₂.edges.drop ((k₀ + 1) % w₂.length) ++
        w₂.edges.take ((k₀ + 1) % w₂.length) := edges_walkRot w₂ _
    by_cases hwrap : k₀ + 1 = w₂.length
    · have hm : (k₀ + 1) % w₂.length = 0 := by rw [hwrap, Nat.mod_self]
      have : r₂.edges = w₂.edges := by rw [hrot_e, hm]; simp
      have hkeq : w₂.length - 1 = k₀ := by omega
      simp [this, hr₂_len, hkeq]
    · have hlt : k₀ + 1 < w₂.length := by omega
      have hm : (k₀ + 1) % w₂.length = k₀ + 1 := Nat.mod_eq_of_lt hlt
      simp only [hrot_e, hm, hr₂_len]
      have hdlen : (w₂.edges.drop (k₀ + 1)).length = w₂.length - (k₀ + 1) := by
        rw [List.length_drop, SimpleGraph.Walk.length_edges]
      rw [List.getElem_append_right (by omega)]
      simp only [hdlen]
      have : w₂.length - 1 - (w₂.length - (k₀ + 1)) = k₀ := by omega
      simp [this]
  have hw₁_in_p : ∀ e ∈ w₁.edges, e ∈ p.edges := by
    intro e he
    have he_r₂ : e ∈ r₂.edges := (mem_edges_walkRot w₂ _ e).mpr (List.mem_toFinset.mp (hall e he))
    rcases List.getElem_of_mem he_r₂ with ⟨i, hi, rfl⟩
    have hi' : i < r₂.length := by rwa [SimpleGraph.Walk.length_edges] at hi
    have hne_last : i ≠ r₂.length - 1 := fun h => by
      subst h
      rw [he₀_last] at he
      exact he₀_not he
    rw [edges_walkTake]
    exact List.mem_iff_getElem.mpr ⟨i, by rw [List.length_take, SimpleGraph.Walk.length_edges]; omega, by simp⟩
  -- Every vertex of w₁ lies in p.support; pick one maximizing its index along p!
  have hw₁_supp_p : ∀ v ∈ w₁.support, v ∈ p.support := by
    intro v hv
    have hne : ¬ (w₁.rotate v hv).Nil := fun h => by
      have h0 : (w₁.rotate v hv).length = 0 := SimpleGraph.Walk.Nil.length_eq_zero h
      rw [SimpleGraph.Walk.length_rotate] at h0
      have := hc₁.three_le_length; omega
    cases hcase : w₁.rotate v hv with
    | nil => exact absurd (by simp [hcase]) hne
    | @cons _ w _ hadj rest =>
      have he : s(v, w) ∈ p.edges := hw₁_in_p _ (by
        rw [← mem_edges_rotate_iff w₁ v hv, hcase]; simp)
      exact SimpleGraph.Walk.fst_mem_support_of_mem_edges p he
  let idxOf : V → ℕ := fun v => p.support.idxOf v
  have hS_ne : w₁.support.toFinset.Nonempty := ⟨u₁, List.mem_toFinset.mpr w₁.start_mem_support⟩
  obtain ⟨v, hv_mem, hv_max⟩ := w₁.support.toFinset.exists_max_image idxOf hS_ne
  have hv : v ∈ w₁.support := List.mem_toFinset.mp hv_mem
  have hv_p : v ∈ p.support := hw₁_supp_p v hv
  set k := idxOf v
  have hk_le : k ≤ p.length := by
    have : k < p.support.length := List.idxOf_lt_length_of_mem hv_p
    rw [p.length_support] at this; omega
  have hpk : p.getVert k = v := by
    rw [SimpleGraph.Walk.getVert_eq_support_getElem p hk_le]
    exact List.getElem_idxOf (List.idxOf_lt_length_of_mem hv_p)
  -- v has two distinct neighbors in w₁!
  let rw₁ := w₁.rotate v hv
  have hrw₁_cy : rw₁.IsCycle := (w₁.isCycle_rotate hv).mpr hc₁
  have hrw₁_len : 3 ≤ rw₁.length := hrw₁_cy.three_le_length
  let a₁ := rw₁.getVert 1
  let a₂ := rw₁.getVert (rw₁.length - 1)
  have ha₁_ne_a₂ : a₁ ≠ a₂ := fun heq => by
    have := hrw₁_cy.getVert_injOn ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ heq
    omega
  have he₁_in : s(v, a₁) ∈ p.edges := hw₁_in_p _ (by
    rw [← mem_edges_rotate_iff w₁ v hv]
    have hge := rw₁.getElem_edges (i := 0) (by rw [SimpleGraph.Walk.length_edges]; omega)
    have : rw₁.edges[0]'(by rw [SimpleGraph.Walk.length_edges]; omega) = s(v, a₁) := by
      simpa [a₁] using hge
    rw [← this]; exact List.getElem_mem _)
  have he₂_in : s(v, a₂) ∈ p.edges := hw₁_in_p _ (by
    rw [← mem_edges_rotate_iff w₁ v hv]
    have hge := rw₁.getElem_edges (i := rw₁.length - 1) (by rw [SimpleGraph.Walk.length_edges]; omega)
    have : rw₁.edges[rw₁.length - 1]'(by rw [SimpleGraph.Walk.length_edges]; omega) = s(a₂, v) := by
      have h1 : rw₁.length - 1 + 1 = rw₁.length := by omega
      rw [h1, SimpleGraph.Walk.getVert_length] at hge
      exact hge
    rw [Sym2.eq_swap, ← this]; exact List.getElem_mem _)
  have hnb_bound : ∀ a : V, s(v, a) ∈ p.edges → a ∈ w₁.support →
      a = p.getVert (k - 1) ∨ (k + 1 ≤ p.length ∧ a = p.getVert (k + 1)) := by
    intro a he ha_w
    rcases List.getElem_of_mem he with ⟨i, hi, heq⟩
    have hi' : i < p.length := by rwa [SimpleGraph.Walk.length_edges] at hi
    rw [p.getElem_edges hi] at heq
    have hpair := Sym2.eq_iff.mp heq
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hik : i = k := hp_path.getVert_injOn (show i ≤ p.length by omega)
        (show k ≤ p.length by omega) (h1.trans hpk.symm)
      subst hik
      exact Or.inr ⟨by omega, h2.symm⟩
    · have hik : i + 1 = k := hp_path.getVert_injOn (show i + 1 ≤ p.length by omega)
        (show k ≤ p.length by omega) (h2.trans hpk.symm)
      left; have : i = k - 1 := by omega
      subst this; exact h1.symm
  have hcontra : ∀ a : V, a ∈ w₁.support → k + 1 ≤ p.length → a = p.getVert (k + 1) → False := by
    intro a ha hkp heqa
    have hidx : idxOf a = k + 1 := by
      have hlt : k + 1 < p.support.length := by rw [p.length_support]; omega
      dsimp only [idxOf]
      rw [heqa, ← SimpleGraph.Walk.support_getElem_eq_getVert p hlt]
      exact List.Nodup.idxOf_getElem hp_path.support_nodup (k + 1) hlt
    have hle := hv_max a (List.mem_toFinset.mpr ha)
    omega
  have ha₁_w : a₁ ∈ w₁.support :=
    (SimpleGraph.Walk.mem_support_rotate_iff w₁ v hv).mp (rw₁.getVert_mem_support 1)
  have ha₂_w : a₂ ∈ w₁.support :=
    (SimpleGraph.Walk.mem_support_rotate_iff w₁ v hv).mp (rw₁.getVert_mem_support (rw₁.length - 1))
  rcases hnb_bound a₁ he₁_in ha₁_w with h1 | ⟨hkp, h1⟩
  · rcases hnb_bound a₂ he₂_in ha₂_w with h2 | ⟨hkp, h2⟩
    · exact ha₁_ne_a₂ (h1.trans h2.symm)
    · exact hcontra a₂ ha₂_w hkp h2
  · exact hcontra a₁ ha₁_w hkp h1

/-- Proposition 3.3 (`disj`): In a simple graph with no even circuit of length
`≤ 2 * M`, any two simple odd cycles of length `≤ M` with distinct edge sets
are vertex-disjoint. -/
theorem odd_cycles_vertex_disjoint {V : Type*} [DecidableEq V] {G : SimpleGraph V} {M : ℕ}
    (hno : ¬ HasEvenCircuitLe G (2 * M))
    {u₁ u₂ : V} {w₁ : G.Walk u₁ u₁} {w₂ : G.Walk u₂ u₂}
    (hc₁ : w₁.IsCycle) (hc₂ : w₂.IsCycle)
    (ho₁ : Odd w₁.length) (ho₂ : Odd w₂.length)
    (hl₁ : w₁.length ≤ M) (hl₂ : w₂.length ≤ M)
    (hdiff : w₁.edges.toFinset ≠ w₂.edges.toFinset)
    {x : V} (hx₁ : x ∈ w₁.support) (hx₂ : x ∈ w₂.support) : False := by
  let E₂ : Finset (Sym2 V) := w₂.edges.toFinset
  let S₂ : Finset V := w₂.support.toFinset
  by_cases hdisj : Disjoint w₁.edges.toFinset E₂
  · -- Case 1: edge-disjoint => concatenate at x
    let r₁ := w₁.rotate x hx₁
    let r₂ := w₂.rotate x hx₂
    refine hno ⟨x, r₁.append r₂, ⟨⟨?_⟩, ?_⟩, ?_, ?_⟩
    · rw [SimpleGraph.Walk.edges_append, List.nodup_append]
      refine ⟨((w₁.isCycle_rotate hx₁).mpr hc₁).edges_nodup,
        ((w₂.isCycle_rotate hx₂).mpr hc₂).edges_nodup, fun e₁ h1 e₂ h2 heq => ?_⟩
      subst heq
      exact Finset.disjoint_left.mp hdisj
        (List.mem_toFinset.mpr ((mem_edges_rotate_iff w₁ x hx₁).mp h1))
        (List.mem_toFinset.mpr ((mem_edges_rotate_iff w₂ x hx₂).mp h2))
    · intro hnil
      have hl := congr_arg SimpleGraph.Walk.length hnil
      rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_rotate,
        SimpleGraph.Walk.length_rotate, SimpleGraph.Walk.length_nil] at hl
      have := hc₁.three_le_length; omega
    · rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_rotate,
        SimpleGraph.Walk.length_rotate]
      exact ho₁.add_odd ho₂
    · rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_rotate,
        SimpleGraph.Walk.length_rotate]
      omega
  · -- Case 2: share an edge, distinct edge sets => find transition vertex and split
    have hout : ∃ e ∈ w₁.edges, e ∉ E₂ := cycle_has_edge_not_mem hc₁ hc₂ hdiff
    have hin : ∃ e ∈ w₁.edges, e ∈ E₂ := by
      rw [Finset.not_disjoint_iff] at hdisj
      rcases hdisj with ⟨e, h1, h2⟩
      exact ⟨e, List.mem_toFinset.mp h1, h2⟩
    set n₁ := w₁.length
    have hn₁ : 3 ≤ n₁ := hc₁.three_le_length
    let f : ℕ → Bool := fun i =>
      if h : i < w₁.edges.length then decide (w₁.edges[i]'h ∈ E₂) else false
    have htrans : ∃ i < n₁, f i = true ∧ f ((i + 1) % n₁) = false := by
      rcases hin with ⟨e₁, h₁, hE₁⟩
      rcases hout with ⟨e₂, h₂, hE₂⟩
      rcases List.getElem_of_mem h₁ with ⟨i₀, hi₀, rfl⟩
      rcases List.getElem_of_mem h₂ with ⟨j₀, hj₀, rfl⟩
      have hi₀' : i₀ < n₁ := by rwa [SimpleGraph.Walk.length_edges] at hi₀
      have hj₀' : j₀ < n₁ := by rwa [SimpleGraph.Walk.length_edges] at hj₀
      by_contra hno_t; push Not at hno_t
      have hall : ∀ d : ℕ, f ((i₀ + d) % n₁) = true := by
        intro d
        induction d with
        | zero =>
          simp only [add_zero, Nat.mod_eq_of_lt hi₀', f, dite_eq_left hi₀]
          exact decide_eq_true hE₁
        | succ d ih =>
          have hstep := hno_t ((i₀ + d) % n₁) (Nat.mod_lt _ (by omega)) ih
          have hmod : ((i₀ + d) % n₁ + 1) % n₁ = (i₀ + (d + 1)) % n₁ := by
            rw [Nat.mod_add_mod, Nat.add_assoc]
          cases hval : f ((i₀ + (d + 1)) % n₁)
          · exact absurd (by simpa [hmod] using hval) hstep
          · rfl
      have hspec := hall (j₀ + n₁ - i₀)
      have heq : (i₀ + (j₀ + n₁ - i₀)) % n₁ = j₀ := by
        have : i₀ + (j₀ + n₁ - i₀) = j₀ + n₁ := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj₀']
      rw [heq] at hspec
      simp only [f, dite_eq_left hj₀, decide_eq_true_iff] at hspec
      exact hE₂ hspec
    rcases htrans with ⟨i, hi, hti, hfi⟩
    set k := (i + 1) % n₁
    have hk : k < n₁ := Nat.mod_lt _ (by omega)
    let r₁ := walkRot w₁ k
    have hr₁_cy : r₁.IsCycle := isCycle_walkRot hc₁ hk.le
    have hr₁_len : r₁.length = n₁ := length_walkRot w₁ hk.le
    have hfirst_not : s(r₁.getVert 0, r₁.getVert 1) ∉ E₂ := by
      have h1 : s(r₁.getVert 0, r₁.getVert 1) = r₁.edges[0]'(by
        rw [SimpleGraph.Walk.length_edges]; omega) := (r₁.getElem_edges _).symm
      rw [h1]
      have hrot_e := edges_walkRot w₁ k
      have hk_e : k < w₁.edges.length := by rw [SimpleGraph.Walk.length_edges]; exact hk
      have h0_eq : r₁.edges[0]'(by rw [SimpleGraph.Walk.length_edges]; omega) = w₁.edges[k]'hk_e := by
        have := congr_arg (fun l => l[0]?) hrot_e
        have hdl : 0 < (w₁.edges.drop k).length := by
          rw [List.length_drop, SimpleGraph.Walk.length_edges]; omega
        have hlen_r1 : 0 < r₁.edges.length := by rw [SimpleGraph.Walk.length_edges]; omega
        rw [List.getElem?_eq_getElem hlen_r1,
          List.getElem?_append_left hdl,
          List.getElem?_drop, Nat.add_zero,
          List.getElem?_eq_getElem hk_e] at this
        exact Option.some.inj this
      rw [h0_eq]
      simp only [f, dite_eq_left hk_e, decide_eq_false_iff_not] at hfi
      exact hfi
    have hlast_in : s(r₁.getVert (n₁ - 1), r₁.getVert 0) ∈ E₂ := by
      have h1 : s(r₁.getVert (n₁ - 1), r₁.getVert 0) = r₁.edges[n₁ - 1]'(by
        rw [SimpleGraph.Walk.length_edges]; omega) := by
        have hge := r₁.getElem_edges (i := n₁ - 1) (by rw [SimpleGraph.Walk.length_edges]; omega)
        have hadd : n₁ - 1 + 1 = r₁.length := by omega
        rw [hadd, SimpleGraph.Walk.getVert_length] at hge
        rw [SimpleGraph.Walk.getVert_zero]
        exact hge.symm
      rw [h1]
      have hrot_e := edges_walkRot w₁ k
      have hi_e : i < w₁.edges.length := by rw [SimpleGraph.Walk.length_edges]; exact hi
      have hl_eq : r₁.edges[n₁ - 1]'(by rw [SimpleGraph.Walk.length_edges]; omega) = w₁.edges[i]'hi_e := by
        have hopt := congr_arg (fun l => l[n₁ - 1]?) hrot_e
        have hlen_r1 : n₁ - 1 < r₁.edges.length := by rw [SimpleGraph.Walk.length_edges]; omega
        rw [List.getElem?_eq_getElem hlen_r1] at hopt
        by_cases hwrap : i + 1 = n₁
        · have hk0 : k = 0 := by simp [k, hwrap]
          have hlst : w₁.edges.drop k ++ w₁.edges.take k = w₁.edges := by simp [hk0]
          rw [hlst, List.getElem?_eq_getElem (by rw [SimpleGraph.Walk.length_edges]; omega)] at hopt
          have hieq : n₁ - 1 = i := by omega
          simpa [hieq] using Option.some.inj hopt
        · have hk_eq : k = i + 1 := Nat.mod_eq_of_lt (by omega)
          have hdlen : (w₁.edges.drop k).length = n₁ - k := by
            rw [List.length_drop, SimpleGraph.Walk.length_edges]
          rw [List.getElem?_append_right (by omega), hdlen,
            List.getElem?_take_of_lt (by omega),
            List.getElem?_eq_getElem (by rw [SimpleGraph.Walk.length_edges]; omega)] at hopt
          have hieq : n₁ - 1 - (n₁ - k) = i := by omega
          simpa [hieq] using Option.some.inj hopt
      rw [hl_eq]
      simp only [f, dite_eq_left hi_e, decide_eq_true_iff] at hti
      exact hti
    -- Both b = r₁.getVert 0 and a = r₁.getVert (n₁ - 1) lie in S₂!
    let b := r₁.getVert 0
    let a := r₁.getVert (n₁ - 1)
    have hbS : b ∈ S₂ := List.mem_toFinset.mpr
      (SimpleGraph.Walk.snd_mem_support_of_mem_edges w₂ (List.mem_toFinset.mp hlast_in))
    have haS : a ∈ S₂ := List.mem_toFinset.mpr
      (SimpleGraph.Walk.fst_mem_support_of_mem_edges w₂ (List.mem_toFinset.mp hlast_in))
    -- Take subwalk r_rest from r₁.getVert 1 to a
    let r_mid : G.Walk (r₁.getVert 1) a :=
      walkDrop (walkTake r₁ (n₁ - 1)) 1 |>.copy (getVert_walkTake r₁ (n₁ - 1) 1 (by omega)) rfl
    have hr_mid_len : r_mid.length = n₁ - 2 := by
      simp only [r_mid, SimpleGraph.Walk.length_copy, length_walkDrop, length_walkTake]
      omega
    have hr_mid_path : r_mid.IsPath := by
      refine (SimpleGraph.Walk.isPath_copy _ _ _).mpr ?_
      have ht_path : (walkTake r₁ (n₁ - 1)).IsPath := by
        refine SimpleGraph.Walk.IsPath.mk' ?_
        rw [support_walkTake]
        have hlen_s : r₁.support.length = n₁ + 1 := by rw [r₁.length_support, hr₁_len]
        have hdl : r₁.support.take (n₁ - 1 + 1) = r₁.support.dropLast := by
          have : n₁ - 1 + 1 = r₁.support.length - 1 := by omega
          rw [this, List.dropLast_eq_take]
        rw [hdl]
        exact (SimpleGraph.Walk.tail_support_perm_dropLast_support r₁).nodup_iff.mp hr₁_cy.support_nodup
      exact isPath_walkDrop ht_path 1 (by rw [length_walkTake]; omega)
    have hb_not_mid : b ∉ r_mid.support := by
      intro hmem
      have hmem' : b ∈ (walkDrop (walkTake r₁ (n₁ - 1)) 1).support := by
        simpa [r_mid] using hmem
      rw [support_walkDrop _ 1 (by rw [length_walkTake]; omega),
        support_walkTake] at hmem'
      rcases List.getElem_of_mem hmem' with ⟨j, hj, hgj⟩
      simp only [List.length_drop, List.length_take] at hj
      have hlen_s : r₁.support.length = n₁ + 1 := by rw [r₁.length_support, hr₁_len]
      simp only [hlen_s] at hj
      have hj_lt : j < n₁ - 1 := by omega
      simp only [List.getElem_drop, List.getElem_take] at hgj
      rw [SimpleGraph.Walk.support_getElem_eq_getVert] at hgj
      have heq : 1 + j = n₁ := hr₁_cy.getVert_injOn
        (show 1 ≤ 1 + j ∧ 1 + j ≤ r₁.length from ⟨by omega, by omega⟩)
        (show 1 ≤ n₁ ∧ n₁ ≤ r₁.length from ⟨by omega, by omega⟩)
        (by
          have h1 : r₁.getVert r₁.length = w₁.getVert k := SimpleGraph.Walk.getVert_length r₁
          have h2 : r₁.getVert 0 = w₁.getVert k := SimpleGraph.Walk.getVert_zero r₁
          rw [hr₁_len] at h1
          exact hgj.trans (h2.trans h1.symm))
      omega
    -- Take prefix of r_mid up to first vertex z ∈ S₂
    obtain ⟨z, q, hzS, hqlen, hqdrop, hqsupp, hqedges, hqpath⟩ :=
      takeUntilPred (· ∈ S₂) r_mid haS
    have hadj_b1 : G.Adj b (r₁.getVert 1) := r₁.adj_getVert_succ (by omega)
    let P₀ : G.Walk b z := SimpleGraph.Walk.cons hadj_b1 q
    have hP₀_path : P₀.IsPath := by
      rw [SimpleGraph.Walk.cons_isPath_iff]
      exact ⟨hqpath hr_mid_path, fun h => hb_not_mid (hqsupp b h)⟩
    have hP₀_len_pos : 1 ≤ P₀.length := by simp [P₀]
    have hP₀_len_le : P₀.length ≤ n₁ - 1 := by simp [P₀]; omega
    have hP₀_no_E₂ : ∀ e ∈ P₀.edges, e ∉ E₂ := by
      intro e he hE
      simp only [P₀, SimpleGraph.Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | heq
      · exact hfirst_not hE
      · -- e ∈ q.edges => its fst lies in q.support.dropLast, hence ∉ S₂!
        rcases List.getElem_of_mem heq with ⟨j, hj, rfl⟩
        have hj' : j < q.length := by rwa [SimpleGraph.Walk.length_edges] at hj
        have hfst_drop : q.getVert j ∈ q.support.dropLast := by
          refine List.mem_iff_getElem.mpr ⟨j, by
            rw [List.length_dropLast, q.length_support]; omega, ?_⟩
          rw [List.getElem_dropLast, SimpleGraph.Walk.support_getElem_eq_getVert]
        have hnotS := hqdrop _ hfst_drop
        rw [q.getElem_edges hj] at hE
        exact hnotS (List.mem_toFinset.mpr
          (SimpleGraph.Walk.fst_mem_support_of_mem_edges w₂ (List.mem_toFinset.mp hE)))
    have hzb : z ≠ b := fun h => by subst h; exact hb_not_mid (hqsupp _ q.end_mem_support)
    -- Split w₂ (rotated to b) at z ∈ w₂.support into two paths P₁, P₂ from b to z
    have hb_w₂ : b ∈ w₂.support := List.mem_toFinset.mp hbS
    have hz_w₂ : z ∈ w₂.support := List.mem_toFinset.mp hzS
    let r₂ := w₂.rotate b hb_w₂
    have hcr₂ : r₂.IsCycle := (w₂.isCycle_rotate hb_w₂).mpr hc₂
    have hz_r₂ : z ∈ r₂.support := (SimpleGraph.Walk.mem_support_rotate_iff w₂ b hb_w₂).mpr hz_w₂
    let P₁ : G.Walk b z := r₂.takeUntil z hz_r₂
    let P₂ : G.Walk b z := (r₂.dropUntil z hz_r₂).reverse
    have hP₁_edges : ∀ e ∈ P₁.edges, e ∈ E₂ := fun e he =>
      List.mem_toFinset.mpr ((mem_edges_rotate_iff w₂ b hb_w₂).mp
        (SimpleGraph.Walk.edges_takeUntil_subset_edges r₂ hz_r₂ he))
    have hP₂_edges : ∀ e ∈ P₂.edges, e ∈ E₂ := fun e he =>
      List.mem_toFinset.mpr ((mem_edges_rotate_iff w₂ b hb_w₂).mp
        (SimpleGraph.Walk.edges_dropUntil_subset_edges r₂ hz_r₂ (by simpa [P₂] using he)))
    have hP₁_path : P₁.IsPath := by
      have hspec := SimpleGraph.Walk.take_spec r₂ hz_r₂
      have hsum_l : P₁.length + (r₂.dropUntil z hz_r₂).length = r₂.length := by
        have := congr_arg SimpleGraph.Walk.length hspec
        rwa [SimpleGraph.Walk.length_append] at this
      have hlen_lt : P₁.length < r₂.length := by
        by_contra hge; push Not at hge
        have hdrop0 : (r₂.dropUntil z hz_r₂).length = 0 := by omega
        exact hzb ((r₂.dropUntil z hz_r₂).eq_of_length_eq_zero hdrop0)
      refine SimpleGraph.Walk.IsPath.mk' ?_
      have hsub : P₁.support.IsPrefix r₂.support.dropLast := by
        have h1 : P₁.support ++ (r₂.dropUntil z hz_r₂).support.tail = r₂.support := by
          have := congr_arg SimpleGraph.Walk.support hspec
          rwa [SimpleGraph.Walk.support_append] at this
        have hne_t : (r₂.dropUntil z hz_r₂).support.tail ≠ [] := by
          intro hnil
          have htl := congr_arg List.length hnil
          simp only [List.length_tail, SimpleGraph.Walk.length_support, List.length_nil] at htl
          omega
        refine ⟨(r₂.dropUntil z hz_r₂).support.tail.dropLast, ?_⟩
        rw [← List.dropLast_append_of_ne_nil hne_t, h1]
      exact (SimpleGraph.Walk.tail_support_perm_dropLast_support r₂).nodup_iff.mp
        hcr₂.support_nodup |>.sublist hsub.sublist
    have hP₂_path : P₂.IsPath := by
      have hspec := SimpleGraph.Walk.take_spec r₂ hz_r₂
      have hP₁_pos : 1 ≤ P₁.length := by
        by_contra h0; push Not at h0
        exact hzb (P₁.eq_of_length_eq_zero (by omega)).symm
      refine SimpleGraph.Walk.IsPath.reverse (SimpleGraph.Walk.IsPath.mk' ?_)
      have h1 : P₁.support.dropLast ++ (r₂.dropUntil z hz_r₂).support = r₂.support := by
        have := congr_arg SimpleGraph.Walk.support hspec
        rwa [SimpleGraph.Walk.support_append_eq_support_dropLast_append] at this
      have hsuf : (r₂.dropUntil z hz_r₂).support <:+ r₂.support.tail := by
        have hne_d : P₁.support.dropLast ≠ [] := by
          intro hnil; have hln := congr_arg List.length hnil
          rw [List.length_dropLast, P₁.length_support, Nat.add_sub_cancel, List.length_nil] at hln
          rw [hln] at hP₁_pos
          exact Nat.not_succ_le_zero 0 hP₁_pos
        refine ⟨P₁.support.dropLast.tail, ?_⟩
        have ht := congr_arg List.tail h1
        rwa [List.tail_append_of_ne_nil hne_d] at ht
      exact hcr₂.support_nodup.sublist hsuf.sublist
    have hsum_P : P₁.length + P₂.length = w₂.length := by
      have hspec := SimpleGraph.Walk.take_spec r₂ hz_r₂
      have := congr_arg SimpleGraph.Walk.length hspec
      rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_rotate] at this
      simpa [P₁, P₂] using this
    have hP₁_pos : 1 ≤ P₁.length := by
      by_contra h0; exact hzb (P₁.eq_of_length_eq_zero (by omega)).symm
    have hP₂_pos : 1 ≤ P₂.length := by
      by_contra h0; exact hzb (P₂.eq_of_length_eq_zero (by omega)).symm
    -- Pick whichever of P₁, P₂ gives even total length with P₀!
    have hmk_contra : ∀ (P : G.Walk b z), P.IsPath → (∀ e ∈ P.edges, e ∈ E₂) →
        Even (P₀.length + P.length) → P.length ≤ w₂.length - 1 → False := by
      intro P hPp hPe hPev hPle
      refine hno ⟨b, P₀.append P.reverse, ⟨⟨?_⟩, ?_⟩, ?_, ?_⟩
      · rw [SimpleGraph.Walk.edges_append, List.nodup_append]
        refine ⟨hP₀_path.edges_nodup, hPp.reverse.edges_nodup, fun e₁ h1 e₂ h2 heq => ?_⟩
        subst heq
        rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at h2
        exact hP₀_no_E₂ e₁ h1 (hPe e₁ h2)
      · intro hnil
        have hl := congr_arg SimpleGraph.Walk.length hnil
        rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_nil] at hl; omega
      · simpa [SimpleGraph.Walk.length_append] using hPev
      · rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]; omega
    by_cases hev : Even (P₀.length + P₁.length)
    · exact hmk_contra P₁ hP₁_path hP₁_edges hev (by omega)
    · have hev₂ : Even (P₀.length + P₂.length) := by
        rcases Nat.not_even_iff_odd.mp hev with ⟨t₁, ht₁⟩
        rcases ho₂ with ⟨t₂, ht₂⟩
        refine ⟨P₀.length + t₂ - t₁, by omega⟩
      exact hmk_contra P₂ hP₂_path hP₂_edges hev₂ (by omega)

/-! ### Cycle extraction from two intersecting shortest paths -/

private lemma hasCycleLe_of_two_paths_adj {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {v₀ u w : V} (p₁ : G.Walk v₀ u) (p₂ : G.Walk v₀ w)
    (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (hadj : G.Adj u w) (hnot₁ : s(u, w) ∉ p₁.edges) (hnot₂ : s(u, w) ∉ p₂.edges) :
    HasCycleLe G (p₁.length + p₂.length + 1) := by
  have hv₀ : v₀ ∈ p₂.support := p₂.start_mem_support
  obtain ⟨x, a₁, hx₂, ha₁_len, ha₁_drop, _, ha₁_edges, ha₁_path'⟩ :=
    takeUntilPred (· ∈ p₂.support) p₁.reverse hv₀
  have ha₁_path : a₁.IsPath := ha₁_path' hp₁.reverse
  have ha₁_le : a₁.length ≤ p₁.length := by simpa using ha₁_len
  have ha₁_no_uw : s(u, w) ∉ a₁.edges := fun h => hnot₁ (by simpa using ha₁_edges _ h)
  by_cases hxw : x = w
  · subst hxw
    have hge2 : 2 ≤ a₁.length := by
      have hne0 : a₁.length ≠ 0 := fun h0 => hadj.ne (a₁.eq_of_length_eq_zero h0)
      have hne1 : a₁.length ≠ 1 := fun h1 => by
        have := a₁.getElem_edges (i := 0) (by rw [SimpleGraph.Walk.length_edges]; omega)
        rw [SimpleGraph.Walk.getVert_zero,
          show (0 + 1 : ℕ) = a₁.length by omega, SimpleGraph.Walk.getVert_length] at this
        exact ha₁_no_uw (this ▸ List.getElem_mem _)
      omega
    refine ⟨x, SimpleGraph.Walk.cons hadj.symm a₁, ?_, by simp; omega⟩
    rw [SimpleGraph.Walk.cons_isCycle_iff]
    exact ⟨ha₁_path, fun h => ha₁_no_uw (by rwa [Sym2.eq_swap])⟩
  · have hx_rev : x ∈ p₂.reverse.support := by
      rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse]
    let a₂ : G.Walk w x := p₂.reverse.takeUntil x hx_rev
    have ha₂_path : a₂.IsPath := hp₂.reverse.takeUntil hx_rev
    have ha₂_le : a₂.length ≤ p₂.length := by
      have hsp := congr_arg SimpleGraph.Walk.length (p₂.reverse.take_spec hx_rev)
      rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse] at hsp
      change a₂.length + _ = p₂.length at hsp; omega
    have ha₂_supp : ∀ y ∈ a₂.support, y ∈ p₂.support := fun y hy => by
      simpa using SimpleGraph.Walk.support_takeUntil_subset_support p₂.reverse hx_rev hy
    have ha₂_edges : ∀ e ∈ a₂.edges, e ∈ p₂.edges := fun e he => by
      simpa using SimpleGraph.Walk.edges_takeUntil_subset_edges p₂.reverse hx_rev he
    let q : G.Walk w u := a₂.append a₁.reverse
    have hq_path : q.IsPath := by
      refine SimpleGraph.Walk.IsPath.mk' ?_
      rw [SimpleGraph.Walk.support_append, List.nodup_append]
      refine ⟨ha₂_path.support_nodup, ha₁_path.reverse.support_nodup.tail, fun y₁ hy₂ y₂ hy₁ heq => ?_⟩
      subst heq
      have hdl : y₁ ∈ a₁.support.dropLast := by
        rw [SimpleGraph.Walk.support_reverse, List.tail_reverse, List.mem_reverse] at hy₁
        exact hy₁
      exact ha₁_drop y₁ hdl (ha₂_supp y₁ hy₂)
    have hnot_q : s(u, w) ∉ q.edges := by
      rw [SimpleGraph.Walk.edges_append, List.mem_append]
      rintro (h | h)
      · exact hnot₂ (ha₂_edges _ h)
      · exact ha₁_no_uw (by simpa using h)
    refine ⟨u, SimpleGraph.Walk.cons hadj q, ?_, by simp [q]; omega⟩
    rw [SimpleGraph.Walk.cons_isCycle_iff]
    exact ⟨hq_path, hnot_q⟩

private lemma hasCycleLe_of_two_paths_wedge {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {v₀ u w₁ w₂ : V} (p₁ : G.Walk v₀ w₁) (p₂ : G.Walk v₀ w₂)
    (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (h₁ : G.Adj u w₁) (h₂ : G.Adj u w₂) (hne : w₁ ≠ w₂)
    (hu₁ : u ∉ p₁.support) (hu₂ : u ∉ p₂.support) :
    HasCycleLe G (p₁.length + p₂.length + 2) := by
  have hv₀ : v₀ ∈ p₂.support := p₂.start_mem_support
  obtain ⟨x, a₁, hx₂, ha₁_len, ha₁_drop, ha₁_supp, _, ha₁_path'⟩ :=
    takeUntilPred (· ∈ p₂.support) p₁.reverse hv₀
  have ha₁_path : a₁.IsPath := ha₁_path' hp₁.reverse
  have ha₁_le : a₁.length ≤ p₁.length := by simpa using ha₁_len
  let a₂ : G.Walk x w₂ := p₂.dropUntil x hx₂
  have ha₂_path : a₂.IsPath := hp₂.dropUntil hx₂
  have ha₂_le : a₂.length ≤ p₂.length := by
    have hsp := congr_arg SimpleGraph.Walk.length (p₂.take_spec hx₂)
    rw [SimpleGraph.Walk.length_append] at hsp
    change _ + a₂.length = p₂.length at hsp; omega
  have ha₂_supp : ∀ y ∈ a₂.support, y ∈ p₂.support := fun y hy =>
    SimpleGraph.Walk.support_dropUntil_subset_support p₂ hx₂ hy
  let q : G.Walk w₁ w₂ := a₁.append a₂
  have hq_path : q.IsPath := by
    refine SimpleGraph.Walk.IsPath.mk' ?_
    rw [SimpleGraph.Walk.support_append_eq_support_dropLast_append, List.nodup_append]
    refine ⟨ha₁_path.support_nodup.sublist (List.dropLast_sublist _), ha₂_path.support_nodup,
      fun y₁ hy₁ y₂ hy₂ heq => by subst heq; exact ha₁_drop y₁ hy₁ (ha₂_supp y₁ hy₂)⟩
  have hu_q : u ∉ q.support := by
    rw [SimpleGraph.Walk.support_append, List.mem_append]
    rintro (h | h)
    · exact hu₁ (by simpa using ha₁_supp u h)
    · exact hu₂ (ha₂_supp u (List.mem_of_mem_tail h))
  let r : G.Walk w₁ u := q.concat h₂.symm
  have hr_path : r.IsPath := by
    refine SimpleGraph.Walk.IsPath.mk' ?_
    rw [SimpleGraph.Walk.support_concat, List.nodup_append]
    exact ⟨hq_path.support_nodup, List.nodup_singleton _, fun x hx y hy heq => by
      subst heq; rw [List.mem_singleton] at hy; subst hy; exact hu_q hx⟩
  have hnot_r : s(u, w₁) ∉ r.edges := by
    rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
    rintro (h | h)
    · exact hu_q (SimpleGraph.Walk.fst_mem_support_of_mem_edges q h)
    · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact h₁.ne h2.symm
      · exact hne h2
  refine ⟨u, SimpleGraph.Walk.cons h₁ r, ?_, by simp [r, q]; omega⟩
  rw [SimpleGraph.Walk.cons_isCycle_iff]
  exact ⟨hr_path, hnot_r⟩

/-- Lemma 4.1 (`edgecount`): In any finite simple graph `G` with
`|E| ≥ (1 + c) |V|` (`c > 0`), there is a simple cycle of length at most
`2 * (1 + ⌈(c + 1) / c⌉ * ⌊log₂ |V|⌋) + 1`. -/
theorem exists_cycle_le_of_edges_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {c : ℝ} (hc : 0 < c)
    (hE : (1 + c) * (Fintype.card V : ℝ) ≤ (G.edgeFinset.card : ℝ))
    (hV : 0 < Fintype.card V) :
    HasCycleLe G (2 * (1 + Nat.ceil ((c + 1) / c) * Nat.log 2 (Fintype.card V)) + 1) := by
  let s : ℕ := Nat.ceil ((c + 1) / c)
  have hs_ge : (c + 1) / c ≤ (s : ℝ) := Nat.le_ceil _
  have hs2 : 2 ≤ s := by
    have : (1 : ℝ) < (c + 1) / c := by rw [one_lt_div hc]; linarith
    have : (1 : ℝ) < (s : ℝ) := this.trans_le hs_ge
    have : 1 < s := by exact_mod_cast this
    omega
  have hs_ineq : (s : ℝ) ≤ (1 + c) * ((s : ℝ) - 1) := by
    have hmul : c + 1 ≤ (s : ℝ) * c := (div_le_iff₀ hc).mp hs_ge
    linarith
  let good : Finset (Finset V) := (Finset.univ : Finset (Finset V)).filter (fun S : Finset V =>
    S.Nonempty ∧ (1 + c) * (S.card : ℝ) ≤ ((G.induce (S : Set V)).edgeFinset.card : ℝ))
  have hgood_ne : good.Nonempty := by
    refine ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hV), ?_⟩⟩
    have hcard_eq : (G.induce ((Finset.univ : Finset V) : Set V)).edgeFinset.card = G.edgeFinset.card := by
      refine Finset.card_bij (fun e _ => e.map Subtype.val) ?_ ?_ ?_
      · intro e he
        rcases Sym2.mk_surjective e with ⟨⟨a, b⟩, rfl⟩
        simpa [SimpleGraph.mem_edgeFinset] using he
      · intro e₁ _ e₂ _ heq
        exact Sym2.map.injective Subtype.val_injective heq
      · intro e he
        rcases Sym2.mk_surjective e with ⟨⟨a, b⟩, rfl⟩
        refine ⟨s(⟨a, Finset.mem_univ a⟩, ⟨b, Finset.mem_univ b⟩), ?_, rfl⟩
        simpa [SimpleGraph.mem_edgeFinset] using he
    rw [hcard_eq, Finset.card_univ]; exact hE
  obtain ⟨S, hSgood, hSmin⟩ := good.exists_min_image Finset.card hgood_ne
  have ⟨hSne, hSE⟩ := (Finset.mem_filter.mp hSgood).2
  let H := G.induce (S : Set V)
  have hH_card_le : Fintype.card S ≤ Fintype.card V := by
    rw [Fintype.card_coe]; exact Finset.card_le_univ S
  have hlift : HasCycleLe H (2 * (1 + s * Nat.log 2 (Fintype.card S)) + 1) →
      HasCycleLe G (2 * (1 + s * Nat.log 2 (Fintype.card V)) + 1) := by
    rintro ⟨u, w, hcy, hlen⟩
    refine ⟨u.1, w.map (SimpleGraph.Embedding.induce (G := G) (S : Set V)).toHom,
      hcy.map (SimpleGraph.Embedding.induce (G := G) (S : Set V)).injective, ?_⟩
    have hlog := Nat.mul_le_mul_left s (Nat.log_mono_right (b := 2) hH_card_le)
    exact (SimpleGraph.Walk.length_map _ w).le.trans (hlen.trans (by omega))
  apply hlift
  have hdel_edges_H : ∀ D : Finset S,
      (G.induce (((S.filter (fun v => ∀ d ∈ D, d.1 ≠ v)) : Finset V) : Set V)).edgeFinset.card +
        (H.edgeFinset.filter (fun e => ∃ d ∈ D, d ∈ e)).card ≥ H.edgeFinset.card := by
    intro D
    let S' := S.filter (fun v => ∀ d ∈ D, d.1 ≠ v)
    let E_rem := (G.induce (S' : Set V)).edgeFinset.image (Sym2.map Subtype.val)
    let E_cut := (H.edgeFinset.filter (fun e => ∃ d ∈ D, d ∈ e)).image (Sym2.map Subtype.val)
    have hsub : H.edgeFinset.image (Sym2.map Subtype.val) ⊆ E_rem ∪ E_cut := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
      rcases Sym2.mk_surjective e' with ⟨⟨a, b⟩, rfl⟩
      by_cases haD : a ∈ D
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨s(a, b), Finset.mem_filter.mpr ⟨he', a, haD, by simp⟩, rfl⟩)
      · by_cases hbD : b ∈ D
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨s(a, b), Finset.mem_filter.mpr ⟨he', b, hbD, by simp⟩, rfl⟩)
        · have ha' : a.1 ∈ S' := Finset.mem_filter.mpr ⟨a.2, fun d hd h => haD (Subtype.ext h ▸ hd)⟩
          have hb' : b.1 ∈ S' := Finset.mem_filter.mpr ⟨b.2, fun d hd h => hbD (Subtype.ext h ▸ hd)⟩
          exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s(⟨a.1, ha'⟩, ⟨b.1, hb'⟩),
            by simpa [H, SimpleGraph.mem_edgeFinset] using he', rfl⟩)
    have hc1 := Finset.card_image_of_injective H.edgeFinset (Sym2.map.injective Subtype.val_injective)
    have hc2 := Finset.card_image_of_injective
      (G.induce (S' : Set V)).edgeFinset (Sym2.map.injective Subtype.val_injective)
    have hc3 := Finset.card_image_of_injective
      (H.edgeFinset.filter (fun e => ∃ d ∈ D, d ∈ e)) (Sym2.map.injective Subtype.val_injective)
    calc H.edgeFinset.card = (H.edgeFinset.image (Sym2.map Subtype.val)).card := hc1.symm
      _ ≤ (E_rem ∪ E_cut).card := Finset.card_le_card hsub
      _ ≤ E_rem.card + E_cut.card := Finset.card_union_le _ _
      _ = _ := by rw [hc2, hc3]
  have hS_ge_3 : 3 ≤ S.card := by
    by_contra hlt; push Not at hlt
    have hmax := H.card_edgeFinset_le_card_choose_two
    rw [Nat.choose_two_right] at hmax
    have hfc : Fintype.card (S : Set V) = S.card := by simp
    rw [hfc] at hmax
    have hle1 : (H.edgeFinset.card : ℝ) ≤ (S.card : ℝ) := by
      have hdiv : S.card * (S.card - 1) / 2 ≤ S.card := by
        rcases Nat.le_succ_iff.mp (Nat.lt_succ_iff.mp (by omega : S.card < 3)) with h | h
        · have : S.card ≤ 1 := h
          interval_cases S.card <;> decide
        · rw [h]; decide
      exact_mod_cast (hmax.trans hdiv)
    have : (0 : ℝ) < S.card := by exact_mod_cast hSne.card_pos
    nlinarith
  have hmin_deg : ∀ v : S, 2 ≤ H.degree v := by
    intro v
    by_contra hlt; push Not at hlt
    let S' := S.filter (fun x => ∀ d ∈ ({v} : Finset S), d.1 ≠ x)
    have hS'_card : S'.card = S.card - 1 := by
      have heq : S' = S.erase v.1 := by
        ext x
        simp only [S', Finset.mem_filter, Finset.mem_erase, Finset.mem_singleton, forall_eq]
        exact ⟨fun ⟨hx, hne⟩ => ⟨hne.symm, hx⟩, fun ⟨hne, hx⟩ => ⟨hx, hne.symm⟩⟩
      rw [heq, Finset.card_erase_of_mem v.2]
    have hS'_ne : S'.Nonempty := Finset.card_pos.mp (by omega)
    have hcut_le : (H.edgeFinset.filter (fun e => ∃ d ∈ ({v} : Finset S), d ∈ e)).card ≤ 1 := by
      have heq : H.edgeFinset.filter (fun e => ∃ d ∈ ({v} : Finset S), d ∈ e) = H.incidenceFinset v := by
        ext e; simp [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet]
      rw [heq, SimpleGraph.card_incidenceFinset_eq_degree]; omega
    have hrem := hdel_edges_H {v}
    have hS'_good : S' ∈ good := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS'_ne, ?_⟩
      have hrem_r : (H.edgeFinset.card : ℝ) ≤
          ((G.induce (S' : Set V)).edgeFinset.card : ℝ) + 1 :=
        by exact_mod_cast (hrem.trans (Nat.add_le_add_left hcut_le _))
      have hSc_r : (S'.card : ℝ) = (S.card : ℝ) - 1 := by
        rw [hS'_card, Nat.cast_sub (by omega : 1 ≤ S.card)]; norm_num
      rw [hSc_r]; nlinarith
    have := hSmin S' hS'_good; omega
  have hno_bare : ∀ {a b : S} (p : H.Walk a b),
      p.IsPath → p.length = s →
      (∀ i : ℕ, 1 ≤ i → i ≤ s - 1 → H.degree (p.getVert i) = 2) → False := by
    intro a b p hp hplen hdeg2
    let D : Finset S := (Finset.Icc 1 (s - 1)).image (fun i => p.getVert i)
    have hD_card : D.card = s - 1 := by
      rw [Finset.card_image_of_injOn]
      · simp
      · intro i hi j hj hij
        have hI := Finset.mem_Icc.mp hi; have hJ := Finset.mem_Icc.mp hj
        exact hp.getVert_injOn (by change i ≤ p.length; omega) (by change j ≤ p.length; omega) hij
    have hcut_sub : H.edgeFinset.filter (fun e => ∃ d ∈ D, d ∈ e) ⊆ p.edges.toFinset := by
      intro e he
      rcases (Finset.mem_filter.mp he).2 with ⟨d, hd, hde⟩
      rcases Finset.mem_image.mp hd with ⟨i, hi, rfl⟩
      have ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
      have hinc : e ∈ H.incidenceFinset (p.getVert i) := by
        rw [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet]
        exact ⟨SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he).1, hde⟩
      let e1 : Sym2 S := s(p.getVert (i - 1), p.getVert i)
      let e2 : Sym2 S := s(p.getVert i, p.getVert (i + 1))
      have he1_mem : e1 ∈ H.incidenceFinset (p.getVert i) := by
        rw [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet]
        refine ⟨?_, by simp [e1]⟩
        have := p.adj_getVert_succ (by omega : i - 1 < p.length)
        have hsub : i - 1 + 1 = i := by omega
        rwa [hsub] at this
      have he2_mem : e2 ∈ H.incidenceFinset (p.getVert i) := by
        rw [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet]
        exact ⟨p.adj_getVert_succ (by omega : i < p.length), by simp [e2]⟩
      have hne12 : e1 ≠ e2 := fun heq => by
        have hmem_pair : p.getVert (i - 1) ∈ e2 := heq ▸ (by simp [e1])
        simp only [e2, Sym2.mem_iff] at hmem_pair
        rcases hmem_pair with h1 | h2
        · have := hp.getVert_injOn (by change i - 1 ≤ p.length; omega)
            (by change i ≤ p.length; omega) h1; omega
        · have := hp.getVert_injOn (by change i - 1 ≤ p.length; omega)
            (by change i + 1 ≤ p.length; omega) h2; omega
      have hinc_eq : H.incidenceFinset (p.getVert i) = {e1, e2} := by
        symm
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact he1_mem
          · rw [Finset.mem_singleton.mp hx]; exact he2_mem
        · rw [SimpleGraph.card_incidenceFinset_eq_degree, hdeg2 i hi1 hi2, Finset.card_pair hne12]
      rw [hinc_eq] at hinc
      rcases Finset.mem_insert.mp hinc with rfl | hinc
      · rw [List.mem_toFinset]
        have hge := p.getElem_edges (i := i - 1) (by rw [SimpleGraph.Walk.length_edges]; omega)
        have hsub : i - 1 + 1 = i := by omega
        rw [hsub] at hge
        have heq1 : e1 = p.edges[i - 1]'(by rw [SimpleGraph.Walk.length_edges]; omega) := hge.symm
        rw [heq1]; exact List.getElem_mem _
      · rw [Finset.mem_singleton.mp hinc, List.mem_toFinset]
        have hge := p.getElem_edges (i := i) (by rw [SimpleGraph.Walk.length_edges]; omega)
        have heq2 : e2 = p.edges[i]'(by rw [SimpleGraph.Walk.length_edges]; omega) := hge.symm
        rw [heq2]; exact List.getElem_mem _
    have hcut_le : (H.edgeFinset.filter (fun e => ∃ d ∈ D, d ∈ e)).card ≤ s := by
      calc _ ≤ p.edges.toFinset.card := Finset.card_le_card hcut_sub
        _ ≤ p.edges.length := List.toFinset_card_le _
        _ = s := by rw [SimpleGraph.Walk.length_edges, hplen]
    let S' := S.filter (fun v => ∀ d ∈ D, d.1 ≠ v)
    have hS'_card : S'.card = S.card - (s - 1) := by
      have heq : S' = S \ (D.image Subtype.val) := by
        ext v
        simp only [S', Finset.mem_filter, Finset.mem_sdiff, Finset.mem_image, not_exists, not_and]
      have hsubD : D.image Subtype.val ⊆ S := fun v hv => by
        rcases Finset.mem_image.mp hv with ⟨d, _, rfl⟩; exact d.2
      have := Finset.card_sdiff_add_card_eq_card hsubD
      rw [Finset.card_image_of_injective _ Subtype.val_injective, hD_card] at this
      rw [heq]; omega
    have hD_lt : s - 1 < S.card := by
      have ha_not : a ∉ D := fun ha => by
        rcases Finset.mem_image.mp ha with ⟨i, hi, heq⟩
        have h1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        have h2 : i ≤ s - 1 := (Finset.mem_Icc.mp hi).2
        have h0 := hp.getVert_injOn (show i ≤ p.length by rw [hplen]; omega)
          (show 0 ≤ p.length by omega) (by simpa using heq)
        rw [h0] at h1; omega
      have hle : (insert a D).card ≤ Fintype.card S := Finset.card_le_univ _
      rw [Finset.card_insert_of_notMem ha_not, hD_card] at hle
      have hfc : Fintype.card S = S.card := Fintype.card_coe S
      omega
    have hS'_ne : S'.Nonempty := Finset.card_pos.mp (by omega)
    have hrem := hdel_edges_H D
    have hS'_good : S' ∈ good := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS'_ne, ?_⟩
      have hrem_r : (H.edgeFinset.card : ℝ) ≤
          ((G.induce (S' : Set V)).edgeFinset.card : ℝ) + (s : ℝ) :=
        by exact_mod_cast (hrem.trans (Nat.add_le_add_left hcut_le _))
      have hSc_r : (S'.card : ℝ) = (S.card : ℝ) - ((s : ℝ) - 1) := by
        rw [hS'_card, Nat.cast_sub (by omega : s - 1 ≤ S.card), Nat.cast_sub (by omega : 1 ≤ s)]
        norm_num
      rw [hSc_r]; nlinarith
    have := hSmin S' hS'_good; omega
  -- BFS tree doubling from arbitrary root v₀ : S
  by_contra hno
  let m : ℕ := 1 + s * Nat.log 2 (Fintype.card S)
  have hnoH : ¬ HasCycleLe H (2 * m + 1) := hno
  let v₀ : S := ⟨hSne.choose, hSne.choose_spec⟩
  let layer : ℕ → Finset S := fun d => Finset.univ.filter (fun v => H.Reachable v₀ v ∧ H.dist v₀ v = d)
  have hshort_path : ∀ d (v : S), v ∈ layer d →
      ∃ p : H.Walk v₀ v, p.IsPath ∧ p.length = d := by
    intro d v hv
    have ⟨hr, hd⟩ := (Finset.mem_filter.mp hv).2
    rcases hr.exists_walk_length_eq_dist with ⟨p, hp⟩
    rw [hd] at hp
    exact ⟨p.bypass, p.bypass_isPath,
      le_antisymm (p.length_bypass_le_length.trans_eq hp) (hd ▸ H.dist_le p.bypass)⟩
  have hdist_step : ∀ {a b c : S}, H.Reachable a b → H.Adj b c → H.dist a c ≤ H.dist a b + 1 := by
    intro a b c hab hbc
    rcases hab.exists_walk_length_eq_dist with ⟨p, hp⟩
    exact (H.dist_le (p.concat hbc)).trans_eq (by rw [SimpleGraph.Walk.length_concat, hp])
  have hdist_mem_ge : ∀ {d : ℕ} {v : S} (p : H.Walk v₀ v), p.length = d →
      ∀ y ∈ p.support, H.dist v₀ y ≤ d := by
    intro d v p hplen y hy
    have hle := H.dist_le (p.takeUntil y hy)
    have hsp := congr_arg SimpleGraph.Walk.length (p.take_spec hy)
    rw [SimpleGraph.Walk.length_append] at hsp
    omega
  have hno_same_or_two_parents : ∀ {d : ℕ}, d ≤ m →
      (∀ u ∈ layer d, ∀ w ∈ layer d, ¬ H.Adj u w) ∧
      (∀ u ∈ layer d, ∀ w₁ ∈ layer (d - 1), ∀ w₂ ∈ layer (d - 1),
        1 ≤ d → H.Adj u w₁ → H.Adj u w₂ → w₁ = w₂) := by
    intro d hd
    constructor
    · intro u hu w hw hadj
      rcases hshort_path d u hu with ⟨p₁, hp₁, hl₁⟩
      rcases hshort_path d w hw with ⟨p₂, hp₂, hl₂⟩
      have hdu : H.dist v₀ u = d := (Finset.mem_filter.mp hu).2.2
      have hdw : H.dist v₀ w = d := (Finset.mem_filter.mp hw).2.2
      have hnot₁ : s(u, w) ∉ p₁.edges := fun hmem => by
        have hw_s : w ∈ p₁.support := SimpleGraph.Walk.snd_mem_support_of_mem_edges p₁ hmem
        have hlt : (p₁.takeUntil w hw_s).length < p₁.length := by
          by_contra hge
          have hsp := congr_arg SimpleGraph.Walk.length (p₁.take_spec hw_s)
          rw [SimpleGraph.Walk.length_append] at hsp
          have h0 : (p₁.dropUntil w hw_s).length = 0 := by omega
          exact hadj.ne ((p₁.dropUntil w hw_s).eq_of_length_eq_zero h0).symm
        have := H.dist_le (p₁.takeUntil w hw_s); omega
      have hnot₂ : s(u, w) ∉ p₂.edges := fun hmem => by
        have hu_s : u ∈ p₂.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges p₂ hmem
        have hlt : (p₂.takeUntil u hu_s).length < p₂.length := by
          by_contra hge
          have hsp := congr_arg SimpleGraph.Walk.length (p₂.take_spec hu_s)
          rw [SimpleGraph.Walk.length_append] at hsp
          have h0 : (p₂.dropUntil u hu_s).length = 0 := by omega
          exact hadj.ne ((p₂.dropUntil u hu_s).eq_of_length_eq_zero h0)
        have := H.dist_le (p₂.takeUntil u hu_s); omega
      rcases hasCycleLe_of_two_paths_adj p₁ p₂ hp₁ hp₂ hadj hnot₁ hnot₂ with ⟨x, c, hc, hl⟩
      exact hnoH ⟨x, c, hc, by omega⟩
    · intro u hu w₁ hw₁ w₂ hw₂ hd1 h₁ h₂
      by_contra hne
      rcases hshort_path (d - 1) w₁ hw₁ with ⟨p₁, hp₁, hl₁⟩
      rcases hshort_path (d - 1) w₂ hw₂ with ⟨p₂, hp₂, hl₂⟩
      have hdu : H.dist v₀ u = d := (Finset.mem_filter.mp hu).2.2
      have hu₁ : u ∉ p₁.support := fun h => by
        have := hdist_mem_ge p₁ hl₁ u h; omega
      have hu₂ : u ∉ p₂.support := fun h => by
        have := hdist_mem_ge p₂ hl₂ u h; omega
      rcases hasCycleLe_of_two_paths_wedge p₁ p₂ hp₁ hp₂ h₁ h₂ hne hu₁ hu₂ with ⟨x, c, hc, hl⟩
      exact hnoH ⟨x, c, hc, by omega⟩
  have hhas_parent : ∀ {d : ℕ}, 1 ≤ d → d ≤ m + 1 → ∀ v ∈ layer d,
      ∃ u ∈ layer (d - 1), H.Adj v u := by
    intro d hd1 _ v hv
    rcases hshort_path d v hv with ⟨p, _, hplen⟩
    let u := p.getVert (d - 1)
    have hadj : H.Adj u v := by
      have h1 := p.adj_getVert_succ (by omega : d - 1 < p.length)
      have h2 : d - 1 + 1 = p.length := by omega
      rwa [h2, SimpleGraph.Walk.getVert_length] at h1
    have hdu_le : H.dist v₀ u ≤ d - 1 := by
      have hle := H.dist_le (walkTake p (d - 1))
      rw [length_walkTake, hplen] at hle
      exact hle.trans (min_le_left _ _)
    have hdv : H.dist v₀ v = d := (Finset.mem_filter.mp hv).2.2
    have hdu_ge : d ≤ H.dist v₀ u + 1 := by
      have hst := hdist_step (walkTake p (d - 1)).reachable hadj
      change H.dist v₀ v ≤ H.dist v₀ u + 1 at hst; omega
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (walkTake p (d - 1)).reachable, by omega⟩, hadj.symm⟩
  let children : ℕ → S → Finset S := fun d v => (layer (d + 1)).filter (fun w => H.Adj v w)
  have hchild_count : ∀ {d : ℕ}, 1 ≤ d → d ≤ m → ∀ v ∈ layer d,
      (children d v).card + 1 = H.degree v := by
    intro d hd1 hd v hv
    have ⟨hvR, hvd⟩ := (Finset.mem_filter.mp hv).2
    rcases hhas_parent hd1 (by omega) v hv with ⟨u, hu, hvu⟩
    have hpart : H.neighborFinset v = insert u (children d v) := by
      ext w
      simp only [children, SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_filter]
      constructor
      · intro hvw
        by_cases hwu : w = u
        · exact Or.inl hwu
        · right
          have hwR : H.Reachable v₀ w := hvR.trans hvw.reachable
          have hdw_le : H.dist v₀ w ≤ d + 1 := by
            have := hdist_step hvR hvw; omega
          have hdw_ge : d ≤ H.dist v₀ w + 1 := by
            have := hdist_step hwR hvw.symm; omega
          have hdw : H.dist v₀ w = d + 1 := by
            by_cases h1 : H.dist v₀ w = d - 1
            · exact absurd ((hno_same_or_two_parents hd).2 v hv w
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwR, h1⟩) u hu hd1 hvw hvu) hwu
            · by_cases h2 : H.dist v₀ w = d
              · exact absurd hvw ((hno_same_or_two_parents hd).1 v hv w
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwR, h2⟩))
              · omega
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwR, hdw⟩, hvw⟩
      · rintro (rfl | ⟨_, hvw⟩) <;> assumption
    have hnot : u ∉ children d v := fun hmem => by
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).2.2
      have h2 := (Finset.mem_filter.mp hu).2.2; omega
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hpart, Finset.card_insert_of_notMem hnot]
  let descAt : ℕ → ℕ → S → Finset S := fun d t =>
    Nat.rec (fun u => {u})
      (fun r prev u => (prev u).biUnion (fun x => children (d + r) x)) t
  have hdesc_zero : ∀ d u, descAt d 0 u = {u} := fun _ _ => rfl
  have hdesc_succ : ∀ d r u, descAt d (r + 1) u =
      (descAt d r u).biUnion (fun x => children (d + r) x) := fun _ _ _ => rfl
  have hdesc_sub : ∀ d t u, u ∈ layer d → descAt d t u ⊆ layer (d + t) := by
    intro d t u hu
    induction t with
    | zero =>
      intro x hx; rw [hdesc_zero, Finset.mem_singleton] at hx; subst hx; simpa using hu
    | succ t _ =>
      intro x hx
      rw [hdesc_succ] at hx
      rcases Finset.mem_biUnion.mp hx with ⟨y, _, hxy⟩
      have := (Finset.mem_filter.mp hxy).1
      simpa [Nat.add_assoc] using this
  have hchild_disj : ∀ d x₁ x₂, 1 ≤ d → d + 1 ≤ m →
      x₁ ∈ layer d → x₂ ∈ layer d → x₁ ≠ x₂ → Disjoint (children d x₁) (children d x₂) := by
    intro d x₁ x₂ hd1 hdm hx₁ hx₂ hne
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    exact hne ((hno_same_or_two_parents hdm).2 w (Finset.mem_filter.mp hw₁).1
      x₁ hx₁ x₂ hx₂ (by omega) (Finset.mem_filter.mp hw₁).2.symm (Finset.mem_filter.mp hw₂).2.symm)
  have hchild_ne : ∀ d x, 1 ≤ d → d ≤ m → x ∈ layer d → (children d x).Nonempty := by
    intro d x hd1 hdm hx
    have hcc := hchild_count hd1 hdm x hx
    have hdg := hmin_deg x
    exact Finset.card_pos.mp (by omega)
  have hdesc_ne : ∀ d t u, 1 ≤ d → d + t ≤ m → u ∈ layer d → (descAt d t u).Nonempty := by
    intro d t u hd1 hdm hu
    induction t with
    | zero => exact ⟨u, by rw [hdesc_zero]; exact Finset.mem_singleton_self u⟩
    | succ t ih =>
      rcases ih (by omega) with ⟨y, hy⟩
      rcases hchild_ne (d + t) y (by omega) (by omega) (hdesc_sub d t u hu hy) with ⟨w, hw⟩
      exact ⟨w, by rw [hdesc_succ]; exact Finset.mem_biUnion.mpr ⟨y, hy, hw⟩⟩
  have hdesc_disj : ∀ d t u₁ u₂, 1 ≤ d → d + t ≤ m →
      u₁ ∈ layer d → u₂ ∈ layer d → u₁ ≠ u₂ → Disjoint (descAt d t u₁) (descAt d t u₂) := by
    intro d t u₁ u₂ hd1 hdm hu₁ hu₂ hne
    induction t with
    | zero =>
      rw [hdesc_zero, hdesc_zero]; simp [hne]
    | succ t ih =>
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      rw [hdesc_succ] at hw₁ hw₂
      rcases Finset.mem_biUnion.mp hw₁ with ⟨x₁, hx₁, hxw₁⟩
      rcases Finset.mem_biUnion.mp hw₂ with ⟨x₂, hx₂, hxw₂⟩
      have hne_x : x₁ ≠ x₂ := fun heq => by
        subst heq
        exact Finset.disjoint_left.mp (ih (by omega)) hx₁ hx₂
      exact Finset.disjoint_left.mp
        (hchild_disj (d + t) x₁ x₂ (by omega) (by omega)
          (hdesc_sub d t u₁ hu₁ hx₁) (hdesc_sub d t u₂ hu₂ hx₂) hne_x) hxw₁ hxw₂
  have hdesc_card_mono : ∀ d r u, 1 ≤ d → d + r + 1 ≤ m → u ∈ layer d →
      (descAt d r u).card ≤ (descAt d (r + 1) u).card := by
    intro d r u hd1 hdm hu
    rw [hdesc_succ, Finset.card_biUnion (fun x₁ hx₁ x₂ hx₂ hne =>
      hchild_disj (d + r) x₁ x₂ (by omega) (by omega)
        (hdesc_sub d r u hu hx₁) (hdesc_sub d r u hu hx₂) hne)]
    calc (descAt d r u).card = ∑ _x ∈ descAt d r u, 1 := by simp
      _ ≤ ∑ x ∈ descAt d r u, (children (d + r) x).card :=
          Finset.sum_le_sum (fun x hx =>
            (hchild_ne (d + r) x (by omega) (by omega) (hdesc_sub d r u hu hx)).card_pos)
  have hdesc_ge2 : ∀ d u, 1 ≤ d → d + s ≤ m → u ∈ layer d → 2 ≤ (descAt d s u).card := by
    intro d u hd1 hdm hu
    by_contra hlt; push Not at hlt
    have hcard_eq1 : ∀ r ≤ s, (descAt d r u).card = 1 := by
      intro r hrs
      have hge1 : 1 ≤ (descAt d r u).card := (hdesc_ne d r u hd1 (by omega) hu).card_pos
      have hmono : ∀ j, r + j ≤ s → (descAt d r u).card ≤ (descAt d (r + j) u).card := by
        intro j hj
        induction j with
        | zero => simp
        | succ j ihj =>
          exact (ihj (by omega)).trans (hdesc_card_mono d (r + j) u hd1 (by omega) hu)
      have := hmono (s - r) (by omega)
      have heq : r + (s - r) = s := by omega
      rw [heq] at this; omega
    let f : ℕ → S := fun r =>
      if h : r ≤ s then (hdesc_ne d r u hd1 (by omega) hu).choose else u
    have hf_mem : ∀ r, r ≤ s → f r ∈ descAt d r u := fun r hr => by
      simp only [f, dite_eq_left hr]
      exact (hdesc_ne d r u hd1 (by omega) hu).choose_spec
    have hf_uniq : ∀ r, r ≤ s → descAt d r u = {f r} := fun r hr => by
      rcases Finset.card_eq_one.mp (hcard_eq1 r hr) with ⟨x, hx⟩
      have hm := hf_mem r hr
      rw [hx, Finset.mem_singleton] at hm
      rw [hx, hm]
    have hf_layer : ∀ r, r ≤ s → f r ∈ layer (d + r) := fun r hr =>
      hdesc_sub d r u hu (hf_mem r hr)
    have hf_adj : ∀ r, r < s → H.Adj (f r) (f (r + 1)) := by
      intro r hr
      have hm := hf_mem (r + 1) hr
      rw [hdesc_succ, hf_uniq r hr.le, Finset.singleton_biUnion] at hm
      exact (Finset.mem_filter.mp hm).2
    have hf_deg2 : ∀ r, r < s → H.degree (f r) = 2 := by
      intro r hr
      have hc_sub : children (d + r) (f r) ⊆ {f (r + 1)} := by
        intro w hw
        have : w ∈ descAt d (r + 1) u := by
          rw [hdesc_succ, hf_uniq r hr.le, Finset.singleton_biUnion]; exact hw
        rwa [hf_uniq (r + 1) hr] at this
      have hc_le : (children (d + r) (f r)).card ≤ 1 := by
        simpa using Finset.card_le_card hc_sub
      have hc_ge : 1 ≤ (children (d + r) (f r)).card :=
        (hchild_ne (d + r) (f r) (by omega) (by omega) (hf_layer r hr.le)).card_pos
      have hcc := hchild_count (by omega : 1 ≤ d + r) (by omega : d + r ≤ m) (f r) (hf_layer r hr.le)
      omega
    have hmk_walk : ∀ r, r ≤ s → ∃ p : H.Walk (f 0) (f r),
        p.length = r ∧ ∀ i, i ≤ r → p.getVert i = f i := by
      intro r hr
      induction r with
      | zero => exact ⟨.nil, rfl, fun i hi => by
          have h0 : i = 0 := by omega
          subst h0; rfl⟩
      | succ r ih =>
        rcases ih (Nat.le_of_succ_le hr) with ⟨p, hpl, hpg⟩
        refine ⟨p.concat (hf_adj r hr), by rw [SimpleGraph.Walk.length_concat, hpl], fun i hi => ?_⟩
        rw [SimpleGraph.Walk.concat_eq_append, SimpleGraph.Walk.getVert_append]
        split_ifs with hlt
        · exact hpg i (by omega)
        · by_cases hi_r : i = r
          · rw [hi_r, hpl]; simp
          · have hi_eq : i = r + 1 := by omega
            subst hi_eq
            simp [hpl]
    rcases hmk_walk s le_rfl with ⟨p, hplen, hpg⟩
    have hp_path : p.IsPath := by
      refine SimpleGraph.Walk.IsPath.mk' ?_
      rw [List.nodup_iff_injective_getElem]
      intro ⟨i, hi⟩ ⟨j, hj⟩ heq
      simp only [Fin.mk.injEq]
      have hl : p.support.length = s + 1 := by rw [p.length_support, hplen]
      rw [hl] at hi hj
      have h1 : H.dist v₀ (f i) = d + i := (Finset.mem_filter.mp (hf_layer i (by omega))).2.2
      have h2 : H.dist v₀ (f j) = d + j := (Finset.mem_filter.mp (hf_layer j (by omega))).2.2
      have hfeq : f i = f j := by
        rw [← hpg i (by omega), ← hpg j (by omega),
            ← SimpleGraph.Walk.support_getElem_eq_getVert p (by omega),
            ← SimpleGraph.Walk.support_getElem_eq_getVert p (by omega)]
        exact heq
      have := congr_arg (H.dist v₀) hfeq; omega
    exact hno_bare p hp_path hplen (fun i hi1 hi2 => by rw [hpg i (by omega)]; exact hf_deg2 i (by omega))
  have hpow : ∀ t : ℕ, 1 + t * s ≤ m → 2 ^ (t + 1) ≤ (layer (1 + t * s)).card := by
    intro t ht
    induction t with
    | zero =>
      have h1 : (layer 1).card = H.degree v₀ := by
        have heq : layer 1 = H.neighborFinset v₀ := by
          ext w
          simp only [layer, Finset.mem_filter, Finset.mem_univ, true_and,
            SimpleGraph.mem_neighborFinset]
          exact ⟨fun ⟨_, hd⟩ => SimpleGraph.dist_eq_one_iff_adj.mp hd,
            fun hadj => ⟨SimpleGraph.Adj.reachable hadj,
              SimpleGraph.dist_eq_one_iff_adj.mpr hadj⟩⟩
        rw [heq, SimpleGraph.card_neighborFinset_eq_degree]
      simpa [h1] using hmin_deg v₀
    | succ t ih =>
      have h1 : 1 + t * s ≤ m := by nlinarith
      have hk1 : 1 ≤ 1 + t * s := by omega
      have h2 : (1 + t * s) + s = 1 + (t + 1) * s := by ring
      have hsum_le : ∑ u ∈ layer (1 + t * s), (descAt (1 + t * s) s u).card ≤
          (layer ((1 + t * s) + s)).card := by
        rw [← Finset.card_biUnion (fun u₁ hu₁ u₂ hu₂ hne =>
          hdesc_disj (1 + t * s) s u₁ u₂ hk1 (by omega) hu₁ hu₂ hne)]
        refine Finset.card_le_card (fun x hx => ?_)
        rcases Finset.mem_biUnion.mp hx with ⟨u, hu, hxu⟩
        exact hdesc_sub (1 + t * s) s u hu hxu
      calc 2 ^ (t + 2) = 2 * 2 ^ (t + 1) := by ring
        _ ≤ 2 * (layer (1 + t * s)).card := Nat.mul_le_mul_left 2 (ih h1)
        _ = ∑ _u ∈ layer (1 + t * s), 2 := by simp [mul_comm]
        _ ≤ ∑ u ∈ layer (1 + t * s), (descAt (1 + t * s) s u).card :=
            Finset.sum_le_sum (fun u hu => hdesc_ge2 (1 + t * s) u hk1 (by omega) hu)
        _ ≤ (layer ((1 + t * s) + s)).card := hsum_le
        _ = (layer (1 + (t + 1) * s)).card := by rw [h2]
  have hcontra := hpow (Nat.log 2 (Fintype.card S)) (by simp [m, mul_comm])
  have hgt : Fintype.card S < 2 ^ (Nat.log 2 (Fintype.card S) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) _
  have hle : (layer (1 + Nat.log 2 (Fintype.card S) * s)).card ≤ Fintype.card S :=
    Finset.card_le_univ _
  omega

end Erdos795
