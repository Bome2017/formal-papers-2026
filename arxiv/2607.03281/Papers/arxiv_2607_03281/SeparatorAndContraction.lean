module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kaibel, Petra Mutzel,
   "Optimality-Preserving Data Reduction for Maximum k-Cut (Full Version)", arXiv:2607.03281,
   https://arxiv.org/abs/2607.03281. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03281.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Vertex-Separator Reduction and Negative-Weight Dominating Edges

Formalizes Section 4.2 (*Triconnected Components and 2-Vertex-Separators*,
`theorem:two_vertex_cut`) and Section 4.3 (*Negative Weight Dominating Edges*,
`theorem:dominating_mc`) of Michael Kaibel and Petra Mutzel,
*Optimality-Preserving Data Reduction for Maximum k-Cut (Full Version)* (`arXiv:2607.03281`).

## Main definitions

* `singleEdgeGraph`: a single-edge weighted graph on `{u, v}` used in the graph-sum proof of
  `theorem:two_vertex_cut`.
* `twoVertexReducedGraph`, `twoVertexSeparatorReduction`: deletes `V' \ {u, v}` from `G` and sets
  `w({u, v}) = w₁(p'') - w₁(p')` (Section 4.2).
* `WeightedGraph.contractEdge`, `contractEdgeReduction`: contracts a negative-weight dominating
  edge `{u, v}` by merging `v` into `u` and summing parallel edge weights (Section 4.3).

## Main results

* `exists_optimal_same_color`, `exists_optimal_diff_color`: existence of constrained optima `p'`
  and `p''` on `G[V']` for `k ≥ 2` and `u ≠ v`.
* `twoVertexSeparatorReduction_isReduction` and `two_vertex_separator_isOptimalityPreserving`:
  **Theorem (`theorem:two_vertex_cut`)** proved via the graph-sum framework.
* `cutWeight_contractEdge_of_eq`: exact cut-weight preservation under edge contraction for
  partitions assigning the contracted endpoints the same color.
* `contractEdgeReduction_isReduction` and `negative_dominating_edge_isOptimalityPreserving`:
  **Theorem (`theorem:dominating_mc`)**.
-/

public section

namespace Papers.arxiv_2607_03281

/-! ### Two-Vertex-Separator Reduction (Section 4.2, Theorem `theorem:two_vertex_cut`) -/

section TwoVertexSeparator

variable {V : Type*} [DecidableEq V] {k : ℕ}

/-- A single-edge weighted graph on `{u, v}` (`u ≠ v`) with edge weight `w₀`. -/
noncomputable def singleEdgeGraph (u v : V) (huv : u ≠ v) (w₀ : ℝ) : WeightedGraph V where
  verts := {u, v}
  graph := SimpleGraph.fromEdgeSet ({s(u, v)} : Set (Sym2 V))
  adj_mem_verts := fun _ _ h => by
    rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at h
    rcases h.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by simp, by simp⟩
    · exact ⟨by simp, by simp⟩
  weight := fun e => if e = s(u, v) then w₀ else 0
  weight_eq_zero_of_not_mem := fun e he => by
    split_ifs with h
    · exfalso
      apply he
      subst h
      rw [SimpleGraph.edgeSet_fromEdgeSet]
      exact ⟨Set.mem_singleton _, by simpa [Sym2.mk_isDiag_iff] using huv⟩
    · rfl

@[simp]
theorem singleEdgeGraph_verts (u v : V) (huv : u ≠ v) (w₀ : ℝ) :
    (singleEdgeGraph u v huv w₀).verts = {u, v} := by
  rfl

theorem singleEdgeGraph_weight_self {u v : V} (huv : u ≠ v) (w₀ : ℝ) :
    (singleEdgeGraph u v huv w₀).weight s(u, v) = w₀ := by
  simp [singleEdgeGraph]

theorem singleEdgeGraph_weight_ne {u v : V} (huv : u ≠ v) (w₀ : ℝ) {e : Sym2 V}
    (hne : e ≠ s(u, v)) :
    (singleEdgeGraph u v huv w₀).weight e = 0 := by
  simp [singleEdgeGraph, hne]

theorem singleEdgeGraph_cutWeight {u v : V} (huv : u ≠ v) (w₀ : ℝ)
    (p : KPartition (singleEdgeGraph u v huv w₀).verts k) :
    (singleEdgeGraph u v huv w₀).cutWeight p =
      if p ⟨u, by rw [singleEdgeGraph_verts]; simp⟩ ≠
        p ⟨v, by rw [singleEdgeGraph_verts]; simp⟩ then w₀ else 0 := by
  have hu : u ∈ (singleEdgeGraph u v huv w₀).verts := by rw [singleEdgeGraph_verts]; simp
  have hv : v ∈ (singleEdgeGraph u v huv w₀).verts := by rw [singleEdgeGraph_verts]; simp
  have hadj : (singleEdgeGraph u v huv w₀).graph.Adj u v := by
    simp [singleEdgeGraph, SimpleGraph.fromEdgeSet_adj, huv]
  split_ifs with hne
  · have hcut : (singleEdgeGraph u v huv w₀).cutEdges p = {s(u, v)} := by
      ext e
      rw [WeightedGraph.mem_cutEdges, WeightedGraph.isCutEdge_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨a, b, rfl, h, _⟩
        simp only [singleEdgeGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at h
        exact h.1
      · rintro rfl
        exact ⟨⟨u, hu⟩, ⟨v, hv⟩, rfl, hadj, hne⟩
    rw [WeightedGraph.cutWeight_eq, hcut, Finset.sum_singleton, singleEdgeGraph_weight_self]
  · push Not at hne
    have hcut : (singleEdgeGraph u v huv w₀).cutEdges p = ∅ := by
      ext e
      rw [WeightedGraph.mem_cutEdges, WeightedGraph.isCutEdge_iff]
      simp only [Finset.notMem_empty, iff_false]
      rintro ⟨a, b, rfl, h, hneq⟩
      simp only [singleEdgeGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff,
        Sym2.eq_iff] at h
      rcases h.1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have ha' : a = ⟨u, hu⟩ := Subtype.ext ha
        have hb' : b = ⟨v, hv⟩ := Subtype.ext hb
        exact hneq (ha' ▸ hb' ▸ hne)
      · have ha' : a = ⟨v, hv⟩ := Subtype.ext ha
        have hb' : b = ⟨u, hu⟩ := Subtype.ext hb
        exact hneq (ha' ▸ hb' ▸ hne.symm)
    rw [WeightedGraph.cutWeight_eq, hcut, Finset.sum_empty]

/-- The reduced graph obtained by deleting `V' \ {u, v}` from `G` and setting the weight of
`{u, v}` to `Δ = w₁(p'') - w₁(p')` (`theorem:two_vertex_cut`). -/
noncomputable def twoVertexReducedGraph (G : WeightedGraph V) (V' : Finset V) (u v : V)
    (huv : u ≠ v) (Δ : ℝ) : WeightedGraph V := by
  classical
  let Vout := (G.verts \ V') ∪ {u, v}
  exact
    { verts := Vout
      graph :=
        { Adj := fun a b =>
            a ∈ Vout ∧ b ∈ Vout ∧
              (s(a, b) = s(u, v) ∨ (G.graph.Adj a b ∧ ¬(a ∈ V' ∧ b ∈ V')))
          symm := ⟨fun a b ⟨ha, hb, h⟩ =>
            ⟨hb, ha, h.elim (fun he => Or.inl (Sym2.eq_swap.trans he))
              (fun ⟨h1, h2⟩ => Or.inr ⟨h1.symm, fun ⟨hb', ha'⟩ => h2 ⟨ha', hb'⟩⟩)⟩⟩
          loopless := ⟨fun a ⟨_, _, h⟩ => by
            rcases h with he | ⟨hadj, _⟩
            · have : a = u ∧ a = v := by
                rw [Sym2.eq_iff] at he
                rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
              exact huv (this.1.symm.trans this.2)
            · exact G.graph.loopless.irrefl a hadj⟩ }
      adj_mem_verts := fun _ _ ⟨ha, hb, _⟩ => ⟨ha, hb⟩
      weight := fun e =>
        if e = s(u, v) then Δ
        else if (∀ x ∈ e, x ∈ Vout) ∧ e ∈ G.graph.edgeSet ∧ ¬(∀ x ∈ e, x ∈ V') then G.weight e
        else 0
      weight_eq_zero_of_not_mem := fun e he => by
        split_ifs with h1 h2
        · exfalso
          apply he
          subst h1
          exact ⟨by simp [Vout], by simp [Vout], Or.inl rfl⟩
        · exfalso
          apply he
          induction e using Sym2.ind with
          | _ a b =>
            have haout : a ∈ Vout := h2.1 a (Sym2.mem_mk_left a b)
            have hbout : b ∈ Vout := h2.1 b (Sym2.mem_mk_right a b)
            have hadj : G.graph.Adj a b := h2.2.1
            have hnot : ¬(a ∈ V' ∧ b ∈ V') := fun ⟨ha, hb⟩ =>
              h2.2.2 (fun x hx => by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption)
            exact ⟨haout, hbout, Or.inr ⟨hadj, hnot⟩⟩
        · rfl }

theorem twoVertexReducedGraph_verts (G : WeightedGraph V) (V' : Finset V) (u v : V)
    (huv : u ≠ v) (Δ : ℝ) :
    (twoVertexReducedGraph G V' u v huv Δ).verts = (G.verts \ V') ∪ {u, v} := by
  classical
  rfl

omit [DecidableEq V] in
/-- Given `u, v ∈ V'` and `k > 0`, there exists an optimal `k`-partition of `G[V']` among all
partitions assigning `u` and `v` the same color. -/
theorem exists_optimal_same_color (G : WeightedGraph V) {V' : Finset V} {u v : V}
    (hu : u ∈ V') (hv : v ∈ V') (hk : 0 < k) :
    ∃ p' : KPartition (G.inducedSubgraph V').verts k,
      p' ⟨u, by rw [WeightedGraph.inducedSubgraph_verts]; exact hu⟩ =
        p' ⟨v, by rw [WeightedGraph.inducedSubgraph_verts]; exact hv⟩ ∧
        ∀ q : KPartition (G.inducedSubgraph V').verts k,
          q ⟨u, by rw [WeightedGraph.inducedSubgraph_verts]; exact hu⟩ =
            q ⟨v, by rw [WeightedGraph.inducedSubgraph_verts]; exact hv⟩ →
          (G.inducedSubgraph V').cutWeight q ≤ (G.inducedSubgraph V').cutWeight p' := by
  classical
  have hu' : u ∈ (G.inducedSubgraph V').verts := by
    rw [WeightedGraph.inducedSubgraph_verts]; exact hu
  have hv' : v ∈ (G.inducedSubgraph V').verts := by
    rw [WeightedGraph.inducedSubgraph_verts]; exact hv
  let S : Finset (KPartition (G.inducedSubgraph V').verts k) :=
    Finset.univ.filter (fun q => q ⟨u, hu'⟩ = q ⟨v, hv'⟩)
  have hne : S.Nonempty := ⟨fun _ => ⟨0, hk⟩, by simp [S]⟩
  obtain ⟨p', hp'S, hp'max⟩ := Finset.exists_max_image S (G.inducedSubgraph V').cutWeight hne
  refine ⟨p', (Finset.mem_filter.mp hp'S).2, fun q hq => ?_⟩
  exact hp'max q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩)

omit [DecidableEq V] in
/-- Given `u, v ∈ V'` (`u ≠ v`) and `k ≥ 2`, there exists an optimal `k`-partition of `G[V']`
among all partitions assigning `u` and `v` different colors. -/
theorem exists_optimal_diff_color (G : WeightedGraph V) {V' : Finset V} {u v : V}
    (huv : u ≠ v) (hu : u ∈ V') (hv : v ∈ V') (hk : 2 ≤ k) :
    ∃ p'' : KPartition (G.inducedSubgraph V').verts k,
      p'' ⟨u, by rw [WeightedGraph.inducedSubgraph_verts]; exact hu⟩ ≠
        p'' ⟨v, by rw [WeightedGraph.inducedSubgraph_verts]; exact hv⟩ ∧
        ∀ q : KPartition (G.inducedSubgraph V').verts k,
          q ⟨u, by rw [WeightedGraph.inducedSubgraph_verts]; exact hu⟩ ≠
            q ⟨v, by rw [WeightedGraph.inducedSubgraph_verts]; exact hv⟩ →
          (G.inducedSubgraph V').cutWeight q ≤ (G.inducedSubgraph V').cutWeight p'' := by
  classical
  have hu' : u ∈ (G.inducedSubgraph V').verts := by
    rw [WeightedGraph.inducedSubgraph_verts]; exact hu
  have hv' : v ∈ (G.inducedSubgraph V').verts := by
    rw [WeightedGraph.inducedSubgraph_verts]; exact hv
  let S : Finset (KPartition (G.inducedSubgraph V').verts k) :=
    Finset.univ.filter (fun q => q ⟨u, hu'⟩ ≠ q ⟨v, hv'⟩)
  have hne : S.Nonempty := by
    refine ⟨fun x => if x.1 = u then ⟨0, by omega⟩ else ⟨1, by omega⟩, ?_⟩
    simp [S, huv.symm]
  obtain ⟨p'', hp''S, hp''max⟩ := Finset.exists_max_image S (G.inducedSubgraph V').cutWeight hne
  refine ⟨p'', (Finset.mem_filter.mp hp''S).2, fun q hq => ?_⟩
  exact hp''max q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩)

private theorem exists_perm_map_pair {a₁ a₂ b₁ b₂ : Fin k}
    (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) :
    ∃ π : Equiv.Perm (Fin k), π a₁ = b₁ ∧ π a₂ = b₂ := by
  classical
  let f : Fin k → Fin k := fun x => if x = a₁ then b₁ else b₂
  have hinj : Set.InjOn f ({a₁, a₂} : Finset (Fin k)) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rfl
    · exfalso
      simp only [f, ↓reduceIte, ha.symm] at hxy
      exact hb hxy
    · exfalso
      simp only [f, ↓reduceIte, ha.symm] at hxy
      exact hb hxy.symm
    · rfl
  obtain ⟨π, hπ⟩ := exists_perm_extending_injOn hinj
  refine ⟨π, ?_, ?_⟩
  · simpa [f] using hπ a₁ (by simp)
  · simpa [f, ha.symm] using hπ a₂ (by simp)

/-- Data transformation for the Two-Vertex-Separator Reduction (`theorem:two_vertex_cut`). -/
noncomputable def twoVertexSeparatorReduction (G : WeightedGraph V) (V' : Finset V)
    (u v : V) (huv : u ≠ v) (hu : u ∈ V') (hv : v ∈ V')
    (p' p'' : KPartition (G.inducedSubgraph V').verts k)
    (hp'' : p'' ⟨u, by rw [WeightedGraph.inducedSubgraph_verts]; exact hu⟩ ≠
      p'' ⟨v, by rw [WeightedGraph.inducedSubgraph_verts]; exact hv⟩) :
    DataTransformation V k G where
  target := twoVertexReducedGraph G V' u v huv
    ((G.inducedSubgraph V').cutWeight p'' - (G.inducedSubgraph V').cutWeight p')
  reconstruct := by
    classical
    intro pout
    let Δ := (G.inducedSubgraph V').cutWeight p'' - (G.inducedSubgraph V').cutWeight p'
    have htv : (twoVertexReducedGraph G V' u v huv Δ).verts = (G.verts \ V') ∪ {u, v} :=
      twoVertexReducedGraph_verts G V' u v huv Δ
    have huout : u ∈ (twoVertexReducedGraph G V' u v huv Δ).verts := by rw [htv]; simp
    have hvout : v ∈ (twoVertexReducedGraph G V' u v huv Δ).verts := by rw [htv]; simp
    have hu' : u ∈ (G.inducedSubgraph V').verts := by
      rw [WeightedGraph.inducedSubgraph_verts]; exact hu
    let cu := pout ⟨u, huout⟩
    let cv := pout ⟨v, hvout⟩
    exact fun x =>
      if hx : x.1 ∈ V' then
        have hx' : x.1 ∈ (G.inducedSubgraph V').verts := by
          rw [WeightedGraph.inducedSubgraph_verts]; exact hx
        if hsame : cu = cv then
          Equiv.swap (p' ⟨u, hu'⟩) cu (p' ⟨x.1, hx'⟩)
        else
          (exists_perm_map_pair hp'' hsame).choose (p'' ⟨x.1, hx'⟩)
      else
        pout ⟨x.1, by
          rw [htv]
          exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨x.2, hx⟩)⟩

theorem twoVertexSeparatorReduction_target (G : WeightedGraph V) (V' : Finset V)
    (u v : V) (huv : u ≠ v) (hu : u ∈ V') (hv : v ∈ V')
    (p' p'' : KPartition (G.inducedSubgraph V').verts k)
    (hp'' : p'' ⟨u, by rw [WeightedGraph.inducedSubgraph_verts]; exact hu⟩ ≠
      p'' ⟨v, by rw [WeightedGraph.inducedSubgraph_verts]; exact hv⟩) :
    (twoVertexSeparatorReduction G V' u v huv hu hv p' p'' hp'').target =
      twoVertexReducedGraph G V' u v huv
        ((G.inducedSubgraph V').cutWeight p'' - (G.inducedSubgraph V').cutWeight p') := by
  rfl

theorem twoVertexSeparatorReduction_isReduction (G : WeightedGraph V) {V' : Finset V}
    {u v : V} (huv : u ≠ v) (hV'sub : V' ⊆ G.verts) (hu : u ∈ V') (hv : v ∈ V')
    (hstrict : (V' \ {u, v}).Nonempty)
    (p' p'' : KPartition (G.inducedSubgraph V').verts k)
    (hp'' : p'' ⟨u, by rw [WeightedGraph.inducedSubgraph_verts]; exact hu⟩ ≠
      p'' ⟨v, by rw [WeightedGraph.inducedSubgraph_verts]; exact hv⟩) :
    (twoVertexSeparatorReduction G V' u v huv hu hv p' p'' hp'').IsReduction := by
  rw [DataTransformation.isReduction_iff]
  left
  change (twoVertexReducedGraph G V' u v huv _).verts.card < G.verts.card
  rw [twoVertexReducedGraph_verts]
  have hsub : (G.verts \ V') ∪ {u, v} ⊂ G.verts := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · exact (Finset.mem_sdiff.mp hx1).1
      · rcases Finset.mem_insert.mp hx2 with rfl | hx3
        · exact hV'sub hu
        · rw [Finset.mem_singleton.mp hx3]; exact hV'sub hv
    · intro hEq
      rcases hstrict with ⟨w, hw⟩
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hw
      have hwG : w ∈ G.verts := hV'sub hw.1
      rw [← hEq, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_singleton] at hwG
      rcases hwG with ⟨_, hw'⟩ | hw''
      · exact hw' hw.1
      · exact hw.2 hw''
  exact Finset.card_lt_card hsub

/-- **Theorem (`theorem:two_vertex_cut`, Two-Vertex-Separator Reduction)**: Given an induced
subgraph `G[V']` with boundary `∂_G(V') = {u, v}` (`u ≠ v`), if `p'` is optimal on `G[V']` among
`k`-partitions giving `u` and `v` the same color and `p''` is optimal among those giving `u` and
`v` different colors, then deleting `V' \ {u, v}` and setting `w({u, v}) = w₁(p'') - w₁(p')` is
an optimality-preserving data reduction (proved via the graph-sum framework, Section 4.2). -/
theorem two_vertex_separator_isOptimalityPreserving (G : WeightedGraph V) {V' : Finset V}
    (hV'sub : V' ⊆ G.verts) {u v : V} (huv : u ≠ v) (hbnd : G.boundary V' = {u, v})
    (p' p'' : KPartition (G.inducedSubgraph V').verts k)
    (hp'_eq :
      p' ⟨u, by
        rw [WeightedGraph.inducedSubgraph_verts]
        exact G.boundary_subset V' (by rw [hbnd]; simp)⟩ =
      p' ⟨v, by
        rw [WeightedGraph.inducedSubgraph_verts]
        exact G.boundary_subset V' (by rw [hbnd]; simp)⟩)
    (hp'_opt : ∀ q : KPartition (G.inducedSubgraph V').verts k,
      q ⟨u, by
        rw [WeightedGraph.inducedSubgraph_verts]
        exact G.boundary_subset V' (by rw [hbnd]; simp)⟩ =
      q ⟨v, by
        rw [WeightedGraph.inducedSubgraph_verts]
        exact G.boundary_subset V' (by rw [hbnd]; simp)⟩ →
      (G.inducedSubgraph V').cutWeight q ≤ (G.inducedSubgraph V').cutWeight p')
    (hp''_ne :
      p'' ⟨u, by
        rw [WeightedGraph.inducedSubgraph_verts]
        exact G.boundary_subset V' (by rw [hbnd]; simp)⟩ ≠
      p'' ⟨v, by
        rw [WeightedGraph.inducedSubgraph_verts]
        exact G.boundary_subset V' (by rw [hbnd]; simp)⟩)
    (hp''_opt : ∀ q : KPartition (G.inducedSubgraph V').verts k,
      q ⟨u, by
        rw [WeightedGraph.inducedSubgraph_verts]
        exact G.boundary_subset V' (by rw [hbnd]; simp)⟩ ≠
      q ⟨v, by
        rw [WeightedGraph.inducedSubgraph_verts]
        exact G.boundary_subset V' (by rw [hbnd]; simp)⟩ →
      (G.inducedSubgraph V').cutWeight q ≤ (G.inducedSubgraph V').cutWeight p'') :
    (twoVertexSeparatorReduction G V' u v huv
      (G.boundary_subset V' (by rw [hbnd]; simp))
      (G.boundary_subset V' (by rw [hbnd]; simp))
      p' p'' hp''_ne).IsOptimalityPreserving := by
  classical
  have hu : u ∈ V' := G.boundary_subset V' (by rw [hbnd]; simp)
  have hv : v ∈ V' := G.boundary_subset V' (by rw [hbnd]; simp)
  have hu' : u ∈ (G.inducedSubgraph V').verts := by
    rw [WeightedGraph.inducedSubgraph_verts]; exact hu
  have hv' : v ∈ (G.inducedSubgraph V').verts := by
    rw [WeightedGraph.inducedSubgraph_verts]; exact hv
  let Δ : ℝ := (G.inducedSubgraph V').cutWeight p'' - (G.inducedSubgraph V').cutWeight p'
  let G' : WeightedGraph V := twoVertexReducedGraph G V' u v huv Δ
  let Eneg : WeightedGraph V := singleEdgeGraph u v huv (-Δ)
  let Hin : WeightedGraph V := G.inducedSubgraph V' + Eneg
  have hG'v : G'.verts = (G.verts \ V') ∪ {u, v} := twoVertexReducedGraph_verts G V' u v huv Δ
  have hHin_verts : Hin.verts = V' := by
    ext x
    rw [WeightedGraph.mem_verts_add, WeightedGraph.inducedSubgraph_verts, singleEdgeGraph_verts]
    simp only [Finset.mem_insert, Finset.mem_singleton, or_iff_left_iff_imp]
    rintro (rfl | rfl) <;> assumption
  have hHin_cutWeight : ∀ q : KPartition Hin.verts k,
      Hin.cutWeight q =
        (G.inducedSubgraph V').cutWeight (q.restrictSub (WeightedGraph.verts_subset_add_left _ _)) +
          if q ⟨u, hHin_verts.symm ▸ hu⟩ ≠ q ⟨v, hHin_verts.symm ▸ hv⟩ then -Δ else 0 := by
    intro q
    rw [WeightedGraph.cutWeight_add, singleEdgeGraph_cutWeight]
    rfl
  have hHin_opt_bound : ∀ q : KPartition Hin.verts k,
      Hin.cutWeight q ≤ (G.inducedSubgraph V').cutWeight p' := by
    intro q
    rw [hHin_cutWeight]
    split_ifs with hne
    · have hle := hp''_opt (q.restrictSub (WeightedGraph.verts_subset_add_left _ _)) hne
      dsimp only [Δ]
      linarith
    · push Not at hne
      have hle := hp'_opt (q.restrictSub (WeightedGraph.verts_subset_add_left _ _)) hne
      linarith
  have hverts_sum : (G' + Hin).verts = G.verts := by
    ext x
    rw [WeightedGraph.mem_verts_add, hG'v, hHin_verts]
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ((⟨hx, _⟩ | rfl | rfl) | hx)
      · exact hx
      · exact hV'sub hu
      · exact hV'sub hv
      · exact hV'sub hx
    · intro hx
      by_cases hxV' : x ∈ V'
      · exact Or.inr hxV'
      · exact Or.inl (Or.inl ⟨hx, hxV'⟩)
  have hweq : WeightedGraph.WeightEquiv (G' + Hin) G := by
    rw [WeightedGraph.weightEquiv_iff]
    intro e
    rw [WeightedGraph.weight_add, WeightedGraph.weight_add]
    by_cases heuv : e = s(u, v)
    · subst heuv
      have h1 : G'.weight s(u, v) = Δ := by simp [G', twoVertexReducedGraph]
      have h2 : Eneg.weight s(u, v) = -Δ := singleEdgeGraph_weight_self huv (-Δ)
      have h3 : (G.inducedSubgraph V').weight s(u, v) = G.weight s(u, v) := by
        by_cases hadj : G.graph.Adj u v
        · exact G.inducedSubgraph_weight_of_adj hu hv hadj
        · rw [G.weight_eq_zero_of_not_mem _ hadj]
          apply (G.inducedSubgraph V').weight_eq_zero_of_not_mem
          intro h
          rw [SimpleGraph.mem_edgeSet, WeightedGraph.inducedSubgraph_adj] at h
          exact hadj h.2.2
      rw [h1, h2, h3]
      ring
    · rw [singleEdgeGraph_weight_ne huv (-Δ) heuv, add_zero]
      induction e using Sym2.ind with
      | _ a b =>
        by_cases habV' : a ∈ V' ∧ b ∈ V'
        · have h1 : G'.weight s(a, b) = 0 := by
            have hall : ∀ x ∈ s(a, b), x ∈ V' := fun x hx => by
              rcases Sym2.mem_iff.mp hx with rfl | rfl
              · exact habV'.1
              · exact habV'.2
            simp [G', twoVertexReducedGraph, heuv, hall]
          have h2 : (G.inducedSubgraph V').weight s(a, b) = G.weight s(a, b) := by
            by_cases hadj : G.graph.Adj a b
            · exact G.inducedSubgraph_weight_of_adj habV'.1 habV'.2 hadj
            · rw [G.weight_eq_zero_of_not_mem _ hadj]
              apply (G.inducedSubgraph V').weight_eq_zero_of_not_mem
              intro h
              rw [SimpleGraph.mem_edgeSet, WeightedGraph.inducedSubgraph_adj] at h
              exact hadj h.2.2
          rw [h1, h2, zero_add]
        · have h2 : (G.inducedSubgraph V').weight s(a, b) = 0 := by
            apply (G.inducedSubgraph V').weight_eq_zero_of_not_mem
            intro h
            rw [SimpleGraph.mem_edgeSet, WeightedGraph.inducedSubgraph_adj] at h
            exact habV' ⟨h.1, h.2.1⟩
          rw [h2, add_zero]
          by_cases hadj : G.graph.Adj a b
          · have haout : a ∈ (G.verts \ V') ∪ {u, v} := by
              by_cases ha : a ∈ V'
              · have hb : b ∉ V' := fun hb => habV' ⟨ha, hb⟩
                have habnd : a ∈ G.boundary V' :=
                  WeightedGraph.mem_boundary_iff.mpr ⟨ha, b, hb, hadj⟩
                rw [hbnd] at habnd
                exact Finset.mem_union_right _ habnd
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨(G.adj_mem_verts hadj).1, ha⟩)
            have hbout : b ∈ (G.verts \ V') ∪ {u, v} := by
              by_cases hb : b ∈ V'
              · have ha : a ∉ V' := fun ha => habV' ⟨ha, hb⟩
                have hbbnd : b ∈ G.boundary V' :=
                  WeightedGraph.mem_boundary_iff.mpr ⟨hb, a, ha, hadj.symm⟩
                rw [hbnd] at hbbnd
                exact Finset.mem_union_right _ hbbnd
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨(G.adj_mem_verts hadj).2, hb⟩)
            have haout' : a = u ∨ a = v ∨ a ∈ G.verts ∧ a ∉ V' := by
              simpa [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
                Finset.mem_singleton, or_comm, or_left_comm] using haout
            have hbout' : b = u ∨ b = v ∨ b ∈ G.verts ∧ b ∉ V' := by
              simpa [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
                Finset.mem_singleton, or_comm, or_left_comm] using hbout
            simp [G', twoVertexReducedGraph, heuv, haout', hbout', hadj, habV']
          · rw [G.weight_eq_zero_of_not_mem _ hadj]
            simp [G', twoVertexReducedGraph, heuv, hadj]
  rw [DataTransformation.isOptimalityPreserving_iff]
  intro pout hpout
  let p := (twoVertexSeparatorReduction G V' u v huv hu hv p' p'' hp''_ne).reconstruct pout
  let pSum : KPartition (G' + Hin).verts k := p.restrictSub (le_of_eq hverts_sum)
  have huout : u ∈ G'.verts := by rw [hG'v]; simp
  have hvout : v ∈ G'.verts := by rw [hG'v]; simp
  have hp_G' : pSum.restrictSub (WeightedGraph.verts_subset_add_left G' Hin) = pout := by
    funext x
    simp only [pSum, p, twoVertexSeparatorReduction, KPartition.restrictSub_apply]
    by_cases hxV' : x.1 ∈ V'
    · have hxuv : x.1 = u ∨ x.1 = v := by
        have hxG' : x.1 ∈ (G.verts \ V') ∪ {u, v} := hG'v ▸ x.2
        rcases Finset.mem_union.mp hxG' with h1 | h2
        · exact False.elim ((Finset.mem_sdiff.mp h1).2 hxV')
        · simpa using h2
      simp only [hxV', ↓reduceDIte]
      split_ifs with hsame
      · rcases hxuv with hxu | hxv
        · have hxsub : (⟨x.1, by rw [WeightedGraph.inducedSubgraph_verts]; exact hxV'⟩ :
              (G.inducedSubgraph V').verts) = ⟨u, hu'⟩ := Subtype.ext hxu
          rw [hxsub, Equiv.swap_apply_left]
          exact congrArg pout (Subtype.ext hxu.symm)
        · have hxsub : (⟨x.1, by rw [WeightedGraph.inducedSubgraph_verts]; exact hxV'⟩ :
              (G.inducedSubgraph V').verts) = ⟨v, hv'⟩ := Subtype.ext hxv
          rw [hxsub, ← hp'_eq, Equiv.swap_apply_left, hsame]
          exact congrArg pout (Subtype.ext hxv.symm)
      · have hspec := (exists_perm_map_pair hp''_ne hsame).choose_spec
        rcases hxuv with hxu | hxv
        · have hxsub : (⟨x.1, by rw [WeightedGraph.inducedSubgraph_verts]; exact hxV'⟩ :
              (G.inducedSubgraph V').verts) = ⟨u, hu'⟩ := Subtype.ext hxu
          rw [hxsub, hspec.1]
          exact congrArg pout (Subtype.ext hxu.symm)
        · have hxsub : (⟨x.1, by rw [WeightedGraph.inducedSubgraph_verts]; exact hxV'⟩ :
              (G.inducedSubgraph V').verts) = ⟨v, hv'⟩ := Subtype.ext hxv
          rw [hxsub, hspec.2]
          exact congrArg pout (Subtype.ext hxv.symm)
    · simp only [hxV', ↓reduceDIte]
      rfl
  have hp_Hin_opt : Hin.IsOptimalKCut
      (pSum.restrictSub (WeightedGraph.verts_subset_add_right G' Hin)) := by
    rw [WeightedGraph.isOptimalKCut_iff]
    intro q
    refine (hHin_opt_bound q).trans_eq ?_
    symm
    let pIn := pSum.restrictSub (WeightedGraph.verts_subset_add_right G' Hin)
    change Hin.cutWeight pIn = (G.inducedSubgraph V').cutWeight p'
    rw [hHin_cutWeight pIn]
    by_cases hsame : pout ⟨u, huout⟩ = pout ⟨v, hvout⟩
    · have hperm : (pIn.restrictSub (WeightedGraph.verts_subset_add_left _ _)) =
          p'.permute (Equiv.swap (p' ⟨u, hu'⟩) (pout ⟨u, huout⟩)) := by
        funext x
        have hxV' : x.1 ∈ V' := le_of_eq (G.inducedSubgraph_verts V') x.2
        simp only [pIn, pSum, p, twoVertexSeparatorReduction, KPartition.restrictSub_apply,
          KPartition.permute_apply, hxV', ↓reduceDIte]
        split_ifs with hcond
        · rfl
        · exact False.elim (hcond hsame)
      have hpu_eq : pIn ⟨u, hHin_verts.symm ▸ hu⟩ = pIn ⟨v, hHin_verts.symm ▸ hv⟩ := by
        have h1 : pIn ⟨u, hHin_verts.symm ▸ hu⟩ =
            (pIn.restrictSub (WeightedGraph.verts_subset_add_left _ _)) ⟨u, hu'⟩ := rfl
        have h2 : pIn ⟨v, hHin_verts.symm ▸ hv⟩ =
            (pIn.restrictSub (WeightedGraph.verts_subset_add_left _ _)) ⟨v, hv'⟩ := rfl
        rw [h1, h2, hperm, KPartition.permute_apply, KPartition.permute_apply, hp'_eq]
      simp only [hpu_eq, ne_eq, not_true_eq_false, ↓reduceIte, add_zero, hperm,
        WeightedGraph.cutWeight_permute]
    · let π := (exists_perm_map_pair hp''_ne hsame).choose
      have hperm : (pIn.restrictSub (WeightedGraph.verts_subset_add_left _ _)) =
          p''.permute π := by
        funext x
        have hxV' : x.1 ∈ V' := le_of_eq (G.inducedSubgraph_verts V') x.2
        simp only [pIn, pSum, p, twoVertexSeparatorReduction, KPartition.restrictSub_apply,
          KPartition.permute_apply, hxV', ↓reduceDIte, π]
        split_ifs with hcond
        · exact False.elim (hsame hcond)
        · rfl
      have hpu_ne : pIn ⟨u, hHin_verts.symm ▸ hu⟩ ≠ pIn ⟨v, hHin_verts.symm ▸ hv⟩ := by
        have h1 : pIn ⟨u, hHin_verts.symm ▸ hu⟩ =
            (pIn.restrictSub (WeightedGraph.verts_subset_add_left _ _)) ⟨u, hu'⟩ := rfl
        have h2 : pIn ⟨v, hHin_verts.symm ▸ hv⟩ =
            (pIn.restrictSub (WeightedGraph.verts_subset_add_left _ _)) ⟨v, hv'⟩ := rfl
        rw [h1, h2, hperm, KPartition.permute_apply, KPartition.permute_apply]
        exact π.injective.ne hp''_ne
      simp only [hpu_ne, ne_eq, not_false_eq_true, ↓reduceIte, hperm,
        WeightedGraph.cutWeight_permute]
      dsimp only [Δ]
      ring
  have hoptSum : (G' + Hin).IsOptimalKCut pSum := by
    apply graph_sum_optimality pSum
    · rw [hp_G']; exact hpout
    · exact hp_Hin_opt
  rw [WeightedGraph.isOptimalKCut_iff]
  intro q
  let qSum : KPartition (G' + Hin).verts k := q.restrictSub (le_of_eq hverts_sum)
  have hq_eq : G.cutWeight q = (G' + Hin).cutWeight qSum := by
    have h := WeightedGraph.cutWeight_eq_of_weightEquiv hverts_sum hweq qSum
    have hq_id : qSum.restrictSub (le_of_eq hverts_sum.symm) = q := by funext x; rfl
    rw [hq_id] at h
    exact h.symm
  have hp_eq : G.cutWeight p = (G' + Hin).cutWeight pSum := by
    have h := WeightedGraph.cutWeight_eq_of_weightEquiv hverts_sum hweq pSum
    have hp_id : pSum.restrictSub (le_of_eq hverts_sum.symm) = p := by funext x; rfl
    rw [hp_id] at h
    exact h.symm
  rw [hq_eq, hp_eq]
  exact (WeightedGraph.isOptimalKCut_iff _ _).mp hoptSum qSum

end TwoVertexSeparator

/-! ### Negative-Weight Dominating Edges (Section 4.3, Theorem `theorem:dominating_mc`) -/

section DominatingEdges

variable {V : Type*} [DecidableEq V] {k : ℕ}

/-- Contracting the edge `{u, v}` in `G` by merging `v` into `u`: `v` is removed from the vertex
set, parallel edges `{u, x}` and `{v, x}` are merged by summing their weights, and `{u, v}` is
removed (`theorem:dominating_mc`). -/
noncomputable def WeightedGraph.contractEdge (G : WeightedGraph V) (u v : V) :
    WeightedGraph V := by
  classical
  let V' := G.verts.erase v
  exact
    { verts := V'
      graph :=
        { Adj := fun a b =>
            a ∈ V' ∧ b ∈ V' ∧ a ≠ b ∧
              (G.graph.Adj a b ∨ (a = u ∧ G.graph.Adj v b) ∨ (b = u ∧ G.graph.Adj a v))
          symm := ⟨fun a b ⟨ha, hb, hne, h⟩ =>
            ⟨hb, ha, hne.symm, by
              rcases h with h1 | ⟨rfl, h2⟩ | ⟨rfl, h3⟩
              · exact Or.inl h1.symm
              · exact Or.inr (Or.inr ⟨rfl, h2.symm⟩)
              · exact Or.inr (Or.inl ⟨rfl, h3.symm⟩)⟩⟩
          loopless := ⟨fun _ ⟨_, _, hne, _⟩ => hne rfl⟩ }
      adj_mem_verts := fun _ _ ⟨ha, hb, _, _⟩ => ⟨ha, hb⟩
      weight := fun e =>
        if (∀ x ∈ e, x ∈ V') ∧ ¬ e.IsDiag then
          if u ∈ e then
            G.weight e + G.weight (e.map (fun x => if x = u then v else x))
          else
            G.weight e
        else 0
      weight_eq_zero_of_not_mem := fun e he => by
        split_ifs with h1 h2
        · induction e using Sym2.ind with
          | _ a b =>
            have ha : a ∈ V' := h1.1 a (Sym2.mem_mk_left a b)
            have hb : b ∈ V' := h1.1 b (Sym2.mem_mk_right a b)
            have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using h1.2
            have hnot1 : ¬ G.graph.Adj a b := fun h => he ⟨ha, hb, hab, Or.inl h⟩
            rcases Sym2.mem_iff.mp h2 with hau | hbu
            · have hau' : a = u := hau.symm
              subst hau'
              have hnot2 : ¬ G.graph.Adj v b := fun h =>
                he ⟨ha, hb, hab, Or.inr (Or.inl ⟨rfl, h⟩)⟩
              have hmap : Sym2.map (fun x => if x = a then v else x) s(a, b) = s(v, b) := by
                simp [hab.symm]
              rw [hmap, G.weight_eq_zero_of_not_mem _ hnot1, G.weight_eq_zero_of_not_mem _ hnot2,
                add_zero]
            · have hbu' : b = u := hbu.symm
              subst hbu'
              have hnot2 : ¬ G.graph.Adj a v := fun h =>
                he ⟨ha, hb, hab, Or.inr (Or.inr ⟨rfl, h⟩)⟩
              have hmap : Sym2.map (fun x => if x = b then v else x) s(a, b) = s(a, v) := by
                simp [hab]
              rw [hmap, G.weight_eq_zero_of_not_mem _ hnot1, G.weight_eq_zero_of_not_mem _ hnot2,
                add_zero]
        · apply G.weight_eq_zero_of_not_mem
          intro hG
          apply he
          induction e using Sym2.ind with
          | _ a b =>
            exact ⟨h1.1 a (Sym2.mem_mk_left a b), h1.1 b (Sym2.mem_mk_right a b),
              by simpa [Sym2.mk_isDiag_iff] using h1.2, Or.inl hG⟩
        · rfl }

theorem WeightedGraph.contractEdge_verts (G : WeightedGraph V) (u v : V) :
    (G.contractEdge u v).verts = G.verts.erase v := by
  classical
  rfl

/-- Data transformation contracting edge `{u, v}` (`u, v ∈ G.verts`, `u ≠ v`): reconstruction
assigns `v` the same color as `u`. -/
noncomputable def contractEdgeReduction (G : WeightedGraph V) (u v : V)
    (hu : u ∈ G.verts) (huv : u ≠ v) : DataTransformation V k G where
  target := G.contractEdge u v
  reconstruct := fun p' x =>
    if hx : x.1 = v then
      p' ⟨u, by rw [WeightedGraph.contractEdge_verts]; exact Finset.mem_erase.mpr ⟨huv, hu⟩⟩
    else
      p' ⟨x.1, by rw [WeightedGraph.contractEdge_verts]; exact Finset.mem_erase.mpr ⟨hx, x.2⟩⟩

theorem contractEdgeReduction_target (G : WeightedGraph V) (u v : V)
    (hu : u ∈ G.verts) (huv : u ≠ v) :
    (contractEdgeReduction (k := k) G u v hu huv).target = G.contractEdge u v := by
  rfl

theorem contractEdgeReduction_reconstruct_eq (G : WeightedGraph V) {u v : V}
    (hu : u ∈ G.verts) (hv : v ∈ G.verts) (huv : u ≠ v)
    (p' : KPartition (contractEdgeReduction (k := k) G u v hu huv).target.verts k) :
    (contractEdgeReduction (k := k) G u v hu huv).reconstruct p' ⟨v, hv⟩ =
      (contractEdgeReduction (k := k) G u v hu huv).reconstruct p' ⟨u, hu⟩ := by
  simp [contractEdgeReduction, huv]

theorem contractEdgeReduction_isReduction (G : WeightedGraph V) {u v : V}
    (hu : u ∈ G.verts) (hv : v ∈ G.verts) (huv : u ≠ v) :
    (contractEdgeReduction (k := k) G u v hu huv).IsReduction := by
  rw [DataTransformation.isReduction_iff]
  left
  change (G.contractEdge u v).verts.card < G.verts.card
  rw [WeightedGraph.contractEdge_verts]
  exact Finset.card_erase_lt_of_mem hv

/-- Any `k`-partition `p` of `G` giving `u` and `v` the same color has the same cut weight in `G`
as its restriction to `G.contractEdge u v`. -/
theorem cutWeight_contractEdge_of_eq (G : WeightedGraph V) {u v : V}
    (hu : u ∈ G.verts) (hv : v ∈ G.verts) (huv : u ≠ v)
    (p : KPartition G.verts k) (hpuv : p ⟨u, hu⟩ = p ⟨v, hv⟩) :
    G.cutWeight p =
      (G.contractEdge u v).cutWeight
        (p.restrictSub
          (by rw [WeightedGraph.contractEdge_verts]; exact Finset.erase_subset v G.verts)) := by
  classical
  let G' := G.contractEdge u v
  have hG'v : G'.verts = G.verts.erase v := G.contractEdge_verts u v
  have hsub : G'.verts ⊆ G.verts := by rw [hG'v]; exact Finset.erase_subset v G.verts
  let p' : KPartition G'.verts k := p.restrictSub hsub
  let V' := G.verts.erase v
  let f : Sym2 V → Sym2 V := Sym2.map (fun x => if x = v then u else x)
  have hmap_cut : ∀ e ∈ G.cutEdges p, f e ∈ G'.cutEdges p' := by
    intro e he
    rw [WeightedGraph.mem_cutEdges, WeightedGraph.isCutEdge_iff] at he
    rcases he with ⟨a, b, rfl, hadj, hne⟩
    have ha_ne_v_or_hb : ¬(a.1 = v ∧ b.1 = v) := fun ⟨h1, h2⟩ => hadj.ne (h1.trans h2.symm)
    by_cases hav : a.1 = v
    · have hbv : b.1 ≠ v := fun h => ha_ne_v_or_hb ⟨hav, h⟩
      have hbu : b.1 ≠ u := by
        intro hbu
        apply hne
        have ha' : a = ⟨v, hv⟩ := Subtype.ext hav
        have hb' : b = ⟨u, hu⟩ := Subtype.ext hbu
        rw [ha', hb', hpuv]
      have hf : f s(a.1, b.1) = s(u, b.1) := by simp [f, hav, hbv]
      rw [hf, WeightedGraph.mem_cutEdges, WeightedGraph.isCutEdge_iff]
      refine ⟨⟨u, hG'v.symm ▸ Finset.mem_erase.mpr ⟨huv, hu⟩⟩,
        ⟨b.1, hG'v.symm ▸ Finset.mem_erase.mpr ⟨hbv, b.2⟩⟩, rfl,
        ⟨Finset.mem_erase.mpr ⟨huv, hu⟩, Finset.mem_erase.mpr ⟨hbv, b.2⟩, hbu.symm,
          Or.inr (Or.inl ⟨rfl, hav ▸ hadj⟩)⟩, ?_⟩
      change p ⟨u, hu⟩ ≠ p b
      rw [hpuv]
      exact (Subtype.ext hav : a = ⟨v, hv⟩) ▸ hne
    · by_cases hbv : b.1 = v
      · have hau : a.1 ≠ u := by
          intro hau
          apply hne
          have ha' : a = ⟨u, hu⟩ := Subtype.ext hau
          have hb' : b = ⟨v, hv⟩ := Subtype.ext hbv
          rw [ha', hb', hpuv]
        have hf : f s(a.1, b.1) = s(a.1, u) := by simp [f, hav, hbv]
        rw [hf, WeightedGraph.mem_cutEdges, WeightedGraph.isCutEdge_iff]
        refine ⟨⟨a.1, hG'v.symm ▸ Finset.mem_erase.mpr ⟨hav, a.2⟩⟩,
          ⟨u, hG'v.symm ▸ Finset.mem_erase.mpr ⟨huv, hu⟩⟩, rfl,
          ⟨Finset.mem_erase.mpr ⟨hav, a.2⟩, Finset.mem_erase.mpr ⟨huv, hu⟩, hau,
            Or.inr (Or.inr ⟨rfl, hbv ▸ hadj⟩)⟩, ?_⟩
        change p a ≠ p ⟨u, hu⟩
        rw [hpuv]
        exact (Subtype.ext hbv : b = ⟨v, hv⟩) ▸ hne
      · have hf : f s(a.1, b.1) = s(a.1, b.1) := by simp [f, hav, hbv]
        rw [hf, WeightedGraph.mem_cutEdges, WeightedGraph.isCutEdge_iff]
        exact ⟨⟨a.1, hG'v.symm ▸ Finset.mem_erase.mpr ⟨hav, a.2⟩⟩,
          ⟨b.1, hG'v.symm ▸ Finset.mem_erase.mpr ⟨hbv, b.2⟩⟩, rfl,
          ⟨Finset.mem_erase.mpr ⟨hav, a.2⟩, Finset.mem_erase.mpr ⟨hbv, b.2⟩, hadj.ne,
            Or.inl hadj⟩, hne⟩
  rw [WeightedGraph.cutWeight_eq, WeightedGraph.cutWeight_eq]
  rw [← Finset.sum_fiberwise_of_maps_to hmap_cut]
  refine Finset.sum_congr rfl fun e' he' => ?_
  rw [WeightedGraph.mem_cutEdges, WeightedGraph.isCutEdge_iff] at he'
  rcases he' with ⟨a, b, rfl, hadj', hne'⟩
  have ha : a.1 ∈ V' := le_of_eq hG'v a.2
  have hb : b.1 ∈ V' := le_of_eq hG'v b.2
  have hab : a.1 ≠ b.1 := hadj'.2.2.1
  have hnd : ¬ (s(a.1, b.1) : Sym2 V).IsDiag := by simpa [Sym2.mk_isDiag_iff] using hab
  have hallV' : ∀ x ∈ s(a.1, b.1), x ∈ V' := fun x hx => by
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
  have hav : a.1 ≠ v := (Finset.mem_erase.mp ha).1
  have hbv : b.1 ≠ v := (Finset.mem_erase.mp hb).1
  by_cases hu_mem : u ∈ s(a.1, b.1)
  · rcases Sym2.mem_iff.mp hu_mem with hau | hbu
    · have hbu : b.1 ≠ u := fun h => hab (hau.symm.trans h.symm)
      have hG'w : G'.weight s(a.1, b.1) = G.weight s(a.1, b.1) + G.weight s(v, b.1) := by
        have hmap : Sym2.map (fun x => if x = u then v else x) s(a.1, b.1) = s(v, b.1) := by
          simp [hau.symm, hbu]
        change (if (∀ x ∈ s(a.1, b.1), x ∈ V') ∧ ¬ (s(a.1, b.1) : Sym2 V).IsDiag then
          if u ∈ s(a.1, b.1) then
            G.weight s(a.1, b.1) +
              G.weight (Sym2.map (fun x => if x = u then v else x) s(a.1, b.1))
          else G.weight s(a.1, b.1) else 0) = _
        simp [hallV', hnd, hu_mem, hmap]
      rw [hG'w]
      have hfilt : (G.cutEdges p).filter (fun e => f e = s(a.1, b.1)) ⊆
          {s(a.1, b.1), s(v, b.1)} := by
        intro e he
        rw [Finset.mem_filter, WeightedGraph.mem_cutEdges, WeightedGraph.isCutEdge_iff] at he
        rcases he.1 with ⟨x, y, rfl, _, _⟩
        have hfe : s(if x.1 = v then u else x.1, if y.1 = v then u else y.1) = s(a.1, b.1) := he.2
        rw [Sym2.eq_iff] at hfe
        rw [Finset.mem_insert, Finset.mem_singleton]
        rcases hfe with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · have hyb : y.1 = b.1 := by
            split_ifs at hy with hyv
            · exact False.elim (hbu hy.symm)
            · exact hy
          split_ifs at hx with hxv
          · right; rw [hxv, hyb]
          · left; rw [hx, hyb]
        · have hxb : x.1 = b.1 := by
            split_ifs at hx with hxv
            · exact False.elim (hbu hx.symm)
            · exact hx
          split_ifs at hy with hyv
          · right; rw [hxb, hyv, Sym2.eq_swap]
          · left; rw [hxb, hy, Sym2.eq_swap]
      have hne_edges : s(a.1, b.1) ≠ s(v, b.1) := by
        intro h
        rw [Sym2.eq_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hav h1
        · exact hbv h2
      calc
        ∑ e ∈ (G.cutEdges p).filter (fun e => f e = s(a.1, b.1)), G.weight e
          = ∑ e ∈ ({s(a.1, b.1), s(v, b.1)} : Finset (Sym2 V)), G.weight e := by
              refine Finset.sum_subset hfilt fun e he henot => ?_
              rw [Finset.mem_filter] at henot
              rw [Finset.mem_insert, Finset.mem_singleton] at he
              rcases he with rfl | rfl
              · apply G.weight_eq_zero_of_not_mem
                intro hG
                apply henot
                refine ⟨WeightedGraph.mem_cutEdges.mpr (WeightedGraph.isCutEdge_iff.mpr
                  ⟨⟨a.1, Finset.mem_of_mem_erase ha⟩, ⟨b.1, Finset.mem_of_mem_erase hb⟩,
                    rfl, hG, hne'⟩), ?_⟩
                simp [f, hav, hbv]
              · apply G.weight_eq_zero_of_not_mem
                intro hG
                apply henot
                refine ⟨WeightedGraph.mem_cutEdges.mpr (WeightedGraph.isCutEdge_iff.mpr
                  ⟨⟨v, hv⟩, ⟨b.1, Finset.mem_of_mem_erase hb⟩, rfl, hG, ?_⟩), ?_⟩
                · rw [← hpuv]
                  have ha' : (⟨a.1, Finset.mem_of_mem_erase ha⟩ : ↥G.verts) = ⟨u, hu⟩ :=
                    Subtype.ext hau.symm
                  exact ha' ▸ hne'
                · simp [f, hbv, hau]
        _ = G.weight s(a.1, b.1) + G.weight s(v, b.1) := Finset.sum_pair hne_edges
    · have hau : a.1 ≠ u := fun h => hab (h.trans hbu)
      have hG'w : G'.weight s(a.1, b.1) = G.weight s(a.1, b.1) + G.weight s(a.1, v) := by
        have hmap : Sym2.map (fun x => if x = u then v else x) s(a.1, b.1) = s(a.1, v) := by
          simp [hbu.symm, hau]
        change (if (∀ x ∈ s(a.1, b.1), x ∈ V') ∧ ¬ (s(a.1, b.1) : Sym2 V).IsDiag then
          if u ∈ s(a.1, b.1) then
            G.weight s(a.1, b.1) +
              G.weight (Sym2.map (fun x => if x = u then v else x) s(a.1, b.1))
          else G.weight s(a.1, b.1) else 0) = _
        simp [hallV', hnd, hu_mem, hmap]
      rw [hG'w]
      have hfilt : (G.cutEdges p).filter (fun e => f e = s(a.1, b.1)) ⊆
          {s(a.1, b.1), s(a.1, v)} := by
        intro e he
        rw [Finset.mem_filter, WeightedGraph.mem_cutEdges, WeightedGraph.isCutEdge_iff] at he
        rcases he.1 with ⟨x, y, rfl, _, _⟩
        have hfe : s(if x.1 = v then u else x.1, if y.1 = v then u else y.1) = s(a.1, b.1) := he.2
        rw [Sym2.eq_iff] at hfe
        rw [Finset.mem_insert, Finset.mem_singleton]
        rcases hfe with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · have hxa : x.1 = a.1 := by
            split_ifs at hx with hxv
            · exact False.elim (hau hx.symm)
            · exact hx
          split_ifs at hy with hyv
          · right; rw [hxa, hyv]
          · left; rw [hxa, hy]
        · have hya : y.1 = a.1 := by
            split_ifs at hy with hyv
            · exact False.elim (hau hy.symm)
            · exact hy
          split_ifs at hx with hxv
          · right; rw [hya, hxv, Sym2.eq_swap]
          · left; rw [hya, hx, Sym2.eq_swap]
      have hne_edges : s(a.1, b.1) ≠ s(a.1, v) := by
        intro h
        rw [Sym2.eq_iff] at h
        rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hbv h2
        · exact hav h1
      calc
        ∑ e ∈ (G.cutEdges p).filter (fun e => f e = s(a.1, b.1)), G.weight e
          = ∑ e ∈ ({s(a.1, b.1), s(a.1, v)} : Finset (Sym2 V)), G.weight e := by
              refine Finset.sum_subset hfilt fun e he henot => ?_
              rw [Finset.mem_filter] at henot
              rw [Finset.mem_insert, Finset.mem_singleton] at he
              rcases he with rfl | rfl
              · apply G.weight_eq_zero_of_not_mem
                intro hG
                apply henot
                refine ⟨WeightedGraph.mem_cutEdges.mpr (WeightedGraph.isCutEdge_iff.mpr
                  ⟨⟨a.1, Finset.mem_of_mem_erase ha⟩, ⟨b.1, Finset.mem_of_mem_erase hb⟩,
                    rfl, hG, hne'⟩), ?_⟩
                simp [f, hav, hbv]
              · apply G.weight_eq_zero_of_not_mem
                intro hG
                apply henot
                refine ⟨WeightedGraph.mem_cutEdges.mpr (WeightedGraph.isCutEdge_iff.mpr
                  ⟨⟨a.1, Finset.mem_of_mem_erase ha⟩, ⟨v, hv⟩, rfl, hG, ?_⟩), ?_⟩
                · rw [← hpuv]
                  have hb' : (⟨b.1, Finset.mem_of_mem_erase hb⟩ : ↥G.verts) = ⟨u, hu⟩ :=
                    Subtype.ext hbu.symm
                  exact hb' ▸ hne'
                · simp [f, hav, hbu]
        _ = G.weight s(a.1, b.1) + G.weight s(a.1, v) := Finset.sum_pair hne_edges
  · have hau : a.1 ≠ u := fun h => hu_mem (h ▸ Sym2.mem_mk_left a.1 b.1)
    have hbu : b.1 ≠ u := fun h => hu_mem (h ▸ Sym2.mem_mk_right a.1 b.1)
    have hG'w : G'.weight s(a.1, b.1) = G.weight s(a.1, b.1) := by
      change (if (∀ x ∈ s(a.1, b.1), x ∈ V') ∧ ¬ (s(a.1, b.1) : Sym2 V).IsDiag then
        if u ∈ s(a.1, b.1) then _ else G.weight s(a.1, b.1) else 0) = _
      simp [hallV', hnd, hu_mem]
    rw [hG'w]
    have hhadj : G.graph.Adj a.1 b.1 := by
      rcases hadj'.2.2.2 with h1 | ⟨h2, _⟩ | ⟨h3, _⟩
      · exact h1
      · exact False.elim (hau h2)
      · exact False.elim (hbu h3)
    have hfilt : (G.cutEdges p).filter (fun e => f e = s(a.1, b.1)) = {s(a.1, b.1)} := by
      ext e
      rw [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hecut, hfe⟩
        rw [WeightedGraph.mem_cutEdges, WeightedGraph.isCutEdge_iff] at hecut
        rcases hecut with ⟨x, y, rfl, _, _⟩
        have hfe' : s(if x.1 = v then u else x.1, if y.1 = v then u else y.1) = s(a.1, b.1) := hfe
        rw [Sym2.eq_iff] at hfe'
        rcases hfe' with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · have hx' : x.1 = a.1 := by
            split_ifs at hx with hxv
            · exact False.elim (hau hx.symm)
            · exact hx
          have hy' : y.1 = b.1 := by
            split_ifs at hy with hyv
            · exact False.elim (hbu hy.symm)
            · exact hy
          rw [hx', hy']
        · have hx' : x.1 = b.1 := by
            split_ifs at hx with hxv
            · exact False.elim (hbu hx.symm)
            · exact hx
          have hy' : y.1 = a.1 := by
            split_ifs at hy with hyv
            · exact False.elim (hau hy.symm)
            · exact hy
          rw [hx', hy', Sym2.eq_swap]
      · rintro rfl
        refine ⟨WeightedGraph.mem_cutEdges.mpr (WeightedGraph.isCutEdge_iff.mpr
          ⟨⟨a.1, Finset.mem_of_mem_erase ha⟩, ⟨b.1, Finset.mem_of_mem_erase hb⟩,
            rfl, hhadj, hne'⟩), ?_⟩
        simp [f, hav, hbv]
    rw [hfilt, Finset.sum_singleton]

/-- **Theorem (`theorem:dominating_mc`, Negative Dominating Edges)**: Let `S ⊆ V` and
`e = {u, v} ∈ δ_G(S)` satisfy `-w(e) ≥ ∑_{e' ∈ δ_G(S) \ {e}} |w(e')|` (which in particular
implies `w(e) ≤ 0`, strictly generalizing the `w(e) < 0` hypothesis of the paper). Then
contracting `e` is an optimality-preserving data reduction for Maximum `k`-Cut (Section 4.3). -/
theorem negative_dominating_edge_isOptimalityPreserving (G : WeightedGraph V) {S : Finset V}
    {u v : V} (huS : u ∈ S) (hvS : v ∉ S) (hadj : G.graph.Adj u v)
    (hdom : -G.weight s(u, v) ≥ ∑ e' ∈ (G.cutSet S).erase s(u, v), |G.weight e'|) :
    (contractEdgeReduction (k := k) G u v
      (G.adj_mem_verts hadj).1 hadj.ne).IsOptimalityPreserving := by
  classical
  have hu : u ∈ G.verts := (G.adj_mem_verts hadj).1
  have hv : v ∈ G.verts := (G.adj_mem_verts hadj).2
  have huv : u ≠ v := hadj.ne
  rw [DataTransformation.isOptimalityPreserving_iff]
  intro p' hp'
  let p := (contractEdgeReduction (k := k) G u v hu huv).reconstruct p'
  have hp_uv : p ⟨u, hu⟩ = p ⟨v, hv⟩ := by
    simp [p, contractEdgeReduction, huv]
  have hsub : (G.contractEdge u v).verts ⊆ G.verts := by
    rw [WeightedGraph.contractEdge_verts]; exact Finset.erase_subset v G.verts
  have hp_rest : p.restrictSub hsub = p' := by
    funext x
    have hx : x.1 ≠ v := (Finset.mem_erase.mp (le_of_eq (G.contractEdge_verts u v) x.2)).1
    simp [p, contractEdgeReduction, hx]
  have hp_wt : G.cutWeight p = (G.contractEdge u v).cutWeight p' := by
    rw [cutWeight_contractEdge_of_eq G hu hv huv p hp_uv, hp_rest]
  rw [WeightedGraph.isOptimalKCut_iff]
  intro q
  by_cases hquv : q ⟨u, hu⟩ = q ⟨v, hv⟩
  · rw [cutWeight_contractEdge_of_eq G hu hv huv q hquv, hp_wt]
    exact (WeightedGraph.isOptimalKCut_iff _ _).mp hp' _
  · let π : Equiv.Perm (Fin k) := Equiv.swap (q ⟨u, hu⟩) (q ⟨v, hv⟩)
    let q' : KPartition G.verts k := q.partialPermute π {x : G.verts | x.1 ∈ S}
    have hq'_uv : q' ⟨u, hu⟩ = q' ⟨v, hv⟩ := by
      have hu_in : (⟨u, hu⟩ : G.verts) ∈ {x : G.verts | x.1 ∈ S} := huS
      have hv_out : (⟨v, hv⟩ : G.verts) ∉ {x : G.verts | x.1 ∈ S} := hvS
      dsimp only [q']
      rw [KPartition.partialPermute_of_mem q π hu_in,
        KPartition.partialPermute_of_notMem q π hv_out]
      exact Equiv.swap_apply_left _ _
    have hcut_diff : G.cutWeight q ≤ G.cutWeight q' := by
      have hind : ∀ r : KPartition G.verts k,
          G.cutWeight r =
            ∑ e ∈ G.edgeFinset, if e ∈ G.cutEdges r then G.weight e else 0 := by
        intro r
        rw [WeightedGraph.cutWeight_eq, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr (G.cutEdges_subset_edgeFinset r)]
      rw [hind q, hind q', ← sub_nonneg, ← Finset.sum_sub_distrib]
      have hcut_sub : G.cutSet S ⊆ G.edgeFinset := fun e he =>
        WeightedGraph.mem_edgeFinset.mpr (WeightedGraph.mem_cutSet_iff.mp he).1
      have hzero_out : ∀ e ∈ G.edgeFinset \ G.cutSet S,
          (if e ∈ G.cutEdges q' then G.weight e else 0) -
            (if e ∈ G.cutEdges q then G.weight e else 0) = 0 := by
        intro e he
        rw [Finset.mem_sdiff, WeightedGraph.mem_edgeFinset, WeightedGraph.mem_cutSet_iff] at he
        induction e using Sym2.ind with
        | _ a b =>
          have hadj_ab : G.graph.Adj a b := he.1
          have hmem_ab := G.adj_mem_verts hadj_ab
          have hsame_side : (a ∈ S ∧ b ∈ S) ∨ (a ∉ S ∧ b ∉ S) := by
            by_cases haS : a ∈ S <;> by_cases hbS : b ∈ S
            · exact Or.inl ⟨haS, hbS⟩
            · exact False.elim (he.2 ⟨hadj_ab, a, haS, b, hbS, rfl⟩)
            · exact False.elim (he.2 ⟨hadj_ab, b, hbS, a, haS, Sym2.eq_swap⟩)
            · exact Or.inr ⟨haS, hbS⟩
          have hiff : s(a, b) ∈ G.cutEdges q' ↔ s(a, b) ∈ G.cutEdges q := by
            rw [WeightedGraph.s_mem_cutEdges_iff (u := ⟨a, hmem_ab.1⟩) (v := ⟨b, hmem_ab.2⟩),
              WeightedGraph.s_mem_cutEdges_iff (u := ⟨a, hmem_ab.1⟩) (v := ⟨b, hmem_ab.2⟩)]
            dsimp only [q']
            rcases hsame_side with ⟨haS, hbS⟩ | ⟨haS, hbS⟩
            · have ha_in : (⟨a, hmem_ab.1⟩ : G.verts) ∈ {x : G.verts | x.1 ∈ S} := haS
              have hb_in : (⟨b, hmem_ab.2⟩ : G.verts) ∈ {x : G.verts | x.1 ∈ S} := hbS
              rw [KPartition.partialPermute_of_mem q π ha_in,
                KPartition.partialPermute_of_mem q π hb_in, π.injective.ne_iff]
            · have ha_out : (⟨a, hmem_ab.1⟩ : G.verts) ∉ {x : G.verts | x.1 ∈ S} := haS
              have hb_out : (⟨b, hmem_ab.2⟩ : G.verts) ∉ {x : G.verts | x.1 ∈ S} := hbS
              rw [KPartition.partialPermute_of_notMem q π ha_out,
                KPartition.partialPermute_of_notMem q π hb_out]
          simp [hiff]
      rw [← Finset.sum_sdiff hcut_sub, Finset.sum_eq_zero hzero_out, zero_add]
      have huv_mem : s(u, v) ∈ G.cutSet S :=
        WeightedGraph.s_mem_cutSet_iff.mpr ⟨hadj, Or.inl ⟨huS, hvS⟩⟩
      rw [← Finset.add_sum_erase _ _ huv_mem]
      have huv_q : s(u, v) ∈ G.cutEdges q :=
        WeightedGraph.s_mem_cutEdges_iff (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) |>.mpr ⟨hadj, hquv⟩
      have huv_q' : s(u, v) ∉ G.cutEdges q' := by
        rw [WeightedGraph.s_mem_cutEdges_iff (u := ⟨u, hu⟩) (v := ⟨v, hv⟩)]
        intro h; exact h.2 hq'_uv
      simp only [huv_q', huv_q, ↓reduceIte, zero_sub]
      have hrest :
          -∑ e' ∈ (G.cutSet S).erase s(u, v), |G.weight e'| ≤
            ∑ e' ∈ (G.cutSet S).erase s(u, v),
              ((if e' ∈ G.cutEdges q' then G.weight e' else 0) -
                (if e' ∈ G.cutEdges q then G.weight e' else 0)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun e' _ => ?_
        split_ifs
        · linarith [abs_nonneg (G.weight e')]
        · linarith [neg_abs_le (G.weight e')]
        · linarith [le_abs_self (G.weight e')]
        · linarith [abs_nonneg (G.weight e')]
      linarith [hdom]
    calc
      G.cutWeight q ≤ G.cutWeight q' := hcut_diff
      _ = (G.contractEdge u v).cutWeight (q'.restrictSub hsub) :=
        cutWeight_contractEdge_of_eq G hu hv huv q' hq'_uv
      _ ≤ (G.contractEdge u v).cutWeight p' := (WeightedGraph.isOptimalKCut_iff _ _).mp hp' _
      _ = G.cutWeight p := hp_wt.symm

end DominatingEdges

end Papers.arxiv_2607_03281
