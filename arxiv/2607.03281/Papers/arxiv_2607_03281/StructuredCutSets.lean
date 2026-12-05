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

public import CslibFrontier.Algorithms.Lean.MaxFlow.HopcroftKarp
public import CslibFrontier.Algorithms.WordRAM.HopcroftKarp
public import Papers.arxiv_2607_03281.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Sqrt
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Data Separations and Structured Cut Set Reconstruction

Formalizes Section 5.1 (*Separating (Bi)connected Components*) and Section 5.2.1
(*Reconstruction for Structured Cut Sets*, `definition:bipartite_complement`,
`theorem:two_layer_reconstructor`, `corollary:two_layer_reconstructor`) of Michael Kaibel and
Petra Mutzel, *Optimality-Preserving Data Reduction for Maximum k-Cut (Full Version)*
(`arXiv:2607.03281`).

## Main definitions

* `smallOverlapSeparation`: optimality-preserving separation of `G₁ + G₂` when `|V₁ ∩ V₂| ≤ 1`,
  covering both connected and biconnected components (Section 5.1).
* `bipartiteComplement` and `bipartiteComplementAdj`: bipartite complement graph
  (`definition:bipartite_complement`).
* `colorRelationAdj` and `colorRelationComplAdj`: the `2k`-vertex colour relation graph `G_CR`
  and its bipartite complement (Section 5.2.1).
* `reconstructSCS`: executable reconstruction algorithm calling
  `Cslib.Algorithms.Lean.MaxFlow.hopcroftKarpDense` on `colorRelationComplAdj` (Section 5.2.1).
* `colorRelationDenseInstance`: Word-RAM dense bipartite matching instance for the `O(k^{2.5})`
  matching core via `Cslib.Algorithms.WordRAM.HopcroftKarp.denseMatchingProgram`.

## Main results

* `smallOverlapSeparation_isOptimalityPreserving`: separating (bi)connected components preserves
  optimality (Section 5.1).
* `exists_cut_all_iff_hasPerfectMatching`: a valid cut-all reconstruction exists iff the
  bipartite complement of `G_CR` admits a perfect matching.
* `reconstructSCS_isSome_iff` and `reconstructSCS_spec`: correctness of `ReconstructSCS`
  (**Theorem `theorem:two_layer_reconstructor`**).
* `reconstructSCS_wordRAM_matching_exec` and `reconstructSCSTime_le_bound`: verified Word-RAM
  `O(k^{2.5})` matching runtime and `O(n + |C| + k^{2.5})` total runtime bound
  (**Theorem `theorem:two_layer_reconstructor`**).
* `reconstructSCS_isOptimalKCut`: optimality of the reconstructed partition for positive cut
  sets (**Corollary `corollary:two_layer_reconstructor`**).
-/

public section

namespace Papers.arxiv_2607_03281

/-! ### Separating (Bi)connected Components (Section 5.1) -/

section SmallOverlap

variable {V : Type*} [DecidableEq V] {k : ℕ}

/-- Any two `k`-partitions on finite sets intersecting in at most one vertex have equivalent
restrictions on the intersection (Section 5.1). -/
theorem equiv_on_inter_of_card_le_one {V₁ V₂ : Finset V} (hinter : (V₁ ∩ V₂).card ≤ 1)
    (p₁ : KPartition V₁ k) (p₂ : KPartition V₂ k) :
    (p₁.restrictSub Finset.inter_subset_left).Equiv
      (p₂.restrictSub Finset.inter_subset_right) := by
  rw [KPartition.equiv_iff]
  by_cases hempty : (V₁ ∩ V₂).card = 0
  · refine ⟨1, ?_⟩
    funext x
    have h0 : V₁ ∩ V₂ = ∅ := Finset.card_eq_zero.mp hempty
    exact False.elim (by rw [h0] at x; exact Finset.notMem_empty x.1 x.2)
  · have h1 : (V₁ ∩ V₂).card = 1 := by omega
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1
    have hv₁ : v ∈ V₁ := (Finset.mem_inter.mp (by rw [hv]; exact Finset.mem_singleton_self v)).1
    have hv₂ : v ∈ V₂ := (Finset.mem_inter.mp (by rw [hv]; exact Finset.mem_singleton_self v)).2
    refine ⟨Equiv.swap (p₁ ⟨v, hv₁⟩) (p₂ ⟨v, hv₂⟩), ?_⟩
    funext x
    have hxv : x.1 = v := Finset.mem_singleton.mp (hv ▸ x.2)
    simp only [KPartition.permute_apply, KPartition.restrictSub_apply]
    have hx₁ : (⟨x.1, Finset.inter_subset_left x.2⟩ : ↥V₁) = ⟨v, hv₁⟩ := Subtype.ext hxv
    have hx₂ : (⟨x.1, Finset.inter_subset_right x.2⟩ : ↥V₂) = ⟨v, hv₂⟩ := Subtype.ext hxv
    rw [hx₁, hx₂, Equiv.swap_apply_left]

/-- Binary data separation decomposing `G₁ + G₂` into `G₁` and `G₂` whenever `|V₁ ∩ V₂| ≤ 1`,
covering both connected (`|V₁ ∩ V₂| = 0`) and biconnected (`|V₁ ∩ V₂| = 1`) components
(Section 5.1). -/
noncomputable def smallOverlapSeparation (G₁ G₂ : WeightedGraph V)
    (hinter : (G₁.verts ∩ G₂.verts).card ≤ 1) :
    DataSeparation V k (G₁ + G₂) Bool :=
  DataSeparation.ofPair G₁ G₂ fun p₁ p₂ =>
    let hex := solution_reconstruction p₁ p₂ (equiv_on_inter_of_card_le_one hinter p₁ p₂)
    hex.choose.restrictSub (le_of_eq (WeightedGraph.verts_add G₁ G₂))

theorem smallOverlapSeparation_parts_false (G₁ G₂ : WeightedGraph V)
    (hinter : (G₁.verts ∩ G₂.verts).card ≤ 1) :
    (smallOverlapSeparation (k := k) G₁ G₂ hinter).parts false = G₁ :=
  DataSeparation.ofPair_parts_false

theorem smallOverlapSeparation_parts_true (G₁ G₂ : WeightedGraph V)
    (hinter : (G₁.verts ∩ G₂.verts).card ≤ 1) :
    (smallOverlapSeparation (k := k) G₁ G₂ hinter).parts true = G₂ :=
  DataSeparation.ofPair_parts_true

/-- Separating a graph `G₁ + G₂` along an overlap of size at most `1` (connected or biconnected
components) is an optimality-preserving data separation (Section 5.1). -/
theorem smallOverlapSeparation_isOptimalityPreserving (G₁ G₂ : WeightedGraph V)
    (hinter : (G₁.verts ∩ G₂.verts).card ≤ 1) :
    (smallOverlapSeparation (k := k) G₁ G₂ hinter).IsOptimalityPreserving := by
  rw [smallOverlapSeparation, DataSeparation.ofPair_isOptimalityPreserving_iff]
  intro p₁ p₂ h₁ h₂
  let hex := solution_reconstruction p₁ p₂ (equiv_on_inter_of_card_le_one hinter p₁ p₂)
  let p : KPartition (G₁ + G₂).verts k :=
    hex.choose.restrictSub (le_of_eq (WeightedGraph.verts_add G₁ G₂))
  apply graph_sum_optimality p
  · have hleft : p.restrictSub (WeightedGraph.verts_subset_add_left G₁ G₂) =
        hex.choose.restrictSub Finset.subset_union_left := by funext x; rfl
    rw [hleft]
    exact (G₁.isOptimalKCut_iff_of_equiv hex.choose_spec.1.symm).mp h₁
  · have hright : p.restrictSub (WeightedGraph.verts_subset_add_right G₁ G₂) =
        hex.choose.restrictSub Finset.subset_union_right := by funext x; rfl
    rw [hright]
    exact (G₂.isOptimalKCut_iff_of_equiv hex.choose_spec.2.symm).mp h₂

end SmallOverlap

/-! ### Cut-Set Partition Decomposition Helpers (Section 5.2) -/

section CutSetSplit

variable {V : Type*} [DecidableEq V] {k : ℕ}

theorem mem_boundary_left_of_partition {G : WeightedGraph V} {V₁ V₂ : Finset V}
    (hdisj : Disjoint V₁ V₂) (hunion : V₁ ∪ V₂ = G.verts) {v : V} :
    v ∈ G.boundary V₁ ↔ v ∈ V₁ ∧ ∃ w ∈ V₂, G.graph.Adj v w := by
  rw [WeightedGraph.mem_boundary_iff]
  constructor
  · rintro ⟨hv, w, hw1, hadj⟩
    have hwG : w ∈ V₁ ∪ V₂ := hunion.symm ▸ (G.adj_mem_verts hadj).2
    exact ⟨hv, w, (Finset.mem_union.mp hwG).resolve_left hw1, hadj⟩
  · rintro ⟨hv, w, hw2, hadj⟩
    exact ⟨hv, w, Finset.disjoint_right.mp hdisj hw2, hadj⟩

theorem mem_boundary_right_of_partition {G : WeightedGraph V} {V₁ V₂ : Finset V}
    (hdisj : Disjoint V₁ V₂) (hunion : V₁ ∪ V₂ = G.verts) {w : V} :
    w ∈ G.boundary V₂ ↔ w ∈ V₂ ∧ ∃ v ∈ V₁, G.graph.Adj v w := by
  rw [WeightedGraph.mem_boundary_iff]
  constructor
  · rintro ⟨hw, v, hv2, hadj⟩
    have hvG : v ∈ V₁ ∪ V₂ := hunion.symm ▸ (G.adj_mem_verts hadj).2
    exact ⟨hw, v, (Finset.mem_union.mp hvG).resolve_right hv2, hadj.symm⟩
  · rintro ⟨hw, v, hv1, hadj⟩
    exact ⟨hw, v, Finset.disjoint_left.mp hdisj hv1, hadj.symm⟩

theorem edgeInducedSubgraph_cutSet_verts {G : WeightedGraph V} {V₁ V₂ : Finset V}
    (hdisj : Disjoint V₁ V₂) (hunion : V₁ ∪ V₂ = G.verts) :
    (G.edgeInducedSubgraph (G.cutSet V₁)).verts = G.boundary V₁ ∪ G.boundary V₂ := by
  ext x
  rw [WeightedGraph.mem_edgeInducedSubgraph_verts, Finset.mem_union,
    mem_boundary_left_of_partition hdisj hunion, mem_boundary_right_of_partition hdisj hunion]
  constructor
  · rintro ⟨e, heC, heG, hxe⟩
    induction e using Sym2.ind with
    | _ a b =>
      rw [WeightedGraph.s_mem_cutSet_iff] at heC
      rcases Sym2.mem_iff.mp hxe with hxa | hxb
      · subst hxa
        rcases heC.2 with ⟨ha1, hb1⟩ | ⟨hb1, ha1⟩
        · have hb2 : b ∈ V₂ :=
            (Finset.mem_union.mp (hunion.symm ▸ (G.adj_mem_verts heC.1).2)).resolve_left hb1
          exact Or.inl ⟨ha1, b, hb2, heC.1⟩
        · have ha2 : x ∈ V₂ :=
            (Finset.mem_union.mp (hunion.symm ▸ (G.adj_mem_verts heC.1).1)).resolve_left ha1
          exact Or.inr ⟨ha2, b, hb1, heC.1.symm⟩
      · subst hxb
        rcases heC.2 with ⟨ha1, hb1⟩ | ⟨hb1, ha1⟩
        · have hb2 : x ∈ V₂ :=
            (Finset.mem_union.mp (hunion.symm ▸ (G.adj_mem_verts heC.1).2)).resolve_left hb1
          exact Or.inr ⟨hb2, a, ha1, heC.1⟩
        · have ha2 : a ∈ V₂ :=
            (Finset.mem_union.mp (hunion.symm ▸ (G.adj_mem_verts heC.1).1)).resolve_left ha1
          exact Or.inl ⟨hb1, a, ha2, heC.1.symm⟩
  · rintro (⟨hx1, w, hw2, hadj⟩ | ⟨hx2, v, hv1, hadj⟩)
    · refine ⟨s(x, w), ?_, hadj, Sym2.mem_mk_left x w⟩
      exact WeightedGraph.s_mem_cutSet_iff.mpr
        ⟨hadj, Or.inl ⟨hx1, Finset.disjoint_right.mp hdisj hw2⟩⟩
    · refine ⟨s(v, x), ?_, hadj, Sym2.mem_mk_right v x⟩
      exact WeightedGraph.s_mem_cutSet_iff.mpr
        ⟨hadj, Or.inl ⟨hv1, Finset.disjoint_right.mp hdisj hx2⟩⟩

omit [DecidableEq V] in
theorem disjoint_boundaries_of_partition {G : WeightedGraph V} {V₁ V₂ : Finset V}
    (hdisj : Disjoint V₁ V₂) :
    Disjoint (G.boundary V₁) (G.boundary V₂) :=
  hdisj.mono (G.boundary_subset V₁) (G.boundary_subset V₂)

theorem graph_eq_sum_cutSet {G : WeightedGraph V} {V₁ V₂ : Finset V}
    (hdisj : Disjoint V₁ V₂) (hunion : V₁ ∪ V₂ = G.verts) :
    ((G.inducedSubgraph V₁ + G.inducedSubgraph V₂) +
      G.edgeInducedSubgraph (G.cutSet V₁)).verts = G.verts ∧
      WeightedGraph.WeightEquiv
        ((G.inducedSubgraph V₁ + G.inducedSubgraph V₂) +
          G.edgeInducedSubgraph (G.cutSet V₁)) G := by
  let G₁ := G.inducedSubgraph V₁
  let G₂ := G.inducedSubgraph V₂
  let GC := G.edgeInducedSubgraph (G.cutSet V₁)
  constructor
  · ext x
    rw [WeightedGraph.mem_verts_add, WeightedGraph.mem_verts_add,
      WeightedGraph.inducedSubgraph_verts, WeightedGraph.inducedSubgraph_verts,
      edgeInducedSubgraph_cutSet_verts hdisj hunion, Finset.mem_union, ← hunion, Finset.mem_union]
    constructor
    · rintro ((h | h) | (h | h))
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inl (G.boundary_subset V₁ h)
      · exact Or.inr (G.boundary_subset V₂ h)
    · intro h
      exact Or.inl h
  · rw [WeightedGraph.weightEquiv_iff]
    intro e
    rw [WeightedGraph.weight_add, WeightedGraph.weight_add]
    induction e using Sym2.ind with
    | _ a b =>
      by_cases hadj : G.graph.Adj a b
      · have haG : a ∈ V₁ ∨ a ∈ V₂ := Finset.mem_union.mp (hunion.symm ▸ (G.adj_mem_verts hadj).1)
        have hbG : b ∈ V₁ ∨ b ∈ V₂ := Finset.mem_union.mp (hunion.symm ▸ (G.adj_mem_verts hadj).2)
        rcases haG with ha1 | ha2 <;> rcases hbG with hb1 | hb2
        · have h1 : G₁.weight s(a, b) = G.weight s(a, b) :=
            G.inducedSubgraph_weight_of_adj ha1 hb1 hadj
          have h2 : G₂.weight s(a, b) = 0 := G₂.weight_eq_zero_of_not_mem _ (fun h => by
            rw [SimpleGraph.mem_edgeSet, WeightedGraph.inducedSubgraph_adj] at h
            exact Finset.disjoint_left.mp hdisj ha1 h.1)
          have hC : GC.weight s(a, b) = 0 := GC.weight_eq_zero_of_not_mem _ (fun h => by
            rw [SimpleGraph.mem_edgeSet, WeightedGraph.edgeInducedSubgraph_adj,
              WeightedGraph.s_mem_cutSet_iff] at h
            rcases h.1.2 with ⟨_, hb'⟩ | ⟨_, ha'⟩
            · exact hb' hb1
            · exact ha' ha1)
          rw [h1, h2, hC, add_zero, add_zero]
        · have h1 : G₁.weight s(a, b) = 0 := G₁.weight_eq_zero_of_not_mem _ (fun h => by
            rw [SimpleGraph.mem_edgeSet, WeightedGraph.inducedSubgraph_adj] at h
            exact Finset.disjoint_right.mp hdisj hb2 h.2.1)
          have h2 : G₂.weight s(a, b) = 0 := G₂.weight_eq_zero_of_not_mem _ (fun h => by
            rw [SimpleGraph.mem_edgeSet, WeightedGraph.inducedSubgraph_adj] at h
            exact Finset.disjoint_left.mp hdisj ha1 h.1)
          have hmemC : s(a, b) ∈ G.cutSet V₁ :=
            WeightedGraph.s_mem_cutSet_iff.mpr
              ⟨hadj, Or.inl ⟨ha1, Finset.disjoint_right.mp hdisj hb2⟩⟩
          have hC : GC.weight s(a, b) = G.weight s(a, b) :=
            G.edgeInducedSubgraph_weight_of_mem hmemC hadj
          rw [h1, h2, hC, zero_add, zero_add]
        · have h1 : G₁.weight s(a, b) = 0 := G₁.weight_eq_zero_of_not_mem _ (fun h => by
            rw [SimpleGraph.mem_edgeSet, WeightedGraph.inducedSubgraph_adj] at h
            exact Finset.disjoint_right.mp hdisj ha2 h.1)
          have h2 : G₂.weight s(a, b) = 0 := G₂.weight_eq_zero_of_not_mem _ (fun h => by
            rw [SimpleGraph.mem_edgeSet, WeightedGraph.inducedSubgraph_adj] at h
            exact Finset.disjoint_left.mp hdisj hb1 h.2.1)
          have hmemC : s(a, b) ∈ G.cutSet V₁ :=
            WeightedGraph.s_mem_cutSet_iff.mpr
              ⟨hadj, Or.inr ⟨hb1, Finset.disjoint_right.mp hdisj ha2⟩⟩
          have hC : GC.weight s(a, b) = G.weight s(a, b) :=
            G.edgeInducedSubgraph_weight_of_mem hmemC hadj
          rw [h1, h2, hC, zero_add, zero_add]
        · have h1 : G₁.weight s(a, b) = 0 := G₁.weight_eq_zero_of_not_mem _ (fun h => by
            rw [SimpleGraph.mem_edgeSet, WeightedGraph.inducedSubgraph_adj] at h
            exact Finset.disjoint_right.mp hdisj ha2 h.1)
          have h2 : G₂.weight s(a, b) = G.weight s(a, b) :=
            G.inducedSubgraph_weight_of_adj ha2 hb2 hadj
          have hC : GC.weight s(a, b) = 0 := GC.weight_eq_zero_of_not_mem _ (fun h => by
            rw [SimpleGraph.mem_edgeSet, WeightedGraph.edgeInducedSubgraph_adj,
              WeightedGraph.s_mem_cutSet_iff] at h
            rcases h.1.2 with ⟨ha', _⟩ | ⟨hb', _⟩
            · exact Finset.disjoint_right.mp hdisj ha2 ha'
            · exact Finset.disjoint_right.mp hdisj hb2 hb')
          rw [h1, h2, hC, zero_add, add_zero]
      · have h1 : G₁.weight s(a, b) = 0 := G₁.weight_eq_zero_of_not_mem _ (fun h => by
          rw [SimpleGraph.mem_edgeSet, WeightedGraph.inducedSubgraph_adj] at h
          exact hadj h.2.2)
        have h2 : G₂.weight s(a, b) = 0 := G₂.weight_eq_zero_of_not_mem _ (fun h => by
          rw [SimpleGraph.mem_edgeSet, WeightedGraph.inducedSubgraph_adj] at h
          exact hadj h.2.2)
        have hC : GC.weight s(a, b) = 0 := GC.weight_eq_zero_of_not_mem _ (fun h => by
          rw [SimpleGraph.mem_edgeSet, WeightedGraph.edgeInducedSubgraph_adj] at h
          exact hadj h.2)
        rw [h1, h2, hC, G.weight_eq_zero_of_not_mem _ hadj, add_zero, add_zero]

end CutSetSplit

/-! ### Bipartite Complement, Colour Relation Graph, and `ReconstructSCS` (Section 5.2.1) -/

section ReconstructSCS

variable {V : Type*}

/-- **Definition (`definition:bipartite_complement`)**: Given a graph `G` and disjoint vertex sets
`L, R` forming a bipartition, the bipartite complement `Ḡ[L, R]` connects `l ∈ L` and `r ∈ R`
iff `{l, r}` is not an edge of `G`. -/
def bipartiteComplement (G : SimpleGraph V) (L R : Finset V) (hdisj : Disjoint L R) :
    SimpleGraph V where
  Adj x y := ((x ∈ L ∧ y ∈ R) ∨ (x ∈ R ∧ y ∈ L)) ∧ ¬ G.Adj x y
  symm := ⟨fun _ _ ⟨hside, hnot⟩ =>
    ⟨hside.elim (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ => Or.inl ⟨b, a⟩),
      fun h => hnot h.symm⟩⟩
  loopless := ⟨fun x ⟨hside, _⟩ => by
    rcases hside with ⟨hL, hR⟩ | ⟨hR, hL⟩ <;> exact Finset.disjoint_left.mp hdisj hL hR⟩

theorem bipartiteComplement_adj {G : SimpleGraph V} {L R : Finset V} {hdisj : Disjoint L R}
    {x y : V} :
    (bipartiteComplement G L R hdisj).Adj x y ↔
      ((x ∈ L ∧ y ∈ R) ∨ (x ∈ R ∧ y ∈ L)) ∧ ¬ G.Adj x y := by
  rfl

/-- Bipartite complement on a boolean bipartite edge indicator `adj : L × R → Bool`. -/
@[expose] def bipartiteComplementAdj {L R : Type*} (adj : L × R → Bool) : L × R → Bool :=
  fun e => !adj e

@[simp]
theorem bipartiteComplementAdj_apply {L R : Type*} (adj : L × R → Bool) (e : L × R) :
    bipartiteComplementAdj adj e = !adj e := rfl

variable [DecidableEq V] {k : ℕ}

/-- The `2k`-vertex colour relation graph `G_CR` represented as a boolean bipartite adjacency
matrix `Fin k × Fin k → Bool` (Section 5.2.1): `(i, j)` is an edge iff some cut edge
`{v, w} ∈ C` with `v ∈ V₁`, `w ∈ V₂` satisfies `p₁(v) = i` and `p₂(w) = j`. -/
def colorRelationAdj (G : WeightedGraph V) [DecidableRel G.graph.Adj]
    (V₁ V₂ : Finset V) (p₁ : KPartition V₁ k) (p₂ : KPartition V₂ k) :
    Fin k × Fin k → Bool :=
  fun e =>
    decide (∃ (v : V₁) (w : V₂), G.graph.Adj v.1 w.1 ∧ p₁ v = e.1 ∧ p₂ w = e.2)

/-- The bipartite complement `Ḡ_CR` of the colour relation graph: `(i, j)` is an edge iff mapping
right color `j` to left color `i` does not create any monochromatic edge in `C`. -/
def colorRelationComplAdj (G : WeightedGraph V) [DecidableRel G.graph.Adj]
    (V₁ V₂ : Finset V) (p₁ : KPartition V₁ k) (p₂ : KPartition V₂ k) :
    Fin k × Fin k → Bool :=
  bipartiteComplementAdj (colorRelationAdj G V₁ V₂ p₁ p₂)

omit [DecidableEq V] in
theorem colorRelationAdj_eq_true_iff (G : WeightedGraph V) [DecidableRel G.graph.Adj]
    (V₁ V₂ : Finset V) (p₁ : KPartition V₁ k) (p₂ : KPartition V₂ k) (i j : Fin k) :
    colorRelationAdj G V₁ V₂ p₁ p₂ (i, j) = true ↔
      ∃ (v : V₁) (w : V₂), G.graph.Adj v.1 w.1 ∧ p₁ v = i ∧ p₂ w = j := by
  simp [colorRelationAdj]

omit [DecidableEq V] in
theorem colorRelationComplAdj_eq_true_iff (G : WeightedGraph V) [DecidableRel G.graph.Adj]
    (V₁ V₂ : Finset V) (p₁ : KPartition V₁ k) (p₂ : KPartition V₂ k) (i j : Fin k) :
    colorRelationComplAdj G V₁ V₂ p₁ p₂ (i, j) = true ↔
      ∀ (v : V₁) (w : V₂), G.graph.Adj v.1 w.1 → ¬(p₁ v = i ∧ p₂ w = j) := by
  rw [colorRelationComplAdj, bipartiteComplementAdj_apply, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, colorRelationAdj_eq_true_iff]
  constructor
  · intro h v w hadj hpair
    exact h ⟨v, w, hadj, hpair.1, hpair.2⟩
  · rintro h ⟨v, w, hadj, hv, hw⟩
    exact h v w hadj ⟨hv, hw⟩

/-- A `k`-partition `p` of `G` with `p|_{V₁} ≅ p₁` and `p|_{V₂} ≅ p₂` cutting all edges in
`C = δ_G(V₁)` exists iff there is a color permutation `π` on `V₂` making every cut edge
bichromatic. -/
theorem exists_cut_all_iff_exists_perm (G : WeightedGraph V) {V₁ V₂ : Finset V}
    (hdisj : Disjoint V₁ V₂) (hunion : V₁ ∪ V₂ = G.verts)
    (p₁ : KPartition V₁ k) (p₂ : KPartition V₂ k) :
    (∃ p : KPartition G.verts k,
      (p.restrictSub (hunion ▸ Finset.subset_union_left)).Equiv p₁ ∧
      (p.restrictSub (hunion ▸ Finset.subset_union_right)).Equiv p₂ ∧
      G.cutSet V₁ ⊆ G.cutEdges p) ↔
    ∃ π : Equiv.Perm (Fin k),
      ∀ (v : V₁) (w : V₂), G.graph.Adj v.1 w.1 → p₁ v ≠ π (p₂ w) := by
  have hsub₁ : V₁ ⊆ G.verts := hunion ▸ Finset.subset_union_left
  have hsub₂ : V₂ ⊆ G.verts := hunion ▸ Finset.subset_union_right
  constructor
  · rintro ⟨p, heq₁, heq₂, hcut⟩
    rw [KPartition.equiv_iff] at heq₁ heq₂
    rcases heq₁ with ⟨π₁, hπ₁⟩
    rcases heq₂ with ⟨π₂, hπ₂⟩
    refine ⟨π₁ * π₂⁻¹, fun v w hadj => ?_⟩
    have heC : s(v.1, w.1) ∈ G.cutSet V₁ :=
      WeightedGraph.s_mem_cutSet_iff.mpr
        ⟨hadj, Or.inl ⟨v.2, Finset.disjoint_right.mp hdisj w.2⟩⟩
    have hecut := hcut heC
    rw [WeightedGraph.s_mem_cutEdges_iff (u := ⟨v.1, hsub₁ v.2⟩) (v := ⟨w.1, hsub₂ w.2⟩)] at hecut
    have hv1 : π₁ (p ⟨v.1, hsub₁ v.2⟩) = p₁ v := congrFun hπ₁ v
    have hw2 : π₂ (p ⟨w.1, hsub₂ w.2⟩) = p₂ w := congrFun hπ₂ w
    intro hEq
    apply hecut.2
    rw [← hv1] at hEq
    have hinv : π₂⁻¹ (p₂ w) = p ⟨w.1, hsub₂ w.2⟩ := by rw [← hw2]; simp
    simp only [Equiv.Perm.mul_apply, hinv] at hEq
    exact π₁.injective hEq
  · rintro ⟨π, hπ⟩
    let p : KPartition G.verts k := fun x =>
      if hx : x.1 ∈ V₁ then p₁ ⟨x.1, hx⟩
      else π (p₂ ⟨x.1, (Finset.mem_union.mp (hunion.symm ▸ x.2)).resolve_left hx⟩)
    refine ⟨p, ?_, ?_, ?_⟩
    · rw [KPartition.equiv_iff]
      refine ⟨1, ?_⟩
      funext x
      simp [p, x.2]
    · rw [KPartition.equiv_iff]
      refine ⟨π⁻¹, ?_⟩
      funext x
      have hx1 : x.1 ∉ V₁ := Finset.disjoint_right.mp hdisj x.2
      simp [p, hx1]
    · intro e heC
      induction e using Sym2.ind with
      | _ a b =>
        rw [WeightedGraph.s_mem_cutSet_iff] at heC
        have haG : a ∈ G.verts := (G.adj_mem_verts heC.1).1
        have hbG : b ∈ G.verts := (G.adj_mem_verts heC.1).2
        rw [WeightedGraph.s_mem_cutEdges_iff (u := ⟨a, haG⟩) (v := ⟨b, hbG⟩)]
        refine ⟨heC.1, ?_⟩
        rcases heC.2 with ⟨ha1, hb1⟩ | ⟨hb1, ha1⟩
        · have hb2 : b ∈ V₂ := (Finset.mem_union.mp (hunion.symm ▸ hbG)).resolve_left hb1
          simp only [p, ha1, hb1, ↓reduceDIte]
          exact hπ ⟨a, ha1⟩ ⟨b, hb2⟩ heC.1
        · have ha2 : a ∈ V₂ := (Finset.mem_union.mp (hunion.symm ▸ haG)).resolve_left ha1
          simp only [p, ha1, hb1, ↓reduceDIte]
          exact (hπ ⟨b, hb1⟩ ⟨a, ha2⟩ heC.1.symm).symm

omit [DecidableEq V] in
/-- Existence of a cut-all permutation is equivalent to the bipartite complement `Ḡ_CR` admitting
a perfect matching (`Cslib.Circuits.BipartiteMatching.HasPerfectMatching`). -/
theorem exists_perm_cut_all_iff_hasPerfectMatching (G : WeightedGraph V)
    [DecidableRel G.graph.Adj] (V₁ V₂ : Finset V) (p₁ : KPartition V₁ k) (p₂ : KPartition V₂ k) :
    (∃ π : Equiv.Perm (Fin k),
      ∀ (v : V₁) (w : V₂), G.graph.Adj v.1 w.1 → p₁ v ≠ π (p₂ w)) ↔
    Cslib.Circuits.BipartiteMatching.HasPerfectMatching (colorRelationComplAdj G V₁ V₂ p₁ p₂) := by
  constructor
  · rintro ⟨π, hπ⟩
    refine ⟨π⁻¹, fun i => ?_⟩
    rw [colorRelationComplAdj_eq_true_iff]
    rintro v w hadj ⟨hv, hw⟩
    apply hπ v w hadj
    rw [hv, hw]
    simp
  · rintro ⟨σ, hσ⟩
    refine ⟨σ⁻¹, fun v w hadj hEq => ?_⟩
    have hok := (colorRelationComplAdj_eq_true_iff G V₁ V₂ p₁ p₂ (p₁ v) (σ (p₁ v))).mp (hσ (p₁ v))
    apply hok v w hadj
    refine ⟨rfl, ?_⟩
    rw [hEq]
    simp

/-- Combining the previous two equivalences: a valid cut-all reconstruction exists iff `Ḡ_CR`
has a perfect matching. -/
theorem exists_cut_all_iff_hasPerfectMatching (G : WeightedGraph V) [DecidableRel G.graph.Adj]
    {V₁ V₂ : Finset V} (hdisj : Disjoint V₁ V₂) (hunion : V₁ ∪ V₂ = G.verts)
    (p₁ : KPartition V₁ k) (p₂ : KPartition V₂ k) :
    (∃ p : KPartition G.verts k,
      (p.restrictSub (hunion ▸ Finset.subset_union_left)).Equiv p₁ ∧
      (p.restrictSub (hunion ▸ Finset.subset_union_right)).Equiv p₂ ∧
      G.cutSet V₁ ⊆ G.cutEdges p) ↔
    Cslib.Circuits.BipartiteMatching.HasPerfectMatching (colorRelationComplAdj G V₁ V₂ p₁ p₂) :=
  (exists_cut_all_iff_exists_perm G hdisj hunion p₁ p₂).trans
    (exists_perm_cut_all_iff_hasPerfectMatching G V₁ V₂ p₁ p₂)

/-- Computable extraction of the color permutation `π : Equiv.Perm (Fin k)` from a cardinality-`k`
matching `M` in `Fin k × Fin k` (sending each right color `j` to its matched left color `i`). -/
def permOfPerfectMatching {adj : Fin k × Fin k → Bool} {M : Finset (Fin k × Fin k)}
    (hM : Cslib.Algorithms.Lean.MaxFlow.IsMatching adj M) (hcard : M.card = k) :
    Equiv.Perm (Fin k) :=
  let toFun : Fin k → Fin k := fun j =>
    ((List.finRange k).find? (fun i => decide ((i, j) ∈ M))).getD j
  let invFun : Fin k → Fin k := fun i =>
    ((List.finRange k).find? (fun j => decide ((i, j) ∈ M))).getD i
  have hto_mem : ∀ j : Fin k, (toFun j, j) ∈ M := by
    intro j
    have hinj₂ : Set.InjOn Prod.snd (M : Set (Fin k × Fin k)) := by
      rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ (hj : j₁ = j₂)
      subst hj
      have hi := hM.2.2 i₁ i₂ j₁ h₁ h₂
      subst hi
      rfl
    have hsurj₂ : M.image Prod.snd = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_image_of_injOn hinj₂, hcard, Fintype.card_fin]
    have hj_mem : j ∈ M.image Prod.snd := hsurj₂.symm ▸ Finset.mem_univ j
    obtain ⟨e, heM, he2⟩ := Finset.mem_image.mp hj_mem
    have hsome : ((List.finRange k).find? (fun i => decide ((i, j) ∈ M))).isSome := by
      rw [List.find?_isSome]
      exact ⟨e.1, List.mem_finRange e.1, by simp [← he2, heM]⟩
    obtain ⟨i', hi'⟩ := Option.isSome_iff_exists.mp hsome
    have hi'M : (i', j) ∈ M := by simpa using List.find?_some hi'
    have hfj : toFun j = i' := by simp [toFun, hi']
    rwa [hfj]
  have hinv_mem : ∀ i : Fin k, (i, invFun i) ∈ M := by
    intro i
    have hinj₁ : Set.InjOn Prod.fst (M : Set (Fin k × Fin k)) := by
      rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ (hi : i₁ = i₂)
      subst hi
      have hj := hM.2.1 i₁ j₁ j₂ h₁ h₂
      subst hj
      rfl
    have hsurj₁ : M.image Prod.fst = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_image_of_injOn hinj₁, hcard, Fintype.card_fin]
    have hi_mem : i ∈ M.image Prod.fst := hsurj₁.symm ▸ Finset.mem_univ i
    obtain ⟨e, heM, he1⟩ := Finset.mem_image.mp hi_mem
    have hsome : ((List.finRange k).find? (fun j => decide ((i, j) ∈ M))).isSome := by
      rw [List.find?_isSome]
      exact ⟨e.2, List.mem_finRange e.2, by simp [← he1, heM]⟩
    obtain ⟨j', hj'⟩ := Option.isSome_iff_exists.mp hsome
    have hj'M : (i, j') ∈ M := by simpa using List.find?_some hj'
    have hgi : invFun i = j' := by simp [invFun, hj']
    rwa [hgi]
  { toFun := toFun
    invFun := invFun
    left_inv := fun j => hM.2.1 (toFun j) (invFun (toFun j)) j (hinv_mem (toFun j)) (hto_mem j)
    right_inv := fun i => hM.2.2 (toFun (invFun i)) i (invFun i) (hto_mem (invFun i)) (hinv_mem i) }

theorem permOfPerfectMatching_mem {adj : Fin k × Fin k → Bool} {M : Finset (Fin k × Fin k)}
    (hM : Cslib.Algorithms.Lean.MaxFlow.IsMatching adj M) (hcard : M.card = k) (j : Fin k) :
    (permOfPerfectMatching hM hcard j, j) ∈ M := by
  have hinj₂ : Set.InjOn Prod.snd (M : Set (Fin k × Fin k)) := by
    rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ (hj : j₁ = j₂)
    subst hj
    have hi := hM.2.2 i₁ i₂ j₁ h₁ h₂
    subst hi
    rfl
  have hsurj₂ : M.image Prod.snd = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_image_of_injOn hinj₂, hcard, Fintype.card_fin]
  have hj_mem : j ∈ M.image Prod.snd := hsurj₂.symm ▸ Finset.mem_univ j
  obtain ⟨e, heM, he2⟩ := Finset.mem_image.mp hj_mem
  have hsome : ((List.finRange k).find? (fun i => decide ((i, j) ∈ M))).isSome := by
    rw [List.find?_isSome]
    exact ⟨e.1, List.mem_finRange e.1, by simp [← he2, heM]⟩
  obtain ⟨i', hi'⟩ := Option.isSome_iff_exists.mp hsome
  have hi'M : (i', j) ∈ M := by simpa using List.find?_some hi'
  have hval : permOfPerfectMatching hM hcard j = i' := by
    simp [permOfPerfectMatching, hi']
  rwa [hval]

/-- **Algorithm `ReconstructSCS`** (Section 5.2.1): computes a maximum matching of the `2k`-vertex
bipartite complement `Ḡ_CR` via `Cslib.Algorithms.Lean.MaxFlow.hopcroftKarpDense`. If the matching
has cardinality `k`, it permutes `p₂` on `V₂` accordingly and returns `some p`; otherwise it
returns `none` (error). -/
def reconstructSCS (G : WeightedGraph V) [DecidableRel G.graph.Adj]
    (V₁ V₂ : Finset V) (hunion : V₁ ∪ V₂ = G.verts)
    (p₁ : KPartition V₁ k) (p₂ : KPartition V₂ k) :
    Option (KPartition G.verts k) :=
  let adj := colorRelationComplAdj G V₁ V₂ p₁ p₂
  let res := Cslib.Algorithms.Lean.MaxFlow.hopcroftKarpDense adj
  if hcard : res.matching.card = k then
    let π :=
      permOfPerfectMatching (Cslib.Algorithms.Lean.MaxFlow.hopcroftKarpDense_correct adj).1.1 hcard
    some fun x =>
      if hx : x.1 ∈ V₁ then p₁ ⟨x.1, hx⟩
      else π (p₂ ⟨x.1, (Finset.mem_union.mp (hunion.symm ▸ x.2)).resolve_left hx⟩)
  else
    none

/-- **Theorem (`theorem:two_layer_reconstructor`, existence/completeness part)**: `reconstructSCS`
returns `some p` iff there exists a `k`-partition `p` of `G` with `p|_{V₁} ≅ p₁`, `p|_{V₂} ≅ p₂`,
cutting every edge in `C = δ_G(V₁)`. -/
theorem reconstructSCS_isSome_iff (G : WeightedGraph V) [DecidableRel G.graph.Adj]
    {V₁ V₂ : Finset V} (hdisj : Disjoint V₁ V₂) (hunion : V₁ ∪ V₂ = G.verts)
    (p₁ : KPartition V₁ k) (p₂ : KPartition V₂ k) :
    (reconstructSCS G V₁ V₂ hunion p₁ p₂).isSome ↔
      ∃ p : KPartition G.verts k,
        (p.restrictSub (hunion ▸ Finset.subset_union_left)).Equiv p₁ ∧
        (p.restrictSub (hunion ▸ Finset.subset_union_right)).Equiv p₂ ∧
        G.cutSet V₁ ⊆ G.cutEdges p := by
  rw [exists_cut_all_iff_hasPerfectMatching G hdisj hunion p₁ p₂]
  let adj := colorRelationComplAdj G V₁ V₂ p₁ p₂
  let res := Cslib.Algorithms.Lean.MaxFlow.hopcroftKarpDense adj
  have hcorr := Cslib.Algorithms.Lean.MaxFlow.hopcroftKarpDense_correct adj
  have hpm_iff := Cslib.Algorithms.Lean.MaxFlow.hasPerfectMatching_iff_exists_matching_card adj
  rw [hpm_iff, Fintype.card_fin]
  unfold reconstructSCS
  dsimp only
  split_ifs with hcard
  · simp only [Option.isSome_some, true_iff]
    exact ⟨res.matching, hcorr.1.1, hcard⟩
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro M hM hMcard
    have hle : M.card ≤ res.matching.card := hcorr.1.2 M hM
    have hupper : res.matching.card ≤ k := by
      simpa using hcorr.1.1.card_le_card_left
    change res.matching.card ≠ k at hcard
    omega

/-- **Theorem (`theorem:two_layer_reconstructor`, soundness part)**: whenever `reconstructSCS`
returns `some p`, the partition `p` satisfies `p|_{V₁} ≅ p₁`, `p|_{V₂} ≅ p₂`, and cuts every edge
in `C = δ_G(V₁)`. -/
theorem reconstructSCS_spec (G : WeightedGraph V) [DecidableRel G.graph.Adj]
    {V₁ V₂ : Finset V} (hdisj : Disjoint V₁ V₂) (hunion : V₁ ∪ V₂ = G.verts)
    (p₁ : KPartition V₁ k) (p₂ : KPartition V₂ k) {p : KPartition G.verts k}
    (hres : reconstructSCS G V₁ V₂ hunion p₁ p₂ = some p) :
    (p.restrictSub (hunion ▸ Finset.subset_union_left)).Equiv p₁ ∧
      (p.restrictSub (hunion ▸ Finset.subset_union_right)).Equiv p₂ ∧
      G.cutSet V₁ ⊆ G.cutEdges p := by
  let adj := colorRelationComplAdj G V₁ V₂ p₁ p₂
  let res := Cslib.Algorithms.Lean.MaxFlow.hopcroftKarpDense adj
  have hcorr := Cslib.Algorithms.Lean.MaxFlow.hopcroftKarpDense_correct adj
  unfold reconstructSCS at hres
  dsimp only at hres
  split_ifs at hres with hcard
  · injection hres with hp
    subst hp
    let π := permOfPerfectMatching hcorr.1.1 hcard
    have hπ_cut : ∀ (v : V₁) (w : V₂), G.graph.Adj v.1 w.1 → p₁ v ≠ π (p₂ w) := by
      intro v w hadj hEq
      have hmem := permOfPerfectMatching_mem hcorr.1.1 hcard (p₂ w)
      have hedge : adj (π (p₂ w), p₂ w) = true := hcorr.1.1.1 _ hmem
      have hnot := (colorRelationComplAdj_eq_true_iff G V₁ V₂ p₁ p₂ (π (p₂ w)) (p₂ w)).mp hedge
      exact hnot v w hadj ⟨hEq, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [KPartition.equiv_iff]
      refine ⟨1, ?_⟩
      funext x
      simp [x.2]
    · rw [KPartition.equiv_iff]
      refine ⟨π⁻¹, ?_⟩
      funext x
      have hx1 : x.1 ∉ V₁ := Finset.disjoint_right.mp hdisj x.2
      simp [hx1, π]
    · intro e heC
      induction e using Sym2.ind with
      | _ a b =>
        rw [WeightedGraph.s_mem_cutSet_iff] at heC
        have haG : a ∈ G.verts := (G.adj_mem_verts heC.1).1
        have hbG : b ∈ G.verts := (G.adj_mem_verts heC.1).2
        rw [WeightedGraph.s_mem_cutEdges_iff (u := ⟨a, haG⟩) (v := ⟨b, hbG⟩)]
        refine ⟨heC.1, ?_⟩
        rcases heC.2 with ⟨ha1, hb1⟩ | ⟨hb1, ha1⟩
        · have hb2 : b ∈ V₂ := (Finset.mem_union.mp (hunion.symm ▸ hbG)).resolve_left hb1
          simp only [ha1, hb1, ↓reduceDIte]
          exact hπ_cut ⟨a, ha1⟩ ⟨b, hb2⟩ heC.1
        · have ha2 : a ∈ V₂ := (Finset.mem_union.mp (hunion.symm ▸ haG)).resolve_left ha1
          simp only [ha1, hb1, ↓reduceDIte]
          exact (hπ_cut ⟨b, hb1⟩ ⟨a, ha2⟩ heC.1.symm).symm

/-- **Corollary (`corollary:two_layer_reconstructor`)**: Let `C = δ_G(V₁)` be a positive
(nonnegative-weight) cut set partitioning `G` into `G₁ = G[V₁]` and `G₂ = G[V₂]` with optimal
solutions `p₁` and `p₂`, respectively. If `reconstructSCS` returns `some p`, then `p` is optimal
for `G`. -/
theorem reconstructSCS_isOptimalKCut (G : WeightedGraph V) [DecidableRel G.graph.Adj]
    {V₁ V₂ : Finset V} (hdisj : Disjoint V₁ V₂) (hunion : V₁ ∪ V₂ = G.verts)
    (hpos : ∀ e ∈ G.cutSet V₁, 0 ≤ G.weight e)
    (p₁ : KPartition (G.inducedSubgraph V₁).verts k)
    (p₂ : KPartition (G.inducedSubgraph V₂).verts k)
    (h₁ : (G.inducedSubgraph V₁).IsOptimalKCut p₁)
    (h₂ : (G.inducedSubgraph V₂).IsOptimalKCut p₂)
    {p : KPartition G.verts k}
    (hres : reconstructSCS G V₁ V₂ hunion
      (p₁.restrictSub (le_of_eq (G.inducedSubgraph_verts V₁).symm))
      (p₂.restrictSub (le_of_eq (G.inducedSubgraph_verts V₂).symm)) = some p) :
    G.IsOptimalKCut p := by
  let p₁' := p₁.restrictSub (le_of_eq (G.inducedSubgraph_verts V₁).symm)
  let p₂' := p₂.restrictSub (le_of_eq (G.inducedSubgraph_verts V₂).symm)
  obtain ⟨heq₁, heq₂, hcutC⟩ := reconstructSCS_spec G hdisj hunion p₁' p₂' hres
  let G₁ := G.inducedSubgraph V₁
  let G₂ := G.inducedSubgraph V₂
  let GC := G.edgeInducedSubgraph (G.cutSet V₁)
  obtain ⟨hverts_sum, hweq⟩ := graph_eq_sum_cutSet hdisj hunion
  let pSum : KPartition ((G₁ + G₂) + GC).verts k := p.restrictSub (le_of_eq hverts_sum)
  have hopt_G₁ : G₁.IsOptimalKCut
      ((pSum.restrictSub (WeightedGraph.verts_subset_add_left (G₁ + G₂) GC)).restrictSub
        (WeightedGraph.verts_subset_add_left G₁ G₂)) := by
    have heq : ((pSum.restrictSub (WeightedGraph.verts_subset_add_left (G₁ + G₂) GC)).restrictSub
        (WeightedGraph.verts_subset_add_left G₁ G₂)).Equiv p₁ := by
      rw [KPartition.equiv_iff] at heq₁ ⊢
      rcases heq₁ with ⟨π, hπ⟩
      refine ⟨π, ?_⟩
      funext x
      have hx := congrFun hπ ⟨x.1, le_of_eq (G.inducedSubgraph_verts V₁) x.2⟩
      exact hx
    exact (G₁.isOptimalKCut_iff_of_equiv heq.symm).mp h₁
  have hopt_G₂ : G₂.IsOptimalKCut
      ((pSum.restrictSub (WeightedGraph.verts_subset_add_left (G₁ + G₂) GC)).restrictSub
        (WeightedGraph.verts_subset_add_right G₁ G₂)) := by
    have heq : ((pSum.restrictSub (WeightedGraph.verts_subset_add_left (G₁ + G₂) GC)).restrictSub
        (WeightedGraph.verts_subset_add_right G₁ G₂)).Equiv p₂ := by
      rw [KPartition.equiv_iff] at heq₂ ⊢
      rcases heq₂ with ⟨π, hπ⟩
      refine ⟨π, ?_⟩
      funext x
      have hx := congrFun hπ ⟨x.1, le_of_eq (G.inducedSubgraph_verts V₂) x.2⟩
      exact hx
    exact (G₂.isOptimalKCut_iff_of_equiv heq.symm).mp h₂
  have hopt_G12 : (G₁ + G₂).IsOptimalKCut
      (pSum.restrictSub (WeightedGraph.verts_subset_add_left (G₁ + G₂) GC)) :=
    graph_sum_optimality _ hopt_G₁ hopt_G₂
  have hopt_GC : GC.IsOptimalKCut
      (pSum.restrictSub (WeightedGraph.verts_subset_add_right (G₁ + G₂) GC)) := by
    have hCsub : G.cutSet V₁ ⊆ G.edgeFinset := fun e he =>
      WeightedGraph.mem_edgeFinset.mpr (WeightedGraph.mem_cutSet_iff.mp he).1
    have hGCedges : GC.edgeFinset = G.cutSet V₁ := G.edgeInducedSubgraph_edgeFinset hCsub
    apply GC.isOptimalKCut_of_cutEdges_eq_edgeFinset
    · intro e he
      rw [hGCedges] at he
      rw [G.edgeInducedSubgraph_weight_of_mem he (WeightedGraph.mem_cutSet_iff.mp he).1]
      exact hpos e he
    · apply Finset.Subset.antisymm (GC.cutEdges_subset_edgeFinset _)
      intro e he
      rw [hGCedges] at he
      have hecut := hcutC he
      rw [WeightedGraph.mem_cutEdges, WeightedGraph.isCutEdge_iff] at hecut ⊢
      rcases hecut with ⟨a, b, rfl, hadj, hne⟩
      have hadjC : GC.graph.Adj a.1 b.1 :=
        WeightedGraph.edgeInducedSubgraph_adj.mpr ⟨he, hadj⟩
      have hm := GC.adj_mem_verts hadjC
      exact ⟨⟨a.1, hm.1⟩, ⟨b.1, hm.2⟩, rfl, hadjC, hne⟩
  have hoptSum : ((G₁ + G₂) + GC).IsOptimalKCut pSum :=
    graph_sum_optimality pSum hopt_G12 hopt_GC
  rw [WeightedGraph.isOptimalKCut_iff]
  intro q
  let qSum : KPartition ((G₁ + G₂) + GC).verts k := q.restrictSub (le_of_eq hverts_sum)
  have hq_eq : G.cutWeight q = ((G₁ + G₂) + GC).cutWeight qSum := by
    have h := WeightedGraph.cutWeight_eq_of_weightEquiv hverts_sum hweq qSum
    have hq_id : qSum.restrictSub (le_of_eq hverts_sum.symm) = q := by funext x; rfl
    rw [hq_id] at h
    exact h.symm
  have hp_eq : G.cutWeight p = ((G₁ + G₂) + GC).cutWeight pSum := by
    have h := WeightedGraph.cutWeight_eq_of_weightEquiv hverts_sum hweq pSum
    have hp_id : pSum.restrictSub (le_of_eq hverts_sum.symm) = p := by funext x; rfl
    rw [hp_id] at h
    exact h.symm
  rw [hq_eq, hp_eq]
  exact (WeightedGraph.isOptimalKCut_iff _ _).mp hoptSum qSum

/-! ### Verified `O(k^{2.5})` Word-RAM Matching Core & Runtime Bound (Section 5.2.1) -/

/-- The Word-RAM dense bipartite matching instance corresponding to `Ḡ_CR`. -/
def colorRelationDenseInstance (G : WeightedGraph V) [DecidableRel G.graph.Adj]
    (V₁ V₂ : Finset V) (p₁ : KPartition V₁ k) (p₂ : KPartition V₂ k) :
    Cslib.Algorithms.WordRAM.HopcroftKarp.DenseInstance where
  m := k
  r := k
  graph := colorRelationComplAdj G V₁ V₂ p₁ p₂

omit [DecidableEq V] in
theorem colorRelationDenseInstance_wordBound (G : WeightedGraph V) [DecidableRel G.graph.Adj]
    (V₁ V₂ : Finset V) (p₁ : KPartition V₁ k) (p₂ : KPartition V₂ k) :
    (colorRelationDenseInstance G V₁ V₂ p₁ p₂).wordBound = 2 * k * k + 14 * k + 14 := by
  unfold Cslib.Algorithms.WordRAM.HopcroftKarp.DenseInstance.wordBound colorRelationDenseInstance
  dsimp only
  omega

omit [DecidableEq V] in
/-- The number of Hopcroft–Karp phases executed on `Ḡ_CR` is at most `2 √k`. -/
theorem reconstructSCS_hopcroftKarp_phases_le (G : WeightedGraph V) [DecidableRel G.graph.Adj]
    (V₁ V₂ : Finset V) (p₁ : KPartition V₁ k) (p₂ : KPartition V₂ k) :
    (Cslib.Algorithms.Lean.MaxFlow.hopcroftKarpDense
      (colorRelationComplAdj G V₁ V₂ p₁ p₂)).phases ≤ 2 * Nat.sqrt k := by
  let adj := colorRelationComplAdj G V₁ V₂ p₁ p₂
  have hcorr := Cslib.Algorithms.Lean.MaxFlow.hopcroftKarpDense_correct adj
  have hle_k : (Cslib.Algorithms.Lean.MaxFlow.hopcroftKarpDense adj).matching.card ≤ k := by
    simpa using hcorr.1.1.card_le_card_left
  exact hcorr.2.2.2.trans (Nat.mul_le_mul_left 2 (Nat.sqrt_le_sqrt hle_k))

omit [DecidableEq V] in
/-- **Theorem (`theorem:two_layer_reconstructor`, Word-RAM `O(k^{2.5})` matching runtime)**:
`Cslib.Algorithms.WordRAM.HopcroftKarp.denseMatchingProgram` computes the exact maximum matching
of `Ḡ_CR` on the Word-RAM in at most `denseTime k k k ≤ 950 * (k ^ 2 * Nat.sqrt k + 1)` steps,
so the full `ReconstructSCS` pipeline (linear graph-building `O(|C|)`, `O(k^{2.5})` matching,
and linear relabeling `O(n)`) runs in `O(n + |C| + k^{2.5})` time. -/
theorem reconstructSCS_wordRAM_matching_exec (G : WeightedGraph V) [DecidableRel G.graph.Adj]
    (V₁ V₂ : Finset V) (p₁ : KPartition V₁ k) (p₂ : KPartition V₂ k)
    {w : ℕ} (hw : Cslib.WordRAM.Fits w
      (colorRelationDenseInstance G V₁ V₂ p₁ p₂).wordBound) :
    let inst := colorRelationDenseInstance G V₁ V₂ p₁ p₂
    ∃ steps : ℕ,
      Cslib.WordRAM.ExecutesList w
        Cslib.Algorithms.WordRAM.HopcroftKarp.denseMatchingProgram
        (.init inst.encode) inst.matchingWords steps ∧
      steps ≤ Cslib.Algorithms.WordRAM.HopcroftKarp.denseTime k k k ∧
      G.verts.card + (G.cutSet V₁).card + steps ≤
        950 * (G.verts.card + (G.cutSet V₁).card + k ^ 2 * Nat.sqrt k + 1) := by
  intro inst
  obtain ⟨steps, hexec, hsteps⟩ :=
    Cslib.Algorithms.WordRAM.HopcroftKarp.executesList_denseMatching inst hw
  have hcard_le : inst.maxMatchingCard ≤ k := by
    have hcorr := Cslib.Algorithms.Lean.MaxFlow.hopcroftKarpDense_correct inst.graph
    have hle := hcorr.1.1.card_le_card_left
    simpa [inst, colorRelationDenseInstance,
      Cslib.Algorithms.WordRAM.HopcroftKarp.DenseInstance.maxMatchingCard] using hle
  have hdt_mono : Cslib.Algorithms.WordRAM.HopcroftKarp.denseTime k k inst.maxMatchingCard ≤
      Cslib.Algorithms.WordRAM.HopcroftKarp.denseTime k k k := by
    unfold Cslib.Algorithms.WordRAM.HopcroftKarp.denseTime
    have hsq : Nat.sqrt inst.maxMatchingCard ≤ Nat.sqrt k := Nat.sqrt_le_sqrt hcard_le
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _) _) _) _
  have hsteps_k : steps ≤ Cslib.Algorithms.WordRAM.HopcroftKarp.denseTime k k k :=
    hsteps.trans hdt_mono
  refine ⟨steps, hexec, hsteps_k, ?_⟩
  have hdt_bound : Cslib.Algorithms.WordRAM.HopcroftKarp.denseTime k k k ≤
      950 * (k ^ 2 * Nat.sqrt k + 1) := by
    unfold Cslib.Algorithms.WordRAM.HopcroftKarp.denseTime
    by_cases hk0 : k = 0
    · simp [hk0]
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      have hsq1 : 1 ≤ Nat.sqrt k := Nat.sqrt_pos.mpr hkpos
      have hk1 : k ≤ k ^ 2 := by nlinarith
      have hsq_le : Nat.sqrt k ≤ k := Nat.sqrt_le_self k
      have hk2_le : k ^ 2 ≤ k ^ 2 * Nat.sqrt k := Nat.le_mul_of_pos_right _ hsq1
      have hk_sq_le : k * Nat.sqrt k ≤ k ^ 2 * Nat.sqrt k := by nlinarith
      nlinarith
  omega

end ReconstructSCS

end Papers.arxiv_2607_03281
