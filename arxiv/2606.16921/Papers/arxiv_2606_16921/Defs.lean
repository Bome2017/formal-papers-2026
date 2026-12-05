module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eli Berger, Ron Holzman, "A sharp bound on the integrality gap in the 3-set cover problem",
arXiv:2606.16921 (v1), https://arxiv.org/abs/2606.16921. Original paper copyright (c) 2026
Eli Berger, Ron Holzman, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Hypergraph.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Core Definitions, Fractional Covers, Subtype Restrictions, Matchings, and Stability

This module defines the hypergraph covering, fractional covering, shadow-graph, subtype trace
restriction, `G!H`-coverability, fractional matching, and preference-system stability notions used
in the formalization of Eli Berger and Ron Holzman's *A sharp bound on the integrality gap in the
$3$-set cover problem* (`arXiv:2606.16921v1`).

## Main declarations

- **Standing hypergraph predicates & finite carriers**:
  `Papers.arxiv_2606_16921.Hypergraph.IsEdgeCovering`,
  `Papers.arxiv_2606_16921.Hypergraph.HasMaxRankLe`,
  `Papers.arxiv_2606_16921.Hypergraph.IsRegularOfDegree`,
  `Papers.arxiv_2606_16921.Hypergraph.IsRegular`,
  `Papers.arxiv_2606_16921.Hypergraph.IsSpanning`,
  `Papers.arxiv_2606_16921.Hypergraph.edgeFinset`,
  `Papers.arxiv_2606_16921.Hypergraph.vertexFinset`.
- **Edge covers & `ρ(H)`**: `Papers.arxiv_2606_16921.Hypergraph.IsEdgeCover`,
  `Papers.arxiv_2606_16921.Hypergraph.edgeCoverNum`,
  `Papers.arxiv_2606_16921.Hypergraph.edgeCoverNum_le_of_isEdgeCover`,
  `Papers.arxiv_2606_16921.Hypergraph.exists_isEdgeCover_card_eq_edgeCoverNum`,
  `Papers.arxiv_2606_16921.Hypergraph.edgeCoverNum_pos`,
  `Papers.arxiv_2606_16921.Hypergraph.edgeCoverNum_le_of_contained`.
- **Fractional edge covers, exact covers & `ρ*(H)`**:
  `Papers.arxiv_2606_16921.Hypergraph.fracWeight`,
  `Papers.arxiv_2606_16921.Hypergraph.vertexCoverWeight`,
  `Papers.arxiv_2606_16921.Hypergraph.IsFracEdgeCover`,
  `Papers.arxiv_2606_16921.Hypergraph.IsExactFracEdgeCover`,
  `Papers.arxiv_2606_16921.Hypergraph.fracEdgeCoverNum`,
  `Papers.arxiv_2606_16921.Hypergraph.fracEdgeCoverNum_le_edgeCoverNum`,
  `Papers.arxiv_2606_16921.Hypergraph.exists_isFracEdgeCover_fracWeight_eq_fracEdgeCoverNum`,
  `Papers.arxiv_2606_16921.Hypergraph.card_div_le_fracWeight`,
  `Papers.arxiv_2606_16921.Hypergraph.fracEdgeCoverNum_pos`,
  `Papers.arxiv_2606_16921.Hypergraph.IsUniform.card_div_three_le_fracWeight`,
  `Papers.arxiv_2606_16921.Hypergraph.IsUniform.fracWeight_eq_card_div_three_iff`,
  `Papers.arxiv_2606_16921.Hypergraph.IsUniform.fracEdgeCoverNum_eq_card_div_three_of_exact`,
  `Papers.arxiv_2606_16921.Hypergraph.IsRegularOfDegree.isExactFracEdgeCover_const`.
- **Shadow graph & fractional excesses**: `Papers.arxiv_2606_16921.Hypergraph.edgesOfCard`,
  `Papers.arxiv_2606_16921.Hypergraph.shadowGraph`,
  `Papers.arxiv_2606_16921.Hypergraph.threeShadow`,
  `Papers.arxiv_2606_16921.Hypergraph.lowWeight`,
  `Papers.arxiv_2606_16921.Hypergraph.extraCoverAt`,
  `Papers.arxiv_2606_16921.Hypergraph.extraCover`,
  `Papers.arxiv_2606_16921.Hypergraph.lowWeightAt`.
- **Subtype trace hypergraphs & restricted fractional weights**:
  `Papers.arxiv_2606_16921.Hypergraph.traceSubtype`,
  `Papers.arxiv_2606_16921.Hypergraph.shadowGraph_induce_le_traceSubtype_shadowGraph`,
  `Papers.arxiv_2606_16921.Hypergraph.IsUniform.traceSubtype_shadowGraph_eq_shadowGraph_induce`,
  `Papers.arxiv_2606_16921.Hypergraph.exists_finset_subset_edgeSet_cover_of_traceSubtype`,
  `Papers.arxiv_2606_16921.Hypergraph.traceWeight`,
  `Papers.arxiv_2606_16921.Hypergraph.traceWeight_vertexCoverWeight_eq`,
  `Papers.arxiv_2606_16921.Hypergraph.traceWeight_extraCoverAt_eq`,
  `Papers.arxiv_2606_16921.Hypergraph.IsFracEdgeCover.traceWeight`,
  `Papers.arxiv_2606_16921.Hypergraph.IsExactFracEdgeCover.traceWeight`,
  `Papers.arxiv_2606_16921.Hypergraph.traceWeight_extraCover_eq`,
  `Papers.arxiv_2606_16921.Hypergraph.IsUniform.traceWeight_lowWeight_eq`,
  `Papers.arxiv_2606_16921.Hypergraph.traceWeight_lowWeight_eq`.
- **`G!H` covers**: `Papers.arxiv_2606_16921.SimpleGraph.IsGHCover`,
  `Papers.arxiv_2606_16921.SimpleGraph.IsGHCoverable`,
  `Papers.arxiv_2606_16921.SimpleGraph.IsGHCover.card_eq`.
- **Fractional matchings & preference stability**:
  `Papers.arxiv_2606_16921.Hypergraph.IsFracMatching`,
  `Papers.arxiv_2606_16921.Hypergraph.saturatedVerts`,
  `Papers.arxiv_2606_16921.Hypergraph.EdgeSetDominatesAt`,
  `Papers.arxiv_2606_16921.Hypergraph.IsStableEdgeSet`,
  `Papers.arxiv_2606_16921.Hypergraph.FracMatchingDominatesAt`,
  `Papers.arxiv_2606_16921.Hypergraph.IsStableFracMatching`,
  `Papers.arxiv_2606_16921.Hypergraph.FracMatchingDominatesAt.mem_saturatedVerts`,
  `Papers.arxiv_2606_16921.Hypergraph.FracMatchingDominatesAt.le_of_pos`.

## Source correspondence

`3_cover.tex` (`arXiv:2606.16921v1`):
- Section 1 (`ρ(H)`, `ρ*(H)`, exact covers, regular hypergraphs):
  `Papers.arxiv_2606_16921.Hypergraph.IsEdgeCover`,
  `Papers.arxiv_2606_16921.Hypergraph.edgeCoverNum`,
  `Papers.arxiv_2606_16921.Hypergraph.IsFracEdgeCover`,
  `Papers.arxiv_2606_16921.Hypergraph.IsExactFracEdgeCover`,
  `Papers.arxiv_2606_16921.Hypergraph.fracEdgeCoverNum`,
  `Papers.arxiv_2606_16921.Hypergraph.IsUniform.fracEdgeCoverNum_eq_card_div_three_of_exact`,
  `Papers.arxiv_2606_16921.Hypergraph.IsRegularOfDegree.isExactFracEdgeCover_const`.
- Section 3 (`E_i`, `∂E_3`, `G_H`, `|f|_-`, `|f|_{v+}`, `|f|_+`, `|f|_{v-}`, `G!H` covers):
  `Papers.arxiv_2606_16921.Hypergraph.edgesOfCard`,
  `Papers.arxiv_2606_16921.Hypergraph.threeShadow`,
  `Papers.arxiv_2606_16921.Hypergraph.shadowGraph`,
  `Papers.arxiv_2606_16921.Hypergraph.lowWeight`,
  `Papers.arxiv_2606_16921.Hypergraph.extraCoverAt`,
  `Papers.arxiv_2606_16921.Hypergraph.extraCover`,
  `Papers.arxiv_2606_16921.Hypergraph.lowWeightAt`,
  `Papers.arxiv_2606_16921.SimpleGraph.IsGHCover`,
  `Papers.arxiv_2606_16921.SimpleGraph.IsGHCoverable`.
- `\label{eq:rest}`, `\label{eq:twosums}`:
  `Papers.arxiv_2606_16921.Hypergraph.traceSubtype`,
  `Papers.arxiv_2606_16921.Hypergraph.traceWeight`,
  `Papers.arxiv_2606_16921.Hypergraph.IsUniform.traceWeight_lowWeight_eq`,
  `Papers.arxiv_2606_16921.Hypergraph.traceWeight_lowWeight_eq`.
- Section 4 (fractional matchings, preferences, stability):
  `Papers.arxiv_2606_16921.Hypergraph.IsFracMatching`,
  `Papers.arxiv_2606_16921.Hypergraph.saturatedVerts`,
  `Papers.arxiv_2606_16921.Hypergraph.EdgeSetDominatesAt`,
  `Papers.arxiv_2606_16921.Hypergraph.IsStableEdgeSet`,
  `Papers.arxiv_2606_16921.Hypergraph.FracMatchingDominatesAt`,
  `Papers.arxiv_2606_16921.Hypergraph.IsStableFracMatching`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_16921

open scoped Finset _root_.Hypergraph

namespace Hypergraph

/-! ### Section 1: Standing Hypergraph Conditions and Finite Carriers -/

section StandingConditions

variable {V : Type*}

/-- A hypergraph `H` is *edge-covering* if every vertex `v ∈ V(H)` belongs to at least one
hyperedge `e ∈ E(H)` (equivalently, `⋃₀ E(H) = V(H)`). -/
def IsEdgeCovering (H : Hypergraph V) : Prop := ∀ v ∈ V(H), ∃ e ∈ E(H), v ∈ e

lemma isEdgeCovering_def (H : Hypergraph V) :
    IsEdgeCovering H ↔ ∀ v ∈ V(H), ∃ e ∈ E(H), v ∈ e := Iff.rfl

@[simp, grind =]
theorem isEdgeCovering_iff (H : Hypergraph V) :
    IsEdgeCovering H ↔ ∀ v ∈ V(H), ∃ e ∈ E(H), v ∈ e := Iff.rfl

/-- `H` is edge-covering if and only if the union of its hyperedges equals `V(H)`. -/
theorem isEdgeCovering_iff_sUnion_eq (H : Hypergraph V) :
    IsEdgeCovering H ↔ ⋃₀ E(H) = V(H) :=
  ⟨fun h ↦ Set.Subset.antisymm H.sUnion_edgeSet_subset_vertexSet
      fun v hv ↦ let ⟨e, he, hve⟩ := h v hv; ⟨e, he, hve⟩,
    fun h v hv ↦ by rwa [← h] at hv⟩

/-- A hypergraph `H` has *maximum rank at most `k`* if every hyperedge `e ∈ E(H)` is finite of
cardinality at most `k`. -/
def HasMaxRankLe (H : Hypergraph V) (k : ℕ) : Prop := ∀ e ∈ E(H), e.Finite ∧ e.ncard ≤ k

lemma hasMaxRankLe_def (H : Hypergraph V) (k : ℕ) :
    HasMaxRankLe H k ↔ ∀ e ∈ E(H), e.Finite ∧ e.ncard ≤ k := Iff.rfl

@[simp, grind =]
theorem hasMaxRankLe_iff (H : Hypergraph V) (k : ℕ) :
    HasMaxRankLe H k ↔ ∀ e ∈ E(H), e.Finite ∧ e.ncard ≤ k := Iff.rfl

/-- Every `k`-uniform hypergraph has maximum rank at most `k`. -/
theorem IsUniform.hasMaxRankLe {H : Hypergraph V} {k : ℕ} (hu : H.IsUniform k) :
    HasMaxRankLe H k := fun e he ↦ ⟨(hu e he).1, le_of_eq (hu e he).2⟩

/-- Monotonicity of `HasMaxRankLe` in the rank bound `k`. -/
theorem HasMaxRankLe.mono {H : Hypergraph V} {k l : ℕ} (hk : HasMaxRankLe H k) (hkl : k ≤ l) :
    HasMaxRankLe H l := fun e he ↦ ⟨(hk e he).1, (hk e he).2.trans hkl⟩

/-- A hypergraph `H` is *regular of degree `d`* if every vertex `v ∈ V(H)` has degree `d`. -/
def IsRegularOfDegree (H : Hypergraph V) (d : ℕ) : Prop := ∀ v ∈ V(H), H.degree v = d

lemma isRegularOfDegree_def (H : Hypergraph V) (d : ℕ) :
    IsRegularOfDegree H d ↔ ∀ v ∈ V(H), H.degree v = d := Iff.rfl

@[simp, grind =]
theorem isRegularOfDegree_iff (H : Hypergraph V) (d : ℕ) :
    IsRegularOfDegree H d ↔ ∀ v ∈ V(H), H.degree v = d := Iff.rfl

/-- A hypergraph `H` is *regular* if there exists `d : ℕ` such that `IsRegularOfDegree H d`. -/
def IsRegular (H : Hypergraph V) : Prop := ∃ d : ℕ, IsRegularOfDegree H d

lemma isRegular_def (H : Hypergraph V) : IsRegular H ↔ ∃ d : ℕ, IsRegularOfDegree H d := Iff.rfl

@[simp, grind =]
theorem isRegular_iff (H : Hypergraph V) :
    IsRegular H ↔ ∃ d : ℕ, IsRegularOfDegree H d := Iff.rfl

/-- A hypergraph regular of degree `d` is regular. -/
theorem IsRegularOfDegree.isRegular {H : Hypergraph V} {d : ℕ} (hd : IsRegularOfDegree H d) :
    IsRegular H := ⟨d, hd⟩

/-- A hypergraph `H` on `V` is *spanning* if its vertex set is all of `V`. -/
def IsSpanning (H : Hypergraph V) : Prop := V(H) = Set.univ

lemma isSpanning_def (H : Hypergraph V) : IsSpanning H ↔ V(H) = Set.univ := Iff.rfl

@[simp, grind =]
theorem isSpanning_iff (H : Hypergraph V) : IsSpanning H ↔ V(H) = Set.univ := Iff.rfl

/-- Every regular hypergraph of positive degree `d > 0` on a finite vertex set is edge-covering. -/
theorem IsRegularOfDegree.isEdgeCovering {H : Hypergraph V} {d : ℕ} (hV : V(H).Finite)
    (hd : IsRegularOfDegree H d) (hdpos : 0 < d) : IsEdgeCovering H := by
  intro v hv
  have hpos : 0 < (H.incEdges v).ncard := by rw [← H.degree_def v, hd v hv]; exact hdpos
  obtain ⟨e, he⟩ := (Set.ncard_pos (H.finite_incEdges hV v)).mp hpos
  exact ⟨e, (H.mem_incEdges_iff.mp he).1, (H.mem_incEdges_iff.mp he).2⟩

/-- On a finite vertex type `V`, the finite set of hyperedges of `H` as elements of `Set V`. -/
noncomputable def edgeFinset [Finite V] (H : Hypergraph V) : Finset (Set V) :=
  (Set.toFinite E(H)).toFinset

lemma edgeFinset_def [Finite V] (H : Hypergraph V) :
    edgeFinset H = (Set.toFinite E(H)).toFinset := rfl

@[simp, grind =]
lemma mem_edgeFinset [Finite V] {H : Hypergraph V} {e : Set V} :
    e ∈ edgeFinset H ↔ e ∈ E(H) := by simp [edgeFinset_def]

@[simp]
lemma coe_edgeFinset [Finite V] (H : Hypergraph V) :
    (edgeFinset H : Set (Set V)) = E(H) := by ext e; simp

lemma card_edgeFinset [Finite V] (H : Hypergraph V) : (edgeFinset H).card = E(H).ncard := by
  rw [← Set.ncard_coe_finset, coe_edgeFinset]

/-- On a finite vertex type `V`, the finite set of vertices of `H`. -/
noncomputable def vertexFinset [Finite V] (H : Hypergraph V) : Finset V :=
  (Set.toFinite V(H)).toFinset

lemma vertexFinset_def [Finite V] (H : Hypergraph V) :
    vertexFinset H = (Set.toFinite V(H)).toFinset := rfl

@[simp, grind =]
lemma mem_vertexFinset [Finite V] {H : Hypergraph V} {v : V} :
    v ∈ vertexFinset H ↔ v ∈ V(H) := by simp [vertexFinset_def]

@[simp]
lemma coe_vertexFinset [Finite V] (H : Hypergraph V) : (vertexFinset H : Set V) = V(H) := by
  ext v; simp

lemma card_vertexFinset [Finite V] (H : Hypergraph V) : (vertexFinset H).card = V(H).ncard := by
  rw [← Set.ncard_coe_finset, coe_vertexFinset]

end StandingConditions

/-! ### Section 2: Edge Covers and `ρ(H)` -/

section EdgeCovers

variable {V : Type*}

/-- A family of vertex subsets `C : Set (Set V)` is an *edge cover* of `H` if `C ⊆ E(H)` and
every vertex in `V(H)` belongs to some hyperedge in `C`. -/
def IsEdgeCover (H : Hypergraph V) (C : Set (Set V)) : Prop := C ⊆ E(H) ∧ V(H) ⊆ ⋃₀ C

lemma isEdgeCover_def (H : Hypergraph V) (C : Set (Set V)) :
    IsEdgeCover H C ↔ C ⊆ E(H) ∧ V(H) ⊆ ⋃₀ C := Iff.rfl

@[simp, grind =]
theorem isEdgeCover_iff (H : Hypergraph V) (C : Set (Set V)) :
    IsEdgeCover H C ↔ C ⊆ E(H) ∧ V(H) ⊆ ⋃₀ C := Iff.rfl

/-- The full edge set `E(H)` is an edge cover of `H` if and only if `H` is edge-covering. -/
theorem isEdgeCover_edgeSet_iff (H : Hypergraph V) :
    IsEdgeCover H E(H) ↔ IsEdgeCovering H :=
  ⟨fun h _ hv ↦ h.2 hv, fun h ↦ ⟨Set.Subset.rfl, fun v hv ↦ h v hv⟩⟩

/-- The *edge covering number* `ρ(H)` of a hypergraph `H`: the minimum cardinality of a finite edge
cover of `H` (or `0` when no finite edge cover exists). -/
noncomputable def edgeCoverNum (H : Hypergraph V) : ℕ :=
  sInf {k : ℕ | ∃ C : Finset (Set V), IsEdgeCover H (C : Set (Set V)) ∧ C.card = k}

lemma edgeCoverNum_def (H : Hypergraph V) :
    edgeCoverNum H =
      sInf {k : ℕ | ∃ C : Finset (Set V), IsEdgeCover H (C : Set (Set V)) ∧ C.card = k} := rfl

/-- Any finite edge cover `C` of `H` bounds `edgeCoverNum H` from above by `C.card`. -/
theorem edgeCoverNum_le_of_isEdgeCover {H : Hypergraph V} {C : Finset (Set V)}
    (hC : IsEdgeCover H (C : Set (Set V))) : edgeCoverNum H ≤ C.card :=
  Nat.sInf_le ⟨C, hC, rfl⟩

/-- On a finite vertex type `V`, any edge-covering hypergraph `H` admits a finite edge cover of
minimum cardinality `edgeCoverNum H`. -/
theorem exists_isEdgeCover_card_eq_edgeCoverNum [Finite V] {H : Hypergraph V}
    (hcov : IsEdgeCovering H) :
    ∃ C : Finset (Set V), IsEdgeCover H (C : Set (Set V)) ∧ C.card = edgeCoverNum H := by
  have hcov_fin : IsEdgeCover H (edgeFinset H : Set (Set V)) := by
    rw [coe_edgeFinset]; exact (isEdgeCover_edgeSet_iff H).mpr hcov
  have hne :
      {k : ℕ | ∃ C : Finset (Set V), IsEdgeCover H (C : Set (Set V)) ∧ C.card = k}.Nonempty :=
    ⟨(edgeFinset H).card, edgeFinset H, hcov_fin, rfl⟩
  exact Nat.sInf_mem hne

/-- If `V(H)` is nonempty and `H` is edge-covering on a finite vertex type `V`, then
`0 < edgeCoverNum H`. -/
theorem edgeCoverNum_pos [Finite V] {H : Hypergraph V} (hV : V(H).Nonempty)
    (hcov : IsEdgeCovering H) : 0 < edgeCoverNum H := by
  obtain ⟨C, hC, hcard⟩ := exists_isEdgeCover_card_eq_edgeCoverNum hcov
  obtain ⟨v, hv⟩ := hV
  obtain ⟨e, heC, -⟩ := hC.2 hv
  rw [← hcard]; exact Finset.card_pos.mpr ⟨e, heC⟩

/-- If every hyperedge of `H'` is contained in some hyperedge of `H` and `V(H) ⊆ V(H')`, then
`edgeCoverNum H ≤ edgeCoverNum H'` (on a finite vertex type `V` with `H'` edge-covering). -/
theorem edgeCoverNum_le_of_contained [Finite V] {H H' : Hypergraph V}
    (hcov' : IsEdgeCovering H') (hV : V(H) ⊆ V(H'))
    (hE : ∀ e' ∈ E(H'), ∃ e ∈ E(H), e' ⊆ e) : edgeCoverNum H ≤ edgeCoverNum H' := by
  classical
  obtain ⟨C', hC', hcard'⟩ := exists_isEdgeCover_card_eq_edgeCoverNum hcov'
  choose g hg using fun e' : Set V ↦
    show ∃ e : Set V, e' ∈ E(H') → e ∈ E(H) ∧ e' ⊆ e by
      by_cases h : e' ∈ E(H')
      · obtain ⟨e, he, hsub⟩ := hE e' h; exact ⟨e, fun _ ↦ ⟨he, hsub⟩⟩
      · exact ⟨∅, fun h' ↦ (h h').elim⟩
  let C : Finset (Set V) := C'.image g
  have hC : IsEdgeCover H (C : Set (Set V)) := by
    refine ⟨fun e he ↦ ?_, fun v hv ↦ ?_⟩
    · simp only [Finset.mem_coe, C, Finset.mem_image] at he
      obtain ⟨e', he'C', rfl⟩ := he; exact (hg e' (hC'.1 he'C')).1
    · obtain ⟨e', he'C', hve'⟩ := hC'.2 (hV hv)
      exact ⟨g e', by simp only [Finset.mem_coe, C, Finset.mem_image]; exact ⟨e', he'C', rfl⟩,
        (hg e' (hC'.1 he'C')).2 hve'⟩
  calc edgeCoverNum H ≤ C.card := edgeCoverNum_le_of_isEdgeCover hC
    _ ≤ C'.card := Finset.card_image_le
    _ = edgeCoverNum H' := hcard'

end EdgeCovers

/-! ### Section 3: Fractional Edge Covers, Exact Covers, and `ρ*(H)` -/

section FractionalCovers

variable {V : Type*} [Finite V]

/-- Total weight `|f| = ∑_{e ∈ E(H)} f(e)` of a hyperedge weight function `f : Set V → ℝ`. -/
noncomputable def fracWeight (H : Hypergraph V) (f : Set V → ℝ) : ℝ :=
  ∑ e ∈ edgeFinset H, f e

lemma fracWeight_def (H : Hypergraph V) (f : Set V → ℝ) :
    fracWeight H f = ∑ e ∈ edgeFinset H, f e := rfl

/-- Coverage weight `∑_{e ∈ E(H), v ∈ e} f(e)` received by a vertex `v` from `f`. -/
noncomputable def vertexCoverWeight (H : Hypergraph V) (f : Set V → ℝ) (v : V) : ℝ := by
  classical exact ∑ e ∈ (edgeFinset H).filter (fun e ↦ v ∈ e), f e

lemma vertexCoverWeight_def (H : Hypergraph V) (f : Set V → ℝ) (v : V) :
    vertexCoverWeight H f v =
      by classical exact ∑ e ∈ (edgeFinset H).filter (fun e ↦ v ∈ e), f e := rfl

lemma vertexCoverWeight_eq_sum_ite (H : Hypergraph V) (f : Set V → ℝ) (v : V) :
    vertexCoverWeight H f v =
      by classical exact ∑ e ∈ edgeFinset H, if v ∈ e then f e else 0 := by
  classical rw [vertexCoverWeight_def, Finset.sum_filter]

/-- A function `f : Set V → ℝ` is a *fractional edge cover* of `H` if `f(e) ≥ 0` for all
`e ∈ E(H)` and `∑_{e ∋ v} f(e) ≥ 1` for all `v ∈ V(H)`. -/
def IsFracEdgeCover (H : Hypergraph V) (f : Set V → ℝ) : Prop :=
  (∀ e ∈ E(H), 0 ≤ f e) ∧ ∀ v ∈ V(H), 1 ≤ vertexCoverWeight H f v

lemma isFracEdgeCover_def (H : Hypergraph V) (f : Set V → ℝ) :
    IsFracEdgeCover H f ↔
      (∀ e ∈ E(H), 0 ≤ f e) ∧ ∀ v ∈ V(H), 1 ≤ vertexCoverWeight H f v := Iff.rfl

@[simp, grind =]
theorem isFracEdgeCover_iff (H : Hypergraph V) (f : Set V → ℝ) :
    IsFracEdgeCover H f ↔
      (∀ e ∈ E(H), 0 ≤ f e) ∧ ∀ v ∈ V(H), 1 ≤ vertexCoverWeight H f v := Iff.rfl

/-- A function `f : Set V → ℝ` is an *exact fractional edge cover* of `H` if `f(e) ≥ 0` for all
`e ∈ E(H)` and `∑_{e ∋ v} f(e) = 1` for all `v ∈ V(H)`. -/
def IsExactFracEdgeCover (H : Hypergraph V) (f : Set V → ℝ) : Prop :=
  (∀ e ∈ E(H), 0 ≤ f e) ∧ ∀ v ∈ V(H), vertexCoverWeight H f v = 1

lemma isExactFracEdgeCover_def (H : Hypergraph V) (f : Set V → ℝ) :
    IsExactFracEdgeCover H f ↔
      (∀ e ∈ E(H), 0 ≤ f e) ∧ ∀ v ∈ V(H), vertexCoverWeight H f v = 1 := Iff.rfl

@[simp, grind =]
theorem isExactFracEdgeCover_iff (H : Hypergraph V) (f : Set V → ℝ) :
    IsExactFracEdgeCover H f ↔
      (∀ e ∈ E(H), 0 ≤ f e) ∧ ∀ v ∈ V(H), vertexCoverWeight H f v = 1 := Iff.rfl

/-- Every exact fractional edge cover is a fractional edge cover. -/
theorem IsExactFracEdgeCover.isFracEdgeCover {H : Hypergraph V} {f : Set V → ℝ}
    (hf : IsExactFracEdgeCover H f) : IsFracEdgeCover H f :=
  ⟨hf.1, fun v hv ↦ le_of_eq (hf.2 v hv).symm⟩

/-- Nonnegativity of `fracWeight H f` when `f` is nonnegative on `E(H)`. -/
theorem fracWeight_nonneg {H : Hypergraph V} {f : Set V → ℝ} (hf : ∀ e ∈ E(H), 0 ≤ f e) :
    0 ≤ fracWeight H f := Finset.sum_nonneg fun e he ↦ hf e (mem_edgeFinset.mp he)

/-- The *fractional edge covering number* `ρ*(H)` of a hypergraph `H` on a finite vertex type `V`:
the infimum of `fracWeight H f` over all fractional edge covers `f` of `H`. -/
noncomputable def fracEdgeCoverNum (H : Hypergraph V) : ℝ :=
  sInf {w : ℝ | ∃ f : Set V → ℝ, IsFracEdgeCover H f ∧ fracWeight H f = w}

lemma fracEdgeCoverNum_def (H : Hypergraph V) :
    fracEdgeCoverNum H =
      sInf {w : ℝ | ∃ f : Set V → ℝ, IsFracEdgeCover H f ∧ fracWeight H f = w} := rfl

private lemma bddBelow_fracWeight_set (H : Hypergraph V) :
    BddBelow {w : ℝ | ∃ f : Set V → ℝ, IsFracEdgeCover H f ∧ fracWeight H f = w} :=
  ⟨0, by rintro w ⟨f, hf, rfl⟩; exact fracWeight_nonneg hf.1⟩

/-- Any fractional edge cover `f` of `H` bounds `fracEdgeCoverNum H` from above by
`fracWeight H f`. -/
theorem fracEdgeCoverNum_le_fracWeight {H : Hypergraph V} {f : Set V → ℝ}
    (hf : IsFracEdgeCover H f) : fracEdgeCoverNum H ≤ fracWeight H f :=
  csInf_le (bddBelow_fracWeight_set H) ⟨f, hf, rfl⟩

/-- The indicator function of an edge cover `C : Finset (Set V)` is a fractional edge cover of
total weight `C.card`. -/
theorem isFracEdgeCover_indicator_of_isEdgeCover {H : Hypergraph V} {C : Finset (Set V)}
    (hC : IsEdgeCover H (C : Set (Set V))) :
    IsFracEdgeCover H (fun e ↦ by classical exact if e ∈ C then (1 : ℝ) else 0) ∧
      fracWeight H (fun e ↦ by classical exact if e ∈ C then (1 : ℝ) else 0) = (C.card : ℝ) := by
  classical
  let g : Set V → ℝ := fun e ↦ if e ∈ C then (1 : ℝ) else 0
  have hg_nonneg : ∀ e, 0 ≤ g e := fun e ↦ by dsimp [g]; split_ifs <;> norm_num
  refine ⟨⟨fun e _ ↦ hg_nonneg e, fun v hv ↦ ?_⟩, ?_⟩
  · obtain ⟨e₀, he₀C, hve₀⟩ := hC.2 hv
    have he₀E : e₀ ∈ edgeFinset H := mem_edgeFinset.mpr (hC.1 he₀C)
    rw [vertexCoverWeight_eq_sum_ite]
    have hterm : (1 : ℝ) = if v ∈ e₀ then g e₀ else 0 := by
      simp [g, hve₀, Finset.mem_coe.mp he₀C]
    conv_lhs => rw [hterm]
    exact Finset.single_le_sum (f := fun e ↦ if v ∈ e then g e else 0)
      (fun e _ ↦ by split_ifs <;> [exact hg_nonneg e; exact le_rfl]) he₀E
  · rw [fracWeight_def, ← Finset.sum_filter]
    have hsub : (edgeFinset H).filter (fun e ↦ e ∈ C) = C := by
      ext e; simp only [Finset.mem_filter, mem_edgeFinset]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hC.1 h, h⟩⟩
    rw [hsub, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- The fractional edge covering number never exceeds the integral edge covering number:
`ρ*(H) ≤ ρ(H)` for any edge-covering hypergraph `H` on a finite vertex type. -/
theorem fracEdgeCoverNum_le_edgeCoverNum {H : Hypergraph V} (hcov : IsEdgeCovering H) :
    fracEdgeCoverNum H ≤ (edgeCoverNum H : ℝ) := by
  obtain ⟨C, hC, hcard⟩ := exists_isEdgeCover_card_eq_edgeCoverNum hcov
  obtain ⟨hf, hwt⟩ := isFracEdgeCover_indicator_of_isEdgeCover hC
  rw [← hcard, ← hwt]; exact fracEdgeCoverNum_le_fracWeight hf

/-- Every edge-covering hypergraph `H` on a finite vertex type admits an optimal fractional edge
cover attaining `fracEdgeCoverNum H`. -/
theorem exists_isFracEdgeCover_fracWeight_eq_fracEdgeCoverNum {H : Hypergraph V}
    (hcov : IsEdgeCovering H) :
    ∃ f : Set V → ℝ, IsFracEdgeCover H f ∧ fracWeight H f = fracEdgeCoverNum H := by
  classical
  let Efin := edgeFinset H
  let lift : (Efin → ℝ) → (Set V → ℝ) := fun x e ↦ if h : e ∈ Efin then x ⟨e, h⟩ else 0
  have hwt_lift : ∀ x : Efin → ℝ, fracWeight H (lift x) = ∑ e : Efin, x e := fun x ↦ by
    rw [fracWeight_def, ← Finset.sum_coe_sort Efin]
    exact Finset.sum_congr rfl fun e _ ↦ by simp [lift, e.2]
  have hvwt_lift : ∀ (x : Efin → ℝ) (v : V),
      vertexCoverWeight H (lift x) v = ∑ e : Efin, if v ∈ (e : Set V) then x e else 0 :=
    fun x v ↦ by
      rw [vertexCoverWeight_eq_sum_ite, ← Finset.sum_coe_sort Efin]
      exact Finset.sum_congr rfl fun e _ ↦ by simp [lift, e.2]
  let K : Set (Efin → ℝ) :=
    Set.pi Set.univ (fun _ : Efin ↦ Set.Icc (0 : ℝ) 1) ∩
      ⋂ v ∈ vertexFinset H, {x : Efin → ℝ | 1 ≤ ∑ e : Efin, if v ∈ (e : Set V) then x e else 0}
  have hK_compact : IsCompact K := by
    refine (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right ?_
    refine isClosed_biInter fun v _ ↦ isClosed_le continuous_const ?_
    exact continuous_finsetSum _ fun e _ ↦ by
      by_cases hve : v ∈ (e : Set V)
      · simpa [hve] using continuous_apply e
      · simpa [hve] using continuous_const
  have hK_nonempty : K.Nonempty := by
    refine ⟨fun _ ↦ 1, ⟨fun _ _ ↦ ⟨zero_le_one, le_rfl⟩, ?_⟩⟩
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    intro v hv
    obtain ⟨e₀, he₀E, hve₀⟩ := hcov v (mem_vertexFinset.mp hv)
    let e' : Efin := ⟨e₀, mem_edgeFinset.mpr he₀E⟩
    have h1 : (1 : ℝ) = if v ∈ (e' : Set V) then (1 : ℝ) else 0 := by simp [e', hve₀]
    conv_lhs => rw [h1]
    exact Finset.single_le_sum (f := fun e : Efin ↦ if v ∈ (e : Set V) then (1 : ℝ) else 0)
      (fun e _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ e')
  have hcont : Continuous (fun x : Efin → ℝ ↦ ∑ e : Efin, x e) :=
    continuous_finsetSum _ fun e _ ↦ continuous_apply e
  obtain ⟨x₀, hx₀K, hx₀min⟩ := hK_compact.exists_isMinOn hK_nonempty hcont.continuousOn
  have hx₀_cov : IsFracEdgeCover H (lift x₀) := by
    refine ⟨fun e he ↦ ?_, fun v hv ↦ ?_⟩
    · have he' : e ∈ Efin := mem_edgeFinset.mpr he
      simpa [lift, he'] using (hx₀K.1 ⟨e, he'⟩ trivial).1
    · rw [hvwt_lift]
      have hmem := hx₀K.2
      simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hmem
      exact hmem v (mem_vertexFinset.mpr hv)
  refine ⟨lift x₀, hx₀_cov, le_antisymm ?_ (fracEdgeCoverNum_le_fracWeight hx₀_cov)⟩
  have hne : {w : ℝ | ∃ f : Set V → ℝ, IsFracEdgeCover H f ∧ fracWeight H f = w}.Nonempty :=
    ⟨fracWeight H (lift x₀), lift x₀, hx₀_cov, rfl⟩
  refine le_csInf hne ?_
  rintro w ⟨f, hf, rfl⟩
  let y : Efin → ℝ := fun e ↦ min (f e) 1
  have hyK : y ∈ K := by
    refine ⟨fun e _ ↦ ⟨le_min (hf.1 e (mem_edgeFinset.mp e.2)) zero_le_one, min_le_right _ _⟩, ?_⟩
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    intro v hv
    by_cases hex : ∃ e : Efin, v ∈ (e : Set V) ∧ 1 ≤ f e
    · obtain ⟨e₀, hve₀, hfe₀⟩ := hex
      have h1 : (1 : ℝ) = if v ∈ (e₀ : Set V) then y e₀ else 0 := by
        simp [y, hve₀, min_eq_right hfe₀]
      conv_lhs => rw [h1]
      exact Finset.single_le_sum (f := fun e : Efin ↦ if v ∈ (e : Set V) then y e else 0)
        (fun e _ ↦ by
          split_ifs
          · exact le_min (hf.1 e (mem_edgeFinset.mp e.2)) zero_le_one
          · exact le_rfl)
        (Finset.mem_univ e₀)
    · push Not at hex
      have hsum_eq :
          (∑ e : Efin, if v ∈ (e : Set V) then y e else 0) = vertexCoverWeight H f v := by
        rw [vertexCoverWeight_eq_sum_ite, ← Finset.sum_coe_sort Efin]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        by_cases hve : v ∈ (e : Set V)
        · simp [y, hve, min_eq_left (le_of_lt (hex e hve))]
        · simp [hve]
      rw [hsum_eq]; exact hf.2 v (mem_vertexFinset.mp hv)
  have hle2 : ∑ e : Efin, y e ≤ fracWeight H f := by
    rw [fracWeight_def, ← Finset.sum_coe_sort Efin]
    exact Finset.sum_le_sum fun e _ ↦ min_le_left _ _
  rw [hwt_lift]; exact (hx₀min hyK).trans hle2

/-- Weighted incidence double-counting identity: summing vertex coverage weights over `V(H)` equals
summing `|e| * f(e)` over `E(H)`. -/
theorem sum_vertexCoverWeight_eq_sum_ncard_mul (H : Hypergraph V) (f : Set V → ℝ) :
    ∑ v ∈ vertexFinset H, vertexCoverWeight H f v =
      ∑ e ∈ edgeFinset H, (e.ncard : ℝ) * f e := by
  classical
  calc ∑ v ∈ vertexFinset H, vertexCoverWeight H f v
      = ∑ v ∈ vertexFinset H, ∑ e ∈ edgeFinset H, if v ∈ e then f e else 0 :=
          Finset.sum_congr rfl fun v _ ↦ vertexCoverWeight_eq_sum_ite H f v
    _ = ∑ e ∈ edgeFinset H, ∑ v ∈ vertexFinset H, if v ∈ e then f e else 0 := Finset.sum_comm
    _ = ∑ e ∈ edgeFinset H, (e.ncard : ℝ) * f e := by
          refine Finset.sum_congr rfl fun e he ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          congr 2
          have heE : e ∈ E(H) := mem_edgeFinset.mp he
          have hfilter : (vertexFinset H).filter (fun v ↦ v ∈ e) = (Set.toFinite e).toFinset := by
            ext v
            simp only [Finset.mem_filter, mem_vertexFinset, Set.Finite.mem_toFinset]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨H.mem_vertexSet_of_mem_edgeSet heE h, h⟩⟩
          rw [hfilter, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]

/-- If `H` has maximum rank at most `k` with `0 < k`, then every fractional edge cover `f` of `H`
satisfies `|V(H)| / k ≤ |f|`. -/
theorem card_div_le_fracWeight {H : Hypergraph V} {k : ℕ} (hk : HasMaxRankLe H k) (hkpos : 0 < k)
    {f : Set V → ℝ} (hf : IsFracEdgeCover H f) :
    (V(H).ncard : ℝ) / k ≤ fracWeight H f := by
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hkpos
  rw [div_le_iff₀ hkR]
  calc (V(H).ncard : ℝ) = ∑ _ ∈ vertexFinset H, (1 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_vertexFinset]
    _ ≤ ∑ v ∈ vertexFinset H, vertexCoverWeight H f v :=
          Finset.sum_le_sum fun v hv ↦ hf.2 v (mem_vertexFinset.mp hv)
    _ = ∑ e ∈ edgeFinset H, (e.ncard : ℝ) * f e := sum_vertexCoverWeight_eq_sum_ncard_mul H f
    _ ≤ ∑ e ∈ edgeFinset H, (k : ℝ) * f e :=
          Finset.sum_le_sum fun e he ↦ mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (hk e (mem_edgeFinset.mp he)).2) (hf.1 e (mem_edgeFinset.mp he))
    _ = fracWeight H f * k := by rw [← Finset.mul_sum, fracWeight_def, mul_comm]

/-- If `V(H)` is nonempty, `H` is edge-covering, and `H` has maximum rank at most `k` with `0 < k`,
then `0 < fracEdgeCoverNum H`. -/
theorem fracEdgeCoverNum_pos {H : Hypergraph V} {k : ℕ} (hV : V(H).Nonempty)
    (hcov : IsEdgeCovering H) (hk : HasMaxRankLe H k) (hkpos : 0 < k) :
    0 < fracEdgeCoverNum H := by
  obtain ⟨f, hf, hwt⟩ := exists_isFracEdgeCover_fracWeight_eq_fracEdgeCoverNum hcov
  rw [← hwt]
  have hVpos : (0 : ℝ) < (V(H).ncard : ℝ) :=
    Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite V(H))).mpr hV)
  exact lt_of_lt_of_le (div_pos hVpos (Nat.cast_pos.mpr hkpos))
    (card_div_le_fracWeight hk hkpos hf)

/-- Handshaking lower bound for `3`-uniform hypergraphs: every fractional edge cover `f` satisfies
`|V(H)| / 3 ≤ |f|`. -/
theorem IsUniform.card_div_three_le_fracWeight {H : Hypergraph V} (hu : H.IsUniform 3)
    {f : Set V → ℝ} (hf : IsFracEdgeCover H f) :
    (V(H).ncard : ℝ) / 3 ≤ fracWeight H f := by
  simpa using card_div_le_fracWeight (IsUniform.hasMaxRankLe hu) (by omega) hf

/-- For a `3`-uniform hypergraph, a fractional edge cover `f` attains `|f| = |V(H)| / 3` if and
only if `f` is exact. -/
theorem IsUniform.fracWeight_eq_card_div_three_iff {H : Hypergraph V} (hu : H.IsUniform 3)
    {f : Set V → ℝ} (hf : IsFracEdgeCover H f) :
    fracWeight H f = (V(H).ncard : ℝ) / 3 ↔ IsExactFracEdgeCover H f := by
  have h3 : (3 : ℝ) * fracWeight H f = ∑ v ∈ vertexFinset H, vertexCoverWeight H f v := by
    rw [sum_vertexCoverWeight_eq_sum_ncard_mul, fracWeight_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [hu.ncard_eq (mem_edgeFinset.mp he)]; norm_num
  have hcard : (V(H).ncard : ℝ) = ∑ _ ∈ vertexFinset H, (1 : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_vertexFinset]
  constructor
  · intro heq
    have hsum : ∑ v ∈ vertexFinset H, (vertexCoverWeight H f v - 1) = 0 := by
      rw [Finset.sum_sub_distrib, ← h3, ← hcard, heq]; ring
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun v hv ↦
      sub_nonneg.mpr (hf.2 v (mem_vertexFinset.mp hv))).mp hsum
    exact ⟨hf.1, fun v hv ↦ sub_eq_zero.mp (hzero v (mem_vertexFinset.mpr hv))⟩
  · intro hex
    have hsum : ∑ v ∈ vertexFinset H, vertexCoverWeight H f v = (V(H).ncard : ℝ) := by
      rw [hcard]; exact Finset.sum_congr rfl fun v hv ↦ hex.2 v (mem_vertexFinset.mp hv)
    linarith

/-- If a `3`-uniform hypergraph `H` admits an exact fractional edge cover, then
`ρ*(H) = |V(H)| / 3`. -/
theorem IsUniform.fracEdgeCoverNum_eq_card_div_three_of_exact {H : Hypergraph V}
    (hu : H.IsUniform 3) {f : Set V → ℝ} (hf : IsExactFracEdgeCover H f) :
    fracEdgeCoverNum H = (V(H).ncard : ℝ) / 3 := by
  have hf_cov := IsExactFracEdgeCover.isFracEdgeCover hf
  have hf_wt := (IsUniform.fracWeight_eq_card_div_three_iff hu hf_cov).mpr hf
  have hne : {w : ℝ | ∃ f : Set V → ℝ, IsFracEdgeCover H f ∧ fracWeight H f = w}.Nonempty :=
    ⟨fracWeight H f, f, hf_cov, rfl⟩
  refine le_antisymm (hf_wt ▸ fracEdgeCoverNum_le_fracWeight hf_cov) (le_csInf hne ?_)
  rintro w ⟨g, hg, rfl⟩; exact IsUniform.card_div_three_le_fracWeight hu hg

/-- In a `d`-regular hypergraph with `0 < d`, the constant weight `1 / d` on all hyperedges is an
exact fractional edge cover. -/
theorem IsRegularOfDegree.isExactFracEdgeCover_const {H : Hypergraph V} {d : ℕ}
    (hd : IsRegularOfDegree H d) (hdpos : 0 < d) :
    IsExactFracEdgeCover H (fun _ ↦ (1 : ℝ) / d) := by
  classical
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdpos)
  refine ⟨fun _ _ ↦ by positivity, fun v hv ↦ ?_⟩
  rw [vertexCoverWeight_def, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((edgeFinset H).filter (fun e ↦ v ∈ e)).card = H.degree v := by
    rw [H.degree_def, Set.ncard_eq_toFinset_card _ (Set.toFinite (H.incEdges v))]
    congr 1; ext e; simp [H.mem_incEdges_iff]
  rw [hcard, hd v hv]; field_simp [hdR]

end FractionalCovers

/-! ### Section 4: Hyperedge Layers, Shadow Graph, and Fractional Excesses -/

section Section3Defs

variable {V : Type*}

/-- On a finite vertex type `V`, the finset `E_i` of hyperedges of `H` having cardinality `i`. -/
noncomputable def edgesOfCard [Finite V] (H : Hypergraph V) (i : ℕ) : Finset (Set V) := by
  classical exact (edgeFinset H).filter (fun e ↦ e.ncard = i)

lemma edgesOfCard_def [Finite V] (H : Hypergraph V) (i : ℕ) :
    edgesOfCard H i = by classical exact (edgeFinset H).filter (fun e ↦ e.ncard = i) := rfl

@[simp, grind =]
lemma mem_edgesOfCard [Finite V] {H : Hypergraph V} {i : ℕ} {e : Set V} :
    e ∈ edgesOfCard H i ↔ e ∈ E(H) ∧ e.ncard = i := by classical simp [edgesOfCard_def]

/-- The *shadow graph* `G_H = (V, E_2 ∪ ∂E_3)` associated with `H`: distinct vertices `u ≠ v` are
adjacent iff they lie together in a hyperedge of cardinality `2` or `3`. -/
def shadowGraph (H : Hypergraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e ∈ E(H), (e.ncard = 2 ∨ e.ncard = 3) ∧ u ∈ e ∧ v ∈ e
  symm := ⟨fun _ _ ⟨hne, e, he, hcard, hu, hv⟩ ↦ ⟨hne.symm, e, he, hcard, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

lemma shadowGraph_def (H : Hypergraph V) :
    (shadowGraph H).Adj =
      fun u v ↦ u ≠ v ∧ ∃ e ∈ E(H), (e.ncard = 2 ∨ e.ncard = 3) ∧ u ∈ e ∧ v ∈ e := rfl

@[simp, grind =]
theorem shadowGraph_adj_iff {H : Hypergraph V} {u v : V} :
    (shadowGraph H).Adj u v ↔
      u ≠ v ∧ ∃ e ∈ E(H), (e.ncard = 2 ∨ e.ncard = 3) ∧ u ∈ e ∧ v ∈ e := Iff.rfl

/-- When `H` has maximum rank at most `3`, two distinct vertices are adjacent in `shadowGraph H` if
and only if they share a hyperedge of `H`. -/
theorem shadowGraph_adj_iff_exists_mem {H : Hypergraph V} (hr : HasMaxRankLe H 3) {u v : V} :
    (shadowGraph H).Adj u v ↔ u ≠ v ∧ ∃ e ∈ E(H), u ∈ e ∧ v ∈ e := by
  refine ⟨fun ⟨hne, e, he, _, hu, hv⟩ ↦ ⟨hne, e, he, hu, hv⟩, fun ⟨hne, e, he, hu, hv⟩ ↦ ?_⟩
  refine ⟨hne, e, he, ?_, hu, hv⟩
  obtain ⟨hfin, hle⟩ := hr e he
  have h2 : 2 ≤ e.ncard := by
    have hcard := Set.ncard_le_ncard (Set.pair_subset hu hv) hfin
    rwa [Set.ncard_pair hne] at hcard
  omega

/-- The *`3`-shadow* `∂E_3` of a hypergraph `H`: unordered pairs `s(u, v)` of distinct vertices
contained in some hyperedge `e ∈ E(H)` of cardinality `3`. -/
def threeShadow (H : Hypergraph V) : Set (Sym2 V) :=
  {p : Sym2 V | ∃ u v : V, p = s(u, v) ∧ u ≠ v ∧ ∃ e ∈ E(H), e.ncard = 3 ∧ u ∈ e ∧ v ∈ e}

lemma threeShadow_def (H : Hypergraph V) :
    threeShadow H =
      {p : Sym2 V | ∃ u v : V, p = s(u, v) ∧ u ≠ v ∧ ∃ e ∈ E(H), e.ncard = 3 ∧ u ∈ e ∧ v ∈ e} :=
  rfl

@[simp, grind =]
theorem mk_mem_threeShadow_iff {H : Hypergraph V} {u v : V} :
    s(u, v) ∈ threeShadow H ↔ u ≠ v ∧ ∃ e ∈ E(H), e.ncard = 3 ∧ u ∈ e ∧ v ∈ e := by
  constructor
  · rintro ⟨a, b, hab, hne, e, he, hcard, ha, hb⟩
    rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hne, e, he, hcard, ha, hb⟩
    · exact ⟨hne.symm, e, he, hcard, hb, ha⟩
  · rintro ⟨hne, e, he, hcard, hu, hv⟩
    exact ⟨u, v, rfl, hne, e, he, hcard, hu, hv⟩

/-- Every pair in `threeShadow H` is an edge of `shadowGraph H`. -/
theorem threeShadow_subset_shadowGraph_edgeSet (H : Hypergraph V) :
    threeShadow H ⊆ (shadowGraph H).edgeSet := by
  rintro p ⟨u, v, rfl, hne, e, he, hcard, hu, hv⟩
  exact ⟨hne, e, he, Or.inr hcard, hu, hv⟩

section FractionalExcesses

variable [Finite V]

/-- Total weight `|f|_-` assigned by `f` to hyperedges of size `1` or `2`. -/
noncomputable def lowWeight (H : Hypergraph V) (f : Set V → ℝ) : ℝ := by
  classical exact ∑ e ∈ (edgeFinset H).filter (fun e ↦ e.ncard = 1 ∨ e.ncard = 2), f e

lemma lowWeight_def (H : Hypergraph V) (f : Set V → ℝ) :
    lowWeight H f =
      by classical exact ∑ e ∈ (edgeFinset H).filter (fun e ↦ e.ncard = 1 ∨ e.ncard = 2), f e :=
  rfl

/-- In a `3`-uniform hypergraph, `|f|_- = 0` for every weight function `f`. -/
theorem IsUniform.lowWeight_eq_zero {H : Hypergraph V} (hu : H.IsUniform 3) (f : Set V → ℝ) :
    lowWeight H f = 0 := by
  classical
  rw [lowWeight_def]
  refine Finset.sum_eq_zero fun e he ↦ ?_
  have ⟨heE, hcard⟩ := Finset.mem_filter.mp he
  have h3 := hu.ncard_eq (mem_edgeFinset.mp heE)
  omega

/-- Extra coverage `|f|_{v+} = ∑_{e ∋ v} f(e) - 1` of `f` at a vertex `v`. -/
noncomputable def extraCoverAt (H : Hypergraph V) (f : Set V → ℝ) (v : V) : ℝ :=
  vertexCoverWeight H f v - 1

lemma extraCoverAt_def (H : Hypergraph V) (f : Set V → ℝ) (v : V) :
    extraCoverAt H f v = vertexCoverWeight H f v - 1 := rfl

/-- Total extra coverage `|f|_+ = ∑_{v ∈ V(H)} |f|_{v+}` of `f`. -/
noncomputable def extraCover (H : Hypergraph V) (f : Set V → ℝ) : ℝ :=
  ∑ v ∈ vertexFinset H, extraCoverAt H f v

lemma extraCover_def (H : Hypergraph V) (f : Set V → ℝ) :
    extraCover H f = ∑ v ∈ vertexFinset H, extraCoverAt H f v := rfl

/-- A fractional edge cover `f` is exact if and only if `extraCover H f = 0`. -/
theorem extraCover_eq_zero_iff {H : Hypergraph V} {f : Set V → ℝ} (hf : IsFracEdgeCover H f) :
    extraCover H f = 0 ↔ IsExactFracEdgeCover H f := by
  rw [extraCover_def]
  rw [Finset.sum_eq_zero_iff_of_nonneg (f := fun v ↦ extraCoverAt H f v)
    fun v hv ↦ sub_nonneg.mpr (hf.2 v (mem_vertexFinset.mp hv))]
  exact ⟨fun h ↦ ⟨hf.1, fun v hv ↦ sub_eq_zero.mp (h v (mem_vertexFinset.mpr hv))⟩,
    fun h v hv ↦ sub_eq_zero.mpr (h.2 v (mem_vertexFinset.mp hv))⟩

/-- Weight `|f|_{v-}` assigned by `f` to hyperedges of size `1` or `2` incident to `v`. -/
noncomputable def lowWeightAt (H : Hypergraph V) (f : Set V → ℝ) (v : V) : ℝ := by
  classical
  exact ∑ e ∈ (edgeFinset H).filter (fun e ↦ (e.ncard = 1 ∨ e.ncard = 2) ∧ v ∈ e), f e

lemma lowWeightAt_def (H : Hypergraph V) (f : Set V → ℝ) (v : V) :
    lowWeightAt H f v =
      by classical
         exact ∑ e ∈ (edgeFinset H).filter (fun e ↦ (e.ncard = 1 ∨ e.ncard = 2) ∧ v ∈ e), f e :=
  rfl

/-- For any nonnegative weight function `f`, `|f|_{v-} ≤ |f|_-`. -/
theorem lowWeightAt_le_lowWeight {H : Hypergraph V} {f : Set V → ℝ}
    (hf : ∀ e ∈ E(H), 0 ≤ f e) (v : V) : lowWeightAt H f v ≤ lowWeight H f := by
  classical
  rw [lowWeightAt_def, lowWeight_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he ↦ ?_) fun e he _ ↦
    hf e (mem_edgeFinset.mp (Finset.mem_filter.mp he).1)
  obtain ⟨heE, hcard, _⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨heE, hcard⟩

end FractionalExcesses

end Section3Defs

/-! ### Section 5: Subtype Trace Hypergraphs and Restricted Fractional Weights -/

section SubtypeTrace

variable {V : Type*}

private lemma subtype_val_image_eq_inter_iff {X : Set V} {e' : Set X} {e : Set V} :
    (Subtype.val : X → V) '' e' = e ∩ X ↔ e' = Subtype.val ⁻¹' e := by
  constructor
  · intro h
    ext x
    constructor
    · intro hx
      have hx' : (x : V) ∈ e ∩ X := h ▸ ⟨x, hx, rfl⟩
      exact hx'.1
    · intro hx
      have hx' : (x : V) ∈ (Subtype.val : X → V) '' e' := h.symm ▸ ⟨hx, x.2⟩
      obtain ⟨y, hy, hyx⟩ := hx'
      exact Subtype.ext hyx ▸ hy
  · rintro rfl
    ext v
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff]
    exact ⟨fun ⟨x, hxe, hxv⟩ ↦ ⟨hxv ▸ hxe, hxv ▸ x.2⟩,
      fun ⟨hve, hvX⟩ ↦ ⟨⟨v, hvX⟩, hve, rfl⟩⟩

private lemma subtype_val_preimage_nonempty_iff {X e : Set V} :
    ((Subtype.val : X → V) ⁻¹' e).Nonempty ↔ (e ∩ X).Nonempty := by
  rw [← Set.image_nonempty (f := (Subtype.val : X → V)),
    subtype_val_image_eq_inter_iff.mpr rfl]

private lemma ncard_subtype_val_preimage (X e : Set V) :
    ((Subtype.val : X → V) ⁻¹' e).ncard = (e ∩ X).ncard := by
  rw [← subtype_val_image_eq_inter_iff.mpr (rfl : Subtype.val ⁻¹' e = Subtype.val ⁻¹' e),
    Set.ncard_image_of_injective _ Subtype.val_injective]

/-- The *subtype trace hypergraph* `H_X` of `H` on `X : Set V`, viewed as a hypergraph on the
subtype `X`, with vertex set `{x : X | (x : V) ∈ V(H)}` and nonempty restricted hyperedges
`{e' : Set X | e'.Nonempty ∧ ∃ e ∈ E(H), Subtype.val '' e' = e ∩ X}`. -/
def traceSubtype (H : Hypergraph V) (X : Set V) : Hypergraph X where
  vertexSet := {x : X | (x : V) ∈ V(H)}
  edgeSet := {e' : Set X | e'.Nonempty ∧ ∃ e ∈ E(H), Subtype.val '' e' = e ∩ X}
  subset_vertexSet_of_mem_edgeSet' := by
    rintro e' ⟨-, e, he, heq⟩ x hx
    have hx' : (x : V) ∈ e ∩ X := heq ▸ ⟨x, hx, rfl⟩
    exact H.mem_vertexSet_of_mem_edgeSet he hx'.1

lemma traceSubtype_def (H : Hypergraph V) (X : Set V) :
    traceSubtype H X =
      { vertexSet := {x : X | (x : V) ∈ V(H)}
        edgeSet := {e' : Set X | e'.Nonempty ∧ ∃ e ∈ E(H), Subtype.val '' e' = e ∩ X}
        subset_vertexSet_of_mem_edgeSet' :=
          (traceSubtype H X).subset_vertexSet_of_mem_edgeSet' } := rfl

@[simp]
theorem traceSubtype_vertexSet (H : Hypergraph V) (X : Set V) :
    V(traceSubtype H X) = {x : X | (x : V) ∈ V(H)} := rfl

theorem traceSubtype_edgeSet (H : Hypergraph V) (X : Set V) :
    E(traceSubtype H X) =
      {e' : Set X | e'.Nonempty ∧ ∃ e ∈ E(H), Subtype.val '' e' = e ∩ X} := rfl

@[simp, grind =]
theorem mem_traceSubtype_edgeSet_iff {H : Hypergraph V} {X : Set V} {e' : Set X} :
    e' ∈ E(traceSubtype H X) ↔ e'.Nonempty ∧ ∃ e ∈ E(H), e' = Subtype.val ⁻¹' e := by
  simp only [traceSubtype_edgeSet, Set.mem_ofPred_eq, subtype_val_image_eq_inter_iff]

/-- When `X ⊆ V(H)`, `traceSubtype H X` is spanning on the subtype `X`. -/
theorem traceSubtype_isSpanning_of_subset {H : Hypergraph V} {X : Set V} (hX : X ⊆ V(H)) :
    IsSpanning (traceSubtype H X) :=
  Set.eq_univ_of_forall fun x ↦ hX x.2

/-- When `X ⊆ V(H)`, the vertex set of `traceSubtype H X` has natural cardinality `X.ncard`. -/
theorem ncard_traceSubtype_vertexSet_of_subset {H : Hypergraph V} {X : Set V} (hX : X ⊆ V(H)) :
    V(traceSubtype H X).ncard = X.ncard := by
  rw [traceSubtype_isSpanning_of_subset hX, Set.ncard_univ, Nat.card_coe_set_eq]

/-- Every hyperedge of `traceSubtype H X` is nonempty. -/
theorem traceSubtype_hasNonemptyEdges (H : Hypergraph V) (X : Set V) :
    (traceSubtype H X).HasNonemptyEdges :=
  fun _ he' ↦ he'.1

/-- Taking `traceSubtype H X` preserves any upper bound `k` on hyperedge rank. -/
theorem HasMaxRankLe.traceSubtype {H : Hypergraph V} {k : ℕ} (hk : HasMaxRankLe H k)
    (X : Set V) : HasMaxRankLe (traceSubtype H X) k := by
  intro e' he'
  obtain ⟨-, e, he, rfl⟩ := mem_traceSubtype_edgeSet_iff.mp he'
  obtain ⟨hfin, hle⟩ := hk e he
  refine ⟨hfin.preimage Subtype.val_injective.injOn, ?_⟩
  rw [ncard_subtype_val_preimage]
  exact (Set.ncard_le_ncard Set.inter_subset_left hfin).trans hle

/-- Taking `traceSubtype H X` preserves the edge-covering property. -/
theorem IsEdgeCovering.traceSubtype {H : Hypergraph V} (hcov : IsEdgeCovering H) (X : Set V) :
    IsEdgeCovering (traceSubtype H X) := by
  intro x hx
  obtain ⟨e, he, hxe⟩ := hcov (x : V) hx
  exact ⟨Subtype.val ⁻¹' e, mem_traceSubtype_edgeSet_iff.mpr ⟨⟨x, hxe⟩, e, he, rfl⟩, hxe⟩

/-- When `H` has maximum rank at most `3`, the induced subgraph `(shadowGraph H).induce X` is a
spanning subgraph of `shadowGraph (traceSubtype H X)`. -/
theorem shadowGraph_induce_le_traceSubtype_shadowGraph {H : Hypergraph V}
    (hr : HasMaxRankLe H 3) (X : Set V) :
    (shadowGraph H).induce X ≤ shadowGraph (traceSubtype H X) := by
  intro x y hxy
  change (shadowGraph H).Adj (x : V) (y : V) at hxy
  rw [shadowGraph_adj_iff_exists_mem hr] at hxy
  rw [shadowGraph_adj_iff_exists_mem (HasMaxRankLe.traceSubtype hr X)]
  obtain ⟨hne, e, he, hx, hy⟩ := hxy
  exact ⟨Subtype.coe_ne_coe.mp hne, Subtype.val ⁻¹' e,
    mem_traceSubtype_edgeSet_iff.mpr ⟨⟨x, hx⟩, e, he, rfl⟩, hx, hy⟩

/-- When `H` has maximum rank at most `3`, the shadow graph of `traceSubtype H X` coincides with
the induced subgraph `(shadowGraph H).induce X`. -/
theorem HasMaxRankLe.traceSubtype_shadowGraph_eq_shadowGraph_induce {H : Hypergraph V}
    (hr : HasMaxRankLe H 3) (X : Set V) :
    shadowGraph (Hypergraph.traceSubtype H X) = (shadowGraph H).induce X := by
  refine le_antisymm ?_ (shadowGraph_induce_le_traceSubtype_shadowGraph hr X)
  intro x y hxy
  rw [shadowGraph_adj_iff_exists_mem (HasMaxRankLe.traceSubtype hr X)] at hxy
  obtain ⟨hne, e', he', hx, hy⟩ := hxy
  obtain ⟨-, e, he, rfl⟩ := mem_traceSubtype_edgeSet_iff.mp he'
  change (shadowGraph H).Adj (x : V) (y : V)
  rw [shadowGraph_adj_iff_exists_mem hr]
  exact ⟨Subtype.coe_ne_coe.mpr hne, e, he, hx, hy⟩

/-- When `H` is `3`-uniform, the shadow graph of `traceSubtype H X` coincides with the induced
subgraph `(shadowGraph H).induce X`. -/
theorem IsUniform.traceSubtype_shadowGraph_eq_shadowGraph_induce {H : Hypergraph V}
    (hu : H.IsUniform 3) (X : Set V) :
    shadowGraph (traceSubtype H X) = (shadowGraph H).induce X :=
  HasMaxRankLe.traceSubtype_shadowGraph_eq_shadowGraph_induce (IsUniform.hasMaxRankLe hu) X

section TraceFinite

variable [Finite V]

/-- Every edge cover of `traceSubtype H X` lifts to a family `C ⊆ E(H)` covering `X ⊆ V(H)` of
cardinality at most `edgeCoverNum (traceSubtype H X)`. -/
theorem exists_finset_subset_edgeSet_cover_of_traceSubtype {H : Hypergraph V} (X : Set V)
    (hX : X ⊆ V(H)) (hcov : IsEdgeCovering H) :
    ∃ C : Finset (Set V), (C : Set (Set V)) ⊆ E(H) ∧ X ⊆ ⋃₀ (C : Set (Set V)) ∧
      C.card ≤ edgeCoverNum (traceSubtype H X) := by
  classical
  obtain ⟨C', hC', hcard'⟩ :=
    exists_isEdgeCover_card_eq_edgeCoverNum (IsEdgeCovering.traceSubtype hcov X)
  choose g hg using fun e' : Set X ↦
    show ∃ e : Set V, e' ∈ E(traceSubtype H X) → e ∈ E(H) ∧ e' = Subtype.val ⁻¹' e by
      by_cases h : e' ∈ E(traceSubtype H X)
      · obtain ⟨-, e, he, heq⟩ := mem_traceSubtype_edgeSet_iff.mp h
        exact ⟨e, fun _ ↦ ⟨he, heq⟩⟩
      · exact ⟨∅, fun h' ↦ (h h').elim⟩
  let C : Finset (Set V) := C'.image g
  refine ⟨C, fun e he ↦ ?_, fun v hvX ↦ ?_, ?_⟩
  · simp only [Finset.mem_coe, C, Finset.mem_image] at he
    obtain ⟨e', he'C', rfl⟩ := he
    exact (hg e' (hC'.1 he'C')).1
  · let x : X := ⟨v, hvX⟩
    have hxV : x ∈ V(traceSubtype H X) := hX hvX
    obtain ⟨e', he'C', hxe'⟩ := hC'.2 hxV
    refine ⟨g e', ?_, ?_⟩
    · simp only [Finset.mem_coe, C, Finset.mem_image]
      exact ⟨e', he'C', rfl⟩
    · have heq := (hg e' (hC'.1 he'C')).2
      rw [heq] at hxe'
      exact hxe'
  · exact Finset.card_image_le.trans (le_of_eq hcard')

/-- Restricted fractional weight `f_X(e') = ∑_{e ∈ E(H), e ∩ X = e'} f(e)` on `traceSubtype H X`.
-/
noncomputable def traceWeight (H : Hypergraph V) (X : Set V) (f : Set V → ℝ) (e' : Set X) : ℝ := by
  classical exact ∑ e ∈ (edgeFinset H).filter (fun e ↦ Subtype.val ⁻¹' e = e'), f e

lemma traceWeight_def (H : Hypergraph V) (X : Set V) (f : Set V → ℝ) (e' : Set X) :
    traceWeight H X f e' =
      by classical exact ∑ e ∈ (edgeFinset H).filter (fun e ↦ Subtype.val ⁻¹' e = e'), f e := rfl

/-- Nonnegativity of `traceWeight H X f` when `f` is nonnegative on `E(H)`. -/
theorem traceWeight_nonneg {H : Hypergraph V} {f : Set V → ℝ} (hf : ∀ e ∈ E(H), 0 ≤ f e)
    (X : Set V) (e' : Set X) : 0 ≤ traceWeight H X f e' := by
  classical
  rw [traceWeight_def]
  exact Finset.sum_nonneg fun e he ↦ hf e (mem_edgeFinset.mp (Finset.mem_filter.mp he).1)

private lemma sum_filter_traceSubtype_traceWeight (H : Hypergraph V) (X : Set V) (f : Set V → ℝ)
    (P : Set X → Prop) [DecidablePred P] :
    (∑ e' ∈ (edgeFinset (traceSubtype H X)).filter P, traceWeight H X f e') =
      by classical
         exact ∑ e ∈ (edgeFinset H).filter
           (fun e ↦ (e ∩ X).Nonempty ∧ P (Subtype.val ⁻¹' e)), f e := by
  classical
  have hconv : (∑ e' ∈ (edgeFinset (traceSubtype H X)).filter P, traceWeight H X f e') =
      ∑ e' ∈ (edgeFinset (traceSubtype H X)).filter P,
        ∑ e ∈ (edgeFinset H).filter (fun e ↦ Subtype.val ⁻¹' e = e'), f e :=
    Finset.sum_congr rfl fun e' _ ↦ traceWeight_def H X f e'
  rw [hconv]
  let sP : Finset (Set X) := (edgeFinset (traceSubtype H X)).filter P
  have hdisj : (sP : Set (Set X)).PairwiseDisjoint
      (fun e' : Set X ↦ (edgeFinset H).filter (fun e ↦ Subtype.val ⁻¹' e = e')) :=
    fun e₁ _ e₂ _ hne ↦ Finset.disjoint_left.mpr fun e h₁ h₂ ↦
      hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  rw [← Finset.sum_biUnion hdisj]
  congr 1
  ext e
  simp only [sP, Finset.mem_biUnion, Finset.mem_filter, mem_edgeFinset,
    mem_traceSubtype_edgeSet_iff]
  constructor
  · rintro ⟨e', ⟨⟨hne, _⟩, hPe'⟩, heE, rfl⟩
    exact ⟨heE, subtype_val_preimage_nonempty_iff.mp hne, hPe'⟩
  · rintro ⟨heE, hne, hPe⟩
    exact ⟨Subtype.val ⁻¹' e, ⟨⟨subtype_val_preimage_nonempty_iff.mpr hne, e, heE, rfl⟩, hPe⟩,
      heE, rfl⟩

/-- Vertex coverage weight under `traceWeight H X f` at `x : X` equals `vertexCoverWeight H f x.1`.
-/
@[simp, grind =]
theorem traceWeight_vertexCoverWeight_eq (H : Hypergraph V) (X : Set V) (f : Set V → ℝ) (x : X) :
    vertexCoverWeight (traceSubtype H X) (traceWeight H X f) x = vertexCoverWeight H f x.1 := by
  classical
  rw [vertexCoverWeight_def, sum_filter_traceSubtype_traceWeight, vertexCoverWeight_def]
  congr 1
  ext e
  simp only [Finset.mem_filter, Set.mem_preimage]
  exact ⟨fun ⟨heE, _, hxe⟩ ↦ ⟨heE, hxe⟩, fun ⟨heE, hxe⟩ ↦ ⟨heE, ⟨x.1, hxe, x.2⟩, hxe⟩⟩

/-- Pointwise extra coverage under `traceWeight H X f` at `x : X` equals `extraCoverAt H f x.1`.
-/
@[simp, grind =]
theorem traceWeight_extraCoverAt_eq (H : Hypergraph V) (X : Set V) (f : Set V → ℝ) (x : X) :
    extraCoverAt (traceSubtype H X) (traceWeight H X f) x = extraCoverAt H f x.1 := by
  simp only [extraCoverAt_def, traceWeight_vertexCoverWeight_eq]

/-- Restricting a fractional edge cover `f` of `H` via `traceWeight H X f` yields a fractional edge
cover of `traceSubtype H X`. -/
theorem IsFracEdgeCover.traceWeight {H : Hypergraph V} {f : Set V → ℝ}
    (hf : IsFracEdgeCover H f) (X : Set V) :
    IsFracEdgeCover (traceSubtype H X) (traceWeight H X f) :=
  ⟨fun e' _ ↦ traceWeight_nonneg hf.1 X e', fun x hx ↦ by
    rw [traceWeight_vertexCoverWeight_eq]
    exact hf.2 x.1 hx⟩

/-- Restricting an exact fractional edge cover `f` of `H` via `traceWeight H X f` yields an exact
fractional edge cover of `traceSubtype H X`. -/
theorem IsExactFracEdgeCover.traceWeight {H : Hypergraph V} {f : Set V → ℝ}
    (hf : IsExactFracEdgeCover H f) (X : Set V) :
    IsExactFracEdgeCover (traceSubtype H X) (traceWeight H X f) :=
  ⟨fun e' _ ↦ traceWeight_nonneg hf.1 X e', fun x hx ↦ by
    rw [traceWeight_vertexCoverWeight_eq]
    exact hf.2 x.1 hx⟩

/-- Total extra coverage of `traceWeight H X f` on `traceSubtype H X` equals the sum of
`extraCoverAt H f v` over `v ∈ V(H) ∩ X`. -/
theorem traceWeight_extraCover_eq (H : Hypergraph V) (X : Set V) (f : Set V → ℝ) :
    extraCover (traceSubtype H X) (traceWeight H X f) =
      by classical exact ∑ v ∈ (vertexFinset H).filter (· ∈ X), extraCoverAt H f v := by
  classical
  rw [extraCover_def]
  refine Finset.sum_bij (fun (x : X) _ ↦ (x : V)) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun v hv ↦ ?_) fun x _ ↦ traceWeight_extraCoverAt_eq H X f x
  · simp only [mem_vertexFinset, traceSubtype_vertexSet, Set.mem_ofPred_eq] at hx
    exact Finset.mem_filter.mpr ⟨mem_vertexFinset.mpr hx, x.2⟩
  · obtain ⟨hvV, hvX⟩ := Finset.mem_filter.mp hv
    refine ⟨⟨v, hvX⟩, ?_, rfl⟩
    simp only [mem_vertexFinset, traceSubtype_vertexSet, Set.mem_ofPred_eq]
    exact mem_vertexFinset.mp hvV

/-- When `H` is `3`-uniform, the low weight `|f_X|_-` on `traceSubtype H X` equals the sum of
`f(e)` over all hyperedges `e ∈ E(H)` meeting both `X` and `V \ X`. -/
theorem IsUniform.traceWeight_lowWeight_eq {H : Hypergraph V} (hu : H.IsUniform 3) (X : Set V)
    (f : Set V → ℝ) :
    lowWeight (traceSubtype H X) (traceWeight H X f) =
      by classical
         exact ∑ e ∈ (edgeFinset H).filter (fun e ↦ (e ∩ X).Nonempty ∧ (e \ X).Nonempty), f e := by
  classical
  rw [lowWeight_def, sum_filter_traceSubtype_traceWeight]
  congr 1
  ext e
  simp only [Finset.mem_filter, mem_edgeFinset, ncard_subtype_val_preimage]
  refine ⟨fun ⟨heE, hne, hcard⟩ ↦ ⟨heE, hne, ?_⟩, fun ⟨heE, hne, hsdiff⟩ ↦ ⟨heE, hne, ?_⟩⟩
  · have hadd := Set.ncard_inter_add_ncard_sdiff_eq_ncard e X (Set.toFinite e)
    have h3 := hu.ncard_eq heE
    have hpos : 0 < (e \ X).ncard := by omega
    exact (Set.ncard_pos (Set.toFinite _)).mp hpos
  · have hadd := Set.ncard_inter_add_ncard_sdiff_eq_ncard e X (Set.toFinite e)
    have h3 := hu.ncard_eq heE
    have h1 : 1 ≤ (e ∩ X).ncard := (Set.ncard_pos (Set.toFinite _)).mpr hne
    have h2 : 1 ≤ (e \ X).ncard := (Set.ncard_pos (Set.toFinite _)).mpr hsdiff
    omega

/-- When `H` has maximum rank at most `3`, the low weight `|f_X|_-` on `traceSubtype H X` splits
into the weight of `3`-edges meeting `X` in `1` or `2` vertices plus the weight of `1`- and
`2`-edges meeting `X`. -/
theorem traceWeight_lowWeight_eq {H : Hypergraph V} (hr : HasMaxRankLe H 3) (X : Set V)
    (f : Set V → ℝ) :
    lowWeight (traceSubtype H X) (traceWeight H X f) =
      by classical
         exact (∑ e ∈ (edgesOfCard H 3).filter (fun e ↦ 1 ≤ (e ∩ X).ncard ∧ (e ∩ X).ncard ≤ 2),
             f e) +
           ∑ e ∈ (edgeFinset H).filter
             (fun e ↦ (e.ncard = 1 ∨ e.ncard = 2) ∧ (e ∩ X).Nonempty), f e := by
  classical
  rw [lowWeight_def, sum_filter_traceSubtype_traceWeight]
  let s3 := (edgesOfCard H 3).filter fun e ↦ 1 ≤ (e ∩ X).ncard ∧ (e ∩ X).ncard ≤ 2
  let s12 := (edgeFinset H).filter fun e ↦ (e.ncard = 1 ∨ e.ncard = 2) ∧ (e ∩ X).Nonempty
  have hdisj : Disjoint s3 s12 := Finset.disjoint_left.mpr fun e h3 h12 ↦ by
    have hc3 := (mem_edgesOfCard.mp (Finset.mem_filter.mp h3).1).2
    have hc12 := (Finset.mem_filter.mp h12).2.1
    omega
  rw [← Finset.sum_union hdisj]
  congr 1
  ext e
  simp only [s3, s12, Finset.mem_filter, Finset.mem_union, mem_edgeFinset, mem_edgesOfCard,
    ncard_subtype_val_preimage]
  constructor
  · rintro ⟨heE, hne, hcard⟩
    have hle3 : e.ncard ≤ 3 := (hr e heE).2
    have h1 : 1 ≤ (e ∩ X).ncard := (Set.ncard_pos (Set.toFinite _)).mpr hne
    have hle_e : (e ∩ X).ncard ≤ e.ncard :=
      Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite e)
    by_cases he3 : e.ncard = 3
    · exact Or.inl ⟨⟨heE, he3⟩, h1, by omega⟩
    · exact Or.inr ⟨heE, by omega, hne⟩
  · rintro (⟨⟨heE, _⟩, h1, h2⟩ | ⟨heE, hc12, hne⟩)
    · exact ⟨heE, (Set.ncard_pos (Set.toFinite _)).mp (by omega), by omega⟩
    · have h1 : 1 ≤ (e ∩ X).ncard := (Set.ncard_pos (Set.toFinite _)).mpr hne
      have hle_e : (e ∩ X).ncard ≤ e.ncard :=
        Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite e)
      exact ⟨heE, hne, by omega⟩

end TraceFinite

end SubtypeTrace

end Hypergraph

/-! ### Section 6: `G!H` Covers -/

namespace SimpleGraph

variable {V : Type*}

/-- A *`G!H` cover* of `U : Set V` consists of a `3`-element hyperedge `e₃ ∈ E(H)` and a finite
matching `M` of edges of `G`, pairwise vertex-disjoint and disjoint from `e₃`, whose union is `U`.
-/
def IsGHCover (G : SimpleGraph V) (H : Hypergraph V) (U : Set V) (e₃ : Set V)
    (M : Finset (Sym2 V)) : Prop :=
  e₃ ∈ E(H) ∧ e₃.ncard = 3 ∧ (∀ p ∈ M, p ∈ G.edgeSet) ∧
    (∀ p ∈ M, ∀ v ∈ p, v ∉ e₃) ∧
    (M : Set (Sym2 V)).Pairwise (fun p q ↦ ∀ v, v ∈ p → v ∉ q) ∧
    (∀ v, v ∈ U ↔ v ∈ e₃ ∨ ∃ p ∈ M, v ∈ p)

lemma isGHCover_def (G : SimpleGraph V) (H : Hypergraph V) (U : Set V) (e₃ : Set V)
    (M : Finset (Sym2 V)) :
    IsGHCover G H U e₃ M ↔
      e₃ ∈ E(H) ∧ e₃.ncard = 3 ∧ (∀ p ∈ M, p ∈ G.edgeSet) ∧
        (∀ p ∈ M, ∀ v ∈ p, v ∉ e₃) ∧
        (M : Set (Sym2 V)).Pairwise (fun p q ↦ ∀ v, v ∈ p → v ∉ q) ∧
        (∀ v, v ∈ U ↔ v ∈ e₃ ∨ ∃ p ∈ M, v ∈ p) := Iff.rfl

/-- A vertex subset `U : Set V` is *`G!H` coverable* if it admits a `G!H` cover. -/
def IsGHCoverable (G : SimpleGraph V) (H : Hypergraph V) (U : Set V) : Prop :=
  ∃ e₃ M, IsGHCover G H U e₃ M

lemma isGHCoverable_def (G : SimpleGraph V) (H : Hypergraph V) (U : Set V) :
    IsGHCoverable G H U ↔ ∃ e₃ M, IsGHCover G H U e₃ M := Iff.rfl

/-- Cardinality identities for a `G!H` cover `(e₃, M)` of `U` on a finite vertex type `V`:
`2 * (M.card + 1) + 1 = U.ncard` and `M.card + 1 = (U.ncard - 1) / 2`. -/
theorem IsGHCover.card_eq [Finite V] {G : SimpleGraph V} {H : Hypergraph V} {U e₃ : Set V}
    {M : Finset (Sym2 V)} (hcov : IsGHCover G H U e₃ M) :
    2 * (M.card + 1) + 1 = U.ncard ∧ M.card + 1 = (U.ncard - 1) / 2 := by
  classical
  obtain ⟨-, hcard3, hMG, hdisj_e₃, hpair, hU⟩ := hcov
  let e₃Fin : Finset V := (Set.toFinite e₃).toFinset
  let mFin : Finset V := M.biUnion Sym2.toFinset
  have hU_eq : (Set.toFinite U).toFinset = e₃Fin ∪ mFin := by
    ext v
    simp only [Set.Finite.mem_toFinset, Finset.mem_union, e₃Fin, mFin, Finset.mem_biUnion,
      Sym2.mem_toFinset]
    exact hU v
  have hdisj : Disjoint e₃Fin mFin := Finset.disjoint_left.mpr fun v hve hvm ↦ by
    simp only [e₃Fin, Set.Finite.mem_toFinset] at hve
    simp only [mFin, Finset.mem_biUnion, Sym2.mem_toFinset] at hvm
    obtain ⟨p, hpM, hvp⟩ := hvm
    exact hdisj_e₃ p hpM v hvp hve
  have hm_pair : (M : Set (Sym2 V)).PairwiseDisjoint Sym2.toFinset := fun p hp q hq hpq ↦
    Finset.disjoint_left.mpr fun v hvp hvq ↦
      hpair hp hq hpq v (Sym2.mem_toFinset.mp hvp) (Sym2.mem_toFinset.mp hvq)
  have hm_card : mFin.card = 2 * M.card := by
    rw [Finset.card_biUnion hm_pair]
    have htwo : ∀ p ∈ M, p.toFinset.card = 2 := fun p hp ↦
      Sym2.card_toFinset_of_not_isDiag p (G.not_isDiag_of_mem_edgeSet (hMG p hp))
    rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, mul_comm]
  have hU_card : U.ncard = 3 + 2 * M.card := by
    rw [Set.ncard_eq_toFinset_card U (Set.toFinite U), hU_eq, Finset.card_union_of_disjoint hdisj,
      hm_card]
    have he₃_card : e₃Fin.card = 3 := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, hcard3]
    rw [he₃_card]
  omega

end SimpleGraph

/-! ### Section 7: Fractional Matchings, Preference Systems, and Stability -/

namespace Hypergraph

section FractionalMatchingsAndStability

variable {V : Type*}

/-- A function `f : Set V → ℝ` is a *fractional matching* in `H` if `f(e) ≥ 0` for all `e ∈ E(H)`
and `∑_{e ∋ v} f(e) ≤ 1` for all `v ∈ V(H)`. -/
def IsFracMatching [Finite V] (H : Hypergraph V) (f : Set V → ℝ) : Prop :=
  (∀ e ∈ E(H), 0 ≤ f e) ∧ ∀ v ∈ V(H), vertexCoverWeight H f v ≤ 1

lemma isFracMatching_def [Finite V] (H : Hypergraph V) (f : Set V → ℝ) :
    IsFracMatching H f ↔
      (∀ e ∈ E(H), 0 ≤ f e) ∧ ∀ v ∈ V(H), vertexCoverWeight H f v ≤ 1 := Iff.rfl

@[simp, grind =]
theorem isFracMatching_iff [Finite V] (H : Hypergraph V) (f : Set V → ℝ) :
    IsFracMatching H f ↔
      (∀ e ∈ E(H), 0 ≤ f e) ∧ ∀ v ∈ V(H), vertexCoverWeight H f v ≤ 1 := Iff.rfl

/-- The set of vertices in `V(H)` *saturated* by `f`, i.e., satisfying `∑_{e ∋ v} f(e) = 1`. -/
def saturatedVerts [Finite V] (H : Hypergraph V) (f : Set V → ℝ) : Set V :=
  {v ∈ V(H) | vertexCoverWeight H f v = 1}

lemma saturatedVerts_def [Finite V] (H : Hypergraph V) (f : Set V → ℝ) :
    saturatedVerts H f = {v ∈ V(H) | vertexCoverWeight H f v = 1} := rfl

@[simp, grind =]
theorem mem_saturatedVerts_iff [Finite V] {H : Hypergraph V} {f : Set V → ℝ} {v : V} :
    v ∈ saturatedVerts H f ↔ v ∈ V(H) ∧ vertexCoverWeight H f v = 1 := Iff.rfl

/-- An edge family `S ⊆ E(H)` *dominates* a hyperedge `e ∈ E(H)` at a vertex `v ∈ e` under a
preference system `pref` (where `e ≤ e'` denotes `e' ⪰_v e`) if some `e' ∈ S` contains `v` and
satisfies `e ≤ e'` in `pref v`. -/
def EdgeSetDominatesAt (H : Hypergraph V)
    (pref : ∀ v : V, LinearOrder {e : Set V // e ∈ E(H) ∧ v ∈ e})
    (S : Set (Set V)) (e : Set V) (he : e ∈ E(H)) (v : V) (hv : v ∈ e) : Prop :=
  ∃ (e' : Set V) (he' : e' ∈ E(H)) (hv' : v ∈ e'),
    e' ∈ S ∧ (pref v).le ⟨e, he, hv⟩ ⟨e', he', hv'⟩

lemma edgeSetDominatesAt_def (H : Hypergraph V)
    (pref : ∀ v : V, LinearOrder {e : Set V // e ∈ E(H) ∧ v ∈ e})
    (S : Set (Set V)) (e : Set V) (he : e ∈ E(H)) (v : V) (hv : v ∈ e) :
    EdgeSetDominatesAt H pref S e he v hv ↔
      ∃ (e' : Set V) (he' : e' ∈ E(H)) (hv' : v ∈ e'),
        e' ∈ S ∧ (pref v).le ⟨e, he, hv⟩ ⟨e', he', hv'⟩ := Iff.rfl

/-- An edge set `S : Set (Set V)` is *stable* for `(H, pref)` if `S ⊆ E(H)` and every hyperedge
`e ∈ E(H)` is dominated by `S` at some vertex `v ∈ e`. -/
def IsStableEdgeSet (H : Hypergraph V)
    (pref : ∀ v : V, LinearOrder {e : Set V // e ∈ E(H) ∧ v ∈ e})
    (S : Set (Set V)) : Prop :=
  S ⊆ E(H) ∧ ∀ (e : Set V) (he : e ∈ E(H)), ∃ (v : V) (hv : v ∈ e),
    EdgeSetDominatesAt H pref S e he v hv

lemma isStableEdgeSet_def (H : Hypergraph V)
    (pref : ∀ v : V, LinearOrder {e : Set V // e ∈ E(H) ∧ v ∈ e})
    (S : Set (Set V)) :
    IsStableEdgeSet H pref S ↔
      S ⊆ E(H) ∧ ∀ (e : Set V) (he : e ∈ E(H)), ∃ (v : V) (hv : v ∈ e),
        EdgeSetDominatesAt H pref S e he v hv := Iff.rfl

/-- A fractional matching `f` *dominates* a hyperedge `e ∈ E(H)` at a vertex `v ∈ e` under `pref`
if the weights of hyperedges incident to `v` weakly preferred to `e` by `v` sum to `1`. -/
def FracMatchingDominatesAt [Finite V] (H : Hypergraph V)
    (pref : ∀ v : V, LinearOrder {e : Set V // e ∈ E(H) ∧ v ∈ e})
    (f : Set V → ℝ) (e : Set V) (he : e ∈ E(H)) (v : V) (hv : v ∈ e) : Prop :=
  by classical
     exact ∑ e' ∈ (edgeFinset H).filter (fun e' ↦ ∃ (he' : e' ∈ E(H)) (hv' : v ∈ e'),
       (pref v).le ⟨e, he, hv⟩ ⟨e', he', hv'⟩), f e' = 1

lemma fracMatchingDominatesAt_def [Finite V] (H : Hypergraph V)
    (pref : ∀ v : V, LinearOrder {e : Set V // e ∈ E(H) ∧ v ∈ e})
    (f : Set V → ℝ) (e : Set V) (he : e ∈ E(H)) (v : V) (hv : v ∈ e) :
    FracMatchingDominatesAt H pref f e he v hv ↔
      by classical
         exact ∑ e' ∈ (edgeFinset H).filter (fun e' ↦ ∃ (he' : e' ∈ E(H)) (hv' : v ∈ e'),
           (pref v).le ⟨e, he, hv⟩ ⟨e', he', hv'⟩), f e' = 1 := Iff.rfl

/-- A function `f : Set V → ℝ` is a *stable fractional matching* for `(H, pref)` if `f` is a
fractional matching and dominates every hyperedge `e ∈ E(H)` at some vertex `v ∈ e`. -/
def IsStableFracMatching [Finite V] (H : Hypergraph V)
    (pref : ∀ v : V, LinearOrder {e : Set V // e ∈ E(H) ∧ v ∈ e})
    (f : Set V → ℝ) : Prop :=
  IsFracMatching H f ∧ ∀ (e : Set V) (he : e ∈ E(H)), ∃ (v : V) (hv : v ∈ e),
    FracMatchingDominatesAt H pref f e he v hv

lemma isStableFracMatching_def [Finite V] (H : Hypergraph V)
    (pref : ∀ v : V, LinearOrder {e : Set V // e ∈ E(H) ∧ v ∈ e})
    (f : Set V → ℝ) :
    IsStableFracMatching H pref f ↔
      IsFracMatching H f ∧ ∀ (e : Set V) (he : e ∈ E(H)), ∃ (v : V) (hv : v ∈ e),
        FracMatchingDominatesAt H pref f e he v hv := Iff.rfl

/-- If a fractional matching `f` dominates `e` at `v`, then `v` is saturated by `f`. -/
theorem FracMatchingDominatesAt.mem_saturatedVerts [Finite V] {H : Hypergraph V}
    {pref : ∀ v : V, LinearOrder {e : Set V // e ∈ E(H) ∧ v ∈ e}}
    {f : Set V → ℝ} {e : Set V} {he : e ∈ E(H)} {v : V} {hv : v ∈ e}
    (hf : IsFracMatching H f) (hdom : FracMatchingDominatesAt H pref f e he v hv) :
    v ∈ saturatedVerts H f := by
  classical
  have hvV : v ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet he hv
  refine ⟨hvV, le_antisymm (hf.2 v hvV) ?_⟩
  rw [fracMatchingDominatesAt_def] at hdom
  rw [← hdom, vertexCoverWeight_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun e' he' ↦ ?_) fun e' he' _ ↦
    hf.1 e' (mem_edgeFinset.mp (Finset.mem_filter.mp he').1)
  obtain ⟨he'E, -, hv', -⟩ := Finset.mem_filter.mp he'
  exact Finset.mem_filter.mpr ⟨he'E, hv'⟩

/-- If a fractional matching `f` dominates `e` at `v`, then every hyperedge `e' ∈ E(H)` incident to
`v` with positive weight `0 < f e'` is weakly preferred to `e` by `v`. -/
theorem FracMatchingDominatesAt.le_of_pos [Finite V] {H : Hypergraph V}
    {pref : ∀ v : V, LinearOrder {e : Set V // e ∈ E(H) ∧ v ∈ e}}
    {f : Set V → ℝ} {e : Set V} {he : e ∈ E(H)} {v : V} {hv : v ∈ e}
    (hf : IsFracMatching H f) (hdom : FracMatchingDominatesAt H pref f e he v hv)
    {e' : Set V} (he' : e' ∈ E(H)) (hv' : v ∈ e') (hpos : 0 < f e') :
    (pref v).le ⟨e, he, hv⟩ ⟨e', he', hv'⟩ := by
  classical
  let s := (edgeFinset H).filter (fun e' ↦ v ∈ e')
  let t := (edgeFinset H).filter (fun e' ↦
    ∃ (he' : e' ∈ E(H)) (hv' : v ∈ e'), (pref v).le ⟨e, he, hv⟩ ⟨e', he', hv'⟩)
  have hts : t ⊆ s := fun x hx ↦ by
    obtain ⟨hxE, -, hvx, -⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hxE, hvx⟩
  have hsat : vertexCoverWeight H f v = 1 :=
    (FracMatchingDominatesAt.mem_saturatedVerts hf hdom).2
  have hdom' : ∑ x ∈ t, f x = 1 := by simpa [t, fracMatchingDominatesAt_def] using hdom
  have hdiff : ∑ x ∈ s \ t, f x = 0 := by
    have hadd := Finset.sum_sdiff hts (f := f)
    have hs_eq : ∑ x ∈ s, f x = 1 := by simpa [s, vertexCoverWeight_def] using hsat
    linarith
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun x hx ↦
    hf.1 x (mem_edgeFinset.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1)).mp hdiff
  by_contra hnot
  have he's : e' ∈ s := Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr he', hv'⟩
  have he'nt : e' ∉ t := fun ht ↦ by
    obtain ⟨-, _, _, hle⟩ := Finset.mem_filter.mp ht
    exact hnot hle
  have hfe'0 : f e' = 0 := hzero e' (Finset.mem_sdiff.mpr ⟨he's, he'nt⟩)
  linarith

end FractionalMatchingsAndStability

end Hypergraph

end Papers.arxiv_2606_16921
