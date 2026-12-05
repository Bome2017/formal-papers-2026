module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: You Lu, Jingru Zhao, Li Zhang, "Vizing's
   theorem for signed multigraphs", arXiv:2609.33108, https://arxiv.org/abs/2609.33108. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_33108.ExtensionLemmaTwo
public import TauCeti.Combinatorics.Graph.LineGraph

/-!
# Vizing's Theorem for Signed Multigraphs (Section 3 and Section 1 Reductions)

This module proves Section 3 of `arXiv:2609.33108`:

* `maxMultiplicity_eq_sSup_ne`: for loopless multigraphs, `G.maxMultiplicity` coincides with
  `\max\{\mu_G(u, v) : u, v \in V(G), u \neq v\}`.
* `even_bound_coloring`: every finite loopless signed multigraph `Σ`
  admits a zero-free `q(G)`-edge-coloring, where `q(G) = ceilEvenBound G`.
* `independent_maxDegree_coloring`: if `E(G) ≠ ∅`, `V_Δ(G)` is an
  independent set, and `Δ(G) + μ(G)` is odd, then `Σ` admits a zero-free
  `(Δ(G) + μ(G) - 1)`-edge-coloring.
* `vizing_signed_multigraph`: every finite loopless signed multigraph `Σ`
  satisfies `χ'(Σ) ≤ Δ(G) + μ(G)`.
* Section 1 specializations: the correspondence between signed `k`-edge-colorings of all-negative
  signed multigraphs and proper `Graph.EdgeColoring (Fin k)` edge colorings, recovering Vizing's
  multigraph theorem (`all_neg_vizing_multigraph`) and Behr's simple-graph theorem
  (`behr_signed_simple_graph`).
-/

@[expose] public section

open Finset Set
open scoped Graph

universe u v

namespace Papers.arxiv_2609_33108

section MainProofs

variable {α : Type u} {β : Type v}

/-- On a loopless multigraph, `G.maxMultiplicity` equals the supremum of `G.edgeMultiplicity u v`
over distinct vertices `u ≠ v` in `V(G)`. -/
theorem maxMultiplicity_eq_sSup_ne (G : Graph α β) [G.Loopless] :
    G.maxMultiplicity =
      sSup ((fun p : α × α ↦ G.edgeMultiplicity p.1 p.2) ''
        {p ∈ V(G) ×ˢ V(G) | p.1 ≠ p.2}) := by
  have hsub :
      (fun p : α × α ↦ G.edgeMultiplicity p.1 p.2) '' {p ∈ V(G) ×ˢ V(G) | p.1 ≠ p.2} ⊆
        (fun p : α × α ↦ G.edgeMultiplicity p.1 p.2) '' (V(G) ×ˢ V(G)) :=
    Set.image_mono fun _ hp ↦ hp.1
  by_cases hfin : ((fun p : α × α ↦ G.edgeMultiplicity p.1 p.2) '' (V(G) ×ˢ V(G))).Nonempty
  · by_cases hbdd : BddAbove ((fun p : α × α ↦ G.edgeMultiplicity p.1 p.2) '' (V(G) ×ˢ V(G)))
    · refine le_antisymm ?_ ?_
      · refine csSup_le hfin ?_
        rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
        by_cases hxy : x = y
        · subst hxy
          change G.edgeMultiplicity x x ≤ _
          rw [G.edgeMultiplicity_self_eq_zero]
          exact Nat.zero_le _
        · exact le_csSup (hbdd.mono hsub) ⟨(x, y), ⟨⟨hx, hy⟩, hxy⟩, rfl⟩
      · by_cases hne2 :
            ((fun p : α × α ↦ G.edgeMultiplicity p.1 p.2) ''
              {p ∈ V(G) ×ˢ V(G) | p.1 ≠ p.2}).Nonempty
        · exact csSup_le_csSup hbdd hne2 hsub
        · rw [Set.not_nonempty_iff_eq_empty.mp hne2, csSup_empty]
          exact Nat.zero_le _
    · have hbdd2 :
          ¬ BddAbove ((fun p : α × α ↦ G.edgeMultiplicity p.1 p.2) ''
            {p ∈ V(G) ×ˢ V(G) | p.1 ≠ p.2}) := by
        intro hb2
        obtain ⟨M, hM⟩ := hb2
        refine hbdd ⟨M, ?_⟩
        rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
        by_cases hxy : x = y
        · subst hxy
          change G.edgeMultiplicity x x ≤ M
          rw [G.edgeMultiplicity_self_eq_zero]
          exact Nat.zero_le _
        · exact hM ⟨(x, y), ⟨⟨hx, hy⟩, hxy⟩, rfl⟩
      rw [G.maxMultiplicity_def, Nat.sSup_of_not_bddAbove hbdd, Nat.sSup_of_not_bddAbove hbdd2]
  · have h2 :
        (fun p : α × α ↦ G.edgeMultiplicity p.1 p.2) ''
          {p ∈ V(G) ×ˢ V(G) | p.1 ≠ p.2} = ∅ :=
      Set.eq_empty_of_subset hsub (Set.not_nonempty_iff_eq_empty.mp hfin)
    rw [G.maxMultiplicity_def, Set.not_nonempty_iff_eq_empty.mp hfin, h2]

private lemma maxMultiplicity_ofLE {H G : Graph α β} [Finite V(G)] [Finite E(G)] (hHG : H ≤ G) :
    H.maxMultiplicity ≤ G.maxMultiplicity := by
  have _ : Finite V(H) := Set.finite_coe_iff.mpr
    ((Set.finite_coe_iff.mp inferInstance).subset hHG.vertexSet_mono)
  rw [H.maxMultiplicity_le_iff]
  intro x _ y _
  exact (Graph.edgeMultiplicity_mono hHG (Set.finite_coe_iff.mp inferInstance) x y).trans
    (G.edgeMultiplicity_le_maxMultiplicity x y)

private lemma exists_mem_maxDegreeVertices {G : Graph α β} [Finite V(G)]
    (hne : E(G).Nonempty) : (maxDegreeVertices G).Nonempty := by
  obtain ⟨e, he⟩ := hne
  obtain ⟨x₀, _, hx₀⟩ := G.exists_isLink_of_mem_edgeSet he
  have himg_ne : (G.incidenceCount '' V(G)).Nonempty := ⟨G.incidenceCount x₀, x₀, hx₀.left_mem, rfl⟩
  have himg_fin : (G.incidenceCount '' V(G)).Finite :=
    (Set.finite_coe_iff.mp inferInstance).image G.incidenceCount
  have hmem : sSup (G.incidenceCount '' V(G)) ∈ G.incidenceCount '' V(G) :=
    Nat.sSup_mem himg_ne himg_fin.bddAbove
  obtain ⟨v, hv, hv_eq⟩ := hmem
  exact ⟨v, mem_maxDegreeVertices_iff.mpr ⟨hv, hv_eq⟩⟩

private lemma one_le_maxIncidenceCount_and_maxMultiplicity {G : Graph α β}
    [Finite V(G)] [Finite E(G)] (hne : E(G).Nonempty) :
    1 ≤ G.maxIncidenceCount ∧ 1 ≤ G.maxMultiplicity := by
  obtain ⟨e, he⟩ := hne
  obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
  have h1 : 1 ≤ G.incidenceCount x := by
    rw [G.incidenceCount_def]
    exact (Set.ncard_pos (G.finite_incidenceSet x)).mpr ⟨e, hxy.inc_left⟩
  have h2 : 1 ≤ G.edgeMultiplicity x y := by
    rw [G.edgeMultiplicity_def]
    exact (Set.ncard_pos (G.finite_linkEdgeSet (Set.finite_coe_iff.mp inferInstance) x y)).mpr
      ⟨e, (G.mem_linkEdgeSet_iff x y e).mpr hxy⟩
  exact ⟨h1.trans (G.incidenceCount_le_maxIncidenceCount x),
    h2.trans (G.edgeMultiplicity_le_maxMultiplicity x y)⟩

private lemma incidenceCount_deleteEdges_lt_of_inc {G : Graph α β} [Finite E(G)]
    {F : Set β} {u : α} {e : β} (heF : e ∈ F) (hinc : G.Inc e u) :
    (G.deleteEdges F).incidenceCount u < G.incidenceCount u := by
  have hfin : (G.incidenceSet u).Finite := G.finite_incidenceSet u
  have hadd := G.incidenceCount_deleteEdges_add_ncard_inter F u hfin
  have hpos : 0 < (G.incidenceSet u ∩ F).ncard :=
    (Set.ncard_pos (hfin.subset Set.inter_subset_left)).mpr ⟨e, hinc, heF⟩
  omega

/-- Lemma `\label{le:evenbound}` (`even_bound_coloring`): let `Σ = (G, σ)` be a finite loopless
signed multigraph and let `q(G) = 2 ⌈(Δ(G) + μ(G)) / 2⌉`. Then `Σ` admits a zero-free
`q(G)`-edge-coloring. -/
theorem even_bound_coloring (Sg : SignedGraph α β) [Sg.graph.Loopless]
    [Finite V(Sg.graph)] [Finite E(Sg.graph)] :
    ∃ γ, IsZeroFreeSignedEdgeColoring Sg (ceilEvenBound Sg.graph) γ := by
  suffices h : ∀ (n : ℕ) (Sg' : SignedGraph α β) [Sg'.graph.Loopless]
      [Finite V(Sg'.graph)] [Finite E(Sg'.graph)],
      E(Sg'.graph).ncard = n →
      ∃ γ, IsZeroFreeSignedEdgeColoring Sg' (ceilEvenBound Sg'.graph) γ by
    exact h E(Sg.graph).ncard Sg rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro Sg' _ _ _ hcard
    by_cases hne : E(Sg'.graph).Nonempty
    · obtain ⟨e₀, he₀⟩ := hne
      obtain ⟨u, v₀, hlink₀⟩ := Sg'.graph.exists_isLink_of_mem_edgeSet he₀
      let Sg₀ := Sg'.deleteEdges {e₀}
      have _ : Sg₀.graph.Loopless := by
        dsimp only [Sg₀]
        rw [SignedGraph.graph_deleteEdges]
        exact ‹Sg'.graph.Loopless›.anti Graph.deleteEdges_le
      have _ : Finite V(Sg₀.graph) := by
        dsimp only [Sg₀]
        rw [SignedGraph.graph_deleteEdges, Graph.vertexSet_deleteEdges]
        infer_instance
      have _ : Finite E(Sg₀.graph) := finite_edgeSet_deleteEdges {e₀}
      have hcard_lt : E(Sg₀.graph).ncard < n := by
        rw [← hcard]
        dsimp only [Sg₀]
        rw [SignedGraph.graph_deleteEdges, Graph.edgeSet_deleteEdges]
        exact Set.ncard_sdiff_singleton_lt_of_mem he₀ (Set.finite_coe_iff.mp inferInstance)
      obtain ⟨γ₀, hγ₀⟩ := ih E(Sg₀.graph).ncard hcard_lt Sg₀ rfl
      have hq_mono : ceilEvenBound Sg₀.graph ≤ ceilEvenBound Sg'.graph := by
        dsimp only [Sg₀]
        rw [SignedGraph.graph_deleteEdges]
        exact ceilEvenBound_mono Graph.deleteEdges_le
      have hγ₀_lift : IsZeroFreeSignedEdgeColoring Sg₀ (ceilEvenBound Sg'.graph) γ₀ :=
        hγ₀.of_le (even_ceilEvenBound Sg'.graph) hq_mono
      have hk_pos : 0 < ceilEvenBound Sg'.graph := by
        have h2 := two_le_ceilEvenBound_of_nonempty_edgeSet Sg'.graph ⟨e₀, he₀⟩
        omega
      have hle_q := le_ceilEvenBound Sg'.graph
      have hdeg_u : Sg'.graph.incidenceCount u ≤ ceilEvenBound Sg'.graph := by
        have h1 := Sg'.graph.incidenceCount_le_maxIncidenceCount u
        omega
      have hdeg_nbhd : ∀ v, Sg'.graph.Adj u v →
          Sg'.graph.incidenceCount v + Sg'.graph.edgeMultiplicity u v ≤
            ceilEvenBound Sg'.graph := by
        intro v _
        have h1 := Sg'.graph.incidenceCount_le_maxIncidenceCount v
        have h2 := Sg'.graph.edgeMultiplicity_le_maxMultiplicity u v
        omega
      exact extension_corollary hk_pos (even_ceilEvenBound Sg'.graph) hlink₀
        ⟨γ₀, hγ₀_lift⟩ hdeg_u hdeg_nbhd
    · have hemp : E(Sg'.graph) = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      obtain ⟨γ₀, hγ₀⟩ := exists_isZeroFreeSignedEdgeColoring_zero_of_edgeSet_eq_empty Sg' hemp
      exact ⟨γ₀, hγ₀.of_le (even_ceilEvenBound Sg'.graph) (Nat.zero_le _)⟩

/-- Lemma `\label{le:independent}` (`independent_maxDegree_coloring`): let `Σ = (G, σ)` be a
finite loopless signed multigraph with `E(G) ≠ ∅`. Suppose that `V_Δ(G)` is an independent set in
`G` and `Δ(G) + μ(G) - 1` is even (equivalently, `Δ(G) + μ(G)` is odd). Then `Σ` admits a
zero-free `(Δ(G) + μ(G) - 1)`-edge-coloring. -/
theorem independent_maxDegree_coloring (Sg : SignedGraph α β) [Sg.graph.Loopless]
    [Finite V(Sg.graph)] [Finite E(Sg.graph)]
    (hne : E(Sg.graph).Nonempty)
    (hindep : IsIndependentVertexSet Sg.graph (maxDegreeVertices Sg.graph))
    (heven : Even (Sg.graph.maxIncidenceCount + Sg.graph.maxMultiplicity - 1)) :
    ∃ γ, IsZeroFreeSignedEdgeColoring Sg
      (Sg.graph.maxIncidenceCount + Sg.graph.maxMultiplicity - 1) γ := by
  suffices h : ∀ (m : ℕ) (Sg' : SignedGraph α β) [Sg'.graph.Loopless]
      [Finite V(Sg'.graph)] [Finite E(Sg'.graph)],
      (maxDegreeVertices Sg'.graph).ncard = m →
      E(Sg'.graph).Nonempty →
      IsIndependentVertexSet Sg'.graph (maxDegreeVertices Sg'.graph) →
      Even (Sg'.graph.maxIncidenceCount + Sg'.graph.maxMultiplicity - 1) →
      ∃ γ, IsZeroFreeSignedEdgeColoring Sg'
        (Sg'.graph.maxIncidenceCount + Sg'.graph.maxMultiplicity - 1) γ by
    exact h (maxDegreeVertices Sg.graph).ncard Sg rfl hne hindep heven
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro Sg' _ _ _ hcard hne' hindep' heven'
    set k := Sg'.graph.maxIncidenceCount + Sg'.graph.maxMultiplicity - 1
    obtain ⟨hΔ_pos, hμ_pos⟩ := one_le_maxIncidenceCount_and_maxMultiplicity hne'
    have hk_ge_two : 2 ≤ k := by
      obtain ⟨r, hr⟩ := heven'
      dsimp only [k] at hr ⊢
      omega
    have hk_pos : 0 < k := by omega
    obtain ⟨u, hu_max⟩ := exists_mem_maxDegreeVertices hne'
    have hu_deg : Sg'.graph.incidenceCount u = Sg'.graph.maxIncidenceCount :=
      (mem_maxDegreeVertices_iff.mp hu_max).2
    have hu_inc_ne : (Sg'.graph.incidenceSet u).Nonempty := by
      rw [← Set.ncard_pos (Sg'.graph.finite_incidenceSet u), ← Sg'.graph.incidenceCount_def]
      omega
    obtain ⟨e₀, he₀_inc⟩ := hu_inc_ne
    obtain ⟨v₀, hlink₀⟩ := he₀_inc
    let Sg₀ := Sg'.deleteEdges {e₀}
    have _ : Sg₀.graph.Loopless := by
      dsimp only [Sg₀]
      rw [SignedGraph.graph_deleteEdges]
      exact ‹Sg'.graph.Loopless›.anti Graph.deleteEdges_le
    have _ : Finite V(Sg₀.graph) := by
      dsimp only [Sg₀]
      rw [SignedGraph.graph_deleteEdges, Graph.vertexSet_deleteEdges]
      infer_instance
    have _ : Finite E(Sg₀.graph) := finite_edgeSet_deleteEdges {e₀}
    have hΔ_le : Sg₀.graph.maxIncidenceCount ≤ Sg'.graph.maxIncidenceCount := by
      dsimp only [Sg₀]
      rw [SignedGraph.graph_deleteEdges]
      exact Graph.maxIncidenceCount_ofLE Graph.deleteEdges_le
    have hμ_le : Sg₀.graph.maxMultiplicity ≤ Sg'.graph.maxMultiplicity := by
      dsimp only [Sg₀]
      rw [SignedGraph.graph_deleteEdges]
      exact maxMultiplicity_ofLE Graph.deleteEdges_le
    have hcol₀ : ∃ γ₀, IsZeroFreeSignedEdgeColoring Sg₀ k γ₀ := by
      by_cases hsum_le : Sg₀.graph.maxIncidenceCount + Sg₀.graph.maxMultiplicity ≤ k
      · obtain ⟨γ₀, hγ₀⟩ := even_bound_coloring Sg₀
        exact ⟨γ₀, hγ₀.of_le heven' (ceilEvenBound_le_of_even Sg₀.graph heven' hsum_le)⟩
      · have hΔ_eq : Sg₀.graph.maxIncidenceCount = Sg'.graph.maxIncidenceCount := by
          dsimp only [k] at hsum_le; omega
        have hμ_eq : Sg₀.graph.maxMultiplicity = Sg'.graph.maxMultiplicity := by
          dsimp only [k] at hsum_le; omega
        have hk_eq : Sg₀.graph.maxIncidenceCount + Sg₀.graph.maxMultiplicity - 1 = k := by
          rw [hΔ_eq, hμ_eq]
        have hne₀ : E(Sg₀.graph).Nonempty := by
          by_contra hemp₀
          rw [Set.not_nonempty_iff_eq_empty] at hemp₀
          have h0 : Sg₀.graph.maxMultiplicity = 0 := by
            refine Nat.eq_zero_of_le_zero (Sg₀.graph.maxMultiplicity_le_iff.mpr fun x _ y _ ↦ ?_)
            rw [Sg₀.graph.edgeMultiplicity_def, show Sg₀.graph.linkEdgeSet x y = ∅ by
              ext f; simp only [Graph.mem_linkEdgeSet_iff, Set.mem_empty_iff_false, iff_false]
              exact fun hl ↦ by
                have hm := hl.edge_mem; rw [hemp₀] at hm; exact hm, Set.ncard_empty]
          omega
        have hu_deg_lt : Sg₀.graph.incidenceCount u < Sg'.graph.maxIncidenceCount := by
          rw [← hu_deg]
          dsimp only [Sg₀]
          rw [SignedGraph.graph_deleteEdges]
          exact incidenceCount_deleteEdges_lt_of_inc (Set.mem_singleton e₀) hlink₀.inc_left
        have hsub_max : maxDegreeVertices Sg₀.graph ⊆ maxDegreeVertices Sg'.graph := by
          intro x hx
          obtain ⟨hx0, hx_deg⟩ := mem_maxDegreeVertices_iff.mp hx
          have hxV : x ∈ V(Sg'.graph) := by
            dsimp only [Sg₀] at hx0
            rwa [SignedGraph.graph_deleteEdges, Graph.vertexSet_deleteEdges] at hx0
          have hle_x : Sg₀.graph.incidenceCount x ≤ Sg'.graph.incidenceCount x := by
            dsimp only [Sg₀]
            rw [SignedGraph.graph_deleteEdges, Graph.incidenceCount_deleteEdges,
              Sg'.graph.incidenceCount_def]
            exact Set.ncard_le_ncard Set.sdiff_subset (Sg'.graph.finite_incidenceSet x)
          have hle_max := Sg'.graph.incidenceCount_le_maxIncidenceCount x
          exact mem_maxDegreeVertices_iff.mpr ⟨hxV, by omega⟩
        have hu_not_max₀ : u ∉ maxDegreeVertices Sg₀.graph := by
          intro hu₀
          have := (mem_maxDegreeVertices_iff.mp hu₀).2
          omega
        have hssub : maxDegreeVertices Sg₀.graph ⊂ maxDegreeVertices Sg'.graph :=
          ⟨hsub_max, fun hsup ↦ hu_not_max₀ (hsup hu_max)⟩
        have hfin_max : (maxDegreeVertices Sg'.graph).Finite :=
          (Set.finite_coe_iff.mp inferInstance).subset fun _ hx ↦
            (mem_maxDegreeVertices_iff.mp hx).1
        have hcard_lt : (maxDegreeVertices Sg₀.graph).ncard < m := by
          rw [← hcard]
          exact Set.ncard_lt_ncard hssub hfin_max
        have hindep₀ : IsIndependentVertexSet Sg₀.graph (maxDegreeVertices Sg₀.graph) := by
          rw [isIndependentVertexSet_def]
          intro e x y hl hx hy
          have hl' : Sg'.graph.IsLink e x y := by
            dsimp only [Sg₀] at hl
            rw [SignedGraph.graph_deleteEdges, Graph.deleteEdges_isLink] at hl
            exact hl.1
          exact (isIndependentVertexSet_def Sg'.graph _).mp hindep' hl'
            (hsub_max hx) (hsub_max hy)
        have heven₀ : Even (Sg₀.graph.maxIncidenceCount + Sg₀.graph.maxMultiplicity - 1) := by
          rwa [hk_eq]
        obtain ⟨γ₀, hγ₀⟩ := ih (maxDegreeVertices Sg₀.graph).ncard hcard_lt Sg₀ rfl
          hne₀ hindep₀ heven₀
        rw [hk_eq] at hγ₀
        exact ⟨γ₀, hγ₀⟩
    have hdeg_u : Sg'.graph.incidenceCount u ≤ k := by
      dsimp only [k]
      omega
    have hdeg_nbhd : ∀ v, Sg'.graph.Adj u v →
        Sg'.graph.incidenceCount v + Sg'.graph.edgeMultiplicity u v ≤ k := by
      intro v hadj
      obtain ⟨e, hl⟩ := hadj
      have hv_not_max : v ∉ maxDegreeVertices Sg'.graph :=
        fun hv_max ↦ (isIndependentVertexSet_def Sg'.graph _).mp hindep' hl hu_max hv_max
      have hv_lt : Sg'.graph.incidenceCount v < Sg'.graph.maxIncidenceCount := by
        have hle := Sg'.graph.incidenceCount_le_maxIncidenceCount v
        by_contra hge
        have heq : Sg'.graph.incidenceCount v = Sg'.graph.maxIncidenceCount := by omega
        exact hv_not_max (mem_maxDegreeVertices_iff.mpr ⟨hl.right_mem, heq⟩)
      have hμ_v := Sg'.graph.edgeMultiplicity_le_maxMultiplicity u v
      dsimp only [k]
      omega
    exact extension_corollary hk_pos heven' hlink₀ hcol₀ hdeg_u hdeg_nbhd

/-- Maximal matching existence on any finite-edge multigraph: there exists a matching `M` such that
no edge outside `M` can be added while preserving `Graph.IsMatching`. -/
private lemma exists_maximal_matching (G : Graph α β) [Finite E(G)] :
    ∃ M : Set E(G), G.IsMatching M ∧ ∀ e : E(G), e ∉ M → ¬ G.IsMatching (insert e M) := by
  classical
  let S : Set ℕ := (fun M : Set E(G) ↦ M.ncard) '' {M : Set E(G) | G.IsMatching M}
  have hS_ne : S.Nonempty := ⟨(∅ : Set E(G)).ncard, ∅, G.isMatching_empty, rfl⟩
  have hS_bdd : BddAbove S := ⟨(Set.univ : Set E(G)).ncard, by
    rintro _ ⟨M, _, rfl⟩
    exact Set.ncard_le_ncard (Set.subset_univ M) (Set.toFinite _)⟩
  obtain ⟨M, hM, hM_card⟩ := Nat.sSup_mem hS_ne hS_bdd
  refine ⟨M, hM, fun e he hins ↦ ?_⟩
  have hle : (insert e M).ncard ≤ sSup S := le_csSup hS_bdd ⟨insert e M, hins, rfl⟩
  have hlt : M.ncard < (insert e M).ncard := by
    rw [Set.ncard_insert_of_notMem he (Set.toFinite M)]
    omega
  exact lt_irrefl M.ncard (hlt.trans_le (hle.trans_eq hM_card.symm))

/-- Theorem `\label{th:main}` (`vizing_signed_multigraph`): every finite loopless signed multigraph
`Σ = (G, σ)` satisfies `χ'(Σ) ≤ Δ(G) + μ(G)`. -/
theorem vizing_signed_multigraph (Sg : SignedGraph α β) [Sg.graph.Loopless]
    [Finite V(Sg.graph)] [Finite E(Sg.graph)] :
    chromaticIndex Sg ≤ Sg.graph.maxIncidenceCount + Sg.graph.maxMultiplicity := by
  by_cases hne : E(Sg.graph).Nonempty
  · set bnd := Sg.graph.maxIncidenceCount + Sg.graph.maxMultiplicity
    by_cases heven_bnd : Even bnd
    · obtain ⟨γ, hγ⟩ := even_bound_coloring Sg
      have hq_le : ceilEvenBound Sg.graph ≤ bnd :=
        ceilEvenBound_le_of_even Sg.graph heven_bnd le_rfl
      exact (chromaticIndex_le_of_isSignedEdgeColoring hγ.coloring).trans hq_le
    · obtain ⟨hΔ_pos, hμ_pos⟩ := one_le_maxIncidenceCount_and_maxMultiplicity hne
      set k := bnd - 1
      have hk_even : Even k := by
        rcases Nat.even_or_odd bnd with he | ⟨r, hr⟩
        · exact (heven_bnd he).elim
        · refine ⟨r, ?_⟩
          dsimp only [k]
          omega
      have hk_succ : k + 1 = bnd := by dsimp only [k, bnd]; omega
      let G' := Sg.graph.induce (maxDegreeVertices Sg.graph)
      have hG'_le : G' ≤ Sg.graph :=
        Graph.induce_le fun _ hx ↦ (mem_maxDegreeVertices_iff.mp hx).1
      have _ : G'.Loopless := ‹Sg.graph.Loopless›.anti hG'_le
      have _ : Finite E(G') := Set.Finite.to_subtype
        ((Set.finite_coe_iff.mp inferInstance).subset hG'_le.edgeSet_mono)
      obtain ⟨M, hM, hM_max⟩ := exists_maximal_matching G'
      let M_G : Set E(Sg.graph) := Set.inclusion hG'_le.edgeSet_mono '' M
      have hMG_match : Sg.graph.IsMatching M_G := hM.image_inclusion hG'_le
      let F : Set β := Subtype.val '' M_G
      have hF_sub : F ⊆ E(Sg.graph) := by
        rintro _ ⟨e, _, rfl⟩
        exact e.2
      have hpre_F : {e : E(Sg.graph) | (e : β) ∈ F} = M_G := by
        ext e
        constructor
        · rintro ⟨e', he', heq⟩
          have he_eq : e' = e := Subtype.ext heq
          exact he_eq ▸ he'
        · intro he
          exact ⟨e, he, rfl⟩
      have hmatch_F : Sg.graph.IsMatching {e : E(Sg.graph) | (e : β) ∈ F} := by
        rwa [hpre_F]
      let Sg_F := Sg.deleteEdges F
      have _ : Sg_F.graph.Loopless := by
        dsimp only [Sg_F]
        rw [SignedGraph.graph_deleteEdges]
        exact ‹Sg.graph.Loopless›.anti Graph.deleteEdges_le
      have _ : Finite V(Sg_F.graph) := by
        dsimp only [Sg_F]
        rw [SignedGraph.graph_deleteEdges, Graph.vertexSet_deleteEdges]
        infer_instance
      have _ : Finite E(Sg_F.graph) := finite_edgeSet_deleteEdges F
      have hcol_F : ∃ γ₀, IsZeroFreeSignedEdgeColoring Sg_F k γ₀ := by
        by_cases hsum_le : Sg_F.graph.maxIncidenceCount + Sg_F.graph.maxMultiplicity ≤ k
        · obtain ⟨γ₀, hγ₀⟩ := even_bound_coloring Sg_F
          exact ⟨γ₀, hγ₀.of_le hk_even (ceilEvenBound_le_of_even Sg_F.graph hk_even hsum_le)⟩
        · have hΔ_le : Sg_F.graph.maxIncidenceCount ≤ Sg.graph.maxIncidenceCount := by
            dsimp only [Sg_F]
            rw [SignedGraph.graph_deleteEdges]
            exact Graph.maxIncidenceCount_ofLE Graph.deleteEdges_le
          have hμ_le : Sg_F.graph.maxMultiplicity ≤ Sg.graph.maxMultiplicity := by
            dsimp only [Sg_F]
            rw [SignedGraph.graph_deleteEdges]
            exact maxMultiplicity_ofLE Graph.deleteEdges_le
          have hΔ_eq : Sg_F.graph.maxIncidenceCount = Sg.graph.maxIncidenceCount := by
            dsimp only [k, bnd] at hsum_le; omega
          have hμ_eq : Sg_F.graph.maxMultiplicity = Sg.graph.maxMultiplicity := by
            dsimp only [k, bnd] at hsum_le; omega
          have hk_eq : Sg_F.graph.maxIncidenceCount + Sg_F.graph.maxMultiplicity - 1 = k := by
            rw [hΔ_eq, hμ_eq]
          have hne_F : E(Sg_F.graph).Nonempty := by
            by_contra hemp_F
            rw [Set.not_nonempty_iff_eq_empty] at hemp_F
            have h0 : Sg_F.graph.maxMultiplicity = 0 := by
              refine Nat.eq_zero_of_le_zero (Sg_F.graph.maxMultiplicity_le_iff.mpr fun x _ y _ ↦ ?_)
              rw [Sg_F.graph.edgeMultiplicity_def, show Sg_F.graph.linkEdgeSet x y = ∅ by
                ext f; simp only [Graph.mem_linkEdgeSet_iff, Set.mem_empty_iff_false, iff_false]
                exact fun hl ↦ by
                  have hm := hl.edge_mem; rw [hemp_F] at hm; exact hm, Set.ncard_empty]
            omega
          have hsub_max : maxDegreeVertices Sg_F.graph ⊆ maxDegreeVertices Sg.graph := by
            intro x hx
            obtain ⟨hx0, hx_deg⟩ := mem_maxDegreeVertices_iff.mp hx
            have hxV : x ∈ V(Sg.graph) := by
              dsimp only [Sg_F] at hx0
              rwa [SignedGraph.graph_deleteEdges, Graph.vertexSet_deleteEdges] at hx0
            have hle_x : Sg_F.graph.incidenceCount x ≤ Sg.graph.incidenceCount x := by
              dsimp only [Sg_F]
              rw [SignedGraph.graph_deleteEdges, Graph.incidenceCount_deleteEdges,
                Sg.graph.incidenceCount_def]
              exact Set.ncard_le_ncard Set.sdiff_subset (Sg.graph.finite_incidenceSet x)
            have hle_max := Sg.graph.incidenceCount_le_maxIncidenceCount x
            exact mem_maxDegreeVertices_iff.mpr ⟨hxV, by omega⟩
          have hnot_inc_F : ∀ x ∈ maxDegreeVertices Sg_F.graph, ∀ f ∈ F, ¬ Sg.graph.Inc f x := by
            intro x hx f hfF hfx
            have hlt := incidenceCount_deleteEdges_lt_of_inc hfF hfx
            have hx_eq : Sg_F.graph.incidenceCount x = Sg.graph.maxIncidenceCount :=
              (mem_maxDegreeVertices_iff.mp hx).2.trans hΔ_eq
            have hle_max := Sg.graph.incidenceCount_le_maxIncidenceCount x
            dsimp only [Sg_F] at hx_eq
            rw [SignedGraph.graph_deleteEdges] at hx_eq
            omega
          have hindep_F : IsIndependentVertexSet Sg_F.graph (maxDegreeVertices Sg_F.graph) := by
            rw [isIndependentVertexSet_def]
            intro e x y hl hx hy
            dsimp only [Sg_F] at hl
            rw [SignedGraph.graph_deleteEdges, Graph.deleteEdges_isLink] at hl
            obtain ⟨hl_G, he_not_F⟩ := hl
            have hx_max : x ∈ maxDegreeVertices Sg.graph := hsub_max hx
            have hy_max : y ∈ maxDegreeVertices Sg.graph := hsub_max hy
            have hl_G' : G'.IsLink e x y := ⟨hl_G, hx_max, hy_max⟩
            let e' : E(G') := ⟨e, hl_G'.edge_mem⟩
            have he'_not_M : e' ∉ M := by
              intro he'M
              refine he_not_F ⟨⟨e, hG'_le.edgeSet_mono e'.2⟩, ⟨e', he'M, rfl⟩, rfl⟩
            refine hM_max e' he'_not_M (Graph.isMatching_def.mpr ⟨?_, ?_⟩)
            · intro g hg z hloop
              exact ‹G'.Loopless›.not_isLoopAt g.1 z hloop
            · intro g₁ hg₁ g₂ hg₂ hne_g z ⟨hz₁, hz₂⟩
              rcases Set.mem_insert_iff.mp hg₁ with rfl | hg₁M <;>
                rcases Set.mem_insert_iff.mp hg₂ with rfl | hg₂M
              · exact hne_g rfl
              · have hg₂_F : g₂.1 ∈ F :=
                  ⟨⟨g₂.1, hG'_le.edgeSet_mono g₂.2⟩, ⟨g₂, hg₂M, rfl⟩, rfl⟩
                have hz₂_G : Sg.graph.Inc g₂.1 z := hz₂.mono hG'_le
                obtain ⟨_, hz₁_link⟩ := hz₁
                rcases Graph.IsLink.left_eq_or_eq hz₁_link hl_G' with rfl | rfl
                · exact hnot_inc_F z hx g₂.1 hg₂_F hz₂_G
                · exact hnot_inc_F z hy g₂.1 hg₂_F hz₂_G
              · have hg₁_F : g₁.1 ∈ F :=
                  ⟨⟨g₁.1, hG'_le.edgeSet_mono g₁.2⟩, ⟨g₁, hg₁M, rfl⟩, rfl⟩
                have hz₁_G : Sg.graph.Inc g₁.1 z := hz₁.mono hG'_le
                obtain ⟨_, hz₂_link⟩ := hz₂
                rcases Graph.IsLink.left_eq_or_eq hz₂_link hl_G' with rfl | rfl
                · exact hnot_inc_F z hx g₁.1 hg₁_F hz₁_G
                · exact hnot_inc_F z hy g₁.1 hg₁_F hz₁_G
              · exact (Graph.isMatching_def.mp hM).2 g₁ hg₁M g₂ hg₂M hne_g z ⟨hz₁, hz₂⟩
          have heven_F : Even (Sg_F.graph.maxIncidenceCount + Sg_F.graph.maxMultiplicity - 1) := by
            rwa [hk_eq]
          obtain ⟨γ₀, hγ₀⟩ := independent_maxDegree_coloring Sg_F hne_F hindep_F heven_F
          rw [hk_eq] at hγ₀
          exact ⟨γ₀, hγ₀⟩
      obtain ⟨γ₀, hγ₀⟩ := hcol_F
      obtain ⟨γ', hγ'⟩ := hγ₀.extend_matching_zero hF_sub hmatch_F
      rw [hk_succ] at hγ'
      exact chromaticIndex_le_of_isSignedEdgeColoring hγ'
  · have hemp : E(Sg.graph) = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    obtain ⟨γ₀, hγ₀⟩ := exists_isZeroFreeSignedEdgeColoring_zero_of_edgeSet_eq_empty Sg hemp
    exact (chromaticIndex_le_of_isSignedEdgeColoring hγ₀.coloring).trans (Nat.zero_le _)

end MainProofs

/-! ### Section 1 reductions: Behr's simple-graph bound and all-negative multigraph colorings -/

section Reductions

variable {α : Type u} {β : Type v}

/-- Behr's theorem (2020) as a specialization of `vizing_signed_multigraph`:
every finite simple signed graph `Σ = (G, σ)` satisfies `χ'(Σ) ≤ Δ(G) + 1`. -/
theorem behr_signed_simple_graph (Sg : SignedGraph α β) [Sg.graph.Simple]
    [Finite V(Sg.graph)] [Finite E(Sg.graph)] :
    chromaticIndex Sg ≤ Sg.graph.maxIncidenceCount + 1 := by
  have hμ : Sg.graph.maxMultiplicity ≤ 1 :=
    Sg.graph.maxMultiplicity_le_iff.mpr fun x _ y _ ↦ Sg.graph.edgeMultiplicity_le_one x y
  exact (vizing_signed_multigraph Sg).trans (Nat.add_le_add_left hμ _)

private noncomputable def colorSetEquivFin : ∀ (k : ℕ), ↥(colorSet k) ≃ Fin k := fun k ↦
  Finset.equivFinOfCardEq (card_colorSet k)

/-- On an all-negative signed multigraph (`∀ e ∈ E(G), σ(e) = .neg`), a signed `k`-edge-coloring
exists if and only if the underlying multigraph admits a proper `Fin k` edge coloring
(`Nonempty (Sg.graph.EdgeColoring (Fin k))`). -/
theorem exists_isSignedEdgeColoring_iff_nonempty_edgeColoring_of_all_neg
    (Sg : SignedGraph α β)
    (hall : ∀ e ∈ E(Sg.graph), Sg.sign e = .neg) (k : ℕ) :
    (∃ γ, IsSignedEdgeColoring Sg k γ) ↔ Nonempty (Sg.graph.EdgeColoring (Fin k)) := by
  classical
  let eFin := colorSetEquivFin k
  constructor
  · rintro ⟨γ, hγ⟩
    have hconst : ∀ (e : E(Sg.graph)) (x y : α), Sg.graph.Inc e.1 x → Sg.graph.Inc e.1 y →
        γ e.1 x = γ e.1 y := by
      intro e x y hx hy
      obtain ⟨z, hlx⟩ := hx
      obtain ⟨w, hly⟩ := hy
      have hsgn : Sg.sign e.1 = .neg := hall e.1 e.2
      have hrel := hγ.sign_compat hlx
      rw [hsgn, signToInt_neg] at hrel
      simp only [neg_neg, one_mul] at hrel
      rcases Graph.IsLink.left_eq_or_eq hly hlx with rfl | rfl
      · rfl
      · exact hrel
    let col : E(Sg.graph) → ↥(colorSet k) := fun e ↦
      let x := (Sg.graph.exists_isLink_of_mem_edgeSet e.2).choose
      have hx : Sg.graph.Inc e.1 x :=
        (Sg.graph.exists_isLink_of_mem_edgeSet e.2).choose_spec.choose_spec.inc_left
      ⟨γ e.1 x, hγ.mem_colorSet hx⟩
    refine ⟨Graph.EdgeColoring.mk (fun e ↦ eFin (col e)) ?_⟩
    intro e₁ e₂ x hne he₁ he₂ heq
    have hcol_eq : (col e₁ : ℤ) = (col e₂ : ℤ) := congrArg Subtype.val (eFin.injective heq)
    have h1 : (col e₁ : ℤ) = γ e₁.1 x :=
      hconst e₁ _ x
        (Sg.graph.exists_isLink_of_mem_edgeSet e₁.2).choose_spec.choose_spec.inc_left he₁
    have h2 : (col e₂ : ℤ) = γ e₂.1 x :=
      hconst e₂ _ x
        (Sg.graph.exists_isLink_of_mem_edgeSet e₂.2).choose_spec.choose_spec.inc_left he₂
    exact hne (Subtype.ext (hγ.inj_at_vertex he₁ he₂ (h1.symm.trans (hcol_eq.trans h2))))
  · rintro ⟨c⟩
    let γ : β → α → ℤ := fun e _ ↦
      if he : e ∈ E(Sg.graph) then (eFin.symm (c ⟨e, he⟩) : ℤ) else 0
    refine ⟨γ, ?_, ?_, ?_⟩
    · intro e v hev
      have he : e ∈ E(Sg.graph) := hev.edge_mem
      dsimp only [γ]
      simp only [he, ↓reduceDIte]
      exact (eFin.symm (c ⟨e, he⟩)).2
    · intro v e₁ e₂ he₁ he₂ hcol
      have h1 : e₁ ∈ E(Sg.graph) := he₁.edge_mem
      have h2 : e₂ ∈ E(Sg.graph) := he₂.edge_mem
      dsimp only [γ] at hcol
      simp only [h1, h2, ↓reduceDIte] at hcol
      have hc_eq : c ⟨e₁, h1⟩ = c ⟨e₂, h2⟩ :=
        eFin.symm.injective (Subtype.ext hcol)
      by_contra hne
      have hadj : Sg.graph.lineGraph.Adj ⟨e₁, h1⟩ ⟨e₂, h2⟩ :=
        Graph.lineGraph_adj.mpr ⟨Subtype.coe_ne_coe.mp hne, v, he₁, he₂⟩
      exact c.valid hadj hc_eq
    · intro e x y hxy
      have he : e ∈ E(Sg.graph) := hxy.edge_mem
      have hsgn : Sg.sign e = .neg := hall e he
      dsimp only [γ]
      simp only [he, ↓reduceDIte, hsgn, signToInt_neg, neg_neg, one_mul]

/-- Vizing's theorem for unsigned multigraphs (1964) recovered from `vizing_signed_multigraph`
via the all-negative signing `SignedGraph.mk G (fun _ ↦ .neg)`: every finite loopless multigraph
`G` admits a proper edge coloring with `Δ(G) + μ(G)` colors. -/
theorem all_neg_vizing_multigraph (G : Graph α β) [G.Loopless] [Finite V(G)] [Finite E(G)] :
    Nonempty (G.EdgeColoring (Fin (G.maxIncidenceCount + G.maxMultiplicity))) := by
  let Sg : SignedGraph α β := ⟨G, fun _ ↦ .neg⟩
  have hle : chromaticIndex Sg ≤ G.maxIncidenceCount + G.maxMultiplicity :=
    vizing_signed_multigraph Sg
  have hne_set : {k : ℕ | ∃ γ, IsSignedEdgeColoring Sg k γ}.Nonempty := by
    obtain ⟨γ, hγ⟩ := even_bound_coloring Sg
    exact ⟨ceilEvenBound G, γ, hγ.coloring⟩
  obtain ⟨γ_min, hγ_min⟩ := exists_isSignedEdgeColoring_chromaticIndex hne_set
  obtain ⟨c_min⟩ :=
    (exists_isSignedEdgeColoring_iff_nonempty_edgeColoring_of_all_neg Sg
      (fun _ _ ↦ rfl) (chromaticIndex Sg)).mp ⟨γ_min, hγ_min⟩
  refine ⟨Graph.EdgeColoring.mk (fun e ↦ Fin.castLE hle (c_min e)) ?_⟩
  intro e₁ e₂ x hne he₁ he₂ heq
  have hadj : G.lineGraph.Adj e₁ e₂ := Graph.lineGraph_adj.mpr ⟨hne, x, he₁, he₂⟩
  exact c_min.valid hadj (Fin.ext (by simpa using congrArg Fin.val heq))

end Reductions

end Papers.arxiv_2609_33108
