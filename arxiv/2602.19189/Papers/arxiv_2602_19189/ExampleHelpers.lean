module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pei Heng, Yi Sun, Jianhua Guo, "An
   efficient recursive decomposition algorithm for undirected graphs", arXiv:2602.19189 (v1),
   https://arxiv.org/abs/2602.19189. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19189.Algorithms

/-!
# Shared Structural Helpers for Worked Decomposition Examples

This module factors out the general finite-graph, induced-neighborhood, monophonic-hull,
four-cycle prime-subgraph, and single-step RDA trace lemmas shared across the worked decomposition
examples in Section 3 of Pei Heng, Yi Sun, and Jianhua Guo, *An efficient
recursive decomposition algorithm for undirected graphs* (`arXiv:2602.19189v1`).

## Main declarations

- `Papers.arxiv_2602_19189.mem_externalNeighborSet_iff'`
- `Papers.arxiv_2602_19189.image_closedNeighborSet_induce`
- `Papers.arxiv_2602_19189.image_setClosedNeighborSet_induce_preimage`
- `Papers.arxiv_2602_19189.mem_monophonicHull_of_adj_of_adj`
- `Papers.arxiv_2602_19189.mem_of_isVertexSep_of_adj_of_adj`
- `Papers.arxiv_2602_19189.isAtom_of_isClique_of_closedNeighborSet_subset`
- `Papers.arxiv_2602_19189.isPrimeSubgraph_four_cycle`
- `Papers.arxiv_2602_19189.not_subset_of_mem_of_notMem`
- `Papers.arxiv_2602_19189.mcsMinVert_eq_of_isMin`
- `Papers.arxiv_2602_19189.rdaStepHull_univ`
- `Papers.arxiv_2602_19189.rdaNextVerts_univ`
- `Papers.arxiv_2602_19189.rdaTraceAux_univ_step`
- `Papers.arxiv_2602_19189.rdaTraceAux_step_add`

## Source correspondence

- `main.tex`, Section 3:
  general auxiliary lemmas supporting the worked examples for Algorithms 2 and 3.
-/

public section

namespace Papers.arxiv_2602_19189

open SimpleGraph

section ExampleHelpers

variable {V : Type*} {G : SimpleGraph V}

/-- Membership characterization for the external neighborhood of a vertex set `A` in `G`. -/
lemma mem_externalNeighborSet_iff' {A : Set V} {x : V} :
    x ∈ G.externalNeighborSet A ↔ x ∉ A ∧ ∃ u ∈ A, G.Adj u x := by
  rw [SimpleGraph.externalNeighborSet_def]; rfl

/-- The image of the closed neighborhood of `v : U` in `G.induce U` is `G.closedNeighborSet v ∩ U`.
-/
lemma image_closedNeighborSet_induce {U : Set V} (v : U) :
    Subtype.val '' (G.induce U).closedNeighborSet v = G.closedNeighborSet v.1 ∩ U := by
  ext x
  simp only [Set.mem_image, SimpleGraph.mem_closedNeighborSet, Subtype.exists, comap_adj,
    Function.Embedding.coe_subtype, Set.mem_inter_iff]
  refine ⟨fun ⟨w, hwU, h, hwx⟩ ↦ ⟨hwx ▸ h.imp (congrArg Subtype.val) id, hwx ▸ hwU⟩,
    fun ⟨h, hxU⟩ ↦ ⟨x, hxU, h.imp Subtype.ext id, rfl⟩⟩

/-- The image of the closed set-neighborhood of `U.val ⁻¹' A` in `G.induce U` equals
`G.setClosedNeighborSet (A ∩ U) ∩ U`. -/
lemma image_setClosedNeighborSet_induce_preimage {U A : Set V} :
    Subtype.val '' (G.induce U).setClosedNeighborSet (Subtype.val ⁻¹' A) =
      G.setClosedNeighborSet (A ∩ U) ∩ U := by
  ext x
  simp only [Set.mem_image, SimpleGraph.mem_setClosedNeighborSet, Set.mem_preimage,
    Subtype.exists, comap_adj, Function.Embedding.coe_subtype, Set.mem_inter_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨w, hwU, h | ⟨u, huU, huA, hadj⟩, rfl⟩
    · exact ⟨Or.inl ⟨h, hwU⟩, hwU⟩
    · exact ⟨Or.inr ⟨u, ⟨huA, huU⟩, hadj⟩, hwU⟩
  · rintro ⟨⟨hxA, _⟩ | ⟨u, ⟨huA, huU⟩, hadj⟩, hxU⟩
    · exact ⟨x, hxU, Or.inl hxA, rfl⟩
    · exact ⟨x, hxU, Or.inr ⟨u, huU, huA, hadj⟩, rfl⟩

/-- Any common neighbor `w` of two distinct non-adjacent vertices `u, v ∈ R` lies in the
monophonic convex hull of `R`. -/
lemma mem_monophonicHull_of_adj_of_adj {R : Set V} {u v w : V}
    (hu : u ∈ R) (hv : v ∈ R) (huv : u ≠ v) (hnadj : ¬ G.Adj u v)
    (huw : G.Adj u w) (hwv : G.Adj w v) :
    w ∈ G.monophonicHull R := by
  by_contra hwH
  have hH := isConvexSubgraph_iff.mp (isConvexSubgraph_monophonicHull G R)
  have hsub := G.subset_monophonicHull R
  let p : G.Walk u v := Walk.cons huw (Walk.cons hwv Walk.nil)
  have hp : p.IsPath := by
    rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
    simp [huw.ne, hwv.ne, huv]
  have hint : walkInternalVerts p ⊆ (G.monophonicHull R)ᶜ := by
    intro z hz
    rw [mem_walkInternalVerts_iff] at hz
    obtain ⟨hz, hzu, hzv⟩ := hz
    simp only [p, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact (hzu rfl).elim
    · exact hwH
    · exact (hzv rfl).elim
  exact hH (hsub hu) (hsub hv) huv hnadj p hp hint

/-- Every `u`–`v` vertex separator `S` contains every common neighbor `w` of `u` and `v`. -/
lemma mem_of_isVertexSep_of_adj_of_adj {u v w : V} {S : Set V}
    (h : G.IsVertexSep u v S) (huw : G.Adj u w) (hwv : G.Adj w v) :
    w ∈ S := by
  obtain ⟨huS, hvS, hwalk⟩ := SimpleGraph.isVertexSep_iff.mp h
  obtain ⟨z, hz, hzS⟩ := hwalk (Walk.cons huw (Walk.cons hwv Walk.nil))
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact (huS hzS).elim
  · exact hzS
  · exact (hvS hzS).elim

/-- A clique `H` containing the closed neighborhood of some vertex `v` is an atom of `G`. -/
lemma isAtom_of_isClique_of_closedNeighborSet_subset [Finite V] {H : Set V} {v : V}
    (hH : G.IsClique H) (hv : G.closedNeighborSet v ⊆ H) :
    IsAtom G H := by
  have hvH : v ∈ H := hv (G.self_mem_closedNeighborSet v)
  refine isAtom_iff.mpr ⟨isPrimeSubgraph_of_isClique hH ⟨v, hvH⟩, fun H' hH' hsub ↦ ?_⟩
  by_contra hne
  exact hH'.not_hasCliqueMinimalSeparatorIn
    (hasCliqueMinimalSeparatorIn_of_isConvexSubgraph_of_ssubset
      (IsClique.isConvexSubgraph hH) hv
      (Set.ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm hne⟩))

/-- An induced chordless four-cycle `{u₀, u₁, u₂, u₃}` is a prime subgraph of `G`. -/
lemma isPrimeSubgraph_four_cycle {u₀ u₁ u₂ u₃ : V}
    (h01 : G.Adj u₀ u₁) (h12 : G.Adj u₁ u₂) (h23 : G.Adj u₂ u₃) (h30 : G.Adj u₃ u₀)
    (h02_ne : u₀ ≠ u₂) (h13_ne : u₁ ≠ u₃)
    (hn02 : ¬ G.Adj u₀ u₂) (hn13 : ¬ G.Adj u₁ u₃) :
    IsPrimeSubgraph G ({u₀, u₁, u₂, u₃} : Set V) := by
  let H : Set V := {u₀, u₁, u₂, u₃}
  have hu₀ : u₀ ∈ H := by simp [H]
  have hu₁ : u₁ ∈ H := by simp [H]
  have hu₂ : u₂ ∈ H := by simp [H]
  have hu₃ : u₃ ∈ H := by simp [H]
  refine isPrimeSubgraph_iff.mpr ⟨?_, ?_⟩
  · rw [connected_iff]
    refine ⟨fun a b ↦ ?_, ⟨⟨u₀, hu₀⟩⟩⟩
    have hreach (z : H) : (G.induce H).Reachable ⟨u₀, hu₀⟩ z := by
      rcases z with ⟨z, rfl | rfl | rfl | rfl⟩
      · exact .refl _
      · exact Adj.reachable (G := G.induce H) (u := ⟨u₀, hu₀⟩) (v := ⟨z, hu₁⟩) h01
      · exact (Adj.reachable (G := G.induce H) (u := ⟨u₀, hu₀⟩) (v := ⟨u₁, hu₁⟩) h01).trans
          (Adj.reachable (G := G.induce H) (u := ⟨u₁, hu₁⟩) (v := ⟨z, hu₂⟩) h12)
      · exact Adj.reachable (G := G.induce H) (u := ⟨u₀, hu₀⟩) (v := ⟨z, hu₃⟩) h30.symm
    exact (hreach a).symm.trans (hreach b)
  · intro hhas
    obtain ⟨S, hS⟩ := hasCliqueMinimalSeparatorIn_iff.mp hhas
    obtain ⟨hSmin, hSclique⟩ := isCliqueMinimalSeparator_iff.mp hS
    obtain ⟨x, y, hxy_min⟩ := SimpleGraph.isMinimalSeparator_iff.mp hSmin
    have hsep : (G.induce H).IsVertexSep x y S := hxy_min.1
    have hne : x.1 ≠ y.1 := Subtype.coe_ne_coe.mpr hsep.ne
    have hnadj : ¬ G.Adj x.1 y.1 := hsep.not_adj
    have hdiag : (x.1 = u₀ ∧ y.1 = u₂) ∨ (x.1 = u₂ ∧ y.1 = u₀) ∨
        (x.1 = u₁ ∧ y.1 = u₃) ∨ (x.1 = u₃ ∧ y.1 = u₁) := by
      rcases x with ⟨x, rfl | rfl | rfl | rfl⟩ <;>
        rcases y with ⟨y, rfl | rfl | rfl | rfl⟩
      · exact (hne rfl).elim
      · exact (hnadj h01).elim
      · exact Or.inl ⟨rfl, rfl⟩
      · exact (hnadj h30.symm).elim
      · exact (hnadj h01.symm).elim
      · exact (hne rfl).elim
      · exact (hnadj h12).elim
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact (hnadj h12.symm).elim
      · exact (hne rfl).elim
      · exact (hnadj h23).elim
      · exact (hnadj h30).elim
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
      · exact (hnadj h23.symm).elim
      · exact (hne rfl).elim
    rcases hdiag with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · have h1S : (⟨u₁, hu₁⟩ : H) ∈ S :=
        mem_of_isVertexSep_of_adj_of_adj (G := G.induce H) hsep
          (by change G.Adj x.1 u₁; rw [hx]; exact h01)
          (by change G.Adj u₁ y.1; rw [hy]; exact h12)
      have h3S : (⟨u₃, hu₃⟩ : H) ∈ S :=
        mem_of_isVertexSep_of_adj_of_adj (G := G.induce H) hsep
          (by change G.Adj x.1 u₃; rw [hx]; exact h30.symm)
          (by change G.Adj u₃ y.1; rw [hy]; exact h23.symm)
      exact hn13 (hSclique h1S h3S (Subtype.coe_ne_coe.mp h13_ne))
    · have h1S : (⟨u₁, hu₁⟩ : H) ∈ S :=
        mem_of_isVertexSep_of_adj_of_adj (G := G.induce H) hsep
          (by change G.Adj x.1 u₁; rw [hx]; exact h12.symm)
          (by change G.Adj u₁ y.1; rw [hy]; exact h01.symm)
      have h3S : (⟨u₃, hu₃⟩ : H) ∈ S :=
        mem_of_isVertexSep_of_adj_of_adj (G := G.induce H) hsep
          (by change G.Adj x.1 u₃; rw [hx]; exact h23)
          (by change G.Adj u₃ y.1; rw [hy]; exact h30)
      exact hn13 (hSclique h1S h3S (Subtype.coe_ne_coe.mp h13_ne))
    · have h0S : (⟨u₀, hu₀⟩ : H) ∈ S :=
        mem_of_isVertexSep_of_adj_of_adj (G := G.induce H) hsep
          (by change G.Adj x.1 u₀; rw [hx]; exact h01.symm)
          (by change G.Adj u₀ y.1; rw [hy]; exact h30.symm)
      have h2S : (⟨u₂, hu₂⟩ : H) ∈ S :=
        mem_of_isVertexSep_of_adj_of_adj (G := G.induce H) hsep
          (by change G.Adj x.1 u₂; rw [hx]; exact h12)
          (by change G.Adj u₂ y.1; rw [hy]; exact h23)
      exact hn02 (hSclique h0S h2S (Subtype.coe_ne_coe.mp h02_ne))
    · have h0S : (⟨u₀, hu₀⟩ : H) ∈ S :=
        mem_of_isVertexSep_of_adj_of_adj (G := G.induce H) hsep
          (by change G.Adj x.1 u₀; rw [hx]; exact h30)
          (by change G.Adj u₀ y.1; rw [hy]; exact h01)
      have h2S : (⟨u₂, hu₂⟩ : H) ∈ S :=
        mem_of_isVertexSep_of_adj_of_adj (G := G.induce H) hsep
          (by change G.Adj x.1 u₂; rw [hx]; exact h23.symm)
          (by change G.Adj u₂ y.1; rw [hy]; exact h12.symm)
      exact hn02 (hSclique h0S h2S (Subtype.coe_ne_coe.mp h02_ne))

/-- A witness `x ∈ A` with `x ∉ B` refutes `A ⊆ B`. -/
lemma not_subset_of_mem_of_notMem {A B : Set V} {x : V} (hxA : x ∈ A) (hxB : x ∉ B) :
    ¬ (A ⊆ B) := fun h ↦ hxB (h hxA)

/-- Under an injective ordering `α`, any vertex `v ∈ U` minimizing `α` on `U` equals
`mcsMinVert α U hU`. -/
lemma mcsMinVert_eq_of_isMin [Finite V] {α : V → ℕ} (hα : Function.Injective α)
    {U : Set V} (hU : U.Nonempty) {v : V} (hv : v ∈ U) (hmin : ∀ w ∈ U, α v ≤ α w) :
    mcsMinVert α U hU = ⟨v, hv⟩ :=
  Subtype.ext (hα (le_antisymm (mcsMinVert_le α hU hv)
    (hmin (mcsMinVert α U hU).1 (mcsMinVert α U hU).2)))

/-- On `Set.univ`, `rdaStepHull` reduces to the monophonic convex hull of `G.closedNeighborSet v`.
-/
lemma rdaStepHull_univ (v : V) :
    rdaStepHull G Set.univ ⟨v, trivial⟩ = G.monophonicHull (G.closedNeighborSet v) := by
  refine Set.Subset.antisymm ?_ ?_
  · exact rdaStepHull_subset_of_isConvexSubgraph ⟨v, trivial⟩
      (isConvexSubgraph_monophonicHull G (G.closedNeighborSet v))
      (Set.inter_subset_left.trans (G.subset_monophonicHull (G.closedNeighborSet v)))
  · have hconv : IsConvexSubgraph G (rdaStepHull G Set.univ ⟨v, trivial⟩) :=
      (isConvexSubgraph_univ G).of_induce (Set.subset_univ _)
        (isConvexSubgraph_induce_preimage_rdaStepHull G Set.univ ⟨v, trivial⟩)
    refine monophonicHull_min_of_isConvexSubgraph (fun w hw ↦ ?_) hconv
    rw [rdaStepHull_def]
    refine ⟨⟨w, trivial⟩, (G.induce Set.univ).subset_monophonicHull _ ?_, rfl⟩
    exact (SimpleGraph.mem_closedNeighborSet _ _ _).mpr
      (((SimpleGraph.mem_closedNeighborSet _ _ _).mp hw).imp Subtype.ext id)

/-- On `Set.univ`, `rdaNextVerts` reduces to `G.setClosedNeighborSet Hᶜ`. -/
lemma rdaNextVerts_univ (H : Set V) :
    rdaNextVerts G Set.univ H = G.setClosedNeighborSet Hᶜ := by
  rw [rdaNextVerts_def, image_setClosedNeighborSet_induce_preimage, Set.sdiff_eq,
    Set.univ_inter, Set.inter_univ, Set.inter_univ]

/-- Unfolds the initial step of `rdaTraceAux` on `Set.univ` starting from the empty accumulator. -/
lemma rdaTraceAux_univ_step [Finite V] {α : V → ℕ} (hα : Function.Injective α)
    {H U' : Set V} {v : V} (hmin : ∀ w ∈ (Set.univ : Set V), α v ≤ α w)
    (hHull : G.monophonicHull (G.closedNeighborSet v) = H)
    (hNext : G.setClosedNeighborSet Hᶜ = U') :
    rdaTraceAux G α Set.univ [] = rdaTraceAux G α U' [H] := by
  classical
  have hU : (Set.univ : Set V).Nonempty := ⟨v, trivial⟩
  have hmin_eq : mcsMinVert α Set.univ hU = ⟨v, trivial⟩ :=
    mcsMinVert_eq_of_isMin hα hU trivial hmin
  have hstepHull : rdaStepHull G Set.univ (mcsMinVert α Set.univ hU) = H := by
    rw [hmin_eq, rdaStepHull_univ, hHull]
  rw [rdaTraceAux_of_nonempty α hU [], hstepHull, rdaNextVerts_univ, hNext]
  simp

/-- Unfolds one step of `rdaTraceAux` on a nonempty active vertex set `U` when the newly computed
hull `H` is not a subset of any previously accumulated set in `acc`. -/
lemma rdaTraceAux_step_add [Finite V] {α : V → ℕ} (hα : Function.Injective α)
    {U H U' : Set V} {v : V} (hv : v ∈ U) (hmin : ∀ w ∈ U, α v ≤ α w)
    (hHull : Subtype.val '' (G.induce U).monophonicHull
      ((G.induce U).closedNeighborSet ⟨v, hv⟩) = H)
    (hNext : Subtype.val '' (G.induce U).setClosedNeighborSet
      (Subtype.val ⁻¹' (U \ H)) = U')
    (acc : List (Set V)) (hnew : ∀ W ∈ acc, ¬ (H ⊆ W)) :
    rdaTraceAux G α U acc = rdaTraceAux G α U' (acc ++ [H]) := by
  classical
  have hU : U.Nonempty := ⟨v, hv⟩
  have hmin_eq : mcsMinVert α U hU = ⟨v, hv⟩ := mcsMinVert_eq_of_isMin hα hU hv hmin
  have hstepHull : rdaStepHull G U (mcsMinVert α U hU) = H := by
    rw [hmin_eq, rdaStepHull_def, hHull]
  have hstepNext : rdaNextVerts G U H = U' := by
    rw [rdaNextVerts_def, hNext]
  rw [rdaTraceAux_of_nonempty α hU acc, hstepHull, hstepNext,
    ite_eq_left_iff.mpr fun h ↦ (h hnew).elim]

end ExampleHelpers

end Papers.arxiv_2602_19189
