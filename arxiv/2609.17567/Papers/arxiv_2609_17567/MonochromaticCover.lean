module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Chuan Liu, Xu Yang, "Exact
   three-component covers in 2-coloured random bipartite graphs", arXiv:2609.17567,
   https://arxiv.org/abs/2609.17567. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_17567/README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.ColorSubgraph
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Data.Set.Card

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.IntervalCases

/-!
# Monochromatic Components, Finite Covers, and Bipartite Color Symmetries

This module formalizes the deterministic monochromatic component and cover framework for
2-edge-coloured graphs from Xiao-Chuan Liu and Xu Yang's paper *"Exact three-component covers in
2-coloured random bipartite graphs"* (`arXiv:2609.17567`):

1. **Monochromatic components and finite covers**:
   `MonochromaticComponent`, `HasMonochromaticCover`, monotonicity and 3-cover characterizations,
   and lifting connected monochromatic subgraphs to monochromatic components.
2. **Two-colour complete-graph connectivity**:
   `completeGraph_twoColour_connected` and
   `exists_monochromaticComponent_superset_of_pairwise_reachable`.
3. **Bipartite monochromatic component sides and symmetry reductions**:
   `leftSide`, `rightSide`, maximality edge-colour dichotomies across component boundaries, and
   colour-flip (`compRight Bool.not`) and bipartition-swap (`swapBipartiteGraph`) equivalences
   preserving `HasMonochromaticCover`.

## Main declarations

- `Papers.arxiv_2609_17567.MonochromaticComponent`,
  `Papers.arxiv_2609_17567.HasMonochromaticCover`,
  `Papers.arxiv_2609_17567.hasMonochromaticCover_of_isEmpty`,
  `Papers.arxiv_2609_17567.hasMonochromaticCover_mono`,
  `Papers.arxiv_2609_17567.hasMonochromaticCover_three_of_mem`,
  `Papers.arxiv_2609_17567.hasMonochromaticCover_three_iff`,
  `Papers.arxiv_2609_17567.exists_monochromaticComponent_of_connected_subgraph`,
  `Papers.arxiv_2609_17567.exists_monochromaticComponent_of_connected_le`.
- `Papers.arxiv_2609_17567.completeGraph_twoColour_connected`,
  `Papers.arxiv_2609_17567.exists_monochromaticComponent_superset_of_pairwise_reachable`.
- `Papers.arxiv_2609_17567.leftSide`, `Papers.arxiv_2609_17567.rightSide`,
  `Papers.arxiv_2609_17567.color_eq_not_of_mem_leftSide_of_not_mem_rightSide`,
  `Papers.arxiv_2609_17567.color_eq_not_of_not_mem_leftSide_of_mem_rightSide`,
  `Papers.arxiv_2609_17567.color_eq_not_of_mem_leftSide_of_mem_rightSide_of_ne`,
  `Papers.arxiv_2609_17567.hasMonochromaticCover_compRight_not_iff`,
  `Papers.arxiv_2609_17567.swapBipartiteGraph`,
  `Papers.arxiv_2609_17567.swapEdgeLabeling`,
  `Papers.arxiv_2609_17567.flipLabelGraphIso`,
  `Papers.arxiv_2609_17567.swapLabelGraphIso`,
  `Papers.arxiv_2609_17567.flipComponent`,
  `Papers.arxiv_2609_17567.unflipComponent`,
  `Papers.arxiv_2609_17567.swapComponent`,
  `Papers.arxiv_2609_17567.unswapComponent`,
  `Papers.arxiv_2609_17567.hasMonochromaticCover_swap_iff`.

## Source correspondence

Corresponds to `3cps725.tex`, Section 2 and Section 3:
- `\label{lem:complete-graph-two-colour}`:
  `Papers.arxiv_2609_17567.completeGraph_twoColour_connected` and
  `Papers.arxiv_2609_17567.exists_monochromaticComponent_superset_of_pairwise_reachable`.
- Colour-flip and bipartition-swap symmetry reductions in Section 3:
  `Papers.arxiv_2609_17567.hasMonochromaticCover_compRight_not_iff` and
  `Papers.arxiv_2609_17567.hasMonochromaticCover_swap_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_17567

open SimpleGraph

/-! ### 1. Monochromatic Components and Finite Covers -/

section MonochromaticCovers

/-- A monochromatic connected component of a 2-edge-coloured simple graph `G` with edge labeling
`C : G.EdgeLabeling Bool`, consisting of a colour `c : Bool` together with a connected component
of `C.labelGraph c`. -/
abbrev MonochromaticComponent {V : Type*} {G : SimpleGraph V} (C : G.EdgeLabeling Bool) : Type _ :=
  Σ c : Bool, (C.labelGraph c).ConnectedComponent

/-- A graph `G` with 2-edge-colouring `C` admits a monochromatic cover of size at most `k` if
there is a finite set `S` of monochromatic connected components of cardinality at most `k` whose
vertex supports cover `V`. -/
def HasMonochromaticCover {V : Type*} (G : SimpleGraph V) (C : G.EdgeLabeling Bool) (k : ℕ) :
    Prop :=
  ∃ S : Set (MonochromaticComponent C), S.Finite ∧ S.ncard ≤ k ∧
    ∀ v : V, ∃ comp ∈ S, v ∈ comp.2.supp

/-- Definitional expansion of `HasMonochromaticCover`. -/
lemma hasMonochromaticCover_def {V : Type*} (G : SimpleGraph V) (C : G.EdgeLabeling Bool)
    (k : ℕ) :
    HasMonochromaticCover G C k ↔
      ∃ S : Set (MonochromaticComponent C), S.Finite ∧ S.ncard ≤ k ∧
        ∀ v : V, ∃ comp ∈ S, v ∈ comp.2.supp :=
  Iff.rfl

/-- Any 2-edge-coloured graph on an empty vertex type admits a `k`-component monochromatic cover
for every `k : ℕ`. -/
theorem hasMonochromaticCover_of_isEmpty {V : Type*} [IsEmpty V] (G : SimpleGraph V)
    (C : G.EdgeLabeling Bool) (k : ℕ) :
    HasMonochromaticCover G C k :=
  ⟨∅, Set.finite_empty, by simp, fun v ↦ isEmptyElim v⟩

/-- Monotonicity of `HasMonochromaticCover` in the component budget `k`. -/
theorem hasMonochromaticCover_mono {V : Type*} {G : SimpleGraph V} {C : G.EdgeLabeling Bool}
    {k₁ k₂ : ℕ} (h : HasMonochromaticCover G C k₁) (hk : k₁ ≤ k₂) :
    HasMonochromaticCover G C k₂ :=
  let ⟨S, hSfin, hScard, hScov⟩ := h
  ⟨S, hSfin, hScard.trans hk, hScov⟩

/-- Three monochromatic components whose vertex supports cover every vertex of `G` witness
`HasMonochromaticCover G C 3`. -/
theorem hasMonochromaticCover_three_of_mem {V : Type*} {G : SimpleGraph V}
    {C : G.EdgeLabeling Bool} (c₁ c₂ c₃ : MonochromaticComponent C)
    (hcov : ∀ v : V, v ∈ c₁.2.supp ∨ v ∈ c₂.2.supp ∨ v ∈ c₃.2.supp) :
    HasMonochromaticCover G C 3 := by
  refine ⟨{c₁, c₂, c₃}, ?_, ?_, ?_⟩
  · exact ((Set.finite_singleton c₃).insert c₂).insert c₁
  · calc ({c₁, c₂, c₃} : Set (MonochromaticComponent C)).ncard
        ≤ ({c₂, c₃} : Set (MonochromaticComponent C)).ncard + 1 :=
          Set.ncard_insert_le c₁ {c₂, c₃}
      _ ≤ ({c₃} : Set (MonochromaticComponent C)).ncard + 1 + 1 :=
          Nat.add_le_add_right (Set.ncard_insert_le c₂ {c₃}) 1
      _ = 3 := by simp
  · intro v
    rcases hcov v with hv | hv | hv
    · exact ⟨c₁, Set.mem_insert c₁ _, hv⟩
    · exact ⟨c₂, Set.mem_insert_of_mem c₁ (Set.mem_insert c₂ _), hv⟩
    · exact ⟨c₃, Set.mem_insert_of_mem c₁ (Set.mem_insert_of_mem c₂ (Set.mem_singleton c₃)), hv⟩

/-- On a nonempty vertex type, `HasMonochromaticCover G C 3` holds if and only if there exist
three monochromatic components covering every vertex. -/
theorem hasMonochromaticCover_three_iff {V : Type*} [Nonempty V] {G : SimpleGraph V}
    (C : G.EdgeLabeling Bool) :
    HasMonochromaticCover G C 3 ↔
      ∃ c₁ c₂ c₃ : MonochromaticComponent C,
        ∀ v : V, v ∈ c₁.2.supp ∨ v ∈ c₂.2.supp ∨ v ∈ c₃.2.supp := by
  classical
  refine ⟨?_, fun ⟨c₁, c₂, c₃, hcov⟩ ↦ hasMonochromaticCover_three_of_mem c₁ c₂ c₃ hcov⟩
  rintro ⟨S, hSfin, hScard, hScov⟩
  let F : Finset (MonochromaticComponent C) := hSfin.toFinset
  have hF_eq : (F : Set (MonochromaticComponent C)) = S := hSfin.coe_toFinset
  have hF_card : F.card ≤ 3 := by
    rw [← Set.ncard_coe_finset F, hF_eq]
    exact hScard
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨c₀, hc₀S, _⟩ := hScov v₀
  have hc₀F : c₀ ∈ F := by simpa [F] using hc₀S
  have hF_pos : 0 < F.card := Finset.card_pos.mpr ⟨c₀, hc₀F⟩
  have hex : ∃ c₁ c₂ c₃ : MonochromaticComponent C, F ⊆ {c₁, c₂, c₃} := by
    interval_cases hcard : F.card
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
      exact ⟨a, a, a, by simp [ha]⟩
    · obtain ⟨a, b, _, hab⟩ := Finset.card_eq_two.mp hcard
      exact ⟨a, b, b, by simp [hab]⟩
    · obtain ⟨a, b, c, _, _, _, habc⟩ := Finset.card_eq_three.mp hcard
      exact ⟨a, b, c, by simp [habc]⟩
  obtain ⟨c₁, c₂, c₃, hsub⟩ := hex
  refine ⟨c₁, c₂, c₃, fun v ↦ ?_⟩
  obtain ⟨comp, hcompS, hv⟩ := hScov v
  have hcomp_mem : comp ∈ ({c₁, c₂, c₃} : Finset (MonochromaticComponent C)) :=
    hsub (by simpa [F] using hcompS)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hcomp_mem
  rcases hcomp_mem with rfl | rfl | rfl
  · exact Or.inl hv
  · exact Or.inr (Or.inl hv)
  · exact Or.inr (Or.inr hv)

/-- Any connected subgraph `H` of `G` all of whose edges receive colour `c` under `C` is
contained in a single monochromatic connected component of colour `c`. -/
theorem exists_monochromaticComponent_of_connected_subgraph {V : Type*} {G : SimpleGraph V}
    (C : G.EdgeLabeling Bool) (H : G.Subgraph) (hH : H.Connected) (c : Bool)
    (hcol : ∀ u v (huv : H.Adj u v), C.get u v (H.adj_sub huv) = c) :
    ∃ comp : MonochromaticComponent C, comp.1 = c ∧ H.verts ⊆ comp.2.supp := by
  obtain ⟨v₀, hv₀⟩ := hH.nonempty
  refine ⟨⟨c, (C.labelGraph c).connectedComponentMk v₀⟩, rfl, fun v hv ↦ ?_⟩
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
  have hreach : H.coe.Reachable ⟨v₀, hv₀⟩ ⟨v, hv⟩ := hH ⟨v₀, hv₀⟩ ⟨v, hv⟩
  let hom : H.coe →g C.labelGraph c :=
    { toFun := Subtype.val
      map_rel' := by
        intro x y hxy
        rw [SimpleGraph.EdgeLabeling.labelGraph_adj]
        exact ⟨H.adj_sub hxy, hcol x.1 y.1 hxy⟩ }
  exact SimpleGraph.ConnectedComponent.eq.mpr (hreach.map hom).symm

/-- Any connected spanning subgraph `H ≤ G` all of whose edges receive colour `c` under `C` is
contained in a single monochromatic connected component of colour `c`. -/
theorem exists_monochromaticComponent_of_connected_le {V : Type*} {G : SimpleGraph V}
    (C : G.EdgeLabeling Bool) (H : SimpleGraph V) (hHG : H ≤ G) (hH : H.Connected) (c : Bool)
    (hcol : ∀ u v (huv : H.Adj u v), C.get u v (hHG huv) = c) :
    ∃ comp : MonochromaticComponent C, comp.1 = c ∧ Set.univ ⊆ comp.2.supp := by
  obtain ⟨v₀⟩ := hH.nonempty
  refine ⟨⟨c, (C.labelGraph c).connectedComponentMk v₀⟩, rfl, fun v _ ↦ ?_⟩
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
  let hom : H →g C.labelGraph c :=
    { toFun := id
      map_rel' := by
        intro x y hxy
        rw [SimpleGraph.EdgeLabeling.labelGraph_adj]
        exact ⟨hHG hxy, hcol x y hxy⟩ }
  exact SimpleGraph.ConnectedComponent.eq.mpr ((hH v₀ v).map hom).symm

end MonochromaticCovers

/-! ### 2. Two-Colour Complete-Graph Connectivity -/

section CompleteGraphConnectivity

/-- In any 2-edge-colouring of the complete graph on a nonempty vertex type `V`, at least one
colour class spans a connected subgraph of `V`. -/
theorem completeGraph_twoColour_connected {V : Type*} [Nonempty V]
    (C : SimpleGraph.TopEdgeLabeling V Bool) :
    ∃ c : Bool, (C.labelGraph c).Connected := by
  have hcompl : (({true} : Set Bool)ᶜ) = ({false} : Set Bool) := by
    ext b
    cases b <;> simp
  rcases SimpleGraph.TopEdgeLabeling.connected_colorSubgraph_or_compl C {true} with hT | hF
  · exact ⟨true, by simpa using hT⟩
  · rw [hcompl, SimpleGraph.EdgeLabeling.colorSubgraph_singleton] at hF
    exact ⟨false, hF⟩

/-- If every pair of distinct vertices in `S : Set V` is joined by a monochromatic path in
`C.labelGraph true` or in `C.labelGraph false`, then `S` is contained in a single monochromatic
connected component of `G`. -/
theorem exists_monochromaticComponent_superset_of_pairwise_reachable
    {V : Type*} [Nonempty V] {G : SimpleGraph V} (C : G.EdgeLabeling Bool) (S : Set V)
    (hS : ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      (C.labelGraph true).Reachable u v ∨ (C.labelGraph false).Reachable u v) :
    ∃ comp : MonochromaticComponent C, S ⊆ comp.2.supp := by
  classical
  by_cases hSne : S.Nonempty
  · have : Nonempty S := hSne.coe_sort
    let C' : SimpleGraph.TopEdgeLabeling S Bool :=
      SimpleGraph.EdgeLabeling.mk
        (fun x y _ ↦ if (C.labelGraph true).Reachable x.1 y.1 then true else false)
        (fun x y _ ↦ by
          by_cases h : (C.labelGraph true).Reachable x.1 y.1
          · simp [h, h.symm]
          · have h' : ¬ (C.labelGraph true).Reachable y.1 x.1 := fun hyx ↦ h hyx.symm
            simp [h, h'])
    obtain ⟨c, hc⟩ := completeGraph_twoColour_connected C'
    obtain ⟨v₀, hv₀⟩ := hSne
    refine ⟨⟨c, (C.labelGraph c).connectedComponentMk v₀⟩, fun v hv ↦ ?_⟩
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
    have hreach : (C'.labelGraph c).Reachable ⟨v₀, hv₀⟩ ⟨v, hv⟩ := hc ⟨v₀, hv₀⟩ ⟨v, hv⟩
    have hstep : ∀ x y : S, (C'.labelGraph c).Adj x y → (C.labelGraph c).Reachable x.1 y.1 := by
      intro x y hxy
      rw [SimpleGraph.EdgeLabeling.labelGraph_adj] at hxy
      obtain ⟨hne, hget⟩ := hxy
      change C'.get x y hne = c at hget
      rw [SimpleGraph.EdgeLabeling.get_mk] at hget
      cases c
      · have hnotT : ¬ (C.labelGraph true).Reachable x.1 y.1 := by
          intro hT
          simp [hT] at hget
        exact (hS x.1 x.2 y.1 y.2 (Subtype.coe_ne_coe.mpr hne)).resolve_left hnotT
      · by_cases hT : (C.labelGraph true).Reachable x.1 y.1
        · exact hT
        · simp [hT] at hget
    have hwalk : ∀ {x y : S}, (C'.labelGraph c).Walk x y →
        (C.labelGraph c).Reachable x.1 y.1 := by
      intro x y w
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | cons hadj _ ih => exact (hstep _ _ hadj).trans ih
    exact SimpleGraph.ConnectedComponent.eq.mpr (hreach.elim hwalk).symm
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    refine ⟨⟨true, (C.labelGraph true).connectedComponentMk v₀⟩, fun v hv ↦ ?_⟩
    exact False.elim (hSne ⟨v, hv⟩)

end CompleteGraphConnectivity

/-! ### 3. Bipartite Monochromatic Component Sides and Symmetries -/

section BipartiteComponentAPI

/-- The left-part vertex set `A ∩ comp` of a monochromatic connected component `comp` in a
bipartite graph on `Fin n ⊕ Fin n`. -/
noncomputable def leftSide {n : ℕ} {G : SimpleGraph (Fin n ⊕ Fin n)}
    {C : G.EdgeLabeling Bool} (comp : MonochromaticComponent C) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun x ↦ Sum.inl x ∈ comp.2.supp

/-- The right-part vertex set `B ∩ comp` of a monochromatic connected component `comp` in a
bipartite graph on `Fin n ⊕ Fin n`. -/
noncomputable def rightSide {n : ℕ} {G : SimpleGraph (Fin n ⊕ Fin n)}
    {C : G.EdgeLabeling Bool} (comp : MonochromaticComponent C) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun y ↦ Sum.inr y ∈ comp.2.supp

/-- Membership in `leftSide comp`. -/
@[simp]
theorem mem_leftSide {n : ℕ} {G : SimpleGraph (Fin n ⊕ Fin n)}
    {C : G.EdgeLabeling Bool} {comp : MonochromaticComponent C} {x : Fin n} :
    x ∈ leftSide comp ↔ Sum.inl x ∈ comp.2.supp := by
  classical
  simp [leftSide]

/-- Membership in `rightSide comp`. -/
@[simp]
theorem mem_rightSide {n : ℕ} {G : SimpleGraph (Fin n ⊕ Fin n)}
    {C : G.EdgeLabeling Bool} {comp : MonochromaticComponent C} {y : Fin n} :
    y ∈ rightSide comp ↔ Sum.inr y ∈ comp.2.supp := by
  classical
  simp [rightSide]

/-- By maximality of a monochromatic connected component `comp`, any edge of `G` between
`leftSide comp` and `Finset.univ \ rightSide comp` receives the opposite colour `!comp.1`. -/
theorem color_eq_not_of_mem_leftSide_of_not_mem_rightSide {n : ℕ}
    {G : SimpleGraph (Fin n ⊕ Fin n)} {C : G.EdgeLabeling Bool}
    (comp : MonochromaticComponent C) {x y : Fin n}
    (hx : x ∈ leftSide comp) (hy : y ∉ rightSide comp)
    (hadj : G.Adj (Sum.inl x) (Sum.inr y)) :
    C.get (Sum.inl x) (Sum.inr y) hadj = !comp.1 := by
  rw [mem_leftSide, SimpleGraph.ConnectedComponent.mem_supp_iff] at hx
  rw [mem_rightSide, SimpleGraph.ConnectedComponent.mem_supp_iff] at hy
  by_cases hcol : C.get (Sum.inl x) (Sum.inr y) hadj = comp.1
  · exfalso
    apply hy
    have hadj_c : (C.labelGraph comp.1).Adj (Sum.inl x) (Sum.inr y) := by
      rw [SimpleGraph.EdgeLabeling.labelGraph_adj]
      exact ⟨hadj, hcol⟩
    exact (SimpleGraph.ConnectedComponent.eq.mpr hadj_c.reachable).symm.trans hx
  · cases hval : C.get (Sum.inl x) (Sum.inr y) hadj <;> cases hc : comp.1 <;>
      simp_all

/-- By maximality of a monochromatic connected component `comp`, any edge of `G` between
`Finset.univ \ leftSide comp` and `rightSide comp` receives the opposite colour `!comp.1`. -/
theorem color_eq_not_of_not_mem_leftSide_of_mem_rightSide {n : ℕ}
    {G : SimpleGraph (Fin n ⊕ Fin n)} {C : G.EdgeLabeling Bool}
    (comp : MonochromaticComponent C) {x y : Fin n}
    (hx : x ∉ leftSide comp) (hy : y ∈ rightSide comp)
    (hadj : G.Adj (Sum.inl x) (Sum.inr y)) :
    C.get (Sum.inl x) (Sum.inr y) hadj = !comp.1 := by
  rw [mem_leftSide, SimpleGraph.ConnectedComponent.mem_supp_iff] at hx
  rw [mem_rightSide, SimpleGraph.ConnectedComponent.mem_supp_iff] at hy
  by_cases hcol : C.get (Sum.inl x) (Sum.inr y) hadj = comp.1
  · exfalso
    apply hx
    have hadj_c : (C.labelGraph comp.1).Adj (Sum.inl x) (Sum.inr y) := by
      rw [SimpleGraph.EdgeLabeling.labelGraph_adj]
      exact ⟨hadj, hcol⟩
    exact (SimpleGraph.ConnectedComponent.eq.mpr hadj_c.reachable).trans hy
  · cases hval : C.get (Sum.inl x) (Sum.inr y) hadj <;> cases hc : comp.1 <;>
      simp_all

/-- Any edge of `G` joining two distinct monochromatic components of the same colour `c` must
receive the opposite colour `!c`. -/
theorem color_eq_not_of_mem_leftSide_of_mem_rightSide_of_ne {n : ℕ}
    {G : SimpleGraph (Fin n ⊕ Fin n)} {C : G.EdgeLabeling Bool}
    {comp₁ comp₂ : MonochromaticComponent C} {c : Bool}
    (hc₁ : comp₁.1 = c) (hc₂ : comp₂.1 = c) (hne : comp₁ ≠ comp₂)
    {x y : Fin n} (hx : x ∈ leftSide comp₁) (hy : y ∈ rightSide comp₂)
    (hadj : G.Adj (Sum.inl x) (Sum.inr y)) :
    C.get (Sum.inl x) (Sum.inr y) hadj = !c := by
  have hy_not : y ∉ rightSide comp₁ := by
    intro hy₁
    apply hne
    rcases comp₁ with ⟨c₁, K₁⟩
    rcases comp₂ with ⟨c₂, K₂⟩
    dsimp only at hc₁ hc₂
    subst hc₁ hc₂
    congr 1
    rw [mem_rightSide, SimpleGraph.ConnectedComponent.mem_supp_iff] at hy₁ hy
    exact hy₁.symm.trans hy
  simpa [hc₁] using color_eq_not_of_mem_leftSide_of_not_mem_rightSide comp₁ hx hy_not hadj

/-- Flipping the two colours via `C.compRight Bool.not` preserves `HasMonochromaticCover`. -/
theorem hasMonochromaticCover_compRight_not_iff {V : Type*} (G : SimpleGraph V)
    (C : G.EdgeLabeling Bool) (k : ℕ) :
    HasMonochromaticCover G (C.compRight Bool.not) k ↔ HasMonochromaticCover G C k := by
  let hiso : ∀ b : Bool, (C.compRight Bool.not).labelGraph b ≃g C.labelGraph (!b) := fun b ↦
    { toEquiv := Equiv.refl V
      map_rel_iff' := by
        intro u v
        rw [Equiv.refl_apply, Equiv.refl_apply,
          SimpleGraph.EdgeLabeling.labelGraph_adj, SimpleGraph.EdgeLabeling.labelGraph_adj]
        refine exists_congr fun h ↦ ?_
        rw [SimpleGraph.EdgeLabeling.compRight_apply]
        cases b <;> cases C ⟨s(u, v), h⟩ <;> decide }
  let fwd : MonochromaticComponent (C.compRight Bool.not) → MonochromaticComponent C :=
    fun comp ↦ ⟨!comp.1, SimpleGraph.Iso.connectedComponentEquiv (hiso comp.1) comp.2⟩
  let bwd : MonochromaticComponent C → MonochromaticComponent (C.compRight Bool.not) :=
    fun comp ↦ ⟨!comp.1, SimpleGraph.Iso.connectedComponentEquiv (hiso (!comp.1)).symm
      (by simpa using comp.2)⟩
  have hsupp_fwd : ∀ comp v, v ∈ (fwd comp).2.supp ↔ v ∈ comp.2.supp := by
    rintro ⟨b, K⟩ v
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff,
      SimpleGraph.ConnectedComponent.mem_supp_iff]
    dsimp only [fwd]
    rw [eq_comm, ← Equiv.eq_symm_apply]
    simp [hiso, eq_comm]
  have hsupp_bwd : ∀ comp v, v ∈ (bwd comp).2.supp ↔ v ∈ comp.2.supp := by
    rintro ⟨b, K⟩ v
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff,
      SimpleGraph.ConnectedComponent.mem_supp_iff]
    cases b <;>
    · dsimp only [bwd]
      rw [eq_comm, ← Equiv.eq_symm_apply]
      simp [hiso, eq_comm]
      rfl
  refine ⟨?_, ?_⟩
  · rintro ⟨S, hSfin, hScard, hScov⟩
    refine ⟨fwd '' S, hSfin.image fwd, (Set.ncard_image_le hSfin).trans hScard, fun v ↦ ?_⟩
    obtain ⟨comp, hcomp, hv⟩ := hScov v
    exact ⟨fwd comp, Set.mem_image_of_mem fwd hcomp, (hsupp_fwd comp v).mpr hv⟩
  · rintro ⟨S, hSfin, hScard, hScov⟩
    refine ⟨bwd '' S, hSfin.image bwd, (Set.ncard_image_le hSfin).trans hScard, fun v ↦ ?_⟩
    obtain ⟨comp, hcomp, hv⟩ := hScov v
    exact ⟨bwd comp, Set.mem_image_of_mem bwd hcomp, (hsupp_bwd comp v).mpr hv⟩

/-- Swapping the two vertex parts of `G : SimpleGraph (Fin n ⊕ Fin n)` along `Equiv.sumComm`. -/
@[expose] def swapBipartiteGraph {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n)) :
    SimpleGraph (Fin n ⊕ Fin n) :=
  G.comap (Equiv.sumComm (Fin n) (Fin n))

/-- Adjacency characterization for `swapBipartiteGraph`. -/
@[simp]
theorem swapBipartiteGraph_adj {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n))
    (u v : Fin n ⊕ Fin n) :
    (swapBipartiteGraph G).Adj u v ↔
      G.Adj (Equiv.sumComm (Fin n) (Fin n) u) (Equiv.sumComm (Fin n) (Fin n) v) :=
  Iff.rfl

/-- Pulling back an edge labeling `C` along the bipartition swap `Equiv.sumComm (Fin n) (Fin n)`. -/
@[expose] def swapEdgeLabeling {n : ℕ} {G : SimpleGraph (Fin n ⊕ Fin n)}
    (C : G.EdgeLabeling Bool) : (swapBipartiteGraph G).EdgeLabeling Bool :=
  C.pullback ⟨Equiv.sumComm (Fin n) (Fin n), fun {_ _} h ↦ h⟩

/-- Edge colour characterization for `swapEdgeLabeling`. -/
@[simp]
theorem swapEdgeLabeling_get {n : ℕ} {G : SimpleGraph (Fin n ⊕ Fin n)}
    (C : G.EdgeLabeling Bool) (u v : Fin n ⊕ Fin n)
    (h : (swapBipartiteGraph G).Adj u v) :
    (swapEdgeLabeling C).get u v h =
      C.get (Equiv.sumComm (Fin n) (Fin n) u) (Equiv.sumComm (Fin n) (Fin n) v)
        ((swapBipartiteGraph_adj G u v).mp h) :=
  rfl

/-- Graph isomorphism between the `b`-coloured subgraph of `C.compRight Bool.not` and the
`!b`-coloured subgraph of `C`. -/
@[expose] def flipLabelGraphIso {V : Type*} (G : SimpleGraph V) (C : G.EdgeLabeling Bool)
    (b : Bool) : (C.compRight Bool.not).labelGraph b ≃g C.labelGraph (!b) where
  toEquiv := Equiv.refl V
  map_rel_iff' := by
    intro u v
    rw [Equiv.refl_apply, Equiv.refl_apply,
      SimpleGraph.EdgeLabeling.labelGraph_adj, SimpleGraph.EdgeLabeling.labelGraph_adj]
    refine exists_congr fun h ↦ ?_
    rw [SimpleGraph.EdgeLabeling.compRight_apply]
    cases b <;> cases C ⟨s(u, v), h⟩ <;> decide

/-- Transport a monochromatic component of `C` to `C.compRight Bool.not`. -/
@[expose] noncomputable def flipComponent {V : Type*} {G : SimpleGraph V}
    {C : G.EdgeLabeling Bool} (comp : MonochromaticComponent C) :
    MonochromaticComponent (C.compRight Bool.not) :=
  ⟨!comp.1, SimpleGraph.Iso.connectedComponentEquiv (flipLabelGraphIso G C (!comp.1)).symm
    (by simpa using comp.2)⟩

/-- Colour of `flipComponent comp`. -/
@[simp]
theorem flipComponent_fst {V : Type*} {G : SimpleGraph V} {C : G.EdgeLabeling Bool}
    (comp : MonochromaticComponent C) :
    (flipComponent comp).1 = !comp.1 :=
  rfl

/-- Vertex support membership for `flipComponent comp`. -/
theorem mem_supp_flipComponent {V : Type*} {G : SimpleGraph V} {C : G.EdgeLabeling Bool}
    (comp : MonochromaticComponent C) (v : V) :
    v ∈ (flipComponent comp).2.supp ↔ v ∈ comp.2.supp := by
  rcases comp with ⟨b, K⟩
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff,
    SimpleGraph.ConnectedComponent.mem_supp_iff]
  cases b <;>
  · dsimp only [flipComponent]
    rw [eq_comm, ← Equiv.eq_symm_apply]
    simp [flipLabelGraphIso, eq_comm]
    rfl

/-- Left-part vertex set of `flipComponent comp`. -/
@[simp]
theorem leftSide_flipComponent {n : ℕ} {G : SimpleGraph (Fin n ⊕ Fin n)}
    {C : G.EdgeLabeling Bool} (comp : MonochromaticComponent C) :
    leftSide (flipComponent comp) = leftSide comp := by
  ext x
  simp only [mem_leftSide, mem_supp_flipComponent]

/-- Right-part vertex set of `flipComponent comp`. -/
@[simp]
theorem rightSide_flipComponent {n : ℕ} {G : SimpleGraph (Fin n ⊕ Fin n)}
    {C : G.EdgeLabeling Bool} (comp : MonochromaticComponent C) :
    rightSide (flipComponent comp) = rightSide comp := by
  ext y
  simp only [mem_rightSide, mem_supp_flipComponent]

/-- Graph isomorphism between the `c`-coloured subgraph of `swapEdgeLabeling C` and that of `C`. -/
@[expose] def swapLabelGraphIso {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n))
    (C : G.EdgeLabeling Bool) (c : Bool) :
    (swapEdgeLabeling C).labelGraph c ≃g C.labelGraph c where
  toEquiv := Equiv.sumComm (Fin n) (Fin n)
  map_rel_iff' := by
    intro u v
    simp only [SimpleGraph.EdgeLabeling.labelGraph_adj]
    rfl

/-- Transport a monochromatic component across `swapBipartiteGraph` / `swapEdgeLabeling`. -/
@[expose] noncomputable def swapComponent {n : ℕ} {G : SimpleGraph (Fin n ⊕ Fin n)}
    {C : G.EdgeLabeling Bool} (comp : MonochromaticComponent C) :
    MonochromaticComponent (swapEdgeLabeling C) :=
  ⟨comp.1, SimpleGraph.Iso.connectedComponentEquiv (swapLabelGraphIso G C comp.1).symm comp.2⟩

/-- Colour of `swapComponent comp`. -/
@[simp]
theorem swapComponent_fst {n : ℕ} {G : SimpleGraph (Fin n ⊕ Fin n)}
    {C : G.EdgeLabeling Bool} (comp : MonochromaticComponent C) :
    (swapComponent comp).1 = comp.1 :=
  rfl

/-- Vertex support membership for `swapComponent comp`. -/
theorem mem_supp_swapComponent {n : ℕ} {G : SimpleGraph (Fin n ⊕ Fin n)}
    {C : G.EdgeLabeling Bool} (comp : MonochromaticComponent C) (v : Fin n ⊕ Fin n) :
    v ∈ (swapComponent comp).2.supp ↔ Equiv.sumComm (Fin n) (Fin n) v ∈ comp.2.supp := by
  rcases comp with ⟨c, K⟩
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff,
    SimpleGraph.ConnectedComponent.mem_supp_iff]
  dsimp only [swapComponent]
  rw [eq_comm, ← Equiv.eq_symm_apply]
  simp [swapLabelGraphIso, eq_comm]

/-- Left-part vertex set of `swapComponent comp`. -/
@[simp]
theorem leftSide_swapComponent {n : ℕ} {G : SimpleGraph (Fin n ⊕ Fin n)}
    {C : G.EdgeLabeling Bool} (comp : MonochromaticComponent C) :
    leftSide (swapComponent comp) = rightSide comp := by
  ext y
  rw [mem_leftSide, mem_rightSide, mem_supp_swapComponent]
  rfl

/-- Right-part vertex set of `swapComponent comp`. -/
@[simp]
theorem rightSide_swapComponent {n : ℕ} {G : SimpleGraph (Fin n ⊕ Fin n)}
    {C : G.EdgeLabeling Bool} (comp : MonochromaticComponent C) :
    rightSide (swapComponent comp) = leftSide comp := by
  ext x
  rw [mem_rightSide, mem_leftSide, mem_supp_swapComponent]
  rfl

/-- Transport a monochromatic component of `C.compRight Bool.not` back to `C`. -/
@[expose] noncomputable def unflipComponent {V : Type*} {G : SimpleGraph V}
    {C : G.EdgeLabeling Bool} (comp : MonochromaticComponent (C.compRight Bool.not)) :
    MonochromaticComponent C :=
  ⟨!comp.1, SimpleGraph.Iso.connectedComponentEquiv (flipLabelGraphIso G C comp.1) comp.2⟩

/-- Colour of `unflipComponent comp`. -/
@[simp]
theorem unflipComponent_fst {V : Type*} {G : SimpleGraph V} {C : G.EdgeLabeling Bool}
    (comp : MonochromaticComponent (C.compRight Bool.not)) :
    (unflipComponent comp).1 = !comp.1 :=
  rfl

/-- Vertex support membership for `unflipComponent comp`. -/
theorem mem_supp_unflipComponent {V : Type*} {G : SimpleGraph V} {C : G.EdgeLabeling Bool}
    (comp : MonochromaticComponent (C.compRight Bool.not)) (v : V) :
    v ∈ (unflipComponent comp).2.supp ↔ v ∈ comp.2.supp := by
  rcases comp with ⟨b, K⟩
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff,
    SimpleGraph.ConnectedComponent.mem_supp_iff]
  dsimp only [unflipComponent]
  rw [eq_comm, ← Equiv.eq_symm_apply]
  simp [flipLabelGraphIso, eq_comm]

/-- Left-part vertex set of `unflipComponent comp`. -/
@[simp]
theorem leftSide_unflipComponent {n : ℕ} {G : SimpleGraph (Fin n ⊕ Fin n)}
    {C : G.EdgeLabeling Bool} (comp : MonochromaticComponent (C.compRight Bool.not)) :
    leftSide (unflipComponent comp) = leftSide comp := by
  ext x
  simp only [mem_leftSide, mem_supp_unflipComponent]

/-- Right-part vertex set of `unflipComponent comp`. -/
@[simp]
theorem rightSide_unflipComponent {n : ℕ} {G : SimpleGraph (Fin n ⊕ Fin n)}
    {C : G.EdgeLabeling Bool} (comp : MonochromaticComponent (C.compRight Bool.not)) :
    rightSide (unflipComponent comp) = rightSide comp := by
  ext y
  simp only [mem_rightSide, mem_supp_unflipComponent]

/-- Transport a monochromatic component of `swapEdgeLabeling C` back to `C`. -/
@[expose] noncomputable def unswapComponent {n : ℕ} {G : SimpleGraph (Fin n ⊕ Fin n)}
    {C : G.EdgeLabeling Bool} (comp : MonochromaticComponent (swapEdgeLabeling C)) :
    MonochromaticComponent C :=
  ⟨comp.1, SimpleGraph.Iso.connectedComponentEquiv (swapLabelGraphIso G C comp.1) comp.2⟩

/-- Colour of `unswapComponent comp`. -/
@[simp]
theorem unswapComponent_fst {n : ℕ} {G : SimpleGraph (Fin n ⊕ Fin n)}
    {C : G.EdgeLabeling Bool} (comp : MonochromaticComponent (swapEdgeLabeling C)) :
    (unswapComponent comp).1 = comp.1 :=
  rfl

/-- Vertex support membership for `unswapComponent comp`. -/
theorem mem_supp_unswapComponent {n : ℕ} {G : SimpleGraph (Fin n ⊕ Fin n)}
    {C : G.EdgeLabeling Bool} (comp : MonochromaticComponent (swapEdgeLabeling C))
    (v : Fin n ⊕ Fin n) :
    v ∈ (unswapComponent comp).2.supp ↔
      Equiv.sumComm (Fin n) (Fin n) v ∈ comp.2.supp := by
  rcases comp with ⟨c, K⟩
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff,
    SimpleGraph.ConnectedComponent.mem_supp_iff]
  dsimp only [unswapComponent]
  rw [eq_comm, ← Equiv.eq_symm_apply]
  simp [swapLabelGraphIso, eq_comm]

/-- Left-part vertex set of `unswapComponent comp`. -/
@[simp]
theorem leftSide_unswapComponent {n : ℕ} {G : SimpleGraph (Fin n ⊕ Fin n)}
    {C : G.EdgeLabeling Bool} (comp : MonochromaticComponent (swapEdgeLabeling C)) :
    leftSide (unswapComponent comp) = rightSide comp := by
  ext y
  rw [mem_leftSide, mem_rightSide, mem_supp_unswapComponent]
  rfl

/-- Right-part vertex set of `unswapComponent comp`. -/
@[simp]
theorem rightSide_unswapComponent {n : ℕ} {G : SimpleGraph (Fin n ⊕ Fin n)}
    {C : G.EdgeLabeling Bool} (comp : MonochromaticComponent (swapEdgeLabeling C)) :
    rightSide (unswapComponent comp) = leftSide comp := by
  ext x
  rw [mem_rightSide, mem_leftSide, mem_supp_unswapComponent]
  rfl

/-- Swapping the two bipartition parts preserves `HasMonochromaticCover`. -/
theorem hasMonochromaticCover_swap_iff {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n))
    (C : G.EdgeLabeling Bool) (k : ℕ) :
    HasMonochromaticCover (swapBipartiteGraph G) (swapEdgeLabeling C) k ↔
      HasMonochromaticCover G C k := by
  let φ : Fin n ⊕ Fin n ≃ Fin n ⊕ Fin n := Equiv.sumComm (Fin n) (Fin n)
  refine ⟨?_, ?_⟩
  · rintro ⟨S, hSfin, hScard, hScov⟩
    refine ⟨unswapComponent '' S, hSfin.image unswapComponent,
      (Set.ncard_image_le hSfin).trans hScard, fun v ↦ ?_⟩
    obtain ⟨comp, hcomp, hv⟩ := hScov (φ.symm v)
    refine ⟨unswapComponent comp, Set.mem_image_of_mem unswapComponent hcomp, ?_⟩
    rw [mem_supp_unswapComponent]
    simpa [φ] using hv
  · rintro ⟨S, hSfin, hScard, hScov⟩
    refine ⟨swapComponent '' S, hSfin.image swapComponent,
      (Set.ncard_image_le hSfin).trans hScard, fun v ↦ ?_⟩
    obtain ⟨comp, hcomp, hv⟩ := hScov (φ v)
    exact ⟨swapComponent comp, Set.mem_image_of_mem swapComponent hcomp,
      (mem_supp_swapComponent comp v).mpr hv⟩

end BipartiteComponentAPI

end Papers.arxiv_2609_17567
