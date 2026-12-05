module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ákos Dúcz, Anna Gujgiczer, "Domination
   and packing in graphs", arXiv:2602.18402, https://arxiv.org/abs/2602.18402. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.Domination.Packing
public import PaperLib.Combinatorics.PlanarExtremal.IndependentTriangulation
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic

import PaperLib.Combinatorics.GraphMinor.GridForcing.RibbonGenus
import PaperLib.Combinatorics.RibbonGraph.RotationMap.Planarity
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Papers.arxiv_2602_18402.Intro

/-!
# Domination and Packing in Planar Graphs

Formalization of Section 2 of Ákos Dúcz and Anna Gujgiczer, *Domination and packing in graphs*
(`arXiv:2602.18402`), verified under standard Lean axioms.

## Main declarations

- **`X`-domination and `X`-packing (Definitions 3 & 4)**:
  - `IsXDominatingSet`, `xDominationNumber`, `IsXPacking`, `xPackingNumber`, bridged directly to
    `SimpleGraph.IsSubsetDominatingSet`, `SimpleGraph.subsetDominationNumber`,
    `SimpleGraph.IsSubsetTwoPacking`, and `SimpleGraph.subsetPackingNumber` on `Xᶜ`, together with
    weak duality `xPackingNumber G X ≤ xDominationNumber G X`.
- **Minimal counterexample properties (Section 2.1)**:
  - `IsMinimalPlanarXCounterexample`: planarity, strict counterexample `7 ρ_X(G) < γ_X(G)`, and
    minimality under single-edge and single-vertex deletion.
  - `isIndepSet_of_isMinimalPlanarXCounterexample`: `X` is independent in `G`.
  - `mem_of_degree_le_seven_of_isMinimalPlanarXCounterexample`: every vertex of degree at most `7`
    lies in `X` (handling isolated vertices directly alongside positive-degree vertices).
  - `two_le_degree_of_mem_of_isMinimalPlanarXCounterexample`: every vertex in `X` has degree at
    least `2`.
  - `IsBadNeighborPair`, `IsGoodNeighborPair`, `isGoodNeighborPair_of_degree_eq_two`,
    `two_le_card_goodNeighborPairs_of_degree_eq_three`, and
    `exists_star_goodNeighborPair_of_degree_le_three`: degree-`2` and degree-`3` good-pair
    star guarantees in `N_G(x)` for `x ∈ X`.
- **Discharging method (Section 2.2)**:
  - `planar_triangulate_preserving_indepSet`, `three_le_card_of_isPlanar_of_isTriangulated`, and
    `planar_exists_adj_degree_le_seven_of_minDegree_four`: independent-preserving planar
    triangulation (with Euler small-order sharpness `3 ≤ |V|`) and the minimum-degree-`4` planar
    light-edge theorem (`∃ u v, H.Adj u v ∧ H.degree u ≤ 7 ∧ H.degree v ≤ 7`).
- **Minor contraction and main planar theorem (Section 2.3 & Eq. (1))**:
  - `contractedLowDegGraph`, `isIndepSet_contractedLowDegGraph`,
    `degree_le_contractedLowDegGraph`, `isMinor_contractedLowDegGraph`,
    `isTopologicallyPlanar_contractedLowDegGraph`, `not_isMinimalPlanarXCounterexample`.
  - `xDominationNumber_le_seven_mul_xPackingNumber_of_isTopologicallyPlanar`: `γ_X(G) ≤ 7 ρ_X(G)`
    for every finite topologically planar graph `G` and vertex subset `X`.
  - `dominationNumber_le_seven_mul_packingNumber_of_isTopologicallyPlanar`: `γ(G) ≤ 7 ρ(G)` for
    every finite topologically planar graph `G`.

## Source correspondence

- `main.tex` (Section 2, lines 162–355):
  - Definitions 3 & 4: `IsXDominatingSet`, `xDominationNumber`, `IsXPacking`, `xPackingNumber`.
  - `\label{lem:x_independent}`: `isIndepSet_of_isMinimalPlanarXCounterexample`.
  - `\label{lem:x_deg_7}`: `mem_of_degree_le_seven_of_isMinimalPlanarXCounterexample`.
  - `\label{lem:x_deg_2}`: `two_le_degree_of_mem_of_isMinimalPlanarXCounterexample`.
  - Definition 5: `IsBadNeighborPair`, `IsGoodNeighborPair`.
  - `\label{lem:good_nbr_2}`: `isGoodNeighborPair_of_degree_eq_two`.
  - `\label{lem:good_nbr_3}`: `two_le_card_goodNeighborPairs_of_degree_eq_three`,
    `exists_common_goodNeighborPairs_of_degree_eq_three`.
  - `\label{lem:triangulate}`: `planar_triangulate_preserving_indepSet`.
  - `\label{lem:discharge}`: `planar_exists_adj_degree_le_seven_of_minDegree_four`.
  - Section 2.3 & Equation (1): `contractedLowDegGraph`, `not_isMinimalPlanarXCounterexample`,
    `xDominationNumber_le_seven_mul_xPackingNumber_of_isTopologicallyPlanar`,
    `dominationNumber_le_seven_mul_packingNumber_of_isTopologicallyPlanar`.

## Formalization Notes

None (Lemma `lem:triangulate` uses the standing restriction `3 ≤ |V(H)|` for triangular faces,
verified via `three_le_card_of_isPlanar_of_isTriangulated`, and Lemma `lem:x_deg_7` handles
`d(v) = 0` via `D' ∪ {v}`).
-/

public section

namespace Papers.arxiv_2602_18402

open SimpleGraph

/-! ### 1. `X`-Domination and `X`-Packing -/

section XDominationAndPacking

variable {V : Type*}

/-- A set `D` is an `X`-dominating set of `G` if `N_G[D] ∪ X = V(G)`. -/
def IsXDominatingSet (G : SimpleGraph V) (X D : Set V) : Prop :=
  G.setClosedNeighborSet D ∪ X = Set.univ

theorem isXDominatingSet_def (G : SimpleGraph V) (X D : Set V) :
    IsXDominatingSet G X D = (G.setClosedNeighborSet D ∪ X = Set.univ) := by
  rfl

/-- Equivalence between `IsXDominatingSet G X D` and `G.IsSubsetDominatingSet Xᶜ D`. -/
@[simp, grind =]
theorem isXDominatingSet_iff {G : SimpleGraph V} {X D : Set V} :
    IsXDominatingSet G X D ↔ G.IsSubsetDominatingSet Xᶜ D := by
  rw [isXDominatingSet_def, isSubsetDominatingSet_def, Set.eq_univ_iff_forall,
    Set.subset_def]
  refine ⟨fun h v hv ↦ ?_, fun h v ↦ ?_⟩
  · rcases h v with hmem | hmem
    · exact hmem
    · exact absurd hmem hv
  · by_cases hv : v ∈ X
    · exact Or.inr hv
    · exact Or.inl (h v hv)

theorem isXDominatingSet_empty_iff {G : SimpleGraph V} {D : Set V} :
    IsXDominatingSet G ∅ D ↔ G.IsDominatingSet D := by
  simp

theorem isXDominatingSet_iff_forall {G : SimpleGraph V} {X D : Set V} :
    IsXDominatingSet G X D ↔ ∀ v, v ∉ X → v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
  rw [isXDominatingSet_iff, isSubsetDominatingSet_iff]
  rfl

theorem IsXDominatingSet.of_le {G H : SimpleGraph V} {X D : Set V} (hGH : G ≤ H)
    (hD : IsXDominatingSet G X D) : IsXDominatingSet H X D :=
  isXDominatingSet_iff.mpr ((isXDominatingSet_iff.mp hD).of_le hGH)

/-- A set `P` is an `X`-packing of `G` if `P` is disjoint from `X` and `P` is a `2`-packing
in `G`. -/
def IsXPacking (G : SimpleGraph V) (X P : Set V) : Prop :=
  Disjoint X P ∧ G.IsTwoPacking P

theorem isXPacking_def (G : SimpleGraph V) (X P : Set V) :
    IsXPacking G X P = (Disjoint X P ∧ G.IsTwoPacking P) := by
  rfl

/-- Equivalence between `IsXPacking G X P` and `G.IsSubsetTwoPacking Xᶜ P`. -/
@[simp, grind =]
theorem isXPacking_iff {G : SimpleGraph V} {X P : Set V} :
    IsXPacking G X P ↔ G.IsSubsetTwoPacking Xᶜ P := by
  rw [isXPacking_def, isSubsetTwoPacking_iff, Set.subset_compl_iff_disjoint_left]

theorem isXPacking_empty_iff {G : SimpleGraph V} {P : Set V} :
    IsXPacking G ∅ P ↔ G.IsTwoPacking P := by
  simp

/-- The `X`-domination number `γ_X(G)` of a finite graph `G`: the minimum size of an
`X`-dominating set of `G`. -/
noncomputable def xDominationNumber [Fintype V] (G : SimpleGraph V) (X : Set V) : ℕ :=
  G.subsetDominationNumber Xᶜ

theorem xDominationNumber_def [Fintype V] (G : SimpleGraph V) (X : Set V) :
    xDominationNumber G X = G.subsetDominationNumber Xᶜ := by
  rfl

theorem xDominationNumber_eq_sInf [Fintype V] (G : SimpleGraph V) (X : Set V) :
    xDominationNumber G X =
      sInf {k | ∃ D : Finset V, IsXDominatingSet G X (D : Set V) ∧ D.card = k} := by
  rw [xDominationNumber_def, G.subsetDominationNumber_def]
  simp only [isXDominatingSet_iff]

@[simp]
theorem xDominationNumber_empty [Fintype V] (G : SimpleGraph V) :
    xDominationNumber G ∅ = G.dominationNumber := by
  simp [xDominationNumber_def]

theorem exists_isXDominatingSet_card_eq_xDominationNumber [Fintype V] (G : SimpleGraph V)
    (X : Set V) :
    ∃ D : Finset V, IsXDominatingSet G X (D : Set V) ∧ D.card = xDominationNumber G X := by
  obtain ⟨D, hD, hcard⟩ := G.exists_isSubsetDominatingSet_card_eq_subsetDominationNumber Xᶜ
  exact ⟨D, isXDominatingSet_iff.mpr hD, hcard⟩

theorem xDominationNumber_le_of_isXDominatingSet [Fintype V] {G : SimpleGraph V} {X : Set V}
    {D : Finset V} (hD : IsXDominatingSet G X (D : Set V)) :
    xDominationNumber G X ≤ D.card :=
  G.subsetDominationNumber_le_of_isSubsetDominatingSet (isXDominatingSet_iff.mp hD)

/-- The `X`-packing number `ρ_X(G)` of a finite graph `G`: the maximum size of an `X`-packing
of `G`. -/
noncomputable def xPackingNumber [Fintype V] (G : SimpleGraph V) (X : Set V) : ℕ :=
  G.subsetPackingNumber Xᶜ

theorem xPackingNumber_def [Fintype V] (G : SimpleGraph V) (X : Set V) :
    xPackingNumber G X = G.subsetPackingNumber Xᶜ := by
  rfl

theorem xPackingNumber_eq_sSup [Fintype V] (G : SimpleGraph V) (X : Set V) :
    xPackingNumber G X =
      sSup {k | ∃ P : Finset V, IsXPacking G X (P : Set V) ∧ P.card = k} := by
  rw [xPackingNumber_def, G.subsetPackingNumber_def]
  simp only [isXPacking_iff]

@[simp]
theorem xPackingNumber_empty [Fintype V] (G : SimpleGraph V) :
    xPackingNumber G ∅ = G.packingNumber := by
  simp [xPackingNumber_def]

theorem exists_isXPacking_card_eq_xPackingNumber [Fintype V] (G : SimpleGraph V) (X : Set V) :
    ∃ P : Finset V, IsXPacking G X (P : Set V) ∧ P.card = xPackingNumber G X := by
  obtain ⟨P, hP, hcard⟩ := G.exists_isSubsetTwoPacking_card_eq_subsetPackingNumber Xᶜ
  exact ⟨P, isXPacking_iff.mpr hP, hcard⟩

theorem le_xPackingNumber_of_isXPacking [Fintype V] {G : SimpleGraph V} {X : Set V}
    {P : Finset V} (hP : IsXPacking G X (P : Set V)) :
    P.card ≤ xPackingNumber G X :=
  G.le_subsetPackingNumber_of_isSubsetTwoPacking (isXPacking_iff.mp hP)

/-- Weak duality for relativized invariants: `ρ_X(G) ≤ γ_X(G)`. -/
theorem xPackingNumber_le_xDominationNumber [Fintype V] (G : SimpleGraph V) (X : Set V) :
    xPackingNumber G X ≤ xDominationNumber G X :=
  G.subsetPackingNumber_le_subsetDominationNumber Xᶜ

end XDominationAndPacking

/-! ### 2. Minimal Counterexample Properties (Section 2.1) -/

section MinimalCounterexample

variable {V : Type*}

/-- Minimality predicate for a planar counterexample `(G, X)` to `γ_X(G) ≤ 7 ρ_X(G)`:
`G` is topologically planar, `7 ρ_X(G) < γ_X(G)`, and every graph obtained from `G` by deleting
an edge or deleting a vertex satisfies the bound for every target subset. -/
def IsMinimalPlanarXCounterexample [Fintype V] (G : SimpleGraph V) (X : Set V) : Prop :=
  G.IsTopologicallyPlanar ∧
    7 * xPackingNumber G X < xDominationNumber G X ∧
    (∀ e ∈ G.edgeSet,
      xDominationNumber (G.deleteEdges {e}) X ≤ 7 * xPackingNumber (G.deleteEdges {e}) X) ∧
    (∀ (v : V) [Fintype {u : V | u ≠ v}] (X' : Set {u : V | u ≠ v}),
      xDominationNumber (G.induce {u : V | u ≠ v}) X' ≤
        7 * xPackingNumber (G.induce {u : V | u ≠ v}) X')

theorem isMinimalPlanarXCounterexample_def [Fintype V] (G : SimpleGraph V) (X : Set V) :
    IsMinimalPlanarXCounterexample G X =
      (G.IsTopologicallyPlanar ∧
        7 * xPackingNumber G X < xDominationNumber G X ∧
        (∀ e ∈ G.edgeSet,
          xDominationNumber (G.deleteEdges {e}) X ≤ 7 * xPackingNumber (G.deleteEdges {e}) X) ∧
        (∀ (v : V) [Fintype {u : V | u ≠ v}] (X' : Set {u : V | u ≠ v}),
          xDominationNumber (G.induce {u : V | u ≠ v}) X' ≤
            7 * xPackingNumber (G.induce {u : V | u ≠ v}) X')) := by
  rfl

@[simp, grind =]
theorem isMinimalPlanarXCounterexample_iff [Fintype V] {G : SimpleGraph V} {X : Set V} :
    IsMinimalPlanarXCounterexample G X ↔
      G.IsTopologicallyPlanar ∧
        7 * xPackingNumber G X < xDominationNumber G X ∧
        (∀ e ∈ G.edgeSet,
          xDominationNumber (G.deleteEdges {e}) X ≤ 7 * xPackingNumber (G.deleteEdges {e}) X) ∧
        (∀ (v : V) [Fintype {u : V | u ≠ v}] (X' : Set {u : V | u ≠ v}),
          xDominationNumber (G.induce {u : V | u ≠ v}) X' ≤
            7 * xPackingNumber (G.induce {u : V | u ≠ v}) X') := by
  rw [isMinimalPlanarXCounterexample_def]

/-- In a minimal planar counterexample `(G, X)`, the vertex subset `X` is independent in `G`. -/
theorem isIndepSet_of_isMinimalPlanarXCounterexample [Fintype V] {G : SimpleGraph V}
    {X : Set V} (hmin : IsMinimalPlanarXCounterexample G X) : G.IsIndepSet X := by
  intro x₁ hx₁ x₂ hx₂ _ hadj
  let e : Sym2 V := s(x₁, x₂)
  let G' : SimpleGraph V := G.deleteEdges {e}
  have he : e ∈ G.edgeSet := hadj
  have hle : G' ≤ G := G.deleteEdges_le {e}
  have hbound : xDominationNumber G' X ≤ 7 * xPackingNumber G' X := hmin.2.2.1 e he
  obtain ⟨D', hD', hD'_card⟩ := exists_isXDominatingSet_card_eq_xDominationNumber G' X
  obtain ⟨P', hP', hP'_card⟩ := exists_isXPacking_card_eq_xPackingNumber G' X
  have hD : IsXDominatingSet G X (D' : Set V) := hD'.of_le hle
  have hP : IsXPacking G X (P' : Set V) := by
    refine ⟨hP'.1, ?_⟩
    rw [isTwoPacking_iff]
    intro p₁ hp₁ p₂ hp₂ hpne
    rw [Set.disjoint_left]
    intro w hw₁ hw₂
    have hp₁_notX : p₁ ∉ X := Set.disjoint_right.mp hP'.1 hp₁
    have hp₂_notX : p₂ ∉ X := Set.disjoint_right.mp hP'.1 hp₂
    have hnot_mem_edge : ∀ p : V, p ∉ X → ∀ u : V, G.Adj p u → G'.Adj p u := by
      intro p hpX u hpu
      rw [SimpleGraph.deleteEdges_adj]
      refine ⟨hpu, ?_⟩
      intro hmem
      rw [Set.mem_singleton_iff] at hmem
      have hpin : p ∈ e := by rw [← hmem]; exact Sym2.mem_mk_left p u
      rcases Sym2.mem_iff.mp hpin with rfl | rfl
      · exact hpX hx₁
      · exact hpX hx₂
    have hw₁' : w ∈ G'.closedNeighborSet p₁ := by
      rcases (G.mem_closedNeighborSet p₁ w).mp hw₁ with hw_eq | hpu
      · rw [hw_eq]; exact G'.self_mem_closedNeighborSet p₁
      · exact (G'.mem_closedNeighborSet p₁ w).mpr (Or.inr (hnot_mem_edge p₁ hp₁_notX w hpu))
    have hw₂' : w ∈ G'.closedNeighborSet p₂ := by
      rcases (G.mem_closedNeighborSet p₂ w).mp hw₂ with hw_eq | hpu
      · rw [hw_eq]; exact G'.self_mem_closedNeighborSet p₂
      · exact (G'.mem_closedNeighborSet p₂ w).mpr (Or.inr (hnot_mem_edge p₂ hp₂_notX w hpu))
    have hdisj' := (G'.isTwoPacking_iff (P' : Set V)).mp hP'.2 hp₁ hp₂ hpne
    exact Set.disjoint_left.mp hdisj' hw₁' hw₂'
  have hγ := xDominationNumber_le_of_isXDominatingSet hD
  have hρ := le_xPackingNumber_of_isXPacking hP
  have hlt := hmin.2.1
  omega

private lemma isXDominatingSet_map_of_mem {G : SimpleGraph V} {X : Set V} {x : V} (hx : x ∈ X)
    {D' : Finset {u : V | u ≠ x}}
    (hD' : IsXDominatingSet (G.induce {u : V | u ≠ x}) (Subtype.val ⁻¹' X)
      (D' : Set {u : V | u ≠ x})) :
    IsXDominatingSet G X ((D'.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V) := by
  rw [isXDominatingSet_iff_forall]
  intro u huX
  have hux : u ≠ x := fun h ↦ huX (h ▸ hx)
  let u' : {u : V | u ≠ x} := ⟨u, hux⟩
  rcases (isXDominatingSet_iff_forall.mp hD') u' huX with hu'D | ⟨d', hd'D, hadj⟩
  · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨u', hu'D, rfl⟩))
  · exact Or.inr ⟨d'.1, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨d', hd'D, rfl⟩), hadj⟩

private lemma isXPacking_map_of_mem_induce {G : SimpleGraph V} {X : Set V} {x : V}
    {P' : Finset {u : V | u ≠ x}}
    (hP' : IsXPacking (G.induce {u : V | u ≠ x}) (Subtype.val ⁻¹' X)
      (P' : Set {u : V | u ≠ x}))
    (hnox : ∀ p₁ ∈ P', ∀ p₂ ∈ P', p₁ ≠ p₂ →
      x ∈ G.closedNeighborSet p₁.1 → x ∈ G.closedNeighborSet p₂.1 → False) :
    IsXPacking G X ((P'.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V) := by
  let S : Set V := {u : V | u ≠ x}
  let G' := G.induce S
  refine ⟨?_, ?_⟩
  · rw [Finset.coe_map, Set.disjoint_left]
    rintro u huX ⟨p, hpP, hpu⟩
    dsimp at hpu
    rw [← hpu] at huX
    exact Set.disjoint_right.mp hP'.1 (Finset.mem_coe.mpr hpP) huX
  · rw [Finset.coe_map, isTwoPacking_iff]
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hpne
    have hpne' : p₁ ≠ p₂ := fun h ↦ hpne (congrArg Subtype.val h)
    rw [Set.disjoint_left]
    intro w hw₁ hw₂
    have hwx : w ≠ x := fun h ↦ hnox p₁ hp₁ p₂ hp₂ hpne' (h ▸ hw₁) (h ▸ hw₂)
    let w' : S := ⟨w, hwx⟩
    have hw₁' : w' ∈ G'.closedNeighborSet p₁ := by
      rcases (G.mem_closedNeighborSet p₁.1 w).mp hw₁ with h | h
      · exact (G'.mem_closedNeighborSet p₁ w').mpr (Or.inl (Subtype.ext h))
      · exact (G'.mem_closedNeighborSet p₁ w').mpr (Or.inr h)
    have hw₂' : w' ∈ G'.closedNeighborSet p₂ := by
      rcases (G.mem_closedNeighborSet p₂.1 w).mp hw₂ with h | h
      · exact (G'.mem_closedNeighborSet p₂ w').mpr (Or.inl (Subtype.ext h))
      · exact (G'.mem_closedNeighborSet p₂ w').mpr (Or.inr h)
    have hdisj' := (G'.isTwoPacking_iff (P' : Set S)).mp hP'.2 hp₁ hp₂ hpne'
    exact Set.disjoint_left.mp hdisj' hw₁' hw₂'

private lemma isXPacking_map_of_secondOpenNeighborSet [DecidableEq V] {G : SimpleGraph V}
    {X : Set V} {v : V} (hvX : v ∉ X) {P' : Finset {u : V | u ≠ v}}
    (hP' : IsXPacking (G.induce {u : V | u ≠ v})
      (Subtype.val ⁻¹' (X ∪ secondOpenNeighborSet G v)) (P' : Set {u : V | u ≠ v})) :
    IsXPacking G X
      ((insert v (P'.map ⟨Subtype.val, Subtype.val_injective⟩) : Finset V) : Set V) := by
  let S : Set V := {u : V | u ≠ v}
  let G' := G.induce S
  let X' : Set S := Subtype.val ⁻¹' (X ∪ secondOpenNeighborSet G v)
  have hdisj_notX : ∀ p ∈ P', p.1 ∉ X ∧ p.1 ∉ secondOpenNeighborSet G v := by
    intro p hp
    have h := Set.disjoint_right.mp hP'.1 (Finset.mem_coe.mpr hp)
    simpa [X'] using h
  refine ⟨?_, ?_⟩
  · rw [Finset.coe_insert, Finset.coe_map, Set.disjoint_left]
    intro x hxX hxP
    rcases Set.mem_insert_iff.mp hxP with rfl | ⟨p, hpP, hpx⟩
    · exact hvX hxX
    · dsimp at hpx; rw [← hpx] at hxX
      exact (hdisj_notX p hpP).1 hxX
  · rw [Finset.coe_insert, Finset.coe_map, isTwoPacking_iff]
    intro x hx y hy hxy
    rw [Set.disjoint_left]
    intro w hwx hwy
    have hno_close_v : ∀ p ∈ P', w ∈ G.closedNeighborSet v → w ∈ G.closedNeighborSet p.1 →
        False := by
      intro p hp hwv hwp
      have hp_notN2 : p.1 ∉ secondOpenNeighborSet G v := (hdisj_notX p hp).2
      rcases (G.mem_closedNeighborSet v w).mp hwv with hwv_eq | hvw
      · rw [hwv_eq] at hwp
        rcases (G.mem_closedNeighborSet p.1 v).mp hwp with hvp | hpv
        · exact p.2 hvp.symm
        · exact hp_notN2 ((mem_secondOpenNeighborSet_iff).mpr ⟨p.2, Or.inl hpv⟩)
      · rcases (G.mem_closedNeighborSet p.1 w).mp hwp with rfl | hpw
        · exact hp_notN2 ((mem_secondOpenNeighborSet_iff).mpr ⟨p.2, Or.inl hvw.symm⟩)
        · exact hp_notN2 ((mem_secondOpenNeighborSet_iff).mpr ⟨p.2, Or.inr ⟨w, hpw, hvw.symm⟩⟩)
    rcases Set.mem_insert_iff.mp hx with rfl | ⟨px, hpx, rfl⟩
    · rcases Set.mem_insert_iff.mp hy with rfl | ⟨py, hpy, rfl⟩
      · exact hxy rfl
      · exact hno_close_v py hpy hwx hwy
    · rcases Set.mem_insert_iff.mp hy with rfl | ⟨py, hpy, rfl⟩
      · exact hno_close_v px hpx hwy hwx
      · have hpne : px ≠ py := fun h ↦ hxy (congrArg Subtype.val h)
        have hwne : w ≠ v := by
          intro hwv_eq
          rw [hwv_eq] at hwx
          rcases (G.mem_closedNeighborSet px.1 v).mp hwx with hpxv | hpxv
          · exact px.2 hpxv.symm
          · exact (hdisj_notX px hpx).2 ((mem_secondOpenNeighborSet_iff).mpr ⟨px.2, Or.inl hpxv⟩)
        let w' : S := ⟨w, hwne⟩
        have hw₁' : w' ∈ G'.closedNeighborSet px := by
          rcases (G.mem_closedNeighborSet px.1 w).mp hwx with h | h
          · exact (G'.mem_closedNeighborSet px w').mpr (Or.inl (Subtype.ext h))
          · exact (G'.mem_closedNeighborSet px w').mpr (Or.inr h)
        have hw₂' : w' ∈ G'.closedNeighborSet py := by
          rcases (G.mem_closedNeighborSet py.1 w).mp hwy with h | h
          · exact (G'.mem_closedNeighborSet py w').mpr (Or.inl (Subtype.ext h))
          · exact (G'.mem_closedNeighborSet py w').mpr (Or.inr h)
        have hdisj' := (G'.isTwoPacking_iff (P' : Set S)).mp hP'.2 hpx hpy hpne
        exact Set.disjoint_left.mp hdisj' hw₁' hw₂'

/-- In a minimal planar counterexample `(G, X)`, every vertex of degree at most `7` belongs
to `X`. -/
theorem mem_of_degree_le_seven_of_isMinimalPlanarXCounterexample [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X : Set V}
    (hmin : IsMinimalPlanarXCounterexample G X) {v : V} (hv : G.degree v ≤ 7) : v ∈ X := by
  classical
  by_contra hvX
  let S : Set V := {u : V | u ≠ v}
  let G' := G.induce S
  let X' : Set S := Subtype.val ⁻¹' (X ∪ secondOpenNeighborSet G v)
  have hbound : xDominationNumber G' X' ≤ 7 * xPackingNumber G' X' := hmin.2.2.2 v X'
  obtain ⟨D', hD', hD'_card⟩ := exists_isXDominatingSet_card_eq_xDominationNumber G' X'
  obtain ⟨P', hP', hP'_card⟩ := exists_isXPacking_card_eq_xPackingNumber G' X'
  let P : Finset V := insert v (P'.map ⟨Subtype.val, Subtype.val_injective⟩)
  have hv_not_mem : v ∉ P'.map ⟨Subtype.val, Subtype.val_injective⟩ := by
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
    intro p _ hpv
    exact p.2 hpv
  have hP_card : P.card = P'.card + 1 := by
    rw [Finset.card_insert_of_notMem hv_not_mem, Finset.card_map]
  have hP : IsXPacking G X (P : Set V) := isXPacking_map_of_secondOpenNeighborSet hvX hP'
  have hρ := le_xPackingNumber_of_isXPacking hP
  have hdom_lift : ∀ {D : Finset V},
      (D'.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) ⊆ D →
      (v ∈ D ∨ ∃ w ∈ D, G.Adj w v) →
      (∀ u, u ∈ secondOpenNeighborSet G v → u ∈ D ∨ ∃ d ∈ D, G.Adj d u) →
      IsXDominatingSet G X (D : Set V) := by
    intro D hD_sub hv_dom hN2_dom
    rw [isXDominatingSet_iff_forall]
    intro u huX
    by_cases huv : u = v
    · rw [huv]
      exact hv_dom
    · by_cases huN2 : u ∈ secondOpenNeighborSet G v
      · exact hN2_dom u huN2
      · let u' : S := ⟨u, huv⟩
        have hu'X : u' ∉ X' := by
          simp only [X', Set.mem_preimage, Set.mem_union, not_or]
          exact ⟨huX, huN2⟩
        rcases (isXDominatingSet_iff_forall.mp hD') u' hu'X with hu'D | ⟨d', hd'D, hadj⟩
        · exact Or.inl (hD_sub (Finset.mem_map.mpr ⟨u', hu'D, rfl⟩))
        · exact Or.inr ⟨d'.1, hD_sub (Finset.mem_map.mpr ⟨d', hd'D, rfl⟩), hadj⟩
  by_cases hdeg0 : G.degree v = 0
  · let D : Finset V := insert v (D'.map ⟨Subtype.val, Subtype.val_injective⟩)
    have hD : IsXDominatingSet G X (D : Set V) := by
      refine hdom_lift (Finset.subset_insert _ _) (Or.inl (Finset.mem_insert_self _ _)) ?_
      intro u huN2
      exfalso
      have hadj_exists : ∃ w, G.Adj v w := by
        rcases (mem_secondOpenNeighborSet_iff).mp huN2 with ⟨_, huv | ⟨w, _, hwv⟩⟩
        · exact ⟨u, huv.symm⟩
        · exact ⟨w, hwv.symm⟩
      obtain ⟨w, hw⟩ := hadj_exists
      have hpos : 0 < G.degree v :=
        Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset v w).mpr hw⟩
      omega
    have hD_card : D.card ≤ D'.card + 7 := by
      have h1 : D.card ≤ (D'.map ⟨Subtype.val, Subtype.val_injective⟩).card + 1 :=
        Finset.card_insert_le _ _
      rw [Finset.card_map] at h1
      omega
    have hγ := xDominationNumber_le_of_isXDominatingSet hD
    have hlt := hmin.2.1
    omega
  · have hdeg_pos : 1 ≤ G.degree v := Nat.pos_of_ne_zero hdeg0
    let D : Finset V := D'.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ G.neighborFinset v
    have hD : IsXDominatingSet G X (D : Set V) := by
      refine hdom_lift Finset.subset_union_left ?_ ?_
      · obtain ⟨w, hw⟩ := Finset.card_pos.mp hdeg_pos
        exact Or.inr ⟨w, Finset.mem_union_right _ hw, ((G.mem_neighborFinset v w).mp hw).symm⟩
      · intro u huN2
        rcases (mem_secondOpenNeighborSet_iff).mp huN2 with ⟨_, huv | ⟨w, huw, hwv⟩⟩
        · exact Or.inl (Finset.mem_union_right _ ((G.mem_neighborFinset v u).mpr huv.symm))
        · exact Or.inr ⟨w, Finset.mem_union_right _ ((G.mem_neighborFinset v w).mpr hwv.symm),
            huw.symm⟩
    have hD_card : D.card ≤ D'.card + 7 := by
      have h1 : D.card ≤
          (D'.map ⟨Subtype.val, Subtype.val_injective⟩).card + (G.neighborFinset v).card :=
        Finset.card_union_le _ _
      rw [Finset.card_map, G.card_neighborFinset_eq_degree] at h1
      omega
    have hγ := xDominationNumber_le_of_isXDominatingSet hD
    have hlt := hmin.2.1
    omega

/-- In a minimal planar counterexample `(G, X)`, every vertex `x ∈ X` has degree at least `2`. -/
theorem two_le_degree_of_mem_of_isMinimalPlanarXCounterexample [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X : Set V} (hmin : IsMinimalPlanarXCounterexample G X) {x : V}
    (hx : x ∈ X) : 2 ≤ G.degree x := by
  classical
  by_contra hlt
  have hdeg : G.degree x ≤ 1 := by omega
  let S : Set V := {u : V | u ≠ x}
  let G' := G.induce S
  let X' : Set S := Subtype.val ⁻¹' X
  have hbound : xDominationNumber G' X' ≤ 7 * xPackingNumber G' X' := hmin.2.2.2 x X'
  obtain ⟨D', hD', hD'_card⟩ := exists_isXDominatingSet_card_eq_xDominationNumber G' X'
  obtain ⟨P', hP', hP'_card⟩ := exists_isXPacking_card_eq_xPackingNumber G' X'
  let D : Finset V := D'.map ⟨Subtype.val, Subtype.val_injective⟩
  let P : Finset V := P'.map ⟨Subtype.val, Subtype.val_injective⟩
  have hD : IsXDominatingSet G X (D : Set V) := isXDominatingSet_map_of_mem hx hD'
  have hP : IsXPacking G X (P : Set V) := by
    refine isXPacking_map_of_mem_induce hP' fun p₁ _ p₂ _ hpne hw₁ hw₂ ↦ ?_
    have hadj₁ : G.Adj x p₁.1 := by
      rcases (G.mem_closedNeighborSet p₁.1 x).mp hw₁ with h | h
      · exact absurd h.symm p₁.2
      · exact h.symm
    have hadj₂ : G.Adj x p₂.1 := by
      rcases (G.mem_closedNeighborSet p₂.1 x).mp hw₂ with h | h
      · exact absurd h.symm p₂.2
      · exact h.symm
    have hsub : ({p₁.1, p₂.1} : Finset V) ⊆ G.neighborFinset x := by
      intro z hz
      rcases Finset.mem_insert.mp hz with hzp₁ | hz'
      · rw [hzp₁]; exact (G.mem_neighborFinset x p₁.1).mpr hadj₁
      · rw [Finset.mem_singleton.mp hz']
        exact (G.mem_neighborFinset x p₂.1).mpr hadj₂
    have hc := Finset.card_le_card hsub
    have hpval : p₁.1 ≠ p₂.1 := fun h ↦ hpne (Subtype.ext h)
    rw [Finset.card_pair hpval, G.card_neighborFinset_eq_degree] at hc
    omega
  have hγ := xDominationNumber_le_of_isXDominatingSet hD
  have hρ := le_xPackingNumber_of_isXPacking hP
  have hDc : D.card = D'.card := Finset.card_map _
  have hPc : P.card = P'.card := Finset.card_map _
  have hlt' := hmin.2.1
  omega

/-- An unordered neighbor pair `{a, b} ⊆ N_G(x)` (`a ≠ b`) is bad for `(G, X, x)` if either
`G.Adj a b` or `a, b ∈ N_G(w)` for some `w ∈ X` with `w ≠ x`. -/
def IsBadNeighborPair (G : SimpleGraph V) (X : Set V) (x a b : V) : Prop :=
  a ∈ G.neighborSet x ∧ b ∈ G.neighborSet x ∧ a ≠ b ∧
    (G.Adj a b ∨ ∃ w ∈ X, w ≠ x ∧ a ∈ G.neighborSet w ∧ b ∈ G.neighborSet w)

theorem isBadNeighborPair_def (G : SimpleGraph V) (X : Set V) (x a b : V) :
    IsBadNeighborPair G X x a b =
      (a ∈ G.neighborSet x ∧ b ∈ G.neighborSet x ∧ a ≠ b ∧
        (G.Adj a b ∨ ∃ w ∈ X, w ≠ x ∧ a ∈ G.neighborSet w ∧ b ∈ G.neighborSet w)) := by
  rfl

@[simp, grind =]
theorem isBadNeighborPair_iff {G : SimpleGraph V} {X : Set V} {x a b : V} :
    IsBadNeighborPair G X x a b ↔
      a ∈ G.neighborSet x ∧ b ∈ G.neighborSet x ∧ a ≠ b ∧
        (G.Adj a b ∨ ∃ w ∈ X, w ≠ x ∧ a ∈ G.neighborSet w ∧ b ∈ G.neighborSet w) := by
  rw [isBadNeighborPair_def]

theorem IsBadNeighborPair.symm {G : SimpleGraph V} {X : Set V} {x a b : V}
    (h : IsBadNeighborPair G X x a b) : IsBadNeighborPair G X x b a := by
  rw [isBadNeighborPair_iff] at h ⊢
  refine ⟨h.2.1, h.1, h.2.2.1.symm, ?_⟩
  rcases h.2.2.2 with hadj | ⟨w, hwX, hwx, hwa, hwb⟩
  · exact Or.inl hadj.symm
  · exact Or.inr ⟨w, hwX, hwx, hwb, hwa⟩

/-- A neighbor pair `{a, b} ⊆ N_G(x)` (`a ≠ b`) that is not a bad neighbor pair for
`(G, X, x)`. -/
def IsGoodNeighborPair (G : SimpleGraph V) (X : Set V) (x a b : V) : Prop :=
  a ∈ G.neighborSet x ∧ b ∈ G.neighborSet x ∧ a ≠ b ∧
    ¬ G.Adj a b ∧ ¬ ∃ w ∈ X, w ≠ x ∧ a ∈ G.neighborSet w ∧ b ∈ G.neighborSet w

theorem isGoodNeighborPair_def (G : SimpleGraph V) (X : Set V) (x a b : V) :
    IsGoodNeighborPair G X x a b =
      (a ∈ G.neighborSet x ∧ b ∈ G.neighborSet x ∧ a ≠ b ∧
        ¬ G.Adj a b ∧ ¬ ∃ w ∈ X, w ≠ x ∧ a ∈ G.neighborSet w ∧ b ∈ G.neighborSet w) := by
  rfl

@[simp, grind =]
theorem isGoodNeighborPair_iff {G : SimpleGraph V} {X : Set V} {x a b : V} :
    IsGoodNeighborPair G X x a b ↔
      a ∈ G.neighborSet x ∧ b ∈ G.neighborSet x ∧ a ≠ b ∧
        ¬ G.Adj a b ∧ ¬ ∃ w ∈ X, w ≠ x ∧ a ∈ G.neighborSet w ∧ b ∈ G.neighborSet w := by
  rw [isGoodNeighborPair_def]

theorem isGoodNeighborPair_iff_not_isBadNeighborPair {G : SimpleGraph V} {X : Set V} {x a b : V}
    (ha : a ∈ G.neighborSet x) (hb : b ∈ G.neighborSet x) (hab : a ≠ b) :
    IsGoodNeighborPair G X x a b ↔ ¬ IsBadNeighborPair G X x a b := by
  rw [isGoodNeighborPair_iff, isBadNeighborPair_iff]
  simp only [ha, hb, hab, ne_eq, not_false_eq_true, true_and, not_or]

theorem IsGoodNeighborPair.symm {G : SimpleGraph V} {X : Set V} {x a b : V}
    (h : IsGoodNeighborPair G X x a b) : IsGoodNeighborPair G X x b a := by
  rw [isGoodNeighborPair_iff] at h ⊢
  refine ⟨h.2.1, h.1, h.2.2.1.symm, fun hadj ↦ h.2.2.2.1 hadj.symm, ?_⟩
  rintro ⟨w, hwX, hwx, hwb, hwa⟩
  exact h.2.2.2.2 ⟨w, hwX, hwx, hwa, hwb⟩

/-- In a minimal planar counterexample `(G, X)`, if `x ∈ X` has degree `2`, then its two
neighbors `a ≠ b` form a good neighbor pair. -/
theorem isGoodNeighborPair_of_degree_eq_two [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {X : Set V} (hmin : IsMinimalPlanarXCounterexample G X) {x a b : V} (hx : x ∈ X)
    (hdeg : G.degree x = 2) (ha : a ∈ G.neighborSet x) (hb : b ∈ G.neighborSet x)
    (hab : a ≠ b) : IsGoodNeighborPair G X x a b := by
  classical
  rw [isGoodNeighborPair_iff_not_isBadNeighborPair ha hb hab]
  intro hbad
  let S : Set V := {u : V | u ≠ x}
  let G' := G.induce S
  let X' : Set S := Subtype.val ⁻¹' X
  have hbound : xDominationNumber G' X' ≤ 7 * xPackingNumber G' X' := hmin.2.2.2 x X'
  obtain ⟨D', hD', hD'_card⟩ := exists_isXDominatingSet_card_eq_xDominationNumber G' X'
  obtain ⟨P', hP', hP'_card⟩ := exists_isXPacking_card_eq_xPackingNumber G' X'
  let D : Finset V := D'.map ⟨Subtype.val, Subtype.val_injective⟩
  let P : Finset V := P'.map ⟨Subtype.val, Subtype.val_injective⟩
  have hD : IsXDominatingSet G X (D : Set V) := isXDominatingSet_map_of_mem hx hD'
  have hN_eq : G.neighborFinset x = {a, b} := by
    refine (Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_).symm
    · rcases Finset.mem_insert.mp hz with hza | hz'
      · rw [hza]; exact (G.mem_neighborFinset x a).mpr ha
      · rw [Finset.mem_singleton.mp hz']
        exact (G.mem_neighborFinset x b).mpr hb
    · rw [Finset.card_pair hab, G.card_neighborFinset_eq_degree, hdeg]
  have hP : IsXPacking G X (P : Set V) := by
    refine isXPacking_map_of_mem_induce hP' fun p₁ _ p₂ _ hpne hw₁ hw₂ ↦ ?_
    have hp₁_nbr : p₁.1 ∈ G.neighborFinset x := by
      rw [G.mem_neighborFinset]
      rcases (G.mem_closedNeighborSet p₁.1 x).mp hw₁ with h | h
      · exact absurd h.symm p₁.2
      · exact h.symm
    have hp₂_nbr : p₂.1 ∈ G.neighborFinset x := by
      rw [G.mem_neighborFinset]
      rcases (G.mem_closedNeighborSet p₂.1 x).mp hw₂ with h | h
      · exact absurd h.symm p₂.2
      · exact h.symm
    rw [hN_eq] at hp₁_nbr hp₂_nbr
    have hpval : p₁.1 ≠ p₂.1 := fun h ↦ hpne (Subtype.ext h)
    have hpair : (p₁.1 = a ∧ p₂.1 = b) ∨ (p₁.1 = b ∧ p₂.1 = a) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp₁_nbr hp₂_nbr
      rcases hp₁_nbr with h1 | h1 <;> rcases hp₂_nbr with h2 | h2
      · exact absurd (h1.trans h2.symm) hpval
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact absurd (h1.trans h2.symm) hpval
    have hdisj' := (G'.isTwoPacking_iff (P' : Set S)).mp hP'.2
      (Finset.mem_coe.mpr ‹p₁ ∈ P'›) (Finset.mem_coe.mpr ‹p₂ ∈ P'›) hpne
    rcases (isBadNeighborPair_iff.mp hbad).2.2.2 with hadj_ab | ⟨u, _, hux, hua, hub⟩
    · have hadj' : G'.Adj p₁ p₂ := by
        rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact show G.Adj p₁.1 p₂.1 from h1 ▸ h2 ▸ hadj_ab
        · exact show G.Adj p₁.1 p₂.1 from h1 ▸ h2 ▸ hadj_ab.symm
      exact Set.disjoint_left.mp hdisj' (G'.self_mem_closedNeighborSet p₁)
        ((G'.mem_closedNeighborSet p₂ p₁).mpr (Or.inr hadj'.symm))
    · let u' : S := ⟨u, hux⟩
      have hu₁ : u' ∈ G'.closedNeighborSet p₁ := by
        rcases hpair with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (G'.mem_closedNeighborSet p₁ u').mpr
            (Or.inr (show G.Adj p₁.1 u from (h1 ▸ hua).symm))
        · exact (G'.mem_closedNeighborSet p₁ u').mpr
            (Or.inr (show G.Adj p₁.1 u from (h1 ▸ hub).symm))
      have hu₂ : u' ∈ G'.closedNeighborSet p₂ := by
        rcases hpair with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact (G'.mem_closedNeighborSet p₂ u').mpr
            (Or.inr (show G.Adj p₂.1 u from (h2 ▸ hub).symm))
        · exact (G'.mem_closedNeighborSet p₂ u').mpr
            (Or.inr (show G.Adj p₂.1 u from (h2 ▸ hua).symm))
      exact Set.disjoint_left.mp hdisj' hu₁ hu₂
  have hγ := xDominationNumber_le_of_isXDominatingSet hD
  have hρ := le_xPackingNumber_of_isXPacking hP
  have hDc : D.card = D'.card := Finset.card_map _
  have hPc : P.card = P'.card := Finset.card_map _
  have hlt := hmin.2.1
  omega

/-- Auxiliary claim for degree-`3` vertices `x ∈ X`: no neighbor `n₁` of `x` can belong to two
bad neighbor pairs `{n₁, n₂}` and `{n₁, n₃}` in `N_G(x)`. -/
private lemma not_bad_pair_both_of_degree_eq_three [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X : Set V} (hmin : IsMinimalPlanarXCounterexample G X)
    {x n₁ n₂ n₃ : V} (hx : x ∈ X) (hdeg : G.degree x = 3)
    (hn₁ : n₁ ∈ G.neighborSet x) (hn₂ : n₂ ∈ G.neighborSet x) (hn₃ : n₃ ∈ G.neighborSet x)
    (h₁₂ : n₁ ≠ n₂) (h₁₃ : n₁ ≠ n₃) (h₂₃ : n₂ ≠ n₃)
    (hbad₁₂ : IsBadNeighborPair G X x n₁ n₂) (hbad₁₃ : IsBadNeighborPair G X x n₁ n₃) :
    False := by
  classical
  let e : Sym2 V := s(x, n₁)
  let G' : SimpleGraph V := G.deleteEdges {e}
  have he : e ∈ G.edgeSet := hn₁
  have hle : G' ≤ G := G.deleteEdges_le {e}
  have hbound : xDominationNumber G' X ≤ 7 * xPackingNumber G' X := hmin.2.2.1 e he
  obtain ⟨D', hD', hD'_card⟩ := exists_isXDominatingSet_card_eq_xDominationNumber G' X
  obtain ⟨P', hP', hP'_card⟩ := exists_isXPacking_card_eq_xPackingNumber G' X
  have hD : IsXDominatingSet G X (D' : Set V) := hD'.of_le hle
  have hN_eq : G.neighborFinset x = {n₁, n₂, n₃} := by
    refine (Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_).symm
    · rcases Finset.mem_insert.mp hz with hz1 | hz'
      · rw [hz1]; exact (G.mem_neighborFinset x n₁).mpr hn₁
      · rcases Finset.mem_insert.mp hz' with hz2 | hz''
        · rw [hz2]; exact (G.mem_neighborFinset x n₂).mpr hn₂
        · rw [Finset.mem_singleton.mp hz'']
          exact (G.mem_neighborFinset x n₃).mpr hn₃
    · have hc3 : ({n₁, n₂, n₃} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair h₂₃]
        simp [h₁₂, h₁₃]
      rw [hc3, G.card_neighborFinset_eq_degree, hdeg]
  have hnot_bad : ∀ p₂ : V, (p₂ = n₂ ∨ p₂ = n₃) →
      Disjoint (G'.closedNeighborSet n₁) (G'.closedNeighborSet p₂) → False := by
    intro p₂ hp₂ hdisj
    have hbad : IsBadNeighborPair G X x n₁ p₂ := hp₂.elim (fun h ↦ h ▸ hbad₁₂) (fun h ↦ h ▸ hbad₁₃)
    have hp₂_nex : p₂ ≠ x := by
      rcases hp₂ with rfl | rfl
      · exact hn₂.ne.symm
      · exact hn₃.ne.symm
    have hn₁_nex : n₁ ≠ x := hn₁.ne.symm
    have hs_ne : ∀ a b : V, a ≠ x → b ≠ x → s(a, b) ≠ e := by
      intro a b ha hb heq
      have hxmem : x ∈ s(a, b) := by rw [heq]; exact Sym2.mem_mk_left x n₁
      rcases Sym2.mem_iff.mp hxmem with h | h
      · exact ha h.symm
      · exact hb h.symm
    rcases (isBadNeighborPair_iff.mp hbad).2.2.2 with hadj | ⟨w, _, hwx, hwn₁, hwp₂⟩
    · have hadj' : G'.Adj n₁ p₂ := by
        rw [SimpleGraph.deleteEdges_adj]
        exact ⟨hadj, Set.notMem_singleton_iff.mpr (hs_ne n₁ p₂ hn₁_nex hp₂_nex)⟩
      exact Set.disjoint_left.mp hdisj (G'.self_mem_closedNeighborSet n₁)
        ((G'.mem_closedNeighborSet p₂ n₁).mpr (Or.inr hadj'.symm))
    · have hadj'₁ : G'.Adj w n₁ := by
        rw [SimpleGraph.deleteEdges_adj]
        exact ⟨hwn₁, Set.notMem_singleton_iff.mpr (hs_ne w n₁ hwx hn₁_nex)⟩
      have hadj'₂ : G'.Adj w p₂ := by
        rw [SimpleGraph.deleteEdges_adj]
        exact ⟨hwp₂, Set.notMem_singleton_iff.mpr (hs_ne w p₂ hwx hp₂_nex)⟩
      exact Set.disjoint_left.mp hdisj
        ((G'.mem_closedNeighborSet n₁ w).mpr (Or.inr hadj'₁.symm))
        ((G'.mem_closedNeighborSet p₂ w).mpr (Or.inr hadj'₂.symm))
  have hP : IsXPacking G X (P' : Set V) := by
    refine ⟨hP'.1, ?_⟩
    rw [isTwoPacking_iff]
    intro p₁ hp₁ p₂ hp₂ hpne
    rw [Set.disjoint_left]
    intro u hu₁ hu₂
    have hdisj' := (G'.isTwoPacking_iff (P' : Set V)).mp hP'.2 hp₁ hp₂ hpne
    have hp₁_nex : p₁ ≠ x := fun h ↦ Set.disjoint_right.mp hP'.1 hp₁ (h ▸ hx)
    have hp₂_nex : p₂ ≠ x := fun h ↦ Set.disjoint_right.mp hP'.1 hp₂ (h ▸ hx)
    have hedge_inv : ∀ p u : V, p ≠ x → u ∈ G.closedNeighborSet p →
        u ∉ G'.closedNeighborSet p → u = x ∧ p = n₁ := by
      intro p u hp_nex hu_in hu_not
      have h_eq : s(p, u) = e := by
        rcases (G.mem_closedNeighborSet p u).mp hu_in with hup | hadj
        · rw [hup] at hu_not
          exact absurd (G'.self_mem_closedNeighborSet p) hu_not
        · by_contra hne_e
          apply hu_not
          rw [G'.mem_closedNeighborSet]
          exact Or.inr ((G.deleteEdges_adj (s := {e})).mpr
            ⟨hadj, Set.notMem_singleton_iff.mpr hne_e⟩)
      rcases Sym2.eq_iff.mp h_eq with ⟨hpx, hun⟩ | ⟨hpn, hux⟩
      · exact absurd hpx hp_nex
      · exact ⟨hux, hpn⟩
    by_cases h1 : u ∈ G'.closedNeighborSet p₁
    · by_cases h2 : u ∈ G'.closedNeighborSet p₂
      · exact Set.disjoint_left.mp hdisj' h1 h2
      · obtain ⟨hux, hp₂_eq⟩ := hedge_inv p₂ u hp₂_nex hu₂ h2
        have hadj_xp₁ : G.Adj x p₁ := by
          rw [hux] at hu₁
          rcases (G.mem_closedNeighborSet p₁ x).mp hu₁ with h | h
          · exact absurd h.symm hp₁_nex
          · exact h.symm
        have hp₁_nbr : p₁ ∈ G.neighborFinset x := (G.mem_neighborFinset x p₁).mpr hadj_xp₁
        rw [hN_eq] at hp₁_nbr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp₁_nbr
        have hp₁_23 : p₁ = n₂ ∨ p₁ = n₃ := by
          rcases hp₁_nbr with h | h | h
          · exact absurd (h.trans hp₂_eq.symm) hpne
          · exact Or.inl h
          · exact Or.inr h
        rw [hp₂_eq] at hdisj'
        exact hnot_bad p₁ hp₁_23 hdisj'.symm
    · obtain ⟨hux, hp₁_eq⟩ := hedge_inv p₁ u hp₁_nex hu₁ h1
      have hadj_xp₂ : G.Adj x p₂ := by
        rw [hux] at hu₂
        rcases (G.mem_closedNeighborSet p₂ x).mp hu₂ with h | h
        · exact absurd h.symm hp₂_nex
        · exact h.symm
      have hp₂_nbr : p₂ ∈ G.neighborFinset x := (G.mem_neighborFinset x p₂).mpr hadj_xp₂
      rw [hN_eq] at hp₂_nbr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp₂_nbr
      have hp₂_23 : p₂ = n₂ ∨ p₂ = n₃ := by
        rcases hp₂_nbr with h | h | h
        · exact absurd (hp₁_eq.trans h.symm) hpne
        · exact Or.inl h
        · exact Or.inr h
      rw [hp₁_eq] at hdisj'
      exact hnot_bad p₂ hp₂_23 hdisj'
  have hγ := xDominationNumber_le_of_isXDominatingSet hD
  have hρ := le_xPackingNumber_of_isXPacking hP
  have hlt := hmin.2.1
  omega

/-- The finset of unordered good neighbor pairs `s(a, b) ⊆ N_G(x)` for `(G, X, x)`. -/
noncomputable def goodNeighborPairs [Fintype V] (G : SimpleGraph V) (X : Set V) (x : V) :
    Finset (Sym2 V) :=
  @Finset.filter (Sym2 V)
    (fun e : Sym2 V ↦ Sym2.lift ⟨fun a b ↦ IsGoodNeighborPair G X x a b,
      fun _ _ ↦ propext ⟨IsGoodNeighborPair.symm, IsGoodNeighborPair.symm⟩⟩ e)
    (Classical.decPred _) Finset.univ

theorem goodNeighborPairs_def [Fintype V] (G : SimpleGraph V) (X : Set V) (x : V) :
    goodNeighborPairs G X x =
      @Finset.filter (Sym2 V)
        (fun e : Sym2 V ↦ Sym2.lift ⟨fun a b ↦ IsGoodNeighborPair G X x a b,
          fun _ _ ↦ propext ⟨IsGoodNeighborPair.symm, IsGoodNeighborPair.symm⟩⟩ e)
        (Classical.decPred _) Finset.univ := by
  rfl

@[simp, grind =]
theorem mem_goodNeighborPairs_iff [Fintype V] {G : SimpleGraph V} {X : Set V} {x a b : V} :
    s(a, b) ∈ goodNeighborPairs G X x ↔ IsGoodNeighborPair G X x a b := by
  classical
  simp [goodNeighborPairs]

/-- In a minimal planar counterexample `(G, X)`, if `x ∈ X` has degree `3`, then some neighbor
`n₁ ∈ N_G(x)` forms good neighbor pairs with both other neighbors of `x`. -/
theorem exists_common_goodNeighborPairs_of_degree_eq_three [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X : Set V} (hmin : IsMinimalPlanarXCounterexample G X) {x : V}
    (hx : x ∈ X) (hdeg : G.degree x = 3) :
    ∃ n₁ ∈ G.neighborSet x, ∀ u ∈ G.neighborSet x, u ≠ n₁ → IsGoodNeighborPair G X x n₁ u := by
  classical
  have hcard3 : (G.neighborFinset x).card = 3 := by
    rw [G.card_neighborFinset_eq_degree, hdeg]
  obtain ⟨n₁, n₂, n₃, h₁₂, h₁₃, h₂₃, hNeq⟩ := Finset.card_eq_three.mp hcard3
  have hn₁ : n₁ ∈ G.neighborSet x := (G.mem_neighborFinset x n₁).mp (hNeq ▸ by simp)
  have hn₂ : n₂ ∈ G.neighborSet x := (G.mem_neighborFinset x n₂).mp (hNeq ▸ by simp)
  have hn₃ : n₃ ∈ G.neighborSet x := (G.mem_neighborFinset x n₃).mp (hNeq ▸ by simp)
  have hmem_case : ∀ u ∈ G.neighborSet x, u = n₁ ∨ u = n₂ ∨ u = n₃ := by
    intro u hu
    have hu' : u ∈ G.neighborFinset x := (G.mem_neighborFinset x u).mpr hu
    rw [hNeq] at hu'
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hu'
  by_cases hg₁₂ : IsGoodNeighborPair G X x n₁ n₂
  · by_cases hg₁₃ : IsGoodNeighborPair G X x n₁ n₃
    · refine ⟨n₁, hn₁, fun u hu hune ↦ ?_⟩
      rcases hmem_case u hu with rfl | rfl | rfl
      · exact absurd rfl hune
      · exact hg₁₂
      · exact hg₁₃
    · have hb₁₃ : IsBadNeighborPair G X x n₁ n₃ :=
        (isGoodNeighborPair_iff_not_isBadNeighborPair hn₁ hn₃ h₁₃).not_left.mp hg₁₃
      have hg₂₁ : IsGoodNeighborPair G X x n₂ n₁ := hg₁₂.symm
      have hg₂₃ : IsGoodNeighborPair G X x n₂ n₃ := by
        rw [isGoodNeighborPair_iff_not_isBadNeighborPair hn₂ hn₃ h₂₃]
        intro hb₂₃
        exact not_bad_pair_both_of_degree_eq_three hmin hx hdeg hn₃ hn₁ hn₂ h₁₃.symm h₂₃.symm
          h₁₂ hb₁₃.symm hb₂₃.symm
      refine ⟨n₂, hn₂, fun u hu hune ↦ ?_⟩
      rcases hmem_case u hu with rfl | rfl | rfl
      · exact hg₂₁
      · exact absurd rfl hune
      · exact hg₂₃
  · have hb₁₂ : IsBadNeighborPair G X x n₁ n₂ :=
      (isGoodNeighborPair_iff_not_isBadNeighborPair hn₁ hn₂ h₁₂).not_left.mp hg₁₂
    have hg₃₁ : IsGoodNeighborPair G X x n₃ n₁ := by
      rw [isGoodNeighborPair_iff_not_isBadNeighborPair hn₃ hn₁ h₁₃.symm]
      intro hb₃₁
      exact not_bad_pair_both_of_degree_eq_three hmin hx hdeg hn₁ hn₂ hn₃ h₁₂ h₁₃ h₂₃
        hb₁₂ hb₃₁.symm
    have hg₃₂ : IsGoodNeighborPair G X x n₃ n₂ := by
      rw [isGoodNeighborPair_iff_not_isBadNeighborPair hn₃ hn₂ h₂₃.symm]
      intro hb₃₂
      exact not_bad_pair_both_of_degree_eq_three hmin hx hdeg hn₂ hn₁ hn₃ h₁₂.symm h₂₃ h₁₃
        hb₁₂.symm hb₃₂.symm
    refine ⟨n₃, hn₃, fun u hu hune ↦ ?_⟩
    rcases hmem_case u hu with rfl | rfl | rfl
    · exact hg₃₁
    · exact hg₃₂
    · exact absurd rfl hune

/-- In a minimal planar counterexample `(G, X)`, the neighborhood `N_G(x)` of any degree-`3`
vertex `x ∈ X` contains at least `2` good neighbor pairs. -/
theorem two_le_card_goodNeighborPairs_of_degree_eq_three [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X : Set V} (hmin : IsMinimalPlanarXCounterexample G X) {x : V}
    (hx : x ∈ X) (hdeg : G.degree x = 3) :
    2 ≤ (goodNeighborPairs G X x).card := by
  classical
  obtain ⟨n₁, hn₁, hstar⟩ := exists_common_goodNeighborPairs_of_degree_eq_three hmin hx hdeg
  have hsub_ne : (G.neighborFinset x \ {n₁}).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr
      ((G.mem_neighborFinset x n₁).mpr hn₁)), Finset.card_singleton,
      G.card_neighborFinset_eq_degree, hdeg]
  obtain ⟨n₂, n₃, h₂₃, hdiff⟩ := Finset.card_eq_two.mp hsub_ne
  have hn₂_in : n₂ ∈ G.neighborFinset x \ {n₁} := hdiff ▸ by simp
  have hn₃_in : n₃ ∈ G.neighborFinset x \ {n₁} := hdiff ▸ by simp
  rw [Finset.mem_sdiff, Finset.mem_singleton, G.mem_neighborFinset] at hn₂_in hn₃_in
  have hg₁₂ : s(n₁, n₂) ∈ goodNeighborPairs G X x :=
    mem_goodNeighborPairs_iff.mpr (hstar n₂ hn₂_in.1 hn₂_in.2)
  have hg₁₃ : s(n₁, n₃) ∈ goodNeighborPairs G X x :=
    mem_goodNeighborPairs_iff.mpr (hstar n₃ hn₃_in.1 hn₃_in.2)
  have hpair_ne : s(n₁, n₂) ≠ s(n₁, n₃) := by
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h₂⟩
    · exact h₂₃ h
    · exact hn₂_in.2 h₂
  have hsub : ({s(n₁, n₂), s(n₁, n₃)} : Finset (Sym2 V)) ⊆ goodNeighborPairs G X x := by
    intro e he
    rcases Finset.mem_insert.mp he with he1 | he'
    · rw [he1]; exact hg₁₂
    · rw [Finset.mem_singleton.mp he']
      exact hg₁₃
  have hc := Finset.card_le_card hsub
  rwa [Finset.card_pair hpair_ne] at hc

/-- Unified star good-pair guarantee for every `x ∈ X` of degree at most `3` in a minimal planar
counterexample `(G, X)`: `2 ≤ d(x) ≤ 3`, and there exists a neighbor `b ∈ N_G(x)` forming a good
pair with every other neighbor `u ∈ N_G(x)`. -/
theorem exists_star_goodNeighborPair_of_degree_le_three [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X : Set V} (hmin : IsMinimalPlanarXCounterexample G X) {x : V}
    (hx : x ∈ X) (hdeg : G.degree x ≤ 3) :
    2 ≤ G.degree x ∧ ∃ b ∈ G.neighborSet x, ∀ u ∈ G.neighborSet x, u ≠ b →
      IsGoodNeighborPair G X x b u := by
  classical
  have h2 : 2 ≤ G.degree x := two_le_degree_of_mem_of_isMinimalPlanarXCounterexample hmin hx
  refine ⟨h2, ?_⟩
  rcases (by omega : G.degree x = 2 ∨ G.degree x = 3) with h2eq | h3eq
  · have hcard2 : (G.neighborFinset x).card = 2 := by
      rw [G.card_neighborFinset_eq_degree, h2eq]
    obtain ⟨b, c, _, hNeq⟩ := Finset.card_eq_two.mp hcard2
    have hb : b ∈ G.neighborSet x := (G.mem_neighborFinset x b).mp (hNeq ▸ by simp)
    refine ⟨b, hb, fun u hu hub ↦ ?_⟩
    exact isGoodNeighborPair_of_degree_eq_two hmin hx h2eq hb hu hub.symm
  · exact exists_common_goodNeighborPairs_of_degree_eq_three hmin hx h3eq

end MinimalCounterexample

/-! ### 3. Discharging Method (Section 2.2) -/

section DischargingMethod

/-- Independent-preserving planar triangulation: every finite connected topologically planar
simple graph `H` on at least `3` vertices with an independent set `I` extends to a triangulated
planar combinatorial map `M : CombMap V (Fin k)` (`H ≤ M.toSimpleGraph`,
`∀ v, H.degree v ≤ M.dartDeg v`) with no isolated vertices and no dart having both endpoints
in `I`. -/
theorem planar_triangulate_preserving_indepSet {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {I : Set V} (hconn : H.Connected)
    (hcard : 3 ≤ Fintype.card V) (hplan : H.IsTopologicallyPlanar) (hI : H.IsIndepSet I) :
    ∃ (k : ℕ) (M : CombMap V (Fin k)), M.IsPlanar ∧ M.IsTriangulated ∧ M.numIsolated = 0 ∧
      H ≤ M.toSimpleGraph ∧ (∀ v : V, H.degree v ≤ M.dartDeg v) ∧
      ∀ d : Fin k, ¬ (M.src d ∈ I ∧ M.tgt d ∈ I) :=
  exists_triangulated_planar_combMap_preserving_indepSet hconn hcard hplan hI

/-- Euler lower bound for triangulated planar combinatorial maps: any connected planar
triangulated combinatorial map with no isolated vertices requires at least `3` vertices. -/
theorem three_le_card_of_isPlanar_of_isTriangulated {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} {M : CombMap V (Fin k)} (hplan : M.IsPlanar) (hT : M.IsTriangulated)
    (hiso : M.numIsolated = 0) (hconn : M.toSimpleGraph.Connected) :
    3 ≤ Fintype.card V := by
  have heuler := hT.numEdges_add_six_eq_three_mul_card_vert hplan hiso hconn
  have hne : Nonempty (Fin k) := ((CombMap.isTriangulated_iff M).mp hT).1
  have hk_pos : 0 < k := by simpa using Fintype.card_pos (α := Fin k)
  have h2E : 2 * M.numEdges = k := by simpa using M.two_mul_numEdges
  omega

/-- Planar minimum-degree-`4` light-edge theorem: every finite nonempty topologically planar simple
graph `H` of minimum degree at least `4` contains an edge whose endpoints both have degree at
most `7`. -/
theorem planar_exists_adj_degree_le_seven_of_minDegree_four {V : Type*} [Fintype V] [Nonempty V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hplan : H.IsTopologicallyPlanar)
    (hmin : ∀ v : V, 4 ≤ H.degree v) :
    ∃ u v : V, H.Adj u v ∧ H.degree u ≤ 7 ∧ H.degree v ≤ 7 :=
  hplan.exists_adj_degree_le_seven_of_minDegree_four hmin

end DischargingMethod

/-! ### 4. Star-Good-Pair Minor Contraction and Main Planar Theorem (Section 2.3 & Eq. (1)) -/

section MinorContractionAndMainTheorem

/-- Vertex subtype remaining after deleting `X^{\le 3} = {x ∈ X | d_G(x) ≤ 3}`. -/
abbrev HighDegOrOutsideX {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Set V) : Type _ :=
  {v : V // ¬ (v ∈ X ∧ G.degree v ≤ 3)}

/-- The contracted graph `H` on `V \ {x ∈ X | d_G(x) ≤ 3}` obtained by deleting every
`x ∈ X` with `d_G(x) ≤ 3` and adding the star edges centered at `b x ∈ N_G(x)` spanning
`N_G(x)`. -/
def contractedLowDegGraph {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Set V) (b : V → V) : SimpleGraph (HighDegOrOutsideX G X) where
  Adj u v :=
    G.Adj u.1 v.1 ∨
      ∃ x : V, x ∈ X ∧ G.degree x ≤ 3 ∧
        ((u.1 = b x ∧ G.Adj x v.1 ∧ v.1 ≠ b x) ∨ (v.1 = b x ∧ G.Adj x u.1 ∧ u.1 ≠ b x))
  symm := ⟨fun _ _ h ↦ by
    rcases h with hadj | ⟨x, hxX, hdeg, hleft | hright⟩
    · exact Or.inl hadj.symm
    · exact Or.inr ⟨x, hxX, hdeg, Or.inr hleft⟩
    · exact Or.inr ⟨x, hxX, hdeg, Or.inl hright⟩⟩
  loopless := ⟨fun u h ↦ by
    rcases h with hadj | ⟨_, _, _, ⟨_, _, hne⟩ | ⟨_, _, hne⟩⟩
    · exact G.loopless.irrefl u.1 hadj
    · exact hne ‹_›
    · exact hne ‹_›⟩

theorem contractedLowDegGraph_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Set V) (b : V → V) :
    contractedLowDegGraph G X b =
      { Adj := fun u v ↦
          G.Adj u.1 v.1 ∨
            ∃ x : V, x ∈ X ∧ G.degree x ≤ 3 ∧
              ((u.1 = b x ∧ G.Adj x v.1 ∧ v.1 ≠ b x) ∨ (v.1 = b x ∧ G.Adj x u.1 ∧ u.1 ≠ b x))
        symm := ⟨fun _ _ h ↦ by
          rcases h with hadj | ⟨x, hxX, hdeg, hleft | hright⟩
          · exact Or.inl hadj.symm
          · exact Or.inr ⟨x, hxX, hdeg, Or.inr hleft⟩
          · exact Or.inr ⟨x, hxX, hdeg, Or.inl hright⟩⟩
        loopless := ⟨fun u h ↦ by
          rcases h with hadj | ⟨_, _, _, ⟨_, _, hne⟩ | ⟨_, _, hne⟩⟩
          · exact G.loopless.irrefl u.1 hadj
          · exact hne ‹_›
          · exact hne ‹_›⟩ } := by
  rfl

@[simp, grind =]
theorem contractedLowDegGraph_adj {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {X : Set V} {b : V → V} {u v : HighDegOrOutsideX G X} :
    (contractedLowDegGraph G X b).Adj u v ↔
      G.Adj u.1 v.1 ∨
        ∃ x : V, x ∈ X ∧ G.degree x ≤ 3 ∧
          ((u.1 = b x ∧ G.Adj x v.1 ∧ v.1 ≠ b x) ∨ (v.1 = b x ∧ G.Adj x u.1 ∧ u.1 ≠ b x)) := by
  rw [contractedLowDegGraph_def]

/-- Independence of the remaining `X`-vertices: the vertices of `X` surviving in
`HighDegOrOutsideX G X` form an independent set in `contractedLowDegGraph G X b`. -/
theorem isIndepSet_contractedLowDegGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X : Set V} (b : V → V) (hX : G.IsIndepSet X)
    (hb_nbr : ∀ x ∈ X, G.degree x ≤ 3 → b x ∈ G.neighborSet x) :
    (contractedLowDegGraph G X b).IsIndepSet {w : HighDegOrOutsideX G X | w.1 ∈ X} := by
  intro u hu v hv _ hadj
  rw [contractedLowDegGraph_adj] at hadj
  rcases hadj with hguv | ⟨x, hxX, hdeg, ⟨hu_eq, hxv, _⟩ | ⟨hv_eq, hxu, _⟩⟩
  · exact hX hu hv (fun h ↦ G.loopless.irrefl u.1 (h ▸ hguv)) hguv
  · have hxb : G.Adj x (b x) := hb_nbr x hxX hdeg
    have hxu : G.Adj x u.1 := hu_eq ▸ hxb
    exact hX hxX hu hxu.ne hxu
  · exact hX hxX hu hxu.ne hxu

/-- Degree monotonicity of the contracted graph: `d_H(w) ≥ d_G(w)` for every remaining vertex
`w : HighDegOrOutsideX G X`. -/
theorem degree_le_contractedLowDegGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X : Set V} (b : V → V) [Fintype (HighDegOrOutsideX G X)]
    [DecidableRel (contractedLowDegGraph G X b).Adj] (hX : G.IsIndepSet X)
    (hstar : ∀ x ∈ X, G.degree x ≤ 3 →
      2 ≤ G.degree x ∧ b x ∈ G.neighborSet x ∧
        ∀ u ∈ G.neighborSet x, u ≠ b x → IsGoodNeighborPair G X x (b x) u)
    (w : HighDegOrOutsideX G X) :
    G.degree w.1 ≤ (contractedLowDegGraph G X b).degree w := by
  classical
  let H := contractedLowDegGraph G X b
  have hex_other : ∀ x : V, x ∈ X → G.degree x ≤ 3 → ∃ y : V, G.Adj x y ∧ y ≠ b x := by
    intro x hxX hdeg
    have h2 := (hstar x hxX hdeg).1
    have hsub : 0 < (G.neighborFinset x \ {b x}).card := by
      have hcard_er := Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr
        ((G.mem_neighborFinset x (b x)).mpr (hstar x hxX hdeg).2.1))
      rw [Finset.card_singleton, G.card_neighborFinset_eq_degree] at hcard_er
      omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hsub
    rw [Finset.mem_sdiff, Finset.mem_singleton, G.mem_neighborFinset] at hy
    exact ⟨y, hy.1, hy.2⟩
  have hnot_low_of_nbr_X : ∀ x : V, x ∈ X → ∀ y : V, G.Adj x y →
      ¬ (y ∈ X ∧ G.degree y ≤ 3) := fun x hxX y hxy ⟨hyX, _⟩ ↦ hX hxX hyX hxy.ne hxy
  let mapVert : V → HighDegOrOutsideX G X := fun z ↦
    if hz : z ∈ X ∧ G.degree z ≤ 3 then
      if w.1 = b z then
        let y := (hex_other z hz.1 hz.2).choose
        ⟨y, hnot_low_of_nbr_X z hz.1 y (hex_other z hz.1 hz.2).choose_spec.1⟩
      else ⟨b z, hnot_low_of_nbr_X z hz.1 (b z) (hstar z hz.1 hz.2).2.1⟩
    else ⟨z, hz⟩
  have hmap_mem : ∀ z ∈ G.neighborFinset w.1, mapVert z ∈ H.neighborFinset w := by
    intro z hz
    have hgwz : G.Adj w.1 z := (G.mem_neighborFinset w.1 z).mp hz
    rw [H.mem_neighborFinset, contractedLowDegGraph_adj]
    by_cases hz_low : z ∈ X ∧ G.degree z ≤ 3
    · by_cases hwb : w.1 = b z
      · have hspec := (hex_other z hz_low.1 hz_low.2).choose_spec
        have hmap_eq : (mapVert z).1 = (hex_other z hz_low.1 hz_low.2).choose := by
          simp [mapVert, hz_low, hwb]
        exact Or.inr ⟨z, hz_low.1, hz_low.2, Or.inl ⟨hwb, hmap_eq ▸ hspec.1, hmap_eq ▸ hspec.2⟩⟩
      · have hmap_eq : (mapVert z).1 = b z := by
          simp [mapVert, hz_low, hwb]
        exact Or.inr ⟨z, hz_low.1, hz_low.2, Or.inr ⟨hmap_eq ▸ rfl, hgwz.symm, hwb⟩⟩
    · have hmap_eq : (mapVert z).1 = z := by simp [mapVert, hz_low]
      exact Or.inl (show G.Adj w.1 (mapVert z).1 by rw [hmap_eq]; exact hgwz)
  have hmap_good : ∀ z : V, (hz : z ∈ G.neighborFinset w.1) →
      (hz_low : z ∈ X ∧ G.degree z ≤ 3) →
      IsGoodNeighborPair G X z w.1 (mapVert z).1 := by
    intro z hz hz_low
    have hzw : G.Adj z w.1 := ((G.mem_neighborFinset w.1 z).mp hz).symm
    have hgood := (hstar z hz_low.1 hz_low.2).2.2
    by_cases hwb : w.1 = b z
    · have hspec := (hex_other z hz_low.1 hz_low.2).choose_spec
      have hmap_eq : (mapVert z).1 = (hex_other z hz_low.1 hz_low.2).choose := by
        simp [mapVert, hz_low, hwb]
      rw [hwb, hmap_eq]
      exact hgood _ hspec.1 hspec.2
    · have hmap_eq : (mapVert z).1 = b z := by
        simp [mapVert, hz_low, hwb]
      rw [hmap_eq]
      exact (hgood w.1 hzw hwb).symm
  have hmap_inj : Set.InjOn mapVert (G.neighborFinset w.1 : Set V) := by
    intro z₁ hz₁ z₂ hz₂ heq
    rw [Finset.mem_coe] at hz₁ hz₂
    have heq_val : (mapVert z₁).1 = (mapVert z₂).1 := congrArg Subtype.val heq
    by_cases h₁ : z₁ ∈ X ∧ G.degree z₁ ≤ 3 <;> by_cases h₂ : z₂ ∈ X ∧ G.degree z₂ ≤ 3
    · have hg₁ := (isGoodNeighborPair_iff.mp (hmap_good z₁ hz₁ h₁))
      have hg₂ := (isGoodNeighborPair_iff.mp (hmap_good z₂ hz₂ h₂))
      rw [heq_val] at hg₁
      by_contra hne
      exact hg₁.2.2.2.2 ⟨z₂, h₂.1, fun h ↦ hne h.symm, hg₂.1, hg₂.2.1⟩
    · have hg₁ := (isGoodNeighborPair_iff.mp (hmap_good z₁ hz₁ h₁))
      have hmap₂ : (mapVert z₂).1 = z₂ := by simp [mapVert, h₂]
      rw [heq_val, hmap₂] at hg₁
      exact absurd ((G.mem_neighborFinset w.1 z₂).mp hz₂) hg₁.2.2.2.1
    · have hg₂ := (isGoodNeighborPair_iff.mp (hmap_good z₂ hz₂ h₂))
      have hmap₁ : (mapVert z₁).1 = z₁ := by simp [mapVert, h₁]
      rw [← heq_val, hmap₁] at hg₂
      exact absurd ((G.mem_neighborFinset w.1 z₁).mp hz₁) hg₂.2.2.2.1
    · have hmap₁ : (mapVert z₁).1 = z₁ := by simp [mapVert, h₁]
      have hmap₂ : (mapVert z₂).1 = z₂ := by simp [mapVert, h₂]
      exact hmap₁.symm.trans (heq_val.trans hmap₂)
  rw [← G.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
  exact Finset.card_le_card_of_injOn mapVert (fun z hz ↦ hmap_mem z hz) hmap_inj

/-- Graph-minor property of the contracted graph: `contractedLowDegGraph G X b` is a graph minor
of `G` via contracting each edge `(x, b x)` (`x ∈ X` with `G.degree x ≤ 3`) into `b x`. -/
theorem isMinor_contractedLowDegGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X : Set V} (b : V → V)
    (hb_nbr : ∀ x ∈ X, G.degree x ≤ 3 → b x ∈ G.neighborSet x) :
    IsMinor (contractedLowDegGraph G X b) G := by
  let B : HighDegOrOutsideX G X → Set V := fun u ↦
    insert u.1 {x : V | x ∈ X ∧ G.degree x ≤ 3 ∧ b x = u.1}
  refine ⟨B, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · intro u
    exact ⟨u.1, Set.mem_insert _ _⟩
  · intro u
    let u₀ : B u := ⟨u.1, Set.mem_insert _ _⟩
    let _ : Nonempty (B u) := ⟨u₀⟩
    refine Connected.mk fun a c ↦ ?_
    have hreach : ∀ z : B u, (G.induce (B u)).Reachable u₀ z := fun z ↦ by
      rcases z.2 with hzu | ⟨hxX, hdeg, hbu⟩
      · have hzeq : z = u₀ := Subtype.ext hzu
        rw [hzeq]
      · have hadj : G.Adj u.1 z.1 := by
          rw [← hbu]
          exact (hb_nbr z.1 hxX hdeg).symm
        exact Adj.reachable hadj
    exact (hreach a).symm.trans (hreach c)
  · intro u v huv
    rw [Set.disjoint_left]
    intro z hzu hzv
    rcases hzu with rfl | ⟨hzX, hdeg, hbu⟩
    · rcases hzv with heqv | ⟨hzX, hdeg, _⟩
      · exact huv (Subtype.ext heqv)
      · exact u.2 ⟨hzX, hdeg⟩
    · rcases hzv with rfl | ⟨_, _, hbv⟩
      · exact v.2 ⟨hzX, hdeg⟩
      · exact huv (Subtype.ext (hbu.symm.trans hbv))
  · intro u v huv
    rw [contractedLowDegGraph_adj] at huv
    rcases huv with hguv | ⟨x, hxX, hdeg, ⟨hu_eq, hxv, _⟩ | ⟨hv_eq, hxu, _⟩⟩
    · exact ⟨u.1, Set.mem_insert _ _, v.1, Set.mem_insert _ _, hguv⟩
    · exact ⟨x, Set.mem_insert_of_mem _ ⟨hxX, hdeg, hu_eq.symm⟩, v.1, Set.mem_insert _ _, hxv⟩
    · exact ⟨u.1, Set.mem_insert _ _, x, Set.mem_insert_of_mem _ ⟨hxX, hdeg, hv_eq.symm⟩,
        hxu.symm⟩

/-- Topological planarity of the contracted graph: if `G` is topologically planar, then
`contractedLowDegGraph G X b` is also topologically planar via `IsMinor.graphGenus_le` and
`isTopologicallyPlanar_iff_graphGenus_eq_zero`. -/
theorem isTopologicallyPlanar_contractedLowDegGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X : Set V} (hG : G.IsTopologicallyPlanar) (b : V → V)
    (hb_nbr : ∀ x ∈ X, G.degree x ≤ 3 → b x ∈ G.neighborSet x) :
    (contractedLowDegGraph G X b).IsTopologicallyPlanar := by
  have hminor : IsMinor (contractedLowDegGraph G X b) G :=
    isMinor_contractedLowDegGraph b hb_nbr
  have hG0 : G.graphGenus = 0 := (isTopologicallyPlanar_iff_graphGenus_eq_zero G).mp hG
  have hH0 : (contractedLowDegGraph G X b).graphGenus = 0 :=
    Nat.eq_zero_of_le_zero (hminor.graphGenus_le.trans_eq hG0)
  exact (isTopologicallyPlanar_iff_graphGenus_eq_zero _).mpr hH0

/-- No minimal planar counterexample `(G, X)` to `γ_X(G) ≤ 7 ρ_X(G)` can exist. -/
theorem not_isMinimalPlanarXCounterexample {V : Type*} [Fintype V] {G : SimpleGraph V}
    {X : Set V} : ¬ IsMinimalPlanarXCounterexample G X := by
  classical
  intro hmin
  have hX_indep : G.IsIndepSet X := isIndepSet_of_isMinimalPlanarXCounterexample hmin
  let b : V → V := fun x ↦
    if hx : x ∈ X ∧ G.degree x ≤ 3 then
      (exists_star_goodNeighborPair_of_degree_le_three hmin hx.1 hx.2).2.choose
    else x
  have hstar : ∀ x ∈ X, G.degree x ≤ 3 →
      2 ≤ G.degree x ∧ b x ∈ G.neighborSet x ∧
        ∀ u ∈ G.neighborSet x, u ≠ b x → IsGoodNeighborPair G X x (b x) u := by
    intro x hxX hdeg
    have hpair := exists_star_goodNeighborPair_of_degree_le_three hmin hxX hdeg
    have hb_eq : b x = hpair.2.choose := by simp [b, hxX, hdeg]
    refine ⟨hpair.1, ?_⟩
    rw [hb_eq]
    exact hpair.2.choose_spec
  have hb_nbr : ∀ x ∈ X, G.degree x ≤ 3 → b x ∈ G.neighborSet x := fun x hx hd ↦
    (hstar x hx hd).2.1
  let W := HighDegOrOutsideX G X
  let H := contractedLowDegGraph G X b
  have hW_ne : Nonempty W := by
    by_contra hno
    rw [not_nonempty_iff] at hno
    have hX_univ : X = Set.univ := Set.eq_univ_iff_forall.mpr fun v ↦ by
      by_contra hvX
      exact hno.false ⟨v, fun ⟨hv, _⟩ ↦ hvX hv⟩
    have hdom0 : IsXDominatingSet G X (∅ : Finset V) := by
      rw [isXDominatingSet_def, hX_univ, Set.union_univ]
    have hγ0 : xDominationNumber G X = 0 :=
      Nat.eq_zero_of_le_zero (xDominationNumber_le_of_isXDominatingSet hdom0)
    have hlt := hmin.2.1
    omega
  have hH_plan : H.IsTopologicallyPlanar :=
    isTopologicallyPlanar_contractedLowDegGraph hmin.1 b hb_nbr
  have hH_indep : H.IsIndepSet {w : W | w.1 ∈ X} :=
    isIndepSet_contractedLowDegGraph b hX_indep hb_nbr
  have hH_deg_ge : ∀ w : W, G.degree w.1 ≤ H.degree w :=
    degree_le_contractedLowDegGraph b hX_indep hstar
  have hH_min4 : ∀ w : W, 4 ≤ H.degree w := by
    intro w
    have hG4 : 4 ≤ G.degree w.1 := by
      by_cases hwX : w.1 ∈ X
      · have hnot : ¬ G.degree w.1 ≤ 3 := fun hd ↦ w.2 ⟨hwX, hd⟩
        omega
      · have hgt7 : ¬ G.degree w.1 ≤ 7 := fun hd ↦
          hwX (mem_of_degree_le_seven_of_isMinimalPlanarXCounterexample hmin hd)
        omega
    exact hG4.trans (hH_deg_ge w)
  obtain ⟨u, v, hadj, hu7, hv7⟩ :=
    planar_exists_adj_degree_le_seven_of_minDegree_four hH_plan hH_min4
  have huX : u.1 ∈ X :=
    mem_of_degree_le_seven_of_isMinimalPlanarXCounterexample hmin ((hH_deg_ge u).trans hu7)
  have hvX : v.1 ∈ X :=
    mem_of_degree_le_seven_of_isMinimalPlanarXCounterexample hmin ((hH_deg_ge v).trans hv7)
  exact hH_indep huX hvX hadj.ne hadj

private lemma xDominationNumber_le_of_card_add_ncard_le :
    ∀ (n : ℕ) {V : Type*} [Fintype V] {G : SimpleGraph V},
      Fintype.card V + G.edgeSet.ncard ≤ n → G.IsTopologicallyPlanar →
      ∀ X : Set V, xDominationNumber G X ≤ 7 * xPackingNumber G X
  | n, V, _, G, hmeas, hplan, X => by
    classical
    by_contra hlt
    push Not at hlt
    cases n with
    | zero =>
      have hcard0 : Fintype.card V = 0 := by omega
      have hVempty : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard0
      have hdom0 : IsXDominatingSet G X (∅ : Finset V) := by
        rw [isXDominatingSet_iff_forall]
        intro v
        exact isEmptyElim v
      have hγ0 : xDominationNumber G X = 0 :=
        Nat.eq_zero_of_le_zero (xDominationNumber_le_of_isXDominatingSet hdom0)
      omega
    | succ m =>
      have hmin : IsMinimalPlanarXCounterexample G X := by
        refine ⟨hplan, hlt, ?_, ?_⟩
        · intro e he
          let G' := G.deleteEdges {e}
          have hG'_plan : G'.IsTopologicallyPlanar := hplan.mono (G.deleteEdges_le {e})
          have hssub : G'.edgeSet ⊂ G.edgeSet := by
            refine ⟨SimpleGraph.edgeSet_mono (G.deleteEdges_le {e}), ?_⟩
            intro hsub
            have he' : e ∈ G'.edgeSet := hsub he
            rw [SimpleGraph.edgeSet_deleteEdges] at he'
            exact he'.2 (Set.mem_singleton e)
          have hncard_lt : G'.edgeSet.ncard < G.edgeSet.ncard :=
            Set.ncard_lt_ncard hssub (Set.toFinite G.edgeSet)
          exact xDominationNumber_le_of_card_add_ncard_le m (by omega) hG'_plan X
        · intro v _ X'
          let S : Set V := {u : V | u ≠ v}
          let G' := G.induce S
          have hG'_plan : G'.IsTopologicallyPlanar := hplan.induce S
          have hcard_lt : Fintype.card S < Fintype.card V := by
            have hle : Fintype.card S ≤ Fintype.card V :=
              Fintype.card_le_of_injective Subtype.val Subtype.val_injective
            have hne : Fintype.card S ≠ Fintype.card V := by
              intro heq
              have hsurj : Function.Surjective (Subtype.val : S → V) :=
                (Fintype.bijective_iff_injective_and_card _).mpr
                  ⟨Subtype.val_injective, heq⟩ |>.2
              obtain ⟨⟨u, hu⟩, huv⟩ := hsurj v
              exact hu huv
            omega
          have hncard_le : G'.edgeSet.ncard ≤ G.edgeSet.ncard := by
            refine Set.ncard_le_ncard_of_injOn (Sym2.map Subtype.val)
              (fun e he ↦ ?_) (fun e₁ _ e₂ _ heq ↦ ?_) (Set.toFinite G.edgeSet)
            · rcases e with ⟨a, b⟩
              exact he
            · rcases e₁ with ⟨a₁, b₁⟩
              rcases e₂ with ⟨a₂, b₂⟩
              change s(a₁.1, b₁.1) = s(a₂.1, b₂.1) at heq
              change s(a₁, b₁) = s(a₂, b₂)
              rw [Sym2.eq_iff] at heq ⊢
              exact heq.imp (fun ⟨h1, h2⟩ ↦ ⟨Subtype.ext h1, Subtype.ext h2⟩)
                (fun ⟨h1, h2⟩ ↦ ⟨Subtype.ext h1, Subtype.ext h2⟩)
          exact xDominationNumber_le_of_card_add_ncard_le m (by omega) hG'_plan X'
      exact not_isMinimalPlanarXCounterexample hmin

/-- Relativized planar domination–packing bound: for every finite topologically planar graph `G`
and every vertex subset `X`, `γ_X(G) ≤ 7 ρ_X(G)`. -/
theorem xDominationNumber_le_seven_mul_xPackingNumber_of_isTopologicallyPlanar
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar) (X : Set V) :
    xDominationNumber G X ≤ 7 * xPackingNumber G X :=
  xDominationNumber_le_of_card_add_ncard_le (Fintype.card V + G.edgeSet.ncard) le_rfl hG X

/-- Main planar domination–packing bound: for every finite topologically planar simple graph `G`,
`γ(G) ≤ 7 ρ(G)`. -/
theorem dominationNumber_le_seven_mul_packingNumber_of_isTopologicallyPlanar
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar) :
    G.dominationNumber ≤ 7 * G.packingNumber := by
  simpa using xDominationNumber_le_seven_mul_xPackingNumber_of_isTopologicallyPlanar hG ∅

end MinorContractionAndMainTheorem

end Papers.arxiv_2602_18402
