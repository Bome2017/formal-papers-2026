module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryosuke Mizuno, "New lower bounds for the
   degree/diameter problem via interaction with a browser-accessible LLM", arXiv:2606.15860
   (v1), https://arxiv.org/abs/2606.15860v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DegreeDiameter
public import Papers.arxiv_2606_15860.Controller144
public import Papers.arxiv_2606_15860.RouteChartLift
public import Papers.arxiv_2606_15860.UniversalCharts

/-!
# Explicit $(12, 5)$ and $(16, 5)$ Graphs and Main Lower Bounds (`arXiv:2606.15860v1`)

This module formalizes Section 2.2 and Appendix A.7 of
Ryosuke Mizuno, *New lower bounds for the degree/diameter problem via interaction with a
browser-accessible LLM* (`arXiv:2606.15860v1`), assembling the 144-vertex $C_4 \times C_6$
voltage-lift controller, its inverse-consistent four-symbol dart labeling, the universal route
charts over $\mathbb{F}_3^5$ and $\mathbb{F}_4^5$, and the Moore diameter-4 upper bounds from
`PaperLib.Combinatorics.SimpleGraph.DegreeDiameter` under standard Lean axioms:

- **General finite-graph Moore bound and exact-diameter deduction**:
  `diam_eq_succ_of_mooreBoundOdd_lt_natCard` and `natCard_le_degreeDiameterMaxOrder` (avoiding
  redundant `[DecidableRel]` or `[Fintype]` assumptions on `Finite` vertex types).
- **Explicit $(12, 5)$ graph $G_3$**: `graphG3` on `(Fin 6 × (ZMod 4 × ZMod 6)) × (Fin 5 → ZMod 3)`
  (together with multigraph lift `graphG3Multigraph`), proved simple, connected, and $12$-regular
  of order $|V(G_3)| = 34{,}992$ and exact diameter $\mathrm{diam}(G_3) = 5$ (and generic in any
  inverse-consistent labeling `ℓ : InverseConsistentLabeling controllerGraph fourSymbolAlphabet`,
  matching the Petersen-labeling choice in `\S A.7`).
- **Explicit $(16, 5)$ graph $G_4$**: `graphG4` on
  `(Fin 6 × (ZMod 4 × ZMod 6)) × (Fin 5 → GaloisField 2 2)` (and polynomial-quotient counterpart
  `graphG4AdjoinRoot` on `(Fin 6 × (ZMod 4 × ZMod 6)) × (Fin 5 → AdjoinRoot gf4Poly)`), proved
  simple, connected, and $16$-regular of order $|V(G_4)| = 147{,}456$ and exact diameter
  $\mathrm{diam}(G_4) = 5$.
- **Main theorems**: `main_explicit_graphs`,
  `exists_explicit_graphs_G3_G4`, `degreeDiameterMaxOrder_twelve_five_ge`,
  `degreeDiameterMaxOrder_sixteen_five_ge`, `degree_diameter_lower_bounds`, and
  `degree_diameter_bounds_summary`.

## Main declarations

- `Papers.arxiv_2606_15860.diam_eq_succ_of_mooreBoundOdd_lt_natCard`,
  `Papers.arxiv_2606_15860.natCard_le_degreeDiameterMaxOrder`
- `Papers.arxiv_2606_15860.G3Vertex`, `Papers.arxiv_2606_15860.graphG3Multigraph`,
  `Papers.arxiv_2606_15860.graphG3`
- `Papers.arxiv_2606_15860.G4Vertex`, `Papers.arxiv_2606_15860.graphG4Multigraph`,
  `Papers.arxiv_2606_15860.graphG4`, `Papers.arxiv_2606_15860.graphG4AdjoinRoot`
- `Papers.arxiv_2606_15860.graphG3_connected`,
  `Papers.arxiv_2606_15860.graphG3_isRegularOfDegree_twelve`,
  `Papers.arxiv_2606_15860.card_G3Vertex`, `Papers.arxiv_2606_15860.graphG3_diam_eq_five`
- `Papers.arxiv_2606_15860.graphG4_connected`,
  `Papers.arxiv_2606_15860.graphG4_isRegularOfDegree_sixteen`,
  `Papers.arxiv_2606_15860.natCard_G4Vertex`, `Papers.arxiv_2606_15860.graphG4_diam_eq_five`
- `Papers.arxiv_2606_15860.main_explicit_graphs`
- `Papers.arxiv_2606_15860.degreeDiameterMaxOrder_twelve_five_ge`,
  `Papers.arxiv_2606_15860.degreeDiameterMaxOrder_sixteen_five_ge`,
  `Papers.arxiv_2606_15860.degree_diameter_lower_bounds`

## Source correspondence

- `paper.tex:278-292`: `graphG3`, `graphG4`, `graphG3_properties`,
  `graphG4_properties`, `main_explicit_graphs`, `exists_explicit_graphs_G3_G4`.
- `paper.tex:1695-1729`: `graphG3OfLabeling_properties`,
  `graphG4OfLabeling_properties`, `degreeDiameterMaxOrder_twelve_five_ge`,
  `degreeDiameterMaxOrder_sixteen_five_ge`, `degree_diameter_lower_bounds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_15860

/-! ### 1. General Exact-Diameter and Extremal-Order Bridges on `Finite` Types -/

private lemma isRegularOfDegree_congr_locallyFinite
    {V : Type*} (G : SimpleGraph V) (inst₁ inst₂ : G.LocallyFinite) {d : ℕ}
    (h : @SimpleGraph.IsRegularOfDegree V G inst₁ d) :
    @SimpleGraph.IsRegularOfDegree V G inst₂ d := by
  have heq : inst₁ = inst₂ := funext fun v ↦ Subsingleton.elim (inst₁ v) (inst₂ v)
  exact heq ▸ h

/-- If a finite connected `Δ`-regular simple graph `G` has diameter `G.diam ≤ D + 1` and strictly
more vertices than `SimpleGraph.mooreBoundOdd Δ D`, then `G.diam = D + 1`. -/
theorem diam_eq_succ_of_mooreBoundOdd_lt_natCard
    {V : Type*} [Finite V] (G : SimpleGraph V) [instLF : G.LocallyFinite]
    (hconn : G.Connected) {Δ D : ℕ}
    (hreg : G.IsRegularOfDegree Δ)
    (hdiam_le : G.diam ≤ D + 1)
    (hcard : SimpleGraph.mooreBoundOdd Δ D < Nat.card V) :
    G.diam = D + 1 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  by_contra hne
  have hle : G.diam ≤ D := Nat.lt_succ_iff.mp (lt_of_le_of_ne hdiam_le hne)
  have hmoore : Fintype.card V ≤ SimpleGraph.mooreBoundOdd Δ D :=
    SimpleGraph.card_le_mooreBoundOdd_of_diam_le G hconn
      (fun v ↦ by
        have hsub : (Subtype.fintype (· ∈ G.neighborSet v)) = instLF v := Subsingleton.elim _ _
        exact (hsub ▸ hreg v).le) hle
  rw [← Nat.card_eq_fintype_card] at hmoore
  exact Nat.not_lt_of_ge hmoore hcard

/-- Extended diameter counterpart of `diam_eq_succ_of_mooreBoundOdd_lt_natCard`. -/
theorem ediam_eq_succ_of_mooreBoundOdd_lt_natCard
    {V : Type*} [Finite V] (G : SimpleGraph V) [G.LocallyFinite]
    (hconn : G.Connected) {Δ D : ℕ}
    (hreg : G.IsRegularOfDegree Δ)
    (hdiam_le : G.diam ≤ D + 1)
    (hcard : SimpleGraph.mooreBoundOdd Δ D < Nat.card V) :
    G.ediam = ((D + 1 : ℕ) : ℕ∞) := by
  have : Nonempty V := hconn.nonempty
  have htop : G.ediam ≠ ⊤ := G.connected_iff_ediam_ne_top.mp hconn
  rw [← G.natCast_diam_eq_ediam_iff.mpr htop,
    diam_eq_succ_of_mooreBoundOdd_lt_natCard G hconn hreg hdiam_le hcard]

/-- Every finite connected `ρ`-regular simple graph `G` with `ρ ≤ Δ` and `G.diam ≤ D` satisfies
`Nat.card V ≤ SimpleGraph.degreeDiameterMaxOrder Δ D`. -/
theorem natCard_le_degreeDiameterMaxOrder
    {V : Type*} [Finite V] (G : SimpleGraph V) [instLF : G.LocallyFinite]
    (hconn : G.Connected) {ρ Δ D : ℕ}
    (hreg : G.IsRegularOfDegree ρ) (hρ : ρ ≤ Δ) (hD : G.diam ≤ D) :
    Nat.card V ≤ SimpleGraph.degreeDiameterMaxOrder Δ D := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]
  exact SimpleGraph.card_le_degreeDiameterMaxOrder_of_isRegularOfDegree G hconn
    (isRegularOfDegree_congr_locallyFinite G instLF _ hreg) hρ hD

/-! ### 2. Explicit $(12, 5)$ Route-Chart Lift Graph $G_3$ over $\mathbb{F}_3^5$ -/

/-- Vertex type `(Fin 6 × (ZMod 4 × ZMod 6)) × (Fin 5 → ZMod 3)` of the $(12, 5)$ route-chart lift
graph $G_3$. -/
abbrev G3Vertex : Type :=
  (Fin 6 × (ZMod 4 × ZMod 6)) × (Fin 5 → ZMod 3)

/-- Vertex count $|V(G_3)| = 144 \cdot 3^5 = 34{,}992$ (`Fintype.card`). -/
theorem card_G3Vertex : Fintype.card G3Vertex = 34992 := by
  rw [card_routeChartLift_verts, card_controllerVertex, ZMod.card]
  norm_num

/-- Vertex count $|V(G_3)| = 34{,}992$ (`Nat.card`). -/
theorem natCard_G3Vertex : Nat.card G3Vertex = 34992 := by
  rw [Nat.card_eq_fintype_card, card_G3Vertex]

/-- Route-chart lift graph $G_3(\ell) = G(C, S, \ell, A, b)$ over $\mathbb{F}_3^5$ associated to any
inverse-consistent labeling `ℓ` of `controllerGraph`. -/
abbrev graphG3OfLabeling
    (ℓ : InverseConsistentLabeling controllerGraph fourSymbolAlphabet) :
    SimpleGraph G3Vertex :=
  routeChartLift controllerGraph fourSymbolAlphabet ℓ routeChartGF3

/-- Explicit $(12, 5)$ route-chart lift multigraph $G_3$ built from `controllerLabeling` and
`routeChartGF3`. -/
noncomputable abbrev graphG3Multigraph :
    Graph G3Vertex (RouteChartLiftEdge controllerLabeling routeChartGF3) :=
  routeChartLiftMultigraph controllerGraph fourSymbolAlphabet controllerLabeling routeChartGF3

/-- Explicit $(12, 5)$ route-chart lift simple graph $G_3$ built from `controllerLabeling` and
`routeChartGF3`. -/
noncomputable abbrev graphG3 : SimpleGraph G3Vertex :=
  graphG3OfLabeling controllerLabeling

/-- For **every** inverse-consistent labeling `ℓ` of the 144-vertex controller (including any
Petersen 2-factor labeling from `nonempty_inverseConsistentLabeling_fourSymbolAlphabet`), the
resulting lift `graphG3OfLabeling ℓ` is simple, connected, $12$-regular, of order $34{,}992$, and
of exact diameter $5$. -/
theorem graphG3OfLabeling_properties
    (ℓ : InverseConsistentLabeling controllerGraph fourSymbolAlphabet) :
    (routeChartLiftMultigraph controllerGraph fourSymbolAlphabet ℓ routeChartGF3).Simple ∧
      (graphG3OfLabeling ℓ).Connected ∧
      (graphG3OfLabeling ℓ).IsRegularOfDegree 12 ∧
      Fintype.card G3Vertex = 34992 ∧
      (graphG3OfLabeling ℓ).diam = 5 ∧
      (graphG3OfLabeling ℓ).ediam = 5 := by
  have hs : 1 ≤ 5 := by decide
  have hprinc := routeChartLift_principle hs controllerGraph_isRegularOfDegree_four ℓ
    routeChartGF3_isUniversal controllerGraph_isExactNBController_five
  rcases hprinc with ⟨-, hsimple, hconn, hreg_raw, -, -, hdiam_le⟩
  have h43 : 4 * Fintype.card (ZMod 3) = 12 := by
    rw [ZMod.card]
  have hreg : (graphG3OfLabeling ℓ).IsRegularOfDegree 12 := h43 ▸ hreg_raw
  have hmoore_lt : SimpleGraph.mooreBoundOdd 12 4 < Nat.card G3Vertex := by
    rw [SimpleGraph.mooreBoundOdd_twelve_four, natCard_G3Vertex]
    norm_num
  have hdiam : (graphG3OfLabeling ℓ).diam = 5 :=
    diam_eq_succ_of_mooreBoundOdd_lt_natCard (graphG3OfLabeling ℓ) hconn hreg hdiam_le hmoore_lt
  have hediam : (graphG3OfLabeling ℓ).ediam = 5 :=
    ediam_eq_succ_of_mooreBoundOdd_lt_natCard (graphG3OfLabeling ℓ) hconn hreg hdiam_le hmoore_lt
  exact ⟨hsimple, hconn, hreg, card_G3Vertex, hdiam, hediam⟩

/-- Simplicity of the multigraph lift `graphG3Multigraph`. -/
theorem graphG3Multigraph_simple : graphG3Multigraph.Simple :=
  (graphG3OfLabeling_properties controllerLabeling).1

/-- Connectivity of the explicit $(12, 5)$ graph `graphG3`. -/
theorem graphG3_connected : graphG3.Connected :=
  (graphG3OfLabeling_properties controllerLabeling).2.1

/-- $12$-regularity of the explicit $(12, 5)$ graph `graphG3`. -/
theorem graphG3_isRegularOfDegree_twelve : graphG3.IsRegularOfDegree 12 :=
  (graphG3OfLabeling_properties controllerLabeling).2.2.1

/-- Exact diameter $\mathrm{diam}(G_3) = 5$ of `graphG3`. -/
theorem graphG3_diam_eq_five : graphG3.diam = 5 :=
  (graphG3OfLabeling_properties controllerLabeling).2.2.2.2.1

/-- Exact extended diameter $\mathrm{ediam}(G_3) = 5$ of `graphG3`. -/
theorem graphG3_ediam_eq_five : graphG3.ediam = 5 :=
  (graphG3OfLabeling_properties controllerLabeling).2.2.2.2.2

/-- Combined properties of the explicit $(12, 5)$ graph `graphG3`. -/
theorem graphG3_properties :
    graphG3Multigraph.Simple ∧
      graphG3.Connected ∧
      graphG3.IsRegularOfDegree 12 ∧
      Fintype.card G3Vertex = 34992 ∧
      graphG3.diam = 5 ∧
      graphG3.ediam = 5 :=
  graphG3OfLabeling_properties controllerLabeling

/-! ### 3. Explicit $(16, 5)$ Route-Chart Lift Graph $G_4$ over $\mathbb{F}_4^5$ -/

/-- Vertex type `(Fin 6 × (ZMod 4 × ZMod 6)) × (Fin 5 → GaloisField 2 2)` of the $(16, 5)$
route-chart lift graph $G_4$. -/
abbrev G4Vertex : Type :=
  (Fin 6 × (ZMod 4 × ZMod 6)) × (Fin 5 → GaloisField 2 2)

/-- Vertex count $|V(G_4)| = 144 \cdot 4^5 = 147{,}456$ (`Nat.card`). -/
theorem natCard_G4Vertex : Nat.card G4Vertex = 147456 := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have hcardF : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, natCard_galoisField_two_two]
  rw [Nat.card_eq_fintype_card, card_routeChartLift_verts, card_controllerVertex, hcardF]
  norm_num

/-- Route-chart lift graph $G_4(\ell) = G(C, S, \ell, A, b)$ over `(GaloisField 2 2)^5` associated
to any inverse-consistent labeling `ℓ` of `controllerGraph`. -/
noncomputable abbrev graphG4OfLabeling
    (ℓ : InverseConsistentLabeling controllerGraph fourSymbolAlphabet) :
    SimpleGraph G4Vertex :=
  routeChartLift controllerGraph fourSymbolAlphabet ℓ routeChartGF4

/-- Explicit $(16, 5)$ route-chart lift multigraph $G_4$ built from `controllerLabeling` and
`routeChartGF4`. -/
noncomputable abbrev graphG4Multigraph :
    Graph G4Vertex (RouteChartLiftEdge controllerLabeling routeChartGF4) :=
  routeChartLiftMultigraph controllerGraph fourSymbolAlphabet controllerLabeling routeChartGF4

/-- Explicit $(16, 5)$ route-chart lift simple graph $G_4$ built from `controllerLabeling` and
`routeChartGF4`. -/
noncomputable abbrev graphG4 : SimpleGraph G4Vertex :=
  graphG4OfLabeling controllerLabeling

/-- Polynomial-quotient model of $G_4$ directly over
$\mathbb{F}_2[\alpha]/(\alpha^2 + \alpha + 1)$ (`AdjoinRoot gf4Poly`). -/
noncomputable abbrev graphG4AdjoinRoot :
    SimpleGraph ((Fin 6 × (ZMod 4 × ZMod 6)) × (Fin 5 → AdjoinRoot gf4Poly)) :=
  routeChartLift controllerGraph fourSymbolAlphabet controllerLabeling routeChartAdjoinRootGF4

/-- Canonical `LocallyFinite` instance on `graphG4OfLabeling ℓ` from `Finite (GaloisField 2 2)`. -/
noncomputable instance instLocallyFiniteGraphG4OfLabeling
    (ℓ : InverseConsistentLabeling controllerGraph fourSymbolAlphabet) :
    (graphG4OfLabeling ℓ).LocallyFinite := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  exact instLocallyFiniteRouteChartLift ℓ routeChartGF4

/-- Canonical `LocallyFinite` instance on `graphG4AdjoinRoot` from `Finite (AdjoinRoot gf4Poly)`. -/
noncomputable instance instLocallyFiniteGraphG4AdjoinRoot :
    graphG4AdjoinRoot.LocallyFinite := by
  let _ : Fintype (AdjoinRoot gf4Poly) := Fintype.ofFinite (AdjoinRoot gf4Poly)
  exact instLocallyFiniteRouteChartLift controllerLabeling routeChartAdjoinRootGF4

/-- For **every** inverse-consistent labeling `ℓ` of the 144-vertex controller, the resulting lift
`graphG4OfLabeling ℓ` over `(GaloisField 2 2)^5` is simple, connected, $16$-regular, of order
$147{,}456$, and of exact diameter $5$. -/
theorem graphG4OfLabeling_properties
    (ℓ : InverseConsistentLabeling controllerGraph fourSymbolAlphabet) :
    (routeChartLiftMultigraph controllerGraph fourSymbolAlphabet ℓ routeChartGF4).Simple ∧
      (graphG4OfLabeling ℓ).Connected ∧
      (graphG4OfLabeling ℓ).IsRegularOfDegree 16 ∧
      Nat.card G4Vertex = 147456 ∧
      (graphG4OfLabeling ℓ).diam = 5 ∧
      (graphG4OfLabeling ℓ).ediam = 5 := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have hcardF : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, natCard_galoisField_two_two]
  have hs : 1 ≤ 5 := by decide
  have hprinc := routeChartLift_principle hs controllerGraph_isRegularOfDegree_four ℓ
    routeChartGF4_isUniversal controllerGraph_isExactNBController_five
  rcases hprinc with ⟨-, hsimple, hconn, hreg_raw, -, -, hdiam_le⟩
  have h44 : 4 * Fintype.card (GaloisField 2 2) = 16 := by
    rw [hcardF]
  have hreg_fintype := h44 ▸ hreg_raw
  have hreg : (graphG4OfLabeling ℓ).IsRegularOfDegree 16 :=
    isRegularOfDegree_congr_locallyFinite (graphG4OfLabeling ℓ) _ _ hreg_fintype
  have hmoore_lt : SimpleGraph.mooreBoundOdd 16 4 < Nat.card G4Vertex := by
    rw [SimpleGraph.mooreBoundOdd_sixteen_four, natCard_G4Vertex]
    norm_num
  have hdiam : (graphG4OfLabeling ℓ).diam = 5 :=
    diam_eq_succ_of_mooreBoundOdd_lt_natCard (graphG4OfLabeling ℓ) hconn hreg hdiam_le hmoore_lt
  have hediam : (graphG4OfLabeling ℓ).ediam = 5 :=
    ediam_eq_succ_of_mooreBoundOdd_lt_natCard (graphG4OfLabeling ℓ) hconn hreg hdiam_le hmoore_lt
  exact ⟨hsimple, hconn, hreg, natCard_G4Vertex, hdiam, hediam⟩

/-- Simplicity of the multigraph lift `graphG4Multigraph`. -/
theorem graphG4Multigraph_simple : graphG4Multigraph.Simple :=
  (graphG4OfLabeling_properties controllerLabeling).1

/-- Connectivity of the explicit $(16, 5)$ graph `graphG4`. -/
theorem graphG4_connected : graphG4.Connected :=
  (graphG4OfLabeling_properties controllerLabeling).2.1

/-- $16$-regularity of the explicit $(16, 5)$ graph `graphG4`. -/
theorem graphG4_isRegularOfDegree_sixteen : graphG4.IsRegularOfDegree 16 :=
  (graphG4OfLabeling_properties controllerLabeling).2.2.1

/-- Exact diameter $\mathrm{diam}(G_4) = 5$ of `graphG4`. -/
theorem graphG4_diam_eq_five : graphG4.diam = 5 :=
  (graphG4OfLabeling_properties controllerLabeling).2.2.2.2.1

/-- Exact extended diameter $\mathrm{ediam}(G_4) = 5$ of `graphG4`. -/
theorem graphG4_ediam_eq_five : graphG4.ediam = 5 :=
  (graphG4OfLabeling_properties controllerLabeling).2.2.2.2.2

/-- Combined properties of the explicit $(16, 5)$ graph `graphG4`. -/
theorem graphG4_properties :
    graphG4Multigraph.Simple ∧
      graphG4.Connected ∧
      graphG4.IsRegularOfDegree 16 ∧
      Nat.card G4Vertex = 147456 ∧
      graphG4.diam = 5 ∧
      graphG4.ediam = 5 :=
  graphG4OfLabeling_properties controllerLabeling

/-- Properties of the polynomial-quotient presentation `graphG4AdjoinRoot` on
$(\mathbb{F}_2[\alpha]/(\alpha^2 + \alpha + 1))^5$. -/
theorem graphG4AdjoinRoot_properties :
    graphG4AdjoinRoot.Connected ∧
      graphG4AdjoinRoot.IsRegularOfDegree 16 ∧
      Nat.card ((Fin 6 × (ZMod 4 × ZMod 6)) × (Fin 5 → AdjoinRoot gf4Poly)) = 147456 ∧
      graphG4AdjoinRoot.diam = 5 ∧
      graphG4AdjoinRoot.ediam = 5 := by
  let _ : Fintype (AdjoinRoot gf4Poly) := Fintype.ofFinite (AdjoinRoot gf4Poly)
  have hcardF : Fintype.card (AdjoinRoot gf4Poly) = 4 := by
    rw [← Nat.card_eq_fintype_card, natCard_adjoinRoot_gf4Poly]
  have hcardV :
      Nat.card ((Fin 6 × (ZMod 4 × ZMod 6)) × (Fin 5 → AdjoinRoot gf4Poly)) = 147456 := by
    rw [Nat.card_eq_fintype_card, card_routeChartLift_verts, card_controllerVertex, hcardF]
    norm_num
  have hs : 1 ≤ 5 := by decide
  have hprinc := routeChartLift_principle hs controllerGraph_isRegularOfDegree_four
    controllerLabeling routeChartAdjoinRootGF4_isUniversal controllerGraph_isExactNBController_five
  rcases hprinc with ⟨-, -, hconn, hreg_raw, -, -, hdiam_le⟩
  have h44 : 4 * Fintype.card (AdjoinRoot gf4Poly) = 16 := by
    rw [hcardF]
  have hreg_fintype := h44 ▸ hreg_raw
  have hreg : graphG4AdjoinRoot.IsRegularOfDegree 16 :=
    isRegularOfDegree_congr_locallyFinite graphG4AdjoinRoot _ _ hreg_fintype
  have hmoore_lt :
      SimpleGraph.mooreBoundOdd 16 4 <
        Nat.card ((Fin 6 × (ZMod 4 × ZMod 6)) × (Fin 5 → AdjoinRoot gf4Poly)) := by
    rw [SimpleGraph.mooreBoundOdd_sixteen_four, hcardV]
    norm_num
  have hdiam : graphG4AdjoinRoot.diam = 5 :=
    diam_eq_succ_of_mooreBoundOdd_lt_natCard graphG4AdjoinRoot hconn hreg hdiam_le hmoore_lt
  have hediam : graphG4AdjoinRoot.ediam = 5 :=
    ediam_eq_succ_of_mooreBoundOdd_lt_natCard graphG4AdjoinRoot hconn hreg hdiam_le hmoore_lt
  exact ⟨hconn, hreg, hcardV, hdiam, hediam⟩

/-! ### 4. Main Theorems (`\label{thm:main}` and `\label{thm:bounds}`) -/

/-- **Main Theorem (Explicit Graphs $G_3$ and $G_4$)**: the explicit route-chart lift graphs
`graphG3` (on `G3Vertex`) and `graphG4` (on `G4Vertex`) are connected simple undirected graphs
satisfying:
1. `graphG3` is $12$-regular, $|V(G_3)| = 34{,}992$, and $\mathrm{diam}(G_3) = 5$.
2. `graphG4` is $16$-regular, $|V(G_4)| = 147{,}456$, and $\mathrm{diam}(G_4) = 5$. -/
theorem main_explicit_graphs :
    (graphG3.Connected ∧
      graphG3.IsRegularOfDegree 12 ∧
      Nat.card G3Vertex = 34992 ∧
      graphG3.diam = 5) ∧
    (graphG4.Connected ∧
      graphG4.IsRegularOfDegree 16 ∧
      Nat.card G4Vertex = 147456 ∧
      graphG4.diam = 5) :=
  ⟨⟨graphG3_connected, graphG3_isRegularOfDegree_twelve, natCard_G3Vertex, graphG3_diam_eq_five⟩,
   ⟨graphG4_connected, graphG4_isRegularOfDegree_sixteen, natCard_G4Vertex, graphG4_diam_eq_five⟩⟩

/-- Existential phrasing of `main_explicit_graphs` on canonical finite vertex sets. -/
theorem exists_explicit_graphs_G3_G4 :
    (∃ (G₃ : SimpleGraph G3Vertex) (_ : G₃.LocallyFinite),
      G₃.Connected ∧ G₃.IsRegularOfDegree 12 ∧ Nat.card G3Vertex = 34992 ∧ G₃.diam = 5) ∧
    (∃ (G₄ : SimpleGraph G4Vertex) (_ : G₄.LocallyFinite),
      G₄.Connected ∧ G₄.IsRegularOfDegree 16 ∧ Nat.card G4Vertex = 147456 ∧ G₄.diam = 5) :=
  ⟨⟨graphG3, inferInstance, graphG3_connected, graphG3_isRegularOfDegree_twelve, natCard_G3Vertex,
      graphG3_diam_eq_five⟩,
   ⟨graphG4, inferInstance, graphG4_connected, graphG4_isRegularOfDegree_sixteen, natCard_G4Vertex,
      graphG4_diam_eq_five⟩⟩

/-- **Degree/Diameter Lower Bound $N(12, 5) \ge 34{,}992$**: the maximum order of a finite
connected simple graph of maximum degree at most $12$ and diameter at most $5$ is at least
$34{,}992$ (via Petersen's 2-factor labeling existence in `\S A.7`). -/
theorem degreeDiameterMaxOrder_twelve_five_ge :
    34992 ≤ SimpleGraph.degreeDiameterMaxOrder 12 5 := by
  obtain ⟨ℓ⟩ := nonempty_inverseConsistentLabeling_fourSymbolAlphabet
    controllerGraph_isRegularOfDegree_four
  rcases graphG3OfLabeling_properties ℓ with ⟨-, hconn, hreg, -, hdiam, -⟩
  have hle := natCard_le_degreeDiameterMaxOrder (graphG3OfLabeling ℓ) hconn hreg le_rfl hdiam.le
  rwa [natCard_G3Vertex] at hle

/-- **Degree/Diameter Lower Bound $N(16, 5) \ge 147{,}456$**: the maximum order of a finite
connected simple graph of maximum degree at most $16$ and diameter at most $5$ is at least
$147{,}456$ (via Petersen's 2-factor labeling existence in `\S A.7`). -/
theorem degreeDiameterMaxOrder_sixteen_five_ge :
    147456 ≤ SimpleGraph.degreeDiameterMaxOrder 16 5 := by
  obtain ⟨ℓ⟩ := nonempty_inverseConsistentLabeling_fourSymbolAlphabet
    controllerGraph_isRegularOfDegree_four
  rcases graphG4OfLabeling_properties ℓ with ⟨-, hconn, hreg, hcard, hdiam, -⟩
  have hle := natCard_le_degreeDiameterMaxOrder (graphG4OfLabeling ℓ) hconn hreg le_rfl hdiam.le
  rwa [hcard] at hle

/-- **Main Degree/Diameter Lower Bounds**:
$N(12, 5) \ge 34{,}992$ and $N(16, 5) \ge 147{,}456$. -/
theorem degree_diameter_lower_bounds :
    34992 ≤ SimpleGraph.degreeDiameterMaxOrder 12 5 ∧
      147456 ≤ SimpleGraph.degreeDiameterMaxOrder 16 5 :=
  ⟨degreeDiameterMaxOrder_twelve_five_ge, degreeDiameterMaxOrder_sixteen_five_ge⟩

/-- Comparison with the previously recorded diameter-5 lower bounds ($29{,}621$ for $(12, 5)$ and
$132{,}496$ for $(16, 5)$) and the diameter-5 Moore upper bounds ($193{,}261$ and $867{,}857$). -/
theorem degree_diameter_bounds_summary :
    29621 < 34992 ∧
      34992 ≤ SimpleGraph.degreeDiameterMaxOrder 12 5 ∧
      SimpleGraph.degreeDiameterMaxOrder 12 5 ≤ 193261 ∧
      132496 < 147456 ∧
      147456 ≤ SimpleGraph.degreeDiameterMaxOrder 16 5 ∧
      SimpleGraph.degreeDiameterMaxOrder 16 5 ≤ 867857 := by
  refine ⟨by norm_num, degreeDiameterMaxOrder_twelve_five_ge, ?_,
    by norm_num, degreeDiameterMaxOrder_sixteen_five_ge, ?_⟩
  · exact (SimpleGraph.degreeDiameterMaxOrder_le_mooreBoundOdd 12 5).trans_eq
      SimpleGraph.mooreBoundOdd_twelve_five
  · exact (SimpleGraph.degreeDiameterMaxOrder_le_mooreBoundOdd 16 5).trans_eq
      SimpleGraph.mooreBoundOdd_sixteen_five

end Papers.arxiv_2606_15860
