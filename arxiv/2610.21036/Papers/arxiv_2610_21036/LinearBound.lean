module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangxu Kong, "Linear bounds for
   rich-neighbor edge-colorings", arXiv:2610.21036, https://arxiv.org/abs/2610.21036. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21036.AlmostStarForest
public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import PaperLib.Combinatorics.SimpleGraph.BipartiteMultigraphColoring

import PaperLib.Combinatorics.EdgeColoring.MultigraphEquitable
import PaperLib.Combinatorics.EdgeColoring.MultigraphVizing
import PaperLib.Combinatorics.EdgeColoring.Vizing
import Mathlib.Combinatorics.SimpleGraph.Finite
import TauCeti.Combinatorics.Graph.Connectivity.Bridge.OfSimpleGraph
import TauCeti.Combinatorics.Graph.Connectivity.Isomorphism
import TauCeti.Combinatorics.Graph.Simple

/-!
# Conflict Graph Degeneracy and the Linear Bound `rn(G) ≤ 3χ'(G)` for `arXiv:2610.21036`

Formalizes Section 2.2 (`\label{a-sec-conflicts}`) and the linear-bound corollaries from Section 1
of Jiangxu Kong, "Linear bounds for rich-neighbor edge-colorings" (`arXiv:2610.21036`), on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers under standard Lean axioms:

1. **Example `a-ex-triangle` and Figure `a-fig-conflict`**:
   Constructs `exampleConflictG`, the total edge-dominating `P_4` subgraph `exampleConflictF`, the
   proper `3`-edge-coloring `exampleConflictColoring`, verifies the three conflict witnesses making
   `B_1 ≅ K_3` (so `¬ B_1.Colorable 2` and `B_1.chromaticNumber = 3`), and characterizes the exact
   adjacency of the full conflict graph `Γ_F`.
2. **Lemma `a-lem-degenerate`**:
   `monoConflictGraph_isSubgraphDegenerate_two` and `monoConflictGraph_colorable_three` prove that
   every monochromatic conflict graph `B_i` of an almost-star forest is `2`-degenerate and
   `3`-colorable.
3. **Theorem `a-main-general`**:
   `exists_isRichNeighbor_refinement_prod`, `exists_isRichNeighbor_refinement`, and
   `richNeighborChromaticIndex_le_three_mul_chromaticNumber` (with `SimpleGraph` counterparts) prove
   that every proper `k`-edge-coloring refines to a rich-neighbor `3k`-edge-coloring and
   `rn(G) ≤ 3 * χ'(G)`.
4. **Linear-bound corollaries**:
   Shannon (`rn(G) ≤ 3 * (Δ + Δ / 2)`), Vizing simple (`rn(G) ≤ 3 * (Δ + 1)` on `Graph` and
   `SimpleGraph`), class-1 (`χ'(G) = Δ → rn(G) ≤ 3 * Δ`), and König bipartite
   (`rn(G) ≤ 3 * G.maxIncidenceCount`).
-/

public section

namespace Papers.arxiv_2610_21036

open Set
open scoped Graph

/-! ### 1. Example `a-ex-triangle` and Figure `a-fig-conflict` -/

section ConflictExample

/-- The 6-vertex graph `G` from Example `a-ex-triangle` (`x₀, x₁, x₂, x₃, y₁, y₂` encoded as
`0, 1, 2, 3, 4, 5 : Fin 6`) with edges `h₀ = x₀x₁`, `h₁ = x₁x₂`, `h₂ = x₂x₃`, `e₀ = x₀x₃`,
`e₁ = x₁y₁`, and `e₂ = x₂y₂`. -/
def exampleConflictG : SimpleGraph (Fin 6) where
  Adj u v :=
    s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
      s(u, v) = s(0, 3) ∨ s(u, v) = s(1, 4) ∨ s(u, v) = s(2, 5)
  symm := ⟨fun _ _ h ↦ by simpa only [Sym2.eq_swap] using h⟩
  loopless := ⟨fun x h ↦ by fin_cases x <;> simp at h⟩

instance : DecidableRel exampleConflictG.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (
    s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
      s(u, v) = s(0, 3) ∨ s(u, v) = s(1, 4) ∨ s(u, v) = s(2, 5)))

/-- Adjacency characterization for `exampleConflictG`. -/
@[simp]
theorem exampleConflictG_adj (u v : Fin 6) :
    exampleConflictG.Adj u v ↔
      s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
        s(u, v) = s(0, 3) ∨ s(u, v) = s(1, 4) ∨ s(u, v) = s(2, 5) :=
  Iff.rfl

/-- The `P_4` subgraph `F = x₀x₁x₂x₃` of `Graph.ofSimpleGraph exampleConflictG`. -/
def exampleConflictF : Graph (Fin 6) (Sym2 (Fin 6)) :=
  ((Graph.ofSimpleGraph exampleConflictG).induce {0, 1, 2, 3}).restrict
    {s(0, 1), s(1, 2), s(2, 3)}

/-- `exampleConflictF` is a subgraph of `Graph.ofSimpleGraph exampleConflictG`. -/
theorem exampleConflictF_le :
    exampleConflictF ≤ Graph.ofSimpleGraph exampleConflictG :=
  Graph.restrict_le.trans (Graph.induce_le fun _ _ ↦ Set.mem_univ _)

/-- Vertex set of `exampleConflictF`. -/
@[simp]
theorem exampleConflictF_vertexSet :
    V(exampleConflictF) = ({0, 1, 2, 3} : Set (Fin 6)) := by
  simp [exampleConflictF]

/-- Link characterization for `exampleConflictF`. -/
@[simp]
theorem exampleConflictF_isLink (e : Sym2 (Fin 6)) (x y : Fin 6) :
    exampleConflictF.IsLink e x y ↔
      (e = s(0, 1) ∨ e = s(1, 2) ∨ e = s(2, 3)) ∧ s(x, y) = e := by
  simp only [exampleConflictF, Graph.restrict_isLink, Graph.induce_isLink,
    Graph.ofSimpleGraph_isLink, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨he, ⟨hxy, _⟩, _, _⟩
    exact ⟨he, hxy.symm⟩
  · rintro ⟨he, hxy⟩
    refine ⟨he, ⟨hxy.symm, ?_⟩, ?_, ?_⟩
    · rcases he with rfl | rfl | rfl <;> simp
    all_goals
      rcases he with rfl | rfl | rfl <;>
        rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- Edge set of `exampleConflictF`. -/
@[simp]
theorem exampleConflictF_edgeSet :
    E(exampleConflictF) = ({s(0, 1), s(1, 2), s(2, 3)} : Set (Sym2 (Fin 6))) := by
  ext e
  rw [Graph.edgeSet_eq_setOfPred_exists_isLink]
  simp only [exampleConflictF_isLink, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, _, he, _⟩; exact he
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, 1, Or.inl rfl, rfl⟩
    · exact ⟨1, 2, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨2, 3, Or.inr (Or.inr rfl), rfl⟩

/-- `exampleConflictF` is a `P_4` graph (`IsPathFourGraph`). -/
theorem exampleConflictF_isPathFour : IsPathFourGraph exampleConflictF := by
  rw [isPathFourGraph_iff]
  let to4 : Fin 6 → Fin 4 := fun x ↦ ⟨x.1 % 4, Nat.mod_lt _ (by decide)⟩
  let of4 : Fin 4 → Fin 6 := Fin.castAdd 2
  have hmem4 : ∀ x : Fin 6, x ∈ V(exampleConflictF) → of4 (to4 x) = x := by
    intro x hx
    fin_cases x <;> simp_all [to4, of4]
  have hmem_of4 : ∀ i : Fin 4, of4 i ∈ V(exampleConflictF) := by
    intro i; rw [exampleConflictF_vertexSet]; fin_cases i <;> simp [of4]
  have hto_of : ∀ i : Fin 4, to4 (of4 i) = i := by
    intro i; fin_cases i <;> decide
  let vEquiv : V(exampleConflictF) ≃ V(Graph.ofSimpleGraph (SimpleGraph.pathGraph 4)) :=
    { toFun := fun x ↦ ⟨to4 x.1, Set.mem_univ _⟩
      invFun := fun y ↦ ⟨of4 y.1, hmem_of4 y.1⟩
      left_inv := fun x ↦ Subtype.ext (hmem4 x.1 x.2)
      right_inv := fun y ↦ Subtype.ext (hto_of y.1) }
  have hmapF : ∀ e ∈ E(exampleConflictF),
      Sym2.map to4 e ∈ E(Graph.ofSimpleGraph (SimpleGraph.pathGraph 4)) := by
    intro e he
    rw [exampleConflictF_edgeSet] at he
    rw [Graph.edgeSet_ofSimpleGraph]
    rcases he with rfl | rfl | rfl <;>
      simp [Sym2.map_mk, to4, SimpleGraph.pathGraph_adj]
  have hmapP : ∀ e ∈ E(Graph.ofSimpleGraph (SimpleGraph.pathGraph 4)),
      Sym2.map of4 e ∈ E(exampleConflictF) := by
    intro e he
    rw [Graph.edgeSet_ofSimpleGraph] at he
    induction e using Sym2.inductionOn with | hf u v =>
    rw [SimpleGraph.mem_edgeSet] at he
    rw [exampleConflictF_edgeSet]
    fin_cases u <;> fin_cases v <;> simp [SimpleGraph.pathGraph_adj] at he <;>
      simp [Sym2.map_mk, of4, Sym2.eq_swap]
  let eEquiv : E(exampleConflictF) ≃ E(Graph.ofSimpleGraph (SimpleGraph.pathGraph 4)) :=
    { toFun := fun e ↦ ⟨Sym2.map to4 e.1, hmapF e.1 e.2⟩
      invFun := fun e ↦ ⟨Sym2.map of4 e.1, hmapP e.1 e.2⟩
      left_inv := fun ⟨s, hs⟩ ↦ Subtype.ext (by
        rw [exampleConflictF_edgeSet] at hs
        rcases hs with rfl | rfl | rfl <;> simp [Sym2.map_mk, to4, of4])
      right_inv := fun ⟨s, hs⟩ ↦ Subtype.ext (by
        rw [Graph.edgeSet_ofSimpleGraph] at hs
        induction s using Sym2.inductionOn with | hf u v =>
        rw [SimpleGraph.mem_edgeSet] at hs
        fin_cases u <;> fin_cases v <;> simp [SimpleGraph.pathGraph_adj] at hs <;>
          simp [Sym2.map_mk, to4, of4]) }
  refine ⟨⟨vEquiv, eEquiv, fun e x y ↦ ?_⟩⟩
  rcases e with ⟨e, he⟩
  rw [exampleConflictF_edgeSet] at he
  rcases x with ⟨x, hx⟩
  rcases y with ⟨y, hy⟩
  rw [exampleConflictF_vertexSet] at hx hy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  change (Graph.ofSimpleGraph (SimpleGraph.pathGraph 4)).IsLink
      (Sym2.map to4 e) (to4 x) (to4 y) ↔ exampleConflictF.IsLink e x y
  simp only [Graph.ofSimpleGraph_isLink, exampleConflictF_isLink]
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    rcases he with rfl | rfl | rfl <;>
    simp [Sym2.map_mk, to4, SimpleGraph.pathGraph_adj]

/-- `exampleConflictF` is total edge-dominating in `Graph.ofSimpleGraph exampleConflictG`. -/
theorem exampleConflictF_isTotalEdgeDominating :
    IsTotalEdgeDominating (Graph.ofSimpleGraph exampleConflictG) exampleConflictF := by
  rw [isTotalEdgeDominating_iff]
  refine ⟨exampleConflictF_le, fun e he ↦ ?_⟩
  rw [Graph.edgeSet_ofSimpleGraph] at he
  induction e using Sym2.inductionOn with | hf u v =>
  rw [SimpleGraph.mem_edgeSet, exampleConflictG_adj] at he
  have hlink : ∀ a b : Fin 6, exampleConflictG.Adj a b →
      (Graph.ofSimpleGraph exampleConflictG).Inc s(a, b) a ∧
      (Graph.ofSimpleGraph exampleConflictG).Inc s(a, b) b := fun a b hab ↦
    let h := (Graph.ofSimpleGraph_isLink exampleConflictG s(a, b) a b).mpr ⟨rfl, hab⟩
    ⟨h.inc_left, h.inc_right⟩
  fin_cases u <;> fin_cases v <;> dsimp at he ⊢ <;> simp at he
  · exact ⟨s(1, 2), by simp, by decide, 1, (hlink 0 1 (by decide)).2, (hlink 1 2 (by decide)).1⟩
  · exact ⟨s(0, 1), by simp, by decide, 0, (hlink 0 3 (by decide)).1, (hlink 0 1 (by decide)).1⟩
  · exact ⟨s(1, 2), by simp, by decide, 1, (hlink 1 0 (by decide)).1, (hlink 1 2 (by decide)).1⟩
  · exact ⟨s(0, 1), by simp, by decide, 1, (hlink 1 2 (by decide)).1, (hlink 0 1 (by decide)).2⟩
  · exact ⟨s(0, 1), by simp, by decide, 1, (hlink 1 4 (by decide)).1, (hlink 0 1 (by decide)).2⟩
  · exact ⟨s(0, 1), by simp, by decide, 1, (hlink 2 1 (by decide)).2, (hlink 0 1 (by decide)).2⟩
  · exact ⟨s(1, 2), by simp, by decide, 2, (hlink 2 3 (by decide)).1, (hlink 1 2 (by decide)).2⟩
  · exact ⟨s(1, 2), by simp, by decide, 2, (hlink 2 5 (by decide)).1, (hlink 1 2 (by decide)).2⟩
  · exact ⟨s(2, 3), by simp, by decide, 3, (hlink 3 0 (by decide)).1, (hlink 2 3 (by decide)).2⟩
  · exact ⟨s(1, 2), by simp, by decide, 2, (hlink 3 2 (by decide)).2, (hlink 1 2 (by decide)).2⟩
  · exact ⟨s(0, 1), by simp, by decide, 1, (hlink 4 1 (by decide)).2, (hlink 0 1 (by decide)).2⟩
  · exact ⟨s(2, 3), by simp, by decide, 2, (hlink 5 2 (by decide)).2, (hlink 2 3 (by decide)).1⟩

/-- The edge `e₀ = x₀x₃` in `Graph.ofSimpleGraph exampleConflictG`. -/
def exampleE₀ : E(Graph.ofSimpleGraph exampleConflictG) :=
  ⟨s(0, 3), by simp [Graph.edgeSet_ofSimpleGraph]⟩

/-- The edge `e₁ = x₁y₁` in `Graph.ofSimpleGraph exampleConflictG`. -/
def exampleE₁ : E(Graph.ofSimpleGraph exampleConflictG) :=
  ⟨s(1, 4), by simp [Graph.edgeSet_ofSimpleGraph]⟩

/-- The edge `e₂ = x₂y₂` in `Graph.ofSimpleGraph exampleConflictG`. -/
def exampleE₂ : E(Graph.ofSimpleGraph exampleConflictG) :=
  ⟨s(2, 5), by simp [Graph.edgeSet_ofSimpleGraph]⟩

/-- The edge `h₀ = x₀x₁` in `Graph.ofSimpleGraph exampleConflictG`. -/
def exampleH₀ : E(Graph.ofSimpleGraph exampleConflictG) :=
  ⟨s(0, 1), by simp [Graph.edgeSet_ofSimpleGraph]⟩

/-- The edge `h₁ = x₁x₂` in `Graph.ofSimpleGraph exampleConflictG`. -/
def exampleH₁ : E(Graph.ofSimpleGraph exampleConflictG) :=
  ⟨s(1, 2), by simp [Graph.edgeSet_ofSimpleGraph]⟩

/-- The edge `h₂ = x₂x₃` in `Graph.ofSimpleGraph exampleConflictG`. -/
def exampleH₂ : E(Graph.ofSimpleGraph exampleConflictG) :=
  ⟨s(2, 3), by simp [Graph.edgeSet_ofSimpleGraph]⟩

/-- The edge `h₀ = x₀x₁` in `exampleConflictF`. -/
def exampleFH₀ : E(exampleConflictF) :=
  ⟨s(0, 1), by simp⟩

/-- The edge `h₁ = x₁x₂` in `exampleConflictF`. -/
def exampleFH₁ : E(exampleConflictF) :=
  ⟨s(1, 2), by simp⟩

/-- The edge `h₂ = x₂x₃` in `exampleConflictF`. -/
def exampleFH₂ : E(exampleConflictF) :=
  ⟨s(2, 3), by simp⟩

private lemma exampleConflictG_edge_cases (e : E(Graph.ofSimpleGraph exampleConflictG)) :
    e = exampleE₀ ∨ e = exampleE₁ ∨ e = exampleE₂ ∨
      e = exampleH₀ ∨ e = exampleH₁ ∨ e = exampleH₂ := by
  rcases e with ⟨s, hs⟩
  rw [Graph.edgeSet_ofSimpleGraph] at hs
  induction s using Sym2.inductionOn with | hf u v =>
  rw [SimpleGraph.mem_edgeSet] at hs
  fin_cases u <;> fin_cases v <;> simp at hs <;>
    simp [exampleE₀, exampleE₁, exampleE₂, exampleH₀, exampleH₁, exampleH₂, Sym2.eq_swap]

private lemma exampleConflictF_edge_cases (h : E(exampleConflictF)) :
    h = exampleFH₀ ∨ h = exampleFH₁ ∨ h = exampleFH₂ := by
  rcases h with ⟨s, hs⟩
  rw [exampleConflictF_edgeSet] at hs
  rcases hs with rfl | rfl | rfl <;>
    simp [exampleFH₀, exampleFH₁, exampleFH₂]

/-- Proper `3`-edge-coloring `ψ` of `Graph.ofSimpleGraph exampleConflictG` from Example
`a-ex-triangle`, assigning `0` to `e₀, e₁, e₂`, `1` to `h₀, h₂`, and `2` to `h₁`. -/
def exampleConflictColoring : (Graph.ofSimpleGraph exampleConflictG).EdgeColoring (Fin 3) :=
  Graph.EdgeColoring.mk
    (fun e ↦ if e.1 = s(0, 1) ∨ e.1 = s(2, 3) then 1 else if e.1 = s(1, 2) then 2 else 0)
    (by
      intro e f x hne he hf
      rcases exampleConflictG_edge_cases e with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases exampleConflictG_edge_cases f with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        first
        | exact (hne rfl).elim
        | (fin_cases x <;>
            simp [exampleE₀, exampleE₁, exampleE₂, exampleH₀, exampleH₁, exampleH₂] at he hf ⊢))

@[simp]
theorem exampleConflictColoring_e0 : exampleConflictColoring exampleE₀ = 0 := by
  rw [exampleConflictColoring, Graph.EdgeColoring.coe_mk]
  simp [exampleE₀]

@[simp]
theorem exampleConflictColoring_e1 : exampleConflictColoring exampleE₁ = 0 := by
  rw [exampleConflictColoring, Graph.EdgeColoring.coe_mk]
  simp [exampleE₁]

@[simp]
theorem exampleConflictColoring_e2 : exampleConflictColoring exampleE₂ = 0 := by
  rw [exampleConflictColoring, Graph.EdgeColoring.coe_mk]
  simp [exampleE₂]

@[simp]
theorem exampleConflictColoring_h0 : exampleConflictColoring exampleH₀ = 1 := by
  rw [exampleConflictColoring, Graph.EdgeColoring.coe_mk]
  simp [exampleH₀]

@[simp]
theorem exampleConflictColoring_h1 : exampleConflictColoring exampleH₁ = 2 := by
  rw [exampleConflictColoring, Graph.EdgeColoring.coe_mk]
  simp [exampleH₁]

@[simp]
theorem exampleConflictColoring_h2 : exampleConflictColoring exampleH₂ = 1 := by
  rw [exampleConflictColoring, Graph.EdgeColoring.coe_mk]
  simp [exampleH₂]

/-- `h₀ = x₀x₁` is an `F`-witness for `(e₀, e₁)`. -/
theorem exampleConflict_witness_e0_e1 :
    IsConflictWitness (Graph.ofSimpleGraph exampleConflictG) exampleConflictF
      exampleE₀ exampleE₁ exampleFH₀ := by
  rw [isConflictWitness_iff]
  refine ⟨0, 1, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp [exampleFH₀]
  · exact ⟨3, by simp [exampleE₀]⟩
  · simp [exampleE₀, Graph.Inc, Graph.ofSimpleGraph_isLink]
  · exact ⟨4, by simp [exampleE₁]⟩
  · simp [exampleE₁, Graph.Inc, Graph.ofSimpleGraph_isLink]

/-- `h₁ = x₁x₂` is an `F`-witness for `(e₁, e₂)`. -/
theorem exampleConflict_witness_e1_e2 :
    IsConflictWitness (Graph.ofSimpleGraph exampleConflictG) exampleConflictF
      exampleE₁ exampleE₂ exampleFH₁ := by
  rw [isConflictWitness_iff]
  refine ⟨1, 2, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp [exampleFH₁]
  · exact ⟨4, by simp [exampleE₁]⟩
  · simp [exampleE₁, Graph.Inc, Graph.ofSimpleGraph_isLink]
  · exact ⟨5, by simp [exampleE₂]⟩
  · simp [exampleE₂, Graph.Inc, Graph.ofSimpleGraph_isLink]

/-- `h₂ = x₂x₃` is an `F`-witness for `(e₂, e₀)`. -/
theorem exampleConflict_witness_e2_e0 :
    IsConflictWitness (Graph.ofSimpleGraph exampleConflictG) exampleConflictF
      exampleE₂ exampleE₀ exampleFH₂ := by
  rw [isConflictWitness_iff]
  refine ⟨2, 3, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp [exampleFH₂]
  · exact ⟨5, by simp [exampleE₂]⟩
  · simp [exampleE₂, Graph.Inc, Graph.ofSimpleGraph_isLink]
  · exact ⟨0, by simp [exampleE₀]⟩
  · simp [exampleE₀, Graph.Inc, Graph.ofSimpleGraph_isLink]

private lemma exampleE₀_ne_exampleE₁ : exampleE₀ ≠ exampleE₁ := by
  intro h; have h' := congrArg Subtype.val h; simp [exampleE₀, exampleE₁] at h'

private lemma exampleE₀_ne_exampleE₂ : exampleE₀ ≠ exampleE₂ := by
  intro h; have h' := congrArg Subtype.val h; simp [exampleE₀, exampleE₂] at h'

private lemma exampleE₁_ne_exampleE₂ : exampleE₁ ≠ exampleE₂ := by
  intro h; have h' := congrArg Subtype.val h; simp [exampleE₁, exampleE₂] at h'

private def exampleToFin3 (e : E(Graph.ofSimpleGraph exampleConflictG)) : Fin 3 :=
  if e = exampleE₀ then 0 else if e = exampleE₁ then 1 else 2

private lemma exampleToFin3_e0 : exampleToFin3 exampleE₀ = 0 := by
  simp [exampleToFin3]

private lemma exampleToFin3_e1 : exampleToFin3 exampleE₁ = 1 := by
  simp [exampleToFin3, exampleE₀_ne_exampleE₁.symm]

private lemma exampleToFin3_e2 : exampleToFin3 exampleE₂ = 2 := by
  simp [exampleToFin3, exampleE₀_ne_exampleE₂.symm, exampleE₁_ne_exampleE₂.symm]

/-- The monochromatic conflict graph `B_1` (color `0` in `Fin 3`) is isomorphic to `K_3`. -/
def exampleConflict_monoZero_iso_completeThree :
    monoConflictGraph (Graph.ofSimpleGraph exampleConflictG) exampleConflictF
        exampleConflictColoring 0 ≃g
      SimpleGraph.completeGraph (Fin 3) where
  toFun v := exampleToFin3 v.1
  invFun
    | 0 => ⟨exampleE₀, exampleConflictColoring_e0⟩
    | 1 => ⟨exampleE₁, exampleConflictColoring_e1⟩
    | 2 => ⟨exampleE₂, exampleConflictColoring_e2⟩
  left_inv v := by
    rcases v with ⟨e, he⟩
    rcases exampleConflictG_edge_cases e with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [exampleToFin3_e0]
    · simp [exampleToFin3_e1]
    · simp [exampleToFin3_e2]
    all_goals simp at he
  right_inv i := by
    fin_cases i
    · simp [exampleToFin3_e0]
    · simp [exampleToFin3_e1]
    · simp [exampleToFin3_e2]
  map_rel_iff' {u v} := by
    rcases u with ⟨eu, hu⟩
    rcases v with ⟨ev, hv⟩
    rcases exampleConflictG_edge_cases eu with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases exampleConflictG_edge_cases ev with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [exampleConflictColoring_e0, exampleConflictColoring_e1, exampleConflictColoring_e2,
        exampleConflictColoring_h0, exampleConflictColoring_h1, exampleConflictColoring_h2]
        at hu hv
    all_goals
      first
      | exact absurd hu (by decide)
      | exact absurd hv (by decide)
      | (simp only [Equiv.coe_fn_mk, SimpleGraph.completeGraph_eq_top, SimpleGraph.top_adj,
           monoConflictGraph_adj, conflictGraph_adj_iff_exists_witness]
         try rw [exampleToFin3_e0]
         try rw [exampleToFin3_e1]
         try rw [exampleToFin3_e2]
         first
         | exact ⟨fun h ↦ False.elim (h rfl), fun h ↦ False.elim (h.1 rfl)⟩
         | exact ⟨fun _ ↦ ⟨exampleE₀_ne_exampleE₁, exampleFH₀, exampleConflict_witness_e0_e1⟩,
             fun _ ↦ by decide⟩
         | exact ⟨fun _ ↦ ⟨exampleE₀_ne_exampleE₁.symm, exampleFH₀,
               exampleConflict_witness_e0_e1.symm⟩, fun _ ↦ by decide⟩
         | exact ⟨fun _ ↦ ⟨exampleE₁_ne_exampleE₂, exampleFH₁, exampleConflict_witness_e1_e2⟩,
             fun _ ↦ by decide⟩
         | exact ⟨fun _ ↦ ⟨exampleE₁_ne_exampleE₂.symm, exampleFH₁,
               exampleConflict_witness_e1_e2.symm⟩, fun _ ↦ by decide⟩
         | exact ⟨fun _ ↦ ⟨exampleE₀_ne_exampleE₂.symm, exampleFH₂, exampleConflict_witness_e2_e0⟩,
             fun _ ↦ by decide⟩
         | exact ⟨fun _ ↦ ⟨exampleE₀_ne_exampleE₂, exampleFH₂,
               exampleConflict_witness_e2_e0.symm⟩, fun _ ↦ by decide⟩)

/-- The monochromatic conflict graph `B_1` is not `2`-colorable. -/
theorem exampleConflict_monoZero_not_colorable_two :
    ¬ (monoConflictGraph (Graph.ofSimpleGraph exampleConflictG) exampleConflictF
        exampleConflictColoring 0).Colorable 2 := by
  rw [SimpleGraph.colorable_congr exampleConflict_monoZero_iso_completeThree]
  intro hc
  have hle := SimpleGraph.Colorable.chromaticNumber_le hc
  rw [SimpleGraph.chromaticNumber_top] at hle
  norm_num at hle

/-- The monochromatic conflict graph `B_1` has chromatic number `3`. -/
theorem exampleConflict_monoZero_chromaticNumber :
    (monoConflictGraph (Graph.ofSimpleGraph exampleConflictG) exampleConflictF
        exampleConflictColoring 0).chromaticNumber = 3 := by
  rw [SimpleGraph.chromaticNumber_congr exampleConflict_monoZero_iso_completeThree,
    SimpleGraph.chromaticNumber_top]
  rfl

/-- Exact full adjacency of the conflict graph `Γ_F` matching Figure `a-fig-conflict(b)`:
the triangle `e₀-e₁-e₂`, the edge `e₀-h₁`, and the path `e₁-h₂-h₀-e₂`. -/
theorem exampleConflict_conflictGraph_adj_iff
    (a b : E(Graph.ofSimpleGraph exampleConflictG)) :
    (conflictGraph (Graph.ofSimpleGraph exampleConflictG) exampleConflictF).Adj a b ↔
      s(a, b) ∈ ({s(exampleE₀, exampleE₁), s(exampleE₁, exampleE₂), s(exampleE₂, exampleE₀),
        s(exampleE₀, exampleH₁), s(exampleE₁, exampleH₂), s(exampleH₂, exampleH₀),
        s(exampleH₀, exampleE₂)} : Set (Sym2 E(Graph.ofSimpleGraph exampleConflictG))) := by
  have h01 : IsConflictWitness (Graph.ofSimpleGraph exampleConflictG) exampleConflictF
      exampleE₀ exampleH₁ exampleFH₀ := by
    rw [isConflictWitness_iff]
    refine ⟨0, 1, by simp [exampleFH₀], ⟨⟨3, by simp [exampleE₀]⟩, ?_⟩,
      ⟨⟨2, by simp [exampleH₁]⟩, ?_⟩⟩
    · simp [exampleE₀]
    · simp [exampleH₁]
  have h12 : IsConflictWitness (Graph.ofSimpleGraph exampleConflictG) exampleConflictF
      exampleE₁ exampleH₂ exampleFH₁ := by
    rw [isConflictWitness_iff]
    refine ⟨1, 2, by simp [exampleFH₁], ⟨⟨4, by simp [exampleE₁]⟩, ?_⟩,
      ⟨⟨3, by simp [exampleH₂]⟩, ?_⟩⟩
    · simp [exampleE₁]
    · simp [exampleH₂]
  have h20 : IsConflictWitness (Graph.ofSimpleGraph exampleConflictG) exampleConflictF
      exampleH₂ exampleH₀ exampleFH₁ := by
    rw [isConflictWitness_iff]
    refine ⟨2, 1, by simp [exampleFH₁], ⟨⟨3, by simp [exampleH₂]⟩, ?_⟩,
      ⟨⟨0, by simp [exampleH₀]⟩, ?_⟩⟩
    · simp [exampleH₂]
    · simp [exampleH₀]
  have h02 : IsConflictWitness (Graph.ofSimpleGraph exampleConflictG) exampleConflictF
      exampleH₀ exampleE₂ exampleFH₁ := by
    rw [isConflictWitness_iff]
    refine ⟨1, 2, by simp [exampleFH₁], ⟨⟨0, by simp [exampleH₀]⟩, ?_⟩,
      ⟨⟨5, by simp [exampleE₂]⟩, ?_⟩⟩
    · simp [exampleH₀]
    · simp [exampleE₂]
  rw [conflictGraph_adj_iff_exists_witness]
  constructor
  · rintro ⟨hne, h, hw⟩
    rw [isConflictWitness_iff] at hw
    rcases hw with ⟨x, y, hxy, ⟨hx1, hny1⟩, ⟨hy2, hnx2⟩⟩
    rw [exampleConflictF_isLink] at hxy
    rcases exampleConflictF_edge_cases h with rfl | rfl | rfl <;>
      simp only [exampleFH₀, exampleFH₁, exampleFH₂] at hxy <;>
      rcases Sym2.eq_iff.mp hxy.2.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals
      rcases exampleConflictG_edge_cases a with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [exampleE₀, exampleE₁, exampleE₂, exampleH₀, exampleH₁, exampleH₂] at hx1 hny1
    all_goals
      rcases exampleConflictG_edge_cases b with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [exampleE₀, exampleE₁, exampleE₂, exampleH₀, exampleH₁, exampleH₂] at hne hy2 hnx2
    all_goals simp [Sym2.eq_swap]
  · intro hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at hmem
    have he01 : exampleE₀ ≠ exampleE₁ := by simp [exampleE₀, exampleE₁]
    have he12 : exampleE₁ ≠ exampleE₂ := by simp [exampleE₁, exampleE₂]
    have he20 : exampleE₂ ≠ exampleE₀ := by simp [exampleE₂, exampleE₀]
    have he0h1 : exampleE₀ ≠ exampleH₁ := by simp [exampleE₀, exampleH₁]
    have he1h2 : exampleE₁ ≠ exampleH₂ := by simp [exampleE₁, exampleH₂]
    have hh2h0 : exampleH₂ ≠ exampleH₀ := by simp [exampleH₂, exampleH₀]
    have hh0e2 : exampleH₀ ≠ exampleE₂ := by simp [exampleH₀, exampleE₂]
    rcases hmem with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
        (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
        (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨he01, exampleFH₀, exampleConflict_witness_e0_e1⟩
    · exact ⟨he01.symm, exampleFH₀, exampleConflict_witness_e0_e1.symm⟩
    · exact ⟨he12, exampleFH₁, exampleConflict_witness_e1_e2⟩
    · exact ⟨he12.symm, exampleFH₁, exampleConflict_witness_e1_e2.symm⟩
    · exact ⟨he20, exampleFH₂, exampleConflict_witness_e2_e0⟩
    · exact ⟨he20.symm, exampleFH₂, exampleConflict_witness_e2_e0.symm⟩
    · exact ⟨he0h1, exampleFH₀, h01⟩
    · exact ⟨he0h1.symm, exampleFH₀, h01.symm⟩
    · exact ⟨he1h2, exampleFH₁, h12⟩
    · exact ⟨he1h2.symm, exampleFH₁, h12.symm⟩
    · exact ⟨hh2h0, exampleFH₁, h20⟩
    · exact ⟨hh2h0.symm, exampleFH₁, h20.symm⟩
    · exact ⟨hh0e2, exampleFH₁, h02⟩
    · exact ⟨hh0e2.symm, exampleFH₁, h02.symm⟩

end ConflictExample

/-! ### 2. Monochromatic Conflict Graphs Are `2`-Degenerate (`\label{a-lem-degenerate}`) -/

section DegeneracyLemma

private lemma mem_vertexSet_of_inc_of_mem_edgeSet {α β : Type*} {G K : Graph α β}
    (hKG : K ≤ G) {e : β} {z : α} (heK : e ∈ E(K)) (hinc : G.Inc e z) : z ∈ V(K) := by
  obtain ⟨a, b, hab⟩ := K.exists_isLink_of_mem_edgeSet heK
  rcases hinc.eq_or_eq_of_isLink (hab.mono hKG) with rfl | rfl <;>
    [exact hab.left_mem; exact hab.right_mem]

private lemma chosenWitness_inj {α β : Type*} {G F : Graph α β} {C : Type*}
    (ψ : G.EdgeColoring C) (i : C)
    (S : Finset {e : E(G) // ψ e = i})
    (w : ((monoConflictGraph G F ψ i).induce (S : Set {e : E(G) // ψ e = i})).edgeSet → E(F))
    (hw : ∀ a, IsConflictWitness G F a.1.out.1.1.1 a.1.out.2.1.1 (w a)) :
    Function.Injective w := by
  intro a₁ a₂ heq
  obtain ⟨x₁, y₁, hxy₁, ⟨hx₁, _⟩, ⟨hy₁, _⟩⟩ := (isConflictWitness_iff).mp (hw a₁)
  obtain ⟨x₂, y₂, hxy₂, ⟨hx₂, _⟩, ⟨hy₂, _⟩⟩ := (isConflictWitness_iff).mp (hw a₂)
  rw [← heq] at hxy₂
  have hmatch : ∀ {e₁ e₂ : S} {z : α}, G.Inc e₁.1.1 z → G.Inc e₂.1.1 z → e₁ = e₂ := by
    intro e₁ e₂ z he₁ he₂
    by_contra hne
    exact ψ.ne_of_inc (fun h ↦ hne (Subtype.ext (Subtype.ext h))) he₁ he₂
      (e₁.1.2.trans e₂.1.2.symm)
  rcases hxy₁.eq_and_eq_or_eq_and_eq hxy₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h1 : a₁.1.out.1 = a₂.1.out.1 := hmatch hx₁ hx₂
    have h2 : a₁.1.out.2 = a₂.1.out.2 := hmatch hy₁ hy₂
    exact Subtype.ext ((Sym2.mk_fst_out_snd_out a₁.1).symm.trans
      ((by rw [h1, h2] : s(a₁.1.out.1, a₁.1.out.2) = s(a₂.1.out.1, a₂.1.out.2)).trans
        (Sym2.mk_fst_out_snd_out a₂.1)))
  · have h1 : a₁.1.out.1 = a₂.1.out.2 := hmatch hx₁ hy₂
    have h2 : a₁.1.out.2 = a₂.1.out.1 := hmatch hy₁ hx₂
    exact Subtype.ext ((Sym2.mk_fst_out_snd_out a₁.1).symm.trans
      ((by rw [h1, h2, Sym2.eq_swap] :
          s(a₁.1.out.1, a₁.1.out.2) = s(a₂.1.out.1, a₂.1.out.2)).trans
        (Sym2.mk_fst_out_snd_out a₂.1)))

private noncomputable def compOfEdgeF {α β : Type*} (F : Graph α β) (h : E(F)) :
    F.ConnectedComponent :=
  let x := (F.exists_isLink_of_mem_edgeSet h.2).choose
  let hlink := (F.exists_isLink_of_mem_edgeSet h.2).choose_spec.choose_spec
  F.connectedComponentOf x hlink.left_mem

private lemma mem_edgeSet_compOfEdgeF {α β : Type*} {F : Graph α β} (h : E(F)) :
    h.1 ∈ E((compOfEdgeF F h).1) := by
  let hlink := (F.exists_isLink_of_mem_edgeSet h.2).choose_spec.choose_spec
  exact (compOfEdgeF F h).property.isClosedSubgraph.closed hlink.inc_left
    (Graph.mem_vertexSet_connectedComponentOf_self hlink.left_mem)

private lemma compOfEdgeF_eq_of_mem {α β : Type*} {F : Graph α β} {h : E(F)}
    {C : F.ConnectedComponent} (hh : h.1 ∈ E(C.1)) : compOfEdgeF F h = C := by
  let x := (F.exists_isLink_of_mem_edgeSet h.2).choose
  let hlink := (F.exists_isLink_of_mem_edgeSet h.2).choose_spec.choose_spec
  obtain ⟨a, b, hab⟩ := C.1.exists_isLink_of_mem_edgeSet hh
  have hxmem : x ∈ V(C.1) := by
    rcases hlink.left_eq_or_eq (hab.mono C.property.le) with rfl | rfl
    · exact hab.left_mem
    · exact hab.right_mem
  exact Graph.ConnectedComponent.eq_of_mem_of_mem
    (Graph.mem_vertexSet_connectedComponentOf_self hlink.left_mem) hxmem

/-- **Lemma `a-lem-degenerate`** (`2`-degeneracy): for any almost-star forest `F ≤ G` and proper
edge-coloring `ψ` of a loopless multigraph `G`, every monochromatic conflict graph
`monoConflictGraph G F ψ i` is `2`-subgraph-degenerate. -/
theorem monoConflictGraph_isSubgraphDegenerate_two {α β : Type*} {G F : Graph α β} [G.Loopless]
    (hF : IsAlmostStarForest G F) {C : Type*} (ψ : G.EdgeColoring C) (i : C) :
    (monoConflictGraph G F ψ i).IsSubgraphDegenerate 2 := by
  classical
  rw [SimpleGraph.isSubgraphDegenerate_iff_forall_induce]
  intro S hSne
  by_contra hdeg
  push Not at hdeg
  let x₀_α : α := (G.exists_isLink_of_mem_edgeSet hSne.choose.1.2).choose
  let B := monoConflictGraph G F ψ i
  let H := B.induce (S : Set {e : E(G) // ψ e = i})
  have hdeg3 : ∀ v : (S : Set {e : E(G) // ψ e = i}), 3 ≤ H.degree v :=
    fun v ↦ Nat.succ_le_of_lt (hdeg v)
  let n : ℕ := S.card
  have hcardS : Fintype.card (S : Set {e : E(G) // ψ e = i}) = n := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hn4 : 4 ≤ n := by
    obtain ⟨v₀, hv₀⟩ := hSne
    have hv3 := hdeg3 ⟨v₀, hv₀⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hv3
    have hsub : H.neighborFinset ⟨v₀, hv₀⟩ ⊆ Finset.univ.erase ⟨v₀, hv₀⟩ := fun w hw ↦
      Finset.mem_erase.mpr
        ⟨(H.ne_of_adj ((SimpleGraph.mem_neighborFinset H _ w).mp hw)).symm, Finset.mem_univ w⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardS] at hle
    omega
  have hhand : 3 * n ≤ 2 * H.edgeFinset.card := by
    have hsum := H.sum_degrees_eq_twice_card_edges
    have hlow : 3 * n ≤ ∑ v : (S : Set {e : E(G) // ψ e = i}), H.degree v := by
      calc 3 * n = ∑ _ : (S : Set {e : E(G) // ψ e = i}), 3 := by
            simp only [Finset.sum_const, Finset.card_univ, hcardS, smul_eq_mul, mul_comm]
        _ ≤ ∑ v : (S : Set {e : E(G) // ψ e = i}), H.degree v :=
            Finset.sum_le_sum fun v _ ↦ hdeg3 v
    rw [hsum] at hlow
    exact hlow
  let M : Finset E(G) := S.image Subtype.val
  have hM_card : M.card = n := Finset.card_image_of_injective S Subtype.val_injective
  have hM_col : ∀ e ∈ M, ψ e = i := fun e he ↦ by
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp he; exact v.2
  have hM_match : ∀ {e₁ e₂ : E(G)} {z : α}, e₁ ∈ M → e₂ ∈ M → G.Inc e₁.1 z → G.Inc e₂.1 z →
      e₁ = e₂ := fun {e₁ e₂ z} he₁ he₂ hz₁ hz₂ ↦ by
    by_contra hne
    exact ψ.ne_of_inc hne hz₁ hz₂ ((hM_col e₁ he₁).trans (hM_col e₂ he₂).symm)
  let pairEnds : E(G) → Finset α := fun e ↦
    let h := G.exists_isLink_of_mem_edgeSet e.2
    {h.choose, h.choose_spec.choose}
  have hpair_card : ∀ e : E(G), (pairEnds e).card = 2 := fun e ↦
    Finset.card_pair (G.exists_isLink_of_mem_edgeSet e.2).choose_spec.choose_spec.ne
  have hpair_mem : ∀ (e : E(G)) (z : α), z ∈ pairEnds e ↔ G.Inc e.1 z := fun e z ↦ by
    dsimp only [pairEnds]
    have hl := (G.exists_isLink_of_mem_edgeSet e.2).choose_spec.choose_spec
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun hz ↦ hz.elim (fun h ↦ h ▸ hl.inc_left) (fun h ↦ h ▸ hl.inc_right),
      fun hz ↦ hz.eq_or_eq_of_isLink hl⟩
  let VM : Finset α := M.biUnion pairEnds
  have hVM_mem : ∀ z : α, z ∈ VM ↔ ∃ e ∈ M, G.Inc e.1 z := fun z ↦ by
    simp only [VM, Finset.mem_biUnion, hpair_mem]
  have hVM_card : VM.card = 2 * n := by
    rw [Finset.card_biUnion]
    · simp [hpair_card, hM_card, mul_comm]
    · intro e₁ he₁ e₂ he₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro z hz₁ hz₂
      exact hne (hM_match he₁ he₂ ((hpair_mem e₁ z).mp hz₁) ((hpair_mem e₂ z).mp hz₂))
  have hex_w : ∀ a : H.edgeSet,
      ∃ h : E(F), IsConflictWitness G F a.1.out.1.1.1 a.1.out.2.1.1 h := fun a ↦ by
    have hadj : H.Adj a.1.out.1 a.1.out.2 := by
      rw [← SimpleGraph.mem_edgeSet, Sym2.mk_fst_out_snd_out]; exact a.2
    exact (conflictGraph_adj_iff_exists_witness.mp (monoConflictGraph_adj.mp hadj)).2
  let w : H.edgeSet → E(F) := fun a ↦ (hex_w a).choose
  have hw_spec : ∀ a : H.edgeSet, IsConflictWitness G F a.1.out.1.1.1 a.1.out.2.1.1 (w a) :=
    fun a ↦ (hex_w a).choose_spec
  have hw_inj : Function.Injective w := chosenWitness_inj ψ i S w hw_spec
  have hw_ends_in_VM : ∀ (a : H.edgeSet) {x y : α}, F.IsLink (w a).1 x y → x ∈ VM ∧ y ∈ VM := by
    intro a x y hxy
    obtain ⟨x', y', hx'y', ⟨hx'1, _⟩, ⟨hy'2, _⟩⟩ := (isConflictWitness_iff).mp (hw_spec a)
    have ha1M : a.1.out.1.1.1 ∈ M := Finset.mem_image.mpr ⟨a.1.out.1.1, a.1.out.1.2, rfl⟩
    have ha2M : a.1.out.2.1.1 ∈ M := Finset.mem_image.mpr ⟨a.1.out.2.1, a.1.out.2.2, rfl⟩
    rcases hxy.eq_and_eq_or_eq_and_eq hx'y' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨(hVM_mem x).mpr ⟨_, ha1M, hx'1⟩, (hVM_mem y).mpr ⟨_, ha2M, hy'2⟩⟩
    · exact ⟨(hVM_mem x).mpr ⟨_, ha2M, hy'2⟩, (hVM_mem y).mpr ⟨_, ha1M, hx'1⟩⟩
  let hasP : Prop := ∃ C : F.ConnectedComponent, IsPathFourGraph C.1
  let P : Graph α β := if h : hasP then h.choose.1 else ⊥
  have hbot_inc : ∀ v : α, (⊥ : Graph α β).incidenceCount v = 0 := fun v ↦ by
    rw [Graph.incidenceCount_def]
    have h0 : (⊥ : Graph α β).incidenceSet v = ∅ := by ext e; simp
    rw [h0, Set.ncard_empty]
  have hP_le : P ≤ F := by
    by_cases hp : hasP
    · simp only [P, hp, ↓reduceDIte]; exact hp.choose.property.le
    · simp only [P, hp, ↓reduceDIte]; exact bot_le
  have hP_closed : P ≤c F := by
    by_cases hp : hasP
    · simp only [P, hp, ↓reduceDIte]; exact hp.choose.property.isClosedSubgraph
    · simp only [P, hp, ↓reduceDIte]; exact Graph.bot_isClosedSubgraph F
  have hP_sim : P.Simple := hF.simple.anti hP_le
  have hP_for : P.IsForest := hF.isForest.anti hP_le
  have hP_int_le : {v : α | 2 ≤ P.incidenceCount v}.ncard ≤ 2 := by
    by_cases hp : hasP
    · simp only [P, hp, ↓reduceDIte]
      exact hp.choose_spec.ncard_internal_vertices_le_two
    · have hemp : {v : α | 2 ≤ P.incidenceCount v} = ∅ := by ext v; simp [P, hp, hbot_inc]
      rw [hemp, Set.ncard_empty]; exact Nat.zero_le _
  have hP_leaf_inj : ∀ {v : α} {h₁ h₂ : E(F)},
      v ∈ V(P) → v ∉ {x : α | 2 ≤ P.incidenceCount x} → F.Inc h₁.1 v → F.Inc h₂.1 v →
      h₁ = h₂ := by
    intro v h₁ h₂ hvP hvnot h₁v h₂v
    by_cases hp : hasP
    · have hP4 : IsPathFourGraph P := by simpa [P, hp] using hp.choose_spec
      have h1 : P.incidenceCount v = 1 := by
        have h12 := hP4.incidenceCount_eq_one_or_two hvP
        have hlt : ¬ 2 ≤ P.incidenceCount v := hvnot
        omega
      have hp₁ : h₁.1 ∈ P.incidenceSet v := (hP_closed.inc_congr hvP).mpr h₁v
      have hp₂ : h₂.1 ∈ P.incidenceSet v := (hP_closed.inc_congr hvP).mpr h₂v
      have hfin : (P.incidenceSet v).Finite :=
        Set.finite_of_ncard_pos (by rw [← P.incidenceCount_def]; omega)
      have hle1 : (P.incidenceSet v).ncard ≤ 1 := by rw [← P.incidenceCount_def]; omega
      exact Subtype.ext ((Set.ncard_le_one_iff hfin).mp hle1 hp₁ hp₂)
    · simp only [P, hp, ↓reduceDIte, Graph.vertexSet_bot, Set.mem_empty_iff_false] at hvP
  have hstar_of_notMemP : ∀ h : E(F), h.1 ∉ E(P) →
      IsLargeStarGraph (compOfEdgeF F h).1 := by
    intro h hhP
    rcases hF.component_isLargeStar_or_isPathFour (compOfEdgeF F h) with hS | hP4
    · exact hS
    · exfalso
      have hp : hasP := ⟨compOfEdgeF F h, hP4⟩
      have heq : compOfEdgeF F h = hp.choose :=
        hF.unique_pathFour_component hP4 hp.choose_spec
      apply hhP
      simp only [P, hp, ↓reduceDIte, ← heq]
      exact mem_edgeSet_compOfEdgeF h
  let EP : Finset H.edgeSet := Finset.univ.filter fun a ↦ (w a).1 ∈ E(P)
  let Estar : Finset H.edgeSet := Finset.univ \ EP
  let p : ℕ := EP.card
  let m : ℕ := Estar.card
  have hE_split : p + m = H.edgeFinset.card := by
    have htot : EP.card + Estar.card = (Finset.univ : Finset H.edgeSet).card := by
      rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    have hcardE : Fintype.card H.edgeSet = H.edgeFinset.card := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
        ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    rw [Finset.card_univ, hcardE] at htot
    exact htot
  let U : Finset α := VM.filter (· ∈ V(P))
  let t : ℕ := U.card
  have hp_zero : t = 0 → p = 0 := by
    intro ht0
    have hUemp : U = ∅ := Finset.card_eq_zero.mp ht0
    have hEPemp : EP = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha
      have haP : (w a).1 ∈ E(P) := (Finset.mem_filter.mp ha).2
      obtain ⟨x, y, hxy⟩ := P.exists_isLink_of_mem_edgeSet haP
      have hxVM := (hw_ends_in_VM a (hxy.mono hP_le)).1
      have hxU : x ∈ U := Finset.mem_filter.mpr ⟨hxVM, hxy.left_mem⟩
      rw [hUemp] at hxU
      exact Finset.notMem_empty _ hxU
    simp [p, hEPemp]
  have hp_le : 1 ≤ t → p ≤ t - 1 := by
    intro _
    let UP : Finset V(P) := Finset.map (α := ↥U) (β := V(P))
      ⟨fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩,
        fun _ _ h ↦ Subtype.ext (congrArg (fun z : V(P) ↦ z.1) h)⟩ U.attach
    have hUP_card : UP.card = t := by simp [UP, t]
    let GP := P.toSimpleGraph
    have hGP_acyc : GP.IsAcyclic := by
      rw [← Graph.isForest_ofSimpleGraph_iff]
      exact (P.ofSimpleGraphToSimpleGraphIso.isForest_iff).mp hP_for
    have hdeg1 := hGP_acyc.isSubgraphDegenerate_one
    have hGPU_le := hdeg1.card_edgeFinset_induce_le_mul_sub_one UP
    rw [one_mul, hUP_card] at hGPU_le
    let GPU := GP.induce (UP : Set V(P))
    have hex_edge : ∀ a : EP, ∃ e : GPU.edgeSet, ∃ (x y : V(P)) (hx : x ∈ (UP : Set V(P)))
        (hy : y ∈ (UP : Set V(P))), P.IsLink (w a.1).1 x.1 y.1 ∧
        e.1 = s(⟨x, hx⟩, ⟨y, hy⟩) := by
      intro a
      have haP : (w a.1).1 ∈ E(P) := (Finset.mem_filter.mp a.2).2
      obtain ⟨x, y, hxy⟩ := P.exists_isLink_of_mem_edgeSet haP
      obtain ⟨hxVM, hyVM⟩ := hw_ends_in_VM a.1 (hxy.mono hP_le)
      have hxU : x ∈ U := Finset.mem_filter.mpr ⟨hxVM, hxy.left_mem⟩
      have hyU : y ∈ U := Finset.mem_filter.mpr ⟨hyVM, hxy.right_mem⟩
      let xP : V(P) := ⟨x, hxy.left_mem⟩
      let yP : V(P) := ⟨y, hxy.right_mem⟩
      have hxUP : xP ∈ (UP : Set V(P)) := by
        simp only [UP, Finset.coe_map, Set.mem_image,
          Finset.mem_coe, Finset.mem_attach, true_and, Subtype.exists]
        exact ⟨x, hxU, rfl⟩
      have hyUP : yP ∈ (UP : Set V(P)) := by
        simp only [UP, Finset.coe_map, Set.mem_image,
          Finset.mem_coe, Finset.mem_attach, true_and, Subtype.exists]
        exact ⟨y, hyU, rfl⟩
      have hadj : GPU.Adj ⟨xP, hxUP⟩ ⟨yP, hyUP⟩ :=
        (P.toSimpleGraph_adj_iff xP yP).mpr ⟨_, hxy⟩
      exact ⟨⟨s(⟨xP, hxUP⟩, ⟨yP, hyUP⟩), hadj⟩, xP, yP, hxUP, hyUP, hxy, rfl⟩
    let f : EP → GPU.edgeSet := fun a ↦ (hex_edge a).choose
    have hf_inj : Function.Injective f := by
      intro a₁ a₂ heq
      obtain ⟨x₁, y₁, hx₁, hy₁, hl₁, he₁⟩ := (hex_edge a₁).choose_spec
      obtain ⟨x₂, y₂, hx₂, hy₂, hl₂, he₂⟩ := (hex_edge a₂).choose_spec
      have hsym := he₁.symm.trans ((congrArg Subtype.val heq).trans he₂)
      have hsym' := Sym2.eq_iff.mp hsym
      have hlink2 : P.IsLink (w a₂.1).1 x₁.1 y₁.1 := by
        rcases hsym' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hx : x₁.1 = x₂.1 := congrArg (fun z : UP ↦ z.1.1) h1
          have hy : y₁.1 = y₂.1 := congrArg (fun z : UP ↦ z.1.1) h2
          rwa [hx, hy]
        · have hx : x₁.1 = y₂.1 := congrArg (fun z : UP ↦ z.1.1) h1
          have hy : y₁.1 = x₂.1 := congrArg (fun z : UP ↦ z.1.1) h2
          rw [hx, hy]; exact hl₂.symm
      have hw_eq : w a₁.1 = w a₂.1 := Subtype.ext (hP_sim.eq_of_isLink hl₁ hlink2)
      exact Subtype.ext (hw_inj hw_eq)
    have hEP_le : p ≤ GPU.edgeFinset.card := by
      calc p = Fintype.card EP := (Fintype.card_coe EP).symm
        _ ≤ Fintype.card GPU.edgeSet := Fintype.card_le_of_injective f hf_inj
        _ = GPU.edgeFinset.card := by
          rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
            ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    exact hEP_le.trans hGPU_le
  let compCenter : F.ConnectedComponent → α := fun C ↦
    if h : IsLargeStarGraph C.1 then h.exists_unique_center.choose else x₀_α
  have hcompCenter_spec : ∀ {C : F.ConnectedComponent} (h : IsLargeStarGraph C.1),
      compCenter C ∈ V(C.1) ∧ (∀ ⦃e : β⦄, e ∈ E(C.1) → C.1.Inc e (compCenter C)) ∧
      (∀ {v : α} {e₁ e₂ : β}, v ∈ V(C.1) → v ≠ compCenter C → C.1.Inc e₁ v → C.1.Inc e₂ v →
        e₁ = e₂) := by
    intro C h
    have hc : compCenter C = h.exists_unique_center.choose := by
      dsimp only [compCenter]; split_ifs; rfl
    rw [hc]
    obtain ⟨hcV, _, _, hleaves, hc_inc⟩ := h.exists_unique_center.choose_spec
    refine ⟨hcV, hc_inc, fun {v e₁ e₂} hv hvne h₁ h₂ ↦ ?_⟩
    have hl := (hleaves v ⟨hv, Set.mem_singleton_iff.not.mpr hvne⟩).2
    exact h.simple.eq_of_isLink (hl h₁) (hl h₂)
  let starComps : Finset F.ConnectedComponent := Estar.image (fun a ↦ compOfEdgeF F (w a))
  let s : ℕ := starComps.card
  have hstarComps_star : ∀ C ∈ starComps, IsLargeStarGraph C.1 := fun C hC ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hC
    exact hstar_of_notMemP (w a) (fun hmem ↦ (Finset.mem_sdiff.mp ha).2
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩))
  let CenterFinset : Finset α := starComps.image compCenter
  have hCenter_card : CenterFinset.card = s := by
    refine Finset.card_image_of_injOn fun C₁ hC₁ C₂ hC₂ heq ↦ ?_
    exact Graph.ConnectedComponent.eq_of_mem_of_mem
      (hcompCenter_spec (hstarComps_star C₁ hC₁)).1
      (heq ▸ (hcompCenter_spec (hstarComps_star C₂ hC₂)).1)
  have hCenter_sub_VM : CenterFinset ⊆ VM := by
    intro z hz
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hC
    have hS := hstarComps_star _ hC
    have hinc := (hcompCenter_spec hS).2.1 (mem_edgeSet_compOfEdgeF (w a))
    obtain ⟨y, hy⟩ := hinc
    exact (hw_ends_in_VM a (hy.mono (compOfEdgeF F (w a)).property.le)).1
  have hex_leaf : ∀ a : H.edgeSet, a ∈ Estar →
      ∃ ℓ : α, (compOfEdgeF F (w a)).1.IsLink (w a).1
        (compCenter (compOfEdgeF F (w a))) ℓ ∧ ℓ ≠ compCenter (compOfEdgeF F (w a)) := by
    intro a ha
    have hC : compOfEdgeF F (w a) ∈ starComps := Finset.mem_image_of_mem _ ha
    have hS := hstarComps_star _ hC
    obtain ⟨ℓ, hℓ⟩ := (hcompCenter_spec hS).2.1 (mem_edgeSet_compOfEdgeF (w a))
    have : (compOfEdgeF F (w a)).1.Loopless := hS.loopless
    exact ⟨ℓ, hℓ, hℓ.ne.symm⟩
  let leafOf : H.edgeSet → α := fun a ↦
    if ha : a ∈ Estar then (hex_leaf a ha).choose else x₀_α
  let LeafFinset : Finset α := Estar.image leafOf
  have hLeaf_card : LeafFinset.card = m := by
    refine Finset.card_image_of_injOn fun a₁ ha₁ a₂ ha₂ heq ↦ ?_
    obtain ⟨hl₁, _⟩ := (hex_leaf a₁ ha₁).choose_spec
    obtain ⟨hl₂, _⟩ := (hex_leaf a₂ ha₂).choose_spec
    have heq' : (hex_leaf a₁ ha₁).choose = (hex_leaf a₂ ha₂).choose := by
      dsimp only [leafOf] at heq
      split_ifs at heq with h1 h2
      · exact heq
      · exact absurd (Finset.mem_coe.mp ha₂) h2
      · exact absurd (Finset.mem_coe.mp ha₁) h1
      · exact absurd (Finset.mem_coe.mp ha₁) h1
    have hCeq : compOfEdgeF F (w a₁) = compOfEdgeF F (w a₂) :=
      Graph.ConnectedComponent.eq_of_mem_of_mem hl₁.right_mem (heq' ▸ hl₂.right_mem)
    have hS := hstarComps_star _ (Finset.mem_image_of_mem _ ha₁)
    have hl₂' : (compOfEdgeF F (w a₁)).1.IsLink (w a₂).1
        (compCenter (compOfEdgeF F (w a₁))) (hex_leaf a₁ ha₁).choose := by
      rw [heq', hCeq]; exact hl₂
    exact hw_inj (Subtype.ext (hS.simple.eq_of_isLink hl₁ hl₂'))
  have hLeaf_sub_VM : LeafFinset ⊆ VM := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hl, _⟩ := (hex_leaf a ha).choose_spec
    simpa [leafOf, ha] using
      (hw_ends_in_VM a (hl.mono (compOfEdgeF F (w a)).property.le)).2
  have hU_disj_Center : Disjoint U CenterFinset := Finset.disjoint_left.mpr fun z hzU hzC ↦ by
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hzC
    have hS := hstarComps_star C hC
    by_cases hp : hasP
    · have hzP : compCenter C ∈ V(hp.choose.1) := by
        simpa [P, hp] using (Finset.mem_filter.mp hzU).2
      have hCeq : C = hp.choose :=
        Graph.ConnectedComponent.eq_of_mem_of_mem (hcompCenter_spec hS).1 hzP
      exact hS.not_isPathFourGraph (hCeq ▸ hp.choose_spec)
    · have hzP := (Finset.mem_filter.mp hzU).2
      simp only [P, hp, ↓reduceDIte, Graph.vertexSet_bot, Set.mem_empty_iff_false] at hzP
  have hU_disj_Leaf : Disjoint U LeafFinset := Finset.disjoint_left.mpr fun z hzU hzL ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hzL
    obtain ⟨hl, _⟩ := (hex_leaf a ha).choose_spec
    have hS := hstarComps_star _ (Finset.mem_image_of_mem _ ha)
    have hzL' : leafOf a ∈ V((compOfEdgeF F (w a)).1) := by
      simpa [leafOf, ha] using hl.right_mem
    by_cases hp : hasP
    · have hzP : leafOf a ∈ V(hp.choose.1) := by
        simpa [P, hp] using (Finset.mem_filter.mp hzU).2
      have hCeq : compOfEdgeF F (w a) = hp.choose :=
        Graph.ConnectedComponent.eq_of_mem_of_mem hzL' hzP
      exact hS.not_isPathFourGraph (hCeq ▸ hp.choose_spec)
    · have hzP := (Finset.mem_filter.mp hzU).2
      simp only [P, hp, ↓reduceDIte, Graph.vertexSet_bot, Set.mem_empty_iff_false] at hzP
  have hCenter_disj_Leaf : Disjoint CenterFinset LeafFinset :=
    Finset.disjoint_left.mpr fun z hzC hzL ↦ by
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hzC
      obtain ⟨a, ha, hza⟩ := Finset.mem_image.mp hzL
      obtain ⟨hl, hne⟩ := (hex_leaf a ha).choose_spec
      have hza' : (hex_leaf a ha).choose = compCenter C := by
        simpa [leafOf, ha] using hza
      have hS := hstarComps_star C hC
      have hCeq : C = compOfEdgeF F (w a) :=
        Graph.ConnectedComponent.eq_of_mem_of_mem (hcompCenter_spec hS).1 (hza' ▸ hl.right_mem)
      exact hne (hza'.trans (congrArg compCenter hCeq))
  have htsm : t + s + m ≤ 2 * n := by
    have hcard_union : (U ∪ (CenterFinset ∪ LeafFinset)).card = t + s + m := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr
            ⟨hU_disj_Center, hU_disj_Leaf⟩),
        Finset.card_union_of_disjoint hCenter_disj_Leaf, hCenter_card, hLeaf_card]
      omega
    have hsub : U ∪ (CenterFinset ∪ LeafFinset) ⊆ VM :=
      Finset.union_subset (Finset.filter_subset _ _)
        (Finset.union_subset hCenter_sub_VM hLeaf_sub_VM)
    calc t + s + m = (U ∪ (CenterFinset ∪ LeafFinset)).card := hcard_union.symm
      _ ≤ VM.card := Finset.card_le_card hsub
      _ = 2 * n := hVM_card
  let IP : Finset α := VM.filter fun v ↦ v ∈ V(P) ∧ 2 ≤ P.incidenceCount v
  have hIP_zero : t = 0 → IP.card = 0 := fun ht0 ↦ by
    have hsub : IP ⊆ U := fun v hv ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2.1⟩
    have := Finset.card_le_card hsub
    change t = 0 at ht0
    omega
  have hIP_le_two : IP.card ≤ 2 := by
    have hsub : (IP : Set α) ⊆ {v : α | 2 ≤ P.incidenceCount v} := fun v hv ↦
      (Finset.mem_filter.mp hv).2.2
    have hfin : {v : α | 2 ≤ P.incidenceCount v}.Finite := by
      by_cases hp : hasP
      · simpa [P, hp] using hp.choose_spec.finite_internal_vertices
      · have hemp : {v : α | 2 ≤ P.incidenceCount v} = ∅ := by ext v; simp [P, hp, hbot_inc]
        rw [hemp]; exact Set.finite_empty
    calc IP.card = (IP : Set α).ncard := (Set.ncard_coe_finset IP).symm
      _ ≤ {v : α | 2 ≤ P.incidenceCount v}.ncard := Set.ncard_le_ncard hsub hfin
      _ ≤ 2 := hP_int_le
  have hM_hits : ∀ e ∈ M, ∃ z ∈ CenterFinset ∪ IP, G.Inc e.1 z := by
    intro e heM
    obtain ⟨v, hvS, rfl⟩ := Finset.mem_image.mp heM
    let vs : (S : Set {e : E(G) // ψ e = i}) := ⟨v, hvS⟩
    have hv3 : 3 ≤ (H.neighborFinset vs).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg3 vs
    obtain ⟨x₀, y₀, hxy₀⟩ := G.exists_isLink_of_mem_edgeSet v.1.2
    have hex_z : ∀ (u : (S : Set {e : E(G) // ψ e = i})) (hu : u ∈ H.neighborFinset vs),
        ∃ z : α, G.Inc v.1.1 z ∧ F.Inc (w ⟨s(vs, u),
          (SimpleGraph.mem_neighborFinset H vs u).mp hu⟩).1 z := by
      intro u hu
      have hadj : H.Adj vs u := (SimpleGraph.mem_neighborFinset H vs u).mp hu
      let a : H.edgeSet := ⟨s(vs, u), hadj⟩
      obtain ⟨x, y, hxy, ⟨hx1, _⟩, ⟨hy2, _⟩⟩ := (isConflictWitness_iff).mp (hw_spec a)
      have hmk : s(a.1.out.1, a.1.out.2) = s(vs, u) := Sym2.mk_fst_out_snd_out a.1
      rcases Sym2.eq_iff.mp hmk with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact ⟨x, (by change G.Inc vs.1.1 x; rw [← h1]; exact hx1), hxy.inc_left⟩
      · exact ⟨y, (by change G.Inc vs.1.1 y; rw [← h2]; exact hy2), hxy.inc_right⟩
    let fx := (H.neighborFinset vs).filter fun u ↦
      ∃ (hu : u ∈ H.neighborFinset vs),
        F.Inc (w ⟨s(vs, u), (SimpleGraph.mem_neighborFinset H vs u).mp hu⟩).1 x₀
    let fy := (H.neighborFinset vs).filter fun u ↦
      ∃ (hu : u ∈ H.neighborFinset vs),
        F.Inc (w ⟨s(vs, u), (SimpleGraph.mem_neighborFinset H vs u).mp hu⟩).1 y₀
    have hsplit : H.neighborFinset vs ⊆ fx ∪ fy := by
      intro u hu
      obtain ⟨z, hzv, hzw⟩ := hex_z u hu
      rcases hzv.eq_or_eq_of_isLink hxy₀ with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, hu, hzw⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, hu, hzw⟩)
    have h2_or : ∃ z : α, G.Inc v.1.1 z ∧
        2 ≤ ((H.neighborFinset vs).filter fun u ↦ ∃ (hu : u ∈ H.neighborFinset vs),
          F.Inc (w ⟨s(vs, u), (SimpleGraph.mem_neighborFinset H vs u).mp hu⟩).1 z).card := by
      have hc := (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
      by_cases hx : 2 ≤ fx.card
      · exact ⟨x₀, hxy₀.inc_left, hx⟩
      · exact ⟨y₀, hxy₀.inc_right, by exact (show 2 ≤ fy.card by omega)⟩
    obtain ⟨z, hzv, hz_card⟩ := h2_or
    obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ :=
      Finset.one_lt_card.mp (Nat.lt_of_lt_of_le Nat.one_lt_two hz_card)
    have hu₁_nbr : u₁ ∈ H.neighborFinset vs := (Finset.mem_filter.mp hu₁).1
    have hu₂_nbr : u₂ ∈ H.neighborFinset vs := (Finset.mem_filter.mp hu₂).1
    have hinc₁ : F.Inc (w ⟨s(vs, u₁),
        (SimpleGraph.mem_neighborFinset H vs u₁).mp hu₁_nbr⟩).1 z :=
      (Finset.mem_filter.mp hu₁).2.choose_spec
    have hinc₂ : F.Inc (w ⟨s(vs, u₂),
        (SimpleGraph.mem_neighborFinset H vs u₂).mp hu₂_nbr⟩).1 z :=
      (Finset.mem_filter.mp hu₂).2.choose_spec
    let a₁ : H.edgeSet := ⟨s(vs, u₁), (SimpleGraph.mem_neighborFinset H vs u₁).mp hu₁_nbr⟩
    let a₂ : H.edgeSet := ⟨s(vs, u₂), (SimpleGraph.mem_neighborFinset H vs u₂).mp hu₂_nbr⟩
    have ha12 : a₁ ≠ a₂ := fun heq ↦ by
      have hsym := Sym2.eq_iff.mp (congrArg Subtype.val heq)
      rcases hsym with ⟨_, h⟩ | ⟨_, h⟩
      · exact hu12 h
      · exact (H.ne_of_adj ((SimpleGraph.mem_neighborFinset H vs u₁).mp hu₁_nbr)) h.symm
    have hw12 : w a₁ ≠ w a₂ := fun heq ↦ ha12 (hw_inj heq)
    have hzVM : z ∈ VM := (hVM_mem z).mpr ⟨v.1, Finset.mem_image.mpr ⟨v, hvS, rfl⟩, hzv⟩
    by_cases hw1P : (w a₁).1 ∈ E(P)
    · have hzP : z ∈ V(P) := mem_vertexSet_of_inc_of_mem_edgeSet hP_le hw1P hinc₁
      have hz_int : 2 ≤ P.incidenceCount z := by
        by_contra hnot
        exact hw12 (hP_leaf_inj hzP hnot hinc₁ hinc₂)
      exact ⟨z, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzVM, hzP, hz_int⟩), hzv⟩
    · have ha1Star : a₁ ∈ Estar := Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _, fun hf ↦ hw1P (Finset.mem_filter.mp hf).2⟩
      let C₁ := compOfEdgeF F (w a₁)
      have hC₁ : C₁ ∈ starComps := Finset.mem_image_of_mem _ ha1Star
      have hS₁ := hstarComps_star C₁ hC₁
      have hzC : z ∈ V(C₁.1) :=
        mem_vertexSet_of_inc_of_mem_edgeSet C₁.property.le (mem_edgeSet_compOfEdgeF _) hinc₁
      have hCinc₁ : C₁.1.Inc (w a₁).1 z := (C₁.property.isClosedSubgraph.inc_congr hzC).mpr hinc₁
      have hCinc₂ : C₁.1.Inc (w a₂).1 z := (C₁.property.isClosedSubgraph.inc_congr hzC).mpr hinc₂
      have hzc : z = compCenter C₁ := by
        by_contra hzne
        exact hw12 (Subtype.ext ((hcompCenter_spec hS₁).2.2 hzC hzne hCinc₁ hCinc₂))
      exact ⟨z, Finset.mem_union_left _ (hzc ▸ Finset.mem_image_of_mem _ hC₁), hzv⟩
  let hit : M → (CenterFinset ∪ IP : Finset α) := fun e ↦
    ⟨(hM_hits e.1 e.2).choose, (hM_hits e.1 e.2).choose_spec.1⟩
  have hhit_inj : Function.Injective hit := fun e₁ e₂ heq ↦ by
    have heq' : (hM_hits e₁.1 e₁.2).choose = (hM_hits e₂.1 e₂.2).choose :=
      congrArg Subtype.val heq
    refine Subtype.ext (hM_match e₁.2 e₂.2 (hM_hits e₁.1 e₁.2).choose_spec.2 ?_)
    rw [heq']
    exact (hM_hits e₂.1 e₂.2).choose_spec.2
  have hn_le_hit : n ≤ s + IP.card := by
    calc n = M.card := hM_card.symm
      _ = Fintype.card M := (Fintype.card_coe M).symm
      _ ≤ Fintype.card (CenterFinset ∪ IP : Finset α) := Fintype.card_le_of_injective hit hhit_inj
      _ = (CenterFinset ∪ IP).card := Fintype.card_coe _
      _ ≤ CenterFinset.card + IP.card := Finset.card_union_le _ _
      _ = s + IP.card := by rw [hCenter_card]
  by_cases ht0 : t = 0
  · have hp0 := hp_zero ht0
    have hIP0 := hIP_zero ht0
    omega
  · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
    have hple := hp_le ht1
    omega

/-- **Lemma `a-lem-degenerate`** (`3`-colorability): every monochromatic conflict graph
`monoConflictGraph G F ψ i` of an almost-star forest `F ≤ G` in a finite-edge loopless multigraph
`G` is `3`-colorable. -/
theorem monoConflictGraph_colorable_three {α β : Type*} {G F : Graph α β} [G.Loopless]
    [Finite E(G)] (hF : IsAlmostStarForest G F) {C : Type*} (ψ : G.EdgeColoring C) (i : C) :
    (monoConflictGraph G F ψ i).Colorable 3 :=
  (monoConflictGraph_isSubgraphDegenerate_two hF ψ i).colorable_of_finite

end DegeneracyLemma

/-! ### 3. General Linear Bound `rn(G) ≤ 3χ'(G)` (`\label{a-main-general}`) -/

section MainGeneral

private lemma exists_component_isRichNeighbor_refinement {α β C : Type*} {G : Graph α β}
    [G.Loopless] [Finite V(G)] [Finite E(G)] (hG : G.Connected) (ψ : G.EdgeColoring C) :
    ∃ φ : G.EdgeColoring (C × Fin 3),
      G.IsRichNeighborEdgeColoring φ ∧ ∀ e : E(G), (φ e).1 = ψ e := by
  classical
  by_cases hle2 : V(G).ncard ≤ 2
  · let φ : G.EdgeColoring (C × Fin 3) :=
      Graph.EdgeColoring.mk (fun e ↦ (ψ e, (0 : Fin 3))) fun e f x hne he hf hcol ↦
        ψ.ne_of_inc hne he hf (congrArg Prod.fst hcol)
    have hφ : ∀ e : E(G), φ e = (ψ e, (0 : Fin 3)) :=
      fun e ↦ congrFun (Graph.EdgeColoring.coe_mk _ _) e
    refine ⟨φ, ?_, fun e ↦ by rw [hφ]⟩
    rw [Graph.isRichNeighborEdgeColoring_iff]
    intro e ⟨f, hf⟩
    refine ⟨f, hf, Graph.isRichEdge_iff.mpr fun e₁ he₁ e₂ he₂ hcol ↦ ?_⟩
    by_contra hne
    rw [hφ, hφ] at hcol
    have hpsi : ψ e₁ = ψ e₂ := congrArg Prod.fst hcol
    obtain ⟨u₁, v₁, huv₁⟩ := G.exists_isLink_of_mem_edgeSet e₁.2
    obtain ⟨u₂, v₂, huv₂⟩ := G.exists_isLink_of_mem_edgeSet e₂.2
    have hpair : ({u₁, v₁} : Set α) = V(G) := Set.eq_of_subset_of_ncard_le
      (fun z hz ↦ by rcases hz with rfl | rfl <;> [exact huv₁.left_mem; exact huv₁.right_mem])
      (by rw [Set.ncard_pair huv₁.ne]; exact hle2) (Set.toFinite V(G))
    have hu₂_mem : u₂ ∈ ({u₁, v₁} : Set α) := hpair ▸ huv₂.left_mem
    have hinc1 : G.Inc e₁.1 u₂ := by
      rcases hu₂_mem with rfl | rfl <;> [exact huv₁.inc_left; exact huv₁.inc_right]
    exact ψ.ne_of_inc hne hinc1 huv₂.inc_left hpsi
  · have h3 : 3 ≤ V(G).ncard := by omega
    obtain ⟨F, hASF, _, hdom⟩ := exists_almostStarForest_totalEdgeDominating hG h3
    have hcol3 : ∀ i : C, Nonempty ((monoConflictGraph G F ψ i).Coloring (Fin 3)) :=
      fun i ↦ monoConflictGraph_colorable_three hASF ψ i
    let σ : ∀ i : C, (monoConflictGraph G F ψ i).Coloring (Fin 3) :=
      fun i ↦ Classical.choice (hcol3 i)
    let φ : G.EdgeColoring (C × Fin 3) :=
      Graph.EdgeColoring.mk (fun e ↦ (ψ e, σ (ψ e) ⟨e, rfl⟩)) fun e f x hne he hf hcol ↦
        ψ.ne_of_inc hne he hf (congrArg Prod.fst hcol)
    have hφ : ∀ e : E(G), φ e = (ψ e, σ (ψ e) ⟨e, rfl⟩) :=
      fun e ↦ congrFun (Graph.EdgeColoring.coe_mk _ _) e
    refine ⟨φ, ?_, fun e ↦ by rw [hφ]⟩
    refine hdom.isRichNeighbor_of_forall_rich fun h hhF ↦ ?_
    rw [Graph.isRichEdge_iff]
    intro e₁ he₁ e₂ he₂ hcol
    by_contra hne
    rw [hφ, hφ] at hcol
    have hpsi : ψ e₁ = ψ e₂ := congrArg Prod.fst hcol
    have hsnd : σ (ψ e₁) ⟨e₁, rfl⟩ = σ (ψ e₂) ⟨e₂, rfl⟩ := congrArg Prod.snd hcol
    have hcast : ∀ {c₁ c₂ : C} (hc : c₁ = c₂) (h1 : ψ e₂ = c₁) (h2 : ψ e₂ = c₂),
        σ c₁ ⟨e₂, h1⟩ = σ c₂ ⟨e₂, h2⟩ := by rintro c₁ _ rfl _ _; rfl
    have hsnd' : σ (ψ e₁) ⟨e₁, rfl⟩ = σ (ψ e₁) ⟨e₂, hpsi.symm⟩ :=
      hsnd.trans (hcast hpsi.symm rfl hpsi.symm)
    have hadjB : (monoConflictGraph G F ψ (ψ e₁)).Adj ⟨e₁, rfl⟩ ⟨e₂, hpsi.symm⟩ := by
      rw [monoConflictGraph_adj_iff_common_adj hdom.le ψ (ψ e₁)]
      exact ⟨fun h ↦ hne (congrArg Subtype.val h), ⟨h, hhF⟩, he₁.symm, he₂.symm⟩
    exact (σ (ψ e₁)).valid hadjB hsnd'

private noncomputable def compOfEdge {α β : Type*} (G : Graph α β) (e : E(G)) :
    G.ConnectedComponent :=
  let x := (G.exists_isLink_of_mem_edgeSet e.2).choose
  let hlink := (G.exists_isLink_of_mem_edgeSet e.2).choose_spec.choose_spec
  G.connectedComponentOf x hlink.left_mem

private lemma mem_edgeSet_compOfEdge {α β : Type*} {G : Graph α β} (e : E(G)) :
    e.1 ∈ E((compOfEdge G e).1) := by
  let hlink := (G.exists_isLink_of_mem_edgeSet e.2).choose_spec.choose_spec
  exact (compOfEdge G e).property.isClosedSubgraph.closed hlink.inc_left
    (Graph.mem_vertexSet_connectedComponentOf_self hlink.left_mem)

private lemma compOfEdge_eq_of_mem {α β : Type*} {G : Graph α β} {e : E(G)}
    {K : G.ConnectedComponent} (he : e.1 ∈ E(K.1)) : compOfEdge G e = K := by
  let x := (G.exists_isLink_of_mem_edgeSet e.2).choose
  let hlink := (G.exists_isLink_of_mem_edgeSet e.2).choose_spec.choose_spec
  obtain ⟨a, b, hab⟩ := K.1.exists_isLink_of_mem_edgeSet he
  have hxmem : x ∈ V(K.1) := by
    rcases hlink.left_eq_or_eq (hab.mono K.property.le) with rfl | rfl
    · exact hab.left_mem
    · exact hab.right_mem
  exact Graph.ConnectedComponent.eq_of_mem_of_mem
    (Graph.mem_vertexSet_connectedComponentOf_self hlink.left_mem) hxmem

private lemma compOfEdge_eq_of_lineGraph_adj {α β : Type*} {G : Graph α β} {e₁ e₂ : E(G)}
    (hadj : G.lineGraph.Adj e₁ e₂) : compOfEdge G e₁ = compOfEdge G e₂ := by
  obtain ⟨_, z, hz₁, hz₂⟩ := Graph.lineGraph_adj.mp hadj
  have hz₁K : z ∈ V((compOfEdge G e₁).1) :=
    mem_vertexSet_of_inc_of_mem_edgeSet (compOfEdge G e₁).property.le
      (mem_edgeSet_compOfEdge e₁) hz₁
  have hz₂K : z ∈ V((compOfEdge G e₂).1) :=
    mem_vertexSet_of_inc_of_mem_edgeSet (compOfEdge G e₂).property.le
      (mem_edgeSet_compOfEdge e₂) hz₂
  exact Graph.ConnectedComponent.eq_of_mem_of_mem hz₁K hz₂K

/-- **Theorem `a-main-general`** (product palette refinement): every proper `C`-edge-coloring `ψ` of
a finite loopless multigraph `G` refines to a rich-neighbor `(C × Fin 3)`-edge-coloring `φ`. -/
theorem exists_isRichNeighbor_refinement_prod {α β C : Type*} {G : Graph α β} [G.Loopless]
    [Finite V(G)] [Finite E(G)] (ψ : G.EdgeColoring C) :
    ∃ φ : G.EdgeColoring (C × Fin 3),
      G.IsRichNeighborEdgeColoring φ ∧ IsEdgeColoringRefinement φ ψ := by
  classical
  have hcomp_ex : ∀ K : G.ConnectedComponent, ∃ φK : K.1.EdgeColoring (C × Fin 3),
      K.1.IsRichNeighborEdgeColoring φK ∧
      ∀ e : E(K.1), (φK e).1 = (ψ.ofLE K.property.le) e := by
    intro K
    have : K.1.Loopless := ‹G.Loopless›.anti K.property.le
    have : Finite V(K.1) := Set.finite_coe_iff.mpr
      ((Set.finite_coe_iff.mp ‹Finite V(G)›).subset K.property.le.vertexSet_mono)
    have : Finite E(K.1) := Set.finite_coe_iff.mpr
      ((Set.finite_coe_iff.mp ‹Finite E(G)›).subset K.property.le.edgeSet_mono)
    exact exists_component_isRichNeighbor_refinement K.property.connected (ψ.ofLE K.property.le)
  let φK : ∀ K : G.ConnectedComponent, K.1.EdgeColoring (C × Fin 3) :=
    fun K ↦ (hcomp_ex K).choose
  have hφK_rich : ∀ K : G.ConnectedComponent, K.1.IsRichNeighborEdgeColoring (φK K) :=
    fun K ↦ (hcomp_ex K).choose_spec.1
  have hφK_fst : ∀ K : G.ConnectedComponent, ∀ e : E(K.1),
      (φK K e).1 = (ψ.ofLE K.property.le) e :=
    fun K ↦ (hcomp_ex K).choose_spec.2
  have hfst : ∀ e : E(G), (φK (compOfEdge G e) ⟨e.1, mem_edgeSet_compOfEdge e⟩).1 = ψ e := by
    intro e
    rw [hφK_fst, Graph.EdgeColoring.ofLE_apply]
  let φ : G.EdgeColoring (C × Fin 3) := Graph.EdgeColoring.mk
    (fun e ↦ φK (compOfEdge G e) ⟨e.1, mem_edgeSet_compOfEdge e⟩)
    (fun e f x hne he hf hcol ↦
      ψ.ne_of_inc hne he hf ((hfst e).symm.trans ((congrArg Prod.fst hcol).trans (hfst f))))
  have hφ_eq : ∀ {e : E(G)} {K : G.ConnectedComponent} (he : e.1 ∈ E(K.1)),
      φ e = φK K ⟨e.1, he⟩ := by
    intro e K he
    have hK : compOfEdge G e = K := compOfEdge_eq_of_mem he
    have aux : ∀ {K₁ K₂ : G.ConnectedComponent} (h : K₁ = K₂) (he₁ : e.1 ∈ E(K₁.1))
        (he₂ : e.1 ∈ E(K₂.1)), φK K₁ ⟨e.1, he₁⟩ = φK K₂ ⟨e.1, he₂⟩ := by
      rintro K₁ _ rfl _ _; rfl
    dsimp only [φ]
    rw [Graph.EdgeColoring.coe_mk]
    exact aux hK _ he
  refine ⟨φ, ?_, ?_⟩
  · rw [Graph.isRichNeighborEdgeColoring_iff]
    intro e ⟨f, hf⟩
    let K := compOfEdge G e
    have hfK : f.1 ∈ E(K.1) := by
      dsimp only [K]
      rw [compOfEdge_eq_of_lineGraph_adj hf]
      exact mem_edgeSet_compOfEdge f
    let eK : E(K.1) := ⟨e.1, mem_edgeSet_compOfEdge e⟩
    let fK : E(K.1) := ⟨f.1, hfK⟩
    have hadjK : K.1.lineGraph.Adj eK fK := by
      obtain ⟨hne, z, hez, hfz⟩ := Graph.lineGraph_adj.mp hf
      have hzK : z ∈ V(K.1) :=
        mem_vertexSet_of_inc_of_mem_edgeSet K.property.le (mem_edgeSet_compOfEdge e) hez
      exact Graph.lineGraph_adj.mpr
        ⟨fun h : eK = fK ↦ hne (Subtype.ext (congrArg (fun x : E(K.1) ↦ x.1) h)), z,
          (K.property.isClosedSubgraph.inc_congr hzK).mpr hez,
          (K.property.isClosedSubgraph.inc_congr hzK).mpr hfz⟩
    obtain ⟨gK, hadj_eg, hg_rich⟩ :=
      (Graph.isRichNeighborEdgeColoring_iff.mp (hφK_rich K)) eK ⟨fK, hadjK⟩
    let g : E(G) := ⟨gK.1, K.property.le.edgeSet_mono gK.2⟩
    have hadj_eg_G : G.lineGraph.Adj e g := by
      obtain ⟨hne, z, hez, hgz⟩ := Graph.lineGraph_adj.mp hadj_eg
      exact Graph.lineGraph_adj.mpr
        ⟨fun h : e = g ↦ hne (Subtype.ext (congrArg (fun x : E(G) ↦ x.1) h)), z,
          hez.mono K.property.le, hgz.mono K.property.le⟩
    refine ⟨g, hadj_eg_G, Graph.isRichEdge_iff.mpr fun h₁ hh₁ h₂ hh₂ hcol ↦ ?_⟩
    have hKg : compOfEdge G g = K := compOfEdge_eq_of_mem gK.2
    have hh₁K : h₁.1 ∈ E(K.1) := by
      rw [← hKg, compOfEdge_eq_of_lineGraph_adj hh₁]
      exact mem_edgeSet_compOfEdge h₁
    have hh₂K : h₂.1 ∈ E(K.1) := by
      rw [← hKg, compOfEdge_eq_of_lineGraph_adj hh₂]
      exact mem_edgeSet_compOfEdge h₂
    let h₁K : E(K.1) := ⟨h₁.1, hh₁K⟩
    let h₂K : E(K.1) := ⟨h₂.1, hh₂K⟩
    have hadj1 : K.1.lineGraph.Adj gK h₁K := by
      obtain ⟨hne, z, hgz, h1z⟩ := Graph.lineGraph_adj.mp hh₁
      have hzK : z ∈ V(K.1) := mem_vertexSet_of_inc_of_mem_edgeSet K.property.le gK.2 hgz
      exact Graph.lineGraph_adj.mpr
        ⟨fun h : gK = h₁K ↦ hne (Subtype.ext (congrArg (fun x : E(K.1) ↦ x.1) h)), z,
          (K.property.isClosedSubgraph.inc_congr hzK).mpr hgz,
          (K.property.isClosedSubgraph.inc_congr hzK).mpr h1z⟩
    have hadj2 : K.1.lineGraph.Adj gK h₂K := by
      obtain ⟨hne, z, hgz, h2z⟩ := Graph.lineGraph_adj.mp hh₂
      have hzK : z ∈ V(K.1) := mem_vertexSet_of_inc_of_mem_edgeSet K.property.le gK.2 hgz
      exact Graph.lineGraph_adj.mpr
        ⟨fun h : gK = h₂K ↦ hne (Subtype.ext (congrArg (fun x : E(K.1) ↦ x.1) h)), z,
          (K.property.isClosedSubgraph.inc_congr hzK).mpr hgz,
          (K.property.isClosedSubgraph.inc_congr hzK).mpr h2z⟩
    have hcolK : φK K h₁K = φK K h₂K := (hφ_eq hh₁K).symm.trans (hcol.trans (hφ_eq hh₂K))
    exact Subtype.ext (congrArg (fun x : E(K.1) ↦ x.1) (hg_rich.injOn hadj1 hadj2 hcolK))
  · rw [isEdgeColoringRefinement_iff]
    intro ⟨c, _⟩
    refine ⟨c, fun e he ↦ ?_⟩
    have hfe : (φ e).1 = ψ e := by
      dsimp only [φ]
      rw [Graph.EdgeColoring.coe_mk]
      exact hfst e
    exact hfe.symm.trans (congrArg Prod.fst he)

/-- **Theorem `a-main-general`** (`Fin (3 * k)` refinement): every proper `k`-edge-coloring `ψ` of
a finite loopless multigraph `G` refines to a rich-neighbor `(3 * k)`-edge-coloring `φ`. -/
theorem exists_isRichNeighbor_refinement {α β : Type*} {G : Graph α β} [G.Loopless]
    [Finite V(G)] [Finite E(G)] {k : ℕ} (ψ : G.EdgeColoring (Fin k)) :
    ∃ φ : G.EdgeColoring (Fin (3 * k)),
      G.IsRichNeighborEdgeColoring φ ∧ IsEdgeColoringRefinement φ ψ := by
  obtain ⟨φ₀, hrich, href⟩ := exists_isRichNeighbor_refinement_prod ψ
  let eEquiv : Fin k × Fin 3 ≃ Fin (3 * k) :=
    finProdFinEquiv.trans (Fin.castOrderIso (Nat.mul_comm k 3)).toEquiv
  let φ : G.EdgeColoring (Fin (3 * k)) :=
    G.lineGraph.recolorOfEmbedding eEquiv.toEmbedding φ₀
  refine ⟨φ, hrich.comp_of_injective eEquiv.injective, ?_⟩
  rw [isEdgeColoringRefinement_iff]
  intro c₁
  obtain ⟨c₂, hc₂⟩ := (isEdgeColoringRefinement_iff.mp href) (eEquiv.symm c₁)
  refine ⟨c₂, fun e he ↦ hc₂ ?_⟩
  change φ₀ e = eEquiv.symm c₁
  apply eEquiv.injective
  rw [eEquiv.apply_symm_apply]
  exact he

/-- **Theorem `a-main-general`** (chromatic index bound): every finite loopless multigraph `G`
satisfies `G.richNeighborChromaticIndex ≤ 3 * G.lineGraph.chromaticNumber`. -/
theorem richNeighborChromaticIndex_le_three_mul_chromaticNumber {α β : Type*} {G : Graph α β}
    [G.Loopless] [Finite V(G)] [Finite E(G)] :
    G.richNeighborChromaticIndex ≤ 3 * G.lineGraph.chromaticNumber := by
  have hne_top : G.lineGraph.chromaticNumber ≠ ⊤ := by
    have hcol : G.lineGraph.Colorable (Nat.card E(G)) :=
      ⟨SimpleGraph.Coloring.mk (Finite.equivFin E(G)) fun h ↦
        (Finite.equivFin E(G)).injective.ne h.ne⟩
    exact (hcol.chromaticNumber_le.trans_lt (ENat.natCast_lt_top _)).ne
  let k : ℕ := G.lineGraph.chromaticNumber.toNat
  have hk_eq : G.lineGraph.chromaticNumber = (k : ℕ∞) := (ENat.natCast_toNat hne_top).symm
  have hcol : G.lineGraph.Colorable k :=
    SimpleGraph.chromaticNumber_le_iff_colorable.mp hk_eq.le
  obtain ⟨ψ⟩ := hcol
  obtain ⟨φ, hrich, _⟩ := exists_isRichNeighbor_refinement ψ
  have hle : G.richNeighborChromaticIndex ≤ ((3 * k : ℕ) : ℕ∞) :=
    Graph.richNeighborChromaticIndex_le_of_exists ⟨φ, hrich⟩
  rw [hk_eq]
  simpa [Nat.cast_mul] using hle

/-- **Theorem `a-main-general`** (`SimpleGraph` refinement): every proper `k`-edge-coloring of a
finite simple graph refines to a rich-neighbor `(3 * k)`-edge-coloring. -/
theorem exists_isRichNeighbor_refinement_simple {V : Type*} [Finite V] {G : SimpleGraph V}
    {k : ℕ} {ψ : G.EdgeLabeling (Fin k)} (hψ : G.IsProperEdgeColoring ψ) :
    ∃ φ : G.EdgeLabeling (Fin (3 * k)), G.IsRichNeighborEdgeColoring φ ∧
      ∀ e₁ e₂ : G.edgeSet, φ e₁ = φ e₂ → ψ e₁ = ψ e₂ := by
  have : Finite V(Graph.ofSimpleGraph G) := by
    rw [Graph.vertexSet_ofSimpleGraph]; exact Set.finite_coe_iff.mpr Set.finite_univ
  have : Finite E(Graph.ofSimpleGraph G) := by
    rw [Graph.edgeSet_ofSimpleGraph]; exact Set.finite_coe_iff.mpr (Set.toFinite _)
  let ψ' := G.equivOfSimpleGraphEdgeColoring (Fin k) ⟨ψ, hψ⟩
  obtain ⟨φ', hrich', href'⟩ := exists_isRichNeighbor_refinement ψ'
  let φ := ((G.equivOfSimpleGraphEdgeColoring (Fin (3 * k))).symm φ').1
  refine ⟨φ, (SimpleGraph.isRichNeighborEdgeColoring_ofSimpleGraph_iff φ').mp hrich', ?_⟩
  intro e₁ e₂ heq
  let e₁' := (Graph.lineGraphOfSimpleGraphIso G).symm e₁
  let e₂' := (Graph.lineGraphOfSimpleGraphIso G).symm e₂
  have heq' : φ' e₁' = φ' e₂' := by
    simpa [φ, e₁', e₂', SimpleGraph.equivOfSimpleGraphEdgeColoring_symm_apply] using heq
  have hpsi' : ψ' e₁' = ψ' e₂' := href'.eq_of_eq heq'
  simpa [ψ', e₁', e₂', SimpleGraph.equivOfSimpleGraphEdgeColoring_apply] using hpsi'

/-- **Theorem `a-main-general`** (`SimpleGraph` chromatic index bound): every finite simple graph
`G` satisfies `G.richNeighborChromaticIndex ≤ 3 * G.lineGraph.chromaticNumber`. -/
theorem richNeighborChromaticIndex_le_three_mul_chromaticNumber_simple {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    G.richNeighborChromaticIndex ≤ 3 * G.lineGraph.chromaticNumber := by
  have : Finite V(Graph.ofSimpleGraph G) := by
    rw [Graph.vertexSet_ofSimpleGraph]; exact Set.finite_coe_iff.mpr Set.finite_univ
  have : Finite E(Graph.ofSimpleGraph G) := by
    rw [Graph.edgeSet_ofSimpleGraph]; exact Set.finite_coe_iff.mpr (Set.toFinite _)
  rw [← SimpleGraph.richNeighborChromaticIndex_ofSimpleGraph]
  calc (Graph.ofSimpleGraph G).richNeighborChromaticIndex
      ≤ 3 * (Graph.ofSimpleGraph G).lineGraph.chromaticNumber :=
        richNeighborChromaticIndex_le_three_mul_chromaticNumber
    _ = 3 * G.lineGraph.chromaticNumber := by
        rw [Graph.chromaticNumber_lineGraph_ofSimpleGraph]

end MainGeneral

/-! ### 4. Shannon, Vizing, Class-1, and König Corollaries -/

section Corollaries

/-- **Shannon corollary**: every finite loopless multigraph `G` with vertex incidence
counts at most `Δ` satisfies `G.richNeighborChromaticIndex ≤ 3 * (Δ + Δ / 2)`. -/
theorem richNeighborChromaticIndex_le_three_mul_shannon {α β : Type*} {G : Graph α β}
    [G.Loopless] [Finite V(G)] [Finite E(G)] {Δ : ℕ}
    (hΔ : ∀ x ∈ V(G), G.incidenceCount x ≤ Δ) :
    G.richNeighborChromaticIndex ≤ ((3 * (Δ + Δ / 2) : ℕ) : ℕ∞) := by
  have h1 := richNeighborChromaticIndex_le_three_mul_chromaticNumber (G := G)
  have h2 := G.chromaticNumber_lineGraph_le_shannon Δ hΔ
  calc G.richNeighborChromaticIndex
      ≤ 3 * G.lineGraph.chromaticNumber := h1
    _ ≤ 3 * ((Δ + Δ / 2 : ℕ) : ℕ∞) := mul_le_mul_right h2 3
    _ = ((3 * (Δ + Δ / 2) : ℕ) : ℕ∞) := by simp [Nat.cast_mul]

/-- Parameter-free Shannon corollary using `G.maxIncidenceCount`. -/
theorem richNeighborChromaticIndex_le_three_mul_shannon_maxIncidenceCount {α β : Type*}
    {G : Graph α β} [G.Loopless] [Finite V(G)] [Finite E(G)] :
    G.richNeighborChromaticIndex ≤
      ((3 * (G.maxIncidenceCount + G.maxIncidenceCount / 2) : ℕ) : ℕ∞) :=
  richNeighborChromaticIndex_le_three_mul_shannon fun x _ ↦ G.incidenceCount_le_maxIncidenceCount x

/-- **Multigraph Vizing corollary**: every finite loopless multigraph `G` with incidence counts at
most `Δ` and multiplicities at most `μ` satisfies `G.richNeighborChromaticIndex ≤ 3 * (Δ + μ)`. -/
theorem richNeighborChromaticIndex_le_three_mul_vizing {α β : Type*} {G : Graph α β}
    [G.Loopless] [Finite V(G)] [Finite E(G)] {Δ μ : ℕ}
    (hΔ : ∀ x ∈ V(G), G.incidenceCount x ≤ Δ)
    (hμ : ∀ x y : α, {e : β | G.IsLink e x y}.ncard ≤ μ) :
    G.richNeighborChromaticIndex ≤ ((3 * (Δ + μ) : ℕ) : ℕ∞) := by
  have h1 := richNeighborChromaticIndex_le_three_mul_chromaticNumber (G := G)
  have h2 := G.chromaticNumber_lineGraph_le_vizing hΔ hμ
  calc G.richNeighborChromaticIndex
      ≤ 3 * G.lineGraph.chromaticNumber := h1
    _ ≤ 3 * (Δ + μ : ℕ∞) := mul_le_mul_right h2 3
    _ = ((3 * (Δ + μ) : ℕ) : ℕ∞) := by simp [Nat.cast_mul]

/-- **Simple Vizing corollary on `Graph`**: every finite simple `Graph` with vertex
incidence counts at most `Δ` satisfies `G.richNeighborChromaticIndex ≤ 3 * (Δ + 1)`. -/
theorem richNeighborChromaticIndex_le_three_mul_vizing_simple {α β : Type*} {G : Graph α β}
    [G.Simple] [Finite V(G)] [Finite E(G)] {Δ : ℕ}
    (hΔ : ∀ x ∈ V(G), G.incidenceCount x ≤ Δ) :
    G.richNeighborChromaticIndex ≤ ((3 * (Δ + 1) : ℕ) : ℕ∞) := by
  have h1 := richNeighborChromaticIndex_le_three_mul_chromaticNumber (G := G)
  have h2 := G.chromaticNumber_lineGraph_le_vizing_simple hΔ
  calc G.richNeighborChromaticIndex
      ≤ 3 * G.lineGraph.chromaticNumber := h1
    _ ≤ 3 * (Δ + 1 : ℕ∞) := mul_le_mul_right h2 3
    _ = ((3 * (Δ + 1) : ℕ) : ℕ∞) := by simp [Nat.cast_mul]

/-- Parameter-free simple Vizing corollary on `Graph` using `G.maxIncidenceCount`. -/
theorem richNeighborChromaticIndex_le_three_mul_vizing_simple_maxIncidenceCount {α β : Type*}
    {G : Graph α β} [G.Simple] [Finite V(G)] [Finite E(G)] :
    G.richNeighborChromaticIndex ≤ ((3 * (G.maxIncidenceCount + 1) : ℕ) : ℕ∞) :=
  richNeighborChromaticIndex_le_three_mul_vizing_simple
    fun x _ ↦ G.incidenceCount_le_maxIncidenceCount x

/-- **Simple Vizing corollary on `SimpleGraph`**: every finite simple graph `G`
satisfies `G.richNeighborChromaticIndex ≤ 3 * (G.maxDegree + 1)`. -/
theorem richNeighborChromaticIndex_simple_le_three_mul_maxDegree_add_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.richNeighborChromaticIndex ≤ 3 * (G.maxDegree + 1 : ℕ∞) := by
  have h1 := richNeighborChromaticIndex_le_three_mul_chromaticNumber_simple G
  have h2 := G.chromaticNumber_lineGraph_le_maxDegree_add_one
  exact h1.trans (mul_le_mul_right h2 3)

/-- **Class-1 corollary**: if `G.lineGraph.chromaticNumber = G.maxIncidenceCount`, then
`G.richNeighborChromaticIndex ≤ 3 * G.maxIncidenceCount`. -/
theorem richNeighborChromaticIndex_le_three_mul_maxIncidenceCount_of_chromaticNumber_eq
    {α β : Type*} {G : Graph α β} [G.Loopless] [Finite V(G)] [Finite E(G)]
    (hclass1 : G.lineGraph.chromaticNumber = G.maxIncidenceCount) :
    G.richNeighborChromaticIndex ≤ 3 * G.maxIncidenceCount :=
  hclass1 ▸ richNeighborChromaticIndex_le_three_mul_chromaticNumber

/-- **König bipartite corollary**: every finite bipartite multigraph `G` satisfies
`G.richNeighborChromaticIndex ≤ 3 * G.maxIncidenceCount`. -/
theorem richNeighborChromaticIndex_le_three_mul_maxIncidenceCount_of_isBipartite
    {α β : Type*} {G : Graph α β} [Finite V(G)] [Finite E(G)] (hG : G.IsBipartite) :
    G.richNeighborChromaticIndex ≤ 3 * G.maxIncidenceCount := by
  have : G.Loopless := hG.loopless
  have h1 := richNeighborChromaticIndex_le_three_mul_chromaticNumber (G := G)
  have h2 := hG.chromaticNumber_lineGraph_le_maxIncidenceCount
  exact h1.trans (mul_le_mul_right h2 3)

/-- **König bipartite corollary on `SimpleGraph`**: every finite bipartite simple graph
`G` satisfies `G.richNeighborChromaticIndex ≤ 3 * G.maxDegree`. -/
theorem richNeighborChromaticIndex_simple_le_three_mul_maxDegree_of_isBipartite {V : Type*}
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsBipartite) :
    G.richNeighborChromaticIndex ≤ 3 * G.maxDegree := by
  have hV : Finite V(Graph.ofSimpleGraph G) := by
    rw [Graph.vertexSet_ofSimpleGraph]; exact Set.finite_coe_iff.mpr Set.finite_univ
  have hE : Finite E(Graph.ofSimpleGraph G) := by
    rw [Graph.edgeSet_ofSimpleGraph]; exact Set.finite_coe_iff.mpr (Set.toFinite _)
  have hbip : (Graph.ofSimpleGraph G).IsBipartite := (Graph.isBipartite_ofSimpleGraph_iff G).mpr hG
  have h1 := richNeighborChromaticIndex_le_three_mul_maxIncidenceCount_of_isBipartite hbip
  have hmax : (Graph.ofSimpleGraph G).maxIncidenceCount ≤ G.maxDegree := by
    rw [Graph.maxIncidenceCount_le_iff]
    intro x _
    rw [Graph.incidenceCount_ofSimpleGraph]
    exact G.degree_le_maxDegree x
  rw [SimpleGraph.richNeighborChromaticIndex_ofSimpleGraph] at h1
  exact h1.trans (mul_le_mul_right (Nat.cast_le.mpr hmax) 3)

end Corollaries

end Papers.arxiv_2610_21036
