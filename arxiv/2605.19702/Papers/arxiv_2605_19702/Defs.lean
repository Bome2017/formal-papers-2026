module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sutanay Bhattacharjee, Ameya Panse, Jayalal
   Sarma, "A Hierarchy of Tinhofer Graphs: Separations and Membership Testing",
   arXiv:2605.19702, https://arxiv.org/abs/2605.19702. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.EquitableOrbit
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max

import Mathlib.Data.Fintype.Card

/-!
# Core Definitions for the $k$-Tinhofer Graph Hierarchy

Vertex-colored finite simple graphs, stabilizer orbit partitions, individualized stable partitions,
Tinhofer's individualization-refinement step relation, the $k$-Tinhofer hierarchy, Tinhofer
deficiency, quotient graphs $Q(G, \pi)$, and isomorphism-invariant Individualization-Refinement
trees $\Gamma_{\mathrm{Sel}}(G)$ from Sections 1–3 and 6 of Bhattacharjee, Panse, and Sarma
(`arXiv:2605.19702`), formalized under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2605_19702.VertexColoredGraph`: simple graph equipped with a vertex coloring.
* `Papers.arxiv_2605_19702.ColoredIso`, `Papers.arxiv_2605_19702.ColoredAut`: color-preserving
  graph isomorphisms and automorphisms.
* `Papers.arxiv_2605_19702.VertexColoredGraph.stabilizerOrbitSetoid`: orbit partition
  $\mathrm{Orb}(\mathrm{Aut}_S(G))$ of the pointwise stabilizer of $S \subseteq V(G)$.
* `Papers.arxiv_2605_19702.VertexColoredGraph.stablePartitionAfter`: stable color-refinement
  partition $P_S(G)$ obtained after individualizing $S \subseteq V(G)$.
* `Papers.arxiv_2605_19702.TinhoferColorStep`, `Papers.arxiv_2605_19702.TinhoferColorReach`:
  valid individualization-refinement steps and $m$-step runs of Tinhofer's algorithm.
* `Papers.arxiv_2605_19702.VertexColoredGraph.IsKTinhofer`,
  `Papers.arxiv_2605_19702.VertexColoredGraph.IsTinhofer`: $k$-Tinhofer and Tinhofer graph
  predicates.
* `Papers.arxiv_2605_19702.VertexColoredGraph.tinhoferDeficiency`: Tinhofer deficiency of a
  finite vertex-colored graph.
* `Papers.arxiv_2605_19702.QuotientGraph`, `Papers.arxiv_2605_19702.quotientGraph`: directed
  quotient graph $Q(G, \pi)$ of a vertex-colored graph's stable coloring.
* `Papers.arxiv_2605_19702.CellSelector`, `Papers.arxiv_2605_19702.IsIRTreePath`:
  isomorphism-invariant cell selectors and root-to-level-$k$ paths in $\Gamma_{\mathrm{Sel}}(G)$.
-/

public section

namespace Papers.arxiv_2605_19702

open PaperLib

universe u v

/-! ### 1. Vertex-Colored Graphs, Stabilizer Orbits, and Individualized Stable Partitions -/

/-- A simple graph on vertex type `V` equipped with a vertex coloring `V → α`
(`k-tinhofer.tex`, Section 2, Preliminaries). -/
@[ext]
structure VertexColoredGraph (V : Type u) (α : Type v) where
  /-- Underlying simple graph on `V`. -/
  graph : SimpleGraph V
  /-- Initial vertex coloring `V → α`. -/
  color : V → α

/-- View an uncolored simple graph as a `Unit`-colored `VertexColoredGraph`. -/
abbrev uncoloredGraph {V : Type u} (G : SimpleGraph V) : VertexColoredGraph V Unit where
  graph := G
  color := fun _ => ()

/-- Underlying graph of `uncoloredGraph G`. -/
@[simp]
theorem uncoloredGraph_graph {V : Type u} (G : SimpleGraph V) :
    (uncoloredGraph G).graph = G := rfl

/-- Initial color of any vertex in `uncoloredGraph G`. -/
@[simp]
theorem uncoloredGraph_color {V : Type u} (G : SimpleGraph V) (v : V) :
    (uncoloredGraph G).color v = () := rfl

/-- Color-preserving isomorphism between `VertexColoredGraph`s. -/
abbrev ColoredIso {V W : Type u} {α : Type v}
    (G : VertexColoredGraph V α) (H : VertexColoredGraph W α) :=
  PaperLib.SimpleGraph.VertexColoredIso G.graph G.color H.graph H.color

/-- Group of color-preserving automorphisms $\mathrm{Aut}(G)$ of a `VertexColoredGraph`. -/
abbrev ColoredAut {V : Type u} {α : Type v} (G : VertexColoredGraph V α) :=
  PaperLib.SimpleGraph.VertexColoredAut G.graph G.color

namespace VertexColoredGraph

section Partitions

variable {V : Type u} {α : Type v}

/-- Pointwise stabilizer subgroup $\mathrm{Aut}_S(G) \le \mathrm{Aut}(G)$ fixing `S : Finset V`. -/
@[expose]
def stabilizerSubgroup (G : VertexColoredGraph V α) (S : Finset V) : Subgroup (ColoredAut G) :=
  PaperLib.SimpleGraph.pointwiseStabilizer G.graph G.color (S : Set V)

/-- Pointwise stabilizer of the empty set is the full automorphism group `⊤`. -/
@[simp]
theorem stabilizerSubgroup_empty (G : VertexColoredGraph V α) :
    G.stabilizerSubgroup ∅ = ⊤ := by
  simp [stabilizerSubgroup]

/-- Orbit partition $\mathrm{Orb}(\mathrm{Aut}_S(G))$ of the pointwise stabilizer of `S`. -/
@[expose]
def stabilizerOrbitSetoid (G : VertexColoredGraph V α) (S : Finset V) : Setoid V :=
  PaperLib.SimpleGraph.orbitSetoid G.graph G.color (G.stabilizerSubgroup S)

/-- Full automorphism orbit partition $\mathrm{Orb}(\mathrm{Aut}(G))$. -/
@[expose]
def orbitSetoid (G : VertexColoredGraph V α) : Setoid V :=
  PaperLib.SimpleGraph.orbitSetoid G.graph G.color ⊤

/-- Stabilizer orbit partition at `∅` equals `G.orbitSetoid`. -/
@[simp]
theorem stabilizerOrbitSetoid_empty (G : VertexColoredGraph V α) :
    G.stabilizerOrbitSetoid ∅ = G.orbitSetoid := by
  simp [stabilizerOrbitSetoid, orbitSetoid]

/-- Express `G.stabilizerOrbitSetoid S` in terms of `PaperLib.SimpleGraph.orbitSetoid` and
`PaperLib.SimpleGraph.pointwiseStabilizer`. -/
theorem stabilizerOrbitSetoid_eq_orbitSetoid (G : VertexColoredGraph V α) (S : Finset V) :
    G.stabilizerOrbitSetoid S =
      PaperLib.SimpleGraph.orbitSetoid G.graph G.color
        (PaperLib.SimpleGraph.pointwiseStabilizer G.graph G.color (S : Set V)) := rfl

/-- Individualize a single vertex `u : V` with a fresh color `Sum.inr ()`. -/
@[expose]
def individualizeVertex [DecidableEq V] (G : VertexColoredGraph V α) (u : V) :
    VertexColoredGraph V (α ⊕ Unit) where
  graph := G.graph
  color := PaperLib.SimpleGraph.individualizeVertex G.color u

/-- Individualize a finite set `S : Finset V` with distinct fresh colors `Sum.inr ⟨v, hv⟩`. -/
@[expose]
def individualizeFinset [DecidableEq V] (G : VertexColoredGraph V α) (S : Finset V) :
    VertexColoredGraph V (α ⊕ (S : Set V)) where
  graph := G.graph
  color := PaperLib.SimpleGraph.individualizeSet G.color (S : Set V)

/-- Stable coloring of `(G.graph, G.color)` after `Fintype.card V` rounds of color refinement. -/
@[expose]
def stableColor [Fintype V] (G : VertexColoredGraph V α) [G.graph.LocallyFinite] :
    V → SimpleGraph.RefinementColor α (Fintype.card V) :=
  G.graph.stableColoring G.color

/-- Stable color-refinement partition $P_{\emptyset}(G)$ of `G`. -/
@[expose]
def stablePartition [Fintype V] (G : VertexColoredGraph V α) [G.graph.LocallyFinite] : Setoid V :=
  Setoid.ker G.stableColor

/-- Stable color-refinement partition $P_S(G)$ obtained after individualizing `S : Finset V`. -/
@[expose]
def stablePartitionAfter [Fintype V] [DecidableEq V] (G : VertexColoredGraph V α)
    [G.graph.LocallyFinite] (S : Finset V) : Setoid V :=
  Setoid.ker (G.graph.stableColoring (PaperLib.SimpleGraph.individualizeSet G.color (S : Set V)))

/-- Characterization of `G.stablePartitionAfter S` as `Setoid.ker` of `G.graph.stableColoring`. -/
theorem stablePartitionAfter_eq_ker_stableColoring [Fintype V] [DecidableEq V]
    (G : VertexColoredGraph V α) [G.graph.LocallyFinite] (S : Finset V) :
    G.stablePartitionAfter S =
      Setoid.ker (G.graph.stableColoring
        (PaperLib.SimpleGraph.individualizeSet G.color (S : Set V))) := rfl

/-- A vertex-colored graph is **discrete** (under color refinement) when every stable color class
is a singleton. -/
@[expose]
def IsDiscrete [Fintype V] (G : VertexColoredGraph V α) [G.graph.LocallyFinite] : Prop :=
  G.stablePartition = ⊥

/-- A vertex-colored graph is **refinable** when $\mathrm{Orb}(\mathrm{Aut}(G)) = P_\emptyset(G)$.
-/
@[expose]
def IsRefinable [Fintype V] (G : VertexColoredGraph V α) [G.graph.LocallyFinite] : Prop :=
  PaperLib.SimpleGraph.IsRefinable G.graph G.color

end Partitions

end VertexColoredGraph

/-! ### 2. Tinhofer's Algorithm, the $k$-Tinhofer Hierarchy, and Tinhofer Deficiency -/

/-- Color alphabet after `m` individualization steps starting from `α`. -/
abbrev IteratedColor (α : Type v) : ℕ → Type v
  | 0 => α
  | m + 1 => IteratedColor α m ⊕ Unit

instance instDecidableEqIteratedColor {α : Type v} [DecidableEq α] :
    (m : ℕ) → DecidableEq (IteratedColor α m)
  | 0 => inferInstanceAs (DecidableEq α)
  | m + 1 => @instDecidableEqSum _ _ (instDecidableEqIteratedColor m) inferInstance

/-- Sequential vertex-tuple individualization assigning fresh `Sum.inr ()` layers in order
`γ 0, γ 1, …, γ (k - 1)`. -/
@[expose]
def individualizeTuple {V : Type u} [DecidableEq V] {α : Type v} :
    {k : ℕ} → (V → α) → (Fin k → V) → V → IteratedColor α k
  | 0, χ₀, _, x => χ₀ x
  | k + 1, χ₀, γ, x =>
    PaperLib.SimpleGraph.individualizeVertex
      (individualizeTuple χ₀ (fun i : Fin k => γ i.castSucc)) (γ (Fin.last k)) x

/-- Base step `k = 0` of `individualizeTuple`. -/
@[simp]
theorem individualizeTuple_zero {V : Type u} [DecidableEq V] {α : Type v}
    (χ₀ : V → α) (γ : Fin 0 → V) (x : V) :
    individualizeTuple χ₀ γ x = χ₀ x := rfl

/-- Successor step `k + 1` of `individualizeTuple`. -/
@[simp]
theorem individualizeTuple_succ {V : Type u} [DecidableEq V] {α : Type v} {k : ℕ}
    (χ₀ : V → α) (γ : Fin (k + 1) → V) (x : V) :
    individualizeTuple χ₀ γ x =
      PaperLib.SimpleGraph.individualizeVertex
        (individualizeTuple χ₀ (fun i : Fin k => γ i.castSucc)) (γ (Fin.last k)) x := rfl

/-- Vertex-colored graph `(G, π_γ)` after individualizing the sequence `γ : Fin k → V`. -/
abbrev VertexColoredGraph.afterSequence {V : Type u} [DecidableEq V] {α : Type v}
    (G : VertexColoredGraph V α) {k : ℕ} (γ : Fin k → V) :
    VertexColoredGraph V (IteratedColor α k) where
  graph := G.graph
  color := individualizeTuple G.color γ

/-- Underlying graph of `G.afterSequence γ`. -/
@[simp]
theorem VertexColoredGraph.afterSequence_graph {V : Type u} [DecidableEq V] {α : Type v}
    (G : VertexColoredGraph V α) {k : ℕ} (γ : Fin k → V) :
    (G.afterSequence γ).graph = G.graph := rfl

/-- Coloring of `G.afterSequence γ`. -/
@[simp]
theorem VertexColoredGraph.afterSequence_color {V : Type u} [DecidableEq V] {α : Type v}
    (G : VertexColoredGraph V α) {k : ℕ} (γ : Fin k → V) :
    (G.afterSequence γ).color = individualizeTuple G.color γ := rfl

/-- One step of Tinhofer's individualization-refinement algorithm on `(G₀, χ)` and `(H₀, ψ)`
(`k-tinhofer.tex`, Section 2, Preliminaries & Section 3):
* if `(G₀, χ)` already has discrete stable partition, individualization terminates (modeled as
  a no-op `Sum.inl` color lift preserving both partitions and isomorphism);
* otherwise, a non-singleton stable color class of `(G₀, χ)` is selected together with vertices
  `u : V` and `w : W` sharing that stable color (compared at round `|V| + |W|` so all rounds agree
  by `SimpleGraph.forall_refinementColoring_eq_iff`), and `u`, `w` are individualized with the same
  fresh color `Sum.inr ()`. -/
@[expose]
def TinhoferColorStep {V W : Type u} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {β : Type v} (G₀ : SimpleGraph V) [G₀.LocallyFinite] (H₀ : SimpleGraph W) [H₀.LocallyFinite]
    (χ : V → β) (ψ : W → β) (χ' : V → β ⊕ Unit) (ψ' : W → β ⊕ Unit) : Prop :=
  (Setoid.ker (G₀.stableColoring χ) = ⊥ ∧ χ' = Sum.inl ∘ χ ∧ ψ' = Sum.inl ∘ ψ) ∨
    ∃ (u : V) (w : W),
      (∃ u' : V, u' ≠ u ∧ G₀.stableColoring χ u' = G₀.stableColoring χ u) ∧
      H₀.refinementColoring ψ (Fintype.card V + Fintype.card W) w =
        G₀.refinementColoring χ (Fintype.card V + Fintype.card W) u ∧
      χ' = PaperLib.SimpleGraph.individualizeVertex χ u ∧
      ψ' = PaperLib.SimpleGraph.individualizeVertex ψ w

/-- Valid `m`-step individualization-refinement trace in Tinhofer's algorithm starting from
`(G₀, χ₀)` and `(H₀, ψ₀)`. -/
inductive TinhoferColorReach {V W : Type u} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {α : Type v}
    (G₀ : SimpleGraph V) [G₀.LocallyFinite] (H₀ : SimpleGraph W) [H₀.LocallyFinite]
    (χ₀ : V → α) (ψ₀ : W → α) :
    (m : ℕ) → (V → IteratedColor α m) → (W → IteratedColor α m) → Prop
  | zero : TinhoferColorReach G₀ H₀ χ₀ ψ₀ 0 χ₀ ψ₀
  | succ {m : ℕ} {χ : V → IteratedColor α m} {ψ : W → IteratedColor α m}
      {χ' : V → IteratedColor α (m + 1)} {ψ' : W → IteratedColor α (m + 1)} :
      TinhoferColorReach G₀ H₀ χ₀ ψ₀ m χ ψ →
      TinhoferColorStep G₀ H₀ χ ψ χ' ψ' →
      TinhoferColorReach G₀ H₀ χ₀ ψ₀ (m + 1) χ' ψ'

namespace VertexColoredGraph

section Hierarchy

variable {V : Type u} [Fintype V] [DecidableEq V] {α : Type v}

/-- A finite vertex-colored graph `G` is **$k$-Tinhofer** (`k-tinhofer.tex`, Section 1 & Section 3)
if for every isomorphic vertex-colored graph `H ≅ G` and every valid sequence of steps
`1, …, m + 1` (`m + 1 ≤ k`) in Tinhofer's algorithm, isomorphism is preserved and reflected at
each step: $G^{(m+1)} \cong H^{(m+1)} \iff G^{(m)} \cong H^{(m)}$. -/
@[expose]
def IsKTinhofer (G : VertexColoredGraph V α) [G.graph.LocallyFinite] (k : ℕ) : Prop :=
  ∀ ⦃W : Type u⦄ [Fintype W] [DecidableEq W] (H : VertexColoredGraph W α) [H.graph.LocallyFinite],
    Nonempty (ColoredIso G H) →
    ∀ ⦃m : ℕ⦄, m + 1 ≤ k →
    ∀ {χ : V → IteratedColor α m} {ψ : W → IteratedColor α m}
      {χ' : V → IteratedColor α (m + 1)} {ψ' : W → IteratedColor α (m + 1)},
      TinhoferColorReach G.graph H.graph G.color H.color m χ ψ →
      TinhoferColorStep G.graph H.graph χ ψ χ' ψ' →
      (Nonempty (PaperLib.SimpleGraph.VertexColoredIso G.graph χ' H.graph ψ') ↔
        Nonempty (PaperLib.SimpleGraph.VertexColoredIso G.graph χ H.graph ψ))

/-- A finite vertex-colored graph `G` is a **Tinhofer graph** if isomorphism is preserved across
arbitrary numbers of steps in Tinhofer's algorithm (`k-tinhofer.tex`, Preliminaries & Lemma 3.1). -/
@[expose]
def IsTinhofer (G : VertexColoredGraph V α) [G.graph.LocallyFinite] : Prop :=
  ∀ k : ℕ, G.IsKTinhofer k

/-- The **Tinhofer deficiency** of an $n$-vertex colored graph `G` (`k-tinhofer.tex`, Section 1 &
Section 6): the largest integer $\ell \le n$ such that `G` is not $(n - \ell)$-Tinhofer, and `0`
when `G` is $n$-Tinhofer. -/
@[expose]
noncomputable def tinhoferDeficiency (G : VertexColoredGraph V α) [G.graph.LocallyFinite] : ℕ :=
  (@Finset.filter ℕ (fun ℓ => ¬ G.IsKTinhofer (Fintype.card V - ℓ))
    (Classical.decPred _) (Finset.range (Fintype.card V + 1))).sup id

/-- Supremum characterization of `G.tinhoferDeficiency`. -/
theorem tinhoferDeficiency_eq_sup (G : VertexColoredGraph V α) [G.graph.LocallyFinite]
    [DecidablePred fun ℓ => ¬ G.IsKTinhofer (Fintype.card V - ℓ)] :
    G.tinhoferDeficiency =
      ((Finset.range (Fintype.card V + 1)).filter
        (fun ℓ => ¬ G.IsKTinhofer (Fintype.card V - ℓ))).sup id := by
  unfold tinhoferDeficiency
  congr 2

end Hierarchy

end VertexColoredGraph

/-! ### 3. Quotient Graphs $Q(G, \pi)$ and Isomorphism-Invariant IR-Trees -/

/-- Canonical refinement color tagged with its stabilization round `r = |V|`. -/
abbrev PackedRefinementColor (β : Type v) : Type v :=
  Σ r : ℕ, SimpleGraph.RefinementColor β r

/-- Packed stable color `⟨|V|, G.stableColoring χ v⟩` of vertex `v` in `(G, χ)`. -/
@[expose]
def packedStableColor {V : Type u} [Fintype V] {β : Type v}
    (G : SimpleGraph V) [G.LocallyFinite] (χ : V → β) (v : V) :
    PackedRefinementColor β :=
  ⟨Fintype.card V, G.stableColoring χ v⟩

/-- Explicit dependent-pair form of `packedStableColor G χ v`. -/
theorem packedStableColor_eq_mk {V : Type u} [Fintype V] {β : Type v}
    (G : SimpleGraph V) [G.LocallyFinite] (χ : V → β) (v : V) :
    packedStableColor G χ v = ⟨Fintype.card V, G.stableColoring χ v⟩ := rfl

private lemma packedStableColor_iso {V W : Type u} [Fintype V] [Fintype W] {β : Type v}
    {G : SimpleGraph V} [G.LocallyFinite] {H : SimpleGraph W} [H.LocallyFinite]
    {χ : V → β} {ψ : W → β} (φ : PaperLib.SimpleGraph.VertexColoredIso G χ H ψ) (v : V) :
    packedStableColor H ψ (φ v) = packedStableColor G χ v := by
  simp only [packedStableColor, SimpleGraph.stableColoring_eq]
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr φ.toEquiv
  have aux : ∀ {r₁ r₂ : ℕ}, r₁ = r₂ →
      (⟨r₂, H.refinementColoring ψ r₂ (φ v)⟩ : PackedRefinementColor β) =
        ⟨r₁, G.refinementColoring χ r₁ v⟩ := by
    rintro r₁ _ rfl
    simp [φ.refinementColoring_apply]
  exact aux hcard

/-- Directed colored **quotient graph** $Q(G, \pi)$ of a stable coloring (`k-tinhofer.tex`,
Section 2, Preliminaries & Lemma 3.3): records each active cell's canonical stable color and
cardinality (`cellSize`) together with the directed inter-cell neighbor counts `edgeCount c₁ c₂`
(number of neighbors in `c₂` of any vertex in `c₁`, well-defined by equitability of stable
colorings). -/
@[ext]
structure QuotientGraph (β : Type v) where
  /-- Number of vertices in each stable color class (`> 0` precisely on cells of $Q(G, \pi)$). -/
  cellSize : PackedRefinementColor β → ℕ
  /-- Directed edge label from cell `c₁` to cell `c₂`: neighbor count in `c₂` of each `v ∈ c₁`
  (`0` when `c₁` is empty). -/
  edgeCount : PackedRefinementColor β → PackedRefinementColor β → ℕ

/-- Quotient graph $Q(G, \pi)$ associated with the stable coloring of
`G : VertexColoredGraph V β`. -/
@[expose]
noncomputable def quotientGraph {V : Type u} [Fintype V] {β : Type v}
    (G : VertexColoredGraph V β) [G.graph.LocallyFinite] : QuotientGraph β where
  cellSize c :=
    (@Finset.filter V (fun v : V => packedStableColor G.graph G.color v = c)
      (Classical.decPred _) Finset.univ).card
  edgeCount c₁ c₂ :=
    @dite _ (∃ v : V, packedStableColor G.graph G.color v = c₁) (Classical.propDecidable _)
      (fun h =>
        (@Finset.filter V (fun u : V => packedStableColor G.graph G.color u = c₂)
          (Classical.decPred _) (G.graph.neighborFinset (Classical.choose h))).card)
      (fun _ => 0)

/-- Cell cardinality `(quotientGraph G).cellSize c` of packed color `c`. -/
@[simp]
theorem quotientGraph_cellSize {V : Type u} [Fintype V] {β : Type v}
    [DecidableEq (PackedRefinementColor β)]
    (G : VertexColoredGraph V β) [G.graph.LocallyFinite] (c : PackedRefinementColor β) :
    (quotientGraph G).cellSize c =
      (Finset.univ.filter (fun v : V => packedStableColor G.graph G.color v = c)).card := by
  dsimp only [quotientGraph]
  congr 2

/-- Directed edge count `(quotientGraph G).edgeCount c₁ c₂` when `c₁` is realized by a vertex. -/
theorem quotientGraph_edgeCount_of_exists {V : Type u} [Fintype V] {β : Type v}
    [DecidableEq (PackedRefinementColor β)]
    (G : VertexColoredGraph V β) [G.graph.LocallyFinite]
    {c₁ : PackedRefinementColor β} (c₂ : PackedRefinementColor β)
    (h : ∃ v : V, packedStableColor G.graph G.color v = c₁) :
    (quotientGraph G).edgeCount c₁ c₂ =
      ((G.graph.neighborFinset (Classical.choose h)).filter
        (fun u : V => packedStableColor G.graph G.color u = c₂)).card := by
  classical
  dsimp only [quotientGraph]
  have hd : @dite _ (∃ v : V, packedStableColor G.graph G.color v = c₁)
      (Classical.propDecidable _)
      (fun h' =>
        (@Finset.filter V (fun u : V => packedStableColor G.graph G.color u = c₂)
          (Classical.decPred _) (G.graph.neighborFinset (Classical.choose h'))).card)
      (fun _ => 0) =
      (@Finset.filter V (fun u : V => packedStableColor G.graph G.color u = c₂)
        (Classical.decPred _) (G.graph.neighborFinset (Classical.choose h))).card := by
    simp [h]
  rw [hd]
  congr 2

/-- Directed edge count `(quotientGraph G).edgeCount c₁ c₂` vanishes when `c₁` is empty. -/
theorem quotientGraph_edgeCount_of_not_exists {V : Type u} [Fintype V] {β : Type v}
    (G : VertexColoredGraph V β) [G.graph.LocallyFinite]
    {c₁ : PackedRefinementColor β} (c₂ : PackedRefinementColor β)
    (h : ¬ ∃ v : V, packedStableColor G.graph G.color v = c₁) :
    (quotientGraph G).edgeCount c₁ c₂ = 0 := by
  classical
  simp [quotientGraph, h]

/-- An **isomorphism-invariant cell selector** `Sel` (`k-tinhofer.tex`, Sections 1–3): whenever
the current stable coloring of `(G, χ)` is not discrete, chooses a non-singleton stable color
class in a manner invariant under color-preserving isomorphisms. -/
structure CellSelector (α : Type v) where
  /-- Selected vertex cell on `(G, χ)` at individualization depth `m`. -/
  select : ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    {m : ℕ} (_ : V → IteratedColor α m), Set V
  /-- Non-discreteness guarantees that `select G χ` is a non-singleton class of
  `G.stableColoring χ`. -/
  select_valid : ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    {m : ℕ} (χ : V → IteratedColor α m),
    Setoid.ker (G.stableColoring χ) ≠ ⊥ →
      ∃ u u' : V, u ≠ u' ∧ G.stableColoring χ u = G.stableColoring χ u' ∧
        select G χ = {x : V | G.stableColoring χ x = G.stableColoring χ u}
  /-- Color-preserving isomorphisms map selected cells to selected cells. -/
  select_iso : ∀ {V W : Type u} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} [G.LocallyFinite] {H : SimpleGraph W} [H.LocallyFinite]
    {m : ℕ} {χ : V → IteratedColor α m} {ψ : W → IteratedColor α m}
    (φ : PaperLib.SimpleGraph.VertexColoredIso G χ H ψ),
    select H ψ = φ '' select G χ

private def nonSingletonPackedColors {V : Type u} [Fintype V] {β : Type v}
    (G : SimpleGraph V) [G.LocallyFinite] (χ : V → β) : Set (PackedRefinementColor β) :=
  {c | ∃ u u' : V, u ≠ u' ∧ packedStableColor G χ u = c ∧ packedStableColor G χ u' = c}

private lemma nonSingletonPackedColors_iso {V W : Type u} [Fintype V] [Fintype W] {β : Type v}
    {G : SimpleGraph V} [G.LocallyFinite] {H : SimpleGraph W} [H.LocallyFinite]
    {χ : V → β} {ψ : W → β} (φ : PaperLib.SimpleGraph.VertexColoredIso G χ H ψ) :
    nonSingletonPackedColors H ψ = nonSingletonPackedColors G χ := by
  ext c
  constructor
  · rintro ⟨w₁, w₂, hne, hw₁, hw₂⟩
    refine ⟨φ.symm w₁, φ.symm w₂, fun h => hne (by simpa using congrArg φ h), ?_, ?_⟩
    · have hp := packedStableColor_iso φ (φ.symm w₁)
      rw [φ.apply_symm_apply] at hp
      exact hp.symm.trans hw₁
    · have hp := packedStableColor_iso φ (φ.symm w₂)
      rw [φ.apply_symm_apply] at hp
      exact hp.symm.trans hw₂
  · rintro ⟨u₁, u₂, hne, hu₁, hu₂⟩
    exact ⟨φ u₁, φ u₂, (EquivLike.injective φ).ne hne,
      (packedStableColor_iso φ u₁).trans hu₁, (packedStableColor_iso φ u₂).trans hu₂⟩

/-- Canonical isomorphism-invariant cell selector choosing a canonical non-singleton packed stable
color class via `Classical.choose` on the isomorphism-invariant set `nonSingletonPackedColors`
(witnessing non-vacuity of `CellSelector.{u, v} α`). -/
noncomputable def canonicalCellSelector (α : Type v) : CellSelector.{u, v} α where
  select {_} _ _ G _ {m} χ :=
    @dite _ (nonSingletonPackedColors G χ).Nonempty (Classical.propDecidable _)
      (fun h => {x | packedStableColor G χ x = Classical.choose h})
      (fun _ => ∅)
  select_valid {V} _ _ G _ {m} χ hnd := by
    classical
    have hne : (nonSingletonPackedColors G χ).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      apply hnd
      refine eq_bot_iff.mpr fun u v huv => ?_
      by_contra huv_ne
      have hmem : packedStableColor G χ u ∈ nonSingletonPackedColors G χ :=
        ⟨u, v, huv_ne, rfl, Sigma.ext rfl (heq_of_eq huv.symm)⟩
      rw [hemp] at hmem
      exact hmem
    obtain ⟨u, u', huu', hu_eq, hu'_eq⟩ := Classical.choose_spec hne
    have hu_col : G.stableColoring χ u = G.stableColoring χ u' :=
      eq_of_heq (Sigma.ext_iff.mp (hu_eq.trans hu'_eq.symm)).2
    refine ⟨u, u', huu', hu_col, ?_⟩
    have hd : @dite _ (nonSingletonPackedColors G χ).Nonempty (Classical.propDecidable _)
        (fun h => {x | packedStableColor G χ x = Classical.choose h})
        (fun _ => ∅) =
        {x | packedStableColor G χ x = Classical.choose hne} := by
      simp [hne]
    rw [hd]
    ext x
    simp only [Set.mem_ofPred, ← hu_eq, packedStableColor, Sigma.mk.injEq, true_and, heq_eq_eq]
  select_iso {V W} _ _ _ _ {G} _ {H} _ {m} {χ} {ψ} φ := by
    classical
    have hset := nonSingletonPackedColors_iso φ
    by_cases hne : (nonSingletonPackedColors G χ).Nonempty
    · have hneH : (nonSingletonPackedColors H ψ).Nonempty := hset ▸ hne
      have hchoose : Classical.choose hneH = Classical.choose hne := by
        have aux : ∀ {S₁ S₂ : Set (PackedRefinementColor (IteratedColor α m))}
            (hS : S₁ = S₂) (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty),
            Classical.choose h₁ = Classical.choose h₂ := by
          rintro S₁ _ rfl h₁ h₂
          rfl
        exact aux hset hneH hne
      have hdH : @dite _ (nonSingletonPackedColors H ψ).Nonempty (Classical.propDecidable _)
          (fun h => {x | packedStableColor H ψ x = Classical.choose h})
          (fun _ => ∅) =
          {x | packedStableColor H ψ x = Classical.choose hneH} := by
        simp [hneH]
      have hdG : @dite _ (nonSingletonPackedColors G χ).Nonempty (Classical.propDecidable _)
          (fun h => {x | packedStableColor G χ x = Classical.choose h})
          (fun _ => ∅) =
          {x | packedStableColor G χ x = Classical.choose hne} := by
        simp [hne]
      rw [hdH, hdG, hchoose]
      ext w
      constructor
      · intro hw
        refine ⟨φ.symm w, ?_, φ.apply_symm_apply w⟩
        have hp := packedStableColor_iso φ (φ.symm w)
        rw [φ.apply_symm_apply] at hp
        exact hp.symm.trans hw
      · rintro ⟨v, hv, rfl⟩
        exact (packedStableColor_iso φ v).trans hv
    · have hneH : ¬ (nonSingletonPackedColors H ψ).Nonempty := hset ▸ hne
      simp [hne, hneH]

/-- Predicate `γ ∈ Γ_Sel(G)` asserting that `γ : Fin k → V` is a valid root-to-level-$k$ path in
the Individualization-Refinement tree $\Gamma_{\mathrm{Sel}}(G)$ (`k-tinhofer.tex`, Sections 2–3):
at each depth `0 ≤ i < k`, the current coloring is not discrete and `γ i` is chosen from the cell
selected by `Sel`. -/
@[expose]
def IsIRTreePath {V : Type u} [Fintype V] [DecidableEq V] {α : Type v}
    (Sel : CellSelector.{u, v} α) (G : VertexColoredGraph V α) [G.graph.LocallyFinite] :
    {k : ℕ} → (Fin k → V) → Prop
  | 0, _ => True
  | k + 1, γ =>
    let γ_prev : Fin k → V := fun i => γ i.castSucc
    let χ_prev := individualizeTuple G.color γ_prev
    IsIRTreePath Sel G γ_prev ∧
      Setoid.ker (G.graph.stableColoring χ_prev) ≠ ⊥ ∧
      γ (Fin.last k) ∈ Sel.select G.graph χ_prev

end Papers.arxiv_2605_19702
