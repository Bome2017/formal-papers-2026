module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stacie Baumann, Mika Olufemi, Stafford
   Yerger, "Embedding equitable (s,p)-edge-colorings of $K_n$", arXiv:2610.07546,
   https://arxiv.org/abs/2610.07546. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.LocalEdgeColoring
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Lattice.Nat

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Logic.Equiv.Fintype

/-!
# Definitions and Foundational Lemmas for Equitable `(s, p)`-Edge-Colorings

Core definitions, transport properties, structural observations, color-vector bounds, embedding
relations, and genuine `K_7` counterexamples for equitable `(s, p)`-edge-colorings of graphs and
complete graphs, proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.07546».colorIncidence`: color incidence count `b(W, u, i)` at vertex `u`
  for color `i`, together with degree sum, handshaking parity, and transport lemmas.
- `Papers.«arxiv-2610.07546».IsSPEdgeColoring`,
  `Papers.«arxiv-2610.07546».IsEquitableSPEdgeColoring`: `(s, p)`-edge-colorings and equitable
  `(s, p)`-edge-colorings, their `|b(W, u, i) - b(W, u, j)| ≤ 1` characterization, isomorphism
  invariance, and the constant-incidence builder on `K_{2tb + 1}`.
- `Papers.«arxiv-2610.07546».equitableChromaticIndex`: equitable chromatic index `χ'_p(K_n)`.
- `Papers.«arxiv-2610.07546».IsMissingColor`,
  `Papers.«arxiv-2610.07546».existsUnique_isMissingColor`,
  `Papers.«arxiv-2610.07546».missingColorOf`: missing-color predicate and unique missing color in
  `(p + 1, p)`-edge-colorings.
- `Papers.«arxiv-2610.07546».colorIncidence_eq_of_isEquitableSPEdgeColoring`,
  `Papers.«arxiv-2610.07546».colorIncidence_eq_b_of_isEquitableSPEdgeColoring`,
  `Papers.«arxiv-2610.07546».counterexample_bobservation_not_equitable`,
  `Papers.«arxiv-2610.07546».counterexample_bobservation_missing_color`: exact incidence formula
  for equitable `(2t + 1, 2t)`-edge-colorings of `K_{4tx + 2t + 1}` and `K_7` counterexamples
  when equitability or membership in the incident color set is omitted.
- `Papers.«arxiv-2610.07546».colorVertexCount`, `Papers.«arxiv-2610.07546».colorVector`,
  `Papers.«arxiv-2610.07546».colorVertexCount_properties`,
  `Papers.«arxiv-2610.07546».colorVector_properties`: color vertex counts, sorted color vector,
  and parity/lower/upper bounds on `K_{2tb + 1}`.
- `Papers.«arxiv-2610.07546».IsColoringEmbedding`, `Papers.«arxiv-2610.07546».EmbedsInto`,
  `Papers.«arxiv-2610.07546».CanEmbedTopEquitable`,
  `Papers.«arxiv-2610.07546».canEmbedTopEquitable_iff_exists_extending`: proper subgraph coloring
  embeddings, canonical `Fin.castLE` extension equivalence, and transitivity.

## Source correspondence

Corresponds to `Paper-Arxiv.tex` Section 1 (`L124–256`) and the
transitivity observation in Section 4 (`L1677–1681`), including `\label{bobservation}`,
`\label{missingone}`, `\label{colorvectorlemma}`, and `\label{multipleembedobs}`.
-/

public section

namespace Papers.arxiv_2610_07546

/-! ### Color incidence counts -/

/-- Number of edges of `G` incident to `u` that receive color `i` under `W`. -/
noncomputable def colorIncidence {V C : Type*} {G : SimpleGraph V} (W : G.EdgeLabeling C)
    (u : V) (i : C) : ℕ :=
  ((W.labelGraph i).neighborSet u).ncard

/-- Definitional expansion of `colorIncidence`. -/
theorem colorIncidence_def {V C : Type*} {G : SimpleGraph V} (W : G.EdgeLabeling C) (u : V)
    (i : C) :
    colorIncidence W u i = ((W.labelGraph i).neighborSet u).ncard := by rfl

/-- On a finite vertex type, `colorIncidence W u i` equals the degree of `u` in `W.labelGraph i`. -/
theorem colorIncidence_eq_degree {V C : Type*} [Fintype V] {G : SimpleGraph V}
    (W : G.EdgeLabeling C) (u : V) (i : C) [DecidableRel (W.labelGraph i).Adj] :
    colorIncidence W u i = (W.labelGraph i).degree u := by
  rw [colorIncidence_def, ← SimpleGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset,
    SimpleGraph.coe_neighborFinset]

/-- On a finite vertex type, `colorIncidence W u i = 0` iff `i ∉ W.incidentColorSet u`. -/
@[simp, grind =]
theorem colorIncidence_eq_zero_iff {V C : Type*} [Finite V] {G : SimpleGraph V}
    {W : G.EdgeLabeling C} {u : V} {i : C} :
    colorIncidence W u i = 0 ↔ i ∉ W.incidentColorSet u := by
  rw [colorIncidence_def, Set.ncard_eq_zero (Set.toFinite _),
    SimpleGraph.EdgeLabeling.mem_incidentColorSet_iff_labelGraph_adj,
    Set.eq_empty_iff_forall_notMem]
  simp [SimpleGraph.mem_neighborSet]

/-- On a finite vertex type, `0 < colorIncidence W u i` iff `i ∈ W.incidentColorSet u`. -/
@[simp, grind =]
theorem colorIncidence_pos_iff {V C : Type*} [Finite V] {G : SimpleGraph V}
    {W : G.EdgeLabeling C} {u : V} {i : C} :
    0 < colorIncidence W u i ↔ i ∈ W.incidentColorSet u := by
  rw [Nat.pos_iff_ne_zero, Ne, colorIncidence_eq_zero_iff, not_not]

/-- Summing `colorIncidence W u i` over all colors `i` recovers `G.degree u`. -/
theorem sum_colorIncidence_eq_degree {V C : Type*} [Fintype V] [Fintype C] {G : SimpleGraph V}
    [DecidableRel G.Adj] (W : G.EdgeLabeling C) (u : V) :
    ∑ i : C, colorIncidence W u i = G.degree u := by
  classical
  have hterm : ∀ i : C, colorIncidence W u i = ((W.labelGraph i).neighborFinset u).card :=
    fun i ↦ (colorIncidence_eq_degree W u i).trans
      (((W.labelGraph i).card_neighborFinset_eq_degree u).symm)
  have hdisj : ((Finset.univ : Finset C) : Set C).PairwiseDisjoint
      (fun i ↦ (W.labelGraph i).neighborFinset u) := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun v hvi hvj ↦ ?_
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.EdgeLabeling.labelGraph_adj] at hvi hvj
    obtain ⟨_, hci⟩ := hvi
    obtain ⟨_, hcj⟩ := hvj
    exact hij (hci.symm.trans hcj)
  have hunion : (Finset.univ : Finset C).biUnion
      (fun i ↦ (W.labelGraph i).neighborFinset u) = G.neighborFinset u := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset,
      SimpleGraph.EdgeLabeling.labelGraph_adj]
    exact ⟨fun ⟨_, huv, _⟩ ↦ huv, fun huv ↦ ⟨W ⟨s(u, v), huv⟩, huv, rfl⟩⟩
  calc ∑ i : C, colorIncidence W u i
      = ∑ i ∈ (Finset.univ : Finset C), ((W.labelGraph i).neighborFinset u).card :=
        Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = ((Finset.univ : Finset C).biUnion (fun i ↦ (W.labelGraph i).neighborFinset u)).card :=
        (Finset.card_biUnion hdisj).symm
    _ = (G.neighborFinset u).card := by rw [hunion]
    _ = G.degree u := G.card_neighborFinset_eq_degree u

/-- Handshaking identity for color `i`: the vertex sum of `colorIncidence` is twice the number of
edges colored `i`. -/
theorem sum_vertices_colorIncidence_eq_two_mul_ncard {V C : Type*} [Fintype V]
    {G : SimpleGraph V} (W : G.EdgeLabeling C) (i : C) :
    ∑ u : V, colorIncidence W u i = 2 * (W.labelGraph i).edgeSet.ncard := by
  classical
  have hdeg : ∑ u : V, colorIncidence W u i = ∑ u : V, (W.labelGraph i).degree u :=
    Finset.sum_congr rfl fun u _ ↦ colorIncidence_eq_degree W u i
  rw [hdeg, SimpleGraph.sum_degrees_eq_twice_card_edges, ← Set.ncard_coe_finset,
    SimpleGraph.coe_edgeFinset]

/-- The sum of `colorIncidence W u i` over all vertices `u` is even. -/
theorem even_sum_vertices_colorIncidence {V C : Type*} [Fintype V] {G : SimpleGraph V}
    (W : G.EdgeLabeling C) (i : C) :
    Even (∑ u : V, colorIncidence W u i) := by
  rw [sum_vertices_colorIncidence_eq_two_mul_ncard]
  exact even_two_mul _

/-- Post-composing `W` with an injective color map preserves `colorIncidence`. -/
theorem colorIncidence_compRight_of_injective {V C₁ C₂ : Type*} {G : SimpleGraph V}
    (W : G.EdgeLabeling C₁) {f : C₁ → C₂} (hf : Function.Injective f) (u : V) (i : C₁) :
    colorIncidence (W.compRight f) u (f i) = colorIncidence W u i := by
  rw [colorIncidence_def, colorIncidence_def]
  congr 1
  ext v
  simp [SimpleGraph.mem_neighborSet, SimpleGraph.EdgeLabeling.labelGraph_adj, hf.eq_iff]

/-- Post-composing `W` with a color equivalence preserves `colorIncidence`. -/
@[simp]
theorem colorIncidence_compRight_equiv {V C₁ C₂ : Type*} {G : SimpleGraph V}
    (W : G.EdgeLabeling C₁) (e : C₁ ≃ C₂) (u : V) (c : C₂) :
    colorIncidence (W.compRight e) u c = colorIncidence W u (e.symm c) := by
  conv_lhs => rw [← e.apply_symm_apply c]
  exact colorIncidence_compRight_of_injective W e.injective u (e.symm c)

/-- Pulling back `W` along a graph isomorphism transports `colorIncidence`. -/
@[simp]
theorem colorIncidence_pullback_iso {V₁ V₂ C : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (W : G₂.EdgeLabeling C) (φ : G₁ ≃g G₂) (u : V₁) (i : C) :
    colorIncidence (SimpleGraph.EdgeLabeling.pullback W φ.toHom) u i =
      colorIncidence W (φ u) i := by
  rw [colorIncidence_def, colorIncidence_def, ← Set.ncard_image_of_injective _ φ.injective]
  congr 1
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    simp only [SimpleGraph.mem_neighborSet, SimpleGraph.EdgeLabeling.labelGraph_adj] at hw ⊢
    exact ⟨φ.map_adj_iff.mpr hw.1, hw.2⟩
  · intro hv
    refine ⟨φ.symm v, ?_, φ.apply_symm_apply v⟩
    simp only [SimpleGraph.mem_neighborSet, SimpleGraph.EdgeLabeling.labelGraph_adj] at hv ⊢
    obtain ⟨huv, hcol⟩ := hv
    refine ⟨by simpa using φ.symm.toHom.map_adj huv, ?_⟩
    simpa [SimpleGraph.Hom.mapEdgeSet] using hcol

/-- Post-composing `W` with an injective color map preserves `colorDegree`. -/
theorem colorDegree_compRight_of_injective {V C₁ C₂ : Type*} {G : SimpleGraph V}
    (W : G.EdgeLabeling C₁) {f : C₁ → C₂} (hf : Function.Injective f) (u : V) :
    (W.compRight f).colorDegree u = W.colorDegree u := by
  rw [SimpleGraph.EdgeLabeling.colorDegree_def, SimpleGraph.EdgeLabeling.colorDegree_def,
    SimpleGraph.EdgeLabeling.incidentColorSet_compRight, Set.ncard_image_of_injective _ hf]

/-- Pulling back `W` along a graph isomorphism preserves `incidentColorSet`. -/
@[simp]
theorem incidentColorSet_pullback_iso {V₁ V₂ C : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (W : G₂.EdgeLabeling C) (φ : G₁ ≃g G₂) (u : V₁) :
    (SimpleGraph.EdgeLabeling.pullback W φ.toHom).incidentColorSet u =
      W.incidentColorSet (φ u) := by
  ext c
  refine ⟨fun hc ↦ W.incidentColorSet_pullback_hom_subset φ.toHom u hc, ?_⟩
  rintro ⟨v, huv, rfl⟩
  refine ⟨φ.symm v, by simpa using φ.symm.toHom.map_adj huv, ?_⟩
  simp [SimpleGraph.EdgeLabeling.get_eq, SimpleGraph.Hom.mapEdgeSet]

/-- Pulling back `W` along a graph isomorphism preserves `colorDegree`. -/
@[simp]
theorem colorDegree_pullback_iso {V₁ V₂ C : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (W : G₂.EdgeLabeling C) (φ : G₁ ≃g G₂) (u : V₁) :
    (SimpleGraph.EdgeLabeling.pullback W φ.toHom).colorDegree u = W.colorDegree (φ u) := by
  rw [SimpleGraph.EdgeLabeling.colorDegree_def, SimpleGraph.EdgeLabeling.colorDegree_def,
    incidentColorSet_pullback_iso]

/-! ### `(s, p)`-edge-colorings and equitable `(s, p)`-edge-colorings -/

/-- An edge labeling `W : G.EdgeLabeling C` is an `(s, p)`-edge-coloring of `G` if `C` has
cardinality `s`, every color in `C` appears on at least one edge of `G`, and every vertex of `G`
is incident to edges of `p` distinct colors. -/
def IsSPEdgeColoring {V C : Type*} (G : SimpleGraph V) (s p : ℕ) (W : G.EdgeLabeling C) : Prop :=
  Nat.card C = s ∧ (∀ i : C, (W.labelGraph i).edgeSet.Nonempty) ∧ (∀ u : V, W.colorDegree u = p)

/-- Definitional expansion of `IsSPEdgeColoring`. -/
theorem isSPEdgeColoring_def {V C : Type*} (G : SimpleGraph V) (s p : ℕ) (W : G.EdgeLabeling C) :
    IsSPEdgeColoring G s p W =
      (Nat.card C = s ∧ (∀ i : C, (W.labelGraph i).edgeSet.Nonempty) ∧
        (∀ u : V, W.colorDegree u = p)) := by rfl

/-- Characterization of `IsSPEdgeColoring`. -/
@[simp, grind =]
theorem isSPEdgeColoring_iff {V C : Type*} {G : SimpleGraph V} {s p : ℕ}
    {W : G.EdgeLabeling C} :
    IsSPEdgeColoring G s p W ↔
      Nat.card C = s ∧ (∀ i : C, (W.labelGraph i).edgeSet.Nonempty) ∧
        (∀ u : V, W.colorDegree u = p) := Iff.rfl

/-- Palette cardinality projection of `IsSPEdgeColoring`. -/
theorem IsSPEdgeColoring.natCard_eq {V C : Type*} {G : SimpleGraph V} {s p : ℕ}
    {W : G.EdgeLabeling C} (hW : IsSPEdgeColoring G s p W) : Nat.card C = s := hW.1

/-- `Fintype.card` projection of `IsSPEdgeColoring`. -/
theorem IsSPEdgeColoring.card_eq {V C : Type*} [Fintype C] {G : SimpleGraph V} {s p : ℕ}
    {W : G.EdgeLabeling C} (hW : IsSPEdgeColoring G s p W) : Fintype.card C = s := by
  simpa [Nat.card_eq_fintype_card] using hW.1

/-- Nonempty color-class projection of `IsSPEdgeColoring`. -/
theorem IsSPEdgeColoring.labelGraph_edgeSet_nonempty {V C : Type*} {G : SimpleGraph V} {s p : ℕ}
    {W : G.EdgeLabeling C} (hW : IsSPEdgeColoring G s p W) (i : C) :
    (W.labelGraph i).edgeSet.Nonempty := hW.2.1 i

/-- Every color in an `(s, p)`-edge-coloring appears on at least one adjacent pair of vertices. -/
theorem IsSPEdgeColoring.exists_adj_get_eq {V C : Type*} {G : SimpleGraph V} {s p : ℕ}
    {W : G.EdgeLabeling C} (hW : IsSPEdgeColoring G s p W) (i : C) :
    ∃ (u v : V) (h : G.Adj u v), W.get u v h = i := by
  obtain ⟨e, he⟩ := hW.labelGraph_edgeSet_nonempty i
  induction e using Sym2.inductionOn with
  | hf u v =>
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.EdgeLabeling.labelGraph_adj] at he
    exact ⟨u, v, he.1, he.2⟩

/-- Local color-degree projection of `IsSPEdgeColoring`. -/
theorem IsSPEdgeColoring.colorDegree_eq {V C : Type*} {G : SimpleGraph V} {s p : ℕ}
    {W : G.EdgeLabeling C} (hW : IsSPEdgeColoring G s p W) (u : V) :
    W.colorDegree u = p := hW.2.2 u

/-- Pulling back along a graph isomorphism preserves `IsSPEdgeColoring`. -/
theorem isSPEdgeColoring_pullback_iso_iff {V₁ V₂ C : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {s p : ℕ}
    (W : G₂.EdgeLabeling C) (φ : G₁ ≃g G₂) :
    IsSPEdgeColoring G₁ s p (SimpleGraph.EdgeLabeling.pullback W φ.toHom) ↔
      IsSPEdgeColoring G₂ s p W := by
  simp only [isSPEdgeColoring_iff, colorDegree_pullback_iso]
  refine and_congr_right fun _ ↦
    and_congr (forall_congr' fun i ↦ ⟨?_, ?_⟩)
      ⟨fun h u ↦ by simpa using h (φ.symm u), fun h u ↦ h (φ u)⟩
  · rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | hf u v =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.EdgeLabeling.labelGraph_adj] at he
      exact ⟨s(φ u, φ v), (SimpleGraph.EdgeLabeling.labelGraph_adj (φ u) (φ v)).mpr
        ⟨φ.map_adj_iff.mpr he.1, he.2⟩⟩
  · rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | hf u v =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.EdgeLabeling.labelGraph_adj] at he
      refine ⟨s(φ.symm u, φ.symm v),
        (SimpleGraph.EdgeLabeling.labelGraph_adj (φ.symm u) (φ.symm v)).mpr
          ⟨φ.symm.toHom.map_adj he.1, ?_⟩⟩
      simpa [SimpleGraph.Hom.mapEdgeSet] using he.2

/-- Post-composing with a color equivalence preserves `IsSPEdgeColoring`. -/
theorem isSPEdgeColoring_compRight_equiv_iff {V C₁ C₂ : Type*}
    {G : SimpleGraph V} {s p : ℕ} (W : G.EdgeLabeling C₁) (e : C₁ ≃ C₂) :
    IsSPEdgeColoring G s p (W.compRight e) ↔ IsSPEdgeColoring G s p W := by
  simp only [isSPEdgeColoring_iff, Nat.card_congr e.symm,
    colorDegree_compRight_of_injective W e.injective]
  refine and_congr_right fun _ ↦ and_congr ⟨fun h i ↦ ?_, fun h c ↦ ?_⟩ Iff.rfl
  · obtain ⟨edge, hedge⟩ := h (e i)
    induction edge using Sym2.inductionOn with
    | hf u v =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.EdgeLabeling.labelGraph_adj] at hedge
      exact ⟨s(u, v), (SimpleGraph.EdgeLabeling.labelGraph_adj u v).mpr
        ⟨hedge.1, e.injective hedge.2⟩⟩
  · obtain ⟨edge, hedge⟩ := h (e.symm c)
    induction edge using Sym2.inductionOn with
    | hf u v =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.EdgeLabeling.labelGraph_adj] at hedge
      refine ⟨s(u, v), (SimpleGraph.EdgeLabeling.labelGraph_adj u v).mpr ⟨hedge.1, ?_⟩⟩
      simp [hedge.2]

/-- An `(s, p)`-edge-coloring `W` of `G` is equitable if at every vertex `u`, the incidence counts
of any two colors appearing at `u` differ by at most `1`. -/
def IsEquitableSPEdgeColoring {V C : Type*} (G : SimpleGraph V) (s p : ℕ)
    (W : G.EdgeLabeling C) : Prop :=
  IsSPEdgeColoring G s p W ∧
    ∀ u : V, ∀ i ∈ W.incidentColorSet u, ∀ j ∈ W.incidentColorSet u,
      colorIncidence W u i ≤ colorIncidence W u j + 1

/-- Definitional expansion of `IsEquitableSPEdgeColoring`. -/
theorem isEquitableSPEdgeColoring_def {V C : Type*} (G : SimpleGraph V) (s p : ℕ)
    (W : G.EdgeLabeling C) :
    IsEquitableSPEdgeColoring G s p W =
      (IsSPEdgeColoring G s p W ∧
        ∀ u : V, ∀ i ∈ W.incidentColorSet u, ∀ j ∈ W.incidentColorSet u,
          colorIncidence W u i ≤ colorIncidence W u j + 1) := by rfl

/-- Characterization of `IsEquitableSPEdgeColoring`. -/
@[simp, grind =]
theorem isEquitableSPEdgeColoring_iff {V C : Type*} {G : SimpleGraph V} {s p : ℕ}
    {W : G.EdgeLabeling C} :
    IsEquitableSPEdgeColoring G s p W ↔
      IsSPEdgeColoring G s p W ∧
        ∀ u : V, ∀ i ∈ W.incidentColorSet u, ∀ j ∈ W.incidentColorSet u,
          colorIncidence W u i ≤ colorIncidence W u j + 1 := Iff.rfl

/-- Underlying `(s, p)`-edge-coloring of an equitable `(s, p)`-edge-coloring. -/
theorem IsEquitableSPEdgeColoring.isSPEdgeColoring {V C : Type*} {G : SimpleGraph V} {s p : ℕ}
    {W : G.EdgeLabeling C} (hW : IsEquitableSPEdgeColoring G s p W) :
    IsSPEdgeColoring G s p W := hW.1

/-- Palette cardinality projection of `IsEquitableSPEdgeColoring`. -/
theorem IsEquitableSPEdgeColoring.natCard_eq {V C : Type*} {G : SimpleGraph V} {s p : ℕ}
    {W : G.EdgeLabeling C} (hW : IsEquitableSPEdgeColoring G s p W) : Nat.card C = s :=
  hW.1.natCard_eq

/-- `Fintype.card` projection of `IsEquitableSPEdgeColoring`. -/
theorem IsEquitableSPEdgeColoring.card_eq {V C : Type*} [Fintype C] {G : SimpleGraph V} {s p : ℕ}
    {W : G.EdgeLabeling C} (hW : IsEquitableSPEdgeColoring G s p W) : Fintype.card C = s :=
  hW.1.card_eq

/-- Nonempty color-class projection of `IsEquitableSPEdgeColoring`. -/
theorem IsEquitableSPEdgeColoring.labelGraph_edgeSet_nonempty {V C : Type*} {G : SimpleGraph V}
    {s p : ℕ} {W : G.EdgeLabeling C} (hW : IsEquitableSPEdgeColoring G s p W) (i : C) :
    (W.labelGraph i).edgeSet.Nonempty := hW.1.labelGraph_edgeSet_nonempty i

/-- Local color-degree projection of `IsEquitableSPEdgeColoring`. -/
theorem IsEquitableSPEdgeColoring.colorDegree_eq {V C : Type*} {G : SimpleGraph V} {s p : ℕ}
    {W : G.EdgeLabeling C} (hW : IsEquitableSPEdgeColoring G s p W) (u : V) :
    W.colorDegree u = p := hW.1.colorDegree_eq u

/-- Incidence balance projection of `IsEquitableSPEdgeColoring`. -/
theorem IsEquitableSPEdgeColoring.colorIncidence_le_add_one {V C : Type*} {G : SimpleGraph V}
    {s p : ℕ} {W : G.EdgeLabeling C} (hW : IsEquitableSPEdgeColoring G s p W) (u : V)
    {i j : C} (hi : i ∈ W.incidentColorSet u) (hj : j ∈ W.incidentColorSet u) :
    colorIncidence W u i ≤ colorIncidence W u j + 1 := hW.2 u i hi j hj

/-- Equivalence of `IsEquitableSPEdgeColoring` with the integer absolute-difference bound
`|(colorIncidence W u i : ℤ) - (colorIncidence W u j : ℤ)| ≤ 1` on incident colors. -/
theorem isEquitableSPEdgeColoring_iff_abs_sub_le_one {V C : Type*} (G : SimpleGraph V)
    (s p : ℕ) (W : G.EdgeLabeling C) :
    IsEquitableSPEdgeColoring G s p W ↔
      IsSPEdgeColoring G s p W ∧
        ∀ u : V, ∀ i ∈ W.incidentColorSet u, ∀ j ∈ W.incidentColorSet u,
          |(colorIncidence W u i : ℤ) - (colorIncidence W u j : ℤ)| ≤ 1 := by
  rw [isEquitableSPEdgeColoring_iff]
  refine and_congr_right fun _ ↦ ⟨fun h u i hi j hj ↦ ?_, fun h u i hi j hj ↦ ?_⟩
  · have h1 := h u i hi j hj
    have h2 := h u j hj i hi
    rw [abs_le]; omega
  · have habs := h u i hi j hj
    rw [abs_le] at habs; omega

/-- Pulling back along a graph isomorphism preserves `IsEquitableSPEdgeColoring`. -/
theorem isEquitableSPEdgeColoring_pullback_iso_iff {V₁ V₂ C : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {s p : ℕ}
    (W : G₂.EdgeLabeling C) (φ : G₁ ≃g G₂) :
    IsEquitableSPEdgeColoring G₁ s p (SimpleGraph.EdgeLabeling.pullback W φ.toHom) ↔
      IsEquitableSPEdgeColoring G₂ s p W := by
  rw [isEquitableSPEdgeColoring_iff, isEquitableSPEdgeColoring_iff,
    isSPEdgeColoring_pullback_iso_iff W φ]
  refine and_congr_right fun _ ↦ ⟨fun h u i hi j hj ↦ ?_, fun h u i hi j hj ↦ ?_⟩
  · have h' := h (φ.symm u) i (by simpa [incidentColorSet_pullback_iso] using hi)
      j (by simpa [incidentColorSet_pullback_iso] using hj)
    simpa [colorIncidence_pullback_iso] using h'
  · rw [incidentColorSet_pullback_iso] at hi hj
    simpa [colorIncidence_pullback_iso] using h (φ u) i hi j hj

/-- Post-composing with a color equivalence preserves `IsEquitableSPEdgeColoring`. -/
theorem isEquitableSPEdgeColoring_compRight_equiv_iff {V C₁ C₂ : Type*}
    {G : SimpleGraph V} {s p : ℕ} (W : G.EdgeLabeling C₁) (e : C₁ ≃ C₂) :
    IsEquitableSPEdgeColoring G s p (W.compRight e) ↔ IsEquitableSPEdgeColoring G s p W := by
  rw [isEquitableSPEdgeColoring_iff, isEquitableSPEdgeColoring_iff,
    isSPEdgeColoring_compRight_equiv_iff W e]
  refine and_congr_right fun _ ↦ ⟨fun h u i hi j hj ↦ ?_, fun h u i hi j hj ↦ ?_⟩
  · simpa using h u (e i) (by simp [hi]) (e j) (by simp [hj])
  · simp only [SimpleGraph.EdgeLabeling.incidentColorSet_compRight, Set.mem_image] at hi hj
    obtain ⟨i', hi', rfl⟩ := hi
    obtain ⟨j', hj', rfl⟩ := hj
    simpa using h u i' hi' j' hj'

/-- Invariance of `IsEquitableSPEdgeColoring` under graph isomorphism and color bijection. -/
theorem IsEquitableSPEdgeColoring.congr {V₁ V₂ C₁ C₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {s p : ℕ}
    {W₁ : G₁.EdgeLabeling C₁} {W₂ : G₂.EdgeLabeling C₂}
    (φ : G₁ ≃g G₂) (e : C₁ ≃ C₂)
    (hW : SimpleGraph.EdgeLabeling.pullback W₂ φ.toHom = W₁.compRight e) :
    IsEquitableSPEdgeColoring G₁ s p W₁ ↔ IsEquitableSPEdgeColoring G₂ s p W₂ := by
  rw [← isEquitableSPEdgeColoring_compRight_equiv_iff W₁ e, ← hW,
    isEquitableSPEdgeColoring_pullback_iso_iff W₂ φ]

/-- Builder criterion for equitable `(2t + 1, 2t)`-edge-colorings of `K_{2tb + 1}`: if at every
vertex `u`, one color has incidence `0` and all other `2t` colors have odd incidence `b ≥ 1`, then
`W` is an equitable `(2t + 1, 2t)`-edge-coloring of `⊤`. -/
theorem isEquitableSPEdgeColoring_top_of_missing_one_const {V C : Type*} [Fintype V] [Fintype C]
    {t b : ℕ} (ht : 1 ≤ t) (hb : 1 ≤ b) (hb_odd : Odd b)
    (hV : Fintype.card V = 2 * t * b + 1) (hC : Fintype.card C = 2 * t + 1)
    (W : SimpleGraph.TopEdgeLabeling V C)
    (hmissing : ∀ u : V, ∃ c₀ : C,
      colorIncidence W u c₀ = 0 ∧ ∀ i : C, i ≠ c₀ → colorIncidence W u i = b) :
    IsEquitableSPEdgeColoring (⊤ : SimpleGraph V) (2 * t + 1) (2 * t) W := by
  refine ⟨⟨by rw [Nat.card_eq_fintype_card, hC], ?_, ?_⟩, ?_⟩
  · intro i
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hall_zero : ∀ u : V, colorIncidence W u i = 0 := fun u ↦ by
      rw [colorIncidence_eq_zero_iff,
        SimpleGraph.EdgeLabeling.mem_incidentColorSet_iff_labelGraph_adj]
      rintro ⟨v, hadj⟩
      have hmem : s(u, v) ∈ (W.labelGraph i).edgeSet := hadj
      rw [hemp] at hmem
      exact hmem
    obtain ⟨j, hji⟩ := Fintype.exists_ne_of_one_lt_card (by omega) i
    have hall_b : ∀ u : V, colorIncidence W u j = b := fun u ↦ by
      obtain ⟨c₀, _, hc₀_other⟩ := hmissing u
      have hic₀ : i = c₀ := by
        by_contra hne
        have := hc₀_other i hne; have := hall_zero u; omega
      exact hc₀_other j (hic₀ ▸ hji)
    have hsum : ∑ u : V, colorIncidence W u j = (2 * t * b + 1) * b := by simp [hall_b, hV]
    have hodd : Odd (∑ u : V, colorIncidence W u j) :=
      hsum ▸ Odd.mul ⟨t * b, by ring⟩ hb_odd
    exact (Nat.not_even_iff_odd.mpr hodd) (even_sum_vertices_colorIncidence W j)
  · intro u
    obtain ⟨c₀, hc₀_zero, hc₀_other⟩ := hmissing u
    have hset : W.incidentColorSet u = ({c₀}ᶜ : Set C) := by
      ext i
      rw [← colorIncidence_pos_iff, Set.mem_compl_iff, Set.mem_singleton_iff]
      exact ⟨fun hpos heq ↦ by subst heq; omega, fun hne ↦ by rw [hc₀_other i hne]; omega⟩
    rw [SimpleGraph.EdgeLabeling.colorDegree_def, hset]
    have hcompl := Set.ncard_add_ncard_compl ({c₀} : Set C)
    rw [Set.ncard_singleton, Nat.card_eq_fintype_card, hC] at hcompl; omega
  · intro u i hi j hj
    obtain ⟨c₀, hc₀_zero, hc₀_other⟩ := hmissing u
    rw [← colorIncidence_pos_iff] at hi hj
    rw [hc₀_other i (fun h ↦ by subst h; omega), hc₀_other j (fun h ↦ by subst h; omega)]
    omega

/-! ### Equitable chromatic index -/

/-- The equitable `p`-chromatic index `χ'_p(K_n)`, defined as the smallest `s` for which `K_n`
admits an equitable `(s, p)`-edge-coloring. -/
noncomputable def equitableChromaticIndex (p n : ℕ) : ℕ :=
  sInf {s : ℕ | ∃ W : SimpleGraph.TopEdgeLabeling (Fin n) (Fin s),
    IsEquitableSPEdgeColoring ⊤ s p W}

/-- Definitional expansion of `equitableChromaticIndex`. -/
theorem equitableChromaticIndex_def (p n : ℕ) :
    equitableChromaticIndex p n =
      sInf {s : ℕ | ∃ W : SimpleGraph.TopEdgeLabeling (Fin n) (Fin s),
        IsEquitableSPEdgeColoring ⊤ s p W} := by rfl

/-- Any equitable `(s, p)`-edge-coloring of `K_n` upper-bounds `equitableChromaticIndex p n`. -/
theorem equitableChromaticIndex_le_of_exists {p n s : ℕ}
    (h : ∃ W : SimpleGraph.TopEdgeLabeling (Fin n) (Fin s),
      IsEquitableSPEdgeColoring ⊤ s p W) :
    equitableChromaticIndex p n ≤ s :=
  Nat.sInf_le h

/-- Lower bound criterion for `equitableChromaticIndex p n` when at least one equitable
`(s, p)`-edge-coloring of `K_n` exists. -/
theorem le_equitableChromaticIndex_of_forall {p n b : ℕ}
    (hne : ∃ s : ℕ, ∃ W : SimpleGraph.TopEdgeLabeling (Fin n) (Fin s),
      IsEquitableSPEdgeColoring ⊤ s p W)
    (hlb : ∀ s : ℕ,
      (∃ W : SimpleGraph.TopEdgeLabeling (Fin n) (Fin s),
        IsEquitableSPEdgeColoring ⊤ s p W) → b ≤ s) :
    b ≤ equitableChromaticIndex p n :=
  le_csInf hne fun s hs ↦ hlb s hs

/-! ### Missing colors and unique missing color in `(p + 1, p)`-edge-colorings -/

/-- Color `i` is missing at vertex `u` under `W` if no edge incident to `u` has color `i`. -/
def IsMissingColor {V C : Type*} {G : SimpleGraph V} (W : G.EdgeLabeling C) (u : V)
    (i : C) : Prop :=
  i ∉ W.incidentColorSet u

/-- Definitional expansion of `IsMissingColor`. -/
theorem isMissingColor_def {V C : Type*} {G : SimpleGraph V} (W : G.EdgeLabeling C) (u : V)
    (i : C) :
    IsMissingColor W u i = (i ∉ W.incidentColorSet u) := by rfl

/-- Characterization of `IsMissingColor`. -/
@[simp, grind =]
theorem isMissingColor_iff {V C : Type*} {G : SimpleGraph V} {W : G.EdgeLabeling C}
    {u : V} {i : C} :
    IsMissingColor W u i ↔ i ∉ W.incidentColorSet u := Iff.rfl

/-- On a finite vertex type, `IsMissingColor W u i` holds iff `colorIncidence W u i = 0`. -/
theorem isMissingColor_iff_colorIncidence_eq_zero {V C : Type*} [Finite V] {G : SimpleGraph V}
    {W : G.EdgeLabeling C} {u : V} {i : C} :
    IsMissingColor W u i ↔ colorIncidence W u i = 0 :=
  colorIncidence_eq_zero_iff.symm

/-- In any `(p + 1, p)`-edge-coloring of `G`, every vertex is missing a unique color. -/
theorem IsSPEdgeColoring.existsUnique_isMissingColor {V C : Type*} {G : SimpleGraph V} {p : ℕ}
    {W : G.EdgeLabeling C} (hW : IsSPEdgeColoring G (p + 1) p W) (v : V) :
    ∃! i : C, IsMissingColor W v i := by
  have hcard : Nat.card C = p + 1 := hW.natCard_eq
  have : Finite C := Nat.finite_of_card_ne_zero (by omega)
  have hcompl := Set.ncard_add_ncard_compl (W.incidentColorSet v)
  have hdeg : (W.incidentColorSet v).ncard = p := hW.colorDegree_eq v
  obtain ⟨c, hc⟩ := Set.ncard_eq_one.mp (by omega : (W.incidentColorSet v)ᶜ.ncard = 1)
  have hc_mem : c ∈ (W.incidentColorSet v)ᶜ := hc ▸ Set.mem_singleton c
  refine ⟨c, hc_mem, fun i hi ↦ ?_⟩
  have hmem : i ∈ (W.incidentColorSet v)ᶜ := hi
  rwa [hc, Set.mem_singleton_iff] at hmem

/-- In any equitable `(p + 1, p)`-edge-coloring of `G`, every vertex is missing a unique color. -/
theorem existsUnique_isMissingColor {V C : Type*} {G : SimpleGraph V} {p : ℕ}
    {W : G.EdgeLabeling C} (hW : IsEquitableSPEdgeColoring G (p + 1) p W) (v : V) :
    ∃! i : C, IsMissingColor W v i :=
  hW.isSPEdgeColoring.existsUnique_isMissingColor v

/-- The unique color missing at vertex `v` in an equitable `(p + 1, p)`-edge-coloring `W`. -/
noncomputable def missingColorOf {V C : Type*} {G : SimpleGraph V} {p : ℕ}
    {W : G.EdgeLabeling C} (hW : IsEquitableSPEdgeColoring G (p + 1) p W) (v : V) : C :=
  (existsUnique_isMissingColor hW v).choose

/-- Definitional expansion of `missingColorOf`. -/
theorem missingColorOf_def {V C : Type*} {G : SimpleGraph V} {p : ℕ}
    {W : G.EdgeLabeling C} (hW : IsEquitableSPEdgeColoring G (p + 1) p W) (v : V) :
    missingColorOf hW v = (existsUnique_isMissingColor hW v).choose := by rfl

/-- `missingColorOf hW v` is missing at vertex `v`. -/
theorem isMissingColor_missingColorOf {V C : Type*} {G : SimpleGraph V} {p : ℕ}
    {W : G.EdgeLabeling C} (hW : IsEquitableSPEdgeColoring G (p + 1) p W) (v : V) :
    IsMissingColor W v (missingColorOf hW v) :=
  (existsUnique_isMissingColor hW v).choose_spec.1

/-- No edge incident to `v` receives color `missingColorOf hW v`. -/
@[simp]
theorem get_ne_missingColorOf {V C : Type*} {G : SimpleGraph V} {p : ℕ}
    {W : G.EdgeLabeling C} (hW : IsEquitableSPEdgeColoring G (p + 1) p W) {v u : V}
    (h : G.Adj v u) :
    W.get v u h ≠ missingColorOf hW v :=
  fun heq ↦ isMissingColor_missingColorOf hW v ⟨u, h, heq⟩

/-- Symmetric `Ne` form of `get_ne_missingColorOf`. -/
@[simp]
theorem missingColorOf_ne_get {V C : Type*} {G : SimpleGraph V} {p : ℕ}
    {W : G.EdgeLabeling C} (hW : IsEquitableSPEdgeColoring G (p + 1) p W) {v u : V}
    (h : G.Adj v u) :
    missingColorOf hW v ≠ W.get v u h :=
  (get_ne_missingColorOf hW h).symm

/-- On a finite vertex type, `missingColorOf hW v` has zero incidence at `v`. -/
@[simp]
theorem colorIncidence_missingColorOf {V C : Type*} [Finite V] {G : SimpleGraph V} {p : ℕ}
    {W : G.EdgeLabeling C} (hW : IsEquitableSPEdgeColoring G (p + 1) p W) (v : V) :
    colorIncidence W v (missingColorOf hW v) = 0 :=
  colorIncidence_eq_zero_iff.mpr (isMissingColor_missingColorOf hW v)

/-- Uniqueness of `missingColorOf`: any color missing at `v` equals `missingColorOf hW v`. -/
theorem eq_missingColorOf_of_isMissingColor {V C : Type*} {G : SimpleGraph V} {p : ℕ}
    {W : G.EdgeLabeling C} (hW : IsEquitableSPEdgeColoring G (p + 1) p W) {v : V} {i : C}
    (hi : IsMissingColor W v i) :
    i = missingColorOf hW v :=
  (existsUnique_isMissingColor hW v).choose_spec.2 i hi

/-- Color `i` is missing at `v` iff `i = missingColorOf hW v`. -/
theorem isMissingColor_iff_eq_missingColorOf {V C : Type*} {G : SimpleGraph V} {p : ℕ}
    {W : G.EdgeLabeling C} (hW : IsEquitableSPEdgeColoring G (p + 1) p W) (v : V) (i : C) :
    IsMissingColor W v i ↔ i = missingColorOf hW v :=
  ⟨eq_missingColorOf_of_isMissingColor hW, fun h ↦ h ▸ isMissingColor_missingColorOf hW v⟩

/-- Color `i` belongs to `W.incidentColorSet v` iff `i ≠ missingColorOf hW v`. -/
theorem mem_incidentColorSet_iff_ne_missingColorOf {V C : Type*} {G : SimpleGraph V} {p : ℕ}
    {W : G.EdgeLabeling C} (hW : IsEquitableSPEdgeColoring G (p + 1) p W) (v : V) (i : C) :
    i ∈ W.incidentColorSet v ↔ i ≠ missingColorOf hW v := by
  rw [← not_iff_not, ← isMissingColor_iff, isMissingColor_iff_eq_missingColorOf, not_not]

/-! ### Exact color incidence and `K_7` counterexamples -/

/-- In any equitable `(2t + 1, 2t)`-edge-coloring `W` of `K_{2tb + 1}`, every color `i` appearing
at vertex `u` has incidence `colorIncidence W u i = b`. -/
theorem colorIncidence_eq_b_of_isEquitableSPEdgeColoring {V C : Type*} [Fintype V]
    {t b : ℕ} (hV : Fintype.card V = 2 * t * b + 1)
    {W : SimpleGraph.TopEdgeLabeling V C}
    (hW : IsEquitableSPEdgeColoring (⊤ : SimpleGraph V) (2 * t + 1) (2 * t) W)
    (u : V) {i : C} (hi : i ∈ W.incidentColorSet u) :
    colorIncidence W u i = b := by
  classical
  have hcardC : Nat.card C = 2 * t + 1 := hW.natCard_eq
  have : Finite C := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype C := Fintype.ofFinite C
  let S : Finset C := (Set.toFinite (W.incidentColorSet u)).toFinset
  have hmemS : ∀ c : C, c ∈ S ↔ c ∈ W.incidentColorSet u := fun c ↦
    (Set.toFinite (W.incidentColorSet u)).mem_toFinset
  have hcardS : S.card = 2 * t := by
    have hdeg := hW.colorDegree_eq u
    rwa [SimpleGraph.EdgeLabeling.colorDegree_def,
      Set.ncard_eq_toFinset_card _ (Set.toFinite _)] at hdeg
  have hsumS : ∑ c ∈ S, colorIncidence W u c = 2 * t * b := by
    have htot := (sum_colorIncidence_eq_degree W u).trans (SimpleGraph.IsRegularOfDegree.top u)
    rw [hV] at htot
    have hsplit : ∑ c : C, colorIncidence W u c = ∑ c ∈ S, colorIncidence W u c :=
      (Finset.sum_subset (Finset.subset_univ S) fun c _ hcS ↦
        colorIncidence_eq_zero_iff.mpr ((hmemS c).not.mp hcS)).symm
    omega
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hall_le : ∀ c ∈ S, colorIncidence W u c ≤ b := fun c hcS ↦ by
      have hbal := hW.colorIncidence_le_add_one u ((hmemS c).mp hcS) hi; omega
    have hsum_lt := Finset.sum_lt_sum hall_le ⟨i, (hmemS i).mpr hi, hlt⟩
    rw [Finset.sum_const, smul_eq_mul, hcardS] at hsum_lt; omega
  · have hall_ge : ∀ c ∈ S, b ≤ colorIncidence W u c := fun c hcS ↦ by
      have hbal := hW.colorIncidence_le_add_one u hi ((hmemS c).mp hcS); omega
    have hsum_gt := Finset.sum_lt_sum hall_ge ⟨i, (hmemS i).mpr hi, hgt⟩
    rw [Finset.sum_const, smul_eq_mul, hcardS] at hsum_gt; omega

/-- Piecewise formula for `colorIncidence W u i` on `K_{2tb + 1}` depending on whether `i` is
missing at `u`. -/
theorem colorIncidence_eq_ite_isMissingColor {V C : Type*} [Fintype V]
    {t b : ℕ} (hV : Fintype.card V = 2 * t * b + 1)
    {W : SimpleGraph.TopEdgeLabeling V C}
    (hW : IsEquitableSPEdgeColoring (⊤ : SimpleGraph V) (2 * t + 1) (2 * t) W)
    (u : V) (i : C) [Decidable (IsMissingColor W u i)] :
    colorIncidence W u i = if IsMissingColor W u i then 0 else b := by
  split_ifs with hmiss
  · exact colorIncidence_eq_zero_iff.mpr hmiss
  · exact colorIncidence_eq_b_of_isEquitableSPEdgeColoring hV hW u (not_not.mp hmiss)

/-- In any equitable `(2t + 1, 2t)`-edge-coloring `W` of `K_{4tx + 2t + 1}` (`t ≥ 1`), every
incident color `i ∈ W.incidentColorSet u` at `u` has incidence `(Fintype.card V - 1) / (2 * t)`
and `2 * x + 1`. -/
theorem colorIncidence_eq_of_isEquitableSPEdgeColoring {V C : Type*} [Fintype V]
    {t : ℕ} (ht : 1 ≤ t) (x : ℕ) (hV : Fintype.card V = 4 * t * x + 2 * t + 1)
    {W : SimpleGraph.TopEdgeLabeling V C}
    (hW : IsEquitableSPEdgeColoring (⊤ : SimpleGraph V) (2 * t + 1) (2 * t) W)
    (u : V) {i : C} (hi : i ∈ W.incidentColorSet u) :
    colorIncidence W u i = (Fintype.card V - 1) / (2 * t) ∧
      colorIncidence W u i = 2 * x + 1 := by
  have hV' : Fintype.card V = 2 * t * (2 * x + 1) + 1 := hV.trans (by ring)
  have hb := colorIncidence_eq_b_of_isEquitableSPEdgeColoring hV' hW u hi
  have hdiv : (Fintype.card V - 1) / (2 * t) = 2 * x + 1 := by
    rw [hV', Nat.add_sub_cancel, show 2 * t * (2 * x + 1) = (2 * x + 1) * (2 * t) by ring,
      Nat.mul_div_cancel _ (by omega)]
  exact ⟨hb.trans hdiv.symm, hb⟩

private lemma colorIncidence_mk_fin {n s : ℕ} (f : Fin n → Fin n → Fin s)
    (hsymm : ∀ u v, f v u = f u v) (u : Fin n) (c : Fin s) :
    colorIncidence (G := (⊤ : SimpleGraph (Fin n)))
      (SimpleGraph.EdgeLabeling.mk (fun x y _ ↦ f x y) (fun x y _ ↦ hsymm x y)) u c =
      ((Finset.univ : Finset (Fin n)).filter fun v ↦ u ≠ v ∧ f u v = c).card := by
  let W : SimpleGraph.TopEdgeLabeling (Fin n) (Fin s) :=
    SimpleGraph.EdgeLabeling.mk (fun x y _ ↦ f x y) (fun x y _ ↦ hsymm x y)
  have hset : (W.labelGraph c).neighborSet u =
      (((Finset.univ : Finset (Fin n)).filter fun v ↦ u ≠ v ∧ f u v = c) : Set (Fin n)) := by
    ext v
    simp [SimpleGraph.mem_neighborSet, W, SimpleGraph.EdgeLabeling.get_mk]
  rw [colorIncidence_def, hset, Set.ncard_coe_finset]

private lemma colorDegree_mk_fin {n s : ℕ} (f : Fin n → Fin n → Fin s)
    (hsymm : ∀ u v, f v u = f u v) (u : Fin n) :
    (SimpleGraph.EdgeLabeling.mk (G := (⊤ : SimpleGraph (Fin n)))
      (fun x y _ ↦ f x y) (fun x y _ ↦ hsymm x y)).colorDegree u =
      ((Finset.univ : Finset (Fin s)).filter fun c ↦
        ∃ v : Fin n, u ≠ v ∧ f u v = c).card := by
  let W : SimpleGraph.TopEdgeLabeling (Fin n) (Fin s) :=
    SimpleGraph.EdgeLabeling.mk (fun x y _ ↦ f x y) (fun x y _ ↦ hsymm x y)
  have hset : W.incidentColorSet u =
      (((Finset.univ : Finset (Fin s)).filter fun c ↦
        ∃ v : Fin n, u ≠ v ∧ f u v = c) : Set (Fin s)) := by
    ext c
    simp [W, SimpleGraph.EdgeLabeling.get_mk]
  rw [SimpleGraph.EdgeLabeling.colorDegree_def, hset, Set.ncard_coe_finset]

private def k7NotEquitableFun (u v : Fin 7) : Fin 3 :=
  if u.1 < 3 ∧ v.1 < 3 then 0
  else if (u.1 = 0 ∨ 3 ≤ u.1) ∧ (v.1 = 0 ∨ 3 ≤ v.1) then 1
  else 2

/-- Genuine `K_7` (`t = 1`, `x = 1`, `n = 7`) counterexample when the equitability hypothesis is
omitted: there exists a `(3, 2)`-edge-coloring `W` of `K_7` and an incident color `0` at vertex `0`
whose incidence is `2 ≠ 2 * 1 + 1`. -/
theorem counterexample_bobservation_not_equitable :
    ∃ W : SimpleGraph.TopEdgeLabeling (Fin 7) (Fin 3),
      IsSPEdgeColoring (⊤ : SimpleGraph (Fin 7)) 3 2 W ∧
        (0 : Fin 3) ∈ W.incidentColorSet 0 ∧
        colorIncidence W 0 0 ≠ 2 * 1 + 1 := by
  have hsymm : ∀ u v : Fin 7, k7NotEquitableFun v u = k7NotEquitableFun u v := by decide
  let W : SimpleGraph.TopEdgeLabeling (Fin 7) (Fin 3) :=
    SimpleGraph.EdgeLabeling.mk (fun x y _ ↦ k7NotEquitableFun x y) (fun x y _ ↦ hsymm x y)
  have hex : ∀ i : Fin 3, ∃ u v : Fin 7, u ≠ v ∧ k7NotEquitableFun u v = i := by decide
  have hdeg : ∀ u : Fin 7,
      ((Finset.univ : Finset (Fin 3)).filter fun c ↦
        ∃ v : Fin 7, u ≠ v ∧ k7NotEquitableFun u v = c).card = 2 := by decide
  have h00 : ((Finset.univ : Finset (Fin 7)).filter fun v ↦
      (0 : Fin 7) ≠ v ∧ k7NotEquitableFun 0 v = 0).card = 2 := by decide
  refine ⟨W, ⟨by simp, fun i ↦ ?_, fun u ↦ ?_⟩, ⟨1, by decide, rfl⟩, ?_⟩
  · obtain ⟨u, v, huv, hcol⟩ := hex i
    exact ⟨s(u, v), (SimpleGraph.TopEdgeLabeling.labelGraph_adj u v).mpr ⟨huv, hcol⟩⟩
  · exact (colorDegree_mk_fin k7NotEquitableFun hsymm u).trans (hdeg u)
  · rw [colorIncidence_mk_fin k7NotEquitableFun hsymm 0 0, h00]; decide

private def k7EquitableFun (u v : Fin 7) : Fin 3 :=
  if u.1 ≤ 3 ∧ v.1 ≤ 3 then 0
  else if (u.1 = 0 ∨ 4 ≤ u.1) ∧ (v.1 = 0 ∨ 4 ≤ v.1) then 1
  else 2

/-- Genuine `K_7` (`t = 1`, `x = 1`, `n = 7`) counterexample when `i ∈ C` is not restricted to
`W.incidentColorSet u`: there exists an equitable `(3, 2)`-edge-coloring `W` of `K_7` for which
the missing color `2` at vertex `0` has `colorIncidence W 0 2 = 0 ≠ 2 * 1 + 1`. -/
theorem counterexample_bobservation_missing_color :
    ∃ W : SimpleGraph.TopEdgeLabeling (Fin 7) (Fin 3),
      IsEquitableSPEdgeColoring (⊤ : SimpleGraph (Fin 7)) 3 2 W ∧
        colorIncidence W 0 2 = 0 ∧
        colorIncidence W 0 2 ≠ 2 * 1 + 1 := by
  have hsymm : ∀ u v : Fin 7, k7EquitableFun v u = k7EquitableFun u v := by decide
  let W : SimpleGraph.TopEdgeLabeling (Fin 7) (Fin 3) :=
    SimpleGraph.EdgeLabeling.mk (fun x y _ ↦ k7EquitableFun x y) (fun x y _ ↦ hsymm x y)
  have hmiss : ∀ u : Fin 7, ∃ c₀ : Fin 3,
      ((Finset.univ : Finset (Fin 7)).filter fun v ↦ u ≠ v ∧ k7EquitableFun u v = c₀).card = 0 ∧
      ∀ i : Fin 3, i ≠ c₀ →
        ((Finset.univ : Finset (Fin 7)).filter fun v ↦
          u ≠ v ∧ k7EquitableFun u v = i).card = 3 := by decide
  have h02 : ((Finset.univ : Finset (Fin 7)).filter fun v ↦
      (0 : Fin 7) ≠ v ∧ k7EquitableFun 0 v = 2).card = 0 := by decide
  have hW : IsEquitableSPEdgeColoring (⊤ : SimpleGraph (Fin 7)) (2 * 1 + 1) (2 * 1) W := by
    refine isEquitableSPEdgeColoring_top_of_missing_one_const (t := 1) (b := 3) le_rfl
      (by omega) ⟨1, rfl⟩ (by simp) (by simp) W fun u ↦ ?_
    obtain ⟨c₀, hc₀, hother⟩ := hmiss u
    exact ⟨c₀, (colorIncidence_mk_fin k7EquitableFun hsymm u c₀).trans hc₀, fun i hi ↦
      (colorIncidence_mk_fin k7EquitableFun hsymm u i).trans (hother i hi)⟩
  have hinc02 : colorIncidence W 0 2 = 0 :=
    (colorIncidence_mk_fin k7EquitableFun hsymm 0 2).trans h02
  exact ⟨W, hW, hinc02, by omega⟩

/-! ### Color vertex counts and sorted color vector -/

/-- Number of vertices `u` of `G` incident with at least one edge of color `i` under `W`. -/
noncomputable def colorVertexCount {V C : Type*} {G : SimpleGraph V} (W : G.EdgeLabeling C)
    (i : C) : ℕ :=
  {u : V | i ∈ W.incidentColorSet u}.ncard

/-- Definitional expansion of `colorVertexCount`. -/
theorem colorVertexCount_def {V C : Type*} {G : SimpleGraph V} (W : G.EdgeLabeling C) (i : C) :
    colorVertexCount W i = {u : V | i ∈ W.incidentColorSet u}.ncard := by rfl

/-- `colorVertexCount W i` as the `Set.ncard` of vertices where `i` is not missing. -/
theorem colorVertexCount_eq_ncard {V C : Type*} {G : SimpleGraph V} (W : G.EdgeLabeling C)
    (i : C) :
    colorVertexCount W i = {u : V | ¬ IsMissingColor W u i}.ncard := by
  simp [colorVertexCount_def]

/-- On a finite vertex type, `colorVertexCount W i` plus the number of vertices missing `i` equals
`Fintype.card V`. -/
theorem colorVertexCount_add_ncard_isMissingColor {V C : Type*} [Fintype V] {G : SimpleGraph V}
    (W : G.EdgeLabeling C) (i : C) :
    colorVertexCount W i + {u : V | IsMissingColor W u i}.ncard = Fintype.card V := by
  have hcompl := Set.ncard_add_ncard_compl {u : V | i ∈ W.incidentColorSet u}
  rwa [Nat.card_eq_fintype_card] at hcompl

/-- The sorted color vector `V_W = (c_1(W), …, c_s(W))` of an edge labeling `W` with palette
`Fin s`, obtained by sorting `i ↦ colorVertexCount W i` in nondecreasing order. -/
noncomputable def colorVector {V : Type*} {s : ℕ} {G : SimpleGraph V}
    (W : G.EdgeLabeling (Fin s)) : Fin s → ℕ :=
  fun k ↦ colorVertexCount W (Tuple.sort (fun i ↦ colorVertexCount W i) k)

/-- Definitional expansion of `colorVector`. -/
theorem colorVector_def {V : Type*} {s : ℕ} {G : SimpleGraph V}
    (W : G.EdgeLabeling (Fin s)) :
    colorVector W =
      fun k ↦ colorVertexCount W (Tuple.sort (fun i ↦ colorVertexCount W i) k) := by rfl

/-- Pointwise evaluation of `colorVector`. -/
@[simp]
theorem colorVector_apply {V : Type*} {s : ℕ} {G : SimpleGraph V}
    (W : G.EdgeLabeling (Fin s)) (k : Fin s) :
    colorVector W k = colorVertexCount W (Tuple.sort (fun i ↦ colorVertexCount W i) k) := by rfl

/-- `colorVector W` is monotone nondecreasing. -/
theorem monotone_colorVector {V : Type*} {s : ℕ} {G : SimpleGraph V}
    (W : G.EdgeLabeling (Fin s)) :
    Monotone (colorVector W) :=
  Tuple.monotone_sort (fun i ↦ colorVertexCount W i)

/-- `colorVector W` is obtained from `colorVertexCount W` by a permutation of `Fin s`. -/
theorem exists_perm_colorVector {V : Type*} {s : ℕ} {G : SimpleGraph V}
    (W : G.EdgeLabeling (Fin s)) :
    ∃ σ : Equiv.Perm (Fin s), ∀ k : Fin s, colorVector W k = colorVertexCount W (σ k) :=
  ⟨Tuple.sort (fun i ↦ colorVertexCount W i), fun _ ↦ rfl⟩

/-- Parity and range bounds for `colorVertexCount W i` in an equitable `(2t + 1, 2t)`-edge-coloring
of `K_{2tb + 1}` with `1 ≤ t` and odd `1 ≤ b`: `colorVertexCount W i` is even and satisfies
`b + 1 ≤ colorVertexCount W i ≤ n - 1`. -/
theorem colorVertexCount_properties {V C : Type*} [Fintype V] {t b : ℕ}
    (ht : 1 ≤ t) (hb : 1 ≤ b) (hb_odd : Odd b) (hV : Fintype.card V = 2 * t * b + 1)
    {W : SimpleGraph.TopEdgeLabeling V C}
    (hW : IsEquitableSPEdgeColoring (⊤ : SimpleGraph V) (2 * t + 1) (2 * t) W) (i : C) :
    Even (colorVertexCount W i) ∧
      b + 1 ≤ colorVertexCount W i ∧
      (Fintype.card V - 1) / (2 * t) + 1 ≤ colorVertexCount W i ∧
      colorVertexCount W i ≤ Fintype.card V - 1 := by
  classical
  have hsum_eq : ∑ u : V, colorIncidence W u i = colorVertexCount W i * b := by
    let S : Finset V := Finset.univ.filter fun u ↦ i ∈ W.incidentColorSet u
    have hS_card : S.card = colorVertexCount W i := by
      rw [colorVertexCount_def, ← Set.ncard_coe_finset]
      congr 1; ext u; simp [S]
    have hsplit : ∑ u : V, colorIncidence W u i = ∑ u ∈ S, colorIncidence W u i :=
      (Finset.sum_subset (Finset.subset_univ S) fun u _ huS ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at huS
        exact colorIncidence_eq_zero_iff.mpr huS).symm
    have hconst : ∑ u ∈ S, colorIncidence W u i = ∑ _u ∈ S, b :=
      Finset.sum_congr rfl fun u huS ↦
        colorIncidence_eq_b_of_isEquitableSPEdgeColoring hV hW u (Finset.mem_filter.mp huS).2
    rw [hsplit, hconst, Finset.sum_const, smul_eq_mul, hS_card]
  have heven : Even (colorVertexCount W i) :=
    (Nat.even_mul.mp (hsum_eq ▸ even_sum_vertices_colorIncidence W i)).resolve_right
      (Nat.not_even_iff_odd.mpr hb_odd)
  have hlb : b + 1 ≤ colorVertexCount W i := by
    obtain ⟨u₀, v₀, huv₀, hcol₀⟩ := hW.isSPEdgeColoring.exists_adj_get_eq i
    have hu₀ : i ∈ W.incidentColorSet u₀ := ⟨v₀, huv₀, hcol₀⟩
    have hpos_b : 1 ≤ colorIncidence W u₀ i :=
      (colorIncidence_eq_b_of_isEquitableSPEdgeColoring hV hW u₀ hu₀).symm ▸ hb
    have hsub : insert u₀ ((W.labelGraph i).neighborSet u₀) ⊆
        {u : V | i ∈ W.incidentColorSet u} := by
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hnb
      · exact (colorIncidence_pos_iff.mp (Nat.pos_of_ne_zero (by omega)))
      · exact SimpleGraph.EdgeLabeling.mem_incidentColorSet_iff_labelGraph_adj.mpr ⟨u₀, hnb.symm⟩
    have hnotMem : u₀ ∉ (W.labelGraph i).neighborSet u₀ := (W.labelGraph i).loopless.irrefl u₀
    have hcard_ins : (insert u₀ ((W.labelGraph i).neighborSet u₀)).ncard = b + 1 := by
      rw [Set.ncard_insert_of_notMem hnotMem (Set.toFinite _), ← colorIncidence_def,
        colorIncidence_eq_b_of_isEquitableSPEdgeColoring hV hW u₀ hu₀]
    simpa [colorVertexCount_def, hcard_ins] using Set.ncard_le_ncard hsub (Set.toFinite _)
  have hdiv : (Fintype.card V - 1) / (2 * t) = b := by
    rw [hV, Nat.add_sub_cancel, show 2 * t * b = b * (2 * t) by ring,
      Nat.mul_div_cancel _ (by omega)]
  have hub : colorVertexCount W i ≤ Fintype.card V - 1 := by
    have hle_card : colorVertexCount W i ≤ Fintype.card V := by
      rw [colorVertexCount_def, ← Nat.card_eq_fintype_card, ← Set.ncard_univ]
      exact Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
    have hne_card : colorVertexCount W i ≠ Fintype.card V := fun heq ↦
      (Nat.not_even_iff_odd.mpr (hV ▸ ⟨t * b, by ring⟩)) (heq ▸ heven)
    omega
  exact ⟨heven, hlb, hdiv ▸ hlb, hub⟩

/-- Parity and range bounds for every entry `colorVector W k` of the sorted color vector in an
equitable `(2t + 1, 2t)`-edge-coloring of `K_{2tb + 1}`. -/
theorem colorVector_properties {V : Type*} [Fintype V] {t b : ℕ}
    (ht : 1 ≤ t) (hb : 1 ≤ b) (hb_odd : Odd b) (hV : Fintype.card V = 2 * t * b + 1)
    {W : SimpleGraph.TopEdgeLabeling V (Fin (2 * t + 1))}
    (hW : IsEquitableSPEdgeColoring (⊤ : SimpleGraph V) (2 * t + 1) (2 * t) W)
    (k : Fin (2 * t + 1)) :
    Even (colorVector W k) ∧
      b + 1 ≤ colorVector W k ∧
      (Fintype.card V - 1) / (2 * t) + 1 ≤ colorVector W k ∧
      colorVector W k ≤ Fintype.card V - 1 := by
  rw [colorVector_apply]
  exact colorVertexCount_properties ht hb hb_odd hV hW _

/-- In any equitable `(2t + 1, 2t)`-edge-coloring of `K_{2tb + 1}`, the set of vertices missing a
given color `i` has odd positive cardinality. -/
theorem odd_ncard_missing_and_pos {V C : Type*} [Fintype V] {t b : ℕ}
    (ht : 1 ≤ t) (hb : 1 ≤ b) (hb_odd : Odd b) (hV : Fintype.card V = 2 * t * b + 1)
    {W : SimpleGraph.TopEdgeLabeling V C}
    (hW : IsEquitableSPEdgeColoring (⊤ : SimpleGraph V) (2 * t + 1) (2 * t) W) (i : C) :
    Odd {u : V | IsMissingColor W u i}.ncard ∧
      1 ≤ {u : V | IsMissingColor W u i}.ncard := by
  obtain ⟨heven, _, _, hub⟩ := colorVertexCount_properties ht hb hb_odd hV hW i
  have hadd := colorVertexCount_add_ncard_isMissingColor W i
  have hodd_V : Odd (Fintype.card V) := hV ▸ ⟨t * b, by ring⟩
  have hodd : Odd {u : V | IsMissingColor W u i}.ncard := by
    by_contra hnot
    rw [Nat.not_odd_iff_even] at hnot
    exact (Nat.not_even_iff_odd.mpr hodd_V) (hadd ▸ heven.add hnot)
  have hpos : 1 ≤ {u : V | IsMissingColor W u i}.ncard := by
    obtain ⟨m, hm⟩ := hodd; omega
  exact ⟨hodd, hpos⟩

/-! ### Embeddings of edge-colorings and transitivity -/

/-- `(ι, κ)` embeds edge labeling `W₁` of `G₁` as a proper subgraph coloring of `W₂` on `G₂` if
`ι : G₁ ↪g G₂` omits at least one vertex of `G₂` and `W₂` restricted along `ι` agrees with `W₁`
post-composed by `κ : C₁ ↪ C₂`. -/
def IsColoringEmbedding {V₁ V₂ C₁ C₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (W₁ : G₁.EdgeLabeling C₁) (W₂ : G₂.EdgeLabeling C₂)
    (ι : G₁ ↪g G₂) (κ : C₁ ↪ C₂) : Prop :=
  (∃ v : V₂, v ∉ Set.range ι) ∧ SimpleGraph.EdgeLabeling.pullback W₂ ι.toHom = W₁.compRight κ

/-- Definitional expansion of `IsColoringEmbedding`. -/
theorem isColoringEmbedding_def {V₁ V₂ C₁ C₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (W₁ : G₁.EdgeLabeling C₁) (W₂ : G₂.EdgeLabeling C₂)
    (ι : G₁ ↪g G₂) (κ : C₁ ↪ C₂) :
    IsColoringEmbedding W₁ W₂ ι κ =
      ((∃ v : V₂, v ∉ Set.range ι) ∧
        SimpleGraph.EdgeLabeling.pullback W₂ ι.toHom = W₁.compRight κ) := by rfl

/-- Characterization of `IsColoringEmbedding`. -/
@[simp, grind =]
theorem isColoringEmbedding_iff {V₁ V₂ C₁ C₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {W₁ : G₁.EdgeLabeling C₁} {W₂ : G₂.EdgeLabeling C₂}
    {ι : G₁ ↪g G₂} {κ : C₁ ↪ C₂} :
    IsColoringEmbedding W₁ W₂ ι κ ↔
      (∃ v : V₂, v ∉ Set.range ι) ∧
        SimpleGraph.EdgeLabeling.pullback W₂ ι.toHom = W₁.compRight κ := Iff.rfl

/-- Pointwise edge-color preservation under `IsColoringEmbedding`. -/
theorem IsColoringEmbedding.get_eq {V₁ V₂ C₁ C₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {W₁ : G₁.EdgeLabeling C₁} {W₂ : G₂.EdgeLabeling C₂}
    {ι : G₁ ↪g G₂} {κ : C₁ ↪ C₂} (h : IsColoringEmbedding W₁ W₂ ι κ) {x y : V₁}
    (hxy : G₁.Adj x y) :
    W₂.get (ι x) (ι y) (ι.map_rel_iff.mpr hxy) = κ (W₁.get x y hxy) :=
  congrArg (fun L ↦ L.get x y hxy) h.2

/-- Edge labeling `W₁` embeds into `W₂` if there exist a graph embedding `ι` and color injection
`κ` satisfying `IsColoringEmbedding W₁ W₂ ι κ`. -/
def EmbedsInto {V₁ V₂ C₁ C₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (W₁ : G₁.EdgeLabeling C₁) (W₂ : G₂.EdgeLabeling C₂) : Prop :=
  ∃ (ι : G₁ ↪g G₂) (κ : C₁ ↪ C₂), IsColoringEmbedding W₁ W₂ ι κ

/-- Definitional expansion of `EmbedsInto`. -/
theorem embedsInto_def {V₁ V₂ C₁ C₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (W₁ : G₁.EdgeLabeling C₁) (W₂ : G₂.EdgeLabeling C₂) :
    EmbedsInto W₁ W₂ = ∃ (ι : G₁ ↪g G₂) (κ : C₁ ↪ C₂), IsColoringEmbedding W₁ W₂ ι κ := by rfl

/-- Characterization of `EmbedsInto`. -/
@[simp, grind =]
theorem embedsInto_iff {V₁ V₂ C₁ C₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {W₁ : G₁.EdgeLabeling C₁} {W₂ : G₂.EdgeLabeling C₂} :
    EmbedsInto W₁ W₂ ↔ ∃ (ι : G₁ ↪g G₂) (κ : C₁ ↪ C₂), IsColoringEmbedding W₁ W₂ ι κ := Iff.rfl

/-- Complete-graph edge labeling `W₁` can be embedded into an equitable `(s₂, p₂)`-edge-coloring
of `K_{n₂}`. -/
def CanEmbedTopEquitable (n₂ s₂ p₂ : ℕ) {V₁ C₁ : Type*}
    (W₁ : SimpleGraph.TopEdgeLabeling V₁ C₁) : Prop :=
  ∃ W₂ : SimpleGraph.TopEdgeLabeling (Fin n₂) (Fin s₂),
    IsEquitableSPEdgeColoring ⊤ s₂ p₂ W₂ ∧ EmbedsInto W₁ W₂

/-- Definitional expansion of `CanEmbedTopEquitable`. -/
theorem canEmbedTopEquitable_def (n₂ s₂ p₂ : ℕ) {V₁ C₁ : Type*}
    (W₁ : SimpleGraph.TopEdgeLabeling V₁ C₁) :
    CanEmbedTopEquitable n₂ s₂ p₂ W₁ =
      ∃ W₂ : SimpleGraph.TopEdgeLabeling (Fin n₂) (Fin s₂),
        IsEquitableSPEdgeColoring ⊤ s₂ p₂ W₂ ∧ EmbedsInto W₁ W₂ := by rfl

/-- Characterization of `CanEmbedTopEquitable`. -/
@[simp, grind =]
theorem canEmbedTopEquitable_iff {n₂ s₂ p₂ : ℕ} {V₁ C₁ : Type*}
    {W₁ : SimpleGraph.TopEdgeLabeling V₁ C₁} :
    CanEmbedTopEquitable n₂ s₂ p₂ W₁ ↔
      ∃ W₂ : SimpleGraph.TopEdgeLabeling (Fin n₂) (Fin s₂),
        IsEquitableSPEdgeColoring ⊤ s₂ p₂ W₂ ∧ EmbedsInto W₁ W₂ := Iff.rfl

private theorem canEmbedTopEquitable_of_iso {n₂ s₂ p₂ : ℕ} {V₁ V₁' C₁ C₁' : Type*}
    {W₁ : SimpleGraph.TopEdgeLabeling V₁ C₁} {W₁' : SimpleGraph.TopEdgeLabeling V₁' C₁'}
    (φ : (⊤ : SimpleGraph V₁) ≃g (⊤ : SimpleGraph V₁')) (e : C₁ ≃ C₁')
    (hW : SimpleGraph.EdgeLabeling.pullback W₁' φ.toHom = W₁.compRight e)
    (h : CanEmbedTopEquitable n₂ s₂ p₂ W₁') :
    CanEmbedTopEquitable n₂ s₂ p₂ W₁ := by
  obtain ⟨W₂, hW₂, ι, κ, ⟨v, hv⟩, hpull⟩ := h
  refine ⟨W₂, hW₂, φ.toEmbedding.trans ι, e.toEmbedding.trans κ, ⟨v, ?_⟩, ?_⟩
  · rintro ⟨a, rfl⟩
    exact hv ⟨φ a, rfl⟩
  · refine SimpleGraph.EdgeLabeling.ext_get fun x y hxy ↦ ?_
    have h1 := congrArg (fun M ↦ M.get (φ x) (φ y) (φ.map_adj_iff.mpr hxy)) hpull
    have h2 := congrArg (fun M ↦ M.get x y hxy) hW
    simpa [SimpleGraph.EdgeLabeling.get_eq, SimpleGraph.Hom.mapEdgeSet] using
      h1.trans (congrArg κ h2)

/-- Invariance of `CanEmbedTopEquitable` under complete-graph isomorphism and color bijection. -/
theorem CanEmbedTopEquitable.congr {n₂ s₂ p₂ : ℕ} {V₁ V₁' C₁ C₁' : Type*}
    {W₁ : SimpleGraph.TopEdgeLabeling V₁ C₁} {W₁' : SimpleGraph.TopEdgeLabeling V₁' C₁'}
    (φ : (⊤ : SimpleGraph V₁) ≃g (⊤ : SimpleGraph V₁')) (e : C₁ ≃ C₁')
    (hW : SimpleGraph.EdgeLabeling.pullback W₁' φ.toHom = W₁.compRight e) :
    CanEmbedTopEquitable n₂ s₂ p₂ W₁ ↔ CanEmbedTopEquitable n₂ s₂ p₂ W₁' := by
  refine ⟨canEmbedTopEquitable_of_iso φ.symm e.symm ?_, canEmbedTopEquitable_of_iso φ e hW⟩
  refine SimpleGraph.EdgeLabeling.ext_get fun x y hxy ↦ ?_
  have h2 := congrArg (fun M ↦ M.get (φ.symm x) (φ.symm y) (φ.symm.toHom.map_adj hxy)) hW
  have h2' := congrArg e.symm h2
  simpa [SimpleGraph.EdgeLabeling.get_eq, SimpleGraph.Hom.mapEdgeSet] using h2'.symm

/-- Canonical `Fin.castLE` equivalence for `CanEmbedTopEquitable`: embedding `W₁` on `Fin n₁` with
palette `Fin s₁` into an equitable `(s₂, p₂)`-edge-coloring of `K_{n₂}` (`n₁ < n₂`, `s₁ ≤ s₂`) is
equivalent to finding an equitable `(s₂, p₂)`-edge-coloring `W₂` of `K_{n₂}` whose restriction to
the first `n₁` vertices via `Fin.castLE` agrees with `Fin.castLE hs ∘ W₁`. -/
theorem canEmbedTopEquitable_iff_exists_extending {n₁ n₂ s₁ s₂ p₂ : ℕ}
    (hn : n₁ < n₂) (hs : s₁ ≤ s₂)
    (W₁ : SimpleGraph.TopEdgeLabeling (Fin n₁) (Fin s₁)) :
    CanEmbedTopEquitable n₂ s₂ p₂ W₁ ↔
      ∃ W₂ : SimpleGraph.TopEdgeLabeling (Fin n₂) (Fin s₂),
        IsEquitableSPEdgeColoring ⊤ s₂ p₂ W₂ ∧
          ∀ (i j : Fin n₁) (hij : i ≠ j),
            W₂.get (Fin.castLE hn.le i) (Fin.castLE hn.le j) (by simpa using hij) =
              Fin.castLE hs (W₁.get i j hij) := by
  constructor
  · rintro ⟨W₂, hW₂, ι, κ, -, hpull⟩
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair ι (Fin.castLE hn.le)
      ι.injective (Fin.castLE_injective hn.le)
    obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair κ (Fin.castLE hs)
      κ.injective (Fin.castLE_injective hs)
    let φ : (⊤ : SimpleGraph (Fin n₂)) ≃g (⊤ : SimpleGraph (Fin n₂)) :=
      { toEquiv := σ.symm, map_rel_iff' := by simp }
    let W₂' : SimpleGraph.TopEdgeLabeling (Fin n₂) (Fin s₂) :=
      (SimpleGraph.EdgeLabeling.pullback W₂ φ.toHom).compRight τ
    have hW₂' : IsEquitableSPEdgeColoring ⊤ s₂ p₂ W₂' :=
      (isEquitableSPEdgeColoring_compRight_equiv_iff _ τ).mpr
        ((isEquitableSPEdgeColoring_pullback_iso_iff W₂ φ).mpr hW₂)
    refine ⟨W₂', hW₂', fun i j hij ↦ ?_⟩
    have hi : σ.symm (Fin.castLE hn.le i) = ι i := σ.symm_apply_eq.mpr (hσ i).symm
    have hj : σ.symm (Fin.castLE hn.le j) = ι j := σ.symm_apply_eq.mpr (hσ j).symm
    have hget := congrArg (fun M ↦ M.get i j hij) hpull
    simp only [SimpleGraph.EdgeLabeling.get_pullback,
      SimpleGraph.EdgeLabeling.compRight_get] at hget
    have hw : W₂'.get (Fin.castLE hn.le i) (Fin.castLE hn.le j) (by simpa using hij) =
        τ (W₂.get (σ.symm (Fin.castLE hn.le i)) (σ.symm (Fin.castLE hn.le j))
          (σ.symm.injective.ne (by simpa using hij))) := rfl
    have hcongr : W₂.get (σ.symm (Fin.castLE hn.le i)) (σ.symm (Fin.castLE hn.le j))
        (σ.symm.injective.ne (by simpa using hij)) =
        W₂.get (ι i) (ι j) (ι.injective.ne hij) := by
      simp [SimpleGraph.EdgeLabeling.get_eq, hi, hj]
    rw [hw, hcongr, hget, hτ]
  · rintro ⟨W₂, hW₂, hext⟩
    let ι : (⊤ : SimpleGraph (Fin n₁)) ↪g (⊤ : SimpleGraph (Fin n₂)) :=
      ⟨Fin.castLEEmb hn.le, by simp⟩
    refine ⟨W₂, hW₂, ι, Fin.castLEEmb hs, ⟨⟨n₁, hn⟩, ?_⟩,
      SimpleGraph.EdgeLabeling.ext_get fun i j hij ↦ hext i j hij⟩
    rintro ⟨i, hi⟩
    have hlt : (ι i).val < n₁ := i.isLt
    rw [hi] at hlt
    exact lt_irrefl _ hlt

/-- Transitivity of `IsColoringEmbedding`. -/
theorem IsColoringEmbedding.trans {V₁ V₂ V₃ C₁ C₂ C₃ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {G₃ : SimpleGraph V₃}
    {W₁ : G₁.EdgeLabeling C₁} {W₂ : G₂.EdgeLabeling C₂} {W₃ : G₃.EdgeLabeling C₃}
    {ι₁ : G₁ ↪g G₂} {ι₂ : G₂ ↪g G₃} {κ₁ : C₁ ↪ C₂} {κ₂ : C₂ ↪ C₃}
    (h₁₂ : IsColoringEmbedding W₁ W₂ ι₁ κ₁) (h₂₃ : IsColoringEmbedding W₂ W₃ ι₂ κ₂) :
    IsColoringEmbedding W₁ W₃ (ι₁.trans ι₂) (κ₁.trans κ₂) := by
  obtain ⟨_, hpull₁⟩ := h₁₂
  obtain ⟨⟨v₃, hv₃⟩, hpull₂⟩ := h₂₃
  refine ⟨⟨v₃, fun ⟨x, hx⟩ ↦ hv₃ ⟨ι₁ x, hx⟩⟩, SimpleGraph.EdgeLabeling.ext_get fun x y hxy ↦ ?_⟩
  have h1 := congrArg (fun M ↦ M.get x y hxy) hpull₁
  have h2 := congrArg (fun M ↦ M.get (ι₁ x) (ι₁ y) (ι₁.map_rel_iff.mpr hxy)) hpull₂
  simpa using h2.trans (congrArg κ₂ h1)

/-- Transitivity of `EmbedsInto`. -/
theorem EmbedsInto.trans {V₁ V₂ V₃ C₁ C₂ C₃ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {G₃ : SimpleGraph V₃}
    {W₁ : G₁.EdgeLabeling C₁} {W₂ : G₂.EdgeLabeling C₂} {W₃ : G₃.EdgeLabeling C₃}
    (h₁₂ : EmbedsInto W₁ W₂) (h₂₃ : EmbedsInto W₂ W₃) :
    EmbedsInto W₁ W₃ := by
  obtain ⟨ι₁, κ₁, emb₁⟩ := h₁₂
  obtain ⟨ι₂, κ₂, emb₂⟩ := h₂₃
  exact ⟨ι₁.trans ι₂, κ₁.trans κ₂, emb₁.trans emb₂⟩

/-- Pointwise transitivity of `EmbedsInto` into `CanEmbedTopEquitable`. -/
theorem EmbedsInto.canEmbedTopEquitable {n₃ s₃ p₃ : ℕ} {V₁ V₂ C₁ C₂ : Type*}
    {W₁ : SimpleGraph.TopEdgeLabeling V₁ C₁} {W₂ : SimpleGraph.TopEdgeLabeling V₂ C₂}
    (h₁₂ : EmbedsInto W₁ W₂) (h₂₃ : CanEmbedTopEquitable n₃ s₃ p₃ W₂) :
    CanEmbedTopEquitable n₃ s₃ p₃ W₁ := by
  obtain ⟨W₃, hW₃, emb₂₃⟩ := h₂₃
  exact ⟨W₃, hW₃, h₁₂.trans emb₂₃⟩

/-- Uniform transitivity of `CanEmbedTopEquitable`: if `W₁` embeds into some equitable
`(s₂, p₂)`-edge-coloring of `K_{n₂}`, and every equitable `(s₂, p₂)`-edge-coloring of `K_{n₂}`
embeds into an equitable `(s₃, p₃)`-edge-coloring of `K_{n₃}`, then `W₁` embeds into an equitable
`(s₃, p₃)`-edge-coloring of `K_{n₃}`. -/
theorem CanEmbedTopEquitable.trans {n₂ s₂ p₂ n₃ s₃ p₃ : ℕ} {V₁ C₁ : Type*}
    {W₁ : SimpleGraph.TopEdgeLabeling V₁ C₁}
    (h₁₂ : CanEmbedTopEquitable n₂ s₂ p₂ W₁)
    (h₂₃ : ∀ W₂ : SimpleGraph.TopEdgeLabeling (Fin n₂) (Fin s₂),
      IsEquitableSPEdgeColoring ⊤ s₂ p₂ W₂ → CanEmbedTopEquitable n₃ s₃ p₃ W₂) :
    CanEmbedTopEquitable n₃ s₃ p₃ W₁ := by
  obtain ⟨W₂, hW₂, emb₁₂⟩ := h₁₂
  exact emb₁₂.canEmbedTopEquitable (h₂₃ W₂ hW₂)

end Papers.arxiv_2610_07546
