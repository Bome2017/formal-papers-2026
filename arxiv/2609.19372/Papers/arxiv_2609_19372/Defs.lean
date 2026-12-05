module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franklin Ashworth, Oliver Clarke, Jeffrey
   Giansiracusa, Jackson Jones, Julio Quijas-Aceves, Yue Ren, "The phylogenetic rank of a
   graph", arXiv:2609.19372v1, https://arxiv.org/abs/2609.19372. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.MetricGraph.MetricTree
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.TightGeodesic.RipsHyperbolic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Phylogenetic Rank, Tree Embeddings, Path Maps, and Isometric Subgraphs

This module formalizes the foundational definitions, canonical constructions, concrete graph
examples, path-map upper bound, and isometric-subgraph monotonicity of phylogenetic rank from
Section 2.1 and the opening of Section 2.2 of `arXiv:2609.19372v1` under standard Lean axioms.

## Main declarations

- `FinMetricTree`, `FinMetricTree.Point`, `FinMetricTree.ofIsMetricTree`,
  `FinMetricTree.ofIsMetricTreeIsometryEquiv`, `FinMetricTree.trivial`, `FinMetricTree.segment`,
  `FinMetricTree.segmentIccIsometryEquiv`: universe-`0` finite metric tree carrier and constructors.
- `MetricTreeEmbedding`, `MetricTreeEmbedding.ofCoordMaps`, `MetricTreeEmbedding.IsMinimal`,
  `MetricTreeEmbedding.AttainsRank`, `metricPhylogeneticRank`: isometric embeddings into
  $\ell^\infty$ products of finite metric trees, minimality, and phylogenetic rank.
- `TreeEmbedding`, `TreeEmbedding.ofCoordMaps`, `phylogeneticRank`, `phylogeneticRank_eq_zero_iff`,
  `one_le_phylogeneticRank_iff`, `MetricTreeEmbedding.AttainsRank.isMinimal`: graph tree embeddings
  and phylogenetic rank of finite connected simple graphs.
- `pathMapTree`, `pathMap`, `dist_pathMap`, `dist_pathMap_le`, `TreeEmbedding.ofPathMaps`,
  `phylogeneticRank_le_card_sub_one`: vertex path maps and the $|V| - 1$ rank upper bound.
- `TreeEmbedding.ofIsTree`, `phylogeneticRank_le_one_of_isTree`,
  `phylogeneticRank_eq_one_of_isTree`, `phylogeneticRank_bot_unit`, `starHalfTree`,
  `TreeEmbedding.ofCompleteGraph`, `phylogeneticRank_top_eq_one`, `prismGraph`,
  `prismTreeEmbedding`, `prismTreeEmbedding_isMinimal`, `phylogeneticRank_prismGraph_le_three`:
  trees, complete graphs $K_n$, and the $6$-vertex $3$-prism.
- `IsIsometricMap`, `IsIsometricMap.adj_iff`, `IsIsometricMap.injective`,
  `IsIsometricMap.toEmbedding`, `IsIsometricSubgraphSet`, `TreeEmbedding.compIsometricMap`,
  `phylogeneticRank_le_of_isIsometricMap`, `phylogeneticRank_induce_le_of_isIsometricSubgraphSet`:
  isometric subgraphs and monotonicity of phylogenetic rank.

## Source correspondence

- `background.tex` (`arXiv:2609.19372v1`, lines 1–255):
  - Convention 2.1 (`\label{con:main}`, L7–28) & Definition 2.2 (L30–34): `FinMetricTree`,
    `MetricTreeEmbedding`, `TreeEmbedding`, `MetricTreeEmbedding.IsMinimal`, `phylogeneticRank`,
    `MetricTreeEmbedding.AttainsRank`.
  - Examples 2.3–2.5 (`\label{example: Kn has rank 1}`, L42–169):
    `phylogeneticRank_eq_one_of_isTree`,
    `phylogeneticRank_top_eq_one`, `prismGraph`, `prismTreeEmbedding`,
    `phylogeneticRank_prismGraph_le_three`.
  - Definition 2.6 & Proposition 2.7 (`\label{prop: phylogenetic rank less than n-1}`, L173–202):
    `pathMapTree`, `pathMap`, `TreeEmbedding.ofPathMaps`, `phylogeneticRank_le_card_sub_one`.
  - Definition 2.9 & Proposition 2.10 (`\label{def: isometric subgraph}`, L242–254):
    `IsIsometricMap`,
    `IsIsometricSubgraphSet`, `phylogeneticRank_le_of_isIsometricMap`,
    `phylogeneticRank_induce_le_of_isIsometricSubgraphSet`.

## Formalization Notes

- Statement notes on Examples 2.3 and 2.4 (`background.tex`, lines 42–48): when $|V| = 1$
  (`[Subsingleton V]`), the empty product ($k = 0$) embeds $G$ isometrically so
  $\mathrm{prank}(G) = 0$ (`phylogeneticRank_eq_zero_iff`, `phylogeneticRank_bot_unit`). Exact
  rank $1$ holds under `[Nontrivial V]` ($|V| \ge 2$), while $\mathrm{prank}(G) \le 1$ holds
  unconditionally.
-/

public section

namespace Papers.arxiv_2609_19372

private lemma card_subtype_ne_eq_sub_one {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card {x : α // x ≠ a} = Fintype.card α - 1 := by
  let e : Option {x : α // x ≠ a} ≃ α :=
    ⟨fun | none => a | some x => x.1, fun x ↦ if h : x = a then none else some ⟨x, h⟩,
     fun o ↦ by cases o with | none => simp | some x => simp [x.2],
     fun x ↦ by by_cases h : x = a <;> simp [h]⟩
  have hcard : Fintype.card {x : α // x ≠ a} + 1 = Fintype.card α := by
    rw [← Fintype.card_congr e, Fintype.card_option]
  omega

private lemma nat_max_sub_min_cast (m n : ℕ) :
    ((max m n - min m n : ℕ) : ℝ) = |(m : ℝ) - (n : ℝ)| := by
  rcases le_total m n with h | h
  · rw [max_eq_right h, min_eq_left h, Nat.cast_sub h,
      abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h)), neg_sub]
  · rw [max_eq_left h, min_eq_right h, Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]

private lemma le_dist_vertex_of_potential {V E : Type*} (Γ : MetricGraph V E Empty)
    [Fact Γ.IsPreconnected] (φ : V → ℝ)
    (hφ : ∀ e : E, |φ (Γ.tgt e) - φ (Γ.src e)| ≤ Γ.edgeLen e) (u v : V) :
    |φ v - φ u| ≤ dist (MetricGraph.Point.vertex u : Γ.Point) (.vertex v) := by
  let uE : E → ℝ → ℝ := fun e t ↦
    φ (Γ.src e) + (t / Γ.edgeLen e) * (φ (Γ.tgt e) - φ (Γ.src e))
  have hedge : ∀ e, ∀ s ∈ Set.Icc 0 (Γ.edgeLen e), ∀ t ∈ Set.Icc 0 (Γ.edgeLen e),
      |Γ.mkFun φ uE Empty.elim (Γ.edgeMap e t) -
        Γ.mkFun φ uE Empty.elim (Γ.edgeMap e s)| ≤ |t - s| := by
    intro e s hs t ht
    have hne : Γ.edgeLen e ≠ 0 := Γ.edgeLen_ne_zero e
    have h0 : uE e 0 = φ (Γ.src e) := by simp [uE]
    have h1 : uE e (Γ.edgeLen e) = φ (Γ.tgt e) := by simp [uE, div_self hne]
    rw [Γ.mkFun_edgeMap φ uE Empty.elim e h0 h1 ht, Γ.mkFun_edgeMap φ uE Empty.elim e h0 h1 hs]
    have hdiff : uE e t - uE e s = (t - s) * ((φ (Γ.tgt e) - φ (Γ.src e)) / Γ.edgeLen e) := by
      simp only [uE]; ring
    rw [hdiff, abs_mul, abs_div, abs_of_pos (Γ.edgeLen_pos e)]
    exact mul_le_of_le_one_right (abs_nonneg _) ((div_le_one (Γ.edgeLen_pos e)).mpr (hφ e))
  exact Γ.abs_sub_le_dist_of_edge_ray_lipschitz (f := Γ.mkFun φ uE Empty.elim) hedge
    (fun r ↦ r.elim) (.vertex u) (.vertex v)

/-! ### 1. Small Finite Metric Trees -/

/-- A finite metric tree packaged in `Type` via canonical `Fin`-indexed vertex and bounded-edge
sets and empty ray set. -/
structure FinMetricTree : Type where
  /-- Number of vertices of the underlying metric multigraph. -/
  numVerts : ℕ
  /-- Number of bounded edges of the underlying metric multigraph. -/
  numEdges : ℕ
  /-- Underlying rayless `Fin`-indexed metric multigraph. -/
  graph : MetricGraph (Fin numVerts) (Fin numEdges) Empty
  /-- Proof that `graph` is a finite metric tree. -/
  isMetricTree : graph.IsMetricTree

namespace FinMetricTree

/-- Walk-preconnectedness `Fact` instance for `T.graph`. -/
instance instFactIsPreconnected (T : FinMetricTree) : Fact T.graph.IsPreconnected :=
  ⟨T.isMetricTree.isPreconnected⟩
/-- Connectedness `Fact` instance for `T.graph`. -/
instance instFactIsConnected (T : FinMetricTree) : Fact T.graph.IsConnected :=
  ⟨T.isMetricTree.isConnected⟩
/-- Positive infimal edge length `Fact` instance for `T.graph`. -/
instance instFactHasPosInfEdgeLen (T : FinMetricTree) : Fact T.graph.HasPosInfEdgeLen :=
  ⟨T.isMetricTree.hasPosInfEdgeLen⟩
/-- Underlying 1-dimensional metric space of points of a `FinMetricTree`. -/
abbrev Point (T : FinMetricTree) : Type := T.graph.Point
/-- Shortest-path `MetricSpace` structure on `T.Point`. -/
noncomputable instance instMetricSpacePoint (T : FinMetricTree) : MetricSpace T.Point :=
  inferInstance
/-- Every finite metric tree has a nonempty point space. -/
instance instNonemptyPoint (T : FinMetricTree) : Nonempty T.Point :=
  let ⟨v⟩ := T.isMetricTree.isConnected.1; ⟨.vertex v⟩
/-- Every finite metric tree realizes an $\mathbb{R}$-tree (`Metric.IsRealTree`). -/
instance instIsRealTreePoint (T : FinMetricTree) : Metric.IsRealTree T.Point :=
  MetricGraph.isRealTree_of_isMetricTree T.graph T.isMetricTree

/-- Package any universe-polymorphic finite metric tree `(Γ, hΓ)` into a small `FinMetricTree`. -/
noncomputable def ofIsMetricTree {V₀ BEdge₀ Ray₀ : Type*}
    (Γ : MetricGraph V₀ BEdge₀ Ray₀) (hΓ : Γ.IsMetricTree) : FinMetricTree :=
  ⟨Nat.card V₀, Nat.card BEdge₀, hΓ.exists_combIso_fin.choose, hΓ.exists_combIso_fin.choose_spec.1⟩
theorem ofIsMetricTree_def {V₀ BEdge₀ Ray₀ : Type*}
    (Γ : MetricGraph V₀ BEdge₀ Ray₀) (hΓ : Γ.IsMetricTree) :
    ofIsMetricTree Γ hΓ = ⟨Nat.card V₀, Nat.card BEdge₀, hΓ.exists_combIso_fin.choose,
      hΓ.exists_combIso_fin.choose_spec.1⟩ := by rfl

/-- Chosen combinatorial isomorphism from `(ofIsMetricTree Γ hΓ).graph` onto `Γ`. -/
noncomputable def ofIsMetricTreeCombIso {V₀ BEdge₀ Ray₀ : Type*}
    (Γ : MetricGraph V₀ BEdge₀ Ray₀) (hΓ : Γ.IsMetricTree) :
    (ofIsMetricTree Γ hΓ).graph.CombIso Γ :=
  Classical.choice hΓ.exists_combIso_fin.choose_spec.2

/-- Global surjective isometry identifying `(ofIsMetricTree Γ hΓ).Point` with `Γ.Point`. -/
noncomputable def ofIsMetricTreeIsometryEquiv {V₀ BEdge₀ Ray₀ : Type*}
    (Γ : MetricGraph V₀ BEdge₀ Ray₀) [Fact Γ.IsPreconnected] (hΓ : Γ.IsMetricTree) :
    (ofIsMetricTree Γ hΓ).Point ≃ᵢ Γ.Point :=
  (ofIsMetricTreeCombIso Γ hΓ).toIsometryEquiv
theorem ofIsMetricTreeIsometryEquiv_def {V₀ BEdge₀ Ray₀ : Type*}
    (Γ : MetricGraph V₀ BEdge₀ Ray₀) [Fact Γ.IsPreconnected] (hΓ : Γ.IsMetricTree) :
    ofIsMetricTreeIsometryEquiv Γ hΓ = (ofIsMetricTreeCombIso Γ hΓ).toIsometryEquiv := by rfl

/-- The trivial one-point `FinMetricTree`. -/
noncomputable def trivial : FinMetricTree :=
  ofIsMetricTree MetricGraph.trivialTree MetricGraph.isMetricTree_trivialTree
theorem trivial_def :
    trivial = ofIsMetricTree MetricGraph.trivialTree MetricGraph.isMetricTree_trivialTree := by rfl

/-- `FinMetricTree.trivial.Point` is a subsingleton space. -/
instance instSubsingletonTrivialPoint : Subsingleton trivial.Point := by
  have : Fact MetricGraph.trivialTree.IsPreconnected := ⟨MetricGraph.isPreconnected_trivialTree⟩
  let e := ofIsMetricTreeIsometryEquiv MetricGraph.trivialTree MetricGraph.isMetricTree_trivialTree
  exact ⟨fun x y ↦ e.injective ((MetricGraph.trivialTree_point_eq_vertex (e x)).trans
    (MetricGraph.trivialTree_point_eq_vertex (e y)).symm)⟩

/-- Canonical single-segment `FinMetricTree` of positive length `L > 0`. -/
noncomputable def segment (L : ℝ) (hL : 0 < L) : FinMetricTree :=
  ofIsMetricTree (MetricGraph.segmentGraph L hL) (MetricGraph.isMetricTree_segmentGraph L hL)
theorem segment_def (L : ℝ) (hL : 0 < L) :
    segment L hL = ofIsMetricTree (MetricGraph.segmentGraph L hL)
      (MetricGraph.isMetricTree_segmentGraph L hL) := by rfl

/-- Isometric equivalence identifying `(FinMetricTree.segment L hL).Point` with `Set.Icc 0 L`. -/
noncomputable def segmentIccIsometryEquiv (L : ℝ) (hL : 0 < L) :
    (segment L hL).Point ≃ᵢ Set.Icc (0 : ℝ) L := by
  dsimp only [segment]
  have : Fact (MetricGraph.segmentGraph L hL).IsPreconnected :=
    ⟨MetricGraph.isPreconnected_segmentGraph L hL⟩
  exact (ofIsMetricTreeIsometryEquiv (MetricGraph.segmentGraph L hL)
    (MetricGraph.isMetricTree_segmentGraph L hL)).trans
    (MetricGraph.segmentGraphIccIsometryEquiv L hL)
theorem segmentIccIsometryEquiv_def (L : ℝ) (hL : 0 < L) (x y : (segment L hL).Point) :
    |(segmentIccIsometryEquiv L hL x).1 - (segmentIccIsometryEquiv L hL y).1| = dist x y := by
  rw [← Real.dist_eq, ← Subtype.dist_eq, (segmentIccIsometryEquiv L hL).isometry.dist_eq]

end FinMetricTree

/-! ### 2. Metric Tree Embeddings and Phylogenetic Rank -/

/-- An isometric embedding of a pseudo-metric space `X` into the $\ell^\infty$ (supremum-metric)
product of `k` finite metric trees. -/
structure MetricTreeEmbedding (X : Type*) [PseudoMetricSpace X] (k : ℕ) where
  /-- The `k` factor finite metric trees. -/
  trees : Fin k → FinMetricTree
  /-- Underlying map into the supremum-metric product `∀ i : Fin k, (trees i).Point`. -/
  toFun : X → ∀ i : Fin k, (trees i).Point
  /-- Proof that `toFun` preserves distances with respect to the supremum metric. -/
  isometry_toFun : Isometry toFun

namespace MetricTreeEmbedding

/-- Factor tree projection unifying `{inst : PseudoMetricSpace X}` directly from `ι`. -/
abbrev tree {X : Type*} {inst : PseudoMetricSpace X} {k : ℕ}
    (ι : @MetricTreeEmbedding X inst k) (i : Fin k) : FinMetricTree :=
  @MetricTreeEmbedding.trees X inst k ι i
/-- Number of factor trees `k` of `ι`. -/
abbrev rank {X : Type*} {inst : PseudoMetricSpace X} {k : ℕ}
    (_ : @MetricTreeEmbedding X inst k) : ℕ := k
/-- Coercion of a `MetricTreeEmbedding` to its map into the product of factor trees. -/
instance instCoeFun {X : Type*} {inst : PseudoMetricSpace X} {k : ℕ} :
    CoeFun (@MetricTreeEmbedding X inst k) (fun ι ↦ X → ∀ i : Fin k, (ι.tree i).Point) where
  coe ι := @MetricTreeEmbedding.toFun X inst k ι

section ImplicitMetric
variable {X : Type*} {instX : PseudoMetricSpace X} {k : ℕ} (ι : @MetricTreeEmbedding X instX k)

/-- Distance preservation of `ι` into the $\ell^\infty$ product of factor trees. -/
@[simp, grind =] theorem dist_apply (x y : X) :
    dist (ι x) (ι y) = @Dist.dist X instX.toDist x y :=
  (@MetricTreeEmbedding.isometry_toFun X instX k ι).dist_eq x y

/-- Each coordinate map of a `MetricTreeEmbedding` is $1$-Lipschitz. -/
theorem dist_coord_le (i : Fin k) (x y : X) :
    dist (ι x i) (ι y i) ≤ @Dist.dist X instX.toDist x y :=
  (dist_le_pi_dist (ι x) (ι y) i).trans_eq (ι.dist_apply x y)

/-- Whenever `0 < dist x y` or `1 ≤ k`, some coordinate `i : Fin k` attains `dist x y`. -/
theorem exists_coord_dist_eq {x y : X} (h : 0 < @Dist.dist X instX.toDist x y ∨ 1 ≤ k) :
    ∃ i : Fin k, dist (ι x i) (ι y i) = @Dist.dist X instX.toDist x y := by
  let _ : PseudoMetricSpace X := instX
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact h.elim (fun hpos ↦ by
      have hzero : dist (ι x) (ι y) = 0 := by simp [dist_pi_def]
      linarith [ι.dist_apply x y]) (by omega)
  · have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne fun j : Fin k ↦ nndist (ι x j) (ι y j)
    have hsup : Finset.univ.sup (fun j : Fin k ↦ nndist (ι x j) (ι y j)) =
        nndist (ι x i) (ι y i) := by rwa [← Finset.sup'_eq_sup hne]
    exact ⟨i, by rw [← coe_nndist, ← hsup, ← dist_pi_def, ι.dist_apply]⟩

/-- Projection of `ι` onto the `(k - 1)` coordinates `{j : Fin k // j ≠ i}`. -/
def dropCoord (i : Fin k) (x : X) (j : {j : Fin k // j ≠ i}) : (ι.tree j.1).Point := ι x j.1
theorem dropCoord_def (i : Fin k) :
    ι.dropCoord i = fun x (j : {j : Fin k // j ≠ i}) ↦ ι x j.1 := by rfl
@[simp, grind =] theorem dropCoord_apply (i : Fin k) (x : X) (j : {j : Fin k // j ≠ i}) :
    ι.dropCoord i x j = ι x j.1 := by rfl

/-- A metric tree embedding `ι` is *minimal* if omitting any factor `i : Fin k` fails to be an
isometric embedding. -/
def IsMinimal : Prop :=
  ∀ i : Fin k, ¬ @Isometry X _ instX.toPseudoEMetricSpace _ (ι.dropCoord i)
theorem isMinimal_def :
    ι.IsMinimal = ∀ i : Fin k, ¬ @Isometry X _ instX.toPseudoEMetricSpace _ (ι.dropCoord i) := by
  rfl
@[simp, grind =] theorem isMinimal_iff :
    ι.IsMinimal ↔ ∀ i : Fin k, ¬ @Isometry X _ instX.toPseudoEMetricSpace _ (ι.dropCoord i) := by
  rfl

end ImplicitMetric

section Constructors
variable {X : Type*} [PseudoMetricSpace X]

/-- Construct a `MetricTreeEmbedding` from $1$-Lipschitz coordinate maps that attain `dist x y`
whenever `dist x y ≠ 0`. -/
@[expose]
def ofCoordMaps (k : ℕ) (trees : Fin k → FinMetricTree) (coord : ∀ i : Fin k, X → (trees i).Point)
    (hlip : ∀ (i : Fin k) (x y : X), dist (coord i x) (coord i y) ≤ dist x y)
    (hattain : ∀ x y : X, dist x y ≠ 0 → ∃ i : Fin k, dist x y ≤ dist (coord i x) (coord i y)) :
    MetricTreeEmbedding X k where
  trees := trees
  toFun x i := coord i x
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    refine le_antisymm ((dist_pi_le_iff dist_nonneg).mpr fun i ↦ hlip i x y) ?_
    by_cases hxy : dist x y = 0
    · rw [hxy]; exact dist_nonneg
    · obtain ⟨i, hi⟩ := hattain x y hxy
      exact hi.trans (dist_le_pi_dist (fun j ↦ coord j x) (fun j ↦ coord j y) i)
theorem ofCoordMaps_def (k : ℕ) (trees : Fin k → FinMetricTree)
    (coord : ∀ i : Fin k, X → (trees i).Point)
    (hlip : ∀ (i : Fin k) (x y : X), dist (coord i x) (coord i y) ≤ dist x y)
    (hattain : ∀ x y : X, dist x y ≠ 0 → ∃ i : Fin k, dist x y ≤ dist (coord i x) (coord i y)) :
    (ofCoordMaps k trees coord hlip hattain).trees = trees ∧
      ⇑(ofCoordMaps k trees coord hlip hattain) = fun x i ↦ coord i x := ⟨rfl, rfl⟩
@[simp, grind =] theorem ofCoordMaps_apply (k : ℕ) (trees : Fin k → FinMetricTree)
    (coord : ∀ i : Fin k, X → (trees i).Point)
    (hlip : ∀ (i : Fin k) (x y : X), dist (coord i x) (coord i y) ≤ dist x y)
    (hattain : ∀ x y : X, dist x y ≠ 0 → ∃ i : Fin k, dist x y ≤ dist (coord i x) (coord i y))
    (x : X) (i : Fin k) : ofCoordMaps k trees coord hlip hattain x i = coord i x := by rfl

/-- Empty-product `0`-tree embedding of a pseudo-metric space with identically zero distance. -/
def zeroOfDistEqZero (h0 : ∀ x y : X, dist x y = 0) : MetricTreeEmbedding X 0 :=
  ofCoordMaps 0 Fin.elim0 (fun i ↦ i.elim0) (fun i ↦ i.elim0) fun x y hne ↦ absurd (h0 x y) hne
theorem zeroOfDistEqZero_def (h0 : ∀ x y : X, dist x y = 0) :
    zeroOfDistEqZero h0 = ofCoordMaps 0 Fin.elim0 (fun i ↦ i.elim0) (fun i ↦ i.elim0)
      (fun x y hne ↦ absurd (h0 x y) hne) := by rfl

end Constructors
end MetricTreeEmbedding

section FiniteMetricRank

/-- Every finite pseudo-metric space `X` admits a metric tree embedding into `Nat.card X - 1`
segment trees via distance-from-point functions. -/
theorem exists_metricTreeEmbedding_card_sub_one (X : Type*) [PseudoMetricSpace X] [Finite X] :
    Nonempty (MetricTreeEmbedding X (Nat.card X - 1)) := by
  classical
  cases nonempty_fintype X
  by_cases hcard : Fintype.card X ≤ 1
  · have hsub : Subsingleton X := Fintype.card_le_one_iff_subsingleton.mp hcard
    have hn : Nat.card X - 1 = 0 := by rw [Nat.card_eq_fintype_card]; omega
    exact hn ▸ ⟨MetricTreeEmbedding.zeroOfDistEqZero fun x y ↦ by rw [hsub.elim x y, dist_self]⟩
  · push Not at hcard
    let x₀ : X := Classical.choice (Fintype.card_pos_iff.mp (by omega))
    have : Nonempty X := ⟨x₀⟩
    have hcompl : Fintype.card {x : X // x ≠ x₀} = Nat.card X - 1 := by
      rw [Nat.card_eq_fintype_card]; exact card_subtype_ne_eq_sub_one x₀
    let e : Fin (Nat.card X - 1) ≃ {x : X // x ≠ x₀} := (Fintype.equivFinOfCardEq hcompl).symm
    let L : Fin (Nat.card X - 1) → ℝ := fun i ↦
      max 1 (Finset.univ.sup' Finset.univ_nonempty fun y : X ↦ dist (e i).1 y)
    have hL : ∀ i, 0 < L i := fun _ ↦ lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let coord : ∀ i, X → (FinMetricTree.segment (L i) (hL i)).Point := fun i y ↦
      (FinMetricTree.segmentIccIsometryEquiv (L i) (hL i)).symm ⟨dist (e i).1 y, dist_nonneg,
        (Finset.le_sup' (fun z : X ↦ dist (e i).1 z) (Finset.mem_univ y)).trans (le_max_right _ _)⟩
    have hdc : ∀ i y z, dist (coord i y) (coord i z) = |dist (e i).1 y - dist (e i).1 z| :=
      fun i _ _ ↦ by
        rw [(FinMetricTree.segmentIccIsometryEquiv (L i) (hL i)).symm.isometry.dist_eq,
          Subtype.dist_eq, Real.dist_eq]
    refine ⟨MetricTreeEmbedding.ofCoordMaps (Nat.card X - 1)
      (fun i ↦ FinMetricTree.segment (L i) (hL i)) coord (fun i y z ↦ ?_) (fun y z hyz ↦ ?_)⟩
    · rw [hdc, dist_comm (e i).1 y, dist_comm (e i).1 z]; exact abs_dist_sub_le y z (e i).1
    · have hne_yz : y ≠ z := fun h ↦ hyz (by rw [h, dist_self])
      by_cases hy : y = x₀
      · refine ⟨e.symm ⟨z, fun h ↦ hne_yz (hy.trans h.symm)⟩, ?_⟩
        rw [hdc, e.apply_symm_apply, dist_self, sub_zero, dist_comm z y, abs_of_nonneg dist_nonneg]
      · refine ⟨e.symm ⟨y, hy⟩, ?_⟩
        rw [hdc, e.apply_symm_apply, dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg]

/-- The set `{k : ℕ | Nonempty (MetricTreeEmbedding X k)}` is nonempty for every finite `X`. -/
theorem nonempty_setOf_metricTreeEmbedding (X : Type*) [PseudoMetricSpace X] [Finite X] :
    {k : ℕ | Nonempty (MetricTreeEmbedding X k)}.Nonempty :=
  ⟨Nat.card X - 1, exists_metricTreeEmbedding_card_sub_one X⟩

/-- Phylogenetic rank of a finite pseudo-metric space `X`: the minimum `k : ℕ` for which `X`
admits an isometric embedding into an $\ell^\infty$ product of `k` finite metric trees. -/
noncomputable def metricPhylogeneticRank (X : Type*) [PseudoMetricSpace X] [Finite X] : ℕ := by
  classical exact Nat.find (nonempty_setOf_metricTreeEmbedding X)
theorem metricPhylogeneticRank_def (X : Type*) [PseudoMetricSpace X] [Finite X] :
    metricPhylogeneticRank X = sInf {k : ℕ | Nonempty (MetricTreeEmbedding X k)} := by
  classical exact (Nat.sInf_def (nonempty_setOf_metricTreeEmbedding X)).symm

/-- Every finite pseudo-metric space `X` admits a `MetricTreeEmbedding` achieving its rank. -/
theorem exists_metricTreeEmbedding_rank (X : Type*) [PseudoMetricSpace X] [Finite X] :
    Nonempty (MetricTreeEmbedding X (metricPhylogeneticRank X)) := by
  classical exact Nat.find_spec (nonempty_setOf_metricTreeEmbedding X)

/-- Any `MetricTreeEmbedding X k` bounds `metricPhylogeneticRank X` above by `k`. -/
theorem metricPhylogeneticRank_le_of_nonempty {X : Type*} [PseudoMetricSpace X] [Finite X]
    {k : ℕ} (h : Nonempty (MetricTreeEmbedding X k)) : metricPhylogeneticRank X ≤ k := by
  classical exact Nat.find_min' (nonempty_setOf_metricTreeEmbedding X) h

/-- `metricPhylogeneticRank X` is bounded above by `Nat.card X - 1`. -/
theorem metricPhylogeneticRank_le_natCard_sub_one (X : Type*) [PseudoMetricSpace X] [Finite X] :
    metricPhylogeneticRank X ≤ Nat.card X - 1 :=
  metricPhylogeneticRank_le_of_nonempty (exists_metricTreeEmbedding_card_sub_one X)

/-- A `MetricTreeEmbedding` *attains the rank* (is globally minimal) if `k` equals
`metricPhylogeneticRank X`. -/
def MetricTreeEmbedding.AttainsRank {X : Type*} {instX : PseudoMetricSpace X} [Finite X] {k : ℕ}
    (ι : @MetricTreeEmbedding X instX k) : Prop :=
  ι.rank = @metricPhylogeneticRank X instX ‹Finite X›
theorem MetricTreeEmbedding.attainsRank_def {X : Type*} {instX : PseudoMetricSpace X} [Finite X]
    {k : ℕ} (ι : @MetricTreeEmbedding X instX k) :
    ι.AttainsRank = (k = @metricPhylogeneticRank X instX ‹Finite X›) := by rfl
@[grind =] theorem MetricTreeEmbedding.attainsRank_iff {X : Type*} {instX : PseudoMetricSpace X}
    [Finite X] {k : ℕ} (ι : @MetricTreeEmbedding X instX k) :
    ι.AttainsRank ↔ k = @metricPhylogeneticRank X instX ‹Finite X› := by rfl

/-- Every globally minimal metric tree embedding (`AttainsRank`) is minimal (`IsMinimal`). -/
theorem MetricTreeEmbedding.AttainsRank.isMinimal {X : Type*} {instX : PseudoMetricSpace X}
    [Finite X] {k : ℕ} {ι : @MetricTreeEmbedding X instX k} (h : ι.AttainsRank) : ι.IsMinimal := by
  let _ : PseudoMetricSpace X := instX
  rw [MetricTreeEmbedding.attainsRank_iff] at h
  intro i hiso
  rcases k with _ | m
  · exact i.elim0
  · let ι' : MetricTreeEmbedding X m :=
      { trees := fun j ↦ ι.tree (i.succAbove j), toFun := fun x j ↦ ι x (i.succAbove j)
        isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
          have h1 : dist (fun j : Fin m ↦ ι x (i.succAbove j))
              (fun j : Fin m ↦ ι y (i.succAbove j)) ≤ dist (ι.dropCoord i x) (ι.dropCoord i y) :=
            (dist_pi_le_iff dist_nonneg).mpr fun j ↦
              dist_le_pi_dist (ι.dropCoord i x) (ι.dropCoord i y) ⟨i.succAbove j, i.succAbove_ne j⟩
          have h2 : dist (ι.dropCoord i x) (ι.dropCoord i y) ≤
              dist (fun j : Fin m ↦ ι x (i.succAbove j)) (fun j : Fin m ↦ ι y (i.succAbove j)) := by
            refine (dist_pi_le_iff dist_nonneg).mpr fun ⟨j', hj'⟩ ↦ ?_
            obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hj'
            exact dist_le_pi_dist (fun l : Fin m ↦ ι x (i.succAbove l))
              (fun l : Fin m ↦ ι y (i.succAbove l)) j
          exact (le_antisymm h1 h2).trans (hiso.dist_eq x y) }
    have hle : metricPhylogeneticRank X ≤ m := metricPhylogeneticRank_le_of_nonempty ⟨ι'⟩
    omega

end FiniteMetricRank

/-! ### 3. Graph Tree Embeddings and Graph Phylogenetic Rank -/

/-- A tree-embedding of a connected simple graph `G` into `k` finite metric trees, equipping `V`
with its shortest-walk metric `hG.metricSpace`. -/
abbrev TreeEmbedding {V : Type*} (G : SimpleGraph V) (hG : G.Connected) (k : ℕ) :=
  @MetricTreeEmbedding V hG.metricSpace.toPseudoMetricSpace k

/-- Any map out of a connected simple graph moving adjacent vertices by at most `1` is
$1$-Lipschitz with respect to shortest-walk distance. -/
theorem dist_le_graph_dist_of_adj {V Y : Type*} [PseudoMetricSpace Y] {G : SimpleGraph V}
    (hG : G.Connected) {f : V → Y} (hadj : ∀ ⦃u v : V⦄, G.Adj u v → dist (f u) (f v) ≤ 1)
    (u v : V) : dist (f u) (f v) ≤ (G.dist u v : ℝ) := by
  suffices hwalk : ∀ {a b : V} (p : G.Walk a b), dist (f a) (f b) ≤ (p.length : ℝ) by
    simpa [hG.geodesicWalk_length] using hwalk (hG.geodesicWalk u v)
  intro a b p; induction p with
  | nil => simp
  | cons hstep _ ih =>
    exact (dist_triangle _ _ _).trans ((add_le_add (hadj hstep) ih).trans_eq (by simp [add_comm]))

namespace TreeEmbedding
section ConnectedGraph
variable {V : Type*} {G : SimpleGraph V} {hG : G.Connected} {k : ℕ}

/-- Distance in the $\ell^\infty$ tree product under `ι : TreeEmbedding G hG k` equals `G.dist`. -/
theorem dist_toFun (ι : TreeEmbedding G hG k) (u v : V) :
    dist (ι u) (ι v) = (G.dist u v : ℝ) := ι.dist_apply u v

/-- Each coordinate map of a `TreeEmbedding` is $1$-Lipschitz with respect to `G.dist`. -/
theorem dist_coord_le (ι : TreeEmbedding G hG k) (i : Fin k) (u v : V) :
    dist (ι u i) (ι v i) ≤ (G.dist u v : ℝ) := MetricTreeEmbedding.dist_coord_le ι i u v

/-- Whenever `u ≠ v` or `1 ≤ k`, some tree coordinate of `ι` attains `(G.dist u v : ℝ)`. -/
theorem exists_coord_dist_eq (ι : TreeEmbedding G hG k) {u v : V} (h : u ≠ v ∨ 1 ≤ k) :
    ∃ i : Fin k, dist (ι u i) (ι v i) = (G.dist u v : ℝ) :=
  MetricTreeEmbedding.exists_coord_dist_eq ι (h.imp (fun huv ↦ by
    change (0 : ℝ) < (G.dist u v : ℝ)
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt hG.dist_eq_zero_iff.mp huv))) id)

/-- Construct a `TreeEmbedding G hG k` from $1$-Lipschitz coordinate maps into `FinMetricTree`s
that jointly attain `G.dist u v` on distinct vertices `u ≠ v`. -/
@[expose]
noncomputable def ofCoordMaps (G : SimpleGraph V) (hG : G.Connected) (k : ℕ)
    (trees : Fin k → FinMetricTree) (coord : ∀ i : Fin k, V → (trees i).Point)
    (hlip : ∀ (i : Fin k) (u v : V), dist (coord i u) (coord i v) ≤ (G.dist u v : ℝ))
    (hattain : ∀ u v : V, u ≠ v → ∃ i : Fin k, (G.dist u v : ℝ) ≤ dist (coord i u) (coord i v)) :
    TreeEmbedding G hG k :=
  @MetricTreeEmbedding.ofCoordMaps V hG.metricSpace.toPseudoMetricSpace k trees coord hlip
    fun u v huv ↦ hattain u v fun h ↦ huv (by subst h; simp)
theorem ofCoordMaps_def (G : SimpleGraph V) (hG : G.Connected) (k : ℕ)
    (trees : Fin k → FinMetricTree) (coord : ∀ i : Fin k, V → (trees i).Point)
    (hlip : ∀ (i : Fin k) (u v : V), dist (coord i u) (coord i v) ≤ (G.dist u v : ℝ))
    (hattain : ∀ u v : V, u ≠ v → ∃ i : Fin k, (G.dist u v : ℝ) ≤ dist (coord i u) (coord i v)) :
    (ofCoordMaps G hG k trees coord hlip hattain).tree = trees ∧
      ⇑(ofCoordMaps G hG k trees coord hlip hattain) = fun u i ↦ coord i u := ⟨rfl, rfl⟩

/-- Minimality criterion for `ι : TreeEmbedding G hG k` via strict inequality off coordinate `i`. -/
theorem isMinimal_iff_exists_lt (ι : TreeEmbedding G hG k) :
    ι.IsMinimal ↔ ∀ i : Fin k, ∃ u v : V, u ≠ v ∧
      ∀ j : Fin k, j ≠ i → dist (ι u j) (ι v j) < (G.dist u v : ℝ) := by
  let _ : MetricSpace V := hG.metricSpace
  rw [MetricTreeEmbedding.isMinimal_iff]
  refine forall_congr' fun i ↦ ⟨fun hnot ↦ ?_, fun ⟨u, v, huv, hlt⟩ hiso ↦ ?_⟩
  · by_contra! hall
    refine hnot (Isometry.of_dist_eq fun u v ↦ ?_)
    have hle : dist (ι.dropCoord i u) (ι.dropCoord i v) ≤ (G.dist u v : ℝ) :=
      (dist_pi_le_iff (Nat.cast_nonneg _)).mpr fun j ↦ ι.dist_coord_le j.1 u v
    by_cases huv : u = v
    · subst huv; simp
    · obtain ⟨j, hjne, hjge⟩ := hall u v huv
      exact le_antisymm hle (hjge.trans
        (dist_le_pi_dist (ι.dropCoord i u) (ι.dropCoord i v) ⟨j, hjne⟩))
  · have hpos : (0 : ℝ) < (G.dist u v : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt hG.dist_eq_zero_iff.mp huv))
    have hdrop : dist (ι.dropCoord i u) (ι.dropCoord i v) < (G.dist u v : ℝ) := by
      by_cases hne : Nonempty {j : Fin k // j ≠ i}
      · have huniv : (Finset.univ : Finset {j : Fin k // j ≠ i}).Nonempty :=
          Finset.univ_nonempty_iff.mpr hne
        obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' huniv
          fun l : {j : Fin k // j ≠ i} ↦ nndist (ι.dropCoord i u l) (ι.dropCoord i v l)
        have hsup : Finset.univ.sup
            (fun l : {j : Fin k // j ≠ i} ↦ nndist (ι.dropCoord i u l) (ι.dropCoord i v l)) =
            nndist (ι u j.1) (ι v j.1) := by rwa [← Finset.sup'_eq_sup huniv]
        exact (by rw [dist_pi_def, hsup, coe_nndist] :
          dist (ι.dropCoord i u) (ι.dropCoord i v) = dist (ι u j.1) (ι v j.1)).trans_lt
          (hlt j.1 j.2)
      · rw [not_nonempty_iff] at hne
        exact (by simp [dist_pi_def] : dist (ι.dropCoord i u) (ι.dropCoord i v) = 0).trans_lt hpos
    have heq : dist (ι.dropCoord i u) (ι.dropCoord i v) = (G.dist u v : ℝ) := hiso.dist_eq u v
    linarith

end ConnectedGraph
end TreeEmbedding

/-- Phylogenetic rank $\mathrm{prank}(G)$ of a finite connected simple graph `G`. -/
noncomputable def phylogeneticRank {V : Type*} [Finite V] (G : SimpleGraph V)
    (hG : G.Connected) : ℕ :=
  @metricPhylogeneticRank V hG.metricSpace.toPseudoMetricSpace ‹Finite V›
theorem phylogeneticRank_def {V : Type*} [Finite V] (G : SimpleGraph V) (hG : G.Connected) :
    phylogeneticRank G hG =
      @metricPhylogeneticRank V hG.metricSpace.toPseudoMetricSpace ‹Finite V› := by rfl

section GraphRankAPI
variable {V : Type*} [Finite V] {G : SimpleGraph V} {hG : G.Connected}

/-- `phylogeneticRank G hG` equals `sInf {k : ℕ | Nonempty (TreeEmbedding G hG k)}`. -/
theorem phylogeneticRank_eq_sInf (G : SimpleGraph V) (hG : G.Connected) :
    phylogeneticRank G hG = sInf {k : ℕ | Nonempty (TreeEmbedding G hG k)} :=
  @metricPhylogeneticRank_def V hG.metricSpace.toPseudoMetricSpace _

/-- Every finite connected simple graph `G` admits a `TreeEmbedding` achieving its rank. -/
theorem exists_treeEmbedding_rank (G : SimpleGraph V) (hG : G.Connected) :
    Nonempty (TreeEmbedding G hG (phylogeneticRank G hG)) :=
  @exists_metricTreeEmbedding_rank V hG.metricSpace.toPseudoMetricSpace _

/-- Any `TreeEmbedding G hG k` bounds `phylogeneticRank G hG` above by `k`. -/
theorem phylogeneticRank_le_of_nonempty {k : ℕ} (h : Nonempty (TreeEmbedding G hG k)) :
    phylogeneticRank G hG ≤ k :=
  @metricPhylogeneticRank_le_of_nonempty V hG.metricSpace.toPseudoMetricSpace _ k h

/-- `AttainsRank` on `TreeEmbedding G hG k` holds iff `k = phylogeneticRank G hG`. -/
@[simp, grind =] theorem TreeEmbedding.attainsRank_iff {k : ℕ} (ι : TreeEmbedding G hG k) :
    ι.AttainsRank ↔ k = phylogeneticRank G hG := by rfl

/-- `phylogeneticRank G hG = 0` if and only if `V` has at most one vertex (`Subsingleton V`). -/
@[simp, grind =] theorem phylogeneticRank_eq_zero_iff (G : SimpleGraph V) (hG : G.Connected) :
    phylogeneticRank G hG = 0 ↔ Subsingleton V := by
  refine ⟨fun h0 ↦ ⟨fun u v ↦ ?_⟩, fun hsub ↦ ?_⟩
  · obtain ⟨ι⟩ := h0 ▸ exists_treeEmbedding_rank G hG
    have hd : dist (ι u) (ι v) = 0 := by simp [dist_pi_def]
    exact hG.dist_eq_zero_iff.mp (Nat.cast_eq_zero.mp ((ι.dist_apply u v).symm.trans hd))
  · let _ : MetricSpace V := hG.metricSpace
    exact Nat.eq_zero_of_le_zero (phylogeneticRank_le_of_nonempty
      ⟨MetricTreeEmbedding.zeroOfDistEqZero fun u v ↦ by rw [hsub.elim u v, dist_self]⟩)

/-- `1 ≤ phylogeneticRank G hG` if and only if `V` has at least two distinct vertices. -/
@[simp, grind =] theorem one_le_phylogeneticRank_iff (G : SimpleGraph V) (hG : G.Connected) :
    1 ≤ phylogeneticRank G hG ↔ Nontrivial V := by
  have : Nonempty V := hG.nonempty
  rw [Nat.one_le_iff_ne_zero, Ne, phylogeneticRank_eq_zero_iff, not_subsingleton_iff_nontrivial]

end GraphRankAPI

/-! ### 4. Vertex Path Maps and the $|V| - 1$ Upper Bound -/

section PathMaps

/-- Maximum geodesic-walk length $\max_{a \in V} d_G(v, a)$ from `v` in a finite connected `G`. -/
noncomputable def maxDistFrom {V : Type*} [Finite V] (G : SimpleGraph V) (hG : G.Connected)
    (v : V) : ℕ := by
  classical exact (Set.finite_range fun a : V ↦ (hG.geodesicWalk v a).length).toFinset.sup id

/-- Every vertex distance `G.dist v a` is bounded above by `maxDistFrom G hG v`. -/
theorem dist_le_maxDistFrom {V : Type*} [Finite V] (G : SimpleGraph V) (hG : G.Connected)
    (v a : V) : G.dist v a ≤ maxDistFrom G hG v := by
  classical
  dsimp only [maxDistFrom]; rw [← hG.geodesicWalk_length v a]
  exact Finset.le_sup (f := id) ((Set.finite_range _).mem_toFinset.mpr ⟨a, rfl⟩)

theorem maxDistFrom_def {V : Type*} [Finite V] (G : SimpleGraph V) (hG : G.Connected) (v : V) :
    maxDistFrom G hG v = sSup (Set.range (G.dist v)) := by
  classical
  refine le_antisymm (Finset.sup_le fun d hd ↦ ?_)
    (csSup_le ⟨G.dist v v, ⟨v, rfl⟩⟩ fun _ ⟨a, ha⟩ ↦ ha ▸ dist_le_maxDistFrom G hG v a)
  obtain ⟨a, rfl⟩ := (Set.finite_range _).mem_toFinset.mp hd
  dsimp only [id_eq]; rw [hG.geodesicWalk_length]
  exact le_csSup (Set.finite_range (G.dist v)).bddAbove (Set.mem_range_self a)

private noncomputable def pathMapTreeAux : ℕ → FinMetricTree
  | 0 => FinMetricTree.trivial
  | n + 1 => FinMetricTree.segment (n + 1 : ℝ) (by positivity)

private noncomputable def pathMapAux : ∀ (D d : ℕ), d ≤ D → (pathMapTreeAux D).Point
  | 0, _, _ => Classical.choice FinMetricTree.trivial.instNonemptyPoint
  | n + 1, d, hd => (FinMetricTree.segmentIccIsometryEquiv (n + 1 : ℝ) (by positivity)).symm
      ⟨(d : ℝ), Nat.cast_nonneg d, by exact_mod_cast hd⟩

private lemma dist_pathMapAux (D a b : ℕ) (ha : a ≤ D) (hb : b ≤ D) :
    dist (pathMapAux D a ha) (pathMapAux D b hb) = |(a : ℝ) - (b : ℝ)| := by
  cases D with
  | zero =>
    obtain ⟨rfl, rfl⟩ := Nat.le_zero.mp ha, Nat.le_zero.mp hb
    have hsub : Subsingleton (pathMapTreeAux 0).Point := FinMetricTree.instSubsingletonTrivialPoint
    rw [hsub.elim (pathMapAux 0 0 ha) (pathMapAux 0 0 hb), dist_self]; simp
  | succ n =>
    change dist ((FinMetricTree.segmentIccIsometryEquiv (n + 1 : ℝ) (by positivity)).symm
        ⟨(a : ℝ), Nat.cast_nonneg a, by exact_mod_cast ha⟩)
      ((FinMetricTree.segmentIccIsometryEquiv (n + 1 : ℝ) (by positivity)).symm
        ⟨(b : ℝ), Nat.cast_nonneg b, by exact_mod_cast hb⟩) = |(a : ℝ) - (b : ℝ)|
    rw [(FinMetricTree.segmentIccIsometryEquiv (n + 1 : ℝ) _).symm.isometry.dist_eq,
      Subtype.dist_eq, Real.dist_eq]

section FixedFiniteGraph
variable {V : Type*} [Finite V] (G : SimpleGraph V) (hG : G.Connected)

/-- Interval `FinMetricTree` $\Gamma_v$ associated to the path map at vertex `v`. -/
noncomputable def pathMapTree (v : V) : FinMetricTree := pathMapTreeAux (maxDistFrom G hG v)
theorem pathMapTree_def (v : V) :
    pathMapTree G hG v = match maxDistFrom G hG v with
      | 0 => FinMetricTree.trivial
      | n + 1 => FinMetricTree.segment (n + 1 : ℝ) (by positivity) := by
  dsimp only [pathMapTree]; cases maxDistFrom G hG v <;> rfl

/-- The path map $p_v : V \to \Gamma_v$ sending `a` to coordinate `G.dist v a` along $\Gamma_v$. -/
noncomputable def pathMap (v a : V) : (pathMapTree G hG v).Point :=
  pathMapAux (maxDistFrom G hG v) (G.dist v a) (dist_le_maxDistFrom G hG v a)

/-- Exact distance under the path map $p_v$: `|(G.dist v a : ℝ) - (G.dist v b : ℝ)|`. -/
@[simp, grind =] theorem dist_pathMap (v a b : V) :
    dist (pathMap G hG v a) (pathMap G hG v b) = |(G.dist v a : ℝ) - (G.dist v b : ℝ)| :=
  dist_pathMapAux _ _ _ (dist_le_maxDistFrom G hG v a) (dist_le_maxDistFrom G hG v b)
theorem pathMap_def (v : V) : ∀ a b : V,
    dist (pathMap G hG v a) (pathMap G hG v b) = |(G.dist v a : ℝ) - (G.dist v b : ℝ)| :=
  dist_pathMap G hG v

/-- The path map $p_v$ is $1$-Lipschitz with respect to `G.dist`. -/
theorem dist_pathMap_le (v a b : V) : dist (pathMap G hG v a) (pathMap G hG v b) ≤ G.dist a b := by
  rw [dist_pathMap]
  have h1 : (G.dist v a : ℝ) ≤ (G.dist v b : ℝ) + (G.dist a b : ℝ) := by
    have ht := hG.dist_triangle (u := v) (v := b) (w := a)
    rw [@SimpleGraph.dist_comm _ G b a] at ht; exact_mod_cast ht
  have h2 : (G.dist v b : ℝ) ≤ (G.dist v a : ℝ) + (G.dist a b : ℝ) := by
    exact_mod_cast hG.dist_triangle (u := v) (v := a) (w := b)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- At the basepoint `v`, `pathMap G hG v` preserves all distances `G.dist v b`. -/
theorem dist_pathMap_self_left (v b : V) :
    dist (pathMap G hG v v) (pathMap G hG v b) = (G.dist v b : ℝ) := by
  rw [dist_pathMap, SimpleGraph.dist_self, Nat.cast_zero, zero_sub, abs_neg,
    abs_of_nonneg (Nat.cast_nonneg _)]

/-- Symmetry at the basepoint `v`: `dist (pathMap G hG v a) (pathMap G hG v v) = G.dist a v`. -/
theorem dist_pathMap_self_right (v a : V) :
    dist (pathMap G hG v a) (pathMap G hG v v) = (G.dist a v : ℝ) := by
  rw [dist_pathMap, SimpleGraph.dist_self, Nat.cast_zero, sub_zero,
    @SimpleGraph.dist_comm _ G v a, abs_of_nonneg (Nat.cast_nonneg _)]

/-- Whenever `G.dist v b = G.dist v a + G.dist a b`, `pathMap G hG v` preserves `G.dist a b`. -/
theorem dist_pathMap_eq_of_dist_eq_add {v a b : V} (h : G.dist v b = G.dist v a + G.dist a b) :
    dist (pathMap G hG v a) (pathMap G hG v b) = (G.dist a b : ℝ) := by
  rw [dist_pathMap, h, Nat.cast_add, sub_add_cancel_left, abs_neg,
    abs_of_nonneg (Nat.cast_nonneg _)]

end FixedFiniteGraph

/-- Product of `Fintype.card V - 1` vertex path maps omitting one base vertex. -/
noncomputable def TreeEmbedding.ofPathMaps {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : G.Connected) : TreeEmbedding G hG (Fintype.card V - 1) := by
  classical
  let v₀ : V := hG.nonempty.some
  let e : Fin (Fintype.card V - 1) ≃ {v : V // v ≠ v₀} :=
    (Fintype.equivFinOfCardEq (card_subtype_ne_eq_sub_one v₀)).symm
  refine TreeEmbedding.ofCoordMaps G hG (Fintype.card V - 1)
    (fun i ↦ pathMapTree G hG (e i).1) (fun i a ↦ pathMap G hG (e i).1 a)
    (fun i a b ↦ dist_pathMap_le G hG (e i).1 a b) fun a b hab ↦ ?_
  by_cases ha : a = v₀
  · refine ⟨e.symm ⟨b, fun h ↦ hab (ha.trans h.symm)⟩, ?_⟩
    rw [e.apply_symm_apply, dist_pathMap_self_right, @SimpleGraph.dist_comm _ G a b]
  · refine ⟨e.symm ⟨a, ha⟩, ?_⟩
    rw [e.apply_symm_apply, dist_pathMap_self_left]
theorem TreeEmbedding.ofPathMaps_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : G.Connected) :
    ∃ e : Fin (Fintype.card V - 1) ≃ {v : V // v ≠ hG.nonempty.some},
      (TreeEmbedding.ofPathMaps G hG).tree = (fun i ↦ pathMapTree G hG (e i).1) ∧
        ∀ i a b, dist (TreeEmbedding.ofPathMaps G hG a i) (TreeEmbedding.ofPathMaps G hG b i) =
          |(G.dist (e i).1 a : ℝ) - (G.dist (e i).1 b : ℝ)| := by
  classical
  refine ⟨(Fintype.equivFinOfCardEq (card_subtype_ne_eq_sub_one hG.nonempty.some)).symm, rfl,
    fun i a b ↦ ?_⟩
  change dist (pathMap G hG _ a) (pathMap G hG _ b) = _; exact dist_pathMap G hG _ a b

/-- Every finite connected simple graph `G` satisfies
`phylogeneticRank G hG ≤ Fintype.card V - 1`, proved via `TreeEmbedding.ofPathMaps`. -/
theorem phylogeneticRank_le_card_sub_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : G.Connected) : phylogeneticRank G hG ≤ Fintype.card V - 1 :=
  phylogeneticRank_le_of_nonempty ⟨TreeEmbedding.ofPathMaps G hG⟩

/-- Cardinality-free version of the path-map bound: `phylogeneticRank G hG ≤ Nat.card V - 1`. -/
theorem phylogeneticRank_le_natCard_sub_one {V : Type*} [Finite V] (G : SimpleGraph V)
    (hG : G.Connected) : phylogeneticRank G hG ≤ Nat.card V - 1 := by
  cases nonempty_fintype V
  simpa [Nat.card_eq_fintype_card] using phylogeneticRank_le_card_sub_one G hG

end PathMaps

/-! ### 5. Trees, Complete Graphs, and the 3-Prism Example -/

section TreeExample

/-- Unit-edge-length `MetricGraph` realization of a simple graph `G` on edge set `G.edgeSet`. -/
noncomputable def unitMetricGraph {V : Type*} (G : SimpleGraph V) :
    MetricGraph V G.edgeSet Empty :=
  MetricGraph.ofEdgeLen (fun e ↦ e.1.out.1) (fun e ↦ e.1.out.2) (fun _ ↦ 1)
    (fun _ ↦ zero_lt_one) Empty.elim
theorem unitMetricGraph_def {V : Type*} (G : SimpleGraph V) :
    unitMetricGraph G = MetricGraph.ofEdgeLen (fun e ↦ e.1.out.1) (fun e ↦ e.1.out.2)
      (fun _ ↦ 1) (fun _ ↦ zero_lt_one) Empty.elim := by rfl

private lemma unitMetricGraph_walk_of_walk {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : ∃ q : (unitMetricGraph G).Walk u v, q.length = (p.length : ℝ) := by
  induction p with
  | nil => exact ⟨.nil _, by simp⟩
  | @cons a b _ hadj _ ih =>
    obtain ⟨q, hq⟩ := ih
    let e : G.edgeSet := ⟨s(a, b), G.mem_edgeSet.mpr hadj⟩
    rcases Sym2.eq_iff.mp (Quot.out_eq e.1 : s((unitMetricGraph G).src e,
      (unitMetricGraph G).tgt e) = s(a, b)) with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · exact ⟨.consFwd e hs ht q, by change 1 + q.length = _; simp [hq, add_comm]⟩
    · exact ⟨.consBwd e ht hs q, by change 1 + q.length = _; simp [hq, add_comm]⟩

/-- A connected simple graph has a walk-preconnected unit-edge metric graph realization. -/
theorem unitMetricGraph_isPreconnected {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) : (unitMetricGraph G).IsPreconnected := fun u v ↦
  let ⟨q, _⟩ := unitMetricGraph_walk_of_walk (hG.geodesicWalk u v); ⟨q⟩

private lemma unitMetricGraph_dist_vertex {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    (u v : V) :
    @Dist.dist _ (@MetricGraph.instPseudoMetricSpacePoint _ _ _ (unitMetricGraph G)
      ⟨unitMetricGraph_isPreconnected hG⟩).toDist (.vertex u) (.vertex v) = (G.dist u v : ℝ) := by
  let Γ := unitMetricGraph G
  have : Fact Γ.IsPreconnected := ⟨unitMetricGraph_isPreconnected hG⟩
  change dist (MetricGraph.Point.vertex u : Γ.Point) (.vertex v) = (G.dist u v : ℝ)
  refine le_antisymm ?_ ?_
  · obtain ⟨q, hq⟩ := unitMetricGraph_walk_of_walk (hG.geodesicWalk u v)
    exact (Γ.dist_vertex_le_walk_length q).trans_eq (by simpa using hq)
  · have hb := le_dist_vertex_of_potential Γ (fun w ↦ (G.dist u w : ℝ)) (fun e ↦ ?_) u v
    · simpa [abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ G.dist u v)] using hb
    · have heq : s(Γ.src e, Γ.tgt e) = e.1 := Quot.out_eq e.1
      have hadj : G.Adj (Γ.src e) (Γ.tgt e) := G.mem_edgeSet.mp (heq.symm ▸ e.2)
      have hd1 : G.dist (Γ.src e) (Γ.tgt e) = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
      have ht1 : (G.dist u (Γ.tgt e) : ℝ) ≤ (G.dist u (Γ.src e) : ℝ) + 1 := by
        exact_mod_cast (hG.dist_triangle (u := u) (v := Γ.src e) (w := Γ.tgt e)).trans_eq
          (by rw [hd1])
      have ht2 : (G.dist u (Γ.src e) : ℝ) ≤ (G.dist u (Γ.tgt e) : ℝ) + 1 := by
        have h := hG.dist_triangle (u := u) (v := Γ.tgt e) (w := Γ.src e)
        rw [@SimpleGraph.dist_comm _ G (Γ.tgt e) (Γ.src e), hd1] at h; exact_mod_cast h
      change |(G.dist u (Γ.tgt e) : ℝ) - (G.dist u (Γ.src e) : ℝ)| ≤ 1
      exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The unit-edge metric graph realization of a finite combinatorial tree is a metric tree. -/
theorem unitMetricGraph_isMetricTree {V : Type*} [Finite V] {G : SimpleGraph V}
    (hT : G.IsTree) : (unitMetricGraph G).IsMetricTree := by
  classical
  cases nonempty_fintype V; rw [MetricGraph.isMetricTree_iff_card_eq]
  exact ⟨⟨hT.connected.nonempty, unitMetricGraph_isPreconnected hT.connected⟩, inferInstance,
    by simpa [SimpleGraph.edgeFinset] using hT.card_edgeFinset⟩

/-- Canonical $1$-tree embedding of any finite combinatorial tree `hT : G.IsTree`. -/
noncomputable def TreeEmbedding.ofIsTree {V : Type*} [Finite V] {G : SimpleGraph V}
    (hT : G.IsTree) : TreeEmbedding G hT.connected 1 := by
  have : Fact (unitMetricGraph G).IsPreconnected := ⟨unitMetricGraph_isPreconnected hT.connected⟩
  let e := FinMetricTree.ofIsMetricTreeIsometryEquiv (unitMetricGraph G)
    (unitMetricGraph_isMetricTree hT)
  exact TreeEmbedding.ofCoordMaps G hT.connected 1
    (fun _ ↦ FinMetricTree.ofIsMetricTree (unitMetricGraph G) (unitMetricGraph_isMetricTree hT))
    (fun _ u ↦ e.symm (.vertex u))
    (fun _ u v ↦ by
      rw [e.symm.isometry.dist_eq]; exact (unitMetricGraph_dist_vertex hT.connected u v).le)
    (fun u v _ ↦ ⟨0, by
      rw [e.symm.isometry.dist_eq]; exact (unitMetricGraph_dist_vertex hT.connected u v).ge⟩)
theorem TreeEmbedding.ofIsTree_def {V : Type*} [Finite V] {G : SimpleGraph V} (hT : G.IsTree) :
    (TreeEmbedding.ofIsTree hT).tree 0 =
      FinMetricTree.ofIsMetricTree (unitMetricGraph G) (unitMetricGraph_isMetricTree hT) := by rfl

/-- Every finite combinatorial tree has phylogenetic rank at most `1`. -/
theorem phylogeneticRank_le_one_of_isTree {V : Type*} [Finite V] {G : SimpleGraph V}
    (hT : G.IsTree) : phylogeneticRank G hT.connected ≤ 1 :=
  phylogeneticRank_le_of_nonempty ⟨TreeEmbedding.ofIsTree hT⟩

/-- Every finite combinatorial tree on `[Nontrivial V]` has phylogenetic rank `1`. -/
theorem phylogeneticRank_eq_one_of_isTree {V : Type*} [Finite V] [Nontrivial V]
    {G : SimpleGraph V} (hT : G.IsTree) : phylogeneticRank G hT.connected = 1 :=
  le_antisymm (phylogeneticRank_le_one_of_isTree hT)
    ((one_le_phylogeneticRank_iff G hT.connected).mpr inferInstance)

/-- The single-vertex edgeless graph `(⊥ : SimpleGraph Unit)` is a combinatorial tree. -/
theorem isTree_bot_unit : (⊥ : SimpleGraph Unit).IsTree where
  connected := ⟨fun u v ↦ Subsingleton.elim u v ▸ SimpleGraph.Reachable.refl u⟩
  isAcyclic _ _ hc := hc.ne_bot rfl

/-- Boundary case for single-vertex trees: `phylogeneticRank (⊥ : SimpleGraph Unit) _ = 0`. -/
@[simp, grind =] theorem phylogeneticRank_bot_unit :
    phylogeneticRank (⊥ : SimpleGraph Unit) isTree_bot_unit.connected = 0 :=
  (phylogeneticRank_eq_zero_iff _ _).mpr inferInstance

end TreeExample

section CompleteGraphExample

/-- Star metric multigraph $K_{1, |V|}$ with center `none`, leaves `some v`, and edge lengths
`1 / 2`. -/
noncomputable def starHalfMetricGraph (V : Type*) : MetricGraph (Option V) V Empty :=
  MetricGraph.ofEdgeLen (fun _ ↦ none) some (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ by norm_num) Empty.elim
theorem starHalfMetricGraph_def (V : Type*) :
    starHalfMetricGraph V = MetricGraph.ofEdgeLen (fun _ ↦ none) some (fun _ ↦ (1 / 2 : ℝ))
      (fun _ ↦ by norm_num) Empty.elim := by rfl

/-- `starHalfMetricGraph V` is walk-preconnected. -/
theorem starHalfMetricGraph_isPreconnected (V : Type*) :
    (starHalfMetricGraph V).IsPreconnected := fun x y ↦ by
  cases x with
  | none => cases y with
    | none => exact ⟨.nil none⟩ | some v => exact ⟨.consFwd v rfl rfl (.nil (some v))⟩
  | some u => cases y with
    | none => exact ⟨.consBwd u rfl rfl (.nil none)⟩
    | some v => exact ⟨.consBwd u rfl rfl (.consFwd v rfl rfl (.nil (some v)))⟩

/-- For `[Finite V]`, `starHalfMetricGraph V` is a finite metric tree. -/
theorem starHalfMetricGraph_isMetricTree (V : Type*) [Finite V] :
    (starHalfMetricGraph V).IsMetricTree := by
  cases nonempty_fintype V; rw [MetricGraph.isMetricTree_iff_card_eq]
  exact ⟨⟨⟨none⟩, starHalfMetricGraph_isPreconnected V⟩, inferInstance, Fintype.card_option.symm⟩

private lemma starHalfMetricGraph_dist_some {V : Type*} {u v : V} (huv : u ≠ v) :
    @Dist.dist _ (@MetricGraph.instPseudoMetricSpacePoint _ _ _ (starHalfMetricGraph V)
      ⟨starHalfMetricGraph_isPreconnected V⟩).toDist (.vertex (some u)) (.vertex (some v)) = 1 := by
  classical
  let Γ := starHalfMetricGraph V
  have : Fact Γ.IsPreconnected := ⟨starHalfMetricGraph_isPreconnected V⟩
  change dist (MetricGraph.Point.vertex (some u) : Γ.Point) (.vertex (some v)) = 1
  refine le_antisymm ?_ ?_
  · let p : Γ.Walk (some u) (some v) := .consBwd u rfl rfl (.consFwd v rfl rfl (.nil (some v)))
    exact (Γ.dist_vertex_le_walk_length p).trans_eq (by change (1 : ℝ) / 2 + (1 / 2 + 0) = 1; ring)
  · let φ : Option V → ℝ | none => 1 / 2 | some w => if w = u then 0 else 1
    have hb := le_dist_vertex_of_potential Γ φ (fun w ↦ by
      change |(if w = u then (0 : ℝ) else 1) - 1 / 2| ≤ 1 / 2
      split_ifs <;> norm_num) (some u) (some v)
    simpa [φ, Ne.symm huv] using hb

/-- Small finite star metric tree $K_{1, |V|}$ with edges of length `1 / 2`. -/
noncomputable def starHalfTree (V : Type*) [Finite V] : FinMetricTree :=
  FinMetricTree.ofIsMetricTree (starHalfMetricGraph V) (starHalfMetricGraph_isMetricTree V)
theorem starHalfTree_def (V : Type*) [Finite V] :
    starHalfTree V = FinMetricTree.ofIsMetricTree (starHalfMetricGraph V)
      (starHalfMetricGraph_isMetricTree V) := by rfl

/-- Explicit $1$-tree embedding of `(⊤ : SimpleGraph V)` into `starHalfTree V`. -/
noncomputable def TreeEmbedding.ofCompleteGraph (V : Type*) [Finite V] [Nonempty V] :
    TreeEmbedding (⊤ : SimpleGraph V) SimpleGraph.connected_top 1 := by
  classical
  have : Fact (starHalfMetricGraph V).IsPreconnected := ⟨starHalfMetricGraph_isPreconnected V⟩
  let e := FinMetricTree.ofIsMetricTreeIsometryEquiv (starHalfMetricGraph V)
    (starHalfMetricGraph_isMetricTree V)
  have hdist : ∀ u v : V, dist (e.symm (.vertex (some u))) (e.symm (.vertex (some v))) =
      ((⊤ : SimpleGraph V).dist u v : ℝ) := fun u v ↦ by
    rw [e.symm.isometry.dist_eq]
    by_cases huv : u = v
    · subst huv; simp
    · rw [starHalfMetricGraph_dist_some huv,
        SimpleGraph.dist_eq_one_iff_adj.mpr ((SimpleGraph.top_adj u v).mpr huv), Nat.cast_one]
  exact TreeEmbedding.ofCoordMaps (⊤ : SimpleGraph V) SimpleGraph.connected_top 1
    (fun _ ↦ starHalfTree V) (fun _ u ↦ e.symm (.vertex (some u)))
    (fun _ u v ↦ (hdist u v).le) (fun u v _ ↦ ⟨0, (hdist u v).ge⟩)
theorem TreeEmbedding.ofCompleteGraph_def (V : Type*) [Finite V] [Nonempty V] :
    (TreeEmbedding.ofCompleteGraph V).tree 0 = starHalfTree V := by rfl

/-- Every finite nonempty complete graph `(⊤ : SimpleGraph V)` has phylogenetic rank at most `1`. -/
theorem phylogeneticRank_top_le_one (V : Type*) [Finite V] [Nonempty V] :
    phylogeneticRank (⊤ : SimpleGraph V) SimpleGraph.connected_top ≤ 1 :=
  phylogeneticRank_le_of_nonempty ⟨TreeEmbedding.ofCompleteGraph V⟩

/-- For `[Nontrivial V]` ($|V| \ge 2$), `(⊤ : SimpleGraph V)` has phylogenetic rank `1`. -/
@[simp, grind =] theorem phylogeneticRank_top_eq_one (V : Type*) [Finite V] [Nontrivial V] :
    phylogeneticRank (⊤ : SimpleGraph V) SimpleGraph.connected_top = 1 :=
  le_antisymm (phylogeneticRank_top_le_one V)
    ((one_le_phylogeneticRank_iff (⊤ : SimpleGraph V) SimpleGraph.connected_top).mpr inferInstance)

end CompleteGraphExample

section PrismExample

/-- Boolean adjacency predicate of the $6$-vertex $3$-prism graph on `Fin 6` (0-indexed from
`E = {12, 13, 23, 14, 25, 45, 36, 46, 56}`). -/
def prismAdjBool (u v : Fin 6) : Bool :=
  decide ((u.1, v.1) ∈
    ([(0, 1), (1, 0), (0, 2), (2, 0), (1, 2), (2, 1), (0, 3), (3, 0), (1, 4), (4, 1),
      (3, 4), (4, 3), (2, 5), (5, 2), (3, 5), (5, 3), (4, 5), (5, 4)] : List (ℕ × ℕ)))
theorem prismAdjBool_def (u v : Fin 6) :
    prismAdjBool u v = decide ((u.1, v.1) ∈
      ([(0, 1), (1, 0), (0, 2), (2, 0), (1, 2), (2, 1), (0, 3), (3, 0), (1, 4), (4, 1),
        (3, 4), (4, 3), (2, 5), (5, 2), (3, 5), (5, 3), (4, 5), (5, 4)] : List (ℕ × ℕ))) := by rfl

/-- The $6$-vertex $3$-prism graph (`K_3 □ K_2`) on `Fin 6`. -/
def prismGraph : SimpleGraph (Fin 6) where
  Adj u v := prismAdjBool u v = true
  symm := ⟨fun u v h ↦ by revert u v h; decide⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩
theorem prismGraph_def : prismGraph.Adj = fun u v ↦ prismAdjBool u v = true := by rfl
@[simp, grind =] theorem prismGraph_adj_iff (u v : Fin 6) :
    prismGraph.Adj u v ↔ prismAdjBool u v = true := by rfl
/-- Decidability of adjacency in `prismGraph`. -/
instance instDecidableRelPrismGraphAdj : DecidableRel prismGraph.Adj :=
  fun u v ↦ by rw [prismGraph_adj_iff]; infer_instance

private lemma prismGraph_exists_walk_le_two (u v : Fin 6) :
    ∃ p : prismGraph.Walk u v, p.length ≤ 2 := by
  have hmid : ∀ a b : Fin 6, a ≠ b → ¬ prismGraph.Adj a b →
      ∃ w : Fin 6, prismGraph.Adj a w ∧ prismGraph.Adj w b := by
    simp only [prismGraph_adj_iff]; decide
  by_cases huv : u = v
  · subst huv; exact ⟨.nil, by simp⟩
  · by_cases hadj : prismGraph.Adj u v
    · exact ⟨.cons hadj .nil, by simp⟩
    · obtain ⟨w, h1, h2⟩ := hmid u v huv hadj; exact ⟨.cons h1 (.cons h2 .nil), by simp⟩

/-- The $3$-prism graph `prismGraph` is connected. -/
theorem prismGraph_connected : prismGraph.Connected where
  preconnected u v := let ⟨p, _⟩ := prismGraph_exists_walk_le_two u v; ⟨p⟩

/-- Exact shortest-walk distance formula on `prismGraph`. -/
theorem prismGraph_dist_eq (u v : Fin 6) :
    prismGraph.dist u v = if u = v then 0 else if prismGraph.Adj u v then 1 else 2 := by
  split_ifs with huv hadj
  · subst huv; simp
  · exact SimpleGraph.dist_eq_one_iff_adj.mpr hadj
  · obtain ⟨p, hp⟩ := prismGraph_exists_walk_le_two u v
    have hle : prismGraph.dist u v ≤ 2 := (SimpleGraph.dist_le p).trans hp
    have hne0 : prismGraph.dist u v ≠ 0 := mt prismGraph_connected.dist_eq_zero_iff.mp huv
    have hne1 : prismGraph.dist u v ≠ 1 := fun h1 ↦ hadj (SimpleGraph.dist_eq_one_iff_adj.mp h1)
    omega

/-- Base vertices `0, 2, 1 : Fin 6` (1-indexed `1, 3, 2`) generating
$\Gamma_1, \Gamma_2, \Gamma_3$. -/
def prismBaseVertex : Fin 3 → Fin 6 | 0 => 0 | 1 => 2 | 2 => 1
theorem prismBaseVertex_def :
    prismBaseVertex 0 = 0 ∧ prismBaseVertex 1 = 2 ∧ prismBaseVertex 2 = 1 := ⟨rfl, rfl, rfl⟩
@[simp, grind =] theorem prismBaseVertex_zero : prismBaseVertex 0 = 0 := by rfl
@[simp, grind =] theorem prismBaseVertex_one : prismBaseVertex 1 = 2 := by rfl
@[simp, grind =] theorem prismBaseVertex_two : prismBaseVertex 2 = 1 := by rfl

private def prismDistVal (a b : Fin 6) : ℕ :=
  if a = b then 0 else if prismAdjBool a b then 1 else 2
private lemma prismGraph_dist_eq_val (a b : Fin 6) : prismGraph.dist a b = prismDistVal a b := by
  rw [prismGraph_dist_eq]; simp only [prismDistVal, prismGraph_adj_iff]

/-- Explicit $3$-path tree embedding $\iota = (\iota_1, \iota_2, \iota_3)$ of `prismGraph`. -/
noncomputable def prismTreeEmbedding : TreeEmbedding prismGraph prismGraph_connected 3 :=
  TreeEmbedding.ofCoordMaps prismGraph prismGraph_connected 3
    (fun i ↦ pathMapTree prismGraph prismGraph_connected (prismBaseVertex i))
    (fun i u ↦ pathMap prismGraph prismGraph_connected (prismBaseVertex i) u)
    (fun i u v ↦ dist_pathMap_le prismGraph prismGraph_connected (prismBaseVertex i) u v)
    (fun u v huv ↦ by
      have hcheck : ∀ a b : Fin 6, a ≠ b → ∃ i : Fin 3, prismDistVal a b ≤
          max (prismDistVal (prismBaseVertex i) a) (prismDistVal (prismBaseVertex i) b) -
            min (prismDistVal (prismBaseVertex i) a) (prismDistVal (prismBaseVertex i) b) := by
        intro a b; fin_cases a <;> fin_cases b <;> decide
      obtain ⟨i, hi⟩ := hcheck u v huv; refine ⟨i, ?_⟩
      rw [dist_pathMap, prismGraph_dist_eq_val u v, prismGraph_dist_eq_val (prismBaseVertex i) u,
        prismGraph_dist_eq_val (prismBaseVertex i) v, ← nat_max_sub_min_cast]
      exact_mod_cast hi)
theorem prismTreeEmbedding_def (u : Fin 6) (i : Fin 3) :
    prismTreeEmbedding.tree i = pathMapTree prismGraph prismGraph_connected (prismBaseVertex i) ∧
      dist (prismTreeEmbedding u i) (prismTreeEmbedding u i) = 0 := ⟨rfl, dist_self _⟩

private lemma dist_prismTreeEmbedding_coord (u v : Fin 6) (i : Fin 3) :
    dist (prismTreeEmbedding u i) (prismTreeEmbedding v i) =
      |(prismDistVal (prismBaseVertex i) u : ℝ) - (prismDistVal (prismBaseVertex i) v : ℝ)| := by
  change dist (pathMap prismGraph prismGraph_connected (prismBaseVertex i) u)
      (pathMap prismGraph prismGraph_connected (prismBaseVertex i) v) = _
  rw [dist_pathMap, prismGraph_dist_eq_val, prismGraph_dist_eq_val]

/-- The explicit $3$-path tree embedding `prismTreeEmbedding` of `prismGraph` is minimal. -/
theorem prismTreeEmbedding_isMinimal : prismTreeEmbedding.IsMinimal := by
  rw [TreeEmbedding.isMinimal_iff_exists_lt]
  have hcert : ∀ i : Fin 3, ∃ u v : Fin 6, u ≠ v ∧ ∀ j : Fin 3, j ≠ i →
      max (prismDistVal (prismBaseVertex j) u) (prismDistVal (prismBaseVertex j) v) -
        min (prismDistVal (prismBaseVertex j) u) (prismDistVal (prismBaseVertex j) v) <
        prismDistVal u v := fun i ↦ by fin_cases i <;> decide
  intro i; obtain ⟨u, v, huv, hj⟩ := hcert i; refine ⟨u, v, huv, fun j hjne ↦ ?_⟩
  rw [dist_prismTreeEmbedding_coord, prismGraph_dist_eq_val u v, ← nat_max_sub_min_cast]
  exact_mod_cast hj j hjne

/-- The $6$-vertex $3$-prism graph has phylogenetic rank at most `3`. -/
theorem phylogeneticRank_prismGraph_le_three :
    phylogeneticRank prismGraph prismGraph_connected ≤ 3 :=
  phylogeneticRank_le_of_nonempty ⟨prismTreeEmbedding⟩

end PrismExample

/-! ### 6. Isometric Subgraphs and Monotonicity of Phylogenetic Rank -/

section IsometricSubgraphs

/-- A vertex map `f : W → V` realizes `H : SimpleGraph W` as an *isometric subgraph* of
`G : SimpleGraph V` if `f` preserves adjacency and shortest-walk distances. -/
def IsIsometricMap {V W : Type*} (H : SimpleGraph W) (G : SimpleGraph V) (f : W → V) : Prop :=
  (∀ ⦃x y : W⦄, H.Adj x y → G.Adj (f x) (f y)) ∧ ∀ x y : W, G.dist (f x) (f y) = H.dist x y
theorem isIsometricMap_def {V W : Type*} (H : SimpleGraph W) (G : SimpleGraph V) (f : W → V) :
    IsIsometricMap H G f = ((∀ ⦃x y : W⦄, H.Adj x y → G.Adj (f x) (f y)) ∧
      ∀ x y : W, G.dist (f x) (f y) = H.dist x y) := by rfl
@[simp, grind =] theorem isIsometricMap_iff {V W : Type*} (H : SimpleGraph W) (G : SimpleGraph V)
    (f : W → V) : IsIsometricMap H G f ↔ (∀ ⦃x y : W⦄, H.Adj x y → G.Adj (f x) (f y)) ∧
      ∀ x y : W, G.dist (f x) (f y) = H.dist x y := by rfl

section MapProperties
variable {V W : Type*} {H : SimpleGraph W} {G : SimpleGraph V} {f : W → V}

/-- Every isometric subgraph map preserves and reflects adjacency. -/
theorem IsIsometricMap.adj_iff (hf : IsIsometricMap H G f) {x y : W} :
    G.Adj (f x) (f y) ↔ H.Adj x y := by
  rw [isIsometricMap_iff] at hf
  exact ⟨fun hadj ↦ SimpleGraph.dist_eq_one_iff_adj.mp
    ((hf.2 x y).symm.trans (SimpleGraph.dist_eq_one_iff_adj.mpr hadj)), fun hadj ↦ hf.1 hadj⟩

/-- An isometric map out of a connected simple graph `H` is injective. -/
theorem IsIsometricMap.injective (hH : H.Connected) (hf : IsIsometricMap H G f) :
    Function.Injective f := by
  rw [isIsometricMap_iff] at hf; intro x y hxy
  exact hH.dist_eq_zero_iff.mp (by rw [← hf.2 x y, hxy, SimpleGraph.dist_self])

/-- Every isometric subgraph map out of a connected graph `H` is an induced-subgraph embedding. -/
def IsIsometricMap.toEmbedding (hH : H.Connected) (hf : IsIsometricMap H G f) : H ↪g G :=
  ⟨⟨f, hf.injective hH⟩, hf.adj_iff⟩
theorem IsIsometricMap.toEmbedding_def (hH : H.Connected) (hf : IsIsometricMap H G f) :
    ⇑(hf.toEmbedding hH) = f := by rfl
@[simp, grind =] theorem IsIsometricMap.toEmbedding_apply (hH : H.Connected)
    (hf : IsIsometricMap H G f) (x : W) : hf.toEmbedding hH x = f x := by rfl

end MapProperties

/-- Composition of isometric subgraph maps is an isometric subgraph map. -/
theorem IsIsometricMap.comp {U V W : Type*} {K : SimpleGraph U} {H : SimpleGraph W}
    {G : SimpleGraph V} {g : U → W} {f : W → V}
    (hg : IsIsometricMap K H g) (hf : IsIsometricMap H G f) : IsIsometricMap K G (f ∘ g) := by
  rw [isIsometricMap_iff] at hg hf ⊢
  exact ⟨fun _ _ hadj ↦ hf.1 (hg.1 hadj), fun x y ↦ (hf.2 (g x) (g y)).trans (hg.2 x y)⟩

/-- Every graph isomorphism `e : H ≃g G` is an isometric map. -/
theorem IsIsometricMap.ofIso {V W : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    (e : H ≃g G) : IsIsometricMap H G e := by
  rw [isIsometricMap_iff]; exact ⟨fun _ _ hadj ↦ e.map_rel_iff.mpr hadj, fun x y ↦ e.dist_eq x y⟩

/-- A vertex subset `S : Set V` induces an *isometric subgraph* `G.induce S` if induced distance
agrees with ambient distance in `G`. -/
def IsIsometricSubgraphSet {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ x y : S, G.dist x.1 y.1 = (G.induce S).dist x y
theorem isIsometricSubgraphSet_def {V : Type*} (G : SimpleGraph V) (S : Set V) :
    IsIsometricSubgraphSet G S = ∀ x y : S, G.dist x.1 y.1 = (G.induce S).dist x y := by rfl
@[simp, grind =] theorem isIsometricSubgraphSet_iff {V : Type*} (G : SimpleGraph V) (S : Set V) :
    IsIsometricSubgraphSet G S ↔ ∀ x y : S, G.dist x.1 y.1 = (G.induce S).dist x y := by rfl

/-- `IsIsometricSubgraphSet G S` is equivalent to `IsIsometricMap (G.induce S) G Subtype.val`. -/
theorem isIsometricSubgraphSet_iff_isIsometricMap {V : Type*} (G : SimpleGraph V) (S : Set V) :
    IsIsometricSubgraphSet G S ↔ IsIsometricMap (G.induce S) G Subtype.val := by
  rw [isIsometricSubgraphSet_iff, isIsometricMap_iff]
  exact ⟨fun h ↦ ⟨fun _ _ hadj ↦ hadj, h⟩, fun h ↦ h.2⟩

/-- Turn `IsIsometricSubgraphSet G S` into `IsIsometricMap (G.induce S) G Subtype.val`. -/
theorem IsIsometricSubgraphSet.isIsometricMap {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hS : IsIsometricSubgraphSet G S) : IsIsometricMap (G.induce S) G Subtype.val :=
  (isIsometricSubgraphSet_iff_isIsometricMap G S).mp hS

/-- Restriction of a `TreeEmbedding` of `G` along an isometric subgraph map `f : W → V`. -/
@[expose]
noncomputable def TreeEmbedding.compIsometricMap {V W : Type*} {H : SimpleGraph W}
    {G : SimpleGraph V} (hH : H.Connected) (hG : G.Connected) {f : W → V}
    (hf : IsIsometricMap H G f) {k : ℕ} (ι : TreeEmbedding G hG k) : TreeEmbedding H hH k :=
  @MetricTreeEmbedding.mk W hH.metricSpace.toPseudoMetricSpace k ι.tree (⇑ι ∘ f) (by
    let _ : MetricSpace W := hH.metricSpace
    refine Isometry.of_dist_eq fun x y ↦ ?_
    rw [Function.comp_apply, Function.comp_apply, ι.dist_apply]
    change (G.dist (f x) (f y) : ℝ) = (H.dist x y : ℝ)
    rw [(isIsometricMap_iff H G f).mp hf |>.2 x y])
theorem TreeEmbedding.compIsometricMap_def {V W : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    (hH : H.Connected) (hG : G.Connected) {f : W → V} (hf : IsIsometricMap H G f)
    {k : ℕ} (ι : TreeEmbedding G hG k) :
    (ι.compIsometricMap hH hG hf).tree = ι.tree ∧
      ⇑(ι.compIsometricMap hH hG hf) = ⇑ι ∘ f := ⟨rfl, rfl⟩
@[simp, grind =] theorem TreeEmbedding.compIsometricMap_apply {V W : Type*} {H : SimpleGraph W}
    {G : SimpleGraph V} (hH : H.Connected) (hG : G.Connected) {f : W → V}
    (hf : IsIsometricMap H G f) {k : ℕ} (ι : TreeEmbedding G hG k) (x : W) :
    ι.compIsometricMap hH hG hf x = ι (f x) := by rfl

/-- Monotonicity of phylogenetic rank under isometric subgraphs: if `H` embeds isometrically into
`G`, then `phylogeneticRank H hH ≤ phylogeneticRank G hG`. -/
theorem phylogeneticRank_le_of_isIsometricMap {V W : Type*} [Finite W] [Finite V]
    {H : SimpleGraph W} {G : SimpleGraph V} (hH : H.Connected) (hG : G.Connected)
    {f : W → V} (hf : IsIsometricMap H G f) :
    phylogeneticRank H hH ≤ phylogeneticRank G hG :=
  let ⟨ι⟩ := exists_treeEmbedding_rank G hG
  phylogeneticRank_le_of_nonempty ⟨ι.compIsometricMap hH hG hf⟩

/-- Induced-subset specialization of isometric-subgraph rank monotonicity. -/
theorem phylogeneticRank_induce_le_of_isIsometricSubgraphSet {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) {S : Set V} (hSconn : (G.induce S).Connected)
    (hS : IsIsometricSubgraphSet G S) :
    phylogeneticRank (G.induce S) hSconn ≤ phylogeneticRank G hG :=
  phylogeneticRank_le_of_isIsometricMap hSconn hG hS.isIsometricMap

/-- Graph isomorphisms preserve phylogenetic rank. -/
theorem phylogeneticRank_eq_of_iso {V W : Type*} [Finite W] [Finite V]
    {H : SimpleGraph W} {G : SimpleGraph V} (hH : H.Connected) (hG : G.Connected)
    (e : H ≃g G) : phylogeneticRank H hH = phylogeneticRank G hG :=
  le_antisymm
    (phylogeneticRank_le_of_isIsometricMap hH hG (IsIsometricMap.ofIso e))
    (phylogeneticRank_le_of_isIsometricMap hG hH (IsIsometricMap.ofIso e.symm))

end IsometricSubgraphs

end Papers.arxiv_2609_19372
