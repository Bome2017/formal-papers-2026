module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gyeongwon Jeong, Seonghun Park, Hongseok
   Yang, "An Introduction to Razborov's Flag Algebra as a Proof System for Extremal Graph
   Theory", arXiv:2601.12741 (v1), https://arxiv.org/abs/2601.12741. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_12741.LabelledVariant
public import Papers.arxiv_2601_12741.SyntaxSemantics

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Three-Vertex Pattern Graphs, Size-1 Labelled Flags, and Sum-of-Squares Expansion

This module formalizes the concrete 3-vertex unlabelled pattern graphs on $[3]$, the size-1 type
$\tau_1$ on $[1]$, the two 2-vertex and six 3-vertex $\tau_1$-labelled flags, their completeness
up to isomorphism, the upward decomposition of $K_2$ on $[3]$, and the $\tau_1$-labelled product
elimination and sum-of-squares derivation used to prove Mantel's theorem and Goodman's bound.

## Main declarations

* `Papers.arxiv_2601_12741.iThreeGraph`, `Papers.arxiv_2601_12741.eThreeGraph`,
  `Papers.arxiv_2601_12741.pThreeGraph`, `Papers.arxiv_2601_12741.kThreeGraph`,
  `Papers.arxiv_2601_12741.threeVertexGraphSet`,
  `Papers.arxiv_2601_12741.isCompleteGraphSet_three`: the four canonical 3-vertex graphs on
  $[3]$ and their completeness up to isomorphism.
* `Papers.arxiv_2601_12741.inducedDensity_k2_iThreeGraph`,
  `Papers.arxiv_2601_12741.inducedDensity_k2_eThreeGraph`,
  `Papers.arxiv_2601_12741.inducedDensity_k2_pThreeGraph`,
  `Papers.arxiv_2601_12741.inducedDensity_k2_kThreeGraph`,
  `Papers.arxiv_2601_12741.valid_mantel_density_decomposition`: induced $K_2$-densities and
  upward decomposition of $K_2$ over 3-vertex pattern graphs.
* `Papers.arxiv_2601_12741.singlePointType`, `Papers.arxiv_2601_12741.lITwoGraph`,
  `Papers.arxiv_2601_12741.lETwoGraph`, `Papers.arxiv_2601_12741.lIThreeGraph`,
  `Papers.arxiv_2601_12741.lEThreeCGraph`, `Papers.arxiv_2601_12741.lEThreeBGraph`,
  `Papers.arxiv_2601_12741.lPThreeCGraph`, `Papers.arxiv_2601_12741.lPThreeBGraph`,
  `Papers.arxiv_2601_12741.lKThreeGraph`, `Papers.arxiv_2601_12741.threeVertexFlagSet`,
  `Papers.arxiv_2601_12741.isComplete_threeVertexFlagSet`: size-1 type $\tau_1$, 2- and 3-vertex
  $\tau_1$-labelled flags, and completeness up to $\tau_1$-isomorphism.
* `Papers.arxiv_2601_12741.valid_mul_lITwo_lITwo`,
  `Papers.arxiv_2601_12741.valid_mul_lITwo_lETwo`,
  `Papers.arxiv_2601_12741.valid_mul_lETwo_lETwo`,
  `Papers.arxiv_2601_12741.sixFlagLinearExpr`,
  `Papers.arxiv_2601_12741.valid_labelled_sq_lITwo_sub_lETwo_eq`,
  `Papers.arxiv_2601_12741.valid_labelled_sixFlagLinearExpr_ge_zero`: disjoint-pair product
  eliminations and the $\tau_1$-labelled sum-of-squares inequality.

## Source correspondence

* `paper.tex`, lines 72–219 (TikZ pattern definitions),
  lines 674–683, and lines 1073–1103 (size-1 type
  $\tau$, 2- and 3-vertex $\tau$-labelled flags, multiplication elimination, and sum-of-squares
  derivation) in `arXiv:2601.12741v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_12741

open Filter SimpleGraph Topology

/-! ### 1. Concrete 3-vertex unlabelled graphs on $[3]$ -/

private def v3_1 : ↥(natIcc 3) := ⟨1, mem_natIcc.mpr ⟨by omega, by omega⟩⟩
private def v3_2 : ↥(natIcc 3) := ⟨2, mem_natIcc.mpr ⟨by omega, by omega⟩⟩
private def v3_3 : ↥(natIcc 3) := ⟨3, mem_natIcc.mpr ⟨by omega, by omega⟩⟩

private lemma v3_1_ne_2 : v3_1 ≠ v3_2 :=
  fun h ↦ by have := congrArg Subtype.val h; norm_num [v3_1, v3_2] at this
private lemma v3_1_ne_3 : v3_1 ≠ v3_3 :=
  fun h ↦ by have := congrArg Subtype.val h; norm_num [v3_1, v3_3] at this
private lemma v3_2_ne_3 : v3_2 ≠ v3_3 :=
  fun h ↦ by have := congrArg Subtype.val h; norm_num [v3_2, v3_3] at this

private lemma mem_natIcc_three_cases (x : ↥(natIcc 3)) : x = v3_1 ∨ x = v3_2 ∨ x = v3_3 := by
  have hx := mem_natIcc.mp x.2
  rcases (by omega : x.1 = 1 ∨ x.1 = 2 ∨ x.1 = 3) with h1 | h2 | h3
  · exact Or.inl (Subtype.ext h1)
  · exact Or.inr (Or.inl (Subtype.ext h2))
  · exact Or.inr (Or.inr (Subtype.ext h3))

/-- The edgeless 3-vertex graph $I_3$ on $[3]$. -/
@[expose] def iThreeGraph : NatGraph := edgelessNatGraph 3
/-- The single-edge 3-vertex graph on $[3]$ with edge $\{2, 3\}$ and isolated vertex $1$. -/
@[expose] def eThreeGraph : NatGraph :=
  ⟨natIcc 3, SimpleGraph.fromRel (fun x y : ↥(natIcc 3) ↦ x.1 = 2 ∧ y.1 = 3)⟩
/-- The 2-edge path graph $P_3$ on $[3]$ with edges $\{1, 2\}$ and $\{2, 3\}$ (centre $2$). -/
@[expose] def pThreeGraph : NatGraph := pathNatGraph 3
/-- The 3-edge complete graph $K_3$ on $[3]$. -/
@[expose] def kThreeGraph : NatGraph := completeNatGraph 3

@[simp] lemma iThreeGraph_verts : iThreeGraph.verts = natIcc 3 := rfl
@[simp] lemma eThreeGraph_verts : eThreeGraph.verts = natIcc 3 := rfl
@[simp] lemma pThreeGraph_verts : pThreeGraph.verts = natIcc 3 := rfl
@[simp] lemma kThreeGraph_verts : kThreeGraph.verts = natIcc 3 := rfl
@[simp] lemma iThreeGraph_order : iThreeGraph.order = 3 := by simp [iThreeGraph]
@[simp] lemma eThreeGraph_order : eThreeGraph.order = 3 := by simp [eThreeGraph]
@[simp] lemma pThreeGraph_order : pThreeGraph.order = 3 := by simp [pThreeGraph]
@[simp] lemma kThreeGraph_order : kThreeGraph.order = 3 := by simp [kThreeGraph]

/-- Adjacency characterization in `eThreeGraph`: only $\{2, 3\}$ is an edge. -/
lemma eThreeGraph_adj (x y : ↥(natIcc 3)) :
    eThreeGraph.graph.Adj x y ↔ (x.1 = 2 ∧ y.1 = 3) ∨ (x.1 = 3 ∧ y.1 = 2) := by
  change (SimpleGraph.fromRel _).Adj x y ↔ _; rw [SimpleGraph.fromRel_adj]
  refine ⟨fun ⟨_, h⟩ ↦ h.elim Or.inl fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩, fun h ↦ ⟨fun hxy ↦ ?_, ?_⟩⟩
  · have := congrArg Subtype.val hxy; omega
  · exact h.elim Or.inl fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩

/-- Adjacency characterization in `pThreeGraph`: edges are $\{1, 2\}$ and $\{2, 3\}$. -/
lemma pThreeGraph_adj (x y : ↥(natIcc 3)) :
    pThreeGraph.graph.Adj x y ↔ x.1 + 1 = y.1 ∨ y.1 + 1 = x.1 := by
  change (pathGraph 3).Adj ((finEquivNatIcc 3).symm x) ((finEquivNatIcc 3).symm y) ↔ _
  rw [pathGraph_adj, finEquivNatIcc_symm_apply_coe, finEquivNatIcc_symm_apply_coe]
  have := mem_natIcc.mp x.2; have := mem_natIcc.mp y.2; omega

private lemma eThree_adj_2_3 : eThreeGraph.graph.Adj v3_2 v3_3 := by
  rw [eThreeGraph_adj]; exact Or.inl ⟨rfl, rfl⟩
private lemma eThree_not_adj_1 (y : ↥(natIcc 3)) : ¬ eThreeGraph.graph.Adj v3_1 y := by
  rw [eThreeGraph_adj]; change ¬ ((1 = 2 ∧ _) ∨ (1 = 3 ∧ _)); omega
private lemma eThree_not_adj_2_1 : ¬ eThreeGraph.graph.Adj v3_2 v3_1 :=
  fun h ↦ eThree_not_adj_1 v3_2 h.symm
private lemma pThree_adj_1_2 : pThreeGraph.graph.Adj v3_1 v3_2 := by rw [pThreeGraph_adj]; left; rfl
private lemma pThree_adj_2_3 : pThreeGraph.graph.Adj v3_2 v3_3 := by rw [pThreeGraph_adj]; left; rfl
private lemma pThree_not_adj_1_3 : ¬ pThreeGraph.graph.Adj v3_1 v3_3 := by
  rw [pThreeGraph_adj]; change ¬ (1 + 1 = 3 ∨ 3 + 1 = 1); omega
private lemma adj_false_iff {P : Prop} (h : ¬ P) : P ↔ false = true :=
  ⟨fun hp ↦ (h hp).elim, Bool.noConfusion⟩
private lemma adj_true_iff {P : Prop} (h : P) : P ↔ true = true := ⟨fun _ ↦ rfl, fun _ ↦ h⟩

private lemma not_isIso_of_bot_left {G : NatGraph} {u v : ↥G.verts} (hadj : G.graph.Adj u v) :
    ¬ iThreeGraph.IsIso G := by
  rw [NatGraph.isIso_def]; rintro ⟨e⟩; exact e.symm.map_rel_iff.mpr hadj
private lemma not_isIso_of_top_right {H : NatGraph} {u v : ↥H.verts} (hne : u ≠ v)
    (hnadj : ¬ H.graph.Adj u v) : ¬ H.IsIso kThreeGraph := by
  rw [NatGraph.isIso_def]; rintro ⟨e⟩; exact hnadj (e.map_rel_iff.mp (e.injective.ne hne))

/-- `iThreeGraph` and `eThreeGraph` are not isomorphic. -/
theorem not_isIso_iThree_eThree : ¬ iThreeGraph.IsIso eThreeGraph :=
  not_isIso_of_bot_left eThree_adj_2_3
/-- `iThreeGraph` and `pThreeGraph` are not isomorphic. -/
theorem not_isIso_iThree_pThree : ¬ iThreeGraph.IsIso pThreeGraph :=
  not_isIso_of_bot_left pThree_adj_1_2
/-- `iThreeGraph` and `kThreeGraph` are not isomorphic. -/
theorem not_isIso_iThree_kThree : ¬ iThreeGraph.IsIso kThreeGraph :=
  not_isIso_of_bot_left (G := kThreeGraph) v3_1_ne_2

/-- `eThreeGraph` and `pThreeGraph` are not isomorphic. -/
theorem not_isIso_eThree_pThree : ¬ eThreeGraph.IsIso pThreeGraph := by
  rw [NatGraph.isIso_def]; rintro ⟨e⟩
  have hhas : ∃ w : ↥(natIcc 3), pThreeGraph.graph.Adj (e v3_1) w := by
    rcases mem_natIcc_three_cases (e v3_1) with h1 | h2 | h3
    · exact ⟨v3_2, h1.symm ▸ pThree_adj_1_2⟩
    · exact ⟨v3_3, h2.symm ▸ pThree_adj_2_3⟩
    · exact ⟨v3_2, h3.symm ▸ pThree_adj_2_3.symm⟩
  rcases hhas with ⟨w, hw⟩
  have hw' : pThreeGraph.graph.Adj (e v3_1) (e (e.symm w)) := (e.apply_symm_apply w).symm ▸ hw
  exact eThree_not_adj_1 (e.symm w) (e.map_rel_iff.mp hw')

/-- `eThreeGraph` and `kThreeGraph` are not isomorphic. -/
theorem not_isIso_eThree_kThree : ¬ eThreeGraph.IsIso kThreeGraph :=
  not_isIso_of_top_right v3_1_ne_2 (eThree_not_adj_1 v3_2)
/-- `pThreeGraph` and `kThreeGraph` are not isomorphic. -/
theorem not_isIso_pThree_kThree : ¬ pThreeGraph.IsIso kThreeGraph :=
  not_isIso_of_top_right v3_1_ne_3 pThree_not_adj_1_3

/-- `iThreeGraph` and `eThreeGraph` are distinct `NatGraph` values. -/
theorem iThreeGraph_ne_eThreeGraph : iThreeGraph ≠ eThreeGraph :=
  fun h ↦ not_isIso_iThree_eThree (h ▸ .refl _)
/-- `iThreeGraph` and `pThreeGraph` are distinct `NatGraph` values. -/
theorem iThreeGraph_ne_pThreeGraph : iThreeGraph ≠ pThreeGraph :=
  fun h ↦ not_isIso_iThree_pThree (h ▸ .refl _)
/-- `iThreeGraph` and `kThreeGraph` are distinct `NatGraph` values. -/
theorem iThreeGraph_ne_kThreeGraph : iThreeGraph ≠ kThreeGraph :=
  fun h ↦ not_isIso_iThree_kThree (h ▸ .refl _)
/-- `eThreeGraph` and `pThreeGraph` are distinct `NatGraph` values. -/
theorem eThreeGraph_ne_pThreeGraph : eThreeGraph ≠ pThreeGraph :=
  fun h ↦ not_isIso_eThree_pThree (h ▸ .refl _)
/-- `eThreeGraph` and `kThreeGraph` are distinct `NatGraph` values. -/
theorem eThreeGraph_ne_kThreeGraph : eThreeGraph ≠ kThreeGraph :=
  fun h ↦ not_isIso_eThree_kThree (h ▸ .refl _)
/-- `pThreeGraph` and `kThreeGraph` are distinct `NatGraph` values. -/
theorem pThreeGraph_ne_kThreeGraph : pThreeGraph ≠ kThreeGraph :=
  fun h ↦ not_isIso_pThree_kThree (h ▸ .refl _)

/-- The canonical 4-element set $\{I_3, E_3, P_3, K_3\}$ of pattern graphs on $[3]$. -/
noncomputable def threeVertexGraphSet : Finset NatGraph := by
  classical exact {iThreeGraph, eThreeGraph, pThreeGraph, kThreeGraph}

@[simp] lemma mem_threeVertexGraphSet {H : NatGraph} :
    H ∈ threeVertexGraphSet ↔
      H = iThreeGraph ∨ H = eThreeGraph ∨ H = pThreeGraph ∨ H = kThreeGraph := by
  classical simp [threeVertexGraphSet]

private lemma sum_threeVertexGraphSet {M : Type*} [AddCommMonoid M] (f : NatGraph → M) :
    ∑ H ∈ threeVertexGraphSet, f H =
      f iThreeGraph + f eThreeGraph + f pThreeGraph + f kThreeGraph := by
  classical
  change ∑ H ∈ ({iThreeGraph, eThreeGraph, pThreeGraph, kThreeGraph} : Finset NatGraph), f H = _
  rw [Finset.sum_insert (by simp [iThreeGraph_ne_eThreeGraph, iThreeGraph_ne_pThreeGraph,
      iThreeGraph_ne_kThreeGraph]),
    Finset.sum_insert (by simp [eThreeGraph_ne_pThreeGraph, eThreeGraph_ne_kThreeGraph]),
    Finset.sum_insert (by simp [pThreeGraph_ne_kThreeGraph]), Finset.sum_singleton]
  abel

/-- `threeVertexGraphSet` has cardinality $4$. -/
@[simp] theorem card_threeVertexGraphSet : threeVertexGraphSet.card = 4 := by
  rw [Finset.card_eq_sum_ones, sum_threeVertexGraphSet]

private lemma threeVertexGraphSet_pairwise_not_isIso {H₁ H₂ : NatGraph}
    (h₁ : H₁ ∈ threeVertexGraphSet) (h₂ : H₂ ∈ threeVertexGraphSet) (hiso : H₁.IsIso H₂) :
    H₁ = H₂ := by
  have := not_isIso_iThree_eThree; have := not_isIso_iThree_pThree; have := not_isIso_iThree_kThree
  have := not_isIso_eThree_pThree; have := not_isIso_eThree_kThree; have := not_isIso_pThree_kThree
  rw [mem_threeVertexGraphSet] at h₁ h₂
  rcases h₁ with rfl | rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl | rfl <;>
    first | rfl | exact absurd hiso (by assumption) | exact absurd hiso.symm (by assumption)

/-! ### 2. Size-1 type $\tau_1$, 2- and 3-vertex flags, and completeness -/

/-- The unique type $\tau_1$ of size $1$, consisting of vertex set $[1] = \{1\}$ with no edges. -/
@[expose] def singlePointType : GraphType := ⟨1, ⊥⟩
@[simp] lemma singlePointType_size : singlePointType.size = 1 := rfl
@[simp] lemma singlePointType_graph : singlePointType.graph = ⊥ := rfl

private def onePt : ↥(natIcc singlePointType.size) := ⟨1, mem_natIcc.mpr ⟨le_rfl, le_rfl⟩⟩
private def finZero1 : Fin singlePointType.size := ⟨0, by simp⟩
private lemma eq_finZero1 (i : Fin singlePointType.size) : i = finZero1 :=
  Fin.ext (Nat.lt_one_iff.mp i.2)
private lemma eq_onePt (i : ↥(natIcc singlePointType.size)) : i = onePt :=
  Subtype.ext <| by
    have hi := mem_natIcc.mp i.2
    change 1 ≤ i.1 ∧ i.1 ≤ 1 at hi; change i.1 = 1; omega

/-- Canonical embedding $[1] \hookrightarrow [2]$ mapping $1 \mapsto 1$. -/
@[expose] def thetaTwo1 : ↥(natIcc singlePointType.size) ↪ ↥(natIcc 2) :=
  ⟨fun _ ↦ ⟨1, mem_natIcc.mpr ⟨by omega, by omega⟩⟩, fun i j _ ↦ by
    have hi := mem_natIcc.mp i.2; have hj := mem_natIcc.mp j.2
    exact Subtype.ext (by change 1 ≤ _ ∧ _ ≤ 1 at hi hj; omega)⟩

/-- Canonical embedding $[1] \hookrightarrow [3]$ mapping $1 \mapsto 1$. -/
@[expose] def thetaThree1 : ↥(natIcc singlePointType.size) ↪ ↥(natIcc 3) :=
  ⟨fun _ ↦ ⟨1, mem_natIcc.mpr ⟨by omega, by omega⟩⟩, fun i j _ ↦ by
    have hi := mem_natIcc.mp i.2; have hj := mem_natIcc.mp j.2
    exact Subtype.ext (by change 1 ≤ _ ∧ _ ≤ 1 at hi hj; omega)⟩

/-- Canonical embedding $[1] \hookrightarrow [3]$ mapping $1 \mapsto 2$. -/
@[expose] def thetaThree2 : ↥(natIcc singlePointType.size) ↪ ↥(natIcc 3) :=
  ⟨fun _ ↦ ⟨2, mem_natIcc.mpr ⟨by omega, by omega⟩⟩, fun i j _ ↦ by
    have hi := mem_natIcc.mp i.2; have hj := mem_natIcc.mp j.2
    exact Subtype.ext (by change 1 ≤ _ ∧ _ ≤ 1 at hi hj; omega)⟩

/-- The 2-vertex edgeless $\tau_1$-labelled flag on $[2]$ with vertex $1$ labelled. -/
@[expose] def lITwoGraph : LabelledGraph singlePointType :=
  ⟨edgelessNatGraph 2, thetaTwo1,
    fun _ _ ↦ ⟨fun h ↦ ((edgelessNatGraph 2).graph.loopless.irrefl _ h).elim, False.elim⟩⟩

/-- The 2-vertex single-edge $\tau_1$-labelled flag on $[2]$ with vertex $1$ labelled. -/
@[expose] def lETwoGraph : LabelledGraph singlePointType :=
  ⟨completeNatGraph 2, thetaTwo1,
    fun _ _ ↦ ⟨fun h ↦ ((completeNatGraph 2).graph.loopless.irrefl _ h).elim, False.elim⟩⟩

@[simp] lemma lITwoGraph_base : lITwoGraph.base = edgelessNatGraph 2 := rfl
@[simp] lemma lETwoGraph_base : lETwoGraph.base = completeNatGraph 2 := rfl
@[simp] lemma lITwoGraph_verts : lITwoGraph.verts = natIcc 2 := by rw [LabelledGraph.verts_def]; rfl
@[simp] lemma lETwoGraph_verts : lETwoGraph.verts = natIcc 2 := by rw [LabelledGraph.verts_def]; rfl
@[simp] lemma lITwoGraph_order : lITwoGraph.order = 2 := by simp [LabelledGraph.order_def]
@[simp] lemma lETwoGraph_order : lETwoGraph.order = 2 := by simp [LabelledGraph.order_def]

/-- `lITwoGraph` and `lETwoGraph` are not $\tau_1$-isomorphic. -/
theorem not_isIso_lITwo_lETwo : ¬ lITwoGraph.IsIso lETwoGraph := by
  rw [LabelledGraph.isIso_def]; rintro ⟨e⟩
  let u₁ : ↥(natIcc 2) := ⟨1, mem_natIcc.mpr ⟨by omega, by omega⟩⟩
  let u₂ : ↥(natIcc 2) := ⟨2, mem_natIcc.mpr ⟨by omega, by omega⟩⟩
  have hne : u₁ ≠ u₂ := fun h ↦ by have := congrArg Subtype.val h; norm_num [u₁, u₂] at this
  exact e.toIso.symm.map_rel_iff.mpr hne

/-- The 3-vertex edgeless $\tau_1$-labelled flag on $[3]$ (`\LIthree`, labelled vertex $1$). -/
@[expose] def lIThreeGraph : LabelledGraph singlePointType :=
  ⟨iThreeGraph, thetaThree1,
    fun _ _ ↦ ⟨fun h ↦ (iThreeGraph.graph.loopless.irrefl _ h).elim, False.elim⟩⟩
/-- The 3-vertex 1-edge $\tau_1$-labelled flag on $[3]$ with isolated vertex $1$ labelled. -/
@[expose] def lEThreeCGraph : LabelledGraph singlePointType :=
  ⟨eThreeGraph, thetaThree1,
    fun _ _ ↦ ⟨fun h ↦ (eThreeGraph.graph.loopless.irrefl _ h).elim, False.elim⟩⟩
/-- The 3-vertex 1-edge $\tau_1$-labelled flag on $[3]$ with endpoint $2$ labelled. -/
@[expose] def lEThreeBGraph : LabelledGraph singlePointType :=
  ⟨eThreeGraph, thetaThree2,
    fun _ _ ↦ ⟨fun h ↦ (eThreeGraph.graph.loopless.irrefl _ h).elim, False.elim⟩⟩
/-- The 3-vertex 2-edge $\tau_1$-labelled flag on $[3]$ with centre vertex $2$ labelled. -/
@[expose] def lPThreeCGraph : LabelledGraph singlePointType :=
  ⟨pThreeGraph, thetaThree2,
    fun _ _ ↦ ⟨fun h ↦ (pThreeGraph.graph.loopless.irrefl _ h).elim, False.elim⟩⟩
/-- The 3-vertex 2-edge $\tau_1$-labelled flag on $[3]$ with leaf vertex $1$ labelled. -/
@[expose] def lPThreeBGraph : LabelledGraph singlePointType :=
  ⟨pThreeGraph, thetaThree1,
    fun _ _ ↦ ⟨fun h ↦ (pThreeGraph.graph.loopless.irrefl _ h).elim, False.elim⟩⟩
/-- The 3-vertex 3-edge $\tau_1$-labelled flag on $[3]$ (`\LKthree`, labelled vertex $1$). -/
@[expose] def lKThreeGraph : LabelledGraph singlePointType :=
  ⟨kThreeGraph, thetaThree1,
    fun _ _ ↦ ⟨fun h ↦ (kThreeGraph.graph.loopless.irrefl _ h).elim, False.elim⟩⟩

@[simp] lemma lIThreeGraph_base : lIThreeGraph.base = iThreeGraph := rfl
@[simp] lemma lEThreeCGraph_base : lEThreeCGraph.base = eThreeGraph := rfl
@[simp] lemma lEThreeBGraph_base : lEThreeBGraph.base = eThreeGraph := rfl
@[simp] lemma lPThreeCGraph_base : lPThreeCGraph.base = pThreeGraph := rfl
@[simp] lemma lPThreeBGraph_base : lPThreeBGraph.base = pThreeGraph := rfl
@[simp] lemma lKThreeGraph_base : lKThreeGraph.base = kThreeGraph := rfl
@[simp] lemma lIThreeGraph_verts : lIThreeGraph.verts = natIcc 3 := by
  rw [LabelledGraph.verts_def]; rfl
@[simp] lemma lEThreeCGraph_verts : lEThreeCGraph.verts = natIcc 3 := by
  rw [LabelledGraph.verts_def]; rfl
@[simp] lemma lEThreeBGraph_verts : lEThreeBGraph.verts = natIcc 3 := by
  rw [LabelledGraph.verts_def]; rfl
@[simp] lemma lPThreeCGraph_verts : lPThreeCGraph.verts = natIcc 3 := by
  rw [LabelledGraph.verts_def]; rfl
@[simp] lemma lPThreeBGraph_verts : lPThreeBGraph.verts = natIcc 3 := by
  rw [LabelledGraph.verts_def]; rfl
@[simp] lemma lKThreeGraph_verts : lKThreeGraph.verts = natIcc 3 := by
  rw [LabelledGraph.verts_def]; rfl
@[simp] lemma lIThreeGraph_order : lIThreeGraph.order = 3 := by simp [LabelledGraph.order_def]
@[simp] lemma lEThreeCGraph_order : lEThreeCGraph.order = 3 := by simp [LabelledGraph.order_def]
@[simp] lemma lEThreeBGraph_order : lEThreeBGraph.order = 3 := by simp [LabelledGraph.order_def]
@[simp] lemma lPThreeCGraph_order : lPThreeCGraph.order = 3 := by simp [LabelledGraph.order_def]
@[simp] lemma lPThreeBGraph_order : lPThreeBGraph.order = 3 := by simp [LabelledGraph.order_def]
@[simp] lemma lKThreeGraph_order : lKThreeGraph.order = 3 := by simp [LabelledGraph.order_def]

private noncomputable def rootDeg (G : LabelledGraph singlePointType) : ℕ := by
  classical exact (Finset.univ.filter fun x : ↥G.base.verts ↦
    G.base.graph.Adj (G.theta onePt) x).card

private def HasNonRootEdge (G : LabelledGraph singlePointType) : Prop :=
  ∃ x y : ↥G.base.verts, x ≠ G.theta onePt ∧ y ≠ G.theta onePt ∧ G.base.graph.Adj x y

/-- Complete $\tau_1$-isomorphism invariant `(rootDegree, hasNonRootEdge)` on 3-vertex flags. -/
noncomputable def singlePointFlagInv (G : LabelledGraph singlePointType) : ℕ × Bool := by
  classical exact (rootDeg G, decide (HasNonRootEdge G))

/-- $\tau_1$-isomorphic flags have equal `singlePointFlagInv`. -/
theorem singlePointFlagInv_eq_of_isIso {H G : LabelledGraph singlePointType} (h : H.IsIso G) :
    singlePointFlagInv H = singlePointFlagInv G := by
  rw [LabelledGraph.isIso_def] at h; rcases h with ⟨e⟩
  have hdeg : rootDeg H = rootDeg G := by
    classical
    simp only [rootDeg]
    refine Finset.card_bij (fun x _ ↦ e.toIso x)
      (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [← e.map_theta onePt]; exact e.toIso.map_rel_iff.mpr (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ _ _ hEq ↦ e.toIso.injective hEq) fun y hy ↦
        ⟨e.toIso.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.toIso.map_rel_iff.mp <| by
          rw [e.map_theta onePt, e.toIso.apply_symm_apply]; exact (Finset.mem_filter.mp hy).2⟩,
        e.toIso.apply_symm_apply y⟩
  have hnonroot : HasNonRootEdge H ↔ HasNonRootEdge G :=
    ⟨fun ⟨x, y, hx, hy, hadj⟩ ↦ ⟨e.toIso x, e.toIso y,
      e.map_theta onePt ▸ e.toIso.injective.ne hx, e.map_theta onePt ▸ e.toIso.injective.ne hy,
      e.toIso.map_rel_iff.mpr hadj⟩,
     fun ⟨x, y, hx, hy, hadj⟩ ↦ ⟨e.toIso.symm x, e.toIso.symm y,
      fun hc ↦ hx (by rw [← e.toIso.apply_symm_apply x, hc, e.map_theta onePt]),
      fun hc ↦ hy (by rw [← e.toIso.apply_symm_apply y, hc, e.map_theta onePt]),
      e.toIso.symm.map_rel_iff.mpr hadj⟩⟩
  classical
  simp [singlePointFlagInv, hdeg, hnonroot]

private lemma univ_eq_triple_of_verts_eq (G : LabelledGraph singlePointType)
    (hV : G.base.verts = natIcc 3) (u v : ↥G.base.verts)
    (hru : G.theta onePt ≠ u) (hrv : G.theta onePt ≠ v) (huv : u ≠ v) :
    (Finset.univ : Finset ↥G.base.verts) = {G.theta onePt, u, v} := by
  have hcG : G.base.verts.card = 3 := by rw [hV, card_natIcc]
  have hnotmem : G.theta onePt ∉ ({u, v} : Finset ↥G.base.verts) := fun h ↦ by
    rcases Finset.mem_insert.mp h with h1 | h2
    · exact hru h1
    · exact hrv (Finset.mem_singleton.mp h2)
  symm; apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  rw [Finset.card_univ, Fintype.card_coe, hcG, Finset.card_insert_of_notMem hnotmem,
    Finset.card_pair huv]

private lemma singlePointFlagInv_eq_of_bools (G : LabelledGraph singlePointType)
    (hV : G.base.verts = natIcc 3) (u v : ↥G.base.verts)
    (hru : G.theta onePt ≠ u) (hrv : G.theta onePt ≠ v) (huv : u ≠ v) (bu bv bw : Bool)
    (hu : G.base.graph.Adj (G.theta onePt) u ↔ bu = true)
    (hv : G.base.graph.Adj (G.theta onePt) v ↔ bv = true)
    (hw : G.base.graph.Adj u v ↔ bw = true) :
    singlePointFlagInv G = ((if bu then 1 else 0) + (if bv then 1 else 0), bw) := by
  classical
  have huniv := univ_eq_triple_of_verts_eq G hV u v hru hrv huv
  have hdeg : rootDeg G = (if bu then 1 else 0) + (if bv then 1 else 0) := by
    simp only [rootDeg, huniv, Finset.filter_insert, Finset.filter_singleton,
      SimpleGraph.irrefl, ↓reduceIte, hu, hv]
    cases bu <;> cases bv <;> simp [huv]
  have hnr : HasNonRootEdge G ↔ bw = true := by
    rw [← hw]; refine ⟨fun ⟨x, y, hx, hy, hadj⟩ ↦ ?_, fun hadj ↦ ⟨u, v, hru.symm, hrv.symm, hadj⟩⟩
    have hxmem : x ∈ ({G.theta onePt, u, v} : Finset ↥G.base.verts) := huniv ▸ Finset.mem_univ x
    have hymem : y ∈ ({G.theta onePt, u, v} : Finset ↥G.base.verts) := huniv ▸ Finset.mem_univ y
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxmem hymem
    rcases hxmem with hxr | hxu | hxv
    · exact (hx hxr).elim
    · rcases hymem with hyr | hyu | hyv
      · exact (hy hyr).elim
      · rw [hxu, hyu] at hadj; exact (G.base.graph.loopless.irrefl u hadj).elim
      · rwa [hxu, hyv] at hadj
    · rcases hymem with hyr | hyu | hyv
      · exact (hy hyr).elim
      · rw [hxv, hyu] at hadj; exact hadj.symm
      · rw [hxv, hyv] at hadj; exact (G.base.graph.loopless.irrefl v hadj).elim
  refine Prod.ext hdeg ?_; change decide (HasNonRootEdge G) = bw; cases bw <;> simp [hnr]

@[simp] lemma singlePointFlagInv_lIThree : singlePointFlagInv lIThreeGraph = (0, false) :=
  singlePointFlagInv_eq_of_bools lIThreeGraph rfl v3_2 v3_3 v3_1_ne_2 v3_1_ne_3 v3_2_ne_3
    false false false (adj_false_iff id) (adj_false_iff id) (adj_false_iff id)
@[simp] lemma singlePointFlagInv_lEThreeC : singlePointFlagInv lEThreeCGraph = (0, true) :=
  singlePointFlagInv_eq_of_bools lEThreeCGraph rfl v3_2 v3_3 v3_1_ne_2 v3_1_ne_3 v3_2_ne_3
    false false true (adj_false_iff (eThree_not_adj_1 v3_2))
    (adj_false_iff (eThree_not_adj_1 v3_3)) (adj_true_iff eThree_adj_2_3)
@[simp] lemma singlePointFlagInv_lEThreeB : singlePointFlagInv lEThreeBGraph = (1, false) :=
  singlePointFlagInv_eq_of_bools lEThreeBGraph rfl v3_1 v3_3 v3_1_ne_2.symm v3_2_ne_3 v3_1_ne_3
    false true false (adj_false_iff eThree_not_adj_2_1)
    (adj_true_iff eThree_adj_2_3) (adj_false_iff (eThree_not_adj_1 v3_3))
@[simp] lemma singlePointFlagInv_lPThreeC : singlePointFlagInv lPThreeCGraph = (2, false) :=
  singlePointFlagInv_eq_of_bools lPThreeCGraph rfl v3_1 v3_3 v3_1_ne_2.symm v3_2_ne_3 v3_1_ne_3
    true true false (adj_true_iff pThree_adj_1_2.symm)
    (adj_true_iff pThree_adj_2_3) (adj_false_iff pThree_not_adj_1_3)
@[simp] lemma singlePointFlagInv_lPThreeB : singlePointFlagInv lPThreeBGraph = (1, true) :=
  singlePointFlagInv_eq_of_bools lPThreeBGraph rfl v3_2 v3_3 v3_1_ne_2 v3_1_ne_3 v3_2_ne_3
    true false true (adj_true_iff pThree_adj_1_2)
    (adj_false_iff pThree_not_adj_1_3) (adj_true_iff pThree_adj_2_3)
@[simp] lemma singlePointFlagInv_lKThree : singlePointFlagInv lKThreeGraph = (2, true) :=
  singlePointFlagInv_eq_of_bools lKThreeGraph rfl v3_2 v3_3 v3_1_ne_2 v3_1_ne_3 v3_2_ne_3
    true true true (adj_true_iff v3_1_ne_2) (adj_true_iff v3_1_ne_3) (adj_true_iff v3_2_ne_3)

/-- The canonical 6-element set of $\tau_1$-labelled pattern flags on $[3]$. -/
noncomputable def threeVertexFlagSet : Finset (LabelledGraph singlePointType) := by
  classical
  exact {lIThreeGraph, lEThreeCGraph, lEThreeBGraph, lPThreeCGraph, lPThreeBGraph, lKThreeGraph}

@[simp] lemma mem_threeVertexFlagSet {H : LabelledGraph singlePointType} :
    H ∈ threeVertexFlagSet ↔
      H = lIThreeGraph ∨ H = lEThreeCGraph ∨ H = lEThreeBGraph ∨
        H = lPThreeCGraph ∨ H = lPThreeBGraph ∨ H = lKThreeGraph := by
  classical simp [threeVertexFlagSet]

private lemma not_mem_of_inv_ne {x : LabelledGraph singlePointType}
    {s : Finset (LabelledGraph singlePointType)}
    (h : ∀ y ∈ s, singlePointFlagInv x ≠ singlePointFlagInv y) : x ∉ s :=
  fun hx ↦ h x hx rfl

private lemma sum_threeVertexFlagSet {M : Type*} [AddCommMonoid M]
    (f : LabelledGraph singlePointType → M) :
    ∑ H ∈ threeVertexFlagSet, f H =
      f lIThreeGraph + f lEThreeCGraph + f lEThreeBGraph +
        f lPThreeCGraph + f lPThreeBGraph + f lKThreeGraph := by
  classical
  change ∑ H ∈ ({lIThreeGraph, lEThreeCGraph, lEThreeBGraph, lPThreeCGraph, lPThreeBGraph,
    lKThreeGraph} : Finset (LabelledGraph singlePointType)), f H = _
  rw [Finset.sum_insert (not_mem_of_inv_ne fun y hy ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl <;> simp),
    Finset.sum_insert (not_mem_of_inv_ne fun y hy ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> simp),
    Finset.sum_insert (not_mem_of_inv_ne fun y hy ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> simp),
    Finset.sum_insert (not_mem_of_inv_ne fun y hy ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> simp),
    Finset.sum_insert (not_mem_of_inv_ne fun y hy ↦ by
      rw [Finset.mem_singleton] at hy; subst hy; simp),
    Finset.sum_singleton]; abel

/-- `threeVertexFlagSet` has cardinality $6$. -/
@[simp] theorem card_threeVertexFlagSet : threeVertexFlagSet.card = 6 := by
  rw [Finset.card_eq_sum_ones, sum_threeVertexFlagSet]

private lemma threeVertexFlagSet_eq_of_inv_eq {H₁ H₂ : LabelledGraph singlePointType}
    (h₁ : H₁ ∈ threeVertexFlagSet) (h₂ : H₂ ∈ threeVertexFlagSet)
    (hinv : singlePointFlagInv H₁ = singlePointFlagInv H₂) : H₁ = H₂ := by
  rw [mem_threeVertexFlagSet] at h₁ h₂
  rcases h₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases h₂ with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hinv <;> rfl

private lemma fin3_graph_ext {g₁ g₂ : SimpleGraph (Fin 3)}
    (h01 : g₁.Adj 0 1 ↔ g₂.Adj 0 1) (h02 : g₁.Adj 0 2 ↔ g₂.Adj 0 2)
    (h12 : g₁.Adj 1 2 ↔ g₂.Adj 1 2) : g₁ = g₂ := by
  ext a b; fin_cases a <;> fin_cases b
  · simp
  · exact h01
  · exact h02
  · rw [g₁.adj_comm, g₂.adj_comm]; exact h01
  · simp
  · exact h12
  · rw [g₁.adj_comm, g₂.adj_comm]; exact h02
  · rw [g₁.adj_comm, g₂.adj_comm]; exact h12
  · simp

private lemma labelledIso_natIcc3_of_finPerm (gG gH : SimpleGraph ↥(natIcc 3))
    (θG θH : ↥(natIcc singlePointType.size) ↪ ↥(natIcc 3)) (hθG hθH) (π : Equiv.Perm (Fin 3))
    (hθ : finEquivNatIcc 3 (π ((finEquivNatIcc 3).symm (θG onePt))) = θH onePt)
    (h01 : gG.Adj v3_1 v3_2 ↔ gH.Adj (finEquivNatIcc 3 (π 0)) (finEquivNatIcc 3 (π 1)))
    (h02 : gG.Adj v3_1 v3_3 ↔ gH.Adj (finEquivNatIcc 3 (π 0)) (finEquivNatIcc 3 (π 2)))
    (h12 : gG.Adj v3_2 v3_3 ↔ gH.Adj (finEquivNatIcc 3 (π 1)) (finEquivNatIcc 3 (π 2))) :
    (LabelledGraph.mk ⟨natIcc 3, gG⟩ θG hθG).IsIso (LabelledGraph.mk ⟨natIcc 3, gH⟩ θH hθH) := by
  rw [LabelledGraph.isIso_def]
  have heq : gG.comap (finEquivNatIcc 3) = (gH.comap (finEquivNatIcc 3)).comap π :=
    fin3_graph_ext h01 h02 h12
  let eqv : ↥(natIcc 3) ≃ ↥(natIcc 3) :=
    ((finEquivNatIcc 3).symm.trans π).trans (finEquivNatIcc 3)
  refine ⟨⟨⟨eqv, fun {a b} ↦ ?_⟩, fun i ↦ by rw [eq_onePt i]; exact hθ⟩⟩
  change gH.Adj (finEquivNatIcc 3 (π ((finEquivNatIcc 3).symm a)))
    (finEquivNatIcc 3 (π ((finEquivNatIcc 3).symm b))) ↔ gG.Adj a b
  have hiff : ((gH.comap (finEquivNatIcc 3)).comap π).Adj
      ((finEquivNatIcc 3).symm a) ((finEquivNatIcc 3).symm b) ↔
      (gG.comap (finEquivNatIcc 3)).Adj
      ((finEquivNatIcc 3).symm a) ((finEquivNatIcc 3).symm b) := by rw [heq]
  simpa only [comap_adj, Equiv.apply_symm_apply] using hiff

private lemma swap01_0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := by decide
private lemma swap01_1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
private lemma swap01_2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
private lemma swap12_0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
private lemma swap12_1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
private lemma swap12_2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
private lemma cyc012_0 : ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1)) 0 = 1 := by decide
private lemma cyc012_1 : ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1)) 1 = 2 := by decide
private lemma cyc012_2 : ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1)) 2 = 0 := by decide

/-- Completeness of `threeVertexFlagSet` on $[3]$: every member has vertex set $[3]$, and every
$\tau_1$-labelled graph on $[3]$ is $\tau_1$-isomorphic to a unique member of
`threeVertexFlagSet`. -/
theorem isComplete_threeVertexFlagSet :
    (∀ H ∈ threeVertexFlagSet, H.verts = natIcc 3) ∧
      ∀ G : LabelledGraph singlePointType, G.verts = natIcc 3 →
        ∃! H, H ∈ threeVertexFlagSet ∧ G.IsIso H := by
  refine ⟨fun H hH ↦ ?_, fun G hGV ↦ ?_⟩
  · rw [mem_threeVertexFlagSet] at hH
    rcases hH with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · suffices hex : ∃ H ∈ threeVertexFlagSet, G.IsIso H by
      rcases hex with ⟨H, hH, hiso⟩
      exact ⟨H, ⟨hH, hiso⟩, fun H' ⟨hH', hiso'⟩ ↦ threeVertexFlagSet_eq_of_inv_eq hH' hH
        (singlePointFlagInv_eq_of_isIso (hiso'.symm.trans hiso))⟩
    rcases G with ⟨⟨V, g⟩, θ, hθ⟩
    rw [LabelledGraph.verts_mk] at hGV; change V = natIcc 3 at hGV; subst hGV
    classical
    let sw : Equiv.Perm ↥(natIcc 3) := Equiv.swap v3_1 (θ onePt)
    let g₀ : SimpleGraph ↥(natIcc 3) := g.comap sw
    let G₀ : LabelledGraph singlePointType :=
      ⟨⟨natIcc 3, g₀⟩, thetaThree1,
        fun _ _ ↦ ⟨fun h ↦ (g₀.loopless.irrefl _ h).elim, False.elim⟩⟩
    have hiso₀ : (LabelledGraph.mk ⟨natIcc 3, g⟩ θ hθ).IsIso G₀ :=
      LabelledGraph.IsIso.symm ((LabelledGraph.isIso_def _ _).mpr
        ⟨⟨⟨sw, Iff.rfl⟩, fun i ↦ by rw [eq_onePt i]; exact Equiv.swap_apply_left v3_1 (θ onePt)⟩⟩)
    suffices hex₀ : ∃ H ∈ threeVertexFlagSet, G₀.IsIso H by
      rcases hex₀ with ⟨H, hH, h₀⟩; exact ⟨H, hH, hiso₀.trans h₀⟩
    by_cases h12 : g₀.Adj v3_1 v3_2 <;> by_cases h13 : g₀.Adj v3_1 v3_3 <;>
      by_cases h23 : g₀.Adj v3_2 v3_3
    · exact ⟨lKThreeGraph, by simp, labelledIso_natIcc3_of_finPerm _ _ _ _ _ _ 1 rfl
        ⟨fun _ ↦ v3_1_ne_2, fun _ ↦ h12⟩ ⟨fun _ ↦ v3_1_ne_3, fun _ ↦ h13⟩
        ⟨fun _ ↦ v3_2_ne_3, fun _ ↦ h23⟩⟩
    · refine ⟨lPThreeCGraph, by simp,
        labelledIso_natIcc3_of_finPerm _ _ _ _ _ _ (Equiv.swap 0 1) rfl ?_ ?_ ?_⟩
      · rw [swap01_0, swap01_1]; exact ⟨fun _ ↦ pThree_adj_1_2.symm, fun _ ↦ h12⟩
      · rw [swap01_0, swap01_2]; exact ⟨fun _ ↦ pThree_adj_2_3, fun _ ↦ h13⟩
      · rw [swap01_1, swap01_2]; exact ⟨fun h ↦ (h23 h).elim, fun h ↦ (pThree_not_adj_1_3 h).elim⟩
    · exact ⟨lPThreeBGraph, by simp, labelledIso_natIcc3_of_finPerm _ _ _ _ _ _ 1 rfl
        ⟨fun _ ↦ pThree_adj_1_2, fun _ ↦ h12⟩
        ⟨fun h ↦ (h13 h).elim, fun h ↦ (pThree_not_adj_1_3 h).elim⟩
        ⟨fun _ ↦ pThree_adj_2_3, fun _ ↦ h23⟩⟩
    · refine ⟨lEThreeBGraph, by simp, labelledIso_natIcc3_of_finPerm _ _ _ _ _ _
        ((Equiv.swap 1 2).trans (Equiv.swap 0 1))
        (by change finEquivNatIcc 3 (((Equiv.swap 1 2).trans (Equiv.swap 0 1)) 0) = v3_2
            rw [cyc012_0]; rfl) ?_ ?_ ?_⟩
      · rw [cyc012_0, cyc012_1]; exact ⟨fun _ ↦ eThree_adj_2_3, fun _ ↦ h12⟩
      · rw [cyc012_0, cyc012_2]; exact ⟨fun h ↦ (h13 h).elim, fun h ↦ (eThree_not_adj_2_1 h).elim⟩
      · rw [cyc012_1, cyc012_2]
        exact ⟨fun h ↦ (h23 h).elim, fun h ↦ (eThree_not_adj_1 v3_3 h.symm).elim⟩
    · refine ⟨lPThreeBGraph, by simp,
        labelledIso_natIcc3_of_finPerm _ _ _ _ _ _ (Equiv.swap 1 2) rfl ?_ ?_ ?_⟩
      · rw [swap12_0, swap12_1]; exact ⟨fun h ↦ (h12 h).elim, fun h ↦ (pThree_not_adj_1_3 h).elim⟩
      · rw [swap12_0, swap12_2]; exact ⟨fun _ ↦ pThree_adj_1_2, fun _ ↦ h13⟩
      · rw [swap12_1, swap12_2]; exact ⟨fun _ ↦ pThree_adj_2_3.symm, fun _ ↦ h23⟩
    · refine ⟨lEThreeBGraph, by simp,
        labelledIso_natIcc3_of_finPerm _ _ _ _ _ _ (Equiv.swap 0 1) rfl ?_ ?_ ?_⟩
      · rw [swap01_0, swap01_1]; exact ⟨fun h ↦ (h12 h).elim, fun h ↦ (eThree_not_adj_2_1 h).elim⟩
      · rw [swap01_0, swap01_2]; exact ⟨fun _ ↦ eThree_adj_2_3, fun _ ↦ h13⟩
      · rw [swap01_1, swap01_2]
        exact ⟨fun h ↦ (h23 h).elim, fun h ↦ (eThree_not_adj_1 v3_3 h).elim⟩
    · exact ⟨lEThreeCGraph, by simp, labelledIso_natIcc3_of_finPerm _ _ _ _ _ _ 1 rfl
        ⟨fun h ↦ (h12 h).elim, fun h ↦ (eThree_not_adj_1 v3_2 h).elim⟩
        ⟨fun h ↦ (h13 h).elim, fun h ↦ (eThree_not_adj_1 v3_3 h).elim⟩
        ⟨fun _ ↦ eThree_adj_2_3, fun _ ↦ h23⟩⟩
    · exact ⟨lIThreeGraph, by simp, labelledIso_natIcc3_of_finPerm _ _ _ _ _ _ 1 rfl
        ⟨fun h ↦ (h12 h).elim, False.elim⟩ ⟨fun h ↦ (h13 h).elim, False.elim⟩
        ⟨fun h ↦ (h23 h).elim, False.elim⟩⟩

/-- `threeVertexGraphSet` is a complete set of unlabelled graphs on $[3]$. -/
theorem isCompleteGraphSet_three : IsCompleteGraphSet (natIcc 3) threeVertexGraphSet := by
  rw [isCompleteGraphSet_def]; refine ⟨fun H hH ↦ ?_, fun G hGV ↦ ?_⟩
  · rw [mem_threeVertexGraphSet] at hH; rcases hH with rfl | rfl | rfl | rfl <;> rfl
  · rcases G with ⟨V, g⟩; change V = natIcc 3 at hGV; subst hGV
    let Gτ : LabelledGraph singlePointType :=
      ⟨⟨natIcc 3, g⟩, thetaThree1, fun _ _ ↦ ⟨fun h ↦ (g.loopless.irrefl _ h).elim, False.elim⟩⟩
    obtain ⟨F, ⟨hF, hisoF⟩, -⟩ :=
      isComplete_threeVertexFlagSet.2 Gτ (by rw [LabelledGraph.verts_def])
    have hFbase : F.base ∈ threeVertexGraphSet := by
      rw [mem_threeVertexFlagSet] at hF
      rcases hF with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    exact ⟨F.base, ⟨hFbase, hisoF.base_isIso⟩, fun H' ⟨hH', hiso'⟩ ↦
      threeVertexGraphSet_pairwise_not_isIso hH' hFbase (hiso'.symm.trans hisoF.base_isIso)⟩

/-- Partition of unity $I_3 + E_3 + P_3 + K_3 = 1$ on 3-vertex pattern graphs. -/
theorem valid_threeVertex_sum_eq_one :
    (Assn.eq
      (Expr.add
        (Expr.add (Expr.add (Expr.graph iThreeGraph) (Expr.graph eThreeGraph))
          (Expr.graph pThreeGraph))
        (Expr.graph kThreeGraph))
      Expr.one).Valid := by
  have h := valid_sum_eq_one isCompleteGraphSet_three; rw [valid_eq_iff] at h ⊢; intro φ
  have hφ := h φ
  simp only [Expr.eval_finsetSum, Expr.eval_graph, Expr.eval_one, sum_threeVertexGraphSet] at hφ
  simpa [Expr.eval_add, Expr.eval_graph, Expr.eval_one] using hφ

/-- On $[3]$, a $\tau_1$-labelled graph is $\tau_1$-isomorphic to a member $H$ of
`threeVertexFlagSet` if and only if they have the same `singlePointFlagInv`. -/
theorem isIso_iff_singlePointFlagInv_eq {G H : LabelledGraph singlePointType}
    (hVG : G.verts = natIcc 3) (hH : H ∈ threeVertexFlagSet) :
    G.IsIso H ↔ singlePointFlagInv G = singlePointFlagInv H := by
  refine ⟨singlePointFlagInv_eq_of_isIso, fun hinv ↦ ?_⟩
  obtain ⟨H', ⟨hH', hiso'⟩, -⟩ := isComplete_threeVertexFlagSet.2 G hVG
  exact threeVertexFlagSet_eq_of_inv_eq hH' hH
    ((singlePointFlagInv_eq_of_isIso hiso').symm.trans hinv) ▸ hiso'

/-! ### 3. Induced $K_2$-densities and Mantel density decomposition -/

/-- Induced edge density $p(K_2, I_3) = 0$. -/
theorem inducedDensity_k2_iThreeGraph : inducedDensity (completeNatGraph 2) iThreeGraph = 0 := by
  classical
  rw [inducedDensity_def, SimpleGraph.inducedSubgraphDensity_def,
    SimpleGraph.inducedSubgraphCount_def]
  suffices h0 : (((Finset.univ : Finset ↥iThreeGraph.verts).powersetCard
      (Fintype.card ↥(completeNatGraph 2).verts)).filter fun S : Finset ↥iThreeGraph.verts ↦
      Nonempty ((completeNatGraph 2).graph ≃g iThreeGraph.graph.induce (S : Set _))).card = 0 by
    rw [h0]; simp
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro S _ ⟨e⟩
  let u₁ : ↥(natIcc 2) := ⟨1, mem_natIcc.mpr ⟨by omega, by omega⟩⟩
  let u₂ : ↥(natIcc 2) := ⟨2, mem_natIcc.mpr ⟨by omega, by omega⟩⟩
  have hne : u₁ ≠ u₂ := fun h ↦ by have := congrArg Subtype.val h; norm_num [u₁, u₂] at this
  exact e.map_rel_iff.mpr hne

private lemma top_fin2_adj_0_1 : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide

private lemma top_fin2_iso_induce_iff {g : SimpleGraph (Fin 3)} {S : Finset (Fin 3)}
    (hS : S.card = 2) :
    Nonempty ((⊤ : SimpleGraph (Fin 2)) ≃g g.induce (S : Set (Fin 3))) ↔
      ∃ x ∈ S, ∃ y ∈ S, g.Adj x y := by
  refine ⟨fun ⟨e⟩ ↦ ⟨(e 0).1, (e 0).2, (e 1).1, (e 1).2, e.map_rel_iff.mpr top_fin2_adj_0_1⟩, ?_⟩
  rintro ⟨x, hx, y, hy, hxy⟩; have hne : x ≠ y := g.ne_of_adj hxy
  have hpair : ({x, y} : Finset (Fin 3)) = S :=
    Finset.eq_of_subset_of_card_le
      (Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy⟩)
      (by rw [Finset.card_pair hne, hS])
  refine ⟨⟨{
    toFun := fun i ↦ if i = 0 then ⟨x, hx⟩ else ⟨y, hy⟩
    invFun := fun z ↦ if z.1 = x then 0 else 1
    left_inv := fun i ↦ by fin_cases i <;> simp [hne.symm]
    right_inv := fun ⟨z, hz⟩ ↦ by
      have hzS : z ∈ S := hz; rw [← hpair] at hzS
      rcases Finset.mem_insert.mp hzS with rfl | hzy
      · ext; simp
      · have hzy' := Finset.mem_singleton.mp hzy; subst hzy'; ext; simp [hne.symm]
  }, fun {a b} ↦ by fin_cases a <;> fin_cases b <;> simp [hxy, hxy.symm]⟩⟩

/-- Induced edge density $p(K_2, E_3) = 1 / 3$. -/
theorem inducedDensity_k2_eThreeGraph :
    inducedDensity (completeNatGraph 2) eThreeGraph = 1 / 3 := by
  let gE : SimpleGraph (Fin 3) := eThreeGraph.graph.comap (finEquivNatIcc 3)
  have eH : (completeNatGraph 2).graph ≃g (⊤ : SimpleGraph (Fin 2)) :=
    ⟨(finEquivNatIcc 2).symm, fun {_ _} ↦ (finEquivNatIcc 2).symm.injective.ne_iff⟩
  have eG : eThreeGraph.graph ≃g gE :=
    ⟨(finEquivNatIcc 3).symm, fun {a b} ↦ Iff.of_eq <| by
      change eThreeGraph.graph.Adj (finEquivNatIcc 3 ((finEquivNatIcc 3).symm a))
        (finEquivNatIcc 3 ((finEquivNatIcc 3).symm b)) = eThreeGraph.graph.Adj a b
      congr 1 <;> exact (finEquivNatIcc 3).apply_symm_apply _⟩
  have hpow : (Finset.univ : Finset (Fin 3)).powersetCard 2 =
      {({0, 1} : Finset (Fin 3)), ({0, 2} : Finset (Fin 3)), ({1, 2} : Finset (Fin 3))} := by
    decide
  classical
  rw [inducedDensity_def, SimpleGraph.inducedSubgraphDensity_congr eH eG,
    SimpleGraph.inducedSubgraphDensity_def, SimpleGraph.inducedSubgraphCount_def]
  simp only [Fintype.card_fin]
  have h01 : ¬ Nonempty
      ((⊤ : SimpleGraph (Fin 2)) ≃g gE.induce (({0, 1} : Finset (Fin 3)) : Set _)) := by
    rw [top_fin2_iso_induce_iff (by simp)]; rintro ⟨x, hx, y, hy, hxy⟩
    change eThreeGraph.graph.Adj (finEquivNatIcc 3 x) (finEquivNatIcc 3 y) at hxy
    rw [eThreeGraph_adj] at hxy; fin_cases x <;> fin_cases y <;> simp at hx hy hxy
  have h02 : ¬ Nonempty
      ((⊤ : SimpleGraph (Fin 2)) ≃g gE.induce (({0, 2} : Finset (Fin 3)) : Set _)) := by
    rw [top_fin2_iso_induce_iff (by simp)]; rintro ⟨x, hx, y, hy, hxy⟩
    change eThreeGraph.graph.Adj (finEquivNatIcc 3 x) (finEquivNatIcc 3 y) at hxy
    rw [eThreeGraph_adj] at hxy; fin_cases x <;> fin_cases y <;> simp at hx hy hxy
  have h12 : Nonempty
      ((⊤ : SimpleGraph (Fin 2)) ≃g gE.induce (({1, 2} : Finset (Fin 3)) : Set _)) :=
    (top_fin2_iso_induce_iff (by simp)).mpr ⟨1, by simp, 2, by simp, eThree_adj_2_3⟩
  have hcard : (((Finset.univ : Finset (Fin 3)).powersetCard 2).filter
      fun S : Finset (Fin 3) ↦
        Nonempty ((⊤ : SimpleGraph (Fin 2)) ≃g gE.induce (S : Set _))).card = 1 := by
    rw [hpow]; simp only [Finset.filter_insert, Finset.filter_singleton, h01, h02, h12, ↓reduceIte,
      Finset.card_singleton]
  rw [hcard]; norm_num

/-- Induced edge density $p(K_2, P_3) = 2 / 3$. -/
theorem inducedDensity_k2_pThreeGraph :
    inducedDensity (completeNatGraph 2) pThreeGraph = 2 / 3 :=
  inducedDensity_completeNatGraph_two_pathNatGraph_three
/-- Induced edge density $p(K_2, K_3) = 1$. -/
theorem inducedDensity_k2_kThreeGraph :
    inducedDensity (completeNatGraph 2) kThreeGraph = 1 :=
  inducedDensity_completeNatGraph_two_three

/-- Upward decomposition of $K_2$ over 3-vertex pattern graphs. -/
theorem valid_mantel_density_decomposition :
    (Assn.eq (Expr.graph (completeNatGraph 2))
      (Expr.add
        (Expr.add
          (Expr.add (Expr.smul 0 (Expr.graph iThreeGraph))
            (Expr.smul (1 / 3) (Expr.graph eThreeGraph)))
          (Expr.smul (2 / 3) (Expr.graph pThreeGraph)))
        (Expr.smul 1 (Expr.graph kThreeGraph)))).Valid := by
  have hdecomp := valid_graph_decomposition isCompleteGraphSet_three
    (H := completeNatGraph 2) (by simp)
  rw [valid_eq_iff] at hdecomp ⊢; intro φ; have hφ := hdecomp φ
  simp only [Expr.eval_graph, Expr.eval_finsetSum, Expr.eval_smul, sum_threeVertexGraphSet,
    inducedDensity_k2_iThreeGraph, inducedDensity_k2_eThreeGraph, inducedDensity_k2_pThreeGraph,
    inducedDensity_k2_kThreeGraph] at hφ
  simpa [Expr.eval_add, Expr.eval_smul, Expr.eval_graph] using hφ

/-! ### 4. Disjoint-pair densities, product elimination, and sum-of-squares expansion -/

private lemma unlabeled_eq_pair_of_natIcc3 (H : LabelledGraph singlePointType)
    (hV : H.base.verts = natIcc 3) (u v : ↥H.base.verts)
    (hru : H.theta onePt ≠ u) (hrv : H.theta onePt ≠ v) (huv : u ≠ v) :
    H.toFlag.unlabeled = {u, v} := by
  have huniv := univ_eq_triple_of_verts_eq H hV u v hru hrv huv
  have hembed : H.toFlag.embed finZero1 = H.theta onePt := rfl
  ext x; rw [FlagAlgebra.Flag.mem_unlabeled_iff]
  have hx : x ∈ ({H.theta onePt, u, v} : Finset ↥H.base.verts) := huniv ▸ Finset.mem_univ x
  simp only [Set.mem_range, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
  refine ⟨fun hnr ↦ ?_, ?_⟩
  · rcases hx with hxr | hxu | hxv
    · exact (hnr ⟨finZero1, hembed.trans hxr.symm⟩).elim
    · exact Or.inl hxu
    · exact Or.inr hxv
  · rintro (rfl | rfl) ⟨i, hi⟩ <;> rw [eq_finZero1 i, hembed] at hi
    · exact hru hi
    · exact hrv hi

private lemma disjointPairs_pair_one_one {α : Type*} [DecidableEq α] {u v : α} (huv : u ≠ v) :
    FlagAlgebra.disjointPairs ({u, v} : Finset α) 1 1 = {({u}, {v}), ({v}, {u})} := by
  ext ⟨W₁, W₂⟩
  rw [FlagAlgebra.mem_disjointPairs, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq, Prod.mk.injEq]
  refine ⟨fun ⟨hW₁sub, hW₁card, hW₂sub, hW₂card, hdisj⟩ ↦ ?_, ?_⟩
  · rcases Finset.card_eq_one.mp hW₁card with ⟨a, rfl⟩
    rcases Finset.card_eq_one.mp hW₂card with ⟨b, rfl⟩
    have ha := hW₁sub (Finset.mem_singleton_self a)
    have hb := hW₂sub (Finset.mem_singleton_self b)
    have hab : a ≠ b := Finset.disjoint_singleton.mp hdisj
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact (hab rfl).elim
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨by intro x hx; simp at hx; simp [hx], Finset.card_singleton u,
        by intro x hx; simp at hx; simp [hx], Finset.card_singleton v,
        Finset.disjoint_singleton.mpr huv⟩
    · exact ⟨by intro x hx; simp at hx; simp [hx], Finset.card_singleton v,
        by intro x hx; simp at hx; simp [hx], Finset.card_singleton u,
        Finset.disjoint_singleton.mpr huv.symm⟩

private def twoVertInv {V : Type*} (w : V) :
    Fin singlePointType.size ⊕ ↥({w} : Finset V) → ↥(natIcc 2)
  | Sum.inl _ => ⟨1, mem_natIcc.mpr ⟨by omega, by omega⟩⟩
  | Sum.inr _ => ⟨2, mem_natIcc.mpr ⟨by omega, by omega⟩⟩

private def twoVertEquivInduce {V : Type*} (w : V) :
    ↥(natIcc 2) ≃ Fin singlePointType.size ⊕ ↥({w} : Finset V) where
  toFun x := if x.1 = 1 then Sum.inl finZero1 else Sum.inr ⟨w, Finset.mem_singleton_self w⟩
  invFun := twoVertInv w
  left_inv x := by
    rcases (by have := mem_natIcc.mp x.2; omega : x.1 = 1 ∨ x.1 = 2) with h1 | h2
    · exact Subtype.ext (by change (twoVertInv w (if x.1 = 1 then _ else _)).1 = x.1; rw [h1]; rfl)
    · exact Subtype.ext (by change (twoVertInv w (if x.1 = 1 then _ else _)).1 = x.1; rw [h2]; rfl)
  right_inv
    | Sum.inl i => by simp [twoVertInv, eq_finZero1 i]
    | Sum.inr ⟨y, hy⟩ => by simp [twoVertInv, Finset.mem_singleton.mp hy]

private def twoFlagOfBool : Bool → LabelledGraph singlePointType
  | false => lITwoGraph
  | true => lETwoGraph

@[simp] private lemma twoFlagOfBool_false : twoFlagOfBool false = lITwoGraph := rfl
@[simp] private lemma twoFlagOfBool_true : twoFlagOfBool true = lETwoGraph := rfl

private lemma card_verts_twoFlagOfBool (b : Bool) :
    Fintype.card ↥(twoFlagOfBool b).base.verts = 2 := by
  cases b <;> (rw [Fintype.card_coe]; simp)

private lemma twoFlagOfBool_matches_singleton_iff (b : Bool) (H : LabelledGraph singlePointType)
    {w : ↥H.base.verts} (hw : {w} ⊆ H.toFlag.unlabeled) {bw : Bool}
    (hbw : H.base.graph.Adj (H.theta onePt) w ↔ bw = true) :
    (twoFlagOfBool b).toFlag.Matches H.toFlag {w} ↔ (b == bw) = true := by
  rw [FlagAlgebra.Flag.matches_iff_of_subset hw]
  have hdisj := H.toFlag.subset_unlabeled_iff.mp hw
  let u₁ : ↥(natIcc 2) := ⟨1, mem_natIcc.mpr ⟨by omega, by omega⟩⟩
  let u₂ : ↥(natIcc 2) := ⟨2, mem_natIcc.mpr ⟨by omega, by omega⟩⟩
  have hne : u₁ ≠ u₂ := fun h ↦ by have := congrArg Subtype.val h; norm_num [u₁, u₂] at this
  cases b with
  | false =>
    change lITwoGraph.toFlag.IsIso _ ↔ (false == bw) = true
    refine ⟨fun ⟨φ⟩ ↦ ?_, fun hfb ↦ ?_⟩
    · cases bw with
      | false => rfl
      | true =>
        have hadj := hbw.mpr rfl
        exact (φ.toIso.symm.map_rel_iff.mpr ((H.toFlag.induce_adj_iff hdisj (Sum.inl finZero1)
          (Sum.inr ⟨w, Finset.mem_singleton_self w⟩)).mpr hadj)).elim
    · have hnadj : ¬ H.base.graph.Adj (H.theta onePt) w := fun ha ↦ by
        rw [hbw.mp ha] at hfb; cases hfb
      refine ⟨⟨⟨twoVertEquivInduce w, ?_⟩, fun i ↦ by
        rw [eq_finZero1 i, H.toFlag.induce_embed hdisj finZero1]; rfl⟩⟩
      intro a c; rw [H.toFlag.induce_adj_iff hdisj]; refine ⟨?_, False.elim⟩
      have := mem_natIcc.mp a.2; have := mem_natIcc.mp c.2
      change H.base.graph.Adj (Sum.elim H.toFlag.embed Subtype.val
          (if a.1 = 1 then Sum.inl finZero1 else Sum.inr ⟨w, _⟩))
        (Sum.elim H.toFlag.embed Subtype.val
          (if c.1 = 1 then Sum.inl finZero1 else Sum.inr ⟨w, _⟩)) → False
      rcases (by omega : a.1 = 1 ∨ a.1 = 2) with ha1 | ha2 <;>
        rcases (by omega : c.1 = 1 ∨ c.1 = 2) with hc1 | hc2
      · rw [ha1, hc1]; exact H.base.graph.loopless.irrefl _
      · rw [ha1, hc2]; exact hnadj
      · rw [ha2, hc1]; exact fun h ↦ hnadj h.symm
      · rw [ha2, hc2]; exact H.base.graph.loopless.irrefl _
  | true =>
    change lETwoGraph.toFlag.IsIso _ ↔ (true == bw) = true
    refine ⟨fun ⟨φ⟩ ↦ ?_, fun htb ↦ ?_⟩
    · have hadj := φ.toIso.map_rel_iff.mpr (show lETwoGraph.toFlag.graph.Adj u₁ u₂ from hne)
      have hφ1 : φ.toIso u₁ = Sum.inl finZero1 := by
        have hm := φ.map_embed finZero1; rw [H.toFlag.induce_embed hdisj finZero1] at hm; exact hm
      have hφ2_ne : φ.toIso u₂ ≠ Sum.inl finZero1 := hφ1 ▸ φ.toIso.injective.ne hne.symm
      rcases hx : φ.toIso u₂ with i | ⟨y, hy⟩
      · exact (hφ2_ne (hx.trans (congrArg Sum.inl (eq_finZero1 i)))).elim
      · rw [hφ1, hx, H.toFlag.induce_adj_iff hdisj] at hadj
        change H.base.graph.Adj (H.theta onePt) y at hadj
        rw [Finset.mem_singleton.mp hy] at hadj; rw [hbw.mp hadj]; rfl
    · have hadj : H.base.graph.Adj (H.theta onePt) w := hbw.mpr (by cases bw <;> simp at htb ⊢)
      refine ⟨⟨⟨twoVertEquivInduce w, ?_⟩, fun i ↦ by
        rw [eq_finZero1 i, H.toFlag.induce_embed hdisj finZero1]; rfl⟩⟩
      intro a c; rw [H.toFlag.induce_adj_iff hdisj]
      have := mem_natIcc.mp a.2; have := mem_natIcc.mp c.2
      rcases (by omega : a.1 = 1 ∨ a.1 = 2) with ha1 | ha2 <;>
        rcases (by omega : c.1 = 1 ∨ c.1 = 2) with hc1 | hc2
      · have hab : a = c := Subtype.ext (ha1.trans hc1.symm); subst hab
        exact ⟨fun h ↦ (H.base.graph.loopless.irrefl _ h).elim,
          fun h ↦ (lETwoGraph.base.graph.loopless.irrefl _ h).elim⟩
      · have hne' : a ≠ c := fun h ↦ by have := congrArg Subtype.val h; omega
        change H.base.graph.Adj (Sum.elim H.toFlag.embed Subtype.val
            (if a.1 = 1 then Sum.inl finZero1 else Sum.inr ⟨w, _⟩))
          (Sum.elim H.toFlag.embed Subtype.val
            (if c.1 = 1 then Sum.inl finZero1 else Sum.inr ⟨w, _⟩)) ↔ a ≠ c
        rw [ha1, hc2]; exact ⟨fun _ ↦ hne', fun _ ↦ hadj⟩
      · have hne' : a ≠ c := fun h ↦ by have := congrArg Subtype.val h; omega
        change H.base.graph.Adj (Sum.elim H.toFlag.embed Subtype.val
            (if a.1 = 1 then Sum.inl finZero1 else Sum.inr ⟨w, _⟩))
          (Sum.elim H.toFlag.embed Subtype.val
            (if c.1 = 1 then Sum.inl finZero1 else Sum.inr ⟨w, _⟩)) ↔ a ≠ c
        rw [ha2, hc1]; exact ⟨fun _ ↦ hne', fun _ ↦ hadj.symm⟩
      · have hab : a = c := Subtype.ext (ha2.trans hc2.symm); subst hab
        exact ⟨fun h ↦ (H.base.graph.loopless.irrefl _ h).elim,
          fun h ↦ (lETwoGraph.base.graph.loopless.irrefl _ h).elim⟩

private lemma pairDensity_twoFlagOfBool (b₁ b₂ : Bool) (H : LabelledGraph singlePointType)
    (hVH : H.base.verts = natIcc 3) (u v : ↥H.base.verts)
    (hru : H.theta onePt ≠ u) (hrv : H.theta onePt ≠ v) (huv : u ≠ v) (bu bv : Bool)
    (hau : H.base.graph.Adj (H.theta onePt) u ↔ bu = true)
    (hav : H.base.graph.Adj (H.theta onePt) v ↔ bv = true) :
    labelledDisjointPairDensity (twoFlagOfBool b₁) (twoFlagOfBool b₂) H =
      ((if (b₁ == bu) && (b₂ == bv) then (1 : ℝ) else 0) +
        (if (b₁ == bv) && (b₂ == bu) then 1 else 0)) / 2 := by
  classical
  have hcardH : Fintype.card ↥H.base.verts = 3 := by rw [Fintype.card_coe, hVH, card_natIcc]
  have hunl : H.toFlag.unlabeled = {u, v} := unlabeled_eq_pair_of_natIcc3 H hVH u v hru hrv huv
  have hu : {u} ⊆ H.toFlag.unlabeled := by rw [hunl]; intro x hx; simp at hx; simp [hx]
  have hv : {v} ⊆ H.toFlag.unlabeled := by rw [hunl]; intro x hx; simp at hx; simp [hx]
  have hpair_ne : (({u} : Finset ↥H.base.verts), ({v} : Finset ↥H.base.verts)) ≠ ({v}, {u}) := by
    intro h; have hfst : ({u} : Finset ↥H.base.verts) = {v} := congrArg Prod.fst h
    exact huv (Finset.mem_singleton.mp (hfst ▸ Finset.mem_singleton_self u))
  have hsub : 2 - singlePointType.size = 1 := rfl
  have hden : (((3 - singlePointType.size).choose 1 *
      (3 - singlePointType.size - 1).choose 1 : ℕ) : ℝ) = 2 := by simp [singlePointType_size]
  rw [labelledDisjointPairDensity_def, FlagAlgebra.pairDensity_def, FlagAlgebra.pairCount_def,
    card_verts_twoFlagOfBool b₁, card_verts_twoFlagOfBool b₂, hcardH, hunl, hsub,
    disjointPairs_pair_one_one huv, hden]
  congr 1
  simp only [Finset.filter_insert, Finset.filter_singleton,
    twoFlagOfBool_matches_singleton_iff b₁ H hu hau,
    twoFlagOfBool_matches_singleton_iff b₁ H hv hav,
    twoFlagOfBool_matches_singleton_iff b₂ H hu hau,
    twoFlagOfBool_matches_singleton_iff b₂ H hv hav]
  cases b₁ <;> cases b₂ <;> cases bu <;> cases bv <;> simp [hpair_ne] <;> norm_num

/-- Disjoint-pair density of $(\LItwo, \LItwo)$ in `\LIthree` is $1$. -/
theorem labelledDisjointPairDensity_lITwo_lITwo_lIThree :
    labelledDisjointPairDensity lITwoGraph lITwoGraph lIThreeGraph = 1 := by
  simpa using pairDensity_twoFlagOfBool false false lIThreeGraph rfl v3_2 v3_3 v3_1_ne_2 v3_1_ne_3
    v3_2_ne_3 false false (adj_false_iff id) (adj_false_iff id)
/-- Disjoint-pair density of $(\LItwo, \LItwo)$ in `\LEthreeC` is $1$. -/
theorem labelledDisjointPairDensity_lITwo_lITwo_lEThreeC :
    labelledDisjointPairDensity lITwoGraph lITwoGraph lEThreeCGraph = 1 := by
  simpa using pairDensity_twoFlagOfBool false false lEThreeCGraph rfl v3_2 v3_3 v3_1_ne_2 v3_1_ne_3
    v3_2_ne_3 false false (adj_false_iff (eThree_not_adj_1 v3_2))
    (adj_false_iff (eThree_not_adj_1 v3_3))
/-- Disjoint-pair density of $(\LItwo, \LItwo)$ in `\LEthreeB` is $0$. -/
theorem labelledDisjointPairDensity_lITwo_lITwo_lEThreeB :
    labelledDisjointPairDensity lITwoGraph lITwoGraph lEThreeBGraph = 0 := by
  simpa using pairDensity_twoFlagOfBool false false lEThreeBGraph rfl v3_1 v3_3 v3_1_ne_2.symm
    v3_2_ne_3 v3_1_ne_3 false true (adj_false_iff eThree_not_adj_2_1) (adj_true_iff eThree_adj_2_3)
/-- Disjoint-pair density of $(\LItwo, \LItwo)$ in `\LPthreeC` is $0$. -/
theorem labelledDisjointPairDensity_lITwo_lITwo_lPThreeC :
    labelledDisjointPairDensity lITwoGraph lITwoGraph lPThreeCGraph = 0 := by
  simpa using pairDensity_twoFlagOfBool false false lPThreeCGraph rfl v3_1 v3_3 v3_1_ne_2.symm
    v3_2_ne_3 v3_1_ne_3 true true (adj_true_iff pThree_adj_1_2.symm) (adj_true_iff pThree_adj_2_3)
/-- Disjoint-pair density of $(\LItwo, \LItwo)$ in `\LPthreeB` is $0$. -/
theorem labelledDisjointPairDensity_lITwo_lITwo_lPThreeB :
    labelledDisjointPairDensity lITwoGraph lITwoGraph lPThreeBGraph = 0 := by
  simpa using pairDensity_twoFlagOfBool false false lPThreeBGraph rfl v3_2 v3_3 v3_1_ne_2 v3_1_ne_3
    v3_2_ne_3 true false (adj_true_iff pThree_adj_1_2) (adj_false_iff pThree_not_adj_1_3)
/-- Disjoint-pair density of $(\LItwo, \LItwo)$ in `\LKthree` is $0$. -/
theorem labelledDisjointPairDensity_lITwo_lITwo_lKThree :
    labelledDisjointPairDensity lITwoGraph lITwoGraph lKThreeGraph = 0 := by
  simpa using pairDensity_twoFlagOfBool false false lKThreeGraph rfl v3_2 v3_3 v3_1_ne_2 v3_1_ne_3
    v3_2_ne_3 true true (adj_true_iff v3_1_ne_2) (adj_true_iff v3_1_ne_3)

/-- Disjoint-pair density of $(\LItwo, \LEtwo)$ in `\LIthree` is $0$. -/
theorem labelledDisjointPairDensity_lITwo_lETwo_lIThree :
    labelledDisjointPairDensity lITwoGraph lETwoGraph lIThreeGraph = 0 := by
  simpa using pairDensity_twoFlagOfBool false true lIThreeGraph rfl v3_2 v3_3 v3_1_ne_2 v3_1_ne_3
    v3_2_ne_3 false false (adj_false_iff id) (adj_false_iff id)
/-- Disjoint-pair density of $(\LItwo, \LEtwo)$ in `\LEthreeC` is $0$. -/
theorem labelledDisjointPairDensity_lITwo_lETwo_lEThreeC :
    labelledDisjointPairDensity lITwoGraph lETwoGraph lEThreeCGraph = 0 := by
  simpa using pairDensity_twoFlagOfBool false true lEThreeCGraph rfl v3_2 v3_3 v3_1_ne_2 v3_1_ne_3
    v3_2_ne_3 false false (adj_false_iff (eThree_not_adj_1 v3_2))
    (adj_false_iff (eThree_not_adj_1 v3_3))
/-- Disjoint-pair density of $(\LItwo, \LEtwo)$ in `\LEthreeB` is $1 / 2$. -/
theorem labelledDisjointPairDensity_lITwo_lETwo_lEThreeB :
    labelledDisjointPairDensity lITwoGraph lETwoGraph lEThreeBGraph = 1 / 2 := by
  have h := pairDensity_twoFlagOfBool false true lEThreeBGraph rfl v3_1 v3_3 v3_1_ne_2.symm
    v3_2_ne_3 v3_1_ne_3 false true (adj_false_iff eThree_not_adj_2_1) (adj_true_iff eThree_adj_2_3)
  simpa [twoFlagOfBool] using h
/-- Disjoint-pair density of $(\LItwo, \LEtwo)$ in `\LPthreeC` is $0$. -/
theorem labelledDisjointPairDensity_lITwo_lETwo_lPThreeC :
    labelledDisjointPairDensity lITwoGraph lETwoGraph lPThreeCGraph = 0 := by
  simpa using pairDensity_twoFlagOfBool false true lPThreeCGraph rfl v3_1 v3_3 v3_1_ne_2.symm
    v3_2_ne_3 v3_1_ne_3 true true (adj_true_iff pThree_adj_1_2.symm) (adj_true_iff pThree_adj_2_3)
/-- Disjoint-pair density of $(\LItwo, \LEtwo)$ in `\LPthreeB` is $1 / 2$. -/
theorem labelledDisjointPairDensity_lITwo_lETwo_lPThreeB :
    labelledDisjointPairDensity lITwoGraph lETwoGraph lPThreeBGraph = 1 / 2 := by
  have h := pairDensity_twoFlagOfBool false true lPThreeBGraph rfl v3_2 v3_3 v3_1_ne_2 v3_1_ne_3
    v3_2_ne_3 true false (adj_true_iff pThree_adj_1_2) (adj_false_iff pThree_not_adj_1_3)
  simpa [twoFlagOfBool] using h
/-- Disjoint-pair density of $(\LItwo, \LEtwo)$ in `\LKthree` is $0$. -/
theorem labelledDisjointPairDensity_lITwo_lETwo_lKThree :
    labelledDisjointPairDensity lITwoGraph lETwoGraph lKThreeGraph = 0 := by
  simpa using pairDensity_twoFlagOfBool false true lKThreeGraph rfl v3_2 v3_3 v3_1_ne_2 v3_1_ne_3
    v3_2_ne_3 true true (adj_true_iff v3_1_ne_2) (adj_true_iff v3_1_ne_3)

/-- Disjoint-pair density of $(\LEtwo, \LEtwo)$ in `\LIthree` is $0$. -/
theorem labelledDisjointPairDensity_lETwo_lETwo_lIThree :
    labelledDisjointPairDensity lETwoGraph lETwoGraph lIThreeGraph = 0 := by
  simpa using pairDensity_twoFlagOfBool true true lIThreeGraph rfl v3_2 v3_3 v3_1_ne_2 v3_1_ne_3
    v3_2_ne_3 false false (adj_false_iff id) (adj_false_iff id)
/-- Disjoint-pair density of $(\LEtwo, \LEtwo)$ in `\LEthreeC` is $0$. -/
theorem labelledDisjointPairDensity_lETwo_lETwo_lEThreeC :
    labelledDisjointPairDensity lETwoGraph lETwoGraph lEThreeCGraph = 0 := by
  simpa using pairDensity_twoFlagOfBool true true lEThreeCGraph rfl v3_2 v3_3 v3_1_ne_2 v3_1_ne_3
    v3_2_ne_3 false false (adj_false_iff (eThree_not_adj_1 v3_2))
    (adj_false_iff (eThree_not_adj_1 v3_3))
/-- Disjoint-pair density of $(\LEtwo, \LEtwo)$ in `\LEthreeB` is $0$. -/
theorem labelledDisjointPairDensity_lETwo_lETwo_lEThreeB :
    labelledDisjointPairDensity lETwoGraph lETwoGraph lEThreeBGraph = 0 := by
  simpa using pairDensity_twoFlagOfBool true true lEThreeBGraph rfl v3_1 v3_3 v3_1_ne_2.symm
    v3_2_ne_3 v3_1_ne_3 false true (adj_false_iff eThree_not_adj_2_1) (adj_true_iff eThree_adj_2_3)
/-- Disjoint-pair density of $(\LEtwo, \LEtwo)$ in `\LPthreeC` is $1$. -/
theorem labelledDisjointPairDensity_lETwo_lETwo_lPThreeC :
    labelledDisjointPairDensity lETwoGraph lETwoGraph lPThreeCGraph = 1 := by
  simpa using pairDensity_twoFlagOfBool true true lPThreeCGraph rfl v3_1 v3_3 v3_1_ne_2.symm
    v3_2_ne_3 v3_1_ne_3 true true (adj_true_iff pThree_adj_1_2.symm) (adj_true_iff pThree_adj_2_3)
/-- Disjoint-pair density of $(\LEtwo, \LEtwo)$ in `\LPthreeB` is $0$. -/
theorem labelledDisjointPairDensity_lETwo_lETwo_lPThreeB :
    labelledDisjointPairDensity lETwoGraph lETwoGraph lPThreeBGraph = 0 := by
  simpa using pairDensity_twoFlagOfBool true true lPThreeBGraph rfl v3_2 v3_3 v3_1_ne_2 v3_1_ne_3
    v3_2_ne_3 true false (adj_true_iff pThree_adj_1_2) (adj_false_iff pThree_not_adj_1_3)
/-- Disjoint-pair density of $(\LEtwo, \LEtwo)$ in `\LKthree` is $1$. -/
theorem labelledDisjointPairDensity_lETwo_lETwo_lKThree :
    labelledDisjointPairDensity lETwoGraph lETwoGraph lKThreeGraph = 1 := by
  simpa using pairDensity_twoFlagOfBool true true lKThreeGraph rfl v3_2 v3_3 v3_1_ne_2 v3_1_ne_3
    v3_2_ne_3 true true (adj_true_iff v3_1_ne_2) (adj_true_iff v3_1_ne_3)

private lemma card_verts_threeVertexFlagSet (H : ↥threeVertexFlagSet) :
    Fintype.card ↥H.1.base.verts = singlePointType.size + 2 := by
  rw [Fintype.card_coe, ← LabelledGraph.verts_def, isComplete_threeVertexFlagSet.1 H.1 H.2]; rfl

private def natIcc3FlagOfFin (F : FlagAlgebra.Flag singlePointType.finGraph (Fin (1 + 2))) :
    LabelledGraph singlePointType where
  base := ⟨natIcc 3, F.graph.comap (finEquivNatIcc 3).symm⟩
  theta := (finEquivNatIcc singlePointType.size).symm.toEmbedding.trans
    (F.embed.trans (finEquivNatIcc 3).toEmbedding)
  map_adj_iff i j := by
    rw [eq_onePt i, eq_onePt j]
    exact ⟨fun h ↦ ((F.graph.comap (finEquivNatIcc 3).symm).loopless.irrefl _ h).elim, False.elim⟩

private lemma natIcc3FlagOfFin_toFlag_isIso
    (F : FlagAlgebra.Flag singlePointType.finGraph (Fin (1 + 2))) :
    (natIcc3FlagOfFin F).toFlag.IsIso F :=
  ⟨⟨⟨(finEquivNatIcc 3).symm, Iff.rfl⟩, fun i ↦ by
    change (finEquivNatIcc 3).symm (finEquivNatIcc 3
      (F.embed ((finEquivNatIcc singlePointType.size).symm
        (finEquivNatIcc singlePointType.size i)))) = F.embed i
    rw [(finEquivNatIcc 3).symm_apply_apply,
      (finEquivNatIcc singlePointType.size).symm_apply_apply]⟩⟩

private noncomputable def threeVertexFlagSetEquivFlagClass :
    ↥threeVertexFlagSet ≃ FlagAlgebra.FlagClass singlePointType.finGraph 2 :=
  Equiv.ofBijective
    (fun H : ↥threeVertexFlagSet ↦ H.1.toFlag.toFlagClass (card_verts_threeVertexFlagSet H))
    ⟨fun H₁ H₂ hEq ↦ by
      have hc₁ := card_verts_threeVertexFlagSet H₁; have hc₂ := card_verts_threeVertexFlagSet H₂
      let c := H₂.1.toFlag.toFlagClass hc₂
      have h1 := (H₁.1.toFlag.toFlagClass_eq_mk_iff hc₁ c.out).mp (hEq.trans c.mk_out.symm)
      have h2 := (H₂.1.toFlag.toFlagClass_eq_mk_iff hc₂ c.out).mp c.mk_out.symm
      exact Subtype.ext (threeVertexFlagSet_eq_of_inv_eq H₁.2 H₂.2
        (singlePointFlagInv_eq_of_isIso
          ((LabelledGraph.isIso_iff_toFlag_isIso _ _).mpr (h1.trans h2.symm)))),
     fun c ↦ by
      obtain ⟨H, ⟨hH, hGH⟩, -⟩ := isComplete_threeVertexFlagSet.2 (natIcc3FlagOfFin c.out)
        (by rw [LabelledGraph.verts_def]; rfl)
      exact ⟨⟨H, hH⟩,
        ((H.toFlag.toFlagClass_eq_mk_iff (card_verts_threeVertexFlagSet ⟨H, hH⟩) c.out).mpr
          (((LabelledGraph.isIso_iff_toFlag_isIso _ _).mp hGH.symm).trans
            (natIcc3FlagOfFin_toFlag_isIso c.out))).trans c.mk_out⟩⟩

private lemma toFlagClass_density_eq {n₁ n₂ : ℕ} (F G : LabelledGraph singlePointType)
    (hF : Fintype.card ↥F.base.verts = singlePointType.size + n₁)
    (hG : Fintype.card ↥G.base.verts = singlePointType.size + n₂) :
    (F.toFlag.toFlagClass hF).density (G.toFlag.toFlagClass hG) = labelledDensity F G := by
  rw [FlagAlgebra.Flag.toFlagClass_def, FlagAlgebra.Flag.toFlagClass_def,
    FlagAlgebra.FlagClass.density_mk, labelledDensity_def]
  exact FlagAlgebra.subflagDensity_congr (F.toFlag.isIso_mapEquiv _).symm
    (G.toFlag.isIso_mapEquiv _).symm

private lemma tendsto_sum_finset_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma valid_mul_twoVert_threeVertexFlagSet {H₁ H₂ : LabelledGraph singlePointType}
    (hc₁ : Fintype.card ↥H₁.base.verts = singlePointType.size + 1)
    (hc₂ : Fintype.card ↥H₂.base.verts = singlePointType.size + 1) :
    (LabelledAssn.eq (.mul (.graph H₁) (.graph H₂))
      (.finsetSum threeVertexFlagSet fun H ↦
        .smul (labelledDisjointPairDensity H₁ H₂ H) (.graph H))).Valid := by
  rw [LabelledAssn.valid_eq_iff]; intro φ
  simp only [LabelledExpr.eval_mul, LabelledExpr.eval_graph, LabelledExpr.eval_finsetSum,
    LabelledExpr.eval_smul]
  obtain ⟨G, hconv, hlim⟩ := φ.exists_convergent_seq
  have hinc : IsIncreasingLabelledSeq G := ((isConvergentLabelledSeq_def G).mp hconv).1
  have hlhs := (hlim H₁).mul (hlim H₂)
  have hrhs := tendsto_sum_finset_real threeVertexFlagSet fun H _ ↦
    (hlim H).const_mul (labelledDisjointPairDensity H₁ H₂ H)
  have herr_inv : Tendsto (fun n : ℕ ↦ 1 / (((G n).order - 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop <| tendsto_natCast_atTop_atTop.comp <|
      tendsto_atTop.mpr fun b ↦ by
        filter_upwards [Filter.eventually_ge_atTop (b + 1)] with n hn
        have := hinc.id_le_order n; omega
  have herr_eq : (fun n : ℕ ↦ 1 - (((G n).order - singlePointType.size - 1).choose 1 : ℝ) /
      (((G n).order - singlePointType.size).choose 1 : ℝ)) =ᶠ[atTop]
      fun n : ℕ ↦ 1 / (((G n).order - 1 : ℕ) : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 3] with n hn
    have hord : 3 ≤ (G n).order := le_trans hn (hinc.id_le_order n)
    simp only [singlePointType_size, Nat.choose_one_right]
    have hpos : (((G n).order - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show (((G n).order - 1 - 1 : ℕ) : ℝ) = (((G n).order - 1 : ℕ) : ℝ) - 1 by
      rw [Nat.cast_sub (by omega), Nat.cast_one], sub_div, div_self hpos]; ring
  have herr := herr_inv.congr' herr_eq.symm
  have hdiff_abs : ∀ᶠ n in atTop,
      |labelledDensity H₁ (G n) * labelledDensity H₂ (G n) -
        ∑ H ∈ threeVertexFlagSet, labelledDisjointPairDensity H₁ H₂ H * labelledDensity H (G n)| ≤
        1 - (((G n).order - singlePointType.size - 1).choose 1 : ℝ) /
          (((G n).order - singlePointType.size).choose 1 : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 3] with n hn
    have hGn : 3 ≤ (G n).order := le_trans hn (hinc.id_le_order n)
    have hcG : Fintype.card ↥(G n).base.verts =
        singlePointType.size + ((G n).order - singlePointType.size) := by
      rw [Fintype.card_coe, ← NatGraph.order_def, ← LabelledGraph.order_def]
      simp only [singlePointType_size]; omega
    have hchain : ∑ H ∈ threeVertexFlagSet,
        labelledDisjointPairDensity H₁ H₂ H * labelledDensity H (G n) =
        (H₁.toFlag.toFlagClass hc₁).pairDensity (H₂.toFlag.toFlagClass hc₂)
          ((G n).toFlag.toFlagClass hcG) := by
      rw [FlagAlgebra.FlagClass.pairDensity_eq_sum_mul _ _ _
          (m₁ := 2) (by omega) (by simp only [singlePointType_size]; omega),
        ← Equiv.sum_comp threeVertexFlagSetEquivFlagClass
          (fun c ↦ (H₁.toFlag.toFlagClass hc₁).pairDensity (H₂.toFlag.toFlagClass hc₂) c *
            c.density ((G n).toFlag.toFlagClass hcG)),
        Finset.univ_eq_attach, ← Finset.sum_attach threeVertexFlagSet]
      refine Finset.sum_congr rfl fun H _ ↦ ?_
      have heqvH : threeVertexFlagSetEquivFlagClass H =
          H.1.toFlag.toFlagClass (card_verts_threeVertexFlagSet H) :=
        Equiv.ofBijective_apply _ _ H
      change labelledDisjointPairDensity H₁ H₂ H.1 * labelledDensity H.1 (G n) =
        (H₁.toFlag.toFlagClass hc₁).pairDensity (H₂.toFlag.toFlagClass hc₂)
          (threeVertexFlagSetEquivFlagClass H) *
          (threeVertexFlagSetEquivFlagClass H).density ((G n).toFlag.toFlagClass hcG)
      rw [heqvH, toFlagClass_density_eq H.1 (G n) _ hcG,
        FlagAlgebra.Flag.toFlagClass_def, FlagAlgebra.Flag.toFlagClass_def,
        FlagAlgebra.Flag.toFlagClass_def, FlagAlgebra.FlagClass.pairDensity_mk,
        labelledDisjointPairDensity_def,
        FlagAlgebra.pairDensity_congr (H₁.toFlag.isIso_mapEquiv _).symm
          (H₂.toFlag.isIso_mapEquiv _).symm (H.1.toFlag.isIso_mapEquiv _).symm]
    rw [hchain, ← toFlagClass_density_eq H₁ (G n) hc₁ hcG,
      ← toFlagClass_density_eq H₂ (G n) hc₂ hcG]
    exact FlagAlgebra.FlagClass.abs_density_mul_sub_pairDensity_le _ _ _
      (by simp only [singlePointType_size]; omega)
  have herr_neg : Tendsto (fun n : ℕ ↦
      -(1 - (((G n).order - singlePointType.size - 1).choose 1 : ℝ) /
        (((G n).order - singlePointType.size).choose 1 : ℝ))) atTop (𝓝 0) := by
    simpa using herr.neg
  have hdiff0 := tendsto_of_tendsto_of_tendsto_of_le_of_le' herr_neg herr
    (by filter_upwards [hdiff_abs] with _ h; exact (abs_le.mp h).1)
    (by filter_upwards [hdiff_abs] with _ h; exact (abs_le.mp h).2)
  linarith [tendsto_nhds_unique (hlhs.sub hrhs) hdiff0]

/-- Multiplication elimination for $\LItwo \cdot \LItwo = \LIthree + \LEthreeC$ in
$\mathsf{Expr}^{\tau_1}$. -/
theorem valid_mul_lITwo_lITwo :
    (LabelledAssn.eq
      (LabelledExpr.mul (LabelledExpr.graph lITwoGraph) (LabelledExpr.graph lITwoGraph))
      (LabelledExpr.add (LabelledExpr.graph lIThreeGraph)
        (LabelledExpr.graph lEThreeCGraph))).Valid := by
  have h := valid_mul_twoVert_threeVertexFlagSet
    (card_verts_twoFlagOfBool false) (card_verts_twoFlagOfBool false)
  rw [LabelledAssn.valid_eq_iff] at h ⊢; intro φ; have hφ := h φ
  simp only [twoFlagOfBool, LabelledExpr.eval_mul, LabelledExpr.eval_graph,
    LabelledExpr.eval_finsetSum, LabelledExpr.eval_smul, sum_threeVertexFlagSet,
    labelledDisjointPairDensity_lITwo_lITwo_lIThree,
    labelledDisjointPairDensity_lITwo_lITwo_lEThreeC,
    labelledDisjointPairDensity_lITwo_lITwo_lEThreeB,
    labelledDisjointPairDensity_lITwo_lITwo_lPThreeC,
    labelledDisjointPairDensity_lITwo_lITwo_lPThreeB,
    labelledDisjointPairDensity_lITwo_lITwo_lKThree] at hφ
  simp only [LabelledExpr.eval_mul, LabelledExpr.eval_add, LabelledExpr.eval_graph]; linarith

/-- Multiplication elimination for
$\LItwo \cdot \LEtwo = \frac{1}{2} \cdot \LEthreeB + \frac{1}{2} \cdot \LPthreeB$ in
$\mathsf{Expr}^{\tau_1}$. -/
theorem valid_mul_lITwo_lETwo :
    (LabelledAssn.eq
      (LabelledExpr.mul (LabelledExpr.graph lITwoGraph) (LabelledExpr.graph lETwoGraph))
      (LabelledExpr.add
        (LabelledExpr.smul (1 / 2) (LabelledExpr.graph lEThreeBGraph))
        (LabelledExpr.smul (1 / 2) (LabelledExpr.graph lPThreeBGraph)))).Valid := by
  have h := valid_mul_twoVert_threeVertexFlagSet
    (card_verts_twoFlagOfBool false) (card_verts_twoFlagOfBool true)
  rw [LabelledAssn.valid_eq_iff] at h ⊢; intro φ; have hφ := h φ
  simp only [twoFlagOfBool, LabelledExpr.eval_mul, LabelledExpr.eval_graph,
    LabelledExpr.eval_finsetSum, LabelledExpr.eval_smul, sum_threeVertexFlagSet,
    labelledDisjointPairDensity_lITwo_lETwo_lIThree,
    labelledDisjointPairDensity_lITwo_lETwo_lEThreeC,
    labelledDisjointPairDensity_lITwo_lETwo_lEThreeB,
    labelledDisjointPairDensity_lITwo_lETwo_lPThreeC,
    labelledDisjointPairDensity_lITwo_lETwo_lPThreeB,
    labelledDisjointPairDensity_lITwo_lETwo_lKThree] at hφ
  simp only [LabelledExpr.eval_mul, LabelledExpr.eval_add, LabelledExpr.eval_smul,
    LabelledExpr.eval_graph]; linarith

/-- Multiplication elimination for $\LEtwo \cdot \LEtwo = \LPthreeC + \LKthree$ in
$\mathsf{Expr}^{\tau_1}$. -/
theorem valid_mul_lETwo_lETwo :
    (LabelledAssn.eq
      (LabelledExpr.mul (LabelledExpr.graph lETwoGraph) (LabelledExpr.graph lETwoGraph))
      (LabelledExpr.add (LabelledExpr.graph lPThreeCGraph)
        (LabelledExpr.graph lKThreeGraph))).Valid := by
  have h := valid_mul_twoVert_threeVertexFlagSet
    (card_verts_twoFlagOfBool true) (card_verts_twoFlagOfBool true)
  rw [LabelledAssn.valid_eq_iff] at h ⊢; intro φ; have hφ := h φ
  simp only [twoFlagOfBool, LabelledExpr.eval_mul, LabelledExpr.eval_graph,
    LabelledExpr.eval_finsetSum, LabelledExpr.eval_smul, sum_threeVertexFlagSet,
    labelledDisjointPairDensity_lETwo_lETwo_lIThree,
    labelledDisjointPairDensity_lETwo_lETwo_lEThreeC,
    labelledDisjointPairDensity_lETwo_lETwo_lEThreeB,
    labelledDisjointPairDensity_lETwo_lETwo_lPThreeC,
    labelledDisjointPairDensity_lETwo_lETwo_lPThreeB,
    labelledDisjointPairDensity_lETwo_lETwo_lKThree] at hφ
  simp only [LabelledExpr.eval_mul, LabelledExpr.eval_add, LabelledExpr.eval_graph]; linarith

/-- The multiplication-free, $1^{\tau_1}$-free linear density expression
$\LIthree + \LEthreeC - \LEthreeB - \LPthreeB + \LPthreeC + \LKthree$ in $\mathsf{Expr}^{\tau_1}$.
-/
@[expose] def sixFlagLinearExpr : LabelledExpr singlePointType :=
  LabelledExpr.add
    (LabelledExpr.add
      (LabelledExpr.sub
        (LabelledExpr.sub
          (LabelledExpr.add (LabelledExpr.graph lIThreeGraph)
            (LabelledExpr.graph lEThreeCGraph))
          (LabelledExpr.graph lEThreeBGraph))
        (LabelledExpr.graph lPThreeBGraph))
      (LabelledExpr.graph lPThreeCGraph))
    (LabelledExpr.graph lKThreeGraph)

@[simp] lemma eval_sixFlagLinearExpr (φ : LabelledLimitingGraph singlePointType) :
    sixFlagLinearExpr.eval φ =
      φ lIThreeGraph + φ lEThreeCGraph - φ lEThreeBGraph - φ lPThreeBGraph +
        φ lPThreeCGraph + φ lKThreeGraph := by
  simp [sixFlagLinearExpr]

/-- Expansion and multiplication elimination of the squared expression
$(\LItwo - \LEtwo) \cdot (\LItwo - \LEtwo) =
\LIthree + \LEthreeC - \LEthreeB - \LPthreeB + \LPthreeC + \LKthree$ in
$\mathsf{Expr}^{\tau_1}$. -/
theorem valid_labelled_sq_lITwo_sub_lETwo_eq :
    (LabelledAssn.eq
      (LabelledExpr.mul
        (LabelledExpr.sub (LabelledExpr.graph lITwoGraph) (LabelledExpr.graph lETwoGraph))
        (LabelledExpr.sub (LabelledExpr.graph lITwoGraph) (LabelledExpr.graph lETwoGraph)))
      sixFlagLinearExpr).Valid := by
  have hsq := valid_labelled_sub_sq (.graph lITwoGraph) (.graph lETwoGraph)
  have hII := valid_mul_lITwo_lITwo
  have hIE := valid_mul_lITwo_lETwo
  have hEE := valid_mul_lETwo_lETwo
  rw [LabelledAssn.valid_eq_iff] at hsq hII hIE hEE ⊢; intro φ
  have h1 := hsq φ; have h2 := hII φ; have h3 := hIE φ; have h4 := hEE φ
  simp only [LabelledExpr.eval_mul, LabelledExpr.eval_sub, LabelledExpr.eval_add,
    LabelledExpr.eval_smul, LabelledExpr.eval_graph, eval_sixFlagLinearExpr] at h1 h2 h3 h4 ⊢
  linarith

/-- Non-negativity of `sixFlagLinearExpr` in the $\tau_1$-labelled flag algebra, derived from
sum-of-squares validity (`valid_labelled_sum_of_squares`) and
`valid_labelled_sq_lITwo_sub_lETwo_eq`:
$\LIthree + \LEthreeC - \LEthreeB - \LPthreeB + \LPthreeC + \LKthree \geq 0^{\tau_1}$. -/
theorem valid_labelled_sixFlagLinearExpr_ge_zero :
    (LabelledAssn.ge sixFlagLinearExpr LabelledExpr.zero).Valid := by
  let diffExpr : LabelledExpr singlePointType :=
    LabelledExpr.sub (LabelledExpr.graph lITwoGraph) (LabelledExpr.graph lETwoGraph)
  have hsos := valid_labelled_sum_of_squares ({()} : Finset Unit) (fun _ ↦ diffExpr)
  have heq := valid_labelled_sq_lITwo_sub_lETwo_eq
  rw [LabelledAssn.valid_ge_iff] at hsos ⊢; rw [LabelledAssn.valid_eq_iff] at heq; intro φ
  have hsosφ := hsos φ; have heqφ := heq φ
  simp only [LabelledExpr.eval_zero, LabelledExpr.eval_finsetSum, Finset.sum_singleton] at hsosφ ⊢
  linarith

end Papers.arxiv_2601_12741
