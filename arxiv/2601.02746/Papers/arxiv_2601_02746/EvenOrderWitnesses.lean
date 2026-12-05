module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Akansha, K. C. Sivakumar,
   "Affirmative Results on a Conjecture on the Column Space of the Adjacency Matrix",
   arXiv:2601.02746, https://arxiv.org/abs/2601.02746. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2601_02746/README.md. -/

public import Papers.arxiv_2601_02746.Defs
public import Papers.arxiv_2601_02746.EvenOrderGraphs
public import Papers.arxiv_2601_02746.Reformulation

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 4.2 Witnesses: Remarks 4.2–4.3 and Figure 6 (`F16a`, `F16b`, `F18b`, `F18c`)

Formalizes the remainder of Section 4.2 of Akansha–Sivakumar (`arXiv:2601.02746v1`), inside
`namespace Papers.arxiv_2601_02746` under standard Lean axioms.

## Main declarations

- **Remark 4.2 (`rem:k7failure`, `k = 7`)**: `isEvenOrderDesign_rem32TikzGraph`,
  `not_isEvenOrderDesign_rem32MatrixGraph`, `rem32MatrixGraph_not_isCoreGraph`,
  `rem32TikzGraph_not_isCoreGraph`, `rem32MatrixGraph_not_satisfiesCounterexampleConds`,
  `rem32TikzGraph_not_satisfiesCounterexampleConds`, `rem32_remark42`.
- `fig6F16a`, `fig6F16b`: first two Figure 6 graphs (`k = 8`), showing nullity `1`, failure of
  `IsCoreGraph` / `IsNutGraph` / `SimpleGraph.IsMainEigenvalue _ 0` /
  `SatisfiesCounterexampleConds`, and `HasAckRowSpaceVec` via `{0}`.
- `fig6F18b`: third Figure 6 graph (`k = 9`), proving `IsCoreGraph` failure / `¬ IsNutGraph` /
  `SimpleGraph.IsMainEigenvalue _ 0` / `SatisfiesCounterexampleConds`, `HasAckRowSpaceVec`, and
  the caption's row dependence.
- `fig6F18c`: fourth Figure 6 graph (`k = 9`), proving `(fig6F18c.adjMatrix ℝ).det = 15 ≠ 0`
  (refuting the Figure 6 caption's claimed row linear dependence), `adjNullity = 0`, and
  therefore `¬ IsCoreGraph` / `¬ IsNutGraph` / `¬ fig6F18c.IsMainEigenvalue 0`, while still
  satisfying `HasAckRowSpaceVec` (Remark 4.2).
- `evenGraphs_remark43`: Remark 4.3 invariants (`diam = 2`, dominating vertex, common neighbor on
  every edge, and `HasAckRowSpaceVec`) for `evenGraph8`, `evenGraph10`, `evenGraph12`.

## Source correspondence & errata

Corresponds to `arxivsub.tex` (lines 813–1091). For the fourth
graph of Figure 6 (`fig6F18c`), the caption asserts the row dependence
`a⁴ - a⁵ + a⁶ - a⁸ + a⁹ - 2a³ + a¹² - a¹⁴ - a¹⁵ - a¹⁶ + 2a¹⁸ = 0`. In fact
`(fig6F18c.adjMatrix ℝ).det = 15 ≠ 0` (`fig6F18c_det_adjMatrix`), so `fig6F18c.adjNullity = 0`
and the claimed relation evaluates to `-1 ≠ 0` at coordinate `0`
(`fig6F18c_claimedVec_mulVec_ne_zero`); Remark 4.2's conclusions (`¬ fig6F18c.IsNutGraph`,
`¬ fig6F18c.IsMainEigenvalue 0`, `¬ SatisfiesCounterexampleConds fig6F18c`, and
`fig6F18c.HasAckRowSpaceVec`) remain valid.
-/

public section

namespace Papers.arxiv_2601_02746

open Matrix SimpleGraph

/-! ### 1. Shared Kernel and Structural Helper Lemmas -/

private lemma sum_smul_adjMatrix_row_eq_mulVec' {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V → ℝ) :
    (∑ i : V, x i • G.adjMatrix ℝ i) = G.adjMatrix ℝ *ᵥ x := by
  ext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, adjMatrix_apply,
    mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [adj_comm]

private lemma adjNullity_eq_one_of_ker_span' {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {x : V → ℝ} (hx_ne : x ≠ 0)
    (hker : ∀ y : V → ℝ, G.adjMatrix ℝ *ᵥ y = 0 ↔ ∃ c : ℝ, y = c • x) :
    G.adjNullity = 1 := by
  have hx_mul : G.adjMatrix ℝ *ᵥ x = 0 := (hker x).mpr ⟨1, (one_smul ℝ x).symm⟩
  have hx_mem : (⟨x, hx_mul⟩ : LinearMap.ker (G.adjMatrix ℝ).mulVecLin) ≠ 0 :=
    fun h0 ↦ hx_ne (congrArg Subtype.val h0)
  rw [adjNullity_eq_finrank_ker, finrank_eq_one_iff_of_ne_zero' ⟨x, hx_mul⟩ hx_mem]
  rintro ⟨y, hy⟩; obtain ⟨c, hc⟩ := (hker y).mp hy; exact ⟨c, Subtype.ext hc.symm⟩

private lemma not_isCoreGraph_of_ker_span_vanish {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {x : V → ℝ} (v₀ : V) (hx0 : x v₀ = 0)
    (hker : ∀ y : V → ℝ, G.adjMatrix ℝ *ᵥ y = 0 ↔ ∃ c : ℝ, y = c • x) :
    ¬ G.IsCoreGraph := by
  intro hcore
  obtain ⟨y, hy_ker, hyv₀⟩ := (isCoreVertex_iff G v₀).mp (((isCoreGraph_iff G).mp hcore).2 v₀)
  obtain ⟨c, rfl⟩ := (hker y).mp hy_ker
  exact hyv₀ (by simp [hx0])

private lemma not_isMainEigenvalue_zero_of_ker_span_sum {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {x : V → ℝ} (hx_sum : ∑ v : V, x v = 0)
    (hker : ∀ y : V → ℝ, G.adjMatrix ℝ *ᵥ y = 0 ↔ ∃ c : ℝ, y = c • x) :
    ¬ G.IsMainEigenvalue 0 := by
  rw [isMainEigenvalue_zero_iff]
  rintro ⟨y, hy_ker, hy_sum⟩
  obtain ⟨c, rfl⟩ := (hker y).mp hy_ker
  exact hy_sum (by simp [← Finset.mul_sum, hx_sum])

private lemma not_satisfiesCounterexampleConds_of_not_isCoreGraph {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hncore : ¬ G.IsCoreGraph) : ¬ SatisfiesCounterexampleConds G :=
  fun h ↦ hncore (satisfiesCounterexampleConds_def G ▸ h).1

private lemma hasAck_singleton_zero_of_ker_span {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [Zero V] {x : V → ℝ} (hx_ne : x ≠ 0)
    (hker : ∀ y : V → ℝ, G.adjMatrix ℝ *ᵥ y = 0 ↔ ∃ c : ℝ, y = c • x)
    (hx0 : x 0 = 0) (hdeg : ∀ v : V, 1 ≠ G.degree v) :
    G.HasAckRowSpaceVec := by
  have hnull : G.adjNullity = 1 := adjNullity_eq_one_of_ker_span' G hx_ne hker
  have hx_mul : G.adjMatrix ℝ *ᵥ x = 0 := (hker x).mpr ⟨1, (one_smul ℝ x).symm⟩
  have hS : IsZeroSumSubset x ({0} : Finset V) :=
    (isZeroSumSubset_iff x {0}).mpr ⟨⟨0, Finset.mem_singleton_self 0⟩, by simp [hx0]⟩
  exact hasAckRowSpaceVec_of_isZeroSumSubset_of_forall_card_ne_degree hnull hx_ne hx_mul hS
    (fun v ↦ by simpa using hdeg v)

/-! ### 2. Remark 4.2 (`rem:k7failure`): `k = 7` Graphs `rem32MatrixGraph` and `rem32TikzGraph` -/

/-- `rem32TikzGraph` satisfies Definition 4.2 for `k = 7` (`vdom = 0`, `s₅ = 5`, `s₆ = 7`,
`V₄ = {1, 2, 3, 4, 6, 8, 9}`, `V₂ = {10, 11, 12, 13}`). -/
theorem isEvenOrderDesign_rem32TikzGraph : IsEvenOrderDesign rem32TikzGraph 7 := by
  rw [isEvenOrderDesign_iff]
  refine ⟨by decide, 0, 5, 7, {1, 2, 3, 4, 6, 8, 9}, {10, 11, 12, 13}, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_,
    by decide, by decide, ?_, by decide, ?_, ⟨6, by decide⟩, ⟨12, by decide⟩, ?_, ?_, ?_, ?_⟩
  · intro v; fin_cases v <;> decide
  · intro w hw; fin_cases w <;> first | exact absurd rfl hw | decide
  · intro u hu; fin_cases u <;> simp at hu <;> first
      | exact ⟨2, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨8, by decide⟩ | exact ⟨6, by decide⟩
  · rw [rem32TikzGraph_degree_eq 5]; rfl
  · rw [rem32TikzGraph_degree_eq 7]; rfl
  · intro u hu; rw [rem32TikzGraph_degree_eq u]; fin_cases u <;> simp at hu <;> rfl
  · intro w hw; rw [rem32TikzGraph_degree_eq w]; fin_cases w <;> simp at hw <;> rfl

/-- `rem32MatrixGraph` fails `IsEvenOrderDesign _ 7` since vertex `4` has degree `3`. -/
theorem not_isEvenOrderDesign_rem32MatrixGraph : ¬ IsEvenOrderDesign rem32MatrixGraph 7 := by
  intro h
  have h3 := (h.two_le_degree_and_ne_three 4).2
  rw [rem32MatrixGraph_degree_eq 4] at h3
  exact h3 rfl

/-- `rem32MatrixGraph` is not a core graph (every kernel vector vanishes at `0`). -/
theorem rem32MatrixGraph_not_isCoreGraph : ¬ rem32MatrixGraph.IsCoreGraph :=
  not_isCoreGraph_of_ker_span_vanish rem32MatrixGraph 0 (by simp [rem32NullVec_def])
    rem32MatrixGraph_ker_iff

/-- `rem32TikzGraph` is not a core graph (every kernel vector vanishes at `0`). -/
theorem rem32TikzGraph_not_isCoreGraph : ¬ rem32TikzGraph.IsCoreGraph :=
  not_isCoreGraph_of_ker_span_vanish rem32TikzGraph 0 (by simp [rem32NullVec_def])
    rem32TikzGraph_ker_iff

/-- `rem32MatrixGraph` does not lie in `𝒞` (`SatisfiesCounterexampleConds`). -/
theorem rem32MatrixGraph_not_satisfiesCounterexampleConds :
    ¬ SatisfiesCounterexampleConds rem32MatrixGraph :=
  not_satisfiesCounterexampleConds_of_not_isCoreGraph rem32MatrixGraph
    rem32MatrixGraph_not_isCoreGraph

/-- `rem32TikzGraph` does not lie in `𝒞` (`SatisfiesCounterexampleConds`). -/
theorem rem32TikzGraph_not_satisfiesCounterexampleConds :
    ¬ SatisfiesCounterexampleConds rem32TikzGraph :=
  not_satisfiesCounterexampleConds_of_not_isCoreGraph rem32TikzGraph rem32TikzGraph_not_isCoreGraph

/-- **Remark 4.2 (`rem:k7failure`, `k = 7`)**: `rem32TikzGraph` satisfies `IsEvenOrderDesign _ 7`
with nullity `1`, yet neither `rem32MatrixGraph` nor `rem32TikzGraph` is a nut graph, core graph,
or member of `𝒞` (with `0` non-main), while both satisfy ACK. -/
theorem rem32_remark42 :
    IsEvenOrderDesign rem32TikzGraph 7 ∧
      (rem32MatrixGraph.adjNullity = 1 ∧ ¬ rem32MatrixGraph.IsNutGraph ∧
        ¬ rem32MatrixGraph.IsMainEigenvalue 0 ∧
        ¬ SatisfiesCounterexampleConds rem32MatrixGraph ∧
        rem32MatrixGraph.HasAckRowSpaceVec) ∧
      (rem32TikzGraph.adjNullity = 1 ∧ ¬ rem32TikzGraph.IsNutGraph ∧
        ¬ rem32TikzGraph.IsMainEigenvalue 0 ∧
        ¬ SatisfiesCounterexampleConds rem32TikzGraph ∧
        rem32TikzGraph.HasAckRowSpaceVec) :=
  ⟨isEvenOrderDesign_rem32TikzGraph,
    ⟨rem32MatrixGraph_adjNullity, rem32_not_isNutGraph.1,
      rem32MatrixGraph_not_isMainEigenvalue_zero, rem32MatrixGraph_not_satisfiesCounterexampleConds,
      rem32MatrixGraph_hasAckRowSpaceVec⟩,
    ⟨rem32TikzGraph_adjNullity, rem32_not_isNutGraph.2,
      rem32TikzGraph_not_isMainEigenvalue_zero, rem32TikzGraph_not_satisfiesCounterexampleConds,
      rem32TikzGraph_hasAckRowSpaceVec⟩⟩

/-! ### 3. Figure 6 (`k = 8`): Graphs `fig6F16a` and `fig6F16b` -/

/-- Shared edge set of the two `16`-vertex graphs in Figure 6 (0-indexed `0..15` for TikZ labels
`1..16`), before adding `s(11, 12)` (`fig6F16a`) or `s(12, 13)` (`fig6F16b`). -/
def fig6F16BaseEdges : Finset (Sym2 (Fin 16)) :=
  { s(0, 1), s(0, 2), s(0, 3), s(0, 4), s(0, 5), s(0, 6), s(0, 7), s(0, 8), s(0, 9), s(0, 10),
    s(0, 11), s(0, 12), s(0, 13), s(0, 14), s(0, 15), s(1, 2), s(2, 3), s(3, 4), s(4, 5), s(5, 6),
    s(6, 7), s(7, 8), s(8, 9), s(9, 10), s(10, 1), s(1, 11), s(3, 12), s(5, 13), s(7, 14),
    s(9, 15), s(2, 8), s(3, 5), s(4, 6), s(5, 10) }

/-- Definitional expansion of `fig6F16BaseEdges`. -/
theorem fig6F16BaseEdges_def :
    fig6F16BaseEdges = { s(0, 1), s(0, 2), s(0, 3), s(0, 4), s(0, 5), s(0, 6), s(0, 7), s(0, 8),
      s(0, 9), s(0, 10), s(0, 11), s(0, 12), s(0, 13), s(0, 14), s(0, 15), s(1, 2), s(2, 3),
      s(3, 4), s(4, 5), s(5, 6), s(6, 7), s(7, 8), s(8, 9), s(9, 10), s(10, 1), s(1, 11),
      s(3, 12), s(5, 13), s(7, 14), s(9, 15), s(2, 8), s(3, 5), s(4, 6), s(5, 10) } := by rfl

/-- Edge set of the first `16`-vertex graph in Figure 6 (`w₁`–`w₃`, i.e., `s(11, 12)`). -/
def fig6F16aEdges : Finset (Sym2 (Fin 16)) := insert s(11, 12) fig6F16BaseEdges

/-- Definitional expansion of `fig6F16aEdges`. -/
theorem fig6F16aEdges_def : fig6F16aEdges = insert s(11, 12) fig6F16BaseEdges := by rfl

/-- First `16`-vertex witness graph `fig6F16a` from Figure 6 (`k = 8`). -/
def fig6F16a : SimpleGraph (Fin 16) :=
  SimpleGraph.fromEdgeSet (fig6F16aEdges : Set (Sym2 (Fin 16)))

/-- Definitional expansion of `fig6F16a`. -/
theorem fig6F16a_def :
    fig6F16a = SimpleGraph.fromEdgeSet (fig6F16aEdges : Set (Sym2 (Fin 16))) := by rfl

/-- Adjacency characterization for `fig6F16a`. -/
@[simp] theorem fig6F16a_adj (u v : Fin 16) :
    fig6F16a.Adj u v ↔ s(u, v) ∈ fig6F16aEdges ∧ u ≠ v := by
  rw [fig6F16a_def, fromEdgeSet_adj]; rfl

/-- Decidable adjacency instance for `fig6F16a`. -/
instance instDecidableRelFig6F16aAdj : DecidableRel fig6F16a.Adj :=
  fun u v ↦ decidable_of_iff (s(u, v) ∈ fig6F16aEdges ∧ u ≠ v) (fig6F16a_adj u v).symm

/-- Edge set of the second `16`-vertex graph in Figure 6 (`w₅`–`w₃`, i.e., `s(12, 13)`). -/
def fig6F16bEdges : Finset (Sym2 (Fin 16)) := insert s(12, 13) fig6F16BaseEdges

/-- Definitional expansion of `fig6F16bEdges`. -/
theorem fig6F16bEdges_def : fig6F16bEdges = insert s(12, 13) fig6F16BaseEdges := by rfl

/-- Second `16`-vertex witness graph `fig6F16b` from Figure 6 (`k = 8`). -/
def fig6F16b : SimpleGraph (Fin 16) :=
  SimpleGraph.fromEdgeSet (fig6F16bEdges : Set (Sym2 (Fin 16)))

/-- Definitional expansion of `fig6F16b`. -/
theorem fig6F16b_def :
    fig6F16b = SimpleGraph.fromEdgeSet (fig6F16bEdges : Set (Sym2 (Fin 16))) := by rfl

/-- Adjacency characterization for `fig6F16b`. -/
@[simp] theorem fig6F16b_adj (u v : Fin 16) :
    fig6F16b.Adj u v ↔ s(u, v) ∈ fig6F16bEdges ∧ u ≠ v := by
  rw [fig6F16b_def, fromEdgeSet_adj]; rfl

/-- Decidable adjacency instance for `fig6F16b`. -/
instance instDecidableRelFig6F16bAdj : DecidableRel fig6F16b.Adj :=
  fun u v ↦ decidable_of_iff (s(u, v) ∈ fig6F16bEdges ∧ u ≠ v) (fig6F16b_adj u v).symm

private def fig6F16aNbrs : Fin 16 → Finset (Fin 16) :=
  ![{1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15},
    {0, 2, 10, 11}, {0, 1, 3, 8}, {0, 2, 4, 5, 12}, {0, 3, 5, 6}, {0, 3, 4, 6, 10, 13},
    {0, 4, 5, 7}, {0, 6, 8, 14}, {0, 2, 7, 9}, {0, 8, 10, 15}, {0, 1, 5, 9},
    {0, 1, 12}, {0, 3, 11}, {0, 5}, {0, 7}, {0, 9}]

private def fig6F16bNbrs : Fin 16 → Finset (Fin 16) :=
  ![{1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15},
    {0, 2, 10, 11}, {0, 1, 3, 8}, {0, 2, 4, 5, 12}, {0, 3, 5, 6}, {0, 3, 4, 6, 10, 13},
    {0, 4, 5, 7}, {0, 6, 8, 14}, {0, 2, 7, 9}, {0, 8, 10, 15}, {0, 1, 5, 9},
    {0, 1}, {0, 3, 13}, {0, 5, 12}, {0, 7}, {0, 9}]

private lemma fig6F16a_neighborFinset (v : Fin 16) :
    fig6F16a.neighborFinset v = fig6F16aNbrs v := by revert v; decide

private lemma fig6F16b_neighborFinset (v : Fin 16) :
    fig6F16b.neighborFinset v = fig6F16bNbrs v := by revert v; decide

/-- Degree sequence `[15, 4, 4, 5, 4, 6, 4, 4, 4, 4, 4, 3, 3, 2, 2, 2]` of `fig6F16a`. -/
theorem fig6F16a_degree (v : Fin 16) :
    fig6F16a.degree v = ![15, 4, 4, 5, 4, 6, 4, 4, 4, 4, 4, 3, 3, 2, 2, 2] v := by
  rw [← card_neighborFinset_eq_degree, fig6F16a_neighborFinset v]; revert v; decide

/-- Degree multiset `{2,2,2,3,3,4,4,4,4,4,4,4,4,5,6,15}` of `fig6F16a`. -/
theorem fig6F16a_degreeMultiset :
    Finset.univ.val.map (fun v ↦ fig6F16a.degree v) =
      {2, 2, 2, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 5, 6, 15} := by
  rw [Multiset.map_congr rfl fun v _ ↦ fig6F16a_degree v]; decide

/-- Degree sequence `[15, 4, 4, 5, 4, 6, 4, 4, 4, 4, 4, 2, 3, 3, 2, 2]` of `fig6F16b`. -/
theorem fig6F16b_degree (v : Fin 16) :
    fig6F16b.degree v = ![15, 4, 4, 5, 4, 6, 4, 4, 4, 4, 4, 2, 3, 3, 2, 2] v := by
  rw [← card_neighborFinset_eq_degree, fig6F16b_neighborFinset v]; revert v; decide

/-- Degree multiset `{2,2,2,3,3,4,4,4,4,4,4,4,4,5,6,15}` of `fig6F16b`. -/
theorem fig6F16b_degreeMultiset :
    Finset.univ.val.map (fun v ↦ fig6F16b.degree v) =
      {2, 2, 2, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 5, 6, 15} := by
  rw [Multiset.map_congr rfl fun v _ ↦ fig6F16b_degree v]; decide

/-- Shared kernel vector `(0, 0, 0, 1, 0, 0, -1, 0, -1, 0, 1, -1, 0, -1, 2, 0)ᵀ` of `fig6F16a`
and `fig6F16b`, opposite to `a⁷ + a⁹ + a¹² + a¹⁴ - a⁴ - a¹¹ - 2a¹⁵ = 0`. -/
def fig6F16KerVec : Fin 16 → ℝ := ![0, 0, 0, 1, 0, 0, -1, 0, -1, 0, 1, -1, 0, -1, 2, 0]

/-- Definitional expansion of `fig6F16KerVec`. -/
theorem fig6F16KerVec_def :
    fig6F16KerVec = ![0, 0, 0, 1, 0, 0, -1, 0, -1, 0, 1, -1, 0, -1, 2, 0] := by rfl

/-- `fig6F16KerVec` is nonzero. -/
theorem fig6F16KerVec_ne_zero : fig6F16KerVec ≠ 0 := fun h0 ↦ by
  have h := congrFun h0 3; norm_num [fig6F16KerVec_def] at h

/-- `fig6F16KerVec 0 = 0`. -/
theorem fig6F16KerVec_zero : fig6F16KerVec 0 = 0 := by norm_num [fig6F16KerVec_def]

/-- `∑ v, fig6F16KerVec v = 0`. -/
theorem fig6F16KerVec_sum : ∑ v : Fin 16, fig6F16KerVec v = 0 := by
  simp [Fin.sum_univ_succ, fig6F16KerVec_def]; norm_num

/-- Characterization of `ker (fig6F16a.adjMatrix ℝ)`. -/
theorem fig6F16a_ker_iff (y : Fin 16 → ℝ) :
    fig6F16a.adjMatrix ℝ *ᵥ y = 0 ↔ ∃ c : ℝ, y = c • fig6F16KerVec := by
  constructor
  · intro hy
    have row : ∀ k : Fin 16, ∑ w ∈ fig6F16aNbrs k, y w = 0 := fun k ↦ by
      simpa [adjMatrix_mulVec_apply, fig6F16a_neighborFinset k] using congrFun hy k
    have r0 := row 0; have r1 := row 1; have r2 := row 2; have r3 := row 3
    have r4 := row 4; have r5 := row 5; have r6 := row 6; have r7 := row 7
    have r8 := row 8; have r9 := row 9; have r10 := row 10; have r11 := row 11
    have r12 := row 12; have r13 := row 13; have r14 := row 14; have r15 := row 15
    simp only [fig6F16aNbrs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_singleton, Fin.reduceEq, or_self, not_false_eq_true]
      at r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15
    have h5 : y 5 = -y 0 := by linarith only [r13]
    have h7 : y 7 = -y 0 := by linarith only [r14]
    have h9 : y 9 = -y 0 := by linarith only [r15]
    have h6 : y 6 = -y 3 := by linarith only [r4, h5]
    have h4 : y 4 = y 0 := by linarith only [r6, h5, h7]
    have h2 : y 2 = y 0 := by linarith only [r8, h7, h9]
    have h1 : y 1 = y 0 := by linarith only [r10, h5, h9]
    have h11 : y 11 = -y 0 - y 3 := by linarith only [r12]
    have h12 : y 12 = -2 * y 0 := by linarith only [r11, h1]
    have h10 : y 10 = y 3 - y 0 := by linarith only [r1, h1, h2, h11]
    have h8 : y 8 = -2 * y 0 - y 3 := by linarith only [r2, h1]
    have h13 : y 13 = -y 0 - y 3 := by linarith only [r5, h4, h6, h10]
    have h14 : y 14 = y 0 + 2 * y 3 := by linarith only [r7, h6, h8]
    have h15 : y 15 = 2 * y 0 := by linarith only [r9, h8, h10]
    have h0 : y 0 = 0 := by
      linarith only [r0, h1, h2, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
    refine ⟨y 3, ?_⟩
    ext i; fin_cases i <;> simp [fig6F16KerVec_def] <;>
      linarith only [h0, h1, h2, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
  · rintro ⟨c, rfl⟩
    ext i; rw [adjMatrix_mulVec_apply, Pi.zero_apply, fig6F16a_neighborFinset i]
    fin_cases i <;> simp [fig6F16aNbrs, fig6F16KerVec_def] <;> ring

/-- Characterization of `ker (fig6F16b.adjMatrix ℝ)`. -/
theorem fig6F16b_ker_iff (y : Fin 16 → ℝ) :
    fig6F16b.adjMatrix ℝ *ᵥ y = 0 ↔ ∃ c : ℝ, y = c • fig6F16KerVec := by
  constructor
  · intro hy
    have row : ∀ k : Fin 16, ∑ w ∈ fig6F16bNbrs k, y w = 0 := fun k ↦ by
      simpa [adjMatrix_mulVec_apply, fig6F16b_neighborFinset k] using congrFun hy k
    have r0 := row 0; have r1 := row 1; have r2 := row 2; have r3 := row 3
    have r4 := row 4; have r5 := row 5; have r6 := row 6; have r7 := row 7
    have r8 := row 8; have r9 := row 9; have r10 := row 10; have r11 := row 11
    have r12 := row 12; have r13 := row 13; have r14 := row 14; have r15 := row 15
    simp only [fig6F16bNbrs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_singleton, Fin.reduceEq, or_self, not_false_eq_true]
      at r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15
    have h1 : y 1 = -y 0 := by linarith only [r11]
    have h7 : y 7 = -y 0 := by linarith only [r14]
    have h9 : y 9 = -y 0 := by linarith only [r15]
    have h5 : y 5 = y 0 := by linarith only [r10, h1, h9]
    have h4 : y 4 = -y 0 := by linarith only [r6, h5, h7]
    have h6 : y 6 = -2 * y 0 - y 3 := by linarith only [r4, h5]
    have h2 : y 2 = y 0 := by linarith only [r8, h7, h9]
    have h13 : y 13 = -y 0 - y 3 := by linarith only [r12]
    have h12 : y 12 = -2 * y 0 := by linarith only [r13, h5]
    have h8 : y 8 = -y 3 := by linarith only [r2, h1]
    have h10 : y 10 = 3 * y 0 + y 3 := by linarith only [r5, h4, h6, h13]
    have h11 : y 11 = -5 * y 0 - y 3 := by linarith only [r1, h2, h10]
    have h14 : y 14 = y 0 + 2 * y 3 := by linarith only [r7, h6, h8]
    have h15 : y 15 = -4 * y 0 := by linarith only [r9, h8, h10]
    have h0 : y 0 = 0 := by
      linarith only [r0, h1, h2, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
    refine ⟨y 3, ?_⟩
    ext i; fin_cases i <;> simp [fig6F16KerVec_def] <;>
      linarith only [h0, h1, h2, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
  · rintro ⟨c, rfl⟩
    ext i; rw [adjMatrix_mulVec_apply, Pi.zero_apply, fig6F16b_neighborFinset i]
    fin_cases i <;> simp [fig6F16bNbrs, fig6F16KerVec_def] <;> ring

/-- `fig6F16KerVec` lies in `ker (fig6F16a.adjMatrix ℝ)`. -/
theorem fig6F16aKerVec_mulVec : fig6F16a.adjMatrix ℝ *ᵥ fig6F16KerVec = 0 :=
  (fig6F16a_ker_iff fig6F16KerVec).mpr ⟨1, (one_smul ℝ fig6F16KerVec).symm⟩

/-- `fig6F16KerVec` lies in `ker (fig6F16b.adjMatrix ℝ)`. -/
theorem fig6F16bKerVec_mulVec : fig6F16b.adjMatrix ℝ *ᵥ fig6F16KerVec = 0 :=
  (fig6F16b_ker_iff fig6F16KerVec).mpr ⟨1, (one_smul ℝ fig6F16KerVec).symm⟩

private lemma fig6F16_row_dependency {G : SimpleGraph (Fin 16)} [DecidableRel G.Adj]
    (hmul : G.adjMatrix ℝ *ᵥ fig6F16KerVec = 0) :
    G.adjMatrix ℝ 6 + G.adjMatrix ℝ 8 + G.adjMatrix ℝ 11 + G.adjMatrix ℝ 13 -
      G.adjMatrix ℝ 3 - G.adjMatrix ℝ 10 - (2 : ℝ) • G.adjMatrix ℝ 14 = 0 := by
  have h := (sum_smul_adjMatrix_row_eq_mulVec' G (-fig6F16KerVec)).trans
    (by rw [mulVec_neg, hmul, neg_zero])
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Pi.neg_apply, fig6F16KerVec_def,
    Matrix.cons_val_zero, Matrix.cons_val_succ] at h
  rw [← h]; ext j; simp; ring

/-- Row dependency `a⁷ + a⁹ + a¹² + a¹⁴ - a⁴ - a¹¹ - 2a¹⁵ = 0` for `fig6F16a` (0-indexed). -/
theorem fig6F16a_row_dependency :
    fig6F16a.adjMatrix ℝ 6 + fig6F16a.adjMatrix ℝ 8 + fig6F16a.adjMatrix ℝ 11 +
      fig6F16a.adjMatrix ℝ 13 - fig6F16a.adjMatrix ℝ 3 - fig6F16a.adjMatrix ℝ 10 -
      (2 : ℝ) • fig6F16a.adjMatrix ℝ 14 = 0 :=
  fig6F16_row_dependency fig6F16aKerVec_mulVec

/-- Row dependency `a⁷ + a⁹ + a¹² + a¹⁴ - a⁴ - a¹¹ - 2a¹⁵ = 0` for `fig6F16b` (0-indexed). -/
theorem fig6F16b_row_dependency :
    fig6F16b.adjMatrix ℝ 6 + fig6F16b.adjMatrix ℝ 8 + fig6F16b.adjMatrix ℝ 11 +
      fig6F16b.adjMatrix ℝ 13 - fig6F16b.adjMatrix ℝ 3 - fig6F16b.adjMatrix ℝ 10 -
      (2 : ℝ) • fig6F16b.adjMatrix ℝ 14 = 0 :=
  fig6F16_row_dependency fig6F16bKerVec_mulVec

/-- `fig6F16a` has real adjacency nullity `1`. -/
theorem fig6F16a_adjNullity : fig6F16a.adjNullity = 1 :=
  adjNullity_eq_one_of_ker_span' fig6F16a fig6F16KerVec_ne_zero fig6F16a_ker_iff

/-- `fig6F16b` has real adjacency nullity `1`. -/
theorem fig6F16b_adjNullity : fig6F16b.adjNullity = 1 :=
  adjNullity_eq_one_of_ker_span' fig6F16b fig6F16KerVec_ne_zero fig6F16b_ker_iff

/-- `fig6F16a` is not a core graph (`fig6F16KerVec 0 = 0`). -/
theorem fig6F16a_not_isCoreGraph : ¬ fig6F16a.IsCoreGraph :=
  not_isCoreGraph_of_ker_span_vanish fig6F16a 0 fig6F16KerVec_zero fig6F16a_ker_iff

/-- `fig6F16b` is not a core graph (`fig6F16KerVec 0 = 0`). -/
theorem fig6F16b_not_isCoreGraph : ¬ fig6F16b.IsCoreGraph :=
  not_isCoreGraph_of_ker_span_vanish fig6F16b 0 fig6F16KerVec_zero fig6F16b_ker_iff

/-- `fig6F16a` is not a nut graph. -/
theorem fig6F16a_not_isNutGraph : ¬ fig6F16a.IsNutGraph :=
  fun h ↦ fig6F16a_not_isCoreGraph h.isCoreGraph

/-- `fig6F16b` is not a nut graph. -/
theorem fig6F16b_not_isNutGraph : ¬ fig6F16b.IsNutGraph :=
  fun h ↦ fig6F16b_not_isCoreGraph h.isCoreGraph

/-- `0` is not a main eigenvalue of `fig6F16a`. -/
theorem fig6F16a_not_isMainEigenvalue_zero : ¬ fig6F16a.IsMainEigenvalue 0 :=
  not_isMainEigenvalue_zero_of_ker_span_sum fig6F16a fig6F16KerVec_sum fig6F16a_ker_iff

/-- `0` is not a main eigenvalue of `fig6F16b`. -/
theorem fig6F16b_not_isMainEigenvalue_zero : ¬ fig6F16b.IsMainEigenvalue 0 :=
  not_isMainEigenvalue_zero_of_ker_span_sum fig6F16b fig6F16KerVec_sum fig6F16b_ker_iff

/-- `fig6F16a` does not lie in `𝒞` (`SatisfiesCounterexampleConds`). -/
theorem fig6F16a_not_satisfiesCounterexampleConds : ¬ SatisfiesCounterexampleConds fig6F16a :=
  not_satisfiesCounterexampleConds_of_not_isCoreGraph fig6F16a fig6F16a_not_isCoreGraph

/-- `fig6F16b` does not lie in `𝒞` (`SatisfiesCounterexampleConds`). -/
theorem fig6F16b_not_satisfiesCounterexampleConds : ¬ SatisfiesCounterexampleConds fig6F16b :=
  not_satisfiesCounterexampleConds_of_not_isCoreGraph fig6F16b fig6F16b_not_isCoreGraph

/-- `fig6F16a` satisfies ACK via `{0}` (`1 ∉ deg`, `fig6F16KerVec 0 = 0`). -/
theorem fig6F16a_hasAckRowSpaceVec : fig6F16a.HasAckRowSpaceVec :=
  hasAck_singleton_zero_of_ker_span fig6F16a fig6F16KerVec_ne_zero fig6F16a_ker_iff
    fig6F16KerVec_zero (fun v ↦ by rw [fig6F16a_degree v]; fin_cases v <;> decide)

/-- `fig6F16b` satisfies ACK via `{0}` (`1 ∉ deg`, `fig6F16KerVec 0 = 0`). -/
theorem fig6F16b_hasAckRowSpaceVec : fig6F16b.HasAckRowSpaceVec :=
  hasAck_singleton_zero_of_ker_span fig6F16b fig6F16KerVec_ne_zero fig6F16b_ker_iff
    fig6F16KerVec_zero (fun v ↦ by rw [fig6F16b_degree v]; fin_cases v <;> decide)

/-! ### 4. Figure 6 (`k = 9`): Graph `fig6F18b` -/

/-- Edge set of the third graph `fig6F18b` in Figure 6 (0-indexed `0..17` for TikZ labels
`1..18`). -/
def fig6F18bEdges : Finset (Sym2 (Fin 18)) :=
  { s(0, 1), s(0, 2), s(0, 3), s(0, 4), s(0, 5), s(0, 6), s(0, 7), s(0, 8), s(0, 9), s(0, 10),
    s(0, 11), s(0, 12), s(0, 13), s(0, 14), s(0, 15), s(0, 16), s(0, 17), s(1, 2), s(2, 3),
    s(3, 4), s(4, 5), s(5, 6), s(6, 7), s(7, 8), s(8, 9), s(9, 10), s(10, 11), s(11, 1),
    s(1, 12), s(3, 13), s(5, 14), s(7, 15), s(9, 16), s(11, 17), s(5, 8), s(3, 5), s(6, 10),
    s(13, 15) }

/-- Definitional expansion of `fig6F18bEdges`. -/
theorem fig6F18bEdges_def :
    fig6F18bEdges = { s(0, 1), s(0, 2), s(0, 3), s(0, 4), s(0, 5), s(0, 6), s(0, 7), s(0, 8),
      s(0, 9), s(0, 10), s(0, 11), s(0, 12), s(0, 13), s(0, 14), s(0, 15), s(0, 16), s(0, 17),
      s(1, 2), s(2, 3), s(3, 4), s(4, 5), s(5, 6), s(6, 7), s(7, 8), s(8, 9), s(9, 10),
      s(10, 11), s(11, 1), s(1, 12), s(3, 13), s(5, 14), s(7, 15), s(9, 16), s(11, 17), s(5, 8),
      s(3, 5), s(6, 10), s(13, 15) } := by rfl

/-- Third `18`-vertex witness graph `fig6F18b` from Figure 6 (`k = 9`). -/
def fig6F18b : SimpleGraph (Fin 18) :=
  SimpleGraph.fromEdgeSet (fig6F18bEdges : Set (Sym2 (Fin 18)))

/-- Definitional expansion of `fig6F18b`. -/
theorem fig6F18b_def :
    fig6F18b = SimpleGraph.fromEdgeSet (fig6F18bEdges : Set (Sym2 (Fin 18))) := by rfl

/-- Adjacency characterization for `fig6F18b`. -/
@[simp] theorem fig6F18b_adj (u v : Fin 18) :
    fig6F18b.Adj u v ↔ s(u, v) ∈ fig6F18bEdges ∧ u ≠ v := by
  rw [fig6F18b_def, fromEdgeSet_adj]; rfl

/-- Decidable adjacency instance for `fig6F18b`. -/
instance instDecidableRelFig6F18bAdj : DecidableRel fig6F18b.Adj :=
  fun u v ↦ decidable_of_iff (s(u, v) ∈ fig6F18bEdges ∧ u ≠ v) (fig6F18b_adj u v).symm

private def fig6F18bNbrs : Fin 18 → Finset (Fin 18) :=
  ![{1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17},
    {0, 2, 11, 12}, {0, 1, 3}, {0, 2, 4, 5, 13}, {0, 3, 5}, {0, 3, 4, 6, 8, 14},
    {0, 5, 7, 10}, {0, 6, 8, 15}, {0, 5, 7, 9}, {0, 8, 10, 16}, {0, 6, 9, 11},
    {0, 1, 10, 17}, {0, 1}, {0, 3, 15}, {0, 5}, {0, 7, 13}, {0, 9}, {0, 11}]

private lemma fig6F18b_neighborFinset (v : Fin 18) :
    fig6F18b.neighborFinset v = fig6F18bNbrs v := by revert v; decide

/-- Degree sequence `[17, 4, 3, 5, 3, 6, 4, 4, 4, 4, 4, 4, 2, 3, 2, 3, 2, 2]` of `fig6F18b`. -/
theorem fig6F18b_degree (v : Fin 18) :
    fig6F18b.degree v = ![17, 4, 3, 5, 3, 6, 4, 4, 4, 4, 4, 4, 2, 3, 2, 3, 2, 2] v := by
  rw [← card_neighborFinset_eq_degree, fig6F18b_neighborFinset v]; revert v; decide

/-- Degree multiset `{2,2,2,2,3,3,3,3,4,4,4,4,4,4,4,5,6,17}` of `fig6F18b`. -/
theorem fig6F18b_degreeMultiset :
    Finset.univ.val.map (fun v ↦ fig6F18b.degree v) =
      {2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 5, 6, 17} := by
  rw [Multiset.map_congr rfl fun v _ ↦ fig6F18b_degree v]; decide

/-- Kernel vector `(0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0)ᵀ` of `fig6F18b`,
matching `a³ - a⁵ + a¹⁵ - a¹³ = 0`. -/
def fig6F18bKerVec : Fin 18 → ℝ := ![0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0]

/-- Definitional expansion of `fig6F18bKerVec`. -/
theorem fig6F18bKerVec_def :
    fig6F18bKerVec = ![0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0] := by rfl

/-- `fig6F18bKerVec` is nonzero. -/
theorem fig6F18bKerVec_ne_zero : fig6F18bKerVec ≠ 0 := fun h0 ↦ by
  have h := congrFun h0 2; norm_num [fig6F18bKerVec_def] at h

/-- `fig6F18bKerVec 0 = 0`. -/
theorem fig6F18bKerVec_zero : fig6F18bKerVec 0 = 0 := by norm_num [fig6F18bKerVec_def]

/-- `∑ v, fig6F18bKerVec v = 0`. -/
theorem fig6F18bKerVec_sum : ∑ v : Fin 18, fig6F18bKerVec v = 0 := by
  simp [Fin.sum_univ_succ, fig6F18bKerVec_def]

/-- Characterization of `ker (fig6F18b.adjMatrix ℝ)`. -/
theorem fig6F18b_ker_iff (y : Fin 18 → ℝ) :
    fig6F18b.adjMatrix ℝ *ᵥ y = 0 ↔ ∃ c : ℝ, y = c • fig6F18bKerVec := by
  constructor
  · intro hy
    have row : ∀ k : Fin 18, ∑ w ∈ fig6F18bNbrs k, y w = 0 := fun k ↦ by
      simpa [adjMatrix_mulVec_apply, fig6F18b_neighborFinset k] using congrFun hy k
    have r0 := row 0; have r1 := row 1; have r3 := row 3; have r4 := row 4
    have r5 := row 5; have r6 := row 6; have r7 := row 7; have r8 := row 8
    have r9 := row 9; have r10 := row 10; have r11 := row 11; have r12 := row 12
    have r13 := row 13; have r14 := row 14; have r15 := row 15; have r16 := row 16
    have r17 := row 17
    simp only [fig6F18bNbrs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_singleton, Fin.reduceEq, or_self, not_false_eq_true]
      at r0 r1 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17
    have h1 : y 1 = -y 0 := by linarith only [r12]
    have h5 : y 5 = -y 0 := by linarith only [r14]
    have h9 : y 9 = -y 0 := by linarith only [r16]
    have h11 : y 11 = -y 0 := by linarith only [r17]
    have h3 : y 3 = 0 := by linarith only [r4, h5]
    have h15 : y 15 = -y 0 := by linarith only [r13, h3]
    have h12 : y 12 = -y 2 := by linarith only [r1, h11]
    have h7 : y 7 = y 0 := by linarith only [r8, h5, h9]
    have h13 : y 13 = -2 * y 0 := by linarith only [r15, h7]
    have h10 : y 10 = -y 0 := by linarith only [r6, h5, h7]
    have h6 : y 6 = y 0 := by linarith only [r10, h9, h11]
    have h8 : y 8 = -y 0 := by linarith only [r7, h6, h15]
    have h16 : y 16 = y 0 := by linarith only [r9, h8, h10]
    have h17 : y 17 = y 0 := by linarith only [r11, h1, h10]
    have h4 : y 4 = 2 * y 0 - y 2 := by linarith only [r3, h5, h13]
    have h14 : y 14 = y 2 - 3 * y 0 := by linarith only [r5, h3, h4, h6, h8]
    have h0 : y 0 = 0 := by
      linarith only [r0, h1, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
    refine ⟨y 2, ?_⟩
    ext i; fin_cases i <;> simp [fig6F18bKerVec_def] <;>
      linarith only [h0, h1, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
  · rintro ⟨c, rfl⟩
    ext i; rw [adjMatrix_mulVec_apply, Pi.zero_apply, fig6F18b_neighborFinset i]
    fin_cases i <;> simp [fig6F18bNbrs, fig6F18bKerVec_def]

/-- `fig6F18bKerVec` lies in `ker (fig6F18b.adjMatrix ℝ)`. -/
theorem fig6F18bKerVec_mulVec : fig6F18b.adjMatrix ℝ *ᵥ fig6F18bKerVec = 0 :=
  (fig6F18b_ker_iff fig6F18bKerVec).mpr ⟨1, (one_smul ℝ fig6F18bKerVec).symm⟩

/-- Row dependency `a³ - a⁵ + a¹⁵ - a¹³ = 0` for `fig6F18b` (0-indexed). -/
theorem fig6F18b_row_dependency :
    fig6F18b.adjMatrix ℝ 2 - fig6F18b.adjMatrix ℝ 4 +
      fig6F18b.adjMatrix ℝ 14 - fig6F18b.adjMatrix ℝ 12 = 0 := by
  have h := (sum_smul_adjMatrix_row_eq_mulVec' fig6F18b fig6F18bKerVec).trans fig6F18bKerVec_mulVec
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, fig6F18bKerVec_def,
    Matrix.cons_val_zero, Matrix.cons_val_succ] at h
  rw [← h]; ext j; simp; ring

/-- `fig6F18b` has real adjacency nullity `1`. -/
theorem fig6F18b_adjNullity : fig6F18b.adjNullity = 1 :=
  adjNullity_eq_one_of_ker_span' fig6F18b fig6F18bKerVec_ne_zero fig6F18b_ker_iff

/-- `fig6F18b` is not a core graph (`fig6F18bKerVec 0 = 0`). -/
theorem fig6F18b_not_isCoreGraph : ¬ fig6F18b.IsCoreGraph :=
  not_isCoreGraph_of_ker_span_vanish fig6F18b 0 fig6F18bKerVec_zero fig6F18b_ker_iff

/-- `fig6F18b` is not a nut graph. -/
theorem fig6F18b_not_isNutGraph : ¬ fig6F18b.IsNutGraph :=
  fun h ↦ fig6F18b_not_isCoreGraph h.isCoreGraph

/-- `0` is not a main eigenvalue of `fig6F18b`. -/
theorem fig6F18b_not_isMainEigenvalue_zero : ¬ fig6F18b.IsMainEigenvalue 0 :=
  not_isMainEigenvalue_zero_of_ker_span_sum fig6F18b fig6F18bKerVec_sum fig6F18b_ker_iff

/-- `fig6F18b` does not lie in `𝒞` (`SatisfiesCounterexampleConds`). -/
theorem fig6F18b_not_satisfiesCounterexampleConds : ¬ SatisfiesCounterexampleConds fig6F18b :=
  not_satisfiesCounterexampleConds_of_not_isCoreGraph fig6F18b fig6F18b_not_isCoreGraph

/-- `fig6F18b` satisfies ACK via `{0}` (`1 ∉ deg`, `fig6F18bKerVec 0 = 0`). -/
theorem fig6F18b_hasAckRowSpaceVec : fig6F18b.HasAckRowSpaceVec :=
  hasAck_singleton_zero_of_ker_span fig6F18b fig6F18bKerVec_ne_zero fig6F18b_ker_iff
    fig6F18bKerVec_zero (fun v ↦ by rw [fig6F18b_degree v]; fin_cases v <;> decide)

/-! ### 5. Figure 6 (`k = 9`): Graph `fig6F18c` and Nonsingular (`det = 15`) Erratum -/

/-- Edge set of the fourth graph `fig6F18c` in Figure 6 (0-indexed `0..17` for TikZ labels
`1..18`). -/
def fig6F18cEdges : Finset (Sym2 (Fin 18)) :=
  { s(0, 1), s(0, 2), s(0, 3), s(0, 4), s(0, 5), s(0, 6), s(0, 7), s(0, 8), s(0, 9), s(0, 10),
    s(0, 11), s(0, 12), s(0, 13), s(0, 14), s(0, 15), s(0, 16), s(0, 17), s(1, 2), s(2, 3),
    s(3, 4), s(4, 5), s(5, 6), s(6, 7), s(7, 8), s(8, 9), s(9, 10), s(10, 11), s(11, 1),
    s(1, 12), s(3, 13), s(5, 14), s(7, 15), s(9, 16), s(11, 17), s(5, 8), s(3, 5), s(2, 4),
    s(6, 10), s(12, 14), s(13, 14) }

/-- Definitional expansion of `fig6F18cEdges`. -/
theorem fig6F18cEdges_def :
    fig6F18cEdges = { s(0, 1), s(0, 2), s(0, 3), s(0, 4), s(0, 5), s(0, 6), s(0, 7), s(0, 8),
      s(0, 9), s(0, 10), s(0, 11), s(0, 12), s(0, 13), s(0, 14), s(0, 15), s(0, 16), s(0, 17),
      s(1, 2), s(2, 3), s(3, 4), s(4, 5), s(5, 6), s(6, 7), s(7, 8), s(8, 9), s(9, 10),
      s(10, 11), s(11, 1), s(1, 12), s(3, 13), s(5, 14), s(7, 15), s(9, 16), s(11, 17), s(5, 8),
      s(3, 5), s(2, 4), s(6, 10), s(12, 14), s(13, 14) } := by rfl

/-- Fourth `18`-vertex graph `fig6F18c` from Figure 6 (`k = 9`). -/
def fig6F18c : SimpleGraph (Fin 18) :=
  SimpleGraph.fromEdgeSet (fig6F18cEdges : Set (Sym2 (Fin 18)))

/-- Definitional expansion of `fig6F18c`. -/
theorem fig6F18c_def :
    fig6F18c = SimpleGraph.fromEdgeSet (fig6F18cEdges : Set (Sym2 (Fin 18))) := by rfl

/-- Adjacency characterization for `fig6F18c`. -/
@[simp] theorem fig6F18c_adj (u v : Fin 18) :
    fig6F18c.Adj u v ↔ s(u, v) ∈ fig6F18cEdges ∧ u ≠ v := by
  rw [fig6F18c_def, fromEdgeSet_adj]; rfl

/-- Decidable adjacency instance for `fig6F18c`. -/
instance instDecidableRelFig6F18cAdj : DecidableRel fig6F18c.Adj :=
  fun u v ↦ decidable_of_iff (s(u, v) ∈ fig6F18cEdges ∧ u ≠ v) (fig6F18c_adj u v).symm

private def fig6F18cNbrs : Fin 18 → Finset (Fin 18) :=
  ![{1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17},
    {0, 2, 11, 12}, {0, 1, 3, 4}, {0, 2, 4, 5, 13}, {0, 2, 3, 5}, {0, 3, 4, 6, 8, 14},
    {0, 5, 7, 10}, {0, 6, 8, 15}, {0, 5, 7, 9}, {0, 8, 10, 16}, {0, 6, 9, 11},
    {0, 1, 10, 17}, {0, 1, 14}, {0, 3, 14}, {0, 5, 12, 13}, {0, 7}, {0, 9}, {0, 11}]

private lemma fig6F18c_neighborFinset (v : Fin 18) :
    fig6F18c.neighborFinset v = fig6F18cNbrs v := by revert v; decide

/-- Degree sequence `[17, 4, 4, 5, 4, 6, 4, 4, 4, 4, 4, 4, 3, 3, 4, 2, 2, 2]` of `fig6F18c`. -/
theorem fig6F18c_degree (v : Fin 18) :
    fig6F18c.degree v = ![17, 4, 4, 5, 4, 6, 4, 4, 4, 4, 4, 4, 3, 3, 4, 2, 2, 2] v := by
  rw [← card_neighborFinset_eq_degree, fig6F18c_neighborFinset v]; revert v; decide

/-- Degree multiset `{2,2,2,3,3,4,4,4,4,4,4,4,4,4,4,5,6,17}` of `fig6F18c`. -/
theorem fig6F18c_degreeMultiset :
    Finset.univ.val.map (fun v ↦ fig6F18c.degree v) =
      {2, 2, 2, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 6, 17} := by
  rw [Multiset.map_congr rfl fun v _ ↦ fig6F18c_degree v]; decide

private def mat18OfList (rows : List (List ℤ)) : Matrix (Fin 18) (Fin 18) ℤ :=
  Matrix.of fun i j ↦ (rows.getD i.1 []).getD j.1 0

private def fig6F18cAdjInt : Matrix (Fin 18) (Fin 18) ℤ := mat18OfList
  [[0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
   [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0],
   [1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
   [1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0],
   [1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
   [1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0],
   [1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
   [1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0],
   [1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0],
   [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1],
   [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
   [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
   [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0],
   [1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
   [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]]

private lemma fig6F18c_adjMatrix_eq : fig6F18c.adjMatrix ℝ = fig6F18cAdjInt.map Int.cast := by
  have h18_nbr : ∀ a b : Fin 18, b ∈ fig6F18cNbrs a ↔ fig6F18cAdjInt a b = 1 :=
    @of_decide_eq_true _
      (@Nat.decidableForallFin 18 _ fun _ ↦ @Nat.decidableForallFin 18 _ fun _ ↦ inferInstance)
      rfl
  have h18 : ∀ a b : Fin 18, fig6F18c.Adj a b ↔ fig6F18cAdjInt a b = 1 := fun a b ↦ by
    rw [← mem_neighborFinset, fig6F18c_neighborFinset a]; exact h18_nbr a b
  have h01 : ∀ a b : Fin 18, fig6F18cAdjInt a b = 0 ∨ fig6F18cAdjInt a b = 1 :=
    @of_decide_eq_true _
      (@Nat.decidableForallFin 18 _ fun _ ↦ @Nat.decidableForallFin 18 _ fun _ ↦ inferInstance)
      rfl
  ext i j
  rw [adjMatrix_apply, Matrix.map_apply]
  split_ifs with hadj
  · rw [(h18 i j).mp hadj, Int.cast_one]
  · rw [(h01 i j).resolve_right (fun h1 ↦ hadj ((h18 i j).mpr h1)), Int.cast_zero]

private def fig6F18cPerm : Equiv.Perm (Fin 18) where
  toFun := ![15, 0, 1, 13, 5, 6, 7, 16, 9, 8, 17, 4, 10, 3, 11, 12, 2, 14]
  invFun := ![1, 2, 16, 13, 11, 4, 5, 6, 9, 8, 12, 14, 15, 3, 17, 0, 7, 10]
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

private def fig6F18cLInt : Matrix (Fin 18) (Fin 18) ℤ := mat18OfList
  [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [-1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [-1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [-1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [-1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, -1, 0, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0],
   [1, 0, -1, -1, 0, 0, 0, 1, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0],
   [2, 0, -2, -2, 0, -1, -1, 0, 1, -1, 1, 2, 1, 0, 0, 0, 0, 0],
   [0, 0, 0, 2, -1, -1, 0, -2, 1, 1, -1, -1, 1, 1, 0, 0, 0, 0],
   [0, -1, 1, 2, 0, -3, -2, -6, 3, 4, -3, -1, 3, 1, 1, 0, 0, 0],
   [0, 2, -2, -4, 0, 7, 3, 12, -5, -9, 5, 2, -5, -2, -4, 2, 0, 0],
   [0, 0, 0, 0, -1, 1, 0, 0, 1, -1, -1, 0, 1, 0, -2, 1, 1, 0],
   [2, 1, -2, -5, 1, 4, -1, 7, -1, -7, 2, 3, -1, -2, -4, 3, 0, 1]]

private def fig6F18cUInt : Matrix (Fin 18) (Fin 18) ℤ := mat18OfList
  [[1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
   [0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0],
   [0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
   [0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0, 1, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, -1, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, -2, -1, 1, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -3, 2, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, -3, -2],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -2],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3]]

/-- **Verified erratum (`fig6F18c` is nonsingular)**: `(fig6F18c.adjMatrix ℝ).det = 15`. -/
theorem fig6F18c_det_adjMatrix : (fig6F18c.adjMatrix ℝ).det = 15 := by
  have hLtri_raw : ∀ i j : Fin 18, i < j → fig6F18cLInt i j = 0 :=
    @of_decide_eq_true _
      (@Nat.decidableForallFin 18 _ fun _ ↦ @Nat.decidableForallFin 18 _ fun _ ↦ inferInstance)
      rfl
  have hLtri : fig6F18cLInt.BlockTriangular OrderDual.toDual := fun i j hij ↦ hLtri_raw i j hij
  have hdetL : fig6F18cLInt.det = 2 := by
    rw [Matrix.det_of_isLowerTriangular _ hLtri, Fin.prod_univ_succ]; decide
  have hUtri_raw : ∀ i j : Fin 18, j < i → fig6F18cUInt i j = 0 :=
    @of_decide_eq_true _
      (@Nat.decidableForallFin 18 _ fun _ ↦ @Nat.decidableForallFin 18 _ fun _ ↦ inferInstance)
      rfl
  have hUtri : fig6F18cUInt.BlockTriangular id := fun i j hij ↦ hUtri_raw i j hij
  have hdetU : fig6F18cUInt.det = -30 := by
    rw [Matrix.det_of_isUpperTriangular hUtri, Fin.prod_univ_succ]; decide
  have hmul_raw : ∀ i j : Fin 18,
      (∑ k : Fin 18, fig6F18cLInt i k * fig6F18cAdjInt (fig6F18cPerm k) j) =
        fig6F18cUInt i j :=
    @of_decide_eq_true _
      (@Nat.decidableForallFin 18 _ fun _ ↦ @Nat.decidableForallFin 18 _ fun _ ↦ inferInstance)
      rfl
  have hmul : fig6F18cLInt * fig6F18cAdjInt.submatrix fig6F18cPerm id = fig6F18cUInt := by
    ext i j; exact hmul_raw i j
  have hdet_sub : (fig6F18cAdjInt.submatrix fig6F18cPerm id).det = -15 := by
    have hs := congrArg Matrix.det hmul
    rw [Matrix.det_mul, hdetL, hdetU] at hs; linarith
  have hdet_int : fig6F18cAdjInt.det = 15 := by
    have hp := Matrix.det_permute fig6F18cPerm fig6F18cAdjInt
    rw [(by decide : Equiv.Perm.sign fig6F18cPerm = -1)] at hp
    norm_num at hp
    linarith [hp, hdet_sub]
  rw [fig6F18c_adjMatrix_eq]
  change ((Int.castRingHom ℝ).mapMatrix fig6F18cAdjInt).det = 15
  rw [← RingHom.map_det, hdet_int]; norm_num

/-- `fig6F18c.adjMatrix ℝ` is invertible (`IsUnit det`). -/
theorem isUnit_det_fig6F18c : IsUnit (fig6F18c.adjMatrix ℝ).det := by
  rw [fig6F18c_det_adjMatrix]; exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- **Verified erratum (`fig6F18c` has nullity `0`)**: `fig6F18c.adjNullity = 0`. -/
theorem fig6F18c_adjNullity : fig6F18c.adjNullity = 0 := by
  by_contra hne
  exact (adjNullity_pos_iff fig6F18c).mp (Nat.pos_of_ne_zero hne) isUnit_det_fig6F18c

/-- `fig6F18c` is not a core graph (since `adjNullity = 0`). -/
theorem fig6F18c_not_isCoreGraph : ¬ fig6F18c.IsCoreGraph := by
  intro hcore; have := hcore.adjNullity_pos; rw [fig6F18c_adjNullity] at this; omega

/-- `fig6F18c` is not a nut graph. -/
theorem fig6F18c_not_isNutGraph : ¬ fig6F18c.IsNutGraph := by
  intro hnut
  have hnull := ((isNutGraph_iff fig6F18c).mp hnut).2.1
  rw [fig6F18c_adjNullity] at hnull; omega

/-- `0` is not a main eigenvalue of `fig6F18c` (since `fig6F18c.adjMatrix ℝ` is invertible). -/
theorem fig6F18c_not_isMainEigenvalue_zero : ¬ fig6F18c.IsMainEigenvalue 0 := by
  rw [isMainEigenvalue_zero_iff]
  rintro ⟨x, hx_ker, hx_sum⟩
  have hnull0 := fig6F18c_adjNullity
  rw [adjNullity_eq_finrank_ker, Submodule.finrank_eq_zero] at hnull0
  have hx_mem : x ∈ LinearMap.ker (fig6F18c.adjMatrix ℝ).mulVecLin := hx_ker
  rw [hnull0, Submodule.mem_bot] at hx_mem
  subst hx_mem; simp at hx_sum

/-- `fig6F18c` does not lie in `𝒞` (`SatisfiesCounterexampleConds`). -/
theorem fig6F18c_not_satisfiesCounterexampleConds : ¬ SatisfiesCounterexampleConds fig6F18c :=
  not_satisfiesCounterexampleConds_of_not_isCoreGraph fig6F18c fig6F18c_not_isCoreGraph

/-- `fig6F18c` satisfies ACK trivially by nonsingularity (`HasAckRowSpaceVec`). -/
theorem fig6F18c_hasAckRowSpaceVec : fig6F18c.HasAckRowSpaceVec :=
  hasAckRowSpaceVec_of_isUnit_det fig6F18c isUnit_det_fig6F18c

/-- Vector corresponding to the Figure 6 caption's claimed dependence
`a⁴ - a⁵ + a⁶ - a⁸ + a⁹ - 2a³ + a¹² - a¹⁴ - a¹⁵ - a¹⁶ + 2a¹⁸ = 0` for `fig6F18c`. -/
def fig6F18cClaimedVec : Fin 18 → ℝ :=
  ![0, 0, -2, 1, -1, 1, 0, -1, 1, 0, 0, 1, 0, -1, -1, -1, 0, 2]

/-- Definitional expansion of `fig6F18cClaimedVec`. -/
theorem fig6F18cClaimedVec_def :
    fig6F18cClaimedVec =
      ![0, 0, -2, 1, -1, 1, 0, -1, 1, 0, 0, 1, 0, -1, -1, -1, 0, 2] := by rfl

/-- **Verified erratum (`fig6F18c` claimed relation is false)**: at coordinate `0`,
`(fig6F18c.adjMatrix ℝ *ᵥ fig6F18cClaimedVec) 0 = -1 ≠ 0`, so `fig6F18cClaimedVec` is not in the
kernel and the corresponding row combination is nonzero. -/
theorem fig6F18c_claimedVec_mulVec_ne_zero :
    fig6F18c.adjMatrix ℝ *ᵥ fig6F18cClaimedVec ≠ 0 := by
  intro h0
  have hz := congrFun h0 0
  rw [adjMatrix_mulVec_apply, Pi.zero_apply, fig6F18c_neighborFinset 0] at hz
  simp only [fig6F18cNbrs, Matrix.cons_val_zero, Finset.sum_insert, Finset.mem_insert,
    Finset.mem_singleton, Finset.sum_singleton, Fin.reduceEq, or_self, not_false_eq_true,
    fig6F18cClaimedVec_def] at hz
  norm_num at hz

/-- Equivalent row-combination refutation of the Figure 6 caption equation for `fig6F18c`. -/
theorem fig6F18c_claimed_row_comb_ne_zero :
    fig6F18c.adjMatrix ℝ 3 - fig6F18c.adjMatrix ℝ 4 + fig6F18c.adjMatrix ℝ 5 -
      fig6F18c.adjMatrix ℝ 7 + fig6F18c.adjMatrix ℝ 8 - (2 : ℝ) • fig6F18c.adjMatrix ℝ 2 +
      fig6F18c.adjMatrix ℝ 11 - fig6F18c.adjMatrix ℝ 13 - fig6F18c.adjMatrix ℝ 14 -
      fig6F18c.adjMatrix ℝ 15 + (2 : ℝ) • fig6F18c.adjMatrix ℝ 17 ≠ 0 := by
  intro h0
  apply fig6F18c_claimedVec_mulVec_ne_zero
  rw [← sum_smul_adjMatrix_row_eq_mulVec' fig6F18c fig6F18cClaimedVec]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, fig6F18cClaimedVec_def,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  rw [← h0]; ext j; simp; ring

/-! ### 6. Remark 4.3: Diameter `2`, Dominating Vertex, and Common Neighbors -/

/-- **Remark 4.3 (`E₈`)**: `evenGraph8` has diameter `2`. -/
theorem evenGraph8_diam_eq_two : evenGraph8.diam = 2 := isEvenOrderDesign_evenGraph8.diam_eq_two

/-- **Remark 4.3 (`E₁₀`)**: `evenGraph10` has diameter `2`. -/
theorem evenGraph10_diam_eq_two : evenGraph10.diam = 2 := isEvenOrderDesign_evenGraph10.diam_eq_two

/-- **Remark 4.3 (`E₁₂`)**: `evenGraph12` has diameter `2`. -/
theorem evenGraph12_diam_eq_two : evenGraph12.diam = 2 := isEvenOrderDesign_evenGraph12.diam_eq_two

/-- **Remark 4.3 (`E₈`)**: vertex `0` is universal (dominating) in `evenGraph8`. -/
theorem evenGraph8_isUniversal_zero : evenGraph8.IsUniversal 0 := by
  intro v hv; simp only [evenGraph8_adj, evenGraph8Edges_def]
  fin_cases v <;> first | exact absurd rfl hv | decide

/-- **Remark 4.3 (`E₁₀`)**: vertex `0` is universal (dominating) in `evenGraph10`. -/
theorem evenGraph10_isUniversal_zero : evenGraph10.IsUniversal 0 := by
  intro v hv; simp only [evenGraph10_adj, evenGraph10Edges_def]
  fin_cases v <;> first | exact absurd rfl hv | decide

/-- **Remark 4.3 (`E₁₂`)**: vertex `0` is universal (dominating) in `evenGraph12`. -/
theorem evenGraph12_isUniversal_zero : evenGraph12.IsUniversal 0 := by
  intro v hv; simp only [evenGraph12_adj, evenGraph12Edges_def]
  fin_cases v <;> first | exact absurd rfl hv | decide

/-- **Remark 4.3 (`E₈`)**: every pair of adjacent vertices in `evenGraph8` has a common
neighbor. -/
theorem evenGraph8_adj_common_neighbor (u v : Fin 8) (huv : evenGraph8.Adj u v) :
    ∃ w : Fin 8, evenGraph8.Adj u w ∧ evenGraph8.Adj v w :=
  isEvenOrderDesign_evenGraph8.forall_triangle.2 u v huv

/-- **Remark 4.3 (`E₁₀`)**: every pair of adjacent vertices in `evenGraph10` has a common
neighbor. -/
theorem evenGraph10_adj_common_neighbor (u v : Fin 10) (huv : evenGraph10.Adj u v) :
    ∃ w : Fin 10, evenGraph10.Adj u w ∧ evenGraph10.Adj v w :=
  isEvenOrderDesign_evenGraph10.forall_triangle.2 u v huv

/-- **Remark 4.3 (`E₁₂`)**: every pair of adjacent vertices in `evenGraph12` has a common
neighbor. -/
theorem evenGraph12_adj_common_neighbor (u v : Fin 12) (huv : evenGraph12.Adj u v) :
    ∃ w : Fin 12, evenGraph12.Adj u w ∧ evenGraph12.Adj v w :=
  isEvenOrderDesign_evenGraph12.forall_triangle.2 u v huv

/-- **Remark 4.3**: `evenGraph8`, `evenGraph10`, and `evenGraph12` each have diameter `2`, a
dominating vertex (`0`), a common neighbor for every adjacent pair, and satisfy ACK. -/
theorem evenGraphs_remark43 :
    (evenGraph8.diam = 2 ∧ evenGraph8.IsUniversal 0 ∧
      (∀ u v : Fin 8, evenGraph8.Adj u v → ∃ w, evenGraph8.Adj u w ∧ evenGraph8.Adj v w) ∧
      evenGraph8.HasAckRowSpaceVec) ∧
    (evenGraph10.diam = 2 ∧ evenGraph10.IsUniversal 0 ∧
      (∀ u v : Fin 10, evenGraph10.Adj u v → ∃ w, evenGraph10.Adj u w ∧ evenGraph10.Adj v w) ∧
      evenGraph10.HasAckRowSpaceVec) ∧
    (evenGraph12.diam = 2 ∧ evenGraph12.IsUniversal 0 ∧
      (∀ u v : Fin 12, evenGraph12.Adj u v → ∃ w, evenGraph12.Adj u w ∧ evenGraph12.Adj v w) ∧
      evenGraph12.HasAckRowSpaceVec) :=
  ⟨⟨evenGraph8_diam_eq_two, evenGraph8_isUniversal_zero, evenGraph8_adj_common_neighbor,
      evenGraph8_hasAckRowSpaceVec⟩,
   ⟨evenGraph10_diam_eq_two, evenGraph10_isUniversal_zero, evenGraph10_adj_common_neighbor,
      evenGraph10_hasAckRowSpaceVec⟩,
   ⟨evenGraph12_diam_eq_two, evenGraph12_isUniversal_zero, evenGraph12_adj_common_neighbor,
      evenGraph12_hasAckRowSpaceVec⟩⟩

end Papers.arxiv_2601_02746
