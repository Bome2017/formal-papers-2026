module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boon Suan Ho, "The Ferrers bound for
   spanning trees in bipartite graphs", arXiv:2603.17997v1, https://arxiv.org/abs/2603.17997v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatrixTree.ConeGraph
public import PaperLib.Combinatorics.SimpleGraph.ChainGraph
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Trace

/-!
# Ferrers Graphs, Graph Invariants, Neighborhood Projections, and Overlap Defect

Foundational definitions and structural lemmas for Ehrenborg's Ferrers bound on spanning trees in
connected bipartite graphs (`arXiv:2603.17997v1`), covering:

1. **Graph invariants and connected bipartite helpers**: spanning-tree count `spanningTreeCount`,
   degree product `degProd`, Ferrers invariant `ferrersInvariant`, left neighborhoods `nbhdLeft`,
   positivity of degrees in nontrivial connected graphs (`degree_pos_of_connected`,
   `degProd_pos_of_connected`), and the bipartite edge-counting identity
   `sum_degree_eq_sum_card_inter`.
2. **Ferrers graphs**: the combinatorial characterization `IsFerrers`, nonemptiness and connectivity
   (`nonempty_of_isFerrers`, `connected_of_isFerrers`), neighborhood-finset and linear-inclusion
   equivalences (`isFerrers_iff_neighborFinset`, `isFerrers_iff_neighbor_linear`), equivalence with
   `SimpleGraph.IsNestedBipartition` (`isFerrers_iff_isNestedBipartition`), and part-swap
   symmetry (`isFerrers_comm`).
3. **Neighborhood projections and overlap defect**: indicator projections `projDiff` ($P_T$) and
   augmented projections `projQ` ($Q_T$) on `EuclideanSpace ℝ X`, matrix-projection
   identifications via `Submodule.starProjectionMatrix` (`projDiff_eq_starProjectionMatrix`,
   `projQ_eq_starProjectionMatrix`), rank and trace identities (`trace_projQ`, `rank_projQ`), and
   the trace-overlap identity with `overlapDefect` (`trace_projQ_mul_projQ`,
   `card_inter_le_trace_projQ_mul_projQ`, `trace_projQ_mul_projQ_eq_iff`).

## Main declarations

* `spanningTreeCount`, `spanningTreeCount_def`, `degProd`, `degProd_def`,
  `degProd_eq_prod_degree`, `degProd_pos_of_connected`, `ferrersInvariant`,
  `ferrersInvariant_def`
* `nontrivial_of_isBipartiteWith_nonempty`, `degree_pos_of_connected`, `nbhdLeft`, `mem_nbhdLeft`,
  `card_nbhdLeft_eq_degree`, `nbhdLeft_nonempty_of_connected`, `sum_degree_eq_sum_card_inter`
* `IsFerrers`, `isFerrers_def`, `nonempty_of_isFerrers`, `connected_of_isFerrers`,
  `isFerrers_iff_neighborFinset`, `isFerrers_iff_neighbor_linear`,
  `isFerrers_iff_isNestedBipartition`, `isFerrers_comm`
* `onesVec`, `onesVec_apply`, `indicatorVec`, `indicatorVec_apply`, `diagIndicator`,
  `diagIndicator_def`, `diagIndicator_apply_same`, `diagIndicator_apply_ne`,
  `allOnesSubmatrix`, `allOnesSubmatrix_def`, `allOnesSubmatrix_apply`, `allOnesMatrix`,
  `allOnesMatrix_def`, `allOnesMatrix_apply`, `allOnesMatrix_mul_allOnesMatrix`,
  `allOnesMatrix_mulVec`, `trace_allOnesMatrix`
* `projDiff`, `projDiff_def`, `projDiff_apply`, `projDiff_mulVec`, `isSymm_projDiff`,
  `projDiff_mul_projDiff`, `posSemidef_projDiff`, `projDiff_mulVec_ones`,
  `projDiff_mul_allOnesMatrix`, `allOnesMatrix_mul_projDiff`, `trace_projDiff`
* `zeroSumSubspace`, `mem_zeroSumSubspace_iff`, `projDiff_mulVec_mem_zeroSumSubspace`,
  `projDiff_mulVec_eq_self_of_mem`, `projDiff_eq_starProjectionMatrix`,
  `orthogonal_zeroSumSubspace_span_ones`, `disjoint_zeroSumSubspace_span_ones`
* `projQ`, `projQ_def`, `projQ_apply`, `isSymm_projQ`, `projQ_mul_projQ`,
  `projQ_eq_starProjectionMatrix`, `trace_projQ`, `rank_projQ`
* `overlapDefect`, `overlapDefect_def`, `overlapDefect_symm`, `overlapDefect_nonneg`,
  `overlapDefect_eq_zero_iff`, `trace_projQ_mul_projQ`, `card_inter_le_trace_projQ_mul_projQ`,
  `trace_projQ_mul_projQ_eq_iff`

## Source correspondence

`ferrers.tex`:
* Section 1: `spanningTreeCount`, `degProd`, `ferrersInvariant`, `IsFerrers`, and
  characterizations of Ferrers graphs.
* Section 2: `projDiff` ($P_T$) and `zeroSumSubspace` ($H_T$).
* Section 3: `projQ` ($Q_T$), Lemma 10 (`projQ_eq_starProjectionMatrix`,
  `rank_projQ`), `overlapDefect` ($\varepsilon$), Equation (6) and Lemma 13
  (`trace_projQ_mul_projQ`, `card_inter_le_trace_projQ_mul_projQ`,
  `trace_projQ_mul_projQ_eq_iff`).
-/

@[expose] public section

open scoped Matrix

namespace Submodule

/-- Matrix of the orthogonal projection onto `W` in `EuclideanSpace 𝕜 ι`. -/
noncomputable def starProjectionMatrix {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (W : Submodule 𝕜 (EuclideanSpace 𝕜 ι)) : Matrix ι ι 𝕜 :=
  Matrix.toEuclideanLin.symm W.starProjection.toLinearMap

theorem toEuclideanLin_starProjectionMatrix {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    [DecidableEq ι] (W : Submodule 𝕜 (EuclideanSpace 𝕜 ι)) :
    Matrix.toEuclideanLin W.starProjectionMatrix = W.starProjection.toLinearMap :=
  Matrix.toEuclideanLin.apply_symm_apply _

theorem starProjectionMatrix_mulVec {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (W : Submodule 𝕜 (EuclideanSpace 𝕜 ι)) (v : ι → 𝕜) :
    W.starProjectionMatrix *ᵥ v = (W.starProjection (WithLp.toLp 2 v)).ofLp := by
  have h := LinearMap.congr_fun (toEuclideanLin_starProjectionMatrix W) (WithLp.toLp 2 v)
  simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp h

end Submodule

namespace Papers.arxiv_2603_17997

open scoped BigOperators InnerProductSpace Matrix

/-! ### Graph invariants and connected bipartite helpers -/

section GraphInvariants

/-- Number of spanning trees of a finite simple graph `G`. -/
noncomputable def spanningTreeCount {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  Fintype.card G.SpanningTree

/-- Definitional formula for `spanningTreeCount`. -/
theorem spanningTreeCount_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    spanningTreeCount G = Fintype.card G.SpanningTree := rfl

/-- Product of vertex degrees of a finite simple graph `G`. -/
noncomputable def degProd {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact ∏ v : V, G.degree v

/-- Definitional formula for `degProd`. -/
theorem degProd_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    degProd G = (by classical exact ∏ v : V, G.degree v) := rfl

/-- `degProd G` equals the product of `G.degree v` for any neighbor-set finiteness instances. -/
theorem degProd_eq_prod_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [∀ v, Fintype ↑(G.neighborSet v)] :
    degProd G = ∏ v : V, G.degree v := by
  classical
  rw [degProd_def]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  simp_rw [← SimpleGraph.ncard_neighborSet]

/-- The Ferrers invariant `(∏ v, deg(v)) / (|X| * |Y|)` of a bipartite graph with parts `X`, `Y`. -/
noncomputable def ferrersInvariant {V : Type*} [Fintype V] (G : SimpleGraph V)
    (X Y : Finset V) : ℝ :=
  (degProd G : ℝ) / ((X.card * Y.card : ℕ) : ℝ)

/-- Definitional formula for `ferrersInvariant`. -/
theorem ferrersInvariant_def {V : Type*} [Fintype V] (G : SimpleGraph V) (X Y : Finset V) :
    ferrersInvariant G X Y = (degProd G : ℝ) / ((X.card * Y.card : ℕ) : ℝ) := rfl

/-- A bipartite graph with nonempty parts `X` and `Y` has a nontrivial vertex type. -/
theorem nontrivial_of_isBipartiteWith_nonempty {V : Type*} {G : SimpleGraph V} {X Y : Finset V}
    (hbip : G.IsBipartiteWith X Y) (hX : X.Nonempty) (hY : Y.Nonempty) : Nontrivial V := by
  obtain ⟨x, hx⟩ := hX
  obtain ⟨y, hy⟩ := hY
  exact ⟨⟨x, y, fun h ↦ Set.disjoint_left.mp hbip.disjoint hx (h ▸ hy)⟩⟩

/-- Every vertex in a nontrivial connected simple graph has positive degree. -/
theorem degree_pos_of_connected {V : Type*} {G : SimpleGraph V}
    [∀ v, Fintype ↑(G.neighborSet v)] (hconn : G.Connected) (hnt : Nontrivial V) :
    ∀ v : V, 0 < G.degree v := by
  intro v
  obtain ⟨w, hvw⟩ := exists_ne v
  exact (hconn v w).degree_pos_left hvw.symm

/-- The degree product of a nontrivial finite connected simple graph is positive. -/
theorem degProd_pos_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hnt : Nontrivial V) : 0 < degProd G := by
  classical
  rw [degProd_eq_prod_degree]
  exact Finset.prod_pos fun v _ ↦ degree_pos_of_connected hconn hnt v

/-- Neighbors of `y` lying in `X`, viewed as a `Finset X`. -/
def nbhdLeft {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) (y : V) : Finset X :=
  Finset.univ.filter fun x : X ↦ G.Adj x.1 y

/-- Membership criterion for `nbhdLeft`. -/
@[simp, grind =]
theorem mem_nbhdLeft {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {X : Finset V} {y : V} {x : X} :
    x ∈ nbhdLeft G X y ↔ G.Adj x.1 y := by
  simp [nbhdLeft]

/-- For `y ∈ Y` in a bipartition `(X, Y)`, `(nbhdLeft G X y).card` equals `G.degree y`. -/
theorem card_nbhdLeft_eq_degree {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Finset V} (hbip : G.IsBipartiteWith X Y) {y : V} (hy : y ∈ Y)
    [Fintype ↑(G.neighborSet y)] :
    (nbhdLeft G X y).card = G.degree y := by
  rw [← G.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun x _ ↦ x.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
  · intro x hx
    rw [mem_nbhdLeft] at hx
    exact (G.mem_neighborFinset y x.1).mpr hx.symm
  · intro v hv
    rw [G.mem_neighborFinset] at hv
    exact ⟨⟨v, hbip.mem_of_mem_adj' hy hv.symm⟩, mem_nbhdLeft.mpr hv.symm, rfl⟩

/-- If `G` is connected and bipartite with `X` nonempty, then `nbhdLeft G X y` is nonempty for
every `y ∈ Y`. -/
theorem nbhdLeft_nonempty_of_connected {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] {X Y : Finset V} (hbip : G.IsBipartiteWith X Y) (hconn : G.Connected)
    (hX : X.Nonempty) {y : V} (hy : y ∈ Y) :
    (nbhdLeft G X y).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hX
  have hyx₀ : y ≠ x₀ := fun h ↦ Set.disjoint_left.mp hbip.disjoint hx₀ (h ▸ hy)
  obtain ⟨p⟩ := hconn y x₀
  cases p with
  | nil => exact absurd rfl hyx₀
  | @cons _ v _ hadj _ =>
    exact ⟨⟨v, hbip.mem_of_mem_adj' hy hadj.symm⟩, mem_nbhdLeft.mpr hadj.symm⟩

/-- Double counting across the bipartition `(X, Y)`: the sum of degrees of vertices in `I ⊆ X`
equals the sum over `y ∈ Y` of `|I ∩ nbhdLeft G X y|`. -/
theorem sum_degree_eq_sum_card_inter {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [∀ v, Fintype ↑(G.neighborSet v)]
    {X Y : Finset V} (hbip : G.IsBipartiteWith X Y) (I : Finset X) :
    ∑ x ∈ I, G.degree x.1 = ∑ y : Y, (I ∩ nbhdLeft G X y.1).card := by
  have hdeg (x : X) :
      G.degree x.1 = (Finset.univ.filter fun y : Y ↦ x ∈ nbhdLeft G X y.1).card := by
    rw [← G.card_neighborFinset_eq_degree, G.isBipartiteWith_neighborFinset hbip x.2]
    refine Finset.card_bij (fun w hw ↦ ⟨w, (Finset.mem_filter.mp hw).1⟩) ?_
      (fun _ _ _ _ h ↦ congrArg Subtype.val h) ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_nbhdLeft]
      exact (Finset.mem_filter.mp hw).2
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_nbhdLeft] at hy
      exact ⟨y.1, Finset.mem_filter.mpr ⟨y.2, hy⟩, Subtype.ext rfl⟩
  calc
    ∑ x ∈ I, G.degree x.1
        = ∑ x ∈ I, ∑ y : Y, (if x ∈ nbhdLeft G X y.1 then 1 else 0) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [hdeg x, Finset.card_filter]
    _ = ∑ y : Y, ∑ x ∈ I, (if x ∈ nbhdLeft G X y.1 then 1 else 0) := Finset.sum_comm
    _ = ∑ y : Y, (I ∩ nbhdLeft G X y.1).card := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter]

end GraphInvariants

/-! ### Ferrers graphs and characterizations -/

section Ferrers

/-- A bipartite graph `G` with partition `(X, Y)` is a **Ferrers graph** if `X` and `Y` can be
ordered as `x₁, ..., xₘ` and `y₁, ..., yₙ` with `m = t₁ ≥ t₂ ≥ ... ≥ tₙ ≥ 1` such that
`xᵢ` is adjacent to `yⱼ` iff `i < tⱼ`. -/
def IsFerrers {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (X Y : Finset V) :
    Prop :=
  G.IsBipartiteWith X Y ∧ X ∪ Y = Finset.univ ∧
    ∃ (eX : Fin X.card ≃ X) (eY : Fin Y.card ≃ Y) (t : Fin Y.card → ℕ),
      (∀ j : Fin Y.card, 1 ≤ t j ∧ t j ≤ X.card) ∧ Antitone t ∧
      (∃ hY : 0 < Y.card, t ⟨0, hY⟩ = X.card) ∧
      ∀ j : Fin Y.card, ∀ i : Fin X.card, G.Adj (eX i).1 (eY j).1 ↔ i.val < t j

/-- Definitional formula for `IsFerrers`. -/
theorem isFerrers_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (X Y : Finset V) :
    IsFerrers G X Y =
      (G.IsBipartiteWith X Y ∧ X ∪ Y = Finset.univ ∧
        ∃ (eX : Fin X.card ≃ X) (eY : Fin Y.card ≃ Y) (t : Fin Y.card → ℕ),
          (∀ j : Fin Y.card, 1 ≤ t j ∧ t j ≤ X.card) ∧ Antitone t ∧
          (∃ hY : 0 < Y.card, t ⟨0, hY⟩ = X.card) ∧
          ∀ j : Fin Y.card, ∀ i : Fin X.card, G.Adj (eX i).1 (eY j).1 ↔ i.val < t j) := rfl

/-- Both parts `X` and `Y` of a Ferrers graph are nonempty. -/
theorem nonempty_of_isFerrers {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {X Y : Finset V} (h : IsFerrers G X Y) : X.Nonempty ∧ Y.Nonempty := by
  rcases h with ⟨_, _, _, _, t, ht_bounds, _, ⟨hY, _⟩, _⟩
  have h1 := (ht_bounds ⟨0, hY⟩).1
  have h2 := (ht_bounds ⟨0, hY⟩).2
  exact ⟨Finset.card_pos.mp (by omega), Finset.card_pos.mp hY⟩

/-- Every Ferrers graph is connected. -/
theorem connected_of_isFerrers {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {X Y : Finset V} (h : IsFerrers G X Y) : G.Connected := by
  obtain ⟨hX, _⟩ := nonempty_of_isFerrers h
  have hXpos : 0 < X.card := Finset.card_pos.mpr hX
  rcases h with ⟨_, huniv, eX, eY, t, ht_bounds, _, ⟨hY, ht0⟩, hadj⟩
  let x₀ : V := (eX ⟨0, hXpos⟩).1
  let y₀ : V := (eY ⟨0, hY⟩).1
  have : Nonempty V := ⟨y₀⟩
  have hx₀y₀ : G.Adj x₀ y₀ := (hadj ⟨0, hY⟩ ⟨0, hXpos⟩).mpr <| by
    change 0 < t ⟨0, hY⟩
    exact Nat.lt_of_lt_of_le Nat.zero_lt_one (ht_bounds ⟨0, hY⟩).1
  have hreach (v : V) : G.Reachable v y₀ := by
    have hv : v ∈ X ∪ Y := huniv ▸ Finset.mem_univ v
    rcases Finset.mem_union.mp hv with hvX | hvY
    · let i := eX.symm ⟨v, hvX⟩
      have hi : (eX i).1 = v := congrArg Subtype.val (eX.apply_symm_apply ⟨v, hvX⟩)
      have hadj_v := (hadj ⟨0, hY⟩ i).mpr (ht0.symm ▸ i.isLt)
      rw [hi] at hadj_v
      exact hadj_v.reachable
    · let j := eY.symm ⟨v, hvY⟩
      have hj : (eY j).1 = v := congrArg Subtype.val (eY.apply_symm_apply ⟨v, hvY⟩)
      have hvx₀ : G.Adj x₀ (eY j).1 := (hadj j ⟨0, hXpos⟩).mpr <| by
        change 0 < t j
        exact Nat.lt_of_lt_of_le Nat.zero_lt_one (ht_bounds j).1
      rw [hj] at hvx₀
      exact hvx₀.symm.reachable.trans hx₀y₀.reachable
  exact ⟨fun u v ↦ (hreach u).trans (hreach v).symm⟩

/-- Characterization of `IsFerrers` in terms of `G.neighborFinset` of the `Y`-vertices. -/
theorem isFerrers_iff_neighborFinset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [∀ v, Fintype ↑(G.neighborSet v)] {X Y : Finset V} :
    IsFerrers G X Y ↔
      G.IsBipartiteWith X Y ∧ X ∪ Y = Finset.univ ∧
        ∃ (eX : Fin X.card ≃ X) (eY : Fin Y.card ≃ Y) (t : Fin Y.card → ℕ),
          (∀ j : Fin Y.card, 1 ≤ t j ∧ t j ≤ X.card) ∧ Antitone t ∧
          (∃ hY : 0 < Y.card, t ⟨0, hY⟩ = X.card) ∧
          ∀ j : Fin Y.card, G.neighborFinset (eY j).1 =
            (Finset.univ.filter fun i : Fin X.card ↦ i.val < t j).image fun i ↦ (eX i).1 := by
  rw [isFerrers_def]
  refine and_congr_right fun hbip ↦ and_congr_right fun _ ↦ ?_
  refine exists₃_congr fun eX eY t ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ⟨fun hadj j ↦ ?_, fun hnf j i ↦ ?_⟩
  · ext v
    simp only [G.mem_neighborFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · intro hv
      have hvX : v ∈ X := hbip.mem_of_mem_adj' (eY j).2 hv.symm
      refine ⟨eX.symm ⟨v, hvX⟩, ?_, congrArg Subtype.val (eX.apply_symm_apply ⟨v, hvX⟩)⟩
      exact (hadj j (eX.symm ⟨v, hvX⟩)).mp <| by
        simpa [eX.apply_symm_apply] using hv.symm
    · rintro ⟨i, hi, rfl⟩
      exact ((hadj j i).mpr hi).symm
  · have := Finset.ext_iff.mp (hnf j) (eX i).1
    simp only [G.mem_neighborFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at this
    rw [G.adj_comm, this]
    constructor
    · rintro ⟨i', hi', heq⟩
      have : i' = i := eX.injective (Subtype.ext heq)
      exact this ▸ hi'
    · intro hi
      exact ⟨i, hi, rfl⟩

private lemma mem_iff_val_lt_card_of_downward {n : ℕ} {S : Finset (Fin n)}
    (hdown : ∀ ⦃a b : Fin n⦄, a ≤ b → b ∈ S → a ∈ S) (k : Fin n) :
    k ∈ S ↔ k.val < S.card := by
  let I : Finset (Fin n) := Finset.univ.filter fun a : Fin n ↦ a.val < S.card
  have hsub : S ⊆ I := by
    intro a ha
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ a, ?_⟩
    have hIic : Finset.Iic a ⊆ S := fun b hb ↦ hdown (Finset.mem_Iic.mp hb) ha
    have hcard := Finset.card_le_card hIic
    rw [Fin.card_Iic] at hcard
    omega
  have hIcard : I.card = S.card := by
    have hle : S.card ≤ n := by simpa using S.card_le_univ
    rw [← Finset.card_fin S.card]
    refine Finset.card_bij (fun a ha ↦ (⟨a.val, (Finset.mem_filter.mp ha).2⟩ : Fin S.card))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) ?_
    intro b _
    exact ⟨⟨b.val, Nat.lt_of_lt_of_le b.isLt hle⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, Fin.ext rfl⟩
  have heq : S = I := Finset.eq_of_subset_of_card_le hsub hIcard.le
  conv_lhs => rw [heq, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ k)

/-- A connected bipartite graph `(X, Y)` with nonempty parts is Ferrers if and only if the
neighborhoods of vertices in `Y` are linearly ordered by inclusion. -/
theorem isFerrers_iff_neighbor_linear {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {X Y : Finset V} (hbip : G.IsBipartiteWith X Y)
    (huniv : X ∪ Y = Finset.univ) (hconn : G.Connected) (hX : X.Nonempty) (hY : Y.Nonempty) :
    IsFerrers G X Y ↔
      ∀ y₁ ∈ Y, ∀ y₂ ∈ Y,
        G.neighborSet y₁ ⊆ G.neighborSet y₂ ∨ G.neighborSet y₂ ⊆ G.neighborSet y₁ := by
  classical
  constructor
  · rintro ⟨_, _, eX, eY, t, _, _, _, hadj⟩ y₁ hy₁ y₂ hy₂
    let j₁ := eY.symm ⟨y₁, hy₁⟩
    let j₂ := eY.symm ⟨y₂, hy₂⟩
    have h1 : (eY j₁).1 = y₁ := congrArg Subtype.val (eY.apply_symm_apply ⟨y₁, hy₁⟩)
    have h2 : (eY j₂).1 = y₂ := congrArg Subtype.val (eY.apply_symm_apply ⟨y₂, hy₂⟩)
    rcases le_total (t j₁) (t j₂) with hle | hle
    · refine Or.inl fun v hv ↦ ?_
      rw [G.mem_neighborSet] at hv ⊢
      have hvX : v ∈ X := hbip.mem_of_mem_adj' hy₁ hv.symm
      let i := eX.symm ⟨v, hvX⟩
      have hi : (eX i).1 = v := congrArg Subtype.val (eX.apply_symm_apply ⟨v, hvX⟩)
      have hlt : i.val < t j₁ := (hadj j₁ i).mp (by simpa [hi, h1] using hv.symm)
      exact h2 ▸ hi ▸ ((hadj j₂ i).mpr (lt_of_lt_of_le hlt hle)).symm
    · refine Or.inr fun v hv ↦ ?_
      rw [G.mem_neighborSet] at hv ⊢
      have hvX : v ∈ X := hbip.mem_of_mem_adj' hy₂ hv.symm
      let i := eX.symm ⟨v, hvX⟩
      have hi : (eX i).1 = v := congrArg Subtype.val (eX.apply_symm_apply ⟨v, hvX⟩)
      have hlt : i.val < t j₂ := (hadj j₂ i).mp (by simpa [hi, h2] using hv.symm)
      exact h1 ▸ hi ▸ ((hadj j₁ i).mpr (lt_of_lt_of_le hlt hle)).symm
  · intro hlin
    have hnt := nontrivial_of_isBipartiteWith_nonempty hbip hX hY
    have hm : 0 < X.card := Finset.card_pos.mpr hX
    have hn : 0 < Y.card := Finset.card_pos.mpr hY
    let eX₀ : Fin X.card ≃ X := (Finset.equivFin X).symm
    let eY₀ : Fin Y.card ≃ Y := (Finset.equivFin Y).symm
    let degX₀ : Fin X.card → ℕ := fun i ↦ G.degree (eX₀ i).1
    let degY₀ : Fin Y.card → ℕ := fun j ↦ G.degree (eY₀ j).1
    let eX : Fin X.card ≃ X := (Tuple.sortDesc degX₀).trans eX₀
    let eY : Fin Y.card ≃ Y := (Tuple.sortDesc degY₀).trans eY₀
    have hantiX : Antitone (fun i : Fin X.card ↦ G.degree (eX i).1) :=
      Tuple.antitone_sortDesc degX₀
    have hantiY : Antitone (fun j : Fin Y.card ↦ G.degree (eY j).1) :=
      Tuple.antitone_sortDesc degY₀
    let t : Fin Y.card → ℕ := fun j ↦ G.degree (eY j).1
    have hsubY : ∀ ⦃j₁ j₂ : Fin Y.card⦄, j₁ ≤ j₂ →
        G.neighborFinset (eY j₂).1 ⊆ G.neighborFinset (eY j₁).1 := by
      intro j₁ j₂ hj v hv
      rcases hlin (eY j₁).1 (eY j₁).2 (eY j₂).1 (eY j₂).2 with h12 | h21
      · have hsub : G.neighborFinset (eY j₁).1 ⊆ G.neighborFinset (eY j₂).1 := by
          simpa only [← Finset.coe_subset, SimpleGraph.coe_neighborFinset] using h12
        have heq := Finset.eq_of_subset_of_card_le hsub (by
          simpa only [SimpleGraph.card_neighborFinset_eq_degree] using hantiY hj)
        exact heq ▸ hv
      · exact (G.mem_neighborFinset _ _).mpr (h21 ((G.mem_neighborFinset _ _).mp hv))
    have hcard_row (x : X) :
        (Finset.univ.filter fun k : Fin Y.card ↦ G.Adj x.1 (eY k).1).card = G.degree x.1 := by
      rw [← G.card_neighborFinset_eq_degree, G.isBipartiteWith_neighborFinset hbip x.2]
      refine Finset.card_bij (fun k _ ↦ (eY k).1) ?_
        (fun _ _ _ _ h ↦ eY.injective (Subtype.ext h)) ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact ⟨(eY k).2, hk⟩
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        exact ⟨eY.symm ⟨w, hw.1⟩, by simpa [eY.apply_symm_apply] using hw.2,
          congrArg Subtype.val (eY.apply_symm_apply ⟨w, hw.1⟩)⟩
    have hadjX (x : X) (j : Fin Y.card) : G.Adj x.1 (eY j).1 ↔ j.val < G.degree x.1 := by
      let S := Finset.univ.filter fun k : Fin Y.card ↦ G.Adj x.1 (eY k).1
      have hdown : ∀ ⦃a b : Fin Y.card⦄, a ≤ b → b ∈ S → a ∈ S := by
        intro a b hab hb
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        have hadj_a := (G.mem_neighborFinset _ _).mp
          (hsubY hab ((G.mem_neighborFinset _ _).mpr hb.symm))
        exact hadj_a.symm
      rw [← hcard_row x, ← mem_iff_val_lt_card_of_downward hdown j]
      simp [S]
    have hcard_col (j : Fin Y.card) :
        (Finset.univ.filter fun i : Fin X.card ↦ G.Adj (eX i).1 (eY j).1).card = t j := by
      dsimp only [t]
      rw [← G.card_neighborFinset_eq_degree, G.isBipartiteWith_neighborFinset' hbip (eY j).2]
      refine Finset.card_bij (fun i _ ↦ (eX i).1) ?_
        (fun _ _ _ _ h ↦ eX.injective (Subtype.ext h)) ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact ⟨(eX i).2, hi⟩
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        exact ⟨eX.symm ⟨v, hv.1⟩, by simpa [eX.apply_symm_apply] using hv.2,
          congrArg Subtype.val (eX.apply_symm_apply ⟨v, hv.1⟩)⟩
    have hadj_main (j : Fin Y.card) (i : Fin X.card) :
        G.Adj (eX i).1 (eY j).1 ↔ i.val < t j := by
      let A := Finset.univ.filter fun i' : Fin X.card ↦ G.Adj (eX i').1 (eY j).1
      have hdown : ∀ ⦃a b : Fin X.card⦄, a ≤ b → b ∈ A → a ∈ A := by
        intro a b hab hb
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        exact (hadjX (eX a) j).mpr (lt_of_lt_of_le ((hadjX (eX b) j).mp hb) (hantiX hab))
      rw [← hcard_col j, ← mem_iff_val_lt_card_of_downward hdown i]
      simp [A]
    refine ⟨hbip, huniv, eX, eY, t, ?_, hantiY, ⟨hn, ?_⟩, hadj_main⟩
    · intro j
      exact ⟨degree_pos_of_connected hconn hnt (eY j).1,
        SimpleGraph.isBipartiteWith_degree_le' hbip (eY j).2⟩
    · have hall : ∀ i : Fin X.card, G.Adj (eX i).1 (eY ⟨0, hn⟩).1 := fun i ↦
        (hadjX (eX i) ⟨0, hn⟩).mpr (degree_pos_of_connected hconn hnt (eX i).1)
      have hfilt : (Finset.univ.filter fun i : Fin X.card ↦
          G.Adj (eX i).1 (eY ⟨0, hn⟩).1) = Finset.univ :=
        Finset.filter_true_of_mem fun i _ ↦ hall i
      rw [← hcard_col ⟨0, hn⟩, hfilt, Finset.card_univ, Fintype.card_fin]

/-- Equivalence between `IsFerrers G X Y` and `SimpleGraph.IsNestedBipartition` together with
connectivity and nonempty parts. -/
theorem isFerrers_iff_isNestedBipartition {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {X Y : Finset V} :
    IsFerrers G X Y ↔
      G.IsNestedBipartition X Y ∧ G.Connected ∧ X.Nonempty ∧ Y.Nonempty := by
  constructor
  · intro h
    obtain ⟨hX, hY⟩ := nonempty_of_isFerrers h
    have hconn := connected_of_isFerrers h
    have hbip := h.1
    have huniv := h.2.1
    have hunivSet : (X : Set V) ∪ Y = Set.univ := by
      simpa only [← Finset.coe_union, Finset.coe_univ] using
        congrArg (fun s : Finset V ↦ (s : Set V)) huniv
    have hlinY : ∀ ⦃y₁⦄, y₁ ∈ (Y : Set V) → ∀ ⦃y₂⦄, y₂ ∈ (Y : Set V) →
        G.neighborSet y₁ ⊆ G.neighborSet y₂ ∨ G.neighborSet y₂ ⊆ G.neighborSet y₁ :=
      (isFerrers_iff_neighbor_linear hbip huniv hconn hX hY).mp h
    have hnb : G.IsNestedBipartition Y X :=
      SimpleGraph.isNestedBipartition_of_left hbip.symm (Set.union_comm _ _ ▸ hunivSet) hlinY
    exact ⟨hnb.symm, hconn, hX, hY⟩
  · rintro ⟨hnb, hconn, hX, hY⟩
    have huniv : X ∪ Y = Finset.univ := by
      rw [← Finset.coe_inj, Finset.coe_union, Finset.coe_univ]
      exact hnb.union_eq_univ
    refine (isFerrers_iff_neighbor_linear hnb.isBipartiteWith huniv hconn hX hY).mpr ?_
    rw [SimpleGraph.isNestedBipartition_def] at hnb
    exact fun y₁ hy₁ y₂ hy₂ ↦ hnb.2.2.2 hy₁ hy₂

/-- Symmetry of `IsFerrers` with respect to swapping the two bipartition parts. -/
theorem isFerrers_comm {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {X Y : Finset V} :
    IsFerrers G X Y ↔ IsFerrers G Y X := by
  rw [isFerrers_iff_isNestedBipartition, isFerrers_iff_isNestedBipartition,
    SimpleGraph.isNestedBipartition_comm]
  tauto

end Ferrers

/-! ### Indicator vectors, projection matrices `P_T` and `Q_T`, and overlap defect -/

section VectorsAndBasicMatrices

/-- Constant all-ones vector on `X`. -/
def onesVec (X : Type*) : X → ℝ := fun _ ↦ 1

@[simp]
theorem onesVec_apply (X : Type*) (x : X) : onesVec X x = 1 := rfl

/-- Indicator vector `1_T : X → ℝ` of a finset `T : Finset X`. -/
def indicatorVec {X : Type*} [DecidableEq X] (T : Finset X) : X → ℝ :=
  fun x ↦ if x ∈ T then 1 else 0

@[simp]
theorem indicatorVec_apply {X : Type*} [DecidableEq X] (T : Finset X) (x : X) :
    indicatorVec T x = if x ∈ T then 1 else 0 := rfl

/-- Diagonal matrix `D_T = diag(1_T)` on `X`. -/
def diagIndicator {X : Type*} [DecidableEq X] (T : Finset X) : Matrix X X ℝ :=
  Matrix.diagonal (indicatorVec T)

/-- Definitional formula for `diagIndicator`. -/
theorem diagIndicator_def {X : Type*} [DecidableEq X] (T : Finset X) :
    diagIndicator T = Matrix.diagonal (indicatorVec T) := rfl

@[simp]
theorem diagIndicator_apply_same {X : Type*} [DecidableEq X] (T : Finset X) (x : X) :
    diagIndicator T x x = if x ∈ T then 1 else 0 := by
  simp [diagIndicator]

theorem diagIndicator_apply_ne {X : Type*} [DecidableEq X] (T : Finset X) {x z : X}
    (h : x ≠ z) : diagIndicator T x z = 0 :=
  Matrix.diagonal_apply_ne (indicatorVec T) h

/-- Rank-one matrix `J_T = 1_T 1_Tᵀ` on `X`. -/
def allOnesSubmatrix {X : Type*} [DecidableEq X] (T : Finset X) : Matrix X X ℝ :=
  Matrix.of fun x z ↦ indicatorVec T x * indicatorVec T z

/-- Definitional formula for `allOnesSubmatrix`. -/
theorem allOnesSubmatrix_def {X : Type*} [DecidableEq X] (T : Finset X) :
    allOnesSubmatrix T = Matrix.of fun x z ↦ indicatorVec T x * indicatorVec T z := rfl

@[simp]
theorem allOnesSubmatrix_apply {X : Type*} [DecidableEq X] (T : Finset X) (x z : X) :
    allOnesSubmatrix T x z = (if x ∈ T then (1 : ℝ) else 0) * (if z ∈ T then 1 else 0) := rfl

/-- All-ones matrix `J` on `X`. -/
def allOnesMatrix (X : Type*) : Matrix X X ℝ :=
  Matrix.of fun _ _ ↦ (1 : ℝ)

/-- Definitional formula for `allOnesMatrix`. -/
theorem allOnesMatrix_def (X : Type*) :
    allOnesMatrix X = Matrix.of fun _ _ ↦ (1 : ℝ) := rfl

@[simp]
theorem allOnesMatrix_apply (X : Type*) (x z : X) : allOnesMatrix X x z = 1 := rfl

/-- Squaring the all-ones matrix scales it by `Fintype.card X`. -/
theorem allOnesMatrix_mul_allOnesMatrix (X : Type*) [Fintype X] :
    allOnesMatrix X * allOnesMatrix X = (Fintype.card X : ℝ) • allOnesMatrix X := by
  ext x z
  simp [Matrix.mul_apply]

/-- Action of `allOnesMatrix X` on a vector `u : X → ℝ`. -/
theorem allOnesMatrix_mulVec (X : Type*) [Fintype X] (u : X → ℝ) :
    allOnesMatrix X *ᵥ u = (∑ x : X, u x) • onesVec X := by
  ext x
  simp [Matrix.mulVec, dotProduct]

/-- Trace of `allOnesMatrix X`. -/
theorem trace_allOnesMatrix (X : Type*) [Fintype X] :
    (allOnesMatrix X).trace = Fintype.card X := by
  simp [Matrix.trace]

end VectorsAndBasicMatrices

section ProjDiffAndSubspace

/-- Zero-sum projection matrix `P_T = D_T - |T|⁻¹ J_T` associated to `T : Finset X`. -/
noncomputable def projDiff {X : Type*} [DecidableEq X] (T : Finset X) : Matrix X X ℝ :=
  diagIndicator T - (T.card : ℝ)⁻¹ • allOnesSubmatrix T

/-- Definitional formula for `projDiff`. -/
theorem projDiff_def {X : Type*} [DecidableEq X] (T : Finset X) :
    projDiff T = diagIndicator T - (T.card : ℝ)⁻¹ • allOnesSubmatrix T := rfl

/-- Entrywise formula for `projDiff T`. -/
theorem projDiff_apply {X : Type*} [DecidableEq X] (T : Finset X) (x z : X) :
    projDiff T x z =
      (if x = z then if x ∈ T then (1 : ℝ) else 0 else 0) -
        (T.card : ℝ)⁻¹ * ((if x ∈ T then (1 : ℝ) else 0) * (if z ∈ T then 1 else 0)) := by
  by_cases h : x = z
  · subst h
    simp [projDiff]
  · simp [projDiff, diagIndicator_apply_ne T h, h]

/-- Action of `projDiff T` on a vector `u : X → ℝ`: restricts to `T` and subtracts the mean. -/
theorem projDiff_mulVec {X : Type*} [Fintype X] [DecidableEq X] (T : Finset X) (u : X → ℝ) :
    projDiff T *ᵥ u = fun x ↦ if x ∈ T then u x - (T.card : ℝ)⁻¹ * ∑ z ∈ T, u z else 0 := by
  ext x
  rw [projDiff_def, Matrix.sub_mulVec, Matrix.smul_mulVec, diagIndicator_def,
    Pi.sub_apply, Matrix.mulVec_diagonal]
  simp only [Pi.smul_apply, smul_eq_mul, indicatorVec_apply, Matrix.mulVec, dotProduct,
    allOnesSubmatrix_apply]
  have hsum : (∑ z : X, (if x ∈ T then (1 : ℝ) else 0) * (if z ∈ T then 1 else 0) * u z) =
      (if x ∈ T then 1 else 0) * ∑ z ∈ T, u z := by
    rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ T) fun z _ hz ↦ by simp [hz]]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    simp [hz]
  by_cases hx : x ∈ T
  · simp only [hx, ↓reduceIte, one_mul] at hsum ⊢
    rw [hsum]
  · simp only [hx, ↓reduceIte, zero_mul] at hsum ⊢
    rw [hsum, mul_zero, sub_zero]

/-- `projDiff T` is symmetric. -/
theorem isSymm_projDiff {X : Type*} [DecidableEq X] (T : Finset X) : (projDiff T).IsSymm := by
  ext x z
  simp only [Matrix.transpose_apply, projDiff_apply]
  by_cases h : x = z
  · subst h
    simp
  · simp [h, Ne.symm h, mul_comm]

/-- Subspace `H_T ⊆ EuclideanSpace ℝ X` of vectors supported on `T` whose entries sum to `0`. -/
def zeroSumSubspace {X : Type*} (T : Finset X) : Submodule ℝ (EuclideanSpace ℝ X) where
  carrier := {u | (∀ x ∉ T, u.ofLp x = 0) ∧ ∑ x ∈ T, u.ofLp x = 0}
  zero_mem' := ⟨fun _ _ ↦ rfl, by simp⟩
  add_mem' ha hb := ⟨fun x hx ↦ by simp [ha.1 x hx, hb.1 x hx], by
    simp only [PiLp.add_apply, Finset.sum_add_distrib, ha.2, hb.2, add_zero]⟩
  smul_mem' c _ ha := ⟨fun x hx ↦ by simp [ha.1 x hx], by
    simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, ha.2, mul_zero]⟩

/-- Membership criterion for `zeroSumSubspace`. -/
@[simp, grind =]
theorem mem_zeroSumSubspace_iff {X : Type*} (T : Finset X) (u : EuclideanSpace ℝ X) :
    u ∈ zeroSumSubspace T ↔ (∀ x ∉ T, u.ofLp x = 0) ∧ ∑ x ∈ T, u.ofLp x = 0 :=
  Iff.rfl

/-- For nonempty `T`, `projDiff T *ᵥ u` lies in `zeroSumSubspace T`. -/
theorem projDiff_mulVec_mem_zeroSumSubspace {X : Type*} [Fintype X] [DecidableEq X]
    {T : Finset X} (hT : T.Nonempty) (u : X → ℝ) :
    WithLp.toLp 2 (projDiff T *ᵥ u) ∈ zeroSumSubspace T := by
  rw [mem_zeroSumSubspace_iff]
  have hcard : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hT).ne'
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · simp [projDiff_mulVec, hx]
  · simp only [projDiff_mulVec]
    have hsum : (∑ x ∈ T, if x ∈ T then u x - (T.card : ℝ)⁻¹ * ∑ z ∈ T, u z else 0) =
        ∑ x ∈ T, (u x - (T.card : ℝ)⁻¹ * ∑ z ∈ T, u z) :=
      Finset.sum_congr rfl fun x hx ↦ by simp [hx]
    rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hcard, one_mul, sub_self]

/-- `projDiff T` fixes every vector in `zeroSumSubspace T`. -/
theorem projDiff_mulVec_eq_self_of_mem {X : Type*} [Fintype X] [DecidableEq X]
    {T : Finset X} {u : EuclideanSpace ℝ X} (hu : u ∈ zeroSumSubspace T) :
    projDiff T *ᵥ u.ofLp = u.ofLp := by
  rw [mem_zeroSumSubspace_iff] at hu
  ext x
  rw [projDiff_mulVec]
  by_cases hx : x ∈ T
  · simp [hx, hu.2]
  · simp [hx, hu.1 x hx]

/-- `projDiff T` is idempotent for nonempty `T`. -/
theorem projDiff_mul_projDiff {X : Type*} [Fintype X] [DecidableEq X]
    {T : Finset X} (hT : T.Nonempty) :
    projDiff T * projDiff T = projDiff T := by
  ext x z
  have hmv : ∀ u : X → ℝ, (projDiff T * projDiff T) *ᵥ u = projDiff T *ᵥ u := fun u ↦ by
    rw [← Matrix.mulVec_mulVec]
    simpa only [WithLp.ofLp_toLp] using
      projDiff_mulVec_eq_self_of_mem (projDiff_mulVec_mem_zeroSumSubspace hT u)
  have hpt := congrFun (hmv (Pi.single z 1)) x
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using hpt

/-- `projDiff T` is positive semidefinite for nonempty `T`. -/
theorem posSemidef_projDiff {X : Type*} [Finite X] [DecidableEq X]
    {T : Finset X} (hT : T.Nonempty) :
    (projDiff T).PosSemidef := by
  have := Fintype.ofFinite X
  have hH : (projDiff T).IsHermitian := isSymm_projDiff T
  have hsq : (projDiff T)ᴴ * projDiff T = projDiff T := by
    rw [hH.eq, projDiff_mul_projDiff hT]
  exact hsq ▸ Matrix.posSemidef_conjTranspose_mul_self (projDiff T)

/-- `projDiff T` annihilates the all-ones vector when `T` is nonempty. -/
theorem projDiff_mulVec_ones {X : Type*} [Fintype X] [DecidableEq X]
    {T : Finset X} (hT : T.Nonempty) :
    projDiff T *ᵥ onesVec X = 0 := by
  have hcard : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hT).ne'
  ext x
  rw [projDiff_mulVec]
  by_cases hx : x ∈ T
  · simp [hx, hcard]
  · simp [hx]

/-- `projDiff T * allOnesMatrix X = 0` when `T` is nonempty. -/
theorem projDiff_mul_allOnesMatrix {X : Type*} [Fintype X] [DecidableEq X]
    {T : Finset X} (hT : T.Nonempty) :
    projDiff T * allOnesMatrix X = 0 := by
  ext x z
  have h := congrFun (projDiff_mulVec_ones hT) x
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h

/-- `allOnesMatrix X * projDiff T = 0` when `T` is nonempty. -/
theorem allOnesMatrix_mul_projDiff {X : Type*} [Fintype X] [DecidableEq X]
    {T : Finset X} (hT : T.Nonempty) :
    allOnesMatrix X * projDiff T = 0 := by
  have h := congrArg Matrix.transpose (projDiff_mul_allOnesMatrix hT)
  rwa [Matrix.transpose_mul, (isSymm_projDiff T).eq,
    show (allOnesMatrix X)ᵀ = allOnesMatrix X by ext; simp, Matrix.transpose_zero] at h

/-- For nonempty `T`, `(projDiff T).trace = |T| - 1`. -/
theorem trace_projDiff {X : Type*} [Fintype X] [DecidableEq X]
    {T : Finset X} (hT : T.Nonempty) :
    (projDiff T).trace = (T.card : ℝ) - 1 := by
  have hcard : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hT).ne'
  simp only [projDiff, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  have h1 : (diagIndicator T).trace = (T.card : ℝ) := by
    simp [Matrix.trace]
  have h2 : (allOnesSubmatrix T).trace = (T.card : ℝ) := by
    simp [Matrix.trace]
  rw [h1, h2, inv_mul_cancel₀ hcard]

/-- `projDiff T` represents the orthogonal projection onto `zeroSumSubspace T`. -/
theorem projDiff_eq_starProjectionMatrix {X : Type*} [Fintype X] [DecidableEq X]
    {T : Finset X} (hT : T.Nonempty) :
    projDiff T = (zeroSumSubspace T).starProjectionMatrix := by
  apply Matrix.toEuclideanLin.injective
  rw [Submodule.toEuclideanLin_starProjectionMatrix]
  ext u x
  have hv := Submodule.eq_starProjection_of_mem_of_inner_eq_zero (u := u)
    (projDiff_mulVec_mem_zeroSumSubspace hT u.ofLp) ?_
  · exact congrArg (fun y : EuclideanSpace ℝ X ↦ y.ofLp x) hv.symm
  · intro w hw
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, PiLp.sub_apply, projDiff_mulVec]
    rw [← Finset.sum_subset (Finset.subset_univ T) fun z _ hz ↦ by simp [hw.1 z hz]]
    have hsum : (∑ z ∈ T, w.ofLp z * (u.ofLp z -
        if z ∈ T then u.ofLp z - (T.card : ℝ)⁻¹ * ∑ r ∈ T, u.ofLp r else 0)) =
        (∑ z ∈ T, w.ofLp z) * ((T.card : ℝ)⁻¹ * ∑ r ∈ T, u.ofLp r) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      simp [hz]
    rw [hsum, hw.2, zero_mul]

/-- `zeroSumSubspace T` is orthogonal to the span of the all-ones vector. -/
theorem orthogonal_zeroSumSubspace_span_ones {X : Type*} [Fintype X] (T : Finset X) :
    zeroSumSubspace T ⟂ Submodule.span ℝ {WithLp.toLp 2 (onesVec X)} := by
  rw [Submodule.isOrtho_iff_inner_eq]
  intro u hu v hv
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, PiLp.smul_apply, smul_eq_mul, onesVec_apply, mul_one]
  rw [← Finset.sum_subset (Finset.subset_univ T) fun x _ hx ↦ by simp [hu.1 x hx]]
  rw [← Finset.mul_sum, hu.2, mul_zero]

/-- `zeroSumSubspace T` is disjoint from the span of the all-ones vector. -/
theorem disjoint_zeroSumSubspace_span_ones {X : Type*} [Finite X] (T : Finset X) :
    Disjoint (zeroSumSubspace T) (Submodule.span ℝ {WithLp.toLp 2 (onesVec X)}) := by
  have := Fintype.ofFinite X
  exact (orthogonal_zeroSumSubspace_span_ones T).disjoint

end ProjDiffAndSubspace

section ProjQAndOverlap

/-- Augmented projection matrix `Q_T = P_T + |X|⁻¹ J`. -/
noncomputable def projQ {X : Type*} [Fintype X] [DecidableEq X] (T : Finset X) :
    Matrix X X ℝ :=
  projDiff T + (Fintype.card X : ℝ)⁻¹ • allOnesMatrix X

/-- Definitional formula for `projQ`. -/
theorem projQ_def {X : Type*} [Fintype X] [DecidableEq X] (T : Finset X) :
    projQ T = projDiff T + (Fintype.card X : ℝ)⁻¹ • allOnesMatrix X := rfl

/-- Entrywise formula for `projQ T`. -/
theorem projQ_apply {X : Type*} [Fintype X] [DecidableEq X] (T : Finset X) (x z : X) :
    projQ T x z = projDiff T x z + (Fintype.card X : ℝ)⁻¹ := by
  simp [projQ]

/-- `projQ T` is symmetric. -/
theorem isSymm_projQ {X : Type*} [Fintype X] [DecidableEq X] (T : Finset X) :
    (projQ T).IsSymm := by
  ext x z
  simp only [Matrix.transpose_apply, projQ_apply]
  have hs := congrFun (congrFun (isSymm_projDiff T).eq x) z
  simp only [Matrix.transpose_apply] at hs
  rw [hs]

/-- `projQ T` is idempotent for nonempty `T`. -/
theorem projQ_mul_projQ {X : Type*} [Fintype X] [DecidableEq X]
    {T : Finset X} (hT : T.Nonempty) :
    projQ T * projQ T = projQ T := by
  have hne : Nonempty X := ⟨hT.choose⟩
  have hm : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [projQ_def, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, projDiff_mul_projDiff hT,
    Matrix.mul_smul, projDiff_mul_allOnesMatrix hT, smul_zero, add_zero, Matrix.smul_mul,
    allOnesMatrix_mul_projDiff hT, smul_zero, zero_add, Matrix.smul_mul, Matrix.mul_smul,
    allOnesMatrix_mul_allOnesMatrix, smul_smul, smul_smul]
  congr 1
  rw [mul_assoc, inv_mul_cancel₀ hm, mul_one]

private theorem allOnes_eq_starProjectionMatrix_span {X : Type*} [Fintype X] [DecidableEq X]
    (hX : Nonempty X) :
    (Fintype.card X : ℝ)⁻¹ • allOnesMatrix X =
      (Submodule.span ℝ {WithLp.toLp 2 (onesVec X)}).starProjectionMatrix := by
  have hm : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply Matrix.toEuclideanLin.injective
  rw [Submodule.toEuclideanLin_starProjectionMatrix]
  ext u x
  let p : EuclideanSpace ℝ X :=
    WithLp.toLp 2 (((Fintype.card X : ℝ)⁻¹ • allOnesMatrix X) *ᵥ u.ofLp)
  have hp_mem : p ∈ Submodule.span ℝ {WithLp.toLp 2 (onesVec X)} := by
    rw [Submodule.mem_span_singleton]
    refine ⟨(Fintype.card X : ℝ)⁻¹ * ∑ z : X, u.ofLp z, ?_⟩
    apply PiLp.ext fun z ↦ ?_
    simp [p, Matrix.smul_mulVec, allOnesMatrix_mulVec]
  have hv := Submodule.eq_starProjection_of_mem_of_inner_eq_zero (u := u) hp_mem ?_
  · exact congrArg (fun y : EuclideanSpace ℝ X ↦ y.ofLp x) hv.symm
  · intro w hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [p, star_trivial, dotProduct, PiLp.sub_apply, Matrix.smul_mulVec,
      allOnesMatrix_mulVec, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul, onesVec_apply, mul_one]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hm, one_mul, sub_self, mul_zero]

/-- For nonempty `T`, `projQ T` is the orthogonal projection matrix onto
`zeroSumSubspace T ⊔ Submodule.span ℝ {WithLp.toLp 2 (onesVec X)}`. -/
theorem projQ_eq_starProjectionMatrix {X : Type*} [Fintype X] [DecidableEq X]
    {T : Finset X} (hT : T.Nonempty) :
    projQ T =
      (zeroSumSubspace T ⊔ Submodule.span ℝ {WithLp.toLp 2 (onesVec X)}).starProjectionMatrix := by
  have hne : Nonempty X := ⟨hT.choose⟩
  let W₁ := zeroSumSubspace T
  let W₂ := Submodule.span ℝ {WithLp.toLp 2 (onesVec X)}
  have hOrtho : W₁ ⟂ W₂ := orthogonal_zeroSumSubspace_span_ones T
  apply Matrix.toEuclideanLin.injective
  rw [Submodule.toEuclideanLin_starProjectionMatrix]
  ext u x
  have hv : (W₁ ⊔ W₂).starProjection u = W₁.starProjection u + W₂.starProjection u := by
    refine Submodule.eq_starProjection_of_mem_orthogonal
      ((W₁ ⊔ W₂).add_mem (Submodule.mem_sup_left (W₁.starProjection_apply_mem u))
        (Submodule.mem_sup_right (W₂.starProjection_apply_mem u))) ?_
    rw [← Submodule.inf_orthogonal, Submodule.mem_inf]
    refine ⟨?_, ?_⟩
    · have h1 : u - W₁.starProjection u ∈ W₁ᗮ := Submodule.sub_starProjection_mem_orthogonal u
      have h2 : W₂.starProjection u ∈ W₁ᗮ := hOrtho.symm (W₂.starProjection_apply_mem u)
      simpa only [sub_add_eq_sub_sub] using W₁ᗮ.sub_mem h1 h2
    · have h1 : u - W₂.starProjection u ∈ W₂ᗮ := Submodule.sub_starProjection_mem_orthogonal u
      have h2 : W₁.starProjection u ∈ W₂ᗮ := hOrtho (W₁.starProjection_apply_mem u)
      have hsub : u - (W₁.starProjection u + W₂.starProjection u) =
          (u - W₂.starProjection u) - W₁.starProjection u := by abel
      rw [hsub]
      exact W₂ᗮ.sub_mem h1 h2
  have hmat : projQ T = W₁.starProjectionMatrix + W₂.starProjectionMatrix := by
    rw [projQ_def, projDiff_eq_starProjectionMatrix hT, allOnes_eq_starProjectionMatrix_span hne]
  have hlhs : (Matrix.toEuclideanLin (projQ T) u).ofLp x =
      (W₁.starProjection u + W₂.starProjection u).ofLp x := by
    rw [hmat, Matrix.toLpLin_apply, Matrix.add_mulVec,
      Submodule.starProjectionMatrix_mulVec, Submodule.starProjectionMatrix_mulVec,
      WithLp.toLp_ofLp, WithLp.ofLp_toLp]
    rfl
  rw [hlhs, ← hv]
  rfl

/-- For nonempty `T`, `(projQ T).trace = |T|`. -/
theorem trace_projQ {X : Type*} [Fintype X] [DecidableEq X]
    {T : Finset X} (hT : T.Nonempty) :
    (projQ T).trace = (T.card : ℝ) := by
  have hne : Nonempty X := ⟨hT.choose⟩
  have hm : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [projQ_def, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, trace_projDiff hT,
    trace_allOnesMatrix, inv_mul_cancel₀ hm]
  ring

/-- For nonempty `T`, `(projQ T).rank = |T|`. -/
theorem rank_projQ {X : Type*} [Fintype X] [DecidableEq X]
    {T : Finset X} (hT : T.Nonempty) :
    (projQ T).rank = T.card := by
  have hidem : IsIdempotentElem (projQ T) := projQ_mul_projQ hT
  have hlin : IsIdempotentElem (projQ T).toLin' := hidem.map Matrix.toLinAlgEquiv'
  have htr : ((projQ T).rank : ℝ) = (projQ T).trace := by
    rw [← Matrix.trace_toLin'_eq, (LinearMap.IsIdempotentElem.isProj_range _ hlin).trace]
    rfl
  exact Nat.cast_injective (htr.trans (trace_projQ hT))

/-- Overlap defect `ε(I, T) = (|I \ T| * |T \ I|) / (|I| * |T|)` for subsets `I, T ⊆ X`. -/
noncomputable def overlapDefect {X : Type*} [DecidableEq X] (I T : Finset X) : ℝ :=
  ((I \ T).card * (T \ I).card : ℝ) / ((I.card * T.card : ℕ) : ℝ)

/-- Definitional formula for `overlapDefect`. -/
theorem overlapDefect_def {X : Type*} [DecidableEq X] (I T : Finset X) :
    overlapDefect I T = ((I \ T).card * (T \ I).card : ℝ) / ((I.card * T.card : ℕ) : ℝ) := rfl

/-- `overlapDefect` is symmetric in `I` and `T`. -/
theorem overlapDefect_symm {X : Type*} [DecidableEq X] (I T : Finset X) :
    overlapDefect I T = overlapDefect T I := by
  simp only [overlapDefect_def, Nat.mul_comm I.card T.card, mul_comm ((I \ T).card : ℝ)]

/-- `overlapDefect` is nonnegative. -/
theorem overlapDefect_nonneg {X : Type*} [DecidableEq X] (I T : Finset X) :
    0 ≤ overlapDefect I T := by
  rw [overlapDefect_def]
  positivity

/-- For nonempty `I` and `T`, `overlapDefect I T = 0` iff `I` and `T` are comparable by
inclusion. -/
theorem overlapDefect_eq_zero_iff {X : Type*} [DecidableEq X] {I T : Finset X}
    (hI : I.Nonempty) (hT : T.Nonempty) :
    overlapDefect I T = 0 ↔ I ⊆ T ∨ T ⊆ I := by
  have hden : ((I.card * T.card : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_pos (Finset.card_pos.mpr hI) (Finset.card_pos.mpr hT)).ne'
  rw [overlapDefect_def, div_eq_zero_iff, or_iff_left hden, mul_eq_zero]
  simp only [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]

private lemma sum_indicatorVec_mul {X : Type*} [Fintype X] [DecidableEq X] (I T : Finset X) :
    ∑ x : X, indicatorVec I x * indicatorVec T x = ((I ∩ T).card : ℝ) := by
  rw [← Finset.sum_subset (Finset.subset_univ (I ∩ T)) fun x _ hx ↦ by
    by_cases hxI : x ∈ I <;> by_cases hxT : x ∈ T <;> simp_all]
  have hsum : (∑ x ∈ I ∩ T, indicatorVec I x * indicatorVec T x) = ∑ _x ∈ I ∩ T, (1 : ℝ) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    obtain ⟨hxI, hxT⟩ := Finset.mem_inter.mp hx
    simp [hxI, hxT]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Trace formula `(projQ I * projQ T).trace = |I ∩ T| + overlapDefect I T`. -/
theorem trace_projQ_mul_projQ {X : Type*} [Fintype X] [DecidableEq X] {I T : Finset X}
    (hI : I.Nonempty) (hT : T.Nonempty) :
    (projQ I * projQ T).trace = ((I ∩ T).card : ℝ) + overlapDefect I T := by
  have hne : Nonempty X := ⟨hI.choose⟩
  have hm : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hp : (I.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hI).ne'
  have hq : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hT).ne'
  have hQ : projQ I * projQ T =
      projDiff I * projDiff T + (Fintype.card X : ℝ)⁻¹ • allOnesMatrix X := by
    rw [projQ_def, projQ_def, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul,
      projDiff_mul_allOnesMatrix hI, smul_zero, add_zero, Matrix.smul_mul,
      allOnesMatrix_mul_projDiff hT, smul_zero, zero_add, Matrix.smul_mul, Matrix.mul_smul,
      allOnesMatrix_mul_allOnesMatrix, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hm,
      mul_one]
  have h1 : (diagIndicator I * diagIndicator T).trace = ((I ∩ T).card : ℝ) := by
    rw [← sum_indicatorVec_mul I T]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, diagIndicator_def, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single x (fun z _ hzx ↦ by simp [hzx, hzx.symm]) (by simp)]
    simp
  have h2 : (diagIndicator I * allOnesSubmatrix T).trace = ((I ∩ T).card : ℝ) := by
    rw [← sum_indicatorVec_mul I T]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, diagIndicator_def, Matrix.diagonal_apply,
      allOnesSubmatrix_apply, indicatorVec_apply]
    rw [Finset.sum_eq_single x (fun z _ hzx ↦ by simp [hzx.symm]) (by simp)]
    by_cases hx : x ∈ T <;> simp only [hx, ↓reduceIte, mul_one, mul_zero]
  have h3 : (allOnesSubmatrix I * diagIndicator T).trace = ((I ∩ T).card : ℝ) := by
    rw [← sum_indicatorVec_mul I T]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, diagIndicator_def, Matrix.diagonal_apply,
      allOnesSubmatrix_apply, indicatorVec_apply]
    rw [Finset.sum_eq_single x (fun z _ hzx ↦ by simp [hzx]) (by simp)]
    by_cases hx : x ∈ I <;> simp only [hx, ↓reduceIte, one_mul, zero_mul]
  have h4 : (allOnesSubmatrix I * allOnesSubmatrix T).trace = ((I ∩ T).card : ℝ) ^ 2 := by
    have hexpand : (allOnesSubmatrix I * allOnesSubmatrix T).trace =
        (∑ x : X, indicatorVec I x * indicatorVec T x) *
          (∑ z : X, indicatorVec I z * indicatorVec T z) := by
      simp only [Matrix.trace, Matrix.diag_apply]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      simp only [allOnesSubmatrix, Matrix.of_apply]
      ring
    rw [hexpand, sum_indicatorVec_mul, sq]
  have hPD : (projDiff I * projDiff T).trace = ((I ∩ T).card : ℝ) -
      ((I ∩ T).card : ℝ) * (T.card : ℝ)⁻¹ - ((I ∩ T).card : ℝ) * (I.card : ℝ)⁻¹ +
      (I.card : ℝ)⁻¹ * (T.card : ℝ)⁻¹ * ((I ∩ T).card : ℝ) ^ 2 := by
    simp only [projDiff_def, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, h1, h2, h3, h4]
    ring
  rw [hQ, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, trace_allOnesMatrix,
    inv_mul_cancel₀ hm, hPD, overlapDefect_def]
  have hIs : ((I \ T).card : ℝ) = (I.card : ℝ) - ((I ∩ T).card : ℝ) := by
    have h := Finset.card_sdiff_add_card_inter I T
    exact eq_sub_of_add_eq (by exact_mod_cast h)
  have hTs : ((T \ I).card : ℝ) = (T.card : ℝ) - ((I ∩ T).card : ℝ) := by
    have h := Finset.card_sdiff_add_card_inter T I
    rw [Finset.inter_comm] at h
    exact eq_sub_of_add_eq (by exact_mod_cast h)
  rw [hIs, hTs, Nat.cast_mul]
  field_simp
  ring

/-- Overlap lower bound `|I ∩ T| ≤ (projQ I * projQ T).trace` for nonempty `I, T`. -/
theorem card_inter_le_trace_projQ_mul_projQ {X : Type*} [Fintype X] [DecidableEq X]
    {I T : Finset X} (hI : I.Nonempty) (hT : T.Nonempty) :
    ((I ∩ T).card : ℝ) ≤ (projQ I * projQ T).trace := by
  rw [trace_projQ_mul_projQ hI hT]
  exact le_add_of_nonneg_right (overlapDefect_nonneg I T)

/-- Equality holds in `|I ∩ T| ≤ (projQ I * projQ T).trace` iff `I` and `T` are comparable. -/
theorem trace_projQ_mul_projQ_eq_iff {X : Type*} [Fintype X] [DecidableEq X]
    {I T : Finset X} (hI : I.Nonempty) (hT : T.Nonempty) :
    (projQ I * projQ T).trace = ((I ∩ T).card : ℝ) ↔ I ⊆ T ∨ T ⊆ I := by
  rw [trace_projQ_mul_projQ hI hT, add_eq_left, overlapDefect_eq_zero_iff hI hT]

end ProjQAndOverlap

end Papers.arxiv_2603_17997
