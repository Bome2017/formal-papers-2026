module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. D. Johnson, R. N. Mohapatra, Shankhadeep
   Mondal, "Inequalities for Pairs of Measure Spaces and Applications", arXiv:2603.06241,
   https://arxiv.org/abs/2603.06241. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Multiset.Count
public import Mathlib.LinearAlgebra.Matrix.Defs

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Measure.Count
import Papers.arxiv_2603_06241.ProductMeasureInequality

/-!
# Discrete Matrix Inequalities, Uniform Multiset Hypergraphs, and Counting-Measure Instantiation

This module formalizes edge-indexed multiset hypergraphs
(`Papers.arxiv_2603_06241.MultisetHypergraph`), their vertex-edge incidence matrices, uniformity,
degrees, regularity, and average degrees; the constant-column-sum and weighted matrix Jensen
inequalities; the resulting inequalities for uniform multiset hypergraphs (including the
geometric-mean and power-mean bounds); and the counting-measure instantiation of
`Papers.arxiv_2603_06241.productKernel_jensen_ineq` and
`Papers.arxiv_2603_06241.productKernel_jensen_eq_iff`.

## Main declarations

* `Papers.arxiv_2603_06241.MultisetHypergraph`,
  `Papers.arxiv_2603_06241.MultisetHypergraph.multiplicity`,
  `Papers.arxiv_2603_06241.MultisetHypergraph.multiplicity_def`,
  `Papers.arxiv_2603_06241.MultisetHypergraph.incidenceMatrix`,
  `Papers.arxiv_2603_06241.MultisetHypergraph.incidenceMatrix_def`,
  `Papers.arxiv_2603_06241.MultisetHypergraph.IsUniform`,
  `Papers.arxiv_2603_06241.MultisetHypergraph.isUniform_def`,
  `Papers.arxiv_2603_06241.MultisetHypergraph.sum_incidenceMatrix_col_eq`,
  `Papers.arxiv_2603_06241.MultisetHypergraph.degree`,
  `Papers.arxiv_2603_06241.MultisetHypergraph.degree_def`,
  `Papers.arxiv_2603_06241.MultisetHypergraph.HasNoIsolatedVertices`,
  `Papers.arxiv_2603_06241.MultisetHypergraph.hasNoIsolatedVertices_def`,
  `Papers.arxiv_2603_06241.MultisetHypergraph.IsRegular`,
  `Papers.arxiv_2603_06241.MultisetHypergraph.isRegular_def`,
  `Papers.arxiv_2603_06241.MultisetHypergraph.avgDegree`,
  `Papers.arxiv_2603_06241.MultisetHypergraph.avgDegree_def`,
  `Papers.arxiv_2603_06241.MultisetHypergraph.avgDegree_eq_sum_card`,
  `Papers.arxiv_2603_06241.MultisetHypergraph.avgDegree_eq_of_isUniform`: multiset hypergraph
  carrier and combinatorial incidence APIs.
* `Papers.arxiv_2603_06241.witnessHypergraph3`,
  `Papers.arxiv_2603_06241.witnessHypergraph3_multiplicity_zero_zero`,
  `Papers.arxiv_2603_06241.witnessHypergraph3_isUniform`,
  `Papers.arxiv_2603_06241.witnessHypergraph3_hasNoIsolatedVertices`,
  `Papers.arxiv_2603_06241.witnessHypergraph3_not_isRegular`,
  `Papers.arxiv_2603_06241.witnessHypergraph3_strict_log_ineq`: concrete non-regular `3`-uniform
  multiset hypergraph witness with repeated vertex multiplicity.
* `Papers.arxiv_2603_06241.matrix_constColSum_avg_eq`,
  `Papers.arxiv_2603_06241.matrix_constColSum_ineq`,
  `Papers.arxiv_2603_06241.matrix_constColSum_eq_iff`: constant-column-sum matrix Jensen
  inequality and strict-convexity equality characterization.
* `Papers.arxiv_2603_06241.MultisetHypergraph.isUniform_φ_ineq`,
  `Papers.arxiv_2603_06241.MultisetHypergraph.isUniform_φ_eq_iff_isRegular`,
  `Papers.arxiv_2603_06241.MultisetHypergraph.isUniform_log_geomMean_ineq`,
  `Papers.arxiv_2603_06241.MultisetHypergraph.isUniform_log_geomMean_eq_iff_isRegular`,
  `Papers.arxiv_2603_06241.MultisetHypergraph.isUniform_rpow_ineq`,
  `Papers.arxiv_2603_06241.avg_rpow_add_one_ineq`: uniform hypergraph inequalities for general
  convex `t ↦ t * φ t`, `φ = Real.log`, and `φ(t) = t ^ s`.
* `Papers.arxiv_2603_06241.matrix_weighted_constColSum_ineq`,
  `Papers.arxiv_2603_06241.matrix_weighted_constColSum_eq_of_strictConvex`,
  `Papers.arxiv_2603_06241.matrix_weighted_constColSum_eq_iff`: edge-weighted constant-column-sum
  matrix Jensen inequality and strict-convexity equality characterization.
* `Papers.arxiv_2603_06241.productKernel_discrete_counting_ineq`,
  `Papers.arxiv_2603_06241.productKernel_discrete_counting_eq_iff`: discrete counting-measure
  specialization of `Papers.arxiv_2603_06241.productKernel_jensen_ineq` and
  `Papers.arxiv_2603_06241.productKernel_jensen_eq_iff`.

## Source correspondence

* `new_main.tex`:
  - Section 1 multiset hypergraph definitions and identities (lines 66–81):
    `Papers.arxiv_2603_06241.MultisetHypergraph` through
    `Papers.arxiv_2603_06241.MultisetHypergraph.avgDegree_eq_of_isUniform`, and
    `Papers.arxiv_2603_06241.witnessHypergraph3`.
  - `\label{t1}`: `Papers.arxiv_2603_06241.matrix_constColSum_avg_eq`,
    `Papers.arxiv_2603_06241.matrix_constColSum_ineq`, and
    `Papers.arxiv_2603_06241.matrix_constColSum_eq_iff`.
  - Section 1 uniform hypergraph inequalities (`L98–112`, retaining the factor `k` in
    `(k : ℝ) * φ H.avgDegree` from Theorem `\ref{t1}` where the prose summary on `L98` omits
    `k` before `\varphi(\bar d)`):
    `Papers.arxiv_2603_06241.MultisetHypergraph.isUniform_φ_ineq`,
    `Papers.arxiv_2603_06241.MultisetHypergraph.isUniform_φ_eq_iff_isRegular`,
    `Papers.arxiv_2603_06241.MultisetHypergraph.isUniform_log_geomMean_ineq`,
    `Papers.arxiv_2603_06241.MultisetHypergraph.isUniform_log_geomMean_eq_iff_isRegular`,
    `Papers.arxiv_2603_06241.MultisetHypergraph.isUniform_rpow_ineq`, and
    `Papers.arxiv_2603_06241.avg_rpow_add_one_ineq`.
  - `\label{t2}`: `Papers.arxiv_2603_06241.matrix_weighted_constColSum_ineq`,
    `Papers.arxiv_2603_06241.matrix_weighted_constColSum_eq_of_strictConvex`, and
    `Papers.arxiv_2603_06241.matrix_weighted_constColSum_eq_iff`.
  - `\label{cor:discrete}`: `Papers.arxiv_2603_06241.productKernel_discrete_counting_ineq` and
    `Papers.arxiv_2603_06241.productKernel_discrete_counting_eq_iff`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_06241

open Filter MeasureTheory

section MultisetHypergraph

/-- An edge-indexed multiset hypergraph over vertex type `V` and edge-index type `E`.
Each edge index `e : E` maps to a `Multiset V`, allowing both repeated edges (`e₁ ≠ e₂` with
`edge e₁ = edge e₂`) and repeated vertex occurrences on an edge. -/
@[ext]
structure MultisetHypergraph (V E : Type*) where
  /-- The multiset of vertices appearing on edge `e` (with multiplicity). -/
  edge : E → Multiset V

namespace MultisetHypergraph

variable {V E : Type*}

/-- The multiplicity `M(v, e)` of vertex `v` on edge `e` of `H`. -/
def multiplicity [DecidableEq V] (H : MultisetHypergraph V E) (v : V) (e : E) : ℕ :=
  (H.edge e).count v

/-- Definitional unfolding of
`Papers.arxiv_2603_06241.MultisetHypergraph.multiplicity`. -/
theorem multiplicity_def [DecidableEq V] (H : MultisetHypergraph V E) (v : V) (e : E) :
    H.multiplicity v e = (H.edge e).count v := rfl

@[simp]
theorem multiplicity_mk [DecidableEq V] (f : E → Multiset V) (v : V) (e : E) :
    (⟨f⟩ : MultisetHypergraph V E).multiplicity v e = (f e).count v := rfl

@[simp]
theorem multiplicity_pos_iff_mem [DecidableEq V] (H : MultisetHypergraph V E) (v : V) (e : E) :
    0 < H.multiplicity v e ↔ v ∈ H.edge e := by
  simp only [multiplicity_def, Multiset.count_pos]

@[simp]
theorem sum_multiplicity_eq_card [DecidableEq V] [Fintype V]
    (H : MultisetHypergraph V E) (e : E) :
    ∑ v : V, H.multiplicity v e = (H.edge e).card := by
  simp [multiplicity_def]

/-- The vertex-edge incidence matrix `M(v, e)` of `H` over `ℝ`. -/
def incidenceMatrix [DecidableEq V] (H : MultisetHypergraph V E) : Matrix V E ℝ :=
  Matrix.of fun v e ↦ (H.multiplicity v e : ℝ)

/-- Definitional unfolding of
`Papers.arxiv_2603_06241.MultisetHypergraph.incidenceMatrix`. -/
theorem incidenceMatrix_def [DecidableEq V] (H : MultisetHypergraph V E) :
    H.incidenceMatrix = Matrix.of (fun v e ↦ (H.multiplicity v e : ℝ)) := rfl

@[simp]
theorem incidenceMatrix_apply [DecidableEq V] (H : MultisetHypergraph V E) (v : V) (e : E) :
    H.incidenceMatrix v e = (H.multiplicity v e : ℝ) := rfl

/-- A multiset hypergraph `H` is `k`-uniform if every edge has multiset cardinality `k`. -/
def IsUniform (H : MultisetHypergraph V E) (k : ℕ) : Prop :=
  ∀ e : E, (H.edge e).card = k

/-- Definitional unfolding of `Papers.arxiv_2603_06241.MultisetHypergraph.IsUniform`. -/
theorem isUniform_def (H : MultisetHypergraph V E) (k : ℕ) :
    H.IsUniform k ↔ ∀ e : E, (H.edge e).card = k := Iff.rfl

/-- Every column of the incidence matrix of a `k`-uniform multiset hypergraph sums to `k`. -/
theorem sum_incidenceMatrix_col_eq [DecidableEq V] [Fintype V]
    {H : MultisetHypergraph V E} {k : ℕ} (hH : H.IsUniform k) (e : E) :
    ∑ v : V, H.incidenceMatrix v e = (k : ℝ) := by
  simp only [incidenceMatrix_apply]
  norm_cast
  rw [sum_multiplicity_eq_card, hH e]

/-- The degree (valence) `d(v)` of a vertex `v`, summing multiplicities over all edges. -/
def degree [DecidableEq V] [Fintype E] (H : MultisetHypergraph V E) (v : V) : ℕ :=
  ∑ e : E, H.multiplicity v e

/-- Definitional unfolding of `Papers.arxiv_2603_06241.MultisetHypergraph.degree`. -/
theorem degree_def [DecidableEq V] [Fintype E] (H : MultisetHypergraph V E) (v : V) :
    H.degree v = ∑ e : E, H.multiplicity v e := rfl

@[simp]
theorem degree_mk [DecidableEq V] [Fintype E] (f : E → Multiset V) (v : V) :
    (⟨f⟩ : MultisetHypergraph V E).degree v = ∑ e : E, (f e).count v := rfl

theorem sum_incidenceMatrix_row_eq [DecidableEq V] [Fintype E]
    (H : MultisetHypergraph V E) (v : V) :
    ∑ e : E, H.incidenceMatrix v e = (H.degree v : ℝ) := by
  simp only [incidenceMatrix_apply, degree_def]
  norm_cast

/-- `H` has no isolated vertices if every vertex has positive degree. -/
def HasNoIsolatedVertices [DecidableEq V] [Fintype E] (H : MultisetHypergraph V E) : Prop :=
  ∀ v : V, 0 < H.degree v

/-- Definitional unfolding of
`Papers.arxiv_2603_06241.MultisetHypergraph.HasNoIsolatedVertices`. -/
theorem hasNoIsolatedVertices_def [DecidableEq V] [Fintype E] (H : MultisetHypergraph V E) :
    H.HasNoIsolatedVertices ↔ ∀ v : V, 0 < H.degree v := Iff.rfl

theorem hasNoIsolatedVertices_iff_exists_pos_multiplicity [DecidableEq V] [Fintype E]
    (H : MultisetHypergraph V E) :
    H.HasNoIsolatedVertices ↔ ∀ v : V, ∃ e : E, 0 < H.multiplicity v e := by
  simp only [hasNoIsolatedVertices_def, degree_def, Finset.sum_pos_iff, Finset.mem_univ,
    true_and]

/-- A multiset hypergraph `H` is regular if all vertices have the same degree. -/
def IsRegular [DecidableEq V] [Fintype E] (H : MultisetHypergraph V E) : Prop :=
  ∀ u v : V, H.degree u = H.degree v

/-- Definitional unfolding of `Papers.arxiv_2603_06241.MultisetHypergraph.IsRegular`. -/
theorem isRegular_def [DecidableEq V] [Fintype E] (H : MultisetHypergraph V E) :
    H.IsRegular ↔ ∀ u v : V, H.degree u = H.degree v := Iff.rfl

/-- The average vertex degree `|V|⁻¹ ∑ v, d(v)` of `H`. -/
noncomputable def avgDegree [DecidableEq V] [Fintype V] [Fintype E]
    (H : MultisetHypergraph V E) : ℝ :=
  ((∑ v : V, H.degree v : ℕ) : ℝ) / (Fintype.card V : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2603_06241.MultisetHypergraph.avgDegree`. -/
theorem avgDegree_def [DecidableEq V] [Fintype V] [Fintype E]
    (H : MultisetHypergraph V E) :
    H.avgDegree = ((∑ v : V, H.degree v : ℕ) : ℝ) / (Fintype.card V : ℝ) := rfl

/-- Average degree as `|V|⁻¹` times the sum over edges of column sums of `H.incidenceMatrix`. -/
theorem avgDegree_eq_sum_card [DecidableEq V] [Fintype V] [Fintype E]
    (H : MultisetHypergraph V E) :
    H.avgDegree = (Fintype.card V : ℝ)⁻¹ * ∑ e : E, ∑ v : V, H.incidenceMatrix v e := by
  rw [avgDegree_def, div_eq_inv_mul]
  congr 1
  rw [Finset.sum_comm]
  simp only [incidenceMatrix_apply, degree_def]
  push_cast
  rfl

/-- For a `k`-uniform multiset hypergraph, the average degree equals `k * |E| / |V|`. -/
theorem avgDegree_eq_of_isUniform [DecidableEq V] [Fintype V] [Fintype E]
    {H : MultisetHypergraph V E} {k : ℕ} (hH : H.IsUniform k) :
    H.avgDegree = (k : ℝ) * (Fintype.card E : ℝ) / (Fintype.card V : ℝ) := by
  rw [avgDegree_def]
  congr 1
  have hsum : ∑ v : V, H.degree v = Fintype.card E * k := by
    simp only [degree_def]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun e _ ↦ by rw [sum_multiplicity_eq_card, hH e]]
    simp [Finset.sum_const, smul_eq_mul]
  rw [hsum]
  push_cast
  ring

end MultisetHypergraph

/-- Concrete non-degenerate `3`-uniform multiset hypergraph witness on `Fin 3` with `2` edges:
edge `0` is `{0, 0, 1}` (repeating vertex `0`), and edge `1` is `{0, 1, 2}`. -/
def witnessHypergraph3 : MultisetHypergraph (Fin 3) (Fin 2) where
  edge e := if e = 0 then {0, 0, 1} else {0, 1, 2}

/-- Vertex `0` appears with multiplicity `2` on edge `0` of `witnessHypergraph3`. -/
theorem witnessHypergraph3_multiplicity_zero_zero :
    witnessHypergraph3.multiplicity 0 0 = 2 := by
  decide

/-- `witnessHypergraph3` is `3`-uniform. -/
theorem witnessHypergraph3_isUniform : witnessHypergraph3.IsUniform 3 := by
  intro e
  fin_cases e <;> decide

/-- `witnessHypergraph3` has no isolated vertices. -/
theorem witnessHypergraph3_hasNoIsolatedVertices :
    witnessHypergraph3.HasNoIsolatedVertices := by
  intro v
  fin_cases v <;> decide

/-- `witnessHypergraph3` is not regular (`degree 0 = 3 ≠ 1 = degree 2`). -/
theorem witnessHypergraph3_not_isRegular : ¬ witnessHypergraph3.IsRegular := by
  intro hreg
  have h02 := hreg 0 2
  revert h02
  decide

end MultisetHypergraph

section MatrixHelpers

private lemma forall_eq_avg_iff_pairwise_eq {p : ℕ} (hp : 0 < p) (d : Fin p → ℝ) :
    (∀ i : Fin p, d i = (p : ℝ)⁻¹ * ∑ k : Fin p, d k) ↔
      ∀ i₁ i₂ : Fin p, d i₁ = d i₂ := by
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  constructor
  · intro h i₁ i₂
    rw [h i₁, h i₂]
  · intro h i
    have hconst : ∀ k : Fin p, d k = d i := fun k ↦ h k i
    simp_rw [hconst, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hp_ne, one_mul]

private lemma const_avg_jensen_mul {p : ℕ} (hp : 0 < p) {d : Fin p → ℝ} {I : Set ℝ}
    {φ : ℝ → ℝ} (hd : ∀ i, d i ∈ I) (hf : ConvexOn ℝ I (fun t ↦ t * φ t)) :
    ((p : ℝ)⁻¹ * ∑ i : Fin p, d i) * φ ((p : ℝ)⁻¹ * ∑ i : Fin p, d i) ≤
      (p : ℝ)⁻¹ * ∑ i : Fin p, d i * φ (d i) := by
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  let w : Fin p → ℝ := fun _ ↦ (p : ℝ)⁻¹
  have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin p)), 0 ≤ w i := fun _ _ ↦ by positivity
  have hw1 : ∑ i : Fin p, w i = 1 := by
    simp [w, Finset.sum_const, mul_inv_cancel₀ hp_ne]
  have hjen := hf.map_sum_le hw0 hw1 fun i _ ↦ hd i
  simpa only [w, smul_eq_mul, Finset.mul_sum] using hjen

private lemma const_avg_jensen_mul_eq_iff {p : ℕ} (hp : 0 < p) {d : Fin p → ℝ} {I : Set ℝ}
    {φ : ℝ → ℝ} (hd : ∀ i, d i ∈ I) (hf : StrictConvexOn ℝ I (fun t ↦ t * φ t)) :
    (p : ℝ)⁻¹ * ∑ i : Fin p, d i * φ (d i) =
      ((p : ℝ)⁻¹ * ∑ i : Fin p, d i) * φ ((p : ℝ)⁻¹ * ∑ i, d i) ↔
      ∀ i₁ i₂ : Fin p, d i₁ = d i₂ := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  let w : Fin p → ℝ := fun _ ↦ (p : ℝ)⁻¹
  have hw_pos : ∀ i ∈ (Finset.univ : Finset (Fin p)), 0 < w i := fun _ _ ↦ by positivity
  have hw1 : ∑ i : Fin p, w i = 1 := by
    simp [w, Finset.sum_const, mul_inv_cancel₀ hp_pos.ne']
  have heq_iff := hf.map_sum_eq_iff hw_pos hw1 fun i _ ↦ hd i
  simp only [w, smul_eq_mul, ← Finset.mul_sum, Finset.mem_univ, forall_true_left] at heq_iff
  rw [eq_comm, heq_iff]
  exact forall_eq_avg_iff_pairwise_eq hp d

private lemma matrix_weighted_constColSum_avg_eq {p q : ℕ} (hp : 0 < p)
    (M : Matrix (Fin p) (Fin q) ℝ) (c : ℝ) (hc : ∀ j, ∑ i, M i j = c) (x : Fin q → ℝ) :
    (p : ℝ)⁻¹ * ∑ i, ∑ j, M i j * x j = (∑ j, x j) * c / (p : ℝ) := by
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  refine eq_div_of_mul_eq hp_ne ?_
  rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hp_ne, one_mul, Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hc]
  rw [← Finset.mul_sum, mul_comm]

end MatrixHelpers

section Theorem1_1

/-- Mean row-sum identity for a matrix `M` with constant column sum `c`:
`p⁻¹ * ∑ i, ∑ j, M i j = q * c / p`. -/
theorem matrix_constColSum_avg_eq {p q : ℕ} (hp : 0 < p)
    (M : Matrix (Fin p) (Fin q) ℝ) (c : ℝ) (hc : ∀ j, ∑ i, M i j = c) :
    (p : ℝ)⁻¹ * ∑ i, ∑ j, M i j = (q : ℝ) * c / (p : ℝ) := by
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  refine eq_div_of_mul_eq hp_ne ?_
  rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hp_ne, one_mul,
    Finset.sum_comm (f := fun i j ↦ M i j)]
  simp [hc]

private lemma matrix_constColSum_lhs_scaled {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (M : Matrix (Fin p) (Fin q) ℝ) (c : ℝ) (hc : ∀ j, ∑ i, M i j = c) (φ : ℝ → ℝ) :
    c * φ ((p : ℝ)⁻¹ * ∑ i, ∑ j, M i j) =
      ((p : ℝ) / (q : ℝ)) *
        (((p : ℝ)⁻¹ * ∑ i, ∑ j, M i j) * φ ((p : ℝ)⁻¹ * ∑ i, ∑ j, M i j)) := by
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [← mul_assoc]
  congr 1
  rw [matrix_constColSum_avg_eq hp M c hc]
  field_simp [hp_ne, hq_ne]

private lemma matrix_constColSum_rhs_scaled {p q : ℕ} (hp : 0 < p)
    (M : Matrix (Fin p) (Fin q) ℝ) (φ : ℝ → ℝ) :
    (q : ℝ)⁻¹ * ∑ j, ∑ i, M i j * φ (∑ k, M i k) =
      ((p : ℝ) / (q : ℝ)) *
        ((p : ℝ)⁻¹ * ∑ i, (∑ j, M i j) * φ (∑ k, M i k)) := by
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [← mul_assoc]
  have hscale : ((p : ℝ) / (q : ℝ)) * (p : ℝ)⁻¹ = (q : ℝ)⁻¹ := by
    field_simp [hp_ne]
  rw [hscale]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm

/-- Constant-column-sum matrix Jensen inequality: if every column of `M` sums to `c`, each
row sum `d_i = ∑ j, M i j` lies in `I`, and `t ↦ t * φ t` is convex on `I`, then
`c * φ (p⁻¹ ∑ i, d_i) ≤ q⁻¹ ∑ j, ∑ i, M i j * φ (d_i)`. -/
theorem matrix_constColSum_ineq {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (M : Matrix (Fin p) (Fin q) ℝ) (c : ℝ) (hc : ∀ j, ∑ i, M i j = c)
    (I : Set ℝ) (φ : ℝ → ℝ) (hd : ∀ i, (∑ j, M i j) ∈ I)
    (hf : ConvexOn ℝ I (fun t ↦ t * φ t)) :
    c * φ ((p : ℝ)⁻¹ * ∑ i, ∑ j, M i j) ≤
      (q : ℝ)⁻¹ * ∑ j, ∑ i, M i j * φ (∑ k, M i k) := by
  have hjen := const_avg_jensen_mul hp hd hf
  have hscale_nn : 0 ≤ (p : ℝ) / (q : ℝ) := by positivity
  rw [matrix_constColSum_lhs_scaled hp hq M c hc φ, matrix_constColSum_rhs_scaled hp M φ]
  exact mul_le_mul_of_nonneg_left hjen hscale_nn

/-- Strict-convexity equality characterization for the constant-column-sum matrix Jensen
inequality: when `t ↦ t * φ t` is strictly convex on `I`, equality holds if and only if all row
sums `∑ j, M i j` are equal. -/
theorem matrix_constColSum_eq_iff {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (M : Matrix (Fin p) (Fin q) ℝ) (c : ℝ) (hc : ∀ j, ∑ i, M i j = c)
    (I : Set ℝ) (φ : ℝ → ℝ) (hd : ∀ i, (∑ j, M i j) ∈ I)
    (hf : StrictConvexOn ℝ I (fun t ↦ t * φ t)) :
    (q : ℝ)⁻¹ * ∑ j, ∑ i, M i j * φ (∑ k, M i k) =
      c * φ ((p : ℝ)⁻¹ * ∑ i, ∑ j, M i j) ↔
      ∀ i₁ i₂ : Fin p, (∑ j, M i₁ j) = ∑ j, M i₂ j := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hscale_ne : (p : ℝ) / (q : ℝ) ≠ 0 := (div_pos hp_pos hq_pos).ne'
  rw [matrix_constColSum_lhs_scaled hp hq M c hc φ, matrix_constColSum_rhs_scaled hp M φ,
    mul_right_inj' hscale_ne]
  exact const_avg_jensen_mul_eq_iff hp hd hf

end Theorem1_1

section HypergraphInequalities

namespace MultisetHypergraph

variable {V E : Type*}

private lemma sum_incidenceMatrix_col_fin [DecidableEq V] [Fintype V] [Fintype E]
    {H : MultisetHypergraph V E} {k : ℕ} (hH : H.IsUniform k)
    (eV : V ≃ Fin (Fintype.card V)) (eE : E ≃ Fin (Fintype.card E))
    (j : Fin (Fintype.card E)) :
    ∑ i : Fin (Fintype.card V), H.incidenceMatrix (eV.symm i) (eE.symm j) = (k : ℝ) := by
  rw [Equiv.sum_comp eV.symm (fun v ↦ H.incidenceMatrix v (eE.symm j))]
  exact sum_incidenceMatrix_col_eq hH (eE.symm j)

private lemma sum_incidenceMatrix_row_fin [DecidableEq V] [Fintype E]
    (H : MultisetHypergraph V E)
    (eE : E ≃ Fin (Fintype.card E)) (v : V) :
    ∑ j : Fin (Fintype.card E), H.incidenceMatrix v (eE.symm j) = (H.degree v : ℝ) := by
  rw [Equiv.sum_comp eE.symm (fun e ↦ H.incidenceMatrix v e)]
  exact sum_incidenceMatrix_row_eq H v

private lemma avgDegree_eq_matrix_avg [DecidableEq V] [Fintype V] [Fintype E]
    (H : MultisetHypergraph V E)
    (eV : V ≃ Fin (Fintype.card V)) (eE : E ≃ Fin (Fintype.card E)) :
    (Fintype.card V : ℝ)⁻¹ *
        ∑ i : Fin (Fintype.card V), ∑ j : Fin (Fintype.card E),
          H.incidenceMatrix (eV.symm i) (eE.symm j) =
      H.avgDegree := by
  simp_rw [sum_incidenceMatrix_row_fin H eE]
  rw [Equiv.sum_comp eV.symm (fun v ↦ (H.degree v : ℝ)), avgDegree_def, div_eq_inv_mul]
  push_cast
  rfl

private lemma doubleSum_incidenceMatrix_eq [DecidableEq V] [Fintype V] [Fintype E]
    (H : MultisetHypergraph V E)
    (eV : V ≃ Fin (Fintype.card V)) (eE : E ≃ Fin (Fintype.card E)) (φ : ℝ → ℝ) :
    ∑ j : Fin (Fintype.card E), ∑ i : Fin (Fintype.card V),
        H.incidenceMatrix (eV.symm i) (eE.symm j) *
          φ (∑ k : Fin (Fintype.card E), H.incidenceMatrix (eV.symm i) (eE.symm k)) =
      ∑ e : E, ∑ v : V, (H.multiplicity v e : ℝ) * φ (H.degree v : ℝ) := by
  simp_rw [sum_incidenceMatrix_row_fin H eE]
  rw [Equiv.sum_comp eE.symm
    (fun e ↦ ∑ i : Fin (Fintype.card V),
      H.incidenceMatrix (eV.symm i) e * φ (H.degree (eV.symm i) : ℝ))]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Equiv.sum_comp eV.symm (fun v ↦ H.incidenceMatrix v e * φ (H.degree v : ℝ))]
  simp only [incidenceMatrix_apply]

/-- General convex inequality for a `k`-uniform multiset hypergraph: if `t ↦ t * φ t` is convex on
an interval `I` containing all vertex degrees, then
`k * φ H.avgDegree ≤ |E|⁻¹ ∑ e, ∑ v, M(v, e) * φ (d(v))`. -/
theorem isUniform_φ_ineq [DecidableEq V] [Fintype V] [Fintype E] [Nonempty V] [Nonempty E]
    {H : MultisetHypergraph V E} {k : ℕ} (hH : H.IsUniform k)
    (I : Set ℝ) (φ : ℝ → ℝ) (hd : ∀ v : V, (H.degree v : ℝ) ∈ I)
    (hf : ConvexOn ℝ I (fun t ↦ t * φ t)) :
    (k : ℝ) * φ H.avgDegree ≤
      (Fintype.card E : ℝ)⁻¹ * ∑ e : E, ∑ v : V, (H.multiplicity v e : ℝ) * φ (H.degree v : ℝ) := by
  let eV := Fintype.equivFin V
  let eE := Fintype.equivFin E
  let M : Matrix (Fin (Fintype.card V)) (Fin (Fintype.card E)) ℝ :=
    Matrix.of fun i j ↦ H.incidenceMatrix (eV.symm i) (eE.symm j)
  have hc : ∀ j, ∑ i, M i j = (k : ℝ) := fun j ↦ sum_incidenceMatrix_col_fin hH eV eE j
  have hdM : ∀ i, (∑ j, M i j) ∈ I := fun i ↦ by
    simpa only [M, Matrix.of_apply, sum_incidenceMatrix_row_fin H eE] using hd (eV.symm i)
  have hineq := matrix_constColSum_ineq (Fintype.card_pos (α := V)) (Fintype.card_pos (α := E))
    M (k : ℝ) hc I φ hdM hf
  simpa only [M, Matrix.of_apply, avgDegree_eq_matrix_avg H eV eE,
    doubleSum_incidenceMatrix_eq H eV eE φ] using hineq

/-- Equality characterization for
`Papers.arxiv_2603_06241.MultisetHypergraph.isUniform_φ_ineq`: when `t ↦ t * φ t` is strictly
convex on `I`, equality holds if and only if `H` is regular. -/
theorem isUniform_φ_eq_iff_isRegular [DecidableEq V] [Fintype V] [Fintype E]
    [Nonempty V] [Nonempty E] {H : MultisetHypergraph V E} {k : ℕ} (hH : H.IsUniform k)
    (I : Set ℝ) (φ : ℝ → ℝ) (hd : ∀ v : V, (H.degree v : ℝ) ∈ I)
    (hf : StrictConvexOn ℝ I (fun t ↦ t * φ t)) :
    (Fintype.card E : ℝ)⁻¹ * ∑ e : E, ∑ v : V, (H.multiplicity v e : ℝ) * φ (H.degree v : ℝ) =
      (k : ℝ) * φ H.avgDegree ↔ H.IsRegular := by
  let eV := Fintype.equivFin V
  let eE := Fintype.equivFin E
  let M : Matrix (Fin (Fintype.card V)) (Fin (Fintype.card E)) ℝ :=
    Matrix.of fun i j ↦ H.incidenceMatrix (eV.symm i) (eE.symm j)
  have hc : ∀ j, ∑ i, M i j = (k : ℝ) := fun j ↦ sum_incidenceMatrix_col_fin hH eV eE j
  have hdM : ∀ i, (∑ j, M i j) ∈ I := fun i ↦ by
    simpa only [M, Matrix.of_apply, sum_incidenceMatrix_row_fin H eE] using hd (eV.symm i)
  have heq := matrix_constColSum_eq_iff (Fintype.card_pos (α := V)) (Fintype.card_pos (α := E))
    M (k : ℝ) hc I φ hdM hf
  simp only [M, Matrix.of_apply] at heq
  rw [avgDegree_eq_matrix_avg H eV eE, doubleSum_incidenceMatrix_eq H eV eE φ] at heq
  simp only [sum_incidenceMatrix_row_fin H eE, Nat.cast_inj] at heq
  rw [heq, isRegular_def]
  constructor
  · intro h u v
    simpa only [Equiv.symm_apply_apply] using h (eV u) (eV v)
  · intro h i₁ i₂
    exact h (eV.symm i₁) (eV.symm i₂)

private lemma avgDegree_pos [DecidableEq V] [Fintype V] [Fintype E] [Nonempty V]
    {H : MultisetHypergraph V E} (hiso : H.HasNoIsolatedVertices) :
    0 < H.avgDegree := by
  rw [avgDegree_def]
  have hsum_pos : 0 < ∑ v : V, H.degree v :=
    Finset.sum_pos (fun v _ ↦ hiso v) Finset.univ_nonempty
  have hcard_pos : 0 < Fintype.card V := Fintype.card_pos
  positivity

private lemma geomMean_pos [DecidableEq V] [Fintype V] [Fintype E]
    {H : MultisetHypergraph V E} (k : ℕ) (hiso : H.HasNoIsolatedVertices) :
    0 < (∏ j : E, (∏ i : V, (H.degree i : ℝ) ^ (H.multiplicity i j : ℝ)) ^ ((k : ℝ)⁻¹)) ^
      ((Fintype.card E : ℝ)⁻¹) := by
  refine Real.rpow_pos_of_pos (Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos ?_ _) _
  exact Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hiso i)) _

private lemma log_geomMean_eq [DecidableEq V] [Fintype V] [Fintype E]
    {H : MultisetHypergraph V E} (k : ℕ) (hiso : H.HasNoIsolatedVertices) :
    Real.log ((∏ j : E, (∏ i : V, (H.degree i : ℝ) ^ (H.multiplicity i j : ℝ)) ^
        ((k : ℝ)⁻¹)) ^ ((Fintype.card E : ℝ)⁻¹)) =
      (k : ℝ)⁻¹ * ((Fintype.card E : ℝ)⁻¹ *
        ∑ j : E, ∑ i : V, (H.multiplicity i j : ℝ) * Real.log (H.degree i : ℝ)) := by
  have h_edge_pos : ∀ j : E,
      0 < ∏ i : V, (H.degree i : ℝ) ^ (H.multiplicity i j : ℝ) := fun j ↦
    Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hiso i)) _
  have h_prod_pos :
      0 < ∏ j : E, (∏ i : V, (H.degree i : ℝ) ^ (H.multiplicity i j : ℝ)) ^ ((k : ℝ)⁻¹) :=
    Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (h_edge_pos j) _
  rw [Real.log_rpow h_prod_pos,
    Real.log_prod fun j _ ↦ (Real.rpow_pos_of_pos (h_edge_pos j) _).ne']
  have h_sum : ∑ j : E, Real.log ((∏ i : V, (H.degree i : ℝ) ^ (H.multiplicity i j : ℝ)) ^
        ((k : ℝ)⁻¹)) =
      (k : ℝ)⁻¹ * ∑ j : E, ∑ i : V, (H.multiplicity i j : ℝ) * Real.log (H.degree i : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.log_rpow (h_edge_pos j),
      Real.log_prod fun i _ ↦ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hiso i)) _).ne']
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Real.log_rpow (Nat.cast_pos.mpr (hiso i)) _
  rw [h_sum, mul_left_comm]

/-- Logarithmic geometric-mean inequality for a `k`-uniform multiset hypergraph (`k > 0`) without
isolated vertices: the average vertex degree is bounded above by the geometric mean over edges of
the edge-wise geometric means of vertex degrees. -/
theorem isUniform_log_geomMean_ineq [DecidableEq V] [Fintype V] [Fintype E]
    [Nonempty V] [Nonempty E] {H : MultisetHypergraph V E} {k : ℕ}
    (hk : 0 < k) (hH : H.IsUniform k) (hiso : H.HasNoIsolatedVertices) :
    H.avgDegree ≤
      (∏ j : E, (∏ i : V, (H.degree i : ℝ) ^ (H.multiplicity i j : ℝ)) ^ ((k : ℝ)⁻¹)) ^
        ((Fintype.card E : ℝ)⁻¹) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hd_mem : ∀ v : V, (H.degree v : ℝ) ∈ Set.Ioi (0 : ℝ) :=
    fun v ↦ Nat.cast_pos.mpr (hiso v)
  have hf : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t ↦ t * Real.log t) :=
    Real.strictConvexOn_mul_log.convexOn.subset Set.Ioi_subset_Ici_self (convex_Ioi 0)
  have hineq := H.isUniform_φ_ineq hH (Set.Ioi 0) Real.log hd_mem hf
  have hlog_le : Real.log H.avgDegree ≤
      Real.log ((∏ j : E, (∏ i : V, (H.degree i : ℝ) ^ (H.multiplicity i j : ℝ)) ^
        ((k : ℝ)⁻¹)) ^ ((Fintype.card E : ℝ)⁻¹)) := by
    rw [log_geomMean_eq k hiso]
    have hmul := mul_le_mul_of_nonneg_left hineq (inv_nonneg.mpr hk_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hk_pos.ne', one_mul] at hmul
  exact (Real.log_le_log_iff (avgDegree_pos hiso) (geomMean_pos k hiso)).mp hlog_le

/-- Equality characterization for
`Papers.arxiv_2603_06241.MultisetHypergraph.isUniform_log_geomMean_ineq`: equality holds if and
only if `H` is regular. -/
theorem isUniform_log_geomMean_eq_iff_isRegular [DecidableEq V] [Fintype V] [Fintype E]
    [Nonempty V] [Nonempty E] {H : MultisetHypergraph V E} {k : ℕ}
    (hk : 0 < k) (hH : H.IsUniform k) (hiso : H.HasNoIsolatedVertices) :
    (∏ j : E, (∏ i : V, (H.degree i : ℝ) ^ (H.multiplicity i j : ℝ)) ^ ((k : ℝ)⁻¹)) ^
        ((Fintype.card E : ℝ)⁻¹) = H.avgDegree ↔ H.IsRegular := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hd_mem : ∀ v : V, (H.degree v : ℝ) ∈ Set.Ioi (0 : ℝ) :=
    fun v ↦ Nat.cast_pos.mpr (hiso v)
  have hf : StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t ↦ t * Real.log t) :=
    Real.strictConvexOn_mul_log.subset Set.Ioi_subset_Ici_self (convex_Ioi 0)
  have heq_iff := H.isUniform_φ_eq_iff_isRegular hH (Set.Ioi 0) Real.log hd_mem hf
  rw [← heq_iff]
  have hlog_eq :
      (∏ j : E, (∏ i : V, (H.degree i : ℝ) ^ (H.multiplicity i j : ℝ)) ^ ((k : ℝ)⁻¹)) ^
          ((Fintype.card E : ℝ)⁻¹) = H.avgDegree ↔
        Real.log ((∏ j : E, (∏ i : V, (H.degree i : ℝ) ^ (H.multiplicity i j : ℝ)) ^
          ((k : ℝ)⁻¹)) ^ ((Fintype.card E : ℝ)⁻¹)) = Real.log H.avgDegree :=
    (Real.log_injOn_pos.eq_iff (geomMean_pos k hiso) (avgDegree_pos hiso)).symm
  rw [hlog_eq, log_geomMean_eq k hiso]
  constructor
  · intro h
    have hmul := congrArg (fun t ↦ (k : ℝ) * t) h
    rwa [← mul_assoc, mul_inv_cancel₀ hk_pos.ne', one_mul] at hmul
  · intro h
    rw [h, ← mul_assoc, inv_mul_cancel₀ hk_pos.ne', one_mul]

/-- Power-mean inequality for a `k`-uniform multiset hypergraph derived from
`Papers.arxiv_2603_06241.MultisetHypergraph.isUniform_φ_ineq` with `φ(t) = t ^ s` (`s > 0`):
`H.avgDegree ^ (s + 1) ≤ |V|⁻¹ ∑ v, d(v) ^ (s + 1)`. -/
theorem isUniform_rpow_ineq [DecidableEq V] [Fintype V] [Fintype E] [Nonempty V] [Nonempty E]
    {H : MultisetHypergraph V E} {k : ℕ} (hH : H.IsUniform k)
    (hiso : H.HasNoIsolatedVertices) {s : ℝ} (hs : 0 < s) :
    H.avgDegree ^ (s + 1) ≤ (Fintype.card V : ℝ)⁻¹ * ∑ v : V, (H.degree v : ℝ) ^ (s + 1) := by
  have hd_mem : ∀ v : V, (H.degree v : ℝ) ∈ Set.Ioi (0 : ℝ) :=
    fun v ↦ Nat.cast_pos.mpr (hiso v)
  have hf_pow : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ t ^ (s + 1)) :=
    (convexOn_rpow (by linarith : 1 ≤ s + 1)).subset Set.Ioi_subset_Ici_self (convex_Ioi 0)
  have hf : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ t * t ^ s) :=
    hf_pow.congr fun t (ht : 0 < t) ↦ (Real.rpow_add_one ht.ne' s).trans (mul_comm _ _)
  have hineq := H.isUniform_φ_ineq hH (Set.Ioi 0) (fun t ↦ t ^ s) hd_mem hf
  have hV_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hE_pos : (0 : ℝ) < Fintype.card E := Nat.cast_pos.mpr Fintype.card_pos
  have hscale_nn : 0 ≤ (Fintype.card E : ℝ) / (Fintype.card V : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hineq hscale_nn
  have hlhs : ((Fintype.card E : ℝ) / (Fintype.card V : ℝ)) * ((k : ℝ) * H.avgDegree ^ s) =
      H.avgDegree ^ (s + 1) := by
    rw [← mul_assoc]
    have havg : ((Fintype.card E : ℝ) / (Fintype.card V : ℝ)) * (k : ℝ) = H.avgDegree := by
      rw [avgDegree_eq_of_isUniform hH]
      ring
    rw [havg, mul_comm, Real.rpow_add_one (avgDegree_pos hiso).ne' s]
  have hrhs : ((Fintype.card E : ℝ) / (Fintype.card V : ℝ)) *
      ((Fintype.card E : ℝ)⁻¹ *
        ∑ e : E, ∑ v : V, (H.multiplicity v e : ℝ) * (H.degree v : ℝ) ^ s) =
      (Fintype.card V : ℝ)⁻¹ * ∑ v : V, (H.degree v : ℝ) ^ (s + 1) := by
    rw [← mul_assoc]
    have hE_cancel :
        ((Fintype.card E : ℝ) / (Fintype.card V : ℝ)) * (Fintype.card E : ℝ)⁻¹ =
          (Fintype.card V : ℝ)⁻¹ := by
      field_simp [hE_pos.ne']
    rw [hE_cancel]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.sum_mul]
    have hdeg : ∑ e : E, (H.multiplicity v e : ℝ) = (H.degree v : ℝ) := by
      rw [degree_def]
      push_cast
      rfl
    rw [hdeg, mul_comm, Real.rpow_add_one (Nat.cast_pos.mpr (hiso v)).ne' s]
  rwa [hlhs, hrhs] at hmul

end MultisetHypergraph

/-- Strict geometric-mean inequality on the concrete non-regular `3`-uniform multiset hypergraph
`witnessHypergraph3`. -/
theorem witnessHypergraph3_strict_log_ineq :
    witnessHypergraph3.avgDegree <
      (∏ j : Fin 2,
          (∏ i : Fin 3, (witnessHypergraph3.degree i : ℝ) ^
            (witnessHypergraph3.multiplicity i j : ℝ)) ^ ((3 : ℝ)⁻¹)) ^
        ((Fintype.card (Fin 2) : ℝ)⁻¹) := by
  have hk : (0 : ℕ) < 3 := by decide
  refine lt_of_le_of_ne
    (MultisetHypergraph.isUniform_log_geomMean_ineq hk witnessHypergraph3_isUniform
      witnessHypergraph3_hasNoIsolatedVertices) ?_
  intro heq
  exact witnessHypergraph3_not_isRegular
    ((MultisetHypergraph.isUniform_log_geomMean_eq_iff_isRegular hk witnessHypergraph3_isUniform
      witnessHypergraph3_hasNoIsolatedVertices).mp heq.symm)

/-- Direct convexity proof of the `(s + 1)`-power-mean inequality for positive real values:
`(|ι|⁻¹ ∑ i, d i) ^ (s + 1) ≤ |ι|⁻¹ ∑ i, d i ^ (s + 1)` for `s > 0` and `d i > 0`. -/
theorem avg_rpow_add_one_ineq {ι : Type*} [Fintype ι] [Nonempty ι]
    (d : ι → ℝ) (hd : ∀ i, 0 < d i) {s : ℝ} (hs : 0 < s) :
    ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, d i) ^ (s + 1) ≤
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, d i ^ (s + 1) := by
  have hf : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ t ^ (s + 1)) :=
    (convexOn_rpow (by linarith : 1 ≤ s + 1)).subset Set.Ioi_subset_Ici_self (convex_Ioi 0)
  let w : ι → ℝ := fun _ ↦ (Fintype.card ι : ℝ)⁻¹
  have hw0 : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ w i := fun _ _ ↦ by positivity
  have hw1 : ∑ i : ι, w i = 1 := by
    simp [w, Finset.sum_const]
  have hjen := hf.map_sum_le hw0 hw1 fun i _ ↦ hd i
  simpa only [w, smul_eq_mul, Finset.mul_sum] using hjen

end HypergraphInequalities

section Theorem1_2

private lemma matrix_weighted_lhs_scaled {p q : ℕ} (hp : 0 < p)
    (M : Matrix (Fin p) (Fin q) ℝ) (c : ℝ) (hc : ∀ j, ∑ i, M i j = c)
    (x : Fin q → ℝ) (hs : 0 < ∑ j, x j) (φ : ℝ → ℝ) :
    c * φ ((p : ℝ)⁻¹ * ∑ i, ∑ j, M i j * x j) =
      ((p : ℝ) / ∑ j, x j) *
        (((p : ℝ)⁻¹ * ∑ i, ∑ j, M i j * x j) *
          φ ((p : ℝ)⁻¹ * ∑ i, ∑ j, M i j * x j)) := by
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [← mul_assoc]
  congr 1
  rw [matrix_weighted_constColSum_avg_eq hp M c hc x]
  field_simp [hp_ne, hs.ne']

private lemma matrix_weighted_rhs_scaled {p q : ℕ} (hp : 0 < p)
    (M : Matrix (Fin p) (Fin q) ℝ) (x : Fin q → ℝ) (φ : ℝ → ℝ) :
    (∑ j, x j)⁻¹ * ∑ j, ∑ i, φ (∑ k, M i k * x k) * M i j * x j =
      ((p : ℝ) / ∑ j, x j) *
        ((p : ℝ)⁻¹ * ∑ i, (∑ j, M i j * x j) * φ (∑ k, M i k * x k)) := by
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [← mul_assoc]
  have hscale : ((p : ℝ) / ∑ j, x j) * (p : ℝ)⁻¹ = (∑ j, x j)⁻¹ := by
    field_simp [hp_ne]
  rw [hscale]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [mul_comm]

/-- Edge-weighted constant-column-sum matrix Jensen inequality: if every column of `M` sums to `c`,
`∑ j, x j > 0`, every weighted row sum `d_i = ∑ j, M i j * x j` lies in `I`, and `t ↦ t * φ t` is
convex on `I`, then
`c * φ (p⁻¹ ∑ i, d_i) ≤ (∑ j, x j)⁻¹ ∑ j, ∑ i, φ (d_i) * M i j * x j`. -/
theorem matrix_weighted_constColSum_ineq {p q : ℕ} (hp : 0 < p)
    (M : Matrix (Fin p) (Fin q) ℝ) (c : ℝ) (hc : ∀ j, ∑ i, M i j = c)
    (x : Fin q → ℝ) (hs : 0 < ∑ j, x j) (I : Set ℝ) (φ : ℝ → ℝ)
    (hd : ∀ i, (∑ j, M i j * x j) ∈ I) (hf : ConvexOn ℝ I (fun t ↦ t * φ t)) :
    c * φ ((p : ℝ)⁻¹ * ∑ i, ∑ j, M i j * x j) ≤
      (∑ j, x j)⁻¹ * ∑ j, ∑ i, φ (∑ k, M i k * x k) * M i j * x j := by
  have hjen := const_avg_jensen_mul hp hd hf
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hscale_nn : 0 ≤ (p : ℝ) / ∑ j, x j := (div_pos hp_pos hs).le
  rw [matrix_weighted_lhs_scaled hp M c hc x hs φ, matrix_weighted_rhs_scaled hp M x φ]
  exact mul_le_mul_of_nonneg_left hjen hscale_nn

/-- Strict-convexity equality characterization for the edge-weighted constant-column-sum matrix
Jensen inequality: when `t ↦ t * φ t` is strictly convex on `I`, equality holds if and only if all
weighted row sums `∑ j, M i j * x j` are equal. -/
theorem matrix_weighted_constColSum_eq_iff {p q : ℕ} (hp : 0 < p)
    (M : Matrix (Fin p) (Fin q) ℝ) (c : ℝ) (hc : ∀ j, ∑ i, M i j = c)
    (x : Fin q → ℝ) (hs : 0 < ∑ j, x j) (I : Set ℝ) (φ : ℝ → ℝ)
    (hd : ∀ i, (∑ j, M i j * x j) ∈ I) (hf : StrictConvexOn ℝ I (fun t ↦ t * φ t)) :
    (∑ j, x j)⁻¹ * ∑ j, ∑ i, φ (∑ k, M i k * x k) * M i j * x j =
      c * φ ((p : ℝ)⁻¹ * ∑ i, ∑ j, M i j * x j) ↔
      ∀ i₁ i₂ : Fin p, (∑ j, M i₁ j * x j) = ∑ j, M i₂ j * x j := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hscale_ne : (p : ℝ) / ∑ j, x j ≠ 0 := (div_pos hp_pos hs).ne'
  rw [matrix_weighted_lhs_scaled hp M c hc x hs φ, matrix_weighted_rhs_scaled hp M x φ,
    mul_right_inj' hscale_ne]
  exact const_avg_jensen_mul_eq_iff hp hd hf

/-- Necessary equality condition for the edge-weighted constant-column-sum matrix Jensen
inequality under strict convexity of `t ↦ t * φ t` on `I`. -/
theorem matrix_weighted_constColSum_eq_of_strictConvex {p q : ℕ} (hp : 0 < p)
    (M : Matrix (Fin p) (Fin q) ℝ) (c : ℝ) (hc : ∀ j, ∑ i, M i j = c)
    (x : Fin q → ℝ) (hs : 0 < ∑ j, x j) (I : Set ℝ) (φ : ℝ → ℝ)
    (hd : ∀ i, (∑ j, M i j * x j) ∈ I) (hf : StrictConvexOn ℝ I (fun t ↦ t * φ t))
    (heq : (∑ j, x j)⁻¹ * ∑ j, ∑ i, φ (∑ k, M i k * x k) * M i j * x j =
      c * φ ((p : ℝ)⁻¹ * ∑ i, ∑ j, M i j * x j)) :
    ∀ i₁ i₂ : Fin p, (∑ j, M i₁ j * x j) = ∑ j, M i₂ j * x j :=
  (matrix_weighted_constColSum_eq_iff hp M c hc x hs I φ hd hf).mp heq

end Theorem1_2

section CountingMeasureInstantiation

private lemma count_fin_pos_lt_top {p : ℕ} (hp : 0 < p) :
    0 < (Measure.count : Measure (Fin p)) Set.univ ∧
      (Measure.count : Measure (Fin p)) Set.univ < ⊤ := by
  rw [Measure.count_univ]
  have hpos : (0 : ℕ∞) < (Nat.card (Fin p) : ℕ∞) := by simp [hp]
  exact ⟨by simpa using hpos, by simp⟩

private lemma kernelDegree_count_fin {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (wt : Fin q → ℝ) (i : Fin p) :
    kernelDegree (fun u v ↦ M u v) wt (Measure.count : Measure (Fin q)) i =
      ∑ j : Fin q, M i j * wt j := by
  rw [kernelDegree_def, integral_count]

private lemma avgKernelDegree_count_fin {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (wt : Fin q → ℝ) :
    avgKernelDegree (Measure.count : Measure (Fin p))
        (kernelDegree (fun u v ↦ M u v) wt (Measure.count : Measure (Fin q))) =
      (p : ℝ)⁻¹ * ∑ i : Fin p, ∑ j : Fin q, M i j * wt j := by
  rw [avgKernelDegree_def, Measure.count_real_univ, Nat.card_fin, integral_count]
  simp_rw [kernelDegree_count_fin]

private lemma integral_prod_count_fin {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (wt : Fin q → ℝ) (φ : ℝ → ℝ) :
    ∫ r : Fin p × Fin q,
        φ (kernelDegree (fun u v ↦ M u v) wt (Measure.count : Measure (Fin q)) r.1) *
          M r.1 r.2 * wt r.2
        ∂((Measure.count : Measure (Fin p)).prod (Measure.count : Measure (Fin q))) =
      ∑ j : Fin q, ∑ i : Fin p, φ (∑ k : Fin q, M i k * wt k) * M i j * wt j := by
  rw [integral_prod _ Integrable.of_finite]
  simp_rw [integral_count, kernelDegree_count_fin]
  exact Finset.sum_comm

/-- Counting-measure specialization of `Papers.arxiv_2603_06241.productKernel_jensen_ineq`
on `Fin p` and `Fin q`, recovering the weighted constant-column-sum matrix Jensen inequality
directly from the product-measure theorem. -/
theorem productKernel_discrete_counting_ineq {p q : ℕ} (hp : 0 < p)
    (M : Matrix (Fin p) (Fin q) ℝ) (c : ℝ) (hc : ∀ j, ∑ i, M i j = c)
    (wt : Fin q → ℝ) (hs : 0 < ∑ j, wt j) (I : Set ℝ) (φ : ℝ → ℝ)
    (hd : ∀ i, (∑ j, M i j * wt j) ∈ I) (hf : ConvexOn ℝ I (fun t ↦ t * φ t)) :
    c * φ ((p : ℝ)⁻¹ * ∑ i, ∑ j, M i j * wt j) ≤
      (∑ j, wt j)⁻¹ * ∑ j, ∑ i, φ (∑ k, M i k * wt k) * M i j * wt j := by
  let μ : Measure (Fin p) := Measure.count
  let τ : Measure (Fin q) := Measure.count
  obtain ⟨hμ_pos, hμ_fin⟩ := count_fin_pos_lt_top hp
  have hsτ : 0 < ∫ e, wt e ∂τ := by simpa only [τ, integral_count] using hs
  have hc_ae : ∀ᵐ e ∂τ, ∫ v, M v e ∂μ = c :=
    Eventually.of_forall fun j ↦ by simp only [μ, integral_count, hc j]
  have hδI : ∀ᵐ v ∂μ, kernelDegree (fun u e ↦ M u e) wt τ v ∈ I :=
    Eventually.of_forall fun i ↦ by
      rw [kernelDegree_count_fin]
      exact hd i
  have hineq := productKernel_jensen_ineq (μ := μ) (τ := τ) (fun u e ↦ M u e) wt I φ c
    hμ_pos hμ_fin hsτ Integrable.of_finite hc_ae hδI Integrable.of_finite hf
  simpa only [μ, τ, integral_count, avgKernelDegree_count_fin, integral_prod_count_fin] using hineq

/-- Counting-measure equality characterization via
`Papers.arxiv_2603_06241.productKernel_jensen_eq_iff` on `Fin p` and `Fin q`: under strict
convexity of `t ↦ t * φ t` on `I`, equality holds if and only if all weighted row sums
`∑ j, M i j * wt j` are equal. -/
theorem productKernel_discrete_counting_eq_iff {p q : ℕ} (hp : 0 < p)
    (M : Matrix (Fin p) (Fin q) ℝ) (c : ℝ) (hc : ∀ j, ∑ i, M i j = c)
    (wt : Fin q → ℝ) (hs : 0 < ∑ j, wt j) (I : Set ℝ) (φ : ℝ → ℝ)
    (hd : ∀ i, (∑ j, M i j * wt j) ∈ I) (hf : StrictConvexOn ℝ I (fun t ↦ t * φ t)) :
    (∑ j, wt j)⁻¹ * ∑ j, ∑ i, φ (∑ k, M i k * wt k) * M i j * wt j =
      c * φ ((p : ℝ)⁻¹ * ∑ i, ∑ j, M i j * wt j) ↔
      ∀ i₁ i₂ : Fin p, (∑ j, M i₁ j * wt j) = ∑ j, M i₂ j * wt j := by
  let μ : Measure (Fin p) := Measure.count
  let τ : Measure (Fin q) := Measure.count
  obtain ⟨hμ_pos, hμ_fin⟩ := count_fin_pos_lt_top hp
  have hsτ : 0 < ∫ e, wt e ∂τ := by simpa only [τ, integral_count] using hs
  have hc_ae : ∀ᵐ e ∂τ, ∫ v, M v e ∂μ = c :=
    Eventually.of_forall fun j ↦ by simp only [μ, integral_count, hc j]
  have hδI : ∀ᵐ v ∂μ, kernelDegree (fun u e ↦ M u e) wt τ v ∈ I :=
    Eventually.of_forall fun i ↦ by
      rw [kernelDegree_count_fin]
      exact hd i
  have heq_iff := productKernel_jensen_eq_iff (μ := μ) (τ := τ) (fun u e ↦ M u e) wt I φ c
    hμ_pos hμ_fin hsτ Integrable.of_finite hc_ae hδI Integrable.of_finite hf
  simp only [μ, τ, integral_count, avgKernelDegree_count_fin, integral_prod_count_fin] at heq_iff
  rw [heq_iff]
  change (∀ᵐ i ∂Measure.count, kernelDegree (fun u e ↦ M u e) wt Measure.count i =
      (p : ℝ)⁻¹ * ∑ k : Fin p, ∑ j : Fin q, M k j * wt j) ↔ _
  simp only [Measure.ae_count_iff, kernelDegree_count_fin]
  exact forall_eq_avg_iff_pairwise_eq hp (fun i ↦ ∑ j : Fin q, M i j * wt j)

end CountingMeasureInstantiation

end Papers.arxiv_2603_06241
