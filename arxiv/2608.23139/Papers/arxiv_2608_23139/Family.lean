module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Korotov, "The longest-edge bisection
   algorithm may produce degenerating tetrahedra", arXiv:2608.23139,
   https://arxiv.org/abs/2608.23139. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.SimplexMetric
public import Mathlib.Analysis.Normed.Affine.Isometry

import PaperLib.Geometry.Euclidean.Tetrahedron
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Two-Step Longest-Edge Bisection Family and Recurrence

Formalizes Section 2 (`\eqref{eq:family}`--`\eqref{eq:chain}`, Figure `\ref{fig:orbit}`) of
Sergey Korotov, *"The longest-edge bisection algorithm may produce degenerating tetrahedra"*
(`arXiv:2608.23139`).

## Main declarations

* **Parametric family `E(a)`, `O(a)`, `F(a)` (`a > 0`)**:
  `Papers.arxiv_2608_23139.vertexA`, `Papers.arxiv_2608_23139.vertexB`,
  `Papers.arxiv_2608_23139.vertexC`, `Papers.arxiv_2608_23139.vertexD`,
  `Papers.arxiv_2608_23139.familyE`, `Papers.arxiv_2608_23139.midpointM`,
  `Papers.arxiv_2608_23139.familyO`, `Papers.arxiv_2608_23139.midpointN`,
  `Papers.arxiv_2608_23139.familyF`.
* **Squared edge lengths and longest-edge structure**:
  `Papers.arxiv_2608_23139.familyE_edge_sq`,
  `Papers.arxiv_2608_23139.maxEdgeLength_familyE`,
  `Papers.arxiv_2608_23139.familyE_unique_longest_edge`,
  `Papers.arxiv_2608_23139.familyO_edge_sq`,
  `Papers.arxiv_2608_23139.maxEdgeLength_familyO`,
  `Papers.arxiv_2608_23139.familyO_longest_edge_tie`,
  `Papers.arxiv_2608_23139.familyF_edge_sq`.
* **Longest-edge bisection step, Lemma `\label{lem:recurrence}`, and orbit `\eqref{eq:chain}`**:
  `Papers.arxiv_2608_23139.IsLongestEdgeBisectionStep`,
  `Papers.arxiv_2608_23139.IsLongestEdgeBisectionStep.closedSimplex_subset`,
  `Papers.arxiv_2608_23139.isLongestEdgeBisectionStep_familyE_familyO`,
  `Papers.arxiv_2608_23139.isLongestEdgeBisectionStep_familyO_familyF`,
  `Papers.arxiv_2608_23139.exists_affineIsometryEquiv_familyF_familyE_half`,
  `Papers.arxiv_2608_23139.aSeq`,
  `Papers.arxiv_2608_23139.bisectOrbit`,
  `Papers.arxiv_2608_23139.bisectOrbit_zero`,
  `Papers.arxiv_2608_23139.bisectOrbit_step`,
  `Papers.arxiv_2608_23139.bisectOrbit_even`,
  `Papers.arxiv_2608_23139.bisectOrbit_odd`,
  `Papers.arxiv_2608_23139.bisectOrbit_closedSimplex_subset`.

## Source correspondence

* Section 2 (`main.tex`):
  - `\eqref{eq:family}`--`\eqref{eq:vertices}`:
    `familyE`, `vertexA`, `vertexB`, `vertexC`, `vertexD`
  - `\eqref{eq:Eedges}`: `familyE_edge_sq`, `maxEdgeLength_familyE`, `familyE_unique_longest_edge`
  - `O(a)` and `\eqref{eq:Oedges}`: `midpointM`, `familyO`, `familyO_edge_sq`,
    `maxEdgeLength_familyO`, `familyO_longest_edge_tie`
  - `F(a)` and Lemma `\label{lem:recurrence}` (`\eqref{eq:recurrence}`): `midpointN`, `familyF`,
    `familyF_edge_sq`, `exists_affineIsometryEquiv_familyF_familyE_half`,
    `isLongestEdgeBisectionStep_familyE_familyO`,
    `isLongestEdgeBisectionStep_familyO_familyF`
  - Infinite admissible orbit `\eqref{eq:chain}`: `aSeq`, `bisectOrbit`, `bisectOrbit_zero`,
    `bisectOrbit_step`, `bisectOrbit_even`, `bisectOrbit_odd`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_23139

local notation "Euc3" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Vertices and Tetrahedra `E(a)`, `O(a)`, `F(a)` -/

section VerticesAndSimplices

/-- Vertex `A(a) = (0, 0, a)` in `ℝ³`. -/
noncomputable def vertexA (a : ℝ) : Euc3 := !₂[0, 0, a]

theorem vertexA_def (a : ℝ) : vertexA a = !₂[0, 0, a] := rfl

/-- Vertex `B = (0, 0, 0)` in `ℝ³`. -/
noncomputable def vertexB : Euc3 := !₂[0, 0, 0]

theorem vertexB_def : vertexB = !₂[0, 0, 0] := rfl

/-- Vertex `C(a) = (√a, 0, 0)` in `ℝ³`. -/
noncomputable def vertexC (a : ℝ) : Euc3 := !₂[Real.sqrt a, 0, 0]

theorem vertexC_def (a : ℝ) : vertexC a = !₂[Real.sqrt a, 0, 0] := rfl

/-- Vertex `D(a) = (√a / 2, √(7a) / 2, 0)` in `ℝ³`. -/
noncomputable def vertexD (a : ℝ) : Euc3 := !₂[Real.sqrt a / 2, Real.sqrt (7 * a) / 2, 0]

theorem vertexD_def (a : ℝ) :
    vertexD a = !₂[Real.sqrt a / 2, Real.sqrt (7 * a) / 2, 0] := rfl

/-- Midpoint `M(a) = (A(a) + D(a)) / 2` of edge `AD`. -/
noncomputable def midpointM (a : ℝ) : Euc3 := midpoint ℝ (vertexA a) (vertexD a)

theorem midpointM_def (a : ℝ) : midpointM a = midpoint ℝ (vertexA a) (vertexD a) := rfl

/-- Coordinate representation `M(a) = (√a / 4, √(7a) / 4, a / 2)`. -/
theorem midpointM_eq (a : ℝ) :
    midpointM a = !₂[Real.sqrt a / 4, Real.sqrt (7 * a) / 4, a / 2] := by
  ext j
  rw [midpointM_def, midpoint_eq_smul_add, invOf_eq_inv]
  fin_cases j <;> simp [vertexA_def, vertexD_def] <;> ring

/-- Midpoint `N(a) = (B + D(a)) / 2` of edge `BD`. -/
noncomputable def midpointN (a : ℝ) : Euc3 := midpoint ℝ vertexB (vertexD a)

theorem midpointN_def (a : ℝ) : midpointN a = midpoint ℝ vertexB (vertexD a) := rfl

/-- Coordinate representation `N(a) = (√a / 4, √(7a) / 4, 0)`. -/
theorem midpointN_eq (a : ℝ) :
    midpointN a = !₂[Real.sqrt a / 4, Real.sqrt (7 * a) / 4, 0] := by
  ext j
  rw [midpointN_def, midpoint_eq_smul_add, invOf_eq_inv]
  fin_cases j <;> simp [vertexB_def, vertexD_def] <;> ring

/-- Vertex tuple `(A, B, C, D)` for `E(a)`. -/
noncomputable def familyEVertices (a : ℝ) : Fin 4 → Euc3 :=
  ![vertexA a, vertexB, vertexC a, vertexD a]

theorem familyEVertices_def (a : ℝ) :
    familyEVertices a = ![vertexA a, vertexB, vertexC a, vertexD a] := rfl

@[simp] theorem familyEVertices_zero (a : ℝ) : familyEVertices a 0 = vertexA a := rfl
@[simp] theorem familyEVertices_one (a : ℝ) : familyEVertices a 1 = vertexB := rfl
@[simp] theorem familyEVertices_two (a : ℝ) : familyEVertices a 2 = vertexC a := rfl
@[simp] theorem familyEVertices_three (a : ℝ) : familyEVertices a 3 = vertexD a := rfl

/-- Vertex tuple `(M, B, D, C)` for `O(a)`. -/
noncomputable def familyOVertices (a : ℝ) : Fin 4 → Euc3 :=
  ![midpointM a, vertexB, vertexD a, vertexC a]

theorem familyOVertices_def (a : ℝ) :
    familyOVertices a = ![midpointM a, vertexB, vertexD a, vertexC a] := rfl

@[simp] theorem familyOVertices_zero (a : ℝ) : familyOVertices a 0 = midpointM a := rfl
@[simp] theorem familyOVertices_one (a : ℝ) : familyOVertices a 1 = vertexB := rfl
@[simp] theorem familyOVertices_two (a : ℝ) : familyOVertices a 2 = vertexD a := rfl
@[simp] theorem familyOVertices_three (a : ℝ) : familyOVertices a 3 = vertexC a := rfl

/-- Relabeled vertex tuple `(M, N, B, C)` for `F(a)`. -/
noncomputable def familyFVertices (a : ℝ) : Fin 4 → Euc3 :=
  ![midpointM a, midpointN a, vertexB, vertexC a]

theorem familyFVertices_def (a : ℝ) :
    familyFVertices a = ![midpointM a, midpointN a, vertexB, vertexC a] := rfl

@[simp] theorem familyFVertices_zero (a : ℝ) : familyFVertices a 0 = midpointM a := rfl
@[simp] theorem familyFVertices_one (a : ℝ) : familyFVertices a 1 = midpointN a := rfl
@[simp] theorem familyFVertices_two (a : ℝ) : familyFVertices a 2 = vertexB := rfl
@[simp] theorem familyFVertices_three (a : ℝ) : familyFVertices a 3 = vertexC a := rfl

private lemma dist_sq_euc3 (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    dist (!₂[x₁, y₁, z₁] : Euc3) !₂[x₂, y₂, z₂] ^ 2 =
      (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 + (z₁ - z₂) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
  simp only [Real.dist_eq, sq_abs]
  change (![x₁, y₁, z₁] 0 - ![x₂, y₂, z₂] 0) ^ 2 + (![x₁, y₁, z₁] 1 - ![x₂, y₂, z₂] 1) ^ 2 +
    (![x₁, y₁, z₁] 2 - ![x₂, y₂, z₂] 2) ^ 2 = _
  change (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 + (z₁ - z₂) ^ 2 = _
  rfl

private lemma linearIndependent_fin3_of_coord_solve (pts : Fin 4 → Euc3)
    (hsolve : ∀ c : Fin 3 → ℝ,
      c 0 * (pts 1 0 - pts 0 0) + c 1 * (pts 2 0 - pts 0 0) + c 2 * (pts 3 0 - pts 0 0) = 0 →
      c 0 * (pts 1 1 - pts 0 1) + c 1 * (pts 2 1 - pts 0 1) + c 2 * (pts 3 1 - pts 0 1) = 0 →
      c 0 * (pts 1 2 - pts 0 2) + c 1 * (pts 2 2 - pts 0 2) + c 2 * (pts 3 2 - pts 0 2) = 0 →
      c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0) :
    LinearIndependent ℝ (fun i : Fin 3 ↦ pts i.succ - pts 0) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
  have hcoord (j : Fin 3) :
      c 0 * (pts 1 j - pts 0 j) + c 1 * (pts 2 j - pts 0 j) + c 2 * (pts 3 j - pts 0 j) = 0 := by
    have hj := congrArg (fun v : Euc3 ↦ v j) hc
    simpa [Fin.sum_univ_three, smul_eq_mul] using hj
  obtain ⟨hc0, hc1, hc2⟩ := hsolve c (hcoord 0) (hcoord 1) (hcoord 2)
  fin_cases i
  · exact hc0
  · exact hc1
  · exact hc2

/-- Linear independence of the edge vectors of `E(a)` from vertex `A`. -/
theorem linearIndependent_familyEVertices {a : ℝ} (ha : 0 < a) :
    LinearIndependent ℝ (fun i : Fin 3 ↦ familyEVertices a i.succ - familyEVertices a 0) := by
  refine linearIndependent_fin3_of_coord_solve (familyEVertices a) fun c h0 h1 h2 ↦ ?_
  change c 0 * (0 - 0) + c 1 * (Real.sqrt a - 0) + c 2 * (Real.sqrt a / 2 - 0) = 0 at h0
  change c 0 * (0 - 0) + c 1 * (0 - 0) + c 2 * (Real.sqrt (7 * a) / 2 - 0) = 0 at h1
  change c 0 * (0 - a) + c 1 * (0 - a) + c 2 * (0 - a) = 0 at h2
  have hsqrt_a : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hsqrt_7a : Real.sqrt (7 * a) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hc2 : c 2 = 0 := by
    have hmul : Real.sqrt (7 * a) / 2 * c 2 = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (div_ne_zero hsqrt_7a two_ne_zero)
  have hc1 : c 1 = 0 := by
    have hmul : Real.sqrt a * c 1 = 0 := by rw [hc2] at h0; linarith
    exact (mul_eq_zero.mp hmul).resolve_left hsqrt_a
  have hc0 : c 0 = 0 := by
    have hmul : a * c 0 = 0 := by rw [hc1, hc2] at h2; linarith
    exact (mul_eq_zero.mp hmul).resolve_left ha.ne'
  exact ⟨hc0, hc1, hc2⟩

/-- The tetrahedron `E(a) = conv{A, B, C, D}` for `a > 0`. -/
noncomputable def familyE {a : ℝ} (ha : 0 < a) : Affine.Simplex ℝ Euc3 3 :=
  Affine.Simplex.ofLinearIndependentSubZero
    (familyEVertices a) (linearIndependent_familyEVertices ha)

theorem familyE_def {a : ℝ} (ha : 0 < a) :
    familyE ha = Affine.Simplex.ofLinearIndependentSubZero (familyEVertices a)
      (linearIndependent_familyEVertices ha) := rfl

@[simp]
theorem familyE_points {a : ℝ} (ha : 0 < a) : (familyE ha).points = familyEVertices a := rfl

/-- Linear independence of the edge vectors of `O(a)` from vertex `M`. -/
theorem linearIndependent_familyOVertices {a : ℝ} (ha : 0 < a) :
    LinearIndependent ℝ (fun i : Fin 3 ↦ familyOVertices a i.succ - familyOVertices a 0) := by
  refine linearIndependent_fin3_of_coord_solve (familyOVertices a) fun c h0 h1 h2 ↦ ?_
  simp only [familyOVertices_zero, familyOVertices_one, familyOVertices_two,
    familyOVertices_three, midpointM_eq, vertexB_def, vertexD_def, vertexC_def] at h0 h1 h2
  change c 0 * (0 - Real.sqrt a / 4) + c 1 * (Real.sqrt a / 2 - Real.sqrt a / 4) +
    c 2 * (Real.sqrt a - Real.sqrt a / 4) = 0 at h0
  change c 0 * (0 - Real.sqrt (7 * a) / 4) + c 1 * (Real.sqrt (7 * a) / 2 - Real.sqrt (7 * a) / 4) +
    c 2 * (0 - Real.sqrt (7 * a) / 4) = 0 at h1
  change c 0 * (0 - a / 2) + c 1 * (0 - a / 2) + c 2 * (0 - a / 2) = 0 at h2
  have hsqrt_a : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hsqrt_7a : Real.sqrt (7 * a) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hsum : c 0 + c 1 + c 2 = 0 := by
    have hmul : a * (c 0 + c 1 + c 2) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left ha.ne'
  have hdiff : -c 0 + c 1 - c 2 = 0 := by
    have hmul : Real.sqrt (7 * a) * (-c 0 + c 1 - c 2) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hsqrt_7a
  have hc1 : c 1 = 0 := by linarith
  have hx : -c 0 + c 1 + 3 * c 2 = 0 := by
    have hmul : Real.sqrt a * (-c 0 + c 1 + 3 * c 2) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hsqrt_a
  exact ⟨by linarith, hc1, by linarith⟩

/-- The first bisection child `O(a) = conv{M, B, D, C}` for `a > 0`. -/
noncomputable def familyO {a : ℝ} (ha : 0 < a) : Affine.Simplex ℝ Euc3 3 :=
  Affine.Simplex.ofLinearIndependentSubZero
    (familyOVertices a) (linearIndependent_familyOVertices ha)

theorem familyO_def {a : ℝ} (ha : 0 < a) :
    familyO ha = Affine.Simplex.ofLinearIndependentSubZero (familyOVertices a)
      (linearIndependent_familyOVertices ha) := rfl

@[simp]
theorem familyO_points {a : ℝ} (ha : 0 < a) : (familyO ha).points = familyOVertices a := rfl

/-- Linear independence of the edge vectors of `F(a)` from vertex `M`. -/
theorem linearIndependent_familyFVertices {a : ℝ} (ha : 0 < a) :
    LinearIndependent ℝ (fun i : Fin 3 ↦ familyFVertices a i.succ - familyFVertices a 0) := by
  refine linearIndependent_fin3_of_coord_solve (familyFVertices a) fun c h0 h1 h2 ↦ ?_
  simp only [familyFVertices_zero, familyFVertices_one, familyFVertices_two,
    familyFVertices_three, midpointM_eq, midpointN_eq, vertexB_def, vertexC_def] at h0 h1 h2
  change c 0 * (Real.sqrt a / 4 - Real.sqrt a / 4) + c 1 * (0 - Real.sqrt a / 4) +
    c 2 * (Real.sqrt a - Real.sqrt a / 4) = 0 at h0
  change c 0 * (Real.sqrt (7 * a) / 4 - Real.sqrt (7 * a) / 4) +
    c 1 * (0 - Real.sqrt (7 * a) / 4) + c 2 * (0 - Real.sqrt (7 * a) / 4) = 0 at h1
  change c 0 * (0 - a / 2) + c 1 * (0 - a / 2) + c 2 * (0 - a / 2) = 0 at h2
  have hsqrt_a : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hsqrt_7a : Real.sqrt (7 * a) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hsum : c 0 + c 1 + c 2 = 0 := by
    have hmul : a * (c 0 + c 1 + c 2) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left ha.ne'
  have hy : c 1 + c 2 = 0 := by
    have hmul : Real.sqrt (7 * a) * (c 1 + c 2) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hsqrt_7a
  have hc0 : c 0 = 0 := by linarith
  have hx : 3 * c 2 - c 1 = 0 := by
    have hmul : Real.sqrt a * (3 * c 2 - c 1) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hsqrt_a
  exact ⟨hc0, by linarith, by linarith⟩

/-- The second bisection child `F(a) = conv{M, N, B, C}` in order `(M, N, B, C)` for `a > 0`. -/
noncomputable def familyF {a : ℝ} (ha : 0 < a) : Affine.Simplex ℝ Euc3 3 :=
  Affine.Simplex.ofLinearIndependentSubZero
    (familyFVertices a) (linearIndependent_familyFVertices ha)

theorem familyF_def {a : ℝ} (ha : 0 < a) :
    familyF ha = Affine.Simplex.ofLinearIndependentSubZero (familyFVertices a)
      (linearIndependent_familyFVertices ha) := rfl

@[simp]
theorem familyF_points {a : ℝ} (ha : 0 < a) : (familyF ha).points = familyFVertices a := rfl

end VerticesAndSimplices

/-! ### 2. Squared Edge Lengths and Longest Edges of `E(a)`, `O(a)`, and `F(a)` -/

section EdgeLengths

/-- Exact squared edge lengths `(AB, AC, AD, BC, BD, CD)` of `E(a)`:
`(a², a + a², 2a + a², a, 2a, 2a)`. -/
theorem familyE_edge_sq {a : ℝ} (ha : 0 < a) :
    dist ((familyE ha).points 0) ((familyE ha).points 1) ^ 2 = a ^ 2 ∧
    dist ((familyE ha).points 0) ((familyE ha).points 2) ^ 2 = a + a ^ 2 ∧
    dist ((familyE ha).points 0) ((familyE ha).points 3) ^ 2 = 2 * a + a ^ 2 ∧
    dist ((familyE ha).points 1) ((familyE ha).points 2) ^ 2 = a ∧
    dist ((familyE ha).points 1) ((familyE ha).points 3) ^ 2 = 2 * a ∧
    dist ((familyE ha).points 2) ((familyE ha).points 3) ^ 2 = 2 * a := by
  have hsa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have hs7a : Real.sqrt (7 * a) ^ 2 = 7 * a := Real.sq_sqrt (by positivity)
  simp only [familyE_points, familyEVertices_zero, familyEVertices_one, familyEVertices_two,
    familyEVertices_three, vertexA_def, vertexB_def, vertexC_def, vertexD_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [dist_sq_euc3]
  · ring
  · simp only [zero_sub, neg_sq, zero_pow two_ne_zero, add_zero, sub_zero, hsa]
  · simp only [zero_sub, neg_sq, div_pow, hs7a, hsa]
    ring
  · simp only [zero_sub, neg_sq, sub_self, zero_pow two_ne_zero, add_zero, hsa]
  · simp only [zero_sub, neg_sq, sub_self, zero_pow two_ne_zero, add_zero, div_pow, hsa, hs7a]
    ring
  · simp only [zero_sub, neg_sq, sub_self, zero_pow two_ne_zero, add_zero]
    have hsub : Real.sqrt a - Real.sqrt a / 2 = Real.sqrt a / 2 := by ring
    rw [hsub, div_pow, div_pow, hsa, hs7a]
    ring

/-- Diameter `h_{E(a)} = |AD| = √(2a + a²)` of `E(a)` for `a > 0`. -/
theorem maxEdgeLength_familyE {a : ℝ} (ha : 0 < a) :
    (familyE ha).maxEdgeLength = Real.sqrt (2 * a + a ^ 2) := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := familyE_edge_sq ha
  have hle : (familyE ha).maxEdgeLength ≤ Real.sqrt (2 * a + a ^ 2) := by
    rw [Affine.Simplex.maxEdgeLength_def, Affine.Simplex.vertexMaxEdgeLength_le_iff]
    intro i j
    refine (sq_le_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp ?_
    rw [Real.sq_sqrt (by positivity)]
    fin_cases i <;> fin_cases j <;>
      dsimp only [Fin.reduceFinMk] <;>
      change dist ((familyE ha).points _) ((familyE ha).points _) ^ 2 ≤ _
    · rw [dist_self]; norm_num; positivity
    · rw [h01]; nlinarith
    · rw [h02]; nlinarith
    · rw [h03]
    · rw [dist_comm, h01]; nlinarith
    · rw [dist_self]; norm_num; positivity
    · rw [h12]; nlinarith
    · rw [h13]; nlinarith
    · rw [dist_comm, h02]; nlinarith
    · rw [dist_comm, h12]; nlinarith
    · rw [dist_self]; norm_num; positivity
    · rw [h23]; nlinarith
    · rw [dist_comm, h03]
    · rw [dist_comm, h13]; nlinarith
    · rw [dist_comm, h23]; nlinarith
    · rw [dist_self]; norm_num; positivity
  have hge : Real.sqrt (2 * a + a ^ 2) ≤ (familyE ha).maxEdgeLength := by
    rw [← h03, Real.sqrt_sq dist_nonneg]
    exact (familyE ha).dist_points_le_maxEdgeLength 0 3
  exact le_antisymm hle hge

/-- Edge `AD` (`{0, 3}`) is the unique longest edge of `E(a)` for `a > 0`. -/
theorem familyE_unique_longest_edge {a : ℝ} (ha : 0 < a) :
    dist ((familyE ha).points 0) ((familyE ha).points 3) = (familyE ha).maxEdgeLength ∧
      ∀ i j : Fin 4, i ≠ j → ({i, j} : Finset (Fin 4)) ≠ {0, 3} →
        dist ((familyE ha).points i) ((familyE ha).points j) < (familyE ha).maxEdgeLength := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := familyE_edge_sq ha
  have hmax := maxEdgeLength_familyE ha
  have had_sq : (familyE ha).maxEdgeLength ^ 2 = 2 * a + a ^ 2 := by
    rw [hmax, Real.sq_sqrt (by positivity)]
  refine ⟨by rw [hmax, ← h03, Real.sqrt_sq dist_nonneg], fun i j hij hne ↦ ?_⟩
  refine (sq_lt_sq₀ dist_nonneg (familyE ha).maxEdgeLength_nonneg).mp ?_
  rw [had_sq]
  fin_cases i <;> fin_cases j <;>
    dsimp only [Fin.reduceFinMk] at * <;>
    (try exact absurd rfl hij) <;>
    (try (exfalso; apply hne; decide)) <;>
    change dist ((familyE ha).points _) ((familyE ha).points _) ^ 2 < _
  · rw [h01]; nlinarith
  · rw [h02]; nlinarith
  · rw [dist_comm, h01]; nlinarith
  · rw [h12]; nlinarith
  · rw [h13]; nlinarith
  · rw [dist_comm, h02]; nlinarith
  · rw [dist_comm, h12]; nlinarith
  · rw [h23]; nlinarith
  · rw [dist_comm, h13]; nlinarith
  · rw [dist_comm, h23]; nlinarith

/-- Exact squared edge lengths `(MB, MD, MC, BD, BC, DC)` of `O(a)`:
`(a / 2 + a² / 4, a / 2 + a² / 4, a + a² / 4, 2a, a, 2a)`. -/
theorem familyO_edge_sq {a : ℝ} (ha : 0 < a) :
    dist ((familyO ha).points 0) ((familyO ha).points 1) ^ 2 = a / 2 + a ^ 2 / 4 ∧
    dist ((familyO ha).points 0) ((familyO ha).points 2) ^ 2 = a / 2 + a ^ 2 / 4 ∧
    dist ((familyO ha).points 0) ((familyO ha).points 3) ^ 2 = a + a ^ 2 / 4 ∧
    dist ((familyO ha).points 1) ((familyO ha).points 2) ^ 2 = 2 * a ∧
    dist ((familyO ha).points 1) ((familyO ha).points 3) ^ 2 = a ∧
    dist ((familyO ha).points 2) ((familyO ha).points 3) ^ 2 = 2 * a := by
  have hsa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have hs7a : Real.sqrt (7 * a) ^ 2 = 7 * a := Real.sq_sqrt (by positivity)
  simp only [familyO_points, familyOVertices_zero, familyOVertices_one, familyOVertices_two,
    familyOVertices_three, midpointM_eq, vertexB_def, vertexD_def, vertexC_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [dist_sq_euc3]
  · simp only [sub_zero, div_pow, hsa, hs7a]; ring
  · have hx : Real.sqrt a / 4 - Real.sqrt a / 2 = -(Real.sqrt a / 4) := by ring
    have hy : Real.sqrt (7 * a) / 4 - Real.sqrt (7 * a) / 2 = -(Real.sqrt (7 * a) / 4) := by ring
    rw [hx, hy, sub_zero, neg_sq, neg_sq, div_pow, div_pow, div_pow, hsa, hs7a]; ring
  · have hx : Real.sqrt a / 4 - Real.sqrt a = -(3 * Real.sqrt a / 4) := by ring
    rw [hx, sub_zero, sub_zero, neg_sq, div_pow, mul_pow, div_pow, div_pow, hsa, hs7a]; ring
  · simp only [zero_sub, neg_sq, div_pow, hsa, hs7a]; ring
  · simp only [zero_sub, neg_sq, sub_self, zero_pow two_ne_zero, add_zero, hsa]
  · have hx : Real.sqrt a / 2 - Real.sqrt a = -(Real.sqrt a / 2) := by ring
    rw [hx, sub_zero, sub_self, zero_pow two_ne_zero, add_zero, neg_sq, div_pow, div_pow, hsa,
      hs7a]; ring

/-- Maximum edge length `√(2a)` of `O(a)` for `0 < a ≤ 1`. -/
theorem maxEdgeLength_familyO {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    (familyO ha).maxEdgeLength = Real.sqrt (2 * a) := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := familyO_edge_sq ha
  have hle : (familyO ha).maxEdgeLength ≤ Real.sqrt (2 * a) := by
    rw [Affine.Simplex.maxEdgeLength_def, Affine.Simplex.vertexMaxEdgeLength_le_iff]
    intro i j
    refine (sq_le_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp ?_
    rw [Real.sq_sqrt (by positivity)]
    fin_cases i <;> fin_cases j <;>
      dsimp only [Fin.reduceFinMk] <;>
      change dist ((familyO ha).points _) ((familyO ha).points _) ^ 2 ≤ _
    · rw [dist_self]; norm_num; positivity
    · rw [h01]; nlinarith
    · rw [h02]; nlinarith
    · rw [h03]; nlinarith
    · rw [dist_comm, h01]; nlinarith
    · rw [dist_self]; norm_num; positivity
    · rw [h12]
    · rw [h13]; nlinarith
    · rw [dist_comm, h02]; nlinarith
    · rw [dist_comm, h12]
    · rw [dist_self]; norm_num; positivity
    · rw [h23]
    · rw [dist_comm, h03]; nlinarith
    · rw [dist_comm, h13]; nlinarith
    · rw [dist_comm, h23]
    · rw [dist_self]; norm_num; positivity
  have hge : Real.sqrt (2 * a) ≤ (familyO ha).maxEdgeLength := by
    rw [← h12, Real.sqrt_sq dist_nonneg]
    exact (familyO ha).dist_points_le_maxEdgeLength 1 2
  exact le_antisymm hle hge

/-- Edges `BD` (`{1, 2}`) and `DC` (`{2, 3}`) are tied for longest in `O(a)` (`0 < a ≤ 1`),
and strictly longer than the remaining four edges. -/
theorem familyO_longest_edge_tie {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    dist ((familyO ha).points 1) ((familyO ha).points 2) = (familyO ha).maxEdgeLength ∧
    dist ((familyO ha).points 2) ((familyO ha).points 3) = (familyO ha).maxEdgeLength ∧
    ∀ i j : Fin 4, i ≠ j →
      ({i, j} : Finset (Fin 4)) ≠ {1, 2} → ({i, j} : Finset (Fin 4)) ≠ {2, 3} →
        dist ((familyO ha).points i) ((familyO ha).points j) < (familyO ha).maxEdgeLength := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := familyO_edge_sq ha
  have hmax := maxEdgeLength_familyO ha ha1
  have hmax_sq : (familyO ha).maxEdgeLength ^ 2 = 2 * a := by
    rw [hmax, Real.sq_sqrt (by positivity)]
  refine ⟨by rw [hmax, ← h12, Real.sqrt_sq dist_nonneg],
    by rw [hmax, ← h23, Real.sqrt_sq dist_nonneg], fun i j hij h12' h23' ↦ ?_⟩
  refine (sq_lt_sq₀ dist_nonneg (familyO ha).maxEdgeLength_nonneg).mp ?_
  rw [hmax_sq]
  fin_cases i <;> fin_cases j <;>
    dsimp only [Fin.reduceFinMk] at * <;>
    (try exact absurd rfl hij) <;>
    (try (exfalso; apply h12'; decide)) <;>
    (try (exfalso; apply h23'; decide)) <;>
    change dist ((familyO ha).points _) ((familyO ha).points _) ^ 2 < _
  · rw [h01]; nlinarith
  · rw [h02]; nlinarith
  · rw [h03]; nlinarith
  · rw [dist_comm, h01]; nlinarith
  · rw [h13]; nlinarith
  · rw [dist_comm, h02]; nlinarith
  · rw [dist_comm, h03]; nlinarith
  · rw [dist_comm, h13]; nlinarith

/-- Exact squared edge lengths `(MN, MB, MC, NB, NC, BC)` of `F(a)`. -/
theorem familyF_edge_sq {a : ℝ} (ha : 0 < a) :
    dist ((familyF ha).points 0) ((familyF ha).points 1) ^ 2 = (a / 2) ^ 2 ∧
    dist ((familyF ha).points 0) ((familyF ha).points 2) ^ 2 = a / 2 + (a / 2) ^ 2 ∧
    dist ((familyF ha).points 0) ((familyF ha).points 3) ^ 2 = 2 * (a / 2) + (a / 2) ^ 2 ∧
    dist ((familyF ha).points 1) ((familyF ha).points 2) ^ 2 = a / 2 ∧
    dist ((familyF ha).points 1) ((familyF ha).points 3) ^ 2 = 2 * (a / 2) ∧
    dist ((familyF ha).points 2) ((familyF ha).points 3) ^ 2 = 2 * (a / 2) := by
  have hsa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have hs7a : Real.sqrt (7 * a) ^ 2 = 7 * a := Real.sq_sqrt (by positivity)
  simp only [familyF_points, familyFVertices_zero, familyFVertices_one, familyFVertices_two,
    familyFVertices_three, midpointM_eq, midpointN_eq, vertexB_def, vertexC_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [dist_sq_euc3]
  · simp only [sub_self, zero_pow two_ne_zero, zero_add, sub_zero]
  · simp only [sub_zero, div_pow, hsa, hs7a]; ring
  · have hx : Real.sqrt a / 4 - Real.sqrt a = -(3 * Real.sqrt a / 4) := by ring
    rw [hx, sub_zero, sub_zero, neg_sq, div_pow, mul_pow, div_pow, div_pow, hsa, hs7a]; ring
  · simp only [sub_zero, sub_self, zero_pow two_ne_zero, add_zero, div_pow, hsa, hs7a]; ring
  · have hx : Real.sqrt a / 4 - Real.sqrt a = -(3 * Real.sqrt a / 4) := by ring
    rw [hx, sub_zero, sub_self, zero_pow two_ne_zero, add_zero, neg_sq, div_pow, mul_pow,
      div_pow, hsa, hs7a]; ring
  · simp only [zero_sub, neg_sq, sub_self, zero_pow two_ne_zero, add_zero, hsa]; ring

end EdgeLengths

/-! ### 3. Longest-Edge Bisection Step, Lemma `\label{lem:recurrence}`, and Admissible Orbit -/

section BisectionAndRecurrence

/-- Longest-edge bisection transition `T₁ ⟶ T₂` for `n`-simplices in `ℝ³`: `T₂` is obtained
(up to vertex permutation `e`) by bisecting an edge `{i, j}` of `T₁` attaining
`T₁.maxEdgeLength` and replacing vertex `i` with `midpoint ℝ (T₁.points i) (T₁.points j)`. -/
def IsLongestEdgeBisectionStep {n : ℕ} (T₁ T₂ : Affine.Simplex ℝ Euc3 n) : Prop :=
  ∃ (i j : Fin (n + 1)) (e : Fin (n + 1) ≃ Fin (n + 1)),
    i ≠ j ∧ dist (T₁.points i) (T₁.points j) = T₁.maxEdgeLength ∧
      ∀ k : Fin (n + 1),
        T₂.points (e k) = if k = i then midpoint ℝ (T₁.points i) (T₁.points j) else T₁.points k

theorem isLongestEdgeBisectionStep_def {n : ℕ} (T₁ T₂ : Affine.Simplex ℝ Euc3 n) :
    IsLongestEdgeBisectionStep T₁ T₂ =
      ∃ (i j : Fin (n + 1)) (e : Fin (n + 1) ≃ Fin (n + 1)),
        i ≠ j ∧ dist (T₁.points i) (T₁.points j) = T₁.maxEdgeLength ∧
          ∀ k : Fin (n + 1),
            T₂.points (e k) =
              if k = i then midpoint ℝ (T₁.points i) (T₁.points j) else T₁.points k := rfl

/-- Every longest-edge bisection child has its closed simplex contained in the parent's closed
simplex. -/
theorem IsLongestEdgeBisectionStep.closedSimplex_subset {n : ℕ}
    {T₁ T₂ : Affine.Simplex ℝ Euc3 n} (h : IsLongestEdgeBisectionStep T₁ T₂) :
    T₂.closedSimplex ⊆ T₁.closedSimplex := by
  rcases h with ⟨i, j, e, -, -, he⟩
  rw [Affine.Simplex.closedSimplex_def]
  refine convexHull_min ?_ T₁.convex_closedSimplex
  rintro _ ⟨k, rfl⟩
  have hk := he (e.symm k)
  rw [Equiv.apply_symm_apply] at hk
  rw [hk]
  split_ifs
  · have hmem : midpoint ℝ (T₁.points i) (T₁.points j) =
        (1 / 2 : ℝ) • T₁.points i + (1 / 2 : ℝ) • T₁.points j := by
      rw [midpoint_eq_smul_add, invOf_eq_inv, one_div, smul_add]
    rw [hmem]
    exact T₁.convex_closedSimplex (T₁.point_mem_closedSimplex i) (T₁.point_mem_closedSimplex j)
      (by norm_num) (by norm_num) (by norm_num)
  · exact T₁.point_mem_closedSimplex _

/-- Affine isometries preserve `IsLongestEdgeBisectionStep`. -/
theorem IsLongestEdgeBisectionStep.map {n : ℕ} {T₁ T₂ : Affine.Simplex ℝ Euc3 n}
    (h : IsLongestEdgeBisectionStep T₁ T₂) (f : Euc3 ≃ᵃⁱ[ℝ] Euc3) :
    IsLongestEdgeBisectionStep
      (T₁.map f.toAffineMap f.injective) (T₂.map f.toAffineMap f.injective) := by
  rcases h with ⟨i, j, e, hij, hlen, he⟩
  refine ⟨i, j, e, hij, ?_, fun k ↦ ?_⟩
  · simp only [Affine.Simplex.maxEdgeLength_map_isometry]
    change dist (f (T₁.points i)) (f (T₁.points j)) = T₁.maxEdgeLength
    rw [f.dist_map, hlen]
  · change f (T₂.points (e k)) =
      if k = i then midpoint ℝ (f (T₁.points i)) (f (T₁.points j)) else f (T₁.points k)
    rw [he k]
    split_ifs
    · exact f.toAffineEquiv.toAffineMap.map_midpoint (T₁.points i) (T₁.points j)
    · rfl

/-- Reindexing vertices on the right preserves `IsLongestEdgeBisectionStep`. -/
theorem IsLongestEdgeBisectionStep.reindex_right {n : ℕ} {T₁ T₂ : Affine.Simplex ℝ Euc3 n}
    (h : IsLongestEdgeBisectionStep T₁ T₂) (σ : Fin (n + 1) ≃ Fin (n + 1)) :
    IsLongestEdgeBisectionStep T₁ (T₂.reindex σ) := by
  rcases h with ⟨i, j, e, hij, hlen, he⟩
  refine ⟨i, j, e.trans σ, hij, hlen, fun k ↦ ?_⟩
  simpa [Affine.Simplex.reindex_points] using he k

/-- Existence of a bisected child simplex `T₂` from `T₁` along any edge `{i, j}` (`i ≠ j`)
attaining `T₁.maxEdgeLength`. -/
theorem exists_bisectChild {n : ℕ} (T₁ : Affine.Simplex ℝ Euc3 n) {i j : Fin (n + 1)}
    (hij : i ≠ j) (hlen : dist (T₁.points i) (T₁.points j) = T₁.maxEdgeLength) :
    ∃ T₂ : Affine.Simplex ℝ Euc3 n,
      IsLongestEdgeBisectionStep T₁ T₂ ∧
      ∀ k : Fin (n + 1),
        T₂.points k = if k = i then midpoint ℝ (T₁.points i) (T₁.points j) else T₁.points k := by
  let pts : Fin (n + 1) → Euc3 :=
    fun k ↦ if k = i then midpoint ℝ (T₁.points i) (T₁.points j) else T₁.points k
  have haff : AffineIndependent ℝ pts := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ pts j]
    have hT₁_li : LinearIndependent ℝ (fun k : {x : Fin (n + 1) // x ≠ j} ↦
        T₁.points k.1 -ᵥ T₁.points j) :=
      (affineIndependent_iff_linearIndependent_vsub ℝ T₁.points j).mp T₁.independent
    have hpts_j : pts j = T₁.points j := by simp [pts, hij.symm]
    have hvec : ∀ k : {x : Fin (n + 1) // x ≠ j},
        pts k.1 -ᵥ pts j =
          (if k.1 = i then (1 / 2 : ℝ) else 1) • (T₁.points k.1 -ᵥ T₁.points j) := by
      intro k
      rw [hpts_j]
      dsimp [pts]
      split_ifs with hki
      · subst hki
        change midpoint ℝ (T₁.points k.1) (T₁.points j) -ᵥ T₁.points j =
          (1 / 2 : ℝ) • (T₁.points k.1 -ᵥ T₁.points j)
        rw [midpoint_vsub_right, invOf_eq_inv, one_div]
      · simp
    refine Fintype.linearIndependent_iff.mpr fun c hc k ↦ ?_
    let c' : {x : Fin (n + 1) // x ≠ j} → ℝ :=
      fun m ↦ c m * (if m.1 = i then (1 / 2 : ℝ) else 1)
    have hc' : ∑ m : {x : Fin (n + 1) // x ≠ j}, c' m • (T₁.points m.1 -ᵥ T₁.points j) = 0 := by
      rw [← hc]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [hvec m, smul_smul]
    have hm0 := Fintype.linearIndependent_iff.mp hT₁_li c' hc' k
    dsimp [c'] at hm0
    split_ifs at hm0
    · linarith
    · linarith
  exact ⟨⟨pts, haff⟩, ⟨i, j, Equiv.refl _, hij, hlen, fun _ ↦ rfl⟩, fun _ ↦ rfl⟩

/-- First bisection step `E(a) ⟶ O(a)` along the unique longest edge `AD` (`{0, 3}`). -/
theorem isLongestEdgeBisectionStep_familyE_familyO {a : ℝ} (ha : 0 < a) :
    IsLongestEdgeBisectionStep (familyE ha) (familyO ha) := by
  refine ⟨0, 3, Equiv.swap (2 : Fin 4) 3, by decide,
    (familyE_unique_longest_edge ha).1, fun k ↦ ?_⟩
  fin_cases k <;> rfl

/-- Second bisection step `O(a) ⟶ F(a)` along the tied longest edge `BD` (`{1, 2}`). -/
theorem isLongestEdgeBisectionStep_familyO_familyF {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    IsLongestEdgeBisectionStep (familyO ha) (familyF ha) := by
  refine ⟨2, 1, Equiv.swap (1 : Fin 4) 2, by decide, ?_, fun k ↦ ?_⟩
  · rw [dist_comm]
    exact (familyO_longest_edge_tie ha ha1).1
  · fin_cases k
    · rfl
    · rfl
    · simp [midpointN_def, midpoint_comm]
    · rfl

/-- Exact recurrence: `F(a)` (with vertices `(M, N, B, C)`) is congruent to `E(a / 2)` via a
global affine isometry equivalence of `ℝ³`. -/
theorem exists_affineIsometryEquiv_familyF_familyE_half {a : ℝ} (ha : 0 < a) :
    ∃ f : Euc3 ≃ᵃⁱ[ℝ] Euc3,
      (familyF ha).map f.toAffineMap f.injective = familyE (half_pos ha) := by
  obtain ⟨f01, f02, f03, f12, f13, f23⟩ := familyF_edge_sq ha
  obtain ⟨e01, e02, e03, e12, e13, e23⟩ := familyE_edge_sq (half_pos ha)
  have hdist : ∀ i j : Fin 4,
      dist ((familyF ha).points i) ((familyF ha).points j) =
        dist ((familyE (half_pos ha)).points i) ((familyE (half_pos ha)).points j) := by
    intro i j
    refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
    fin_cases i <;> fin_cases j <;>
      dsimp only [Fin.reduceFinMk] <;>
      change dist ((familyF ha).points _) ((familyF ha).points _) ^ 2 =
        dist ((familyE (half_pos ha)).points _) ((familyE (half_pos ha)).points _) ^ 2
    · rw [dist_self, dist_self]
    · rw [f01, e01]
    · rw [f02, e02]
    · rw [f03, e03]
    · rw [dist_comm ((familyF ha).points 1), dist_comm ((familyE _).points 1), f01, e01]
    · rw [dist_self, dist_self]
    · rw [f12, e12]
    · rw [f13, e13]
    · rw [dist_comm ((familyF ha).points 2), dist_comm ((familyE _).points 2), f02, e02]
    · rw [dist_comm ((familyF ha).points 2), dist_comm ((familyE _).points 2), f12, e12]
    · rw [dist_self, dist_self]
    · rw [f23, e23]
    · rw [dist_comm ((familyF ha).points 3), dist_comm ((familyE _).points 3), f03, e03]
    · rw [dist_comm ((familyF ha).points 3), dist_comm ((familyE _).points 3), f13, e13]
    · rw [dist_comm ((familyF ha).points 3), dist_comm ((familyE _).points 3), f23, e23]
    · rw [dist_self, dist_self]
  obtain ⟨f, hf⟩ :=
    EuclideanGeometry.exists_affineIsometryEquiv_of_dist_eq
      (familyF ha).points (familyE (half_pos ha)).points hdist
  refine ⟨f, Affine.Simplex.ext fun k ↦ ?_⟩
  exact hf k

/-- Geometric shape parameter sequence `a_k = 2^{-k}`. -/
noncomputable def aSeq (k : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ k

theorem aSeq_def (k : ℕ) : aSeq k = (2 : ℝ)⁻¹ ^ k := rfl

@[simp]
theorem aSeq_zero : aSeq 0 = 1 := by simp [aSeq_def]

/-- Successive shape parameters satisfy `a_{k + 1} = a_k / 2`. -/
theorem aSeq_succ (k : ℕ) : aSeq (k + 1) = aSeq k / 2 := by
  rw [aSeq_def, aSeq_def, pow_succ, div_eq_mul_inv]

/-- Every shape parameter `a_k = 2^{-k}` is strictly positive. -/
theorem aSeq_pos (k : ℕ) : 0 < aSeq k := by
  rw [aSeq_def]
  positivity

/-- Every shape parameter `a_k = 2^{-k}` satisfies `a_k ≤ 1`. -/
theorem aSeq_le_one (k : ℕ) : aSeq k ≤ 1 := by
  rw [aSeq_def]
  exact pow_le_one₀ (by norm_num) (by norm_num)

private lemma familyE_congr {a b : ℝ} (hab : a = b) (ha : 0 < a) (hb : 0 < b) :
    familyE ha = familyE hb := by
  subst hab; rfl

/-- Reverse direction of the two-step congruence recurrence mapping `E(a / 2)` onto `F(a)`. -/
theorem exists_affineIsometryEquiv_familyE_half_familyF {a : ℝ} (ha : 0 < a) :
    ∃ g : Euc3 ≃ᵃⁱ[ℝ] Euc3,
      (familyE (half_pos ha)).map g.toAffineMap g.injective = familyF ha := by
  obtain ⟨f, hf⟩ := exists_affineIsometryEquiv_familyF_familyE_half ha
  refine ⟨f.symm, Affine.Simplex.ext fun k ↦ ?_⟩
  have hk := congrArg (fun S : Affine.Simplex ℝ Euc3 3 ↦ f.symm (S.points k)) hf
  change f.symm ((familyE (half_pos ha)).points k) = (familyF ha).points k
  rw [← hk]
  exact f.symm_apply_apply ((familyF ha).points k)

/-- Cumulative affine isometry mapping `E(a_k)` (resp. `O(a_k)`) onto the `2k`-th (resp.
`(2k + 1)`-st) tetrahedron in the bisection orbit starting from `E(1)`. -/
noncomputable def orbitIso : ℕ → Euc3 ≃ᵃⁱ[ℝ] Euc3
  | 0 => AffineIsometryEquiv.refl ℝ Euc3
  | k + 1 => (exists_affineIsometryEquiv_familyE_half_familyF (aSeq_pos k)).choose.trans
      (orbitIso k)

/-- The initial cumulative affine isometry `orbitIso 0` is the identity on `ℝ³`. -/
theorem orbitIso_zero : orbitIso 0 = AffineIsometryEquiv.refl ℝ Euc3 := rfl

/-- Transition compatibility linking `E(a_{k + 1})` under `orbitIso (k + 1)` with `F(a_k)` under
`orbitIso k`. -/
theorem orbitIso_succ_map_familyE (k : ℕ) :
    (familyE (aSeq_pos (k + 1))).map (orbitIso (k + 1)).toAffineMap (orbitIso (k + 1)).injective =
      (familyF (aSeq_pos k)).map (orbitIso k).toAffineMap (orbitIso k).injective := by
  have hhalf : familyE (aSeq_pos (k + 1)) = familyE (half_pos (aSeq_pos k)) :=
    familyE_congr (aSeq_succ k) _ _
  have hspec :=
    (exists_affineIsometryEquiv_familyE_half_familyF (aSeq_pos k)).choose_spec
  rw [hhalf]
  refine Affine.Simplex.ext fun j ↦ ?_
  have hj := congrArg (fun S : Affine.Simplex ℝ Euc3 3 ↦ (orbitIso k) (S.points j)) hspec
  exact hj

/-- The infinite longest-edge bisection sequence starting from `E(1)`:
`E_0 ⟶ O_0 ⟶ E_1 ⟶ O_1 ⟶ ...`, with `bisectOrbit (2 * k) ≅ E(2^{-k})` and
`bisectOrbit (2 * k + 1) ≅ O(2^{-k})`. -/
noncomputable def bisectOrbit (n : ℕ) : Affine.Simplex ℝ Euc3 3 :=
  if n % 2 = 0 then
    (familyE (aSeq_pos (n / 2))).map (orbitIso (n / 2)).toAffineMap (orbitIso (n / 2)).injective
  else
    (familyO (aSeq_pos (n / 2))).map (orbitIso (n / 2)).toAffineMap (orbitIso (n / 2)).injective

/-- Even orbit elements `bisectOrbit (2 * k)` are isometric images of `E(a_k)` under `orbitIso k`.
-/
theorem bisectOrbit_even (k : ℕ) :
    bisectOrbit (2 * k) =
      (familyE (aSeq_pos k)).map (orbitIso k).toAffineMap (orbitIso k).injective := by
  simp [bisectOrbit]

/-- Odd orbit elements `bisectOrbit (2 * k + 1)` are isometric images of `O(a_k)` under
`orbitIso k`. -/
theorem bisectOrbit_odd (k : ℕ) :
    bisectOrbit (2 * k + 1) =
      (familyO (aSeq_pos k)).map (orbitIso k).toAffineMap (orbitIso k).injective := by
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [bisectOrbit, hmod, hdiv]

/-- The bisection orbit starts at `E(1)`. -/
theorem bisectOrbit_zero : bisectOrbit 0 = familyE zero_lt_one := by
  rw [show (0 : ℕ) = 2 * 0 from rfl, bisectOrbit_even, orbitIso_zero]
  refine Affine.Simplex.ext fun k ↦ ?_
  change (familyE (aSeq_pos 0)).points k = (familyE zero_lt_one).points k
  rw [familyE_congr aSeq_zero (aSeq_pos 0) zero_lt_one]

/-- Every transition `bisectOrbit n ⟶ bisectOrbit (n + 1)` along the infinite bisection orbit is
a valid longest-edge bisection step. -/
theorem bisectOrbit_step (n : ℕ) :
    IsLongestEdgeBisectionStep (bisectOrbit n) (bisectOrbit (n + 1)) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [bisectOrbit_even, bisectOrbit_odd]
    exact (isLongestEdgeBisectionStep_familyE_familyO (aSeq_pos k)).map (orbitIso k)
  · rw [bisectOrbit_odd, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, bisectOrbit_even,
      orbitIso_succ_map_familyE]
    exact (isLongestEdgeBisectionStep_familyO_familyF (aSeq_pos k) (aSeq_le_one k)).map (orbitIso k)

/-- The closed tetrahedra along `bisectOrbit` form a nested chain. -/
theorem bisectOrbit_closedSimplex_subset (n : ℕ) :
    (bisectOrbit (n + 1)).closedSimplex ⊆ (bisectOrbit n).closedSimplex :=
  (bisectOrbit_step n).closedSimplex_subset

end BisectionAndRecurrence

end Papers.arxiv_2608_23139
