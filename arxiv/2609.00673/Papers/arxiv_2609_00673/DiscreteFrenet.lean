module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dae Won Yoon, Chul Woo Lee, Jae won Lee,
   "Intrinsic Finite-Step Characterizations of Discrete General Helices", arXiv:2609.00673,
   https://arxiv.org/abs/2609.00673. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.FrenetSerretMatrix
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Discrete Frenet Data and Frame Reconstruction

Formalization of the discrete Frenet apparatus for polygonal space curves in
$\mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 3)`), together with the discrete fundamental theorem of
space curves, edge-length invariance, and the benchmark frame computation.

## Main declarations

- `Papers.«arxiv-2609.00673».edgeVec`, `Papers.«arxiv-2609.00673».edgeLength`,
  `Papers.«arxiv-2609.00673».unitEdgeTangent`, `Papers.«arxiv-2609.00673».HasNonzeroEdges`:
  edge vectors, edge lengths, unit edge tangents, and nondegeneracy of polygonal curves.
- `Papers.«arxiv-2609.00673».prevEdgeIdx`, `Papers.«arxiv-2609.00673».currEdgeIdx`,
  `Papers.«arxiv-2609.00673».prevFrameIdx`, `Papers.«arxiv-2609.00673».currFrameIdx`,
  `Papers.«arxiv-2609.00673».leftTorsionIdx`, `Papers.«arxiv-2609.00673».rightTorsionIdx`:
  interior index embeddings for consecutive edges, frames, and torsion steps.
- `Papers.«arxiv-2609.00673».IsFrenetPolygonalCurve`,
  `Papers.«arxiv-2609.00673».turningAngle`, `Papers.«arxiv-2609.00673».discreteBinormal`,
  `Papers.«arxiv-2609.00673».discreteNormal`, `Papers.«arxiv-2609.00673».torsionAngle`:
  Frenet-admissible polygons, turning angles $\theta_i \in (0, \pi)$, discrete Frenet frames
  $(T_i, N_i, B_i)$, and signed torsion angles $\phi_j \in (-\pi, \pi]$.
- `Papers.«arxiv-2609.00673».prev_unitEdgeTangent_eq`,
  `Papers.«arxiv-2609.00673».discreteBinormal_succ_eq`,
  `Papers.«arxiv-2609.00673».curr_unitEdgeTangent_succ_eq`,
  `Papers.«arxiv-2609.00673».discreteNormal_succ_eq`,
  `Papers.«arxiv-2609.00673».frenetTransferMatrix`,
  `Papers.«arxiv-2609.00673».frenetTransferMatrix_mem_SO3`,
  `Papers.«arxiv-2609.00673».frenetFrame_transition_matrix`:
  discrete Frenet transition equations and $SO(3)$ transfer matrix.
- `Papers.«arxiv-2609.00673».reconstructFrame`, `Papers.«arxiv-2609.00673».reconstructPolygon`,
  `Papers.«arxiv-2609.00673».exists_polygon_of_frenetData`,
  `Papers.«arxiv-2609.00673».exists_orientationPreserving_isometry_of_same_frenetData`:
  existence and uniqueness up to orientation-preserving rigid motion (discrete fundamental theorem).
- `Papers.«arxiv-2609.00673».reedgePolygon`: edge-length rescaling preserving unit tangents and
  all Frenet angle data.
- `Papers.«arxiv-2609.00673».frameBasicPolygon`: concrete two-edge frame benchmark.

## Source correspondence

- Section 2 (`arXiv:2609.00673`): `edgeVec`, `edgeLength`, `unitEdgeTangent`, `HasNonzeroEdges`,
  `IsFrenetPolygonalCurve`, `turningAngle`, `discreteBinormal`, `discreteNormal`, `torsionAngle`,
  `frenetTransferMatrix`, `frenetTransferMatrix_mem_SO3`, `frenetFrame_transition_matrix`,
  `cross3_unitEdgeTangent_succ`, `torsionAngle_eq_pi_iff_discreteBinormal_eq_neg`,
  `curr_unitEdgeTangent_succ_eq_prev_of_torsionAngle_eq_pi`, `reconstructFrame`,
  `reconstructPolygon`, `exists_polygon_of_frenetData`,
  `exists_orientationPreserving_isometry_of_same_frenetData`, `reedgePolygon`.
- `\eqref{eq:backward-tangent}`: `prev_unitEdgeTangent_eq`
- `\eqref{eq:torsion-convention}`: `discreteBinormal_succ_eq`
- `\eqref{eq:T-transition}`: `curr_unitEdgeTangent_succ_eq`
- `\eqref{eq:N-transition}`: `discreteNormal_succ_eq`
- `\label{ex:frame-basic}`: `frameBasicT0`, `frameBasicT1`, `frameBasicPolygon`,
  `turningAngle_frameBasicPolygon_zero`

-/

@[expose] public section

open Matrix WithLp
open scoped EuclideanSpace Matrix Real RealInnerProductSpace

namespace Papers.arxiv_2609_00673

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

section IndexHelpers

/-- Index of the incoming edge $T_{i-1}$ at interior vertex $i$. -/
def prevEdgeIdx {n : ℕ} (i : Fin (n - 1)) : Fin n :=
  ⟨i.1, Nat.lt_of_lt_pred i.2⟩

/-- Index of the outgoing edge $T_i$ at interior vertex $i$. -/
def currEdgeIdx {n : ℕ} (i : Fin (n - 1)) : Fin n :=
  ⟨i.1 + 1, by omega⟩

/-- Index of the preceding interior frame $(T_j, N_j, B_j)$ for a torsion step. -/
def prevFrameIdx {n : ℕ} (j : Fin (n - 2)) : Fin (n - 1) :=
  ⟨j.1, by omega⟩

/-- Index of the succeeding interior frame $(T_{j+1}, N_{j+1}, B_{j+1})$ for a torsion step. -/
def currFrameIdx {n : ℕ} (j : Fin (n - 2)) : Fin (n - 1) :=
  ⟨j.1 + 1, by omega⟩

/-- Index of the left torsion angle $\phi_j$ in a consecutive-torsion comparison. -/
def leftTorsionIdx {n : ℕ} (j : Fin (n - 3)) : Fin (n - 2) :=
  ⟨j.1, by omega⟩

/-- Index of the right torsion angle $\phi_{j+1}$ in a consecutive-torsion comparison. -/
def rightTorsionIdx {n : ℕ} (j : Fin (n - 3)) : Fin (n - 2) :=
  ⟨j.1 + 1, by omega⟩

@[simp, grind =] lemma prevEdgeIdx_val {n : ℕ} (i : Fin (n - 1)) : (prevEdgeIdx i).1 = i.1 := rfl
@[simp, grind =] lemma currEdgeIdx_val {n : ℕ} (i : Fin (n - 1)) :
    (currEdgeIdx i).1 = i.1 + 1 := rfl
@[simp, grind =] lemma prevFrameIdx_val {n : ℕ} (j : Fin (n - 2)) : (prevFrameIdx j).1 = j.1 := rfl
@[simp, grind =] lemma currFrameIdx_val {n : ℕ} (j : Fin (n - 2)) :
    (currFrameIdx j).1 = j.1 + 1 := rfl
@[simp, grind =] lemma leftTorsionIdx_val {n : ℕ} (j : Fin (n - 3)) :
    (leftTorsionIdx j).1 = j.1 := rfl
@[simp, grind =] lemma rightTorsionIdx_val {n : ℕ} (j : Fin (n - 3)) :
    (rightTorsionIdx j).1 = j.1 + 1 := rfl

/-- At torsion step $j$, the incoming edge of frame $j+1$ equals the outgoing edge of frame $j$. -/
@[simp, grind =] lemma prevEdgeIdx_currFrameIdx {n : ℕ} (j : Fin (n - 2)) :
    prevEdgeIdx (currFrameIdx j) = currEdgeIdx (prevFrameIdx j) := by ext; simp

/-- At consecutive torsion step $j$, the succeeding frame of `leftTorsionIdx j` equals the
preceding frame of `rightTorsionIdx j`. -/
@[simp, grind =] lemma currFrameIdx_leftTorsionIdx {n : ℕ} (j : Fin (n - 3)) :
    currFrameIdx (leftTorsionIdx j) = prevFrameIdx (rightTorsionIdx j) := by ext; simp

end IndexHelpers

section PolygonalEdges

/-- The $i$-th edge vector $P_{i+1} - P_i$ of a polygonal curve
$P : \mathrm{Fin}(n+1) \to \mathbb{R}^3$. -/
def edgeVec {n : ℕ} (P : Fin (n + 1) → ℝ³) (i : Fin n) : ℝ³ := P i.succ - P i.castSucc

/-- Definitional unfolding of `edgeVec`. -/
lemma edgeVec_def {n : ℕ} (P : Fin (n + 1) → ℝ³) (i : Fin n) :
    edgeVec P i = P i.succ - P i.castSucc := rfl

/-- The Euclidean length $\|P_{i+1} - P_i\|$ of the $i$-th edge of $P$. -/
noncomputable def edgeLength {n : ℕ} (P : Fin (n + 1) → ℝ³) (i : Fin n) : ℝ := ‖edgeVec P i‖

/-- Definitional unfolding of `edgeLength`. -/
lemma edgeLength_def {n : ℕ} (P : Fin (n + 1) → ℝ³) (i : Fin n) :
    edgeLength P i = ‖edgeVec P i‖ := rfl

/-- The unit edge tangent $T_i = \|P_{i+1} - P_i\|^{-1}(P_{i+1} - P_i)$ of $P$. -/
noncomputable def unitEdgeTangent {n : ℕ} (P : Fin (n + 1) → ℝ³) (i : Fin n) : ℝ³ :=
  (edgeLength P i)⁻¹ • edgeVec P i

/-- Definitional unfolding of `unitEdgeTangent`. -/
lemma unitEdgeTangent_def {n : ℕ} (P : Fin (n + 1) → ℝ³) (i : Fin n) :
    unitEdgeTangent P i = (edgeLength P i)⁻¹ • edgeVec P i := rfl

/-- A polygonal curve $P$ has nonzero edges if $P_{i+1} \neq P_i$ for every edge index $i$. -/
def HasNonzeroEdges {n : ℕ} (P : Fin (n + 1) → ℝ³) : Prop := ∀ i : Fin n, P i.succ ≠ P i.castSucc

/-- Definitional unfolding of `HasNonzeroEdges`. -/
lemma hasNonzeroEdges_def {n : ℕ} (P : Fin (n + 1) → ℝ³) :
    HasNonzeroEdges P ↔ ∀ i : Fin n, P i.succ ≠ P i.castSucc := Iff.rfl

/-- Characterization of `HasNonzeroEdges` in terms of nonvanishing edge vectors. -/
lemma hasNonzeroEdges_iff {n : ℕ} (P : Fin (n + 1) → ℝ³) :
    HasNonzeroEdges P ↔ ∀ i : Fin n, edgeVec P i ≠ 0 := by
  simp [hasNonzeroEdges_def, edgeVec_def, sub_ne_zero]

/-- If `HasNonzeroEdges P`, every edge vector is nonzero. -/
theorem edgeVec_ne_zero {n : ℕ} {P : Fin (n + 1) → ℝ³} (hP : HasNonzeroEdges P) (i : Fin n) :
    edgeVec P i ≠ 0 :=
  (hasNonzeroEdges_iff P).mp hP i

/-- If `HasNonzeroEdges P`, every edge length is strictly positive. -/
theorem edgeLength_pos {n : ℕ} {P : Fin (n + 1) → ℝ³} (hP : HasNonzeroEdges P) (i : Fin n) :
    0 < edgeLength P i :=
  norm_pos_iff.mpr (edgeVec_ne_zero hP i)

/-- If `HasNonzeroEdges P`, every unit edge tangent has Euclidean norm $1$. -/
@[simp]
theorem norm_unitEdgeTangent {n : ℕ} {P : Fin (n + 1) → ℝ³} (hP : HasNonzeroEdges P) (i : Fin n) :
    ‖unitEdgeTangent P i‖ = 1 := by
  rw [unitEdgeTangent_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (edgeLength_pos hP i),
    ← edgeLength_def, inv_mul_cancel₀ (edgeLength_pos hP i).ne']

/-- If `HasNonzeroEdges P`, every unit edge tangent satisfies $\langle T_i, T_i \rangle = 1$. -/
theorem inner_self_unitEdgeTangent {n : ℕ} {P : Fin (n + 1) → ℝ³} (hP : HasNonzeroEdges P)
    (i : Fin n) : ⟪unitEdgeTangent P i, unitEdgeTangent P i⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_unitEdgeTangent hP i, one_pow]

/-- Every edge vector equals its length times its unit edge tangent (even if an edge vanishes). -/
theorem edgeVec_eq_edgeLength_smul_unitEdgeTangent {n : ℕ} (P : Fin (n + 1) → ℝ³) (i : Fin n) :
    edgeVec P i = edgeLength P i • unitEdgeTangent P i := by
  by_cases h0 : edgeLength P i = 0
  · have hv : edgeVec P i = 0 := norm_eq_zero.mp (by simpa [edgeLength_def] using h0)
    simp [hv, h0]
  · rw [unitEdgeTangent_def, smul_smul, mul_inv_cancel₀ h0, one_smul]

end PolygonalEdges

section FrenetPolygonalCurve

/-- A polygonal curve $P : \mathrm{Fin}(n+1) \to \mathbb{R}^3$ is a Frenet polygonal curve if it
has nonzero edges and consecutive unit edge tangents satisfy $T_{i-1} \times T_i \neq 0$ at every
interior vertex. -/
def IsFrenetPolygonalCurve {n : ℕ} (P : Fin (n + 1) → ℝ³) : Prop :=
  HasNonzeroEdges P ∧
    ∀ i : Fin (n - 1),
      InnerProductGeometry.cross3
        (unitEdgeTangent P (prevEdgeIdx i)) (unitEdgeTangent P (currEdgeIdx i)) ≠ 0

/-- Definitional unfolding of `IsFrenetPolygonalCurve`. -/
lemma isFrenetPolygonalCurve_def {n : ℕ} (P : Fin (n + 1) → ℝ³) :
    IsFrenetPolygonalCurve P ↔
      HasNonzeroEdges P ∧
        ∀ i : Fin (n - 1),
          InnerProductGeometry.cross3
            (unitEdgeTangent P (prevEdgeIdx i)) (unitEdgeTangent P (currEdgeIdx i)) ≠ 0 :=
  Iff.rfl

/-- A Frenet polygonal curve has nonzero edges. -/
theorem IsFrenetPolygonalCurve.hasNonzeroEdges {n : ℕ} {P : Fin (n + 1) → ℝ³}
    (hP : IsFrenetPolygonalCurve P) : HasNonzeroEdges P :=
  hP.1

/-- At each interior vertex of a Frenet polygonal curve, $T_{i-1} \times T_i \neq 0$. -/
theorem IsFrenetPolygonalCurve.cross3_ne_zero {n : ℕ} {P : Fin (n + 1) → ℝ³}
    (hP : IsFrenetPolygonalCurve P) (i : Fin (n - 1)) :
    InnerProductGeometry.cross3
      (unitEdgeTangent P (prevEdgeIdx i)) (unitEdgeTangent P (currEdgeIdx i)) ≠ 0 :=
  hP.2 i

private lemma cross3_ne_zero_iff_abs_inner_lt_one {u v : ℝ³} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    InnerProductGeometry.cross3 u v ≠ 0 ↔ |⟪u, v⟫| < 1 := by
  have hle : |⟪u, v⟫| ≤ 1 := by
    simpa [hu, hv, mul_one] using abs_real_inner_le_norm u v
  have hsq : ‖InnerProductGeometry.cross3 u v‖ ^ 2 = 1 - ⟪u, v⟫ ^ 2 := by
    rw [InnerProductGeometry.norm_cross3_sq, hu, hv]
    ring
  rw [← norm_ne_zero_iff, ne_eq, ← sq_eq_zero_iff, hsq, sub_eq_zero, eq_comm, sq_eq_one_iff]
  constructor
  · intro hne
    refine lt_of_le_of_ne hle ?_
    intro habs
    rcases eq_or_eq_neg_of_abs_eq habs with h1 | h1 <;> exact hne (by simp [h1])
  · intro hlt h1
    rcases h1 with hpos | hneg
    · rw [hpos, abs_one] at hlt; exact lt_irrefl 1 hlt
    · rw [hneg, abs_neg, abs_one] at hlt; exact lt_irrefl 1 hlt

private lemma abs_inner_lt_one_iff_ne_and_ne_neg {u v : ℝ³} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    |⟪u, v⟫| < 1 ↔ v ≠ u ∧ v ≠ -u := by
  have hle : |⟪u, v⟫| ≤ 1 := by
    simpa [hu, hv, mul_one] using abs_real_inner_le_norm u v
  have hsub : ‖v - u‖ ^ 2 = 2 * (1 - ⟪u, v⟫) := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, hv, real_inner_comm v u]
    ring
  have hadd : ‖v + u‖ ^ 2 = 2 * (1 + ⟪u, v⟫) := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, hv, real_inner_comm v u]
    ring
  have hne1 : v ≠ u ↔ ⟪u, v⟫ ≠ 1 := by
    rw [ne_eq, ← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, hsub]
    constructor <;> intro h h' <;> apply h <;> linarith
  have hne2 : v ≠ -u ↔ ⟪u, v⟫ ≠ -1 := by
    rw [ne_eq, ← add_eq_zero_iff_eq_neg, ← norm_eq_zero, ← sq_eq_zero_iff, hadd]
    constructor <;> intro h h' <;> apply h <;> linarith
  rw [hne1, hne2, abs_lt]
  rcases abs_le.mp hle with ⟨hle1, hle2⟩
  exact ⟨fun ⟨h1, h2⟩ => ⟨h2.ne, h1.ne'⟩,
    fun ⟨h1, hm1⟩ => ⟨lt_of_le_of_ne hle1 hm1.symm, lt_of_le_of_ne hle2 h1⟩⟩

/-- Characterization of `IsFrenetPolygonalCurve` by strict Cauchy–Schwarz inequality
$|\langle T_{i-1}, T_i \rangle| < 1$ at every interior vertex. -/
theorem isFrenetPolygonalCurve_iff_abs_inner_lt_one {n : ℕ} (P : Fin (n + 1) → ℝ³) :
    IsFrenetPolygonalCurve P ↔
      HasNonzeroEdges P ∧
        ∀ i : Fin (n - 1),
          |⟪unitEdgeTangent P (prevEdgeIdx i), unitEdgeTangent P (currEdgeIdx i)⟫| < 1 := by
  constructor
  · rintro ⟨hP, hcr⟩
    exact ⟨hP, fun i => (cross3_ne_zero_iff_abs_inner_lt_one
      (norm_unitEdgeTangent hP _) (norm_unitEdgeTangent hP _)).mp (hcr i)⟩
  · rintro ⟨hP, hlt⟩
    exact ⟨hP, fun i => (cross3_ne_zero_iff_abs_inner_lt_one
      (norm_unitEdgeTangent hP _) (norm_unitEdgeTangent hP _)).mpr (hlt i)⟩

/-- Characterization of `IsFrenetPolygonalCurve` as nonzero edges with consecutive unit edge
tangents neither parallel ($T_i \neq T_{i-1}$) nor antiparallel ($T_i \neq -T_{i-1}$). -/
theorem isFrenetPolygonalCurve_iff_not_parallel {n : ℕ} (P : Fin (n + 1) → ℝ³) :
    IsFrenetPolygonalCurve P ↔
      HasNonzeroEdges P ∧
        ∀ i : Fin (n - 1),
          unitEdgeTangent P (currEdgeIdx i) ≠ unitEdgeTangent P (prevEdgeIdx i) ∧
            unitEdgeTangent P (currEdgeIdx i) ≠ -unitEdgeTangent P (prevEdgeIdx i) := by
  rw [isFrenetPolygonalCurve_iff_abs_inner_lt_one]
  refine and_congr_right fun hP => forall_congr' fun i => ?_
  exact abs_inner_lt_one_iff_ne_and_ne_neg (norm_unitEdgeTangent hP _) (norm_unitEdgeTangent hP _)

/-- Characterization of `IsFrenetPolygonalCurve` by linear independence (no scalar multiple
$T_i = c T_{i-1}$) at every interior vertex. -/
theorem isFrenetPolygonalCurve_iff_not_smul {n : ℕ} (P : Fin (n + 1) → ℝ³) :
    IsFrenetPolygonalCurve P ↔
      HasNonzeroEdges P ∧
        ∀ i : Fin (n - 1), ∀ c : ℝ,
          unitEdgeTangent P (currEdgeIdx i) ≠ c • unitEdgeTangent P (prevEdgeIdx i) := by
  rw [isFrenetPolygonalCurve_iff_not_parallel]
  refine and_congr_right fun hP => forall_congr' fun i => ?_
  constructor
  · rintro ⟨hne1, hne2⟩ c hc
    have h1 : ‖unitEdgeTangent P (currEdgeIdx i)‖ = 1 := norm_unitEdgeTangent hP _
    rw [hc, norm_smul, norm_unitEdgeTangent hP _, mul_one, Real.norm_eq_abs] at h1
    rcases eq_or_eq_neg_of_abs_eq h1 with rfl | rfl
    · exact hne1 (by simpa using hc)
    · exact hne2 (by simpa using hc)
  · intro h
    exact ⟨by simpa using h 1, by simpa using h (-1)⟩

end FrenetPolygonalCurve

section TurningAngleAndFrame

/-- The discrete turning angle $\theta_i = \arccos\langle T_{i-1}, T_i \rangle$ at interior vertex
$i$ (in Lean 0-based indexing, `i : Fin (n - 1)` corresponds to interior vertex $i+1$). -/
noncomputable def turningAngle {n : ℕ} (P : Fin (n + 1) → ℝ³) (i : Fin (n - 1)) : ℝ :=
  Real.arccos ⟪unitEdgeTangent P (prevEdgeIdx i), unitEdgeTangent P (currEdgeIdx i)⟫

/-- Definitional unfolding of `turningAngle`. -/
lemma turningAngle_def {n : ℕ} (P : Fin (n + 1) → ℝ³) (i : Fin (n - 1)) :
    turningAngle P i =
      Real.arccos ⟪unitEdgeTangent P (prevEdgeIdx i), unitEdgeTangent P (currEdgeIdx i)⟫ :=
  rfl

/-- Under `HasNonzeroEdges P`, `turningAngle P i` agrees with the Euclidean unoriented angle
`InnerProductGeometry.angle` between consecutive unit edge tangents. -/
theorem turningAngle_eq_angle {n : ℕ} {P : Fin (n + 1) → ℝ³} (hP : HasNonzeroEdges P)
    (i : Fin (n - 1)) :
    turningAngle P i =
      InnerProductGeometry.angle
        (unitEdgeTangent P (prevEdgeIdx i)) (unitEdgeTangent P (currEdgeIdx i)) := by
  rw [turningAngle_def, InnerProductGeometry.angle, norm_unitEdgeTangent hP,
    norm_unitEdgeTangent hP, mul_one, div_one]

/-- Under `IsFrenetPolygonalCurve P`, the turning angle lies in the open interval $(0, \pi)$. -/
theorem turningAngle_mem_Ioo {n : ℕ} {P : Fin (n + 1) → ℝ³} (hP : IsFrenetPolygonalCurve P)
    (i : Fin (n - 1)) : turningAngle P i ∈ Set.Ioo 0 π := by
  have hlt := ((isFrenetPolygonalCurve_iff_abs_inner_lt_one P).mp hP).2 i
  rcases abs_lt.mp hlt with ⟨hm1, hp1⟩
  exact ⟨Real.arccos_pos.mpr hp1, Real.arccos_lt_pi.mpr hm1⟩

/-- Cosine of the turning angle: $\cos \theta_i = \langle T_{i-1}, T_i \rangle$. -/
theorem cos_turningAngle {n : ℕ} {P : Fin (n + 1) → ℝ³} (hP : HasNonzeroEdges P)
    (i : Fin (n - 1)) :
    Real.cos (turningAngle P i) =
      ⟪unitEdgeTangent P (prevEdgeIdx i), unitEdgeTangent P (currEdgeIdx i)⟫ := by
  have hle : |⟪unitEdgeTangent P (prevEdgeIdx i), unitEdgeTangent P (currEdgeIdx i)⟫| ≤ 1 := by
    simpa [norm_unitEdgeTangent hP] using
      abs_real_inner_le_norm (unitEdgeTangent P (prevEdgeIdx i)) (unitEdgeTangent P (currEdgeIdx i))
  rcases abs_le.mp hle with ⟨hm1, hp1⟩
  exact Real.cos_arccos hm1 hp1

/-- Under `IsFrenetPolygonalCurve P`, $\sin \theta_i > 0$. -/
theorem sin_turningAngle_pos {n : ℕ} {P : Fin (n + 1) → ℝ³} (hP : IsFrenetPolygonalCurve P)
    (i : Fin (n - 1)) : 0 < Real.sin (turningAngle P i) :=
  Real.sin_pos_of_mem_Ioo (turningAngle_mem_Ioo hP i)

/-- Under `HasNonzeroEdges P`, $\sin \theta_i = \|T_{i-1} \times T_i\|$. -/
theorem sin_turningAngle_eq_norm_cross3 {n : ℕ} {P : Fin (n + 1) → ℝ³} (hP : HasNonzeroEdges P)
    (i : Fin (n - 1)) :
    Real.sin (turningAngle P i) =
      ‖InnerProductGeometry.cross3
        (unitEdgeTangent P (prevEdgeIdx i)) (unitEdgeTangent P (currEdgeIdx i))‖ := by
  rw [turningAngle_eq_angle hP i]
  have h := InnerProductGeometry.norm_ofLp_crossProduct
    (unitEdgeTangent P (prevEdgeIdx i)) (unitEdgeTangent P (currEdgeIdx i))
  rw [norm_unitEdgeTangent hP, norm_unitEdgeTangent hP, one_mul, one_mul] at h
  simpa [InnerProductGeometry.cross3_def] using h.symm

/-- The discrete binormal vector $B_i = \|T_{i-1} \times T_i\|^{-1}(T_{i-1} \times T_i)$. -/
noncomputable def discreteBinormal {n : ℕ} (P : Fin (n + 1) → ℝ³) (i : Fin (n - 1)) : ℝ³ :=
  ‖InnerProductGeometry.cross3
      (unitEdgeTangent P (prevEdgeIdx i)) (unitEdgeTangent P (currEdgeIdx i))‖⁻¹ •
    InnerProductGeometry.cross3
      (unitEdgeTangent P (prevEdgeIdx i)) (unitEdgeTangent P (currEdgeIdx i))

/-- Definitional unfolding of `discreteBinormal`. -/
lemma discreteBinormal_def {n : ℕ} (P : Fin (n + 1) → ℝ³) (i : Fin (n - 1)) :
    discreteBinormal P i =
      ‖InnerProductGeometry.cross3
          (unitEdgeTangent P (prevEdgeIdx i)) (unitEdgeTangent P (currEdgeIdx i))‖⁻¹ •
        InnerProductGeometry.cross3
          (unitEdgeTangent P (prevEdgeIdx i)) (unitEdgeTangent P (currEdgeIdx i)) :=
  rfl

/-- The discrete normal vector $N_i = B_i \times T_i$. -/
noncomputable def discreteNormal {n : ℕ} (P : Fin (n + 1) → ℝ³) (i : Fin (n - 1)) : ℝ³ :=
  InnerProductGeometry.cross3 (discreteBinormal P i) (unitEdgeTangent P (currEdgeIdx i))

/-- Definitional unfolding of `discreteNormal`. -/
lemma discreteNormal_def {n : ℕ} (P : Fin (n + 1) → ℝ³) (i : Fin (n - 1)) :
    discreteNormal P i =
      InnerProductGeometry.cross3 (discreteBinormal P i) (unitEdgeTangent P (currEdgeIdx i)) :=
  rfl

/-- Under `IsFrenetPolygonalCurve P`, the discrete binormal has unit norm. -/
@[simp]
theorem norm_discreteBinormal {n : ℕ} {P : Fin (n + 1) → ℝ³} (hP : IsFrenetPolygonalCurve P)
    (i : Fin (n - 1)) : ‖discreteBinormal P i‖ = 1 := by
  rw [discreteBinormal_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hP.cross3_ne_zero i))

/-- The outgoing edge tangent $T_i$ is orthogonal to the discrete binormal $B_i$. -/
@[simp]
theorem inner_currEdgeTangent_discreteBinormal {n : ℕ} (P : Fin (n + 1) → ℝ³)
    (i : Fin (n - 1)) :
    ⟪unitEdgeTangent P (currEdgeIdx i), discreteBinormal P i⟫ = 0 := by
  rw [discreteBinormal_def, real_inner_smul_right, InnerProductGeometry.inner_cross3_self,
    mul_zero]

/-- The discrete binormal $B_i$ is orthogonal to the outgoing edge tangent $T_i$. -/
@[simp]
theorem inner_discreteBinormal_currEdgeTangent {n : ℕ} (P : Fin (n + 1) → ℝ³)
    (i : Fin (n - 1)) :
    ⟪discreteBinormal P i, unitEdgeTangent P (currEdgeIdx i)⟫ = 0 := by
  rw [real_inner_comm, inner_currEdgeTangent_discreteBinormal]

/-- The incoming edge tangent $T_{i-1}$ is orthogonal to the discrete binormal $B_i$. -/
@[simp]
theorem inner_prevEdgeTangent_discreteBinormal {n : ℕ} (P : Fin (n + 1) → ℝ³)
    (i : Fin (n - 1)) :
    ⟪unitEdgeTangent P (prevEdgeIdx i), discreteBinormal P i⟫ = 0 := by
  rw [discreteBinormal_def, real_inner_smul_right, InnerProductGeometry.inner_self_cross3,
    mul_zero]

/-- The discrete binormal $B_i$ is orthogonal to the incoming edge tangent $T_{i-1}$. -/
@[simp]
theorem inner_discreteBinormal_prevEdgeTangent {n : ℕ} (P : Fin (n + 1) → ℝ³)
    (i : Fin (n - 1)) :
    ⟪discreteBinormal P i, unitEdgeTangent P (prevEdgeIdx i)⟫ = 0 := by
  rw [real_inner_comm, inner_prevEdgeTangent_discreteBinormal]

/-- Under `IsFrenetPolygonalCurve P`, the discrete normal has unit norm. -/
@[simp]
theorem norm_discreteNormal {n : ℕ} {P : Fin (n + 1) → ℝ³} (hP : IsFrenetPolygonalCurve P)
    (i : Fin (n - 1)) : ‖discreteNormal P i‖ = 1 := by
  rw [discreteNormal_def, InnerProductGeometry.norm_cross3_of_inner_eq_zero
      (inner_discreteBinormal_currEdgeTangent P i),
    norm_discreteBinormal hP i, norm_unitEdgeTangent hP.hasNonzeroEdges, mul_one]

/-- The outgoing edge tangent $T_i$ is orthogonal to the discrete normal $N_i$. -/
@[simp] theorem inner_currEdgeTangent_discreteNormal {n : ℕ} (P : Fin (n + 1) → ℝ³)
    (i : Fin (n - 1)) : ⟪unitEdgeTangent P (currEdgeIdx i), discreteNormal P i⟫ = 0 := by
  rw [discreteNormal_def, InnerProductGeometry.inner_cross3_self]

/-- The discrete normal $N_i$ is orthogonal to the outgoing edge tangent $T_i$. -/
@[simp] theorem inner_discreteNormal_currEdgeTangent {n : ℕ} (P : Fin (n + 1) → ℝ³)
    (i : Fin (n - 1)) : ⟪discreteNormal P i, unitEdgeTangent P (currEdgeIdx i)⟫ = 0 := by
  rw [real_inner_comm, inner_currEdgeTangent_discreteNormal]

/-- The discrete binormal $B_i$ is orthogonal to the discrete normal $N_i$. -/
@[simp] theorem inner_discreteBinormal_discreteNormal {n : ℕ} (P : Fin (n + 1) → ℝ³)
    (i : Fin (n - 1)) : ⟪discreteBinormal P i, discreteNormal P i⟫ = 0 := by
  rw [discreteNormal_def, InnerProductGeometry.inner_self_cross3]

/-- The discrete normal $N_i$ is orthogonal to the discrete binormal $B_i$. -/
@[simp] theorem inner_discreteNormal_discreteBinormal {n : ℕ} (P : Fin (n + 1) → ℝ³)
    (i : Fin (n - 1)) : ⟪discreteNormal P i, discreteBinormal P i⟫ = 0 := by
  rw [real_inner_comm, inner_discreteBinormal_discreteNormal]

/-- At each interior vertex of a Frenet polygonal curve, $(T_i, N_i, B_i)$ is a right-handed
orthonormal frame in $\mathbb{R}^3$. -/
theorem isRightHandedFrame3_discreteFrame {n : ℕ} {P : Fin (n + 1) → ℝ³}
    (hP : IsFrenetPolygonalCurve P) (i : Fin (n - 1)) :
    InnerProductGeometry.IsRightHandedFrame3
      (unitEdgeTangent P (currEdgeIdx i)) (discreteNormal P i) (discreteBinormal P i) := by
  rw [InnerProductGeometry.isRightHandedFrame3_iff]
  refine ⟨norm_unitEdgeTangent hP.hasNonzeroEdges _, norm_discreteNormal hP i,
    inner_currEdgeTangent_discreteNormal P i, ?_⟩
  rw [discreteNormal_def, InnerProductGeometry.cross3_cross3_right,
    inner_self_unitEdgeTangent hP.hasNonzeroEdges, inner_currEdgeTangent_discreteBinormal,
    one_smul, zero_smul, sub_zero]

/-- Cross product of consecutive unit tangents in terms of turning angle and binormal:
$T_{i-1} \times T_i = \sin \theta_i \, B_i$. -/
theorem cross3_prev_curr_unitEdgeTangent {n : ℕ} {P : Fin (n + 1) → ℝ³}
    (hP : IsFrenetPolygonalCurve P) (i : Fin (n - 1)) :
    InnerProductGeometry.cross3
        (unitEdgeTangent P (prevEdgeIdx i)) (unitEdgeTangent P (currEdgeIdx i)) =
      Real.sin (turningAngle P i) • discreteBinormal P i := by
  rw [discreteBinormal_def, smul_smul, ← sin_turningAngle_eq_norm_cross3 hP.hasNonzeroEdges i,
    mul_inv_cancel₀ (sin_turningAngle_pos hP i).ne', one_smul]

/-- **Backward tangent identity**: $T_{i-1} = \cos \theta_i \, T_i - \sin \theta_i \, N_i$. -/
theorem prev_unitEdgeTangent_eq {n : ℕ} {P : Fin (n + 1) → ℝ³}
    (hP : IsFrenetPolygonalCurve P) (i : Fin (n - 1)) :
    unitEdgeTangent P (prevEdgeIdx i) =
      Real.cos (turningAngle P i) • unitEdgeTangent P (currEdgeIdx i) -
        Real.sin (turningAngle P i) • discreteNormal P i := by
  have hf := isRightHandedFrame3_discreteFrame hP i
  have hexp := hf.eq_inner_smul_add (unitEdgeTangent P (prevEdgeIdx i))
  have hc : ⟪unitEdgeTangent P (currEdgeIdx i), unitEdgeTangent P (prevEdgeIdx i)⟫ =
      Real.cos (turningAngle P i) := by
    rw [real_inner_comm, cos_turningAngle hP.hasNonzeroEdges i]
  have hn : ⟪discreteNormal P i, unitEdgeTangent P (prevEdgeIdx i)⟫ =
      -Real.sin (turningAngle P i) := by
    rw [discreteNormal_def, ← InnerProductGeometry.tripleProduct3_eq_inner_cross3_left,
      InnerProductGeometry.tripleProduct3_cyclic, InnerProductGeometry.tripleProduct3_cyclic,
      InnerProductGeometry.tripleProduct3_swap_left, InnerProductGeometry.tripleProduct3_def,
      cross3_prev_curr_unitEdgeTangent hP i, real_inner_smul_right, hf.inner_b_b, mul_one]
  rw [hc, hn, inner_discreteBinormal_prevEdgeTangent, zero_smul, add_zero, neg_smul,
    ← sub_eq_add_neg] at hexp
  exact hexp

end TurningAngleAndFrame

section TorsionAndTransition

/-- The signed torsion angle $\phi_j \in (-\pi, \pi]$ between interior frames $j$ and $j+1$,
defined as the complex argument of
$\langle B_{j+1}, B_j \rangle - \mathrm{i}\langle B_{j+1}, N_j \rangle$. -/
noncomputable def torsionAngle {n : ℕ} (P : Fin (n + 1) → ℝ³) (j : Fin (n - 2)) : ℝ :=
  Complex.arg
    ⟨⟪discreteBinormal P (currFrameIdx j), discreteBinormal P (prevFrameIdx j)⟫,
      -⟪discreteBinormal P (currFrameIdx j), discreteNormal P (prevFrameIdx j)⟫⟩

/-- Definitional unfolding of `torsionAngle`. -/
lemma torsionAngle_def {n : ℕ} (P : Fin (n + 1) → ℝ³) (j : Fin (n - 2)) :
    torsionAngle P j =
      Complex.arg
        ⟨⟪discreteBinormal P (currFrameIdx j), discreteBinormal P (prevFrameIdx j)⟫,
          -⟪discreteBinormal P (currFrameIdx j), discreteNormal P (prevFrameIdx j)⟫⟩ :=
  rfl

/-- The signed torsion angle always lies in $(-\pi, \pi]$. -/
theorem torsionAngle_mem_Ioc {n : ℕ} (P : Fin (n + 1) → ℝ³) (j : Fin (n - 2)) :
    torsionAngle P j ∈ Set.Ioc (-π) π :=
  Complex.arg_mem_Ioc _

private lemma norm_torsionComplex {n : ℕ} {P : Fin (n + 1) → ℝ³}
    (hP : IsFrenetPolygonalCurve P) (j : Fin (n - 2)) :
    ‖(⟨⟪discreteBinormal P (currFrameIdx j), discreteBinormal P (prevFrameIdx j)⟫,
        -⟪discreteBinormal P (currFrameIdx j), discreteNormal P (prevFrameIdx j)⟫⟩ : ℂ)‖ = 1 := by
  have hf := isRightHandedFrame3_discreteFrame hP (prevFrameIdx j)
  have hbt : ⟪unitEdgeTangent P (currEdgeIdx (prevFrameIdx j)),
      discreteBinormal P (currFrameIdx j)⟫ = 0 := by
    rw [← prevEdgeIdx_currFrameIdx j]
    exact inner_prevEdgeTangent_discreteBinormal P (currFrameIdx j)
  have hexp := hf.eq_inner_smul_add (discreteBinormal P (currFrameIdx j))
  rw [hbt, zero_smul, zero_add] at hexp
  have h1 : ‖discreteBinormal P (currFrameIdx j)‖ ^ 2 =
      ⟪discreteBinormal P (currFrameIdx j), discreteBinormal P (prevFrameIdx j)⟫ ^ 2 +
        (-⟪discreteBinormal P (currFrameIdx j), discreteNormal P (prevFrameIdx j)⟫) ^ 2 := by
    conv_lhs => rw [hexp, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hf.inner_n_n, hf.inner_n_b, hf.inner_b_n, hf.inner_b_b]
    rw [real_inner_comm (discreteNormal P (prevFrameIdx j)),
      real_inner_comm (discreteBinormal P (prevFrameIdx j))]
    ring
  rw [norm_discreteBinormal hP (currFrameIdx j), one_pow] at h1
  have hsq : ‖(⟨⟪discreteBinormal P (currFrameIdx j), discreteBinormal P (prevFrameIdx j)⟫,
      -⟪discreteBinormal P (currFrameIdx j), discreteNormal P (prevFrameIdx j)⟫⟩ : ℂ)‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simpa [← sq] using h1.symm
  nlinarith [norm_nonneg
    (⟨⟪discreteBinormal P (currFrameIdx j), discreteBinormal P (prevFrameIdx j)⟫,
      -⟪discreteBinormal P (currFrameIdx j), discreteNormal P (prevFrameIdx j)⟫⟩ : ℂ)]

/-- Cosine of the signed torsion angle: $\cos \phi_j = \langle B_{j+1}, B_j \rangle$. -/
theorem cos_torsionAngle {n : ℕ} {P : Fin (n + 1) → ℝ³} (hP : IsFrenetPolygonalCurve P)
    (j : Fin (n - 2)) :
    Real.cos (torsionAngle P j) =
      ⟪discreteBinormal P (currFrameIdx j), discreteBinormal P (prevFrameIdx j)⟫ := by
  have hnorm := norm_torsionComplex hP j
  have hne : (⟨⟪discreteBinormal P (currFrameIdx j), discreteBinormal P (prevFrameIdx j)⟫,
      -⟪discreteBinormal P (currFrameIdx j), discreteNormal P (prevFrameIdx j)⟫⟩ : ℂ) ≠ 0 := by
    rw [← norm_ne_zero_iff, hnorm]
    exact one_ne_zero
  rw [torsionAngle_def, Complex.cos_arg hne, hnorm, div_one]

/-- Sine of the signed torsion angle: $\sin \phi_j = -\langle B_{j+1}, N_j \rangle$. -/
theorem sin_torsionAngle {n : ℕ} {P : Fin (n + 1) → ℝ³} (hP : IsFrenetPolygonalCurve P)
    (j : Fin (n - 2)) :
    Real.sin (torsionAngle P j) =
      -⟪discreteBinormal P (currFrameIdx j), discreteNormal P (prevFrameIdx j)⟫ := by
  have hnorm := norm_torsionComplex hP j
  rw [torsionAngle_def, Complex.sin_arg, hnorm, div_one]

/-- **Torsion angle convention**:
$B_{j+1} = -\sin \phi_j \, N_j + \cos \phi_j \, B_j$. -/
theorem discreteBinormal_succ_eq {n : ℕ} {P : Fin (n + 1) → ℝ³}
    (hP : IsFrenetPolygonalCurve P) (j : Fin (n - 2)) :
    discreteBinormal P (currFrameIdx j) =
      (-Real.sin (torsionAngle P j)) • discreteNormal P (prevFrameIdx j) +
        Real.cos (torsionAngle P j) • discreteBinormal P (prevFrameIdx j) := by
  have hf := isRightHandedFrame3_discreteFrame hP (prevFrameIdx j)
  have hexp := hf.eq_inner_smul_add (discreteBinormal P (currFrameIdx j))
  have hbt : ⟪unitEdgeTangent P (currEdgeIdx (prevFrameIdx j)),
      discreteBinormal P (currFrameIdx j)⟫ = 0 := by
    rw [← prevEdgeIdx_currFrameIdx j]
    exact inner_prevEdgeTangent_discreteBinormal P (currFrameIdx j)
  have hn : ⟪discreteNormal P (prevFrameIdx j), discreteBinormal P (currFrameIdx j)⟫ =
      -Real.sin (torsionAngle P j) := by
    rw [real_inner_comm]
    linarith [sin_torsionAngle hP j]
  have hb : ⟪discreteBinormal P (prevFrameIdx j), discreteBinormal P (currFrameIdx j)⟫ =
      Real.cos (torsionAngle P j) := by
    rw [real_inner_comm, cos_torsionAngle hP j]
  rw [hbt, zero_smul, zero_add, hn, hb] at hexp
  exact hexp

/-- Uniqueness of the signed torsion angle in $(-\pi, \pi]$ satisfying
$B_{j+1} = -\sin \phi \, N_j + \cos \phi \, B_j$. -/
theorem torsionAngle_unique {n : ℕ} {P : Fin (n + 1) → ℝ³} (hP : IsFrenetPolygonalCurve P)
    (j : Fin (n - 2)) {φ : ℝ} (hφ : φ ∈ Set.Ioc (-π) π)
    (hB : discreteBinormal P (currFrameIdx j) =
      (-Real.sin φ) • discreteNormal P (prevFrameIdx j) +
        Real.cos φ • discreteBinormal P (prevFrameIdx j)) :
    φ = torsionAngle P j := by
  have hf := isRightHandedFrame3_discreteFrame hP (prevFrameIdx j)
  have hc : ⟪discreteBinormal P (currFrameIdx j), discreteBinormal P (prevFrameIdx j)⟫ =
      Real.cos φ := by
    rw [hB, inner_add_left, real_inner_smul_left, real_inner_smul_left, hf.inner_n_b, hf.inner_b_b]
    ring
  have hs : -⟪discreteBinormal P (currFrameIdx j), discreteNormal P (prevFrameIdx j)⟫ =
      Real.sin φ := by
    rw [hB, inner_add_left, real_inner_smul_left, real_inner_smul_left, hf.inner_n_n, hf.inner_b_n]
    ring
  rw [torsionAngle_def]
  have hz : (⟨Real.cos φ, Real.sin φ⟩ : ℂ) = Complex.cos φ + Complex.sin φ * Complex.I := by
    apply Complex.ext <;> simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hc, hs, hz, Complex.arg_cos_add_sin_mul_I hφ]

/-- **Tangent transition equation**:
$T_{j+1} = \cos \theta_{j+1}\, T_j + \sin \theta_{j+1}\cos \phi_j\, N_j +
\sin \theta_{j+1}\sin \phi_j\, B_j$. -/
theorem curr_unitEdgeTangent_succ_eq {n : ℕ} {P : Fin (n + 1) → ℝ³}
    (hP : IsFrenetPolygonalCurve P) (j : Fin (n - 2)) :
    unitEdgeTangent P (currEdgeIdx (currFrameIdx j)) =
      Real.cos (turningAngle P (currFrameIdx j)) •
          unitEdgeTangent P (currEdgeIdx (prevFrameIdx j)) +
        (Real.sin (turningAngle P (currFrameIdx j)) * Real.cos (torsionAngle P j)) •
          discreteNormal P (prevFrameIdx j) +
        (Real.sin (turningAngle P (currFrameIdx j)) * Real.sin (torsionAngle P j)) •
          discreteBinormal P (prevFrameIdx j) := by
  have hf := isRightHandedFrame3_discreteFrame hP (prevFrameIdx j)
  have hexp := hf.eq_inner_smul_add (unitEdgeTangent P (currEdgeIdx (currFrameIdx j)))
  have hcr : InnerProductGeometry.cross3
      (unitEdgeTangent P (currEdgeIdx (prevFrameIdx j)))
      (unitEdgeTangent P (currEdgeIdx (currFrameIdx j))) =
      Real.sin (turningAngle P (currFrameIdx j)) • discreteBinormal P (currFrameIdx j) := by
    rw [← prevEdgeIdx_currFrameIdx j]
    exact cross3_prev_curr_unitEdgeTangent hP (currFrameIdx j)
  have ht : ⟪unitEdgeTangent P (currEdgeIdx (prevFrameIdx j)),
      unitEdgeTangent P (currEdgeIdx (currFrameIdx j))⟫ =
      Real.cos (turningAngle P (currFrameIdx j)) := by
    rw [← prevEdgeIdx_currFrameIdx j, cos_turningAngle hP.hasNonzeroEdges]
  have hn_eq : discreteNormal P (prevFrameIdx j) =
      InnerProductGeometry.cross3 (discreteBinormal P (prevFrameIdx j))
        (unitEdgeTangent P (currEdgeIdx (prevFrameIdx j))) :=
    discreteNormal_def P (prevFrameIdx j)
  have hn : ⟪discreteNormal P (prevFrameIdx j),
      unitEdgeTangent P (currEdgeIdx (currFrameIdx j))⟫ =
      Real.sin (turningAngle P (currFrameIdx j)) * Real.cos (torsionAngle P j) := by
    rw [hn_eq, ← InnerProductGeometry.tripleProduct3_eq_inner_cross3_left,
      InnerProductGeometry.tripleProduct3_def, hcr, real_inner_smul_right,
      real_inner_comm, cos_torsionAngle hP j]
  have hb_eq : discreteBinormal P (prevFrameIdx j) =
      -InnerProductGeometry.cross3 (discreteNormal P (prevFrameIdx j))
        (unitEdgeTangent P (currEdgeIdx (prevFrameIdx j))) := by
    rw [hf.cross3_n_t, neg_neg]
  have hb : ⟪discreteBinormal P (prevFrameIdx j),
      unitEdgeTangent P (currEdgeIdx (currFrameIdx j))⟫ =
      Real.sin (turningAngle P (currFrameIdx j)) * Real.sin (torsionAngle P j) := by
    rw [hb_eq, inner_neg_left, ← InnerProductGeometry.tripleProduct3_eq_inner_cross3_left,
      InnerProductGeometry.tripleProduct3_def, hcr, real_inner_smul_right,
      real_inner_comm, sin_torsionAngle hP j]
    ring
  rw [ht, hn, hb] at hexp
  exact hexp

/-- **Normal transition equation**:
$N_{j+1} = -\sin \theta_{j+1}\, T_j + \cos \theta_{j+1}\cos \phi_j\, N_j +
\cos \theta_{j+1}\sin \phi_j\, B_j$. -/
theorem discreteNormal_succ_eq {n : ℕ} {P : Fin (n + 1) → ℝ³}
    (hP : IsFrenetPolygonalCurve P) (j : Fin (n - 2)) :
    discreteNormal P (currFrameIdx j) =
      (-Real.sin (turningAngle P (currFrameIdx j))) •
          unitEdgeTangent P (currEdgeIdx (prevFrameIdx j)) +
        (Real.cos (turningAngle P (currFrameIdx j)) * Real.cos (torsionAngle P j)) •
          discreteNormal P (prevFrameIdx j) +
        (Real.cos (turningAngle P (currFrameIdx j)) * Real.sin (torsionAngle P j)) •
          discreteBinormal P (prevFrameIdx j) := by
  have hf := isRightHandedFrame3_discreteFrame hP (prevFrameIdx j)
  rw [discreteNormal_def, discreteBinormal_succ_eq hP j, curr_unitEdgeTangent_succ_eq hP j]
  simp only [InnerProductGeometry.cross3_add_left, InnerProductGeometry.cross3_add_right,
    InnerProductGeometry.cross3_smul_left, InnerProductGeometry.cross3_smul_right,
    InnerProductGeometry.cross3_self, smul_zero, add_zero, zero_add,
    hf.cross3_n_t, hf.cross3_n_b, hf.cross3_b_t, hf.cross3_b_n, smul_neg, smul_smul]
  have hsc : Real.sin (torsionAngle P j) ^ 2 + Real.cos (torsionAngle P j) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq _
  ext k
  simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination -(Real.sin (turningAngle P (currFrameIdx j)) *
    (unitEdgeTangent P (currEdgeIdx (prevFrameIdx j))).ofLp k) * hsc

/-- Cross product of two consecutive unit tangents at torsion index $j$:
$T_j \times T_{j+1} = \sin \theta_{j+1} \, B_{j+1}$. -/
theorem cross3_unitEdgeTangent_succ {n : ℕ} {P : Fin (n + 1) → ℝ³}
    (hP : IsFrenetPolygonalCurve P) (j : Fin (n - 2)) :
    InnerProductGeometry.cross3
        (unitEdgeTangent P (currEdgeIdx (prevFrameIdx j)))
        (unitEdgeTangent P (currEdgeIdx (currFrameIdx j))) =
      Real.sin (turningAngle P (currFrameIdx j)) • discreteBinormal P (currFrameIdx j) := by
  rw [← prevEdgeIdx_currFrameIdx j]
  exact cross3_prev_curr_unitEdgeTangent hP (currFrameIdx j)

/-- The $3 \times 3$ discrete Frenet transfer matrix $F(\theta, \phi) \in SO(3)$ mapping frame
$(T_j, N_j, B_j)$ to $(T_{j+1}, N_{j+1}, B_{j+1})$. -/
noncomputable def frenetTransferMatrix (θ φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos θ, -Real.sin θ, 0;
     Real.sin θ * Real.cos φ, Real.cos θ * Real.cos φ, -Real.sin φ;
     Real.sin θ * Real.sin φ, Real.cos θ * Real.sin φ, Real.cos φ]

/-- Definitional unfolding of `frenetTransferMatrix`. -/
lemma frenetTransferMatrix_def (θ φ : ℝ) :
    frenetTransferMatrix θ φ =
      !![Real.cos θ, -Real.sin θ, 0;
         Real.sin θ * Real.cos φ, Real.cos θ * Real.cos φ, -Real.sin φ;
         Real.sin θ * Real.sin φ, Real.cos θ * Real.sin φ, Real.cos φ] :=
  rfl

@[simp, grind =] lemma frenetTransferMatrix_apply_zero_zero (θ φ : ℝ) :
    frenetTransferMatrix θ φ 0 0 = Real.cos θ := rfl
@[simp, grind =] lemma frenetTransferMatrix_apply_zero_one (θ φ : ℝ) :
    frenetTransferMatrix θ φ 0 1 = -Real.sin θ := rfl
@[simp, grind =] lemma frenetTransferMatrix_apply_zero_two (θ φ : ℝ) :
    frenetTransferMatrix θ φ 0 2 = 0 := rfl
@[simp, grind =] lemma frenetTransferMatrix_apply_one_zero (θ φ : ℝ) :
    frenetTransferMatrix θ φ 1 0 = Real.sin θ * Real.cos φ := rfl
@[simp, grind =] lemma frenetTransferMatrix_apply_one_one (θ φ : ℝ) :
    frenetTransferMatrix θ φ 1 1 = Real.cos θ * Real.cos φ := rfl
@[simp, grind =] lemma frenetTransferMatrix_apply_one_two (θ φ : ℝ) :
    frenetTransferMatrix θ φ 1 2 = -Real.sin φ := rfl
@[simp, grind =] lemma frenetTransferMatrix_apply_two_zero (θ φ : ℝ) :
    frenetTransferMatrix θ φ 2 0 = Real.sin θ * Real.sin φ := rfl
@[simp, grind =] lemma frenetTransferMatrix_apply_two_one (θ φ : ℝ) :
    frenetTransferMatrix θ φ 2 1 = Real.cos θ * Real.sin φ := rfl
@[simp, grind =] lemma frenetTransferMatrix_apply_two_two (θ φ : ℝ) :
    frenetTransferMatrix θ φ 2 2 = Real.cos φ := rfl

/-- The Frenet transfer matrix $F(\theta, \phi)$ has determinant $1$. -/
@[simp]
theorem det_frenetTransferMatrix (θ φ : ℝ) : (frenetTransferMatrix θ φ).det = 1 := by
  rw [Matrix.det_fin_three]
  simp only [frenetTransferMatrix_apply_zero_zero, frenetTransferMatrix_apply_zero_one,
    frenetTransferMatrix_apply_zero_two, frenetTransferMatrix_apply_one_zero,
    frenetTransferMatrix_apply_one_one, frenetTransferMatrix_apply_one_two,
    frenetTransferMatrix_apply_two_zero, frenetTransferMatrix_apply_two_one,
    frenetTransferMatrix_apply_two_two]
  have hθ : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hφ : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  linear_combination (Real.cos φ ^ 2 + Real.sin φ ^ 2) * hθ + hφ

/-- The Frenet transfer matrix belongs to $SO(3)$ for all real angles $\theta, \phi$. -/
theorem frenetTransferMatrix_mem_SO3 (θ φ : ℝ) :
    frenetTransferMatrix θ φ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, det_frenetTransferMatrix θ φ⟩
  have hθ : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hφ : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_three,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      frenetTransferMatrix_apply_zero_zero, frenetTransferMatrix_apply_zero_one,
      frenetTransferMatrix_apply_zero_two, frenetTransferMatrix_apply_one_zero,
      frenetTransferMatrix_apply_one_one, frenetTransferMatrix_apply_one_two,
      frenetTransferMatrix_apply_two_zero, frenetTransferMatrix_apply_two_one,
      frenetTransferMatrix_apply_two_two]
  · calc _ = Real.sin θ ^ 2 + Real.cos θ ^ 2 := by ring
      _ = 1 := hθ
  · ring
  · ring
  · ring
  · calc _ = (Real.sin θ ^ 2 + Real.cos θ ^ 2) * Real.cos φ ^ 2 + Real.sin φ ^ 2 := by ring
      _ = 1 := by rw [hθ, one_mul, add_comm]; exact hφ
  · calc _ = (Real.sin θ ^ 2 + Real.cos θ ^ 2 - 1) * Real.cos φ * Real.sin φ := by ring
      _ = 0 := by rw [hθ]; ring
  · ring
  · calc _ = (Real.sin θ ^ 2 + Real.cos θ ^ 2 - 1) * Real.cos φ * Real.sin φ := by ring
      _ = 0 := by rw [hθ]; ring
  · calc _ = (Real.sin θ ^ 2 + Real.cos θ ^ 2) * Real.sin φ ^ 2 + Real.cos φ ^ 2 := by ring
      _ = 1 := by rw [hθ, one_mul]; exact hφ

/-- **Matrix form of the discrete Frenet frame transition**:
$(T_{j+1}, N_{j+1}, B_{j+1}) = (T_j, N_j, B_j) F(\theta_{j+1}, \phi_j)$, written columnwise. -/
theorem frenetFrame_transition_matrix {n : ℕ} {P : Fin (n + 1) → ℝ³}
    (hP : IsFrenetPolygonalCurve P) (j : Fin (n - 2)) (k : Fin 3) :
    ![unitEdgeTangent P (currEdgeIdx (currFrameIdx j)),
      discreteNormal P (currFrameIdx j),
      discreteBinormal P (currFrameIdx j)] k =
      ∑ m : Fin 3,
        frenetTransferMatrix (turningAngle P (currFrameIdx j)) (torsionAngle P j) m k •
          ![unitEdgeTangent P (currEdgeIdx (prevFrameIdx j)),
            discreteNormal P (prevFrameIdx j),
            discreteBinormal P (prevFrameIdx j)] m := by
  fin_cases k
  · simp [Fin.sum_univ_three, curr_unitEdgeTangent_succ_eq hP j]
  · simp [Fin.sum_univ_three, discreteNormal_succ_eq hP j]
  · simp [Fin.sum_univ_three, discreteBinormal_succ_eq hP j]

/-- Endpoint value $\phi_j = \pi$ holds if and only if the discrete binormal reverses sign:
$B_{j+1} = -B_j$. -/
theorem torsionAngle_eq_pi_iff_discreteBinormal_eq_neg {n : ℕ} {P : Fin (n + 1) → ℝ³}
    (hP : IsFrenetPolygonalCurve P) (j : Fin (n - 2)) :
    torsionAngle P j = π ↔
      discreteBinormal P (currFrameIdx j) = -discreteBinormal P (prevFrameIdx j) := by
  constructor
  · intro hpi
    rw [discreteBinormal_succ_eq hP j, hpi, Real.sin_pi, Real.cos_pi, neg_zero, zero_smul,
      zero_add, neg_one_smul]
  · intro hneg
    symm
    refine torsionAngle_unique hP j ⟨by linarith [Real.pi_pos], le_rfl⟩ ?_
    rw [hneg, Real.sin_pi, Real.cos_pi, neg_zero, zero_smul, zero_add, neg_one_smul]

/-- When $\phi_j = \pi$ and $\theta_{j+1} = \theta_j$, the outgoing tangent equals the previous
incoming tangent: $T_{j+1} = T_{j-1}$. -/
theorem curr_unitEdgeTangent_succ_eq_prev_of_torsionAngle_eq_pi {n : ℕ} {P : Fin (n + 1) → ℝ³}
    (hP : IsFrenetPolygonalCurve P) (j : Fin (n - 2)) (hphi : torsionAngle P j = π)
    (htheta : turningAngle P (currFrameIdx j) = turningAngle P (prevFrameIdx j)) :
    unitEdgeTangent P (currEdgeIdx (currFrameIdx j)) =
      unitEdgeTangent P (prevEdgeIdx (prevFrameIdx j)) := by
  rw [curr_unitEdgeTangent_succ_eq hP j, prev_unitEdgeTangent_eq hP (prevFrameIdx j), hphi,
    htheta, Real.sin_pi, Real.cos_pi, mul_neg_one, mul_zero, zero_smul, add_zero, neg_smul,
    ← sub_eq_add_neg]

end TorsionAndTransition

section FundamentalTheorem

private noncomputable def frenetStep (θ φ : ℝ) (F : ℝ³ × ℝ³ × ℝ³) : ℝ³ × ℝ³ × ℝ³ :=
  (Real.cos θ • F.1 + (Real.sin θ * Real.cos φ) • F.2.1 + (Real.sin θ * Real.sin φ) • F.2.2,
   (-Real.sin θ) • F.1 + (Real.cos θ * Real.cos φ) • F.2.1 + (Real.cos θ * Real.sin φ) • F.2.2,
   (-Real.sin φ) • F.2.1 + Real.cos φ • F.2.2)

private lemma isRightHandedFrame3_frenetStep {T N B : ℝ³}
    (hf : InnerProductGeometry.IsRightHandedFrame3 T N B) (θ φ : ℝ) :
    InnerProductGeometry.IsRightHandedFrame3
      (frenetStep θ φ (T, N, B)).1
      (frenetStep θ φ (T, N, B)).2.1
      (frenetStep θ φ (T, N, B)).2.2 := by
  have hθ : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hφ : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  have hTsq : ‖(frenetStep θ φ (T, N, B)).1‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [frenetStep, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hf.inner_t_t, hf.inner_t_n, hf.inner_t_b, hf.inner_n_t,
      hf.inner_n_n, hf.inner_n_b, hf.inner_b_t, hf.inner_b_n, hf.inner_b_b]
    linear_combination hθ + Real.sin θ ^ 2 * hφ
  have hNsq : ‖(frenetStep θ φ (T, N, B)).2.1‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [frenetStep, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hf.inner_t_t, hf.inner_t_n, hf.inner_t_b, hf.inner_n_t,
      hf.inner_n_n, hf.inner_n_b, hf.inner_b_t, hf.inner_b_n, hf.inner_b_b]
    linear_combination hθ + Real.cos θ ^ 2 * hφ
  have hTN : ⟪(frenetStep θ φ (T, N, B)).1, (frenetStep θ φ (T, N, B)).2.1⟫ = 0 := by
    simp only [frenetStep, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hf.inner_t_t, hf.inner_t_n, hf.inner_t_b, hf.inner_n_t,
      hf.inner_n_n, hf.inner_n_b, hf.inner_b_t, hf.inner_b_n, hf.inner_b_b]
    linear_combination (Real.sin θ * Real.cos θ) * hφ
  rw [InnerProductGeometry.isRightHandedFrame3_iff]
  refine ⟨by nlinarith [norm_nonneg (frenetStep θ φ (T, N, B)).1],
    by nlinarith [norm_nonneg (frenetStep θ φ (T, N, B)).2.1], hTN, ?_⟩
  dsimp [frenetStep]
  simp only [InnerProductGeometry.cross3_add_left, InnerProductGeometry.cross3_add_right,
    InnerProductGeometry.cross3_smul_left, InnerProductGeometry.cross3_smul_right,
    InnerProductGeometry.cross3_self, smul_zero, add_zero, zero_add,
    hf.cross3_t_n, hf.cross3_t_b, hf.cross3_n_t, hf.cross3_n_b, hf.cross3_b_t, hf.cross3_b_n,
    smul_neg]
  ext k
  simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination (Real.sin φ * N.ofLp k) * hθ - (Real.cos φ * B.ofLp k) * hθ

/-- Reconstructs the discrete Frenet frames $(T_i, N_i, B_i)$ for $i \in \mathrm{Fin}(n-1)$ from
an initial frame $(T_1, N_1, B_1)$ and prescribed turning angles $\theta$ and torsion angles $\phi$
by iterating `frenetTransferMatrix`. -/
noncomputable def reconstructFrame {n : ℕ} (T₁ N₁ B₁ : ℝ³) (θ : Fin (n - 1) → ℝ)
    (φ : Fin (n - 2) → ℝ) (i : Fin (n - 1)) : ℝ³ × ℝ³ × ℝ³ :=
  Nat.rec (T₁, N₁, B₁)
    (fun k prev =>
      if hk : k + 1 < n - 1 then
        let θ' := θ ⟨k + 1, hk⟩
        let φ' := φ ⟨k, by omega⟩
        (Real.cos θ' • prev.1 + (Real.sin θ' * Real.cos φ') • prev.2.1 +
            (Real.sin θ' * Real.sin φ') • prev.2.2,
          (-Real.sin θ') • prev.1 + (Real.cos θ' * Real.cos φ') • prev.2.1 +
            (Real.cos θ' * Real.sin φ') • prev.2.2,
          (-Real.sin φ') • prev.2.1 + Real.cos φ' • prev.2.2)
      else (T₁, N₁, B₁))
    i.1

/-- The reconstructed frame at index $0$ equals the prescribed initial frame $(T_1, N_1, B_1)$. -/
theorem reconstructFrame_zero {n : ℕ} (hn : 0 < n - 1) (T₁ N₁ B₁ : ℝ³)
    (θ : Fin (n - 1) → ℝ) (φ : Fin (n - 2) → ℝ) :
    reconstructFrame T₁ N₁ B₁ θ φ ⟨0, hn⟩ = (T₁, N₁, B₁) :=
  rfl

/-- Successor recurrence for `reconstructFrame`. -/
theorem reconstructFrame_succ {n : ℕ} (T₁ N₁ B₁ : ℝ³) (θ : Fin (n - 1) → ℝ)
    (φ : Fin (n - 2) → ℝ) (j : Fin (n - 2)) :
    let F := reconstructFrame T₁ N₁ B₁ θ φ (prevFrameIdx j)
    let θ' := θ (currFrameIdx j)
    let φ' := φ j
    reconstructFrame T₁ N₁ B₁ θ φ (currFrameIdx j) =
      (Real.cos θ' • F.1 + (Real.sin θ' * Real.cos φ') • F.2.1 +
          (Real.sin θ' * Real.sin φ') • F.2.2,
        (-Real.sin θ') • F.1 + (Real.cos θ' * Real.cos φ') • F.2.1 +
          (Real.cos θ' * Real.sin φ') • F.2.2,
        (-Real.sin φ') • F.2.1 + Real.cos φ' • F.2.2) := by
  dsimp [reconstructFrame, currFrameIdx, prevFrameIdx]
  split_ifs with h
  · rfl
  · exact absurd (currFrameIdx j).isLt h

private theorem isRightHandedFrame3_reconstructFrame {n : ℕ} {T₁ N₁ B₁ : ℝ³}
    (hf : InnerProductGeometry.IsRightHandedFrame3 T₁ N₁ B₁)
    (θ : Fin (n - 1) → ℝ) (φ : Fin (n - 2) → ℝ) (i : Fin (n - 1)) :
    InnerProductGeometry.IsRightHandedFrame3
      (reconstructFrame T₁ N₁ B₁ θ φ i).1
      (reconstructFrame T₁ N₁ B₁ θ φ i).2.1
      (reconstructFrame T₁ N₁ B₁ θ φ i).2.2 := by
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero => exact hf
  | succ k ih =>
    have hk' : k < n - 1 := Nat.lt_of_succ_lt hk
    have hstep : reconstructFrame T₁ N₁ B₁ θ φ ⟨k + 1, hk⟩ =
        frenetStep (θ ⟨k + 1, hk⟩) (φ ⟨k, by omega⟩)
          (reconstructFrame T₁ N₁ B₁ θ φ ⟨k, hk'⟩) := by
      dsimp [reconstructFrame, frenetStep]
      split_ifs
      rfl
    rw [hstep]
    exact isRightHandedFrame3_frenetStep (ih hk') _ _

/-- Constructs a polygonal curve starting at $P_0$ with edge lengths $\ell$ and edge directions
$T$. -/
def polygonFromTangents {n : ℕ} (P₀ : ℝ³) (ℓ : Fin n → ℝ) (T : Fin n → ℝ³) :
    Fin (n + 1) → ℝ³ :=
  fun k =>
    Nat.rec P₀
      (fun m acc => if hm : m < n then acc + ℓ ⟨m, hm⟩ • T ⟨m, hm⟩ else acc)
      k.1

/-- The initial vertex of `polygonFromTangents` is $P_0$. -/
@[simp]
theorem polygonFromTangents_zero {n : ℕ} (P₀ : ℝ³) (ℓ : Fin n → ℝ) (T : Fin n → ℝ³) :
    polygonFromTangents P₀ ℓ T 0 = P₀ :=
  rfl

/-- Each edge vector of `polygonFromTangents` is $\ell_i \, T_i$. -/
theorem edgeVec_polygonFromTangents {n : ℕ} (P₀ : ℝ³) (ℓ : Fin n → ℝ) (T : Fin n → ℝ³)
    (i : Fin n) : edgeVec (polygonFromTangents P₀ ℓ T) i = ℓ i • T i := by
  dsimp [edgeVec, polygonFromTangents]
  simp [i.isLt]

/-- Reconstructs the $k$-th unit edge tangent from initial frame $(T_1, N_1, B_1)$ and Frenet
angle data $(\theta, \phi)$. -/
noncomputable def reconstructTangent {n : ℕ} (T₁ N₁ B₁ : ℝ³) (θ : Fin (n - 1) → ℝ)
    (φ : Fin (n - 2) → ℝ) (k : Fin n) : ℝ³ :=
  if hk0 : k.1 = 0 then
    if hn : 0 < n - 1 then
      Real.cos (θ ⟨0, hn⟩) • T₁ - Real.sin (θ ⟨0, hn⟩) • N₁
    else T₁
  else
    (reconstructFrame T₁ N₁ B₁ θ φ ⟨k.1 - 1, by omega⟩).1

/-- Reconstructs a polygonal curve in $\mathbb{R}^3$ starting at $P_0$ with edge lengths $\ell$,
initial frame $(T_1, N_1, B_1)$, turning angles $\theta$, and torsion angles $\phi$. -/
noncomputable def reconstructPolygon {n : ℕ} (P₀ : ℝ³) (ℓ : Fin n → ℝ) (T₁ N₁ B₁ : ℝ³)
    (θ : Fin (n - 1) → ℝ) (φ : Fin (n - 2) → ℝ) : Fin (n + 1) → ℝ³ :=
  polygonFromTangents P₀ ℓ (reconstructTangent T₁ N₁ B₁ θ φ)

/-- The initial vertex of `reconstructPolygon` is $P_0$. -/
@[simp]
theorem reconstructPolygon_zero {n : ℕ} (P₀ : ℝ³) (ℓ : Fin n → ℝ) (T₁ N₁ B₁ : ℝ³)
    (θ : Fin (n - 1) → ℝ) (φ : Fin (n - 2) → ℝ) :
    reconstructPolygon P₀ ℓ T₁ N₁ B₁ θ φ 0 = P₀ :=
  polygonFromTangents_zero P₀ ℓ (reconstructTangent T₁ N₁ B₁ θ φ)

/-- Each edge vector of `reconstructPolygon` equals $\ell_i$ times the reconstructed tangent. -/
theorem edgeVec_reconstructPolygon {n : ℕ} (P₀ : ℝ³) (ℓ : Fin n → ℝ) (T₁ N₁ B₁ : ℝ³)
    (θ : Fin (n - 1) → ℝ) (φ : Fin (n - 2) → ℝ) (i : Fin n) :
    edgeVec (reconstructPolygon P₀ ℓ T₁ N₁ B₁ θ φ) i =
      ℓ i • reconstructTangent T₁ N₁ B₁ θ φ i :=
  edgeVec_polygonFromTangents P₀ ℓ (reconstructTangent T₁ N₁ B₁ θ φ) i

private lemma norm_reconstructTangent {n : ℕ} {T₁ N₁ B₁ : ℝ³}
    (hf : InnerProductGeometry.IsRightHandedFrame3 T₁ N₁ B₁) (θ : Fin (n - 1) → ℝ)
    (φ : Fin (n - 2) → ℝ) (k : Fin n) : ‖reconstructTangent T₁ N₁ B₁ θ φ k‖ = 1 := by
  dsimp [reconstructTangent]
  split_ifs with hk0 hn
  · have hsq : ‖Real.cos (θ ⟨0, hn⟩) • T₁ - Real.sin (θ ⟨0, hn⟩) • N₁‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        hf.inner_t_t, hf.inner_t_n, hf.inner_n_t, hf.inner_n_n]
      linear_combination Real.sin_sq_add_cos_sq (θ ⟨0, hn⟩)
    nlinarith [norm_nonneg (Real.cos (θ ⟨0, hn⟩) • T₁ - Real.sin (θ ⟨0, hn⟩) • N₁)]
  · exact hf.norm_t
  · exact (isRightHandedFrame3_reconstructFrame hf θ φ ⟨k.1 - 1, by omega⟩).norm_t

private lemma reconstructTangent_currEdgeIdx {n : ℕ} (T₁ N₁ B₁ : ℝ³)
    (θ : Fin (n - 1) → ℝ) (φ : Fin (n - 2) → ℝ) (i : Fin (n - 1)) :
    reconstructTangent T₁ N₁ B₁ θ φ (currEdgeIdx i) =
      (reconstructFrame T₁ N₁ B₁ θ φ i).1 := by
  simp [reconstructTangent]

private lemma reconstructTangent_prevEdgeIdx {n : ℕ} (T₁ N₁ B₁ : ℝ³)
    (θ : Fin (n - 1) → ℝ) (φ : Fin (n - 2) → ℝ) (i : Fin (n - 1)) :
    reconstructTangent T₁ N₁ B₁ θ φ (prevEdgeIdx i) =
      Real.cos (θ i) • (reconstructFrame T₁ N₁ B₁ θ φ i).1 -
        Real.sin (θ i) • (reconstructFrame T₁ N₁ B₁ θ φ i).2.1 := by
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
  · have hn1 : 0 < n - 1 := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    have hi_eq : i = ⟨0, hn1⟩ := Fin.ext hi0
    rw [hi_eq]
    dsimp [reconstructTangent, prevEdgeIdx]
    simp [hn1, reconstructFrame_zero]
  · let j : Fin (n - 2) := ⟨i.1 - 1, by omega⟩
    have hj_curr : currFrameIdx j = i := by ext; simp [j]; omega
    have hj_prev : prevEdgeIdx i = currEdgeIdx (prevFrameIdx j) := by
      rw [← hj_curr, prevEdgeIdx_currFrameIdx]
    rw [hj_prev, reconstructTangent_currEdgeIdx, ← hj_curr, reconstructFrame_succ]
    dsimp only
    have hsc : Real.sin (θ (currFrameIdx j)) ^ 2 + Real.cos (θ (currFrameIdx j)) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq _
    ext k
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination -((reconstructFrame T₁ N₁ B₁ θ φ (prevFrameIdx j)).1.ofLp k) * hsc

/-- **Discrete Fundamental Theorem of Space Curves (Existence)**: given $n \ge 2$, positive edge
lengths $\ell_k > 0$, turning angles $\theta_i \in (0, \pi)$, torsion angles
$\phi_j \in (-\pi, \pi]$, base point $P_0$, and right-handed orthonormal frame $(T_1, N_1, B_1)$,
the reconstructed polygon `reconstructPolygon P₀ ℓ T₁ N₁ B₁ θ φ` is a Frenet polygonal curve
realizing $\ell$, $\theta$, $\phi$, and the initial frame at index $0$. -/
theorem exists_polygon_of_frenetData {n : ℕ} (hn : 2 ≤ n) (P₀ : ℝ³) {ℓ : Fin n → ℝ}
    (hℓ : ∀ k : Fin n, 0 < ℓ k) {T₁ N₁ B₁ : ℝ³}
    (hf : InnerProductGeometry.IsRightHandedFrame3 T₁ N₁ B₁) {θ : Fin (n - 1) → ℝ}
    (hθ : ∀ i : Fin (n - 1), θ i ∈ Set.Ioo 0 π) {φ : Fin (n - 2) → ℝ}
    (hφ : ∀ j : Fin (n - 2), φ j ∈ Set.Ioc (-π) π) :
    let P := reconstructPolygon P₀ ℓ T₁ N₁ B₁ θ φ
    IsFrenetPolygonalCurve P ∧
      P 0 = P₀ ∧
      edgeLength P = ℓ ∧
      turningAngle P = θ ∧
      torsionAngle P = φ ∧
      unitEdgeTangent P (currEdgeIdx ⟨0, Nat.sub_pos_of_lt hn⟩) = T₁ ∧
        discreteNormal P ⟨0, Nat.sub_pos_of_lt hn⟩ = N₁ ∧
        discreteBinormal P ⟨0, Nat.sub_pos_of_lt hn⟩ = B₁ := by
  intro P
  have hlen : ∀ k : Fin n, edgeLength P k = ℓ k := fun k => by
    rw [edgeLength_def, edgeVec_reconstructPolygon, norm_smul, Real.norm_eq_abs,
      abs_of_pos (hℓ k), norm_reconstructTangent hf θ φ k, mul_one]
  have hnz : HasNonzeroEdges P := by
    rw [hasNonzeroEdges_iff]
    intro k
    rw [← norm_pos_iff, ← edgeLength_def, hlen k]
    exact hℓ k
  have htan : ∀ k : Fin n, unitEdgeTangent P k = reconstructTangent T₁ N₁ B₁ θ φ k := fun k => by
    rw [unitEdgeTangent_def, edgeVec_reconstructPolygon, hlen k, smul_smul,
      inv_mul_cancel₀ (hℓ k).ne', one_smul]
  have hcr : ∀ i : Fin (n - 1),
      InnerProductGeometry.cross3
          (unitEdgeTangent P (prevEdgeIdx i)) (unitEdgeTangent P (currEdgeIdx i)) =
        Real.sin (θ i) • (reconstructFrame T₁ N₁ B₁ θ φ i).2.2 := fun i => by
    have hfi := isRightHandedFrame3_reconstructFrame hf θ φ i
    rw [htan, htan, reconstructTangent_prevEdgeIdx, reconstructTangent_currEdgeIdx,
      InnerProductGeometry.cross3_sub_left, InnerProductGeometry.cross3_smul_left,
      InnerProductGeometry.cross3_self, smul_zero, zero_sub,
      InnerProductGeometry.cross3_smul_left, hfi.cross3_n_t, smul_neg, neg_neg]
  have hsin_pos : ∀ i : Fin (n - 1), 0 < Real.sin (θ i) := fun i =>
    Real.sin_pos_of_mem_Ioo (hθ i)
  have hFrenet : IsFrenetPolygonalCurve P := by
    refine ⟨hnz, fun i => ?_⟩
    have hfi := isRightHandedFrame3_reconstructFrame hf θ φ i
    rw [hcr i]
    exact smul_ne_zero (hsin_pos i).ne'
      (norm_ne_zero_iff.mp (by rw [hfi.norm_b]; exact one_ne_zero))
  have hB : ∀ i : Fin (n - 1), discreteBinormal P i = (reconstructFrame T₁ N₁ B₁ θ φ i).2.2 :=
    fun i => by
      have hfi := isRightHandedFrame3_reconstructFrame hf θ φ i
      rw [discreteBinormal_def, hcr i, norm_smul, hfi.norm_b, mul_one, Real.norm_eq_abs,
        abs_of_pos (hsin_pos i), smul_smul, inv_mul_cancel₀ (hsin_pos i).ne', one_smul]
  have hN : ∀ i : Fin (n - 1), discreteNormal P i = (reconstructFrame T₁ N₁ B₁ θ φ i).2.1 :=
    fun i => by
      have hfi := isRightHandedFrame3_reconstructFrame hf θ φ i
      rw [discreteNormal_def, hB i, htan, reconstructTangent_currEdgeIdx, hfi.cross3_b_t]
  have hturn : turningAngle P = θ := by
    ext i
    have hfi := isRightHandedFrame3_reconstructFrame hf θ φ i
    rw [turningAngle_def, htan, htan, reconstructTangent_prevEdgeIdx,
      reconstructTangent_currEdgeIdx, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      hfi.inner_t_t, hfi.inner_n_t, mul_one, mul_zero, sub_zero]
    exact Real.arccos_cos (hθ i).1.le (hθ i).2.le
  have htor : torsionAngle P = φ := by
    ext j
    symm
    refine torsionAngle_unique hFrenet j (hφ j) ?_
    rw [hB (currFrameIdx j), hN (prevFrameIdx j), hB (prevFrameIdx j), reconstructFrame_succ]
  refine ⟨hFrenet, reconstructPolygon_zero P₀ ℓ T₁ N₁ B₁ θ φ, funext hlen, hturn, htor, ?_, ?_, ?_⟩
  · rw [htan, reconstructTangent_currEdgeIdx, reconstructFrame_zero]
  · rw [hN ⟨0, Nat.sub_pos_of_lt hn⟩, reconstructFrame_zero]
  · rw [hB ⟨0, Nat.sub_pos_of_lt hn⟩, reconstructFrame_zero]

private lemma linearIsometryEquiv_det_and_cross3_of_frames {T N B T' N' B' : ℝ³}
    (hf : InnerProductGeometry.IsRightHandedFrame3 T N B)
    (hf' : InnerProductGeometry.IsRightHandedFrame3 T' N' B') :
    ∃ R : ℝ³ ≃ₗᵢ[ℝ] ℝ³,
      LinearMap.det (R.toLinearEquiv : ℝ³ →ₗ[ℝ] ℝ³) = 1 ∧
      (∀ u v : ℝ³, InnerProductGeometry.cross3 (R u) (R v) =
        R (InnerProductGeometry.cross3 u v)) ∧
      R T = T' ∧ R N = N' ∧ R B = B' := by
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ ℝ³ := by simp
  let b : OrthonormalBasis (Fin 3) ℝ ℝ³ :=
    (basisOfOrthonormalOfCardEqFinrank hf.orthonormal hcard).toOrthonormalBasis
      (by simpa [coe_basisOfOrthonormalOfCardEqFinrank] using hf.orthonormal)
  let b' : OrthonormalBasis (Fin 3) ℝ ℝ³ :=
    (basisOfOrthonormalOfCardEqFinrank hf'.orthonormal hcard).toOrthonormalBasis
      (by simpa [coe_basisOfOrthonormalOfCardEqFinrank] using hf'.orthonormal)
  let R : ℝ³ ≃ₗᵢ[ℝ] ℝ³ := b.equiv b' (Equiv.refl (Fin 3))
  have hb0 : b 0 = T := by simp [b]
  have hb1 : b 1 = N := by simp [b]
  have hb2 : b 2 = B := by simp [b]
  have hb0' : b' 0 = T' := by simp [b']
  have hb1' : b' 1 = N' := by simp [b']
  have hb2' : b' 2 = B' := by simp [b']
  have hRT : R T = T' := by
    simpa [R, hb0, hb0'] using b.equiv_apply_basis b' (Equiv.refl (Fin 3)) 0
  have hRN : R N = N' := by
    simpa [R, hb1, hb1'] using b.equiv_apply_basis b' (Equiv.refl (Fin 3)) 1
  have hRB : R B = B' := by
    simpa [R, hb2, hb2'] using b.equiv_apply_basis b' (Equiv.refl (Fin 3)) 2
  have hdet : LinearMap.det (R.toLinearEquiv : ℝ³ →ₗ[ℝ] ℝ³) = 1 := by
    let e0 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    have hcomp : e0.det ((R.toLinearEquiv : ℝ³ →ₗ[ℝ] ℝ³) ∘ ![T, N, B]) =
        LinearMap.det (R.toLinearEquiv : ℝ³ →ₗ[ℝ] ℝ³) * e0.det ![T, N, B] :=
      e0.det_comp _ ![T, N, B]
    have hfun : (R.toLinearEquiv : ℝ³ →ₗ[ℝ] ℝ³) ∘ ![T, N, B] = ![T', N', B'] := by
      ext i
      fin_cases i <;> simp [hRT, hRN, hRB]
    have hvol : e0.det ![T, N, B] = 1 := by
      rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.volumeForm_robust
          (EuclideanSpace.basisFun (Fin 3) ℝ) rfl,
        ← InnerProductGeometry.tripleProduct3_eq_volumeForm, hf.tripleProduct3_eq_one]
    have hvol' : e0.det ![T', N', B'] = 1 := by
      rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.volumeForm_robust
          (EuclideanSpace.basisFun (Fin 3) ℝ) rfl,
        ← InnerProductGeometry.tripleProduct3_eq_volumeForm, hf'.tripleProduct3_eq_one]
    rw [hfun, hvol', hvol, mul_one] at hcomp
    exact hcomp.symm
  have hcross : ∀ u v : ℝ³,
      InnerProductGeometry.cross3 (R u) (R v) = R (InnerProductGeometry.cross3 u v) := by
    intro u v
    rw [hf.eq_inner_smul_add u, hf.eq_inner_smul_add v]
    simp only [map_add, map_smul, hRT, hRN, hRB,
      InnerProductGeometry.cross3_add_left, InnerProductGeometry.cross3_add_right,
      InnerProductGeometry.cross3_smul_left, InnerProductGeometry.cross3_smul_right,
      InnerProductGeometry.cross3_self, smul_zero, add_zero, zero_add,
      hf.cross3_t_n, hf.cross3_n_t, hf.cross3_t_b, hf.cross3_b_t, hf.cross3_n_b, hf.cross3_b_n,
      hf'.cross3_t_n, hf'.cross3_n_t, hf'.cross3_t_b, hf'.cross3_b_t,
      hf'.cross3_n_b, hf'.cross3_b_n, smul_neg, map_neg]
  exact ⟨R, hdet, hcross, hRT, hRN, hRB⟩

private lemma exists_frame_of_norm_eq_one {u : ℝ³} (hu : ‖u‖ = 1) :
    ∃ n b : ℝ³, InnerProductGeometry.IsRightHandedFrame3 u n b := by
  let e0 : ℝ³ := EuclideanSpace.basisFun (Fin 3) ℝ 0
  let e1 : ℝ³ := EuclideanSpace.basisFun (Fin 3) ℝ 1
  have hcr_ne : InnerProductGeometry.cross3 u e0 ≠ 0 ∨
      InnerProductGeometry.cross3 u e1 ≠ 0 := by
    by_contra hboth
    rw [not_or, not_ne_iff, not_ne_iff] at hboth
    have h0 : ⟪u, e0⟫ ^ 2 = 1 := by
      have h := InnerProductGeometry.norm_cross3_sq u e0
      rw [hboth.1, norm_zero, zero_pow two_ne_zero, hu,
        (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 0, one_pow, mul_one] at h
      linarith
    have h1 : ⟪u, e1⟫ ^ 2 = 1 := by
      have h := InnerProductGeometry.norm_cross3_sq u e1
      rw [hboth.2, norm_zero, zero_pow two_ne_zero, hu,
        (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 1, one_pow, mul_one] at h
      linarith
    have hsum : ⟪u, e0⟫ ^ 2 + ⟪u, e1⟫ ^ 2 ≤ ‖u‖ ^ 2 := by
      have hb := ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_sq_inner_left u).symm
      rw [Fin.sum_univ_three] at hb
      have h2sq : 0 ≤ ⟪u, EuclideanSpace.basisFun (Fin 3) ℝ 2⟫ ^ 2 := sq_nonneg _
      linarith
    rw [hu, one_pow, h0, h1] at hsum
    linarith
  have from_w : ∀ w : ℝ³, InnerProductGeometry.cross3 u w ≠ 0 →
      ∃ n b : ℝ³, InnerProductGeometry.IsRightHandedFrame3 u n b := by
    intro w hw
    let b : ℝ³ := ‖InnerProductGeometry.cross3 u w‖⁻¹ • InnerProductGeometry.cross3 u w
    let n : ℝ³ := InnerProductGeometry.cross3 b u
    have hb_norm : ‖b‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
    have hbu : ⟪b, u⟫ = 0 := by
      rw [real_inner_smul_left, InnerProductGeometry.inner_cross3_left_self, mul_zero]
    have hub : ⟪u, b⟫ = 0 := by
      rw [real_inner_comm]
      exact hbu
    have hn_norm : ‖n‖ = 1 := by
      rw [InnerProductGeometry.norm_cross3_of_inner_eq_zero hbu, hb_norm, hu, mul_one]
    have hun : ⟪u, n⟫ = 0 := InnerProductGeometry.inner_cross3_self b u
    have hcross : b = InnerProductGeometry.cross3 u n := by
      rw [InnerProductGeometry.cross3_cross3_right, real_inner_self_eq_norm_sq, hu, one_pow,
        one_smul, hub, zero_smul, sub_zero]
    refine ⟨n, b, ?_⟩
    rw [InnerProductGeometry.isRightHandedFrame3_iff]
    exact ⟨hu, hn_norm, hun, hcross⟩
  rcases hcr_ne with hw0 | hw1
  · exact from_w e0 hw0
  · exact from_w e1 hw1

/-- **Discrete Fundamental Theorem of Space Curves (Uniqueness)**: two Frenet polygonal curves
with the same edge lengths, turning angles, and torsion angles differ by a proper Euclidean motion
(an orientation-preserving linear isometry of $\mathbb{R}^3$ followed by a translation). -/
theorem exists_orientationPreserving_isometry_of_same_frenetData {n : ℕ}
    {P P' : Fin (n + 1) → ℝ³} (hP : IsFrenetPolygonalCurve P) (hP' : IsFrenetPolygonalCurve P')
    (hℓ : edgeLength P = edgeLength P') (hθ : turningAngle P = turningAngle P')
    (hφ : torsionAngle P = torsionAngle P') :
    ∃ (R : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (v : ℝ³),
      LinearMap.det (R.toLinearEquiv : ℝ³ →ₗ[ℝ] ℝ³) = 1 ∧
      (∀ x y : ℝ³, InnerProductGeometry.cross3 (R x) (R y) =
        R (InnerProductGeometry.cross3 x y)) ∧
      ∀ k : Fin (n + 1), P' k = R (P k) + v := by
  have hT_all : ∃ (R : ℝ³ ≃ₗᵢ[ℝ] ℝ³),
      LinearMap.det (R.toLinearEquiv : ℝ³ →ₗ[ℝ] ℝ³) = 1 ∧
      (∀ x y : ℝ³, InnerProductGeometry.cross3 (R x) (R y) =
        R (InnerProductGeometry.cross3 x y)) ∧
      ∀ k : Fin n, R (unitEdgeTangent P k) = unitEdgeTangent P' k := by
    rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
    · obtain rfl : n = 0 := Nat.lt_one_iff.mp hn0
      refine ⟨LinearIsometryEquiv.refl ℝ ℝ³, ?_, fun x y => rfl, fun k => Fin.elim0 k⟩
      simp
    · obtain ⟨N, B, hf⟩ := exists_frame_of_norm_eq_one
        (norm_unitEdgeTangent hP.hasNonzeroEdges 0)
      obtain ⟨N', B', hf'⟩ := exists_frame_of_norm_eq_one
        (norm_unitEdgeTangent hP'.hasNonzeroEdges 0)
      obtain ⟨R, hdet, hcross, hRT, -, -⟩ := linearIsometryEquiv_det_and_cross3_of_frames hf hf'
      refine ⟨R, hdet, hcross, fun k => ?_⟩
      obtain rfl : k = 0 := Fin.ext (Fin.val_eq_zero k)
      exact hRT
    · have hn1 : 0 < n - 1 := by omega
      let i0 : Fin (n - 1) := ⟨0, hn1⟩
      obtain ⟨R, hdet, hcross, hRT, hRN, hRB⟩ := linearIsometryEquiv_det_and_cross3_of_frames
        (isRightHandedFrame3_discreteFrame hP i0) (isRightHandedFrame3_discreteFrame hP' i0)
      have hframe : ∀ (m : ℕ) (hm : m < n - 1),
          R (unitEdgeTangent P (currEdgeIdx ⟨m, hm⟩)) =
            unitEdgeTangent P' (currEdgeIdx ⟨m, hm⟩) ∧
          R (discreteNormal P ⟨m, hm⟩) = discreteNormal P' ⟨m, hm⟩ ∧
          R (discreteBinormal P ⟨m, hm⟩) = discreteBinormal P' ⟨m, hm⟩ := by
        intro m
        induction m with
        | zero => intro hm; exact ⟨hRT, hRN, hRB⟩
        | succ m ih =>
          intro hm
          have hm0 : m < n - 1 := Nat.lt_of_succ_lt hm
          obtain ⟨ihT, ihN, ihB⟩ := ih hm0
          let j : Fin (n - 2) := ⟨m, by omega⟩
          have hj_prev : prevFrameIdx j = ⟨m, hm0⟩ := rfl
          have hj_curr : currFrameIdx j = ⟨m + 1, hm⟩ := rfl
          have hθj : turningAngle P (currFrameIdx j) = turningAngle P' (currFrameIdx j) :=
            congrFun hθ (currFrameIdx j)
          have hφj : torsionAngle P j = torsionAngle P' j := congrFun hφ j
          refine ⟨?_, ?_, ?_⟩
          · rw [← hj_curr, curr_unitEdgeTangent_succ_eq hP j,
              curr_unitEdgeTangent_succ_eq hP' j, map_add, map_add, map_smul, map_smul, map_smul,
              hj_prev, ihT, ihN, ihB, hθj, hφj]
          · rw [← hj_curr, discreteNormal_succ_eq hP j, discreteNormal_succ_eq hP' j,
              map_add, map_add, map_smul, map_smul, map_smul, hj_prev, ihT, ihN, ihB, hθj, hφj]
          · rw [← hj_curr, discreteBinormal_succ_eq hP j, discreteBinormal_succ_eq hP' j,
              map_add, map_smul, map_smul, hj_prev, ihN, ihB, hφj]
      refine ⟨R, hdet, hcross, fun k => ?_⟩
      rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
      · have hk_eq : k = prevEdgeIdx i0 := Fin.ext (by simp [i0, hk0])
        rw [hk_eq, prev_unitEdgeTangent_eq hP i0, prev_unitEdgeTangent_eq hP' i0, map_sub,
          map_smul, map_smul, hRT, hRN, congrFun hθ i0]
      · have hk1 : k.1 - 1 < n - 1 := by omega
        have hk_eq : k = currEdgeIdx ⟨k.1 - 1, hk1⟩ := by ext; simp; omega
        rw [hk_eq]
        exact (hframe (k.1 - 1) hk1).1
  obtain ⟨R, hdet, hcross, hT⟩ := hT_all
  refine ⟨R, P' 0 - R (P 0), hdet, hcross, fun k => ?_⟩
  obtain ⟨m, hm⟩ := k
  induction m with
  | zero => simp [Fin.zero_eta]
  | succ m ih =>
    have hm' : m < n := Nat.lt_of_succ_lt_succ hm
    have hm1 : m < n + 1 := Nat.lt_succ_of_lt hm'
    let idx : Fin n := ⟨m, hm'⟩
    have hsucc : (⟨m + 1, hm⟩ : Fin (n + 1)) = idx.succ := rfl
    have hcast : (⟨m, hm1⟩ : Fin (n + 1)) = idx.castSucc := rfl
    have hdiff : P idx.succ = P idx.castSucc + edgeVec P idx := by
      rw [edgeVec_def, add_sub_cancel]
    have hdiff' : P' idx.succ = P' idx.castSucc + edgeVec P' idx := by
      rw [edgeVec_def, add_sub_cancel]
    have hedge : R (edgeVec P idx) = edgeVec P' idx := by
      rw [edgeVec_eq_edgeLength_smul_unitEdgeTangent P idx,
        edgeVec_eq_edgeLength_smul_unitEdgeTangent P' idx, map_smul, hT idx, congrFun hℓ idx]
    rw [hsucc, hdiff, hdiff', map_add, hedge, ← hcast, ih hm1]
    abel

end FundamentalTheorem

section EdgeLengthInvariance

/-- Constructs a polygonal curve with the same base vertex $P_0$ and unit edge tangents as $P$,
rescaled to edge lengths $\ell$. -/
noncomputable def reedgePolygon {n : ℕ} (P : Fin (n + 1) → ℝ³) (ℓ : Fin n → ℝ) :
    Fin (n + 1) → ℝ³ :=
  polygonFromTangents (P 0) ℓ (unitEdgeTangent P)

/-- The initial vertex of `reedgePolygon P ℓ` is $P_0$. -/
@[simp]
theorem reedgePolygon_zero {n : ℕ} (P : Fin (n + 1) → ℝ³) (ℓ : Fin n → ℝ) :
    reedgePolygon P ℓ 0 = P 0 :=
  polygonFromTangents_zero (P 0) ℓ (unitEdgeTangent P)

/-- Each edge vector of `reedgePolygon P ℓ` is $\ell_i \, T_i$. -/
theorem edgeVec_reedgePolygon {n : ℕ} (P : Fin (n + 1) → ℝ³) (ℓ : Fin n → ℝ) (i : Fin n) :
    edgeVec (reedgePolygon P ℓ) i = ℓ i • unitEdgeTangent P i :=
  edgeVec_polygonFromTangents (P 0) ℓ (unitEdgeTangent P) i

/-- If `HasNonzeroEdges P` and $\ell_i > 0$ for all $i$, then
`edgeLength (reedgePolygon P ℓ) = ℓ`. -/
theorem edgeLength_reedgePolygon {n : ℕ} {P : Fin (n + 1) → ℝ³} (hP : HasNonzeroEdges P)
    {ℓ : Fin n → ℝ} (hℓ : ∀ i : Fin n, 0 < ℓ i) (i : Fin n) :
    edgeLength (reedgePolygon P ℓ) i = ℓ i := by
  rw [edgeLength_def, edgeVec_reedgePolygon, norm_smul, Real.norm_eq_abs, abs_of_pos (hℓ i),
    norm_unitEdgeTangent hP i, mul_one]

/-- If `HasNonzeroEdges P` and $\ell_i > 0$ for all $i$, `reedgePolygon P ℓ` has nonzero edges. -/
theorem hasNonzeroEdges_reedgePolygon {n : ℕ} {P : Fin (n + 1) → ℝ³} (hP : HasNonzeroEdges P)
    {ℓ : Fin n → ℝ} (hℓ : ∀ i : Fin n, 0 < ℓ i) :
    HasNonzeroEdges (reedgePolygon P ℓ) := by
  rw [hasNonzeroEdges_iff]
  intro i
  rw [← norm_pos_iff, ← edgeLength_def, edgeLength_reedgePolygon hP hℓ i]
  exact hℓ i

/-- Rescaling positive edge lengths leaves all unit edge tangents unchanged. -/
theorem unitEdgeTangent_reedgePolygon {n : ℕ} {P : Fin (n + 1) → ℝ³} (hP : HasNonzeroEdges P)
    {ℓ : Fin n → ℝ} (hℓ : ∀ i : Fin n, 0 < ℓ i) (i : Fin n) :
    unitEdgeTangent (reedgePolygon P ℓ) i = unitEdgeTangent P i := by
  rw [unitEdgeTangent_def, edgeVec_reedgePolygon, edgeLength_reedgePolygon hP hℓ i, smul_smul,
    inv_mul_cancel₀ (hℓ i).ne', one_smul]

/-- Rescaling positive edge lengths preserves `IsFrenetPolygonalCurve`. -/
theorem isFrenetPolygonalCurve_reedgePolygon {n : ℕ} {P : Fin (n + 1) → ℝ³}
    (hP : IsFrenetPolygonalCurve P) {ℓ : Fin n → ℝ} (hℓ : ∀ i : Fin n, 0 < ℓ i) :
    IsFrenetPolygonalCurve (reedgePolygon P ℓ) := by
  refine ⟨hasNonzeroEdges_reedgePolygon hP.hasNonzeroEdges hℓ, fun i => ?_⟩
  simp only [unitEdgeTangent_reedgePolygon hP.hasNonzeroEdges hℓ]
  exact hP.cross3_ne_zero i

/-- Rescaling positive edge lengths leaves all turning angles unchanged. -/
theorem turningAngle_reedgePolygon {n : ℕ} {P : Fin (n + 1) → ℝ³} (hP : HasNonzeroEdges P)
    {ℓ : Fin n → ℝ} (hℓ : ∀ i : Fin n, 0 < ℓ i) (i : Fin (n - 1)) :
    turningAngle (reedgePolygon P ℓ) i = turningAngle P i := by
  simp only [turningAngle_def, unitEdgeTangent_reedgePolygon hP hℓ]

/-- Rescaling positive edge lengths leaves all discrete binormals unchanged. -/
theorem discreteBinormal_reedgePolygon {n : ℕ} {P : Fin (n + 1) → ℝ³} (hP : HasNonzeroEdges P)
    {ℓ : Fin n → ℝ} (hℓ : ∀ i : Fin n, 0 < ℓ i) (i : Fin (n - 1)) :
    discreteBinormal (reedgePolygon P ℓ) i = discreteBinormal P i := by
  simp only [discreteBinormal_def, unitEdgeTangent_reedgePolygon hP hℓ]

/-- Rescaling positive edge lengths leaves all discrete normals unchanged. -/
theorem discreteNormal_reedgePolygon {n : ℕ} {P : Fin (n + 1) → ℝ³} (hP : HasNonzeroEdges P)
    {ℓ : Fin n → ℝ} (hℓ : ∀ i : Fin n, 0 < ℓ i) (i : Fin (n - 1)) :
    discreteNormal (reedgePolygon P ℓ) i = discreteNormal P i := by
  simp only [discreteNormal_def, discreteBinormal_reedgePolygon hP hℓ,
    unitEdgeTangent_reedgePolygon hP hℓ]

/-- Rescaling positive edge lengths leaves all signed torsion angles unchanged. -/
theorem torsionAngle_reedgePolygon {n : ℕ} {P : Fin (n + 1) → ℝ³} (hP : HasNonzeroEdges P)
    {ℓ : Fin n → ℝ} (hℓ : ∀ i : Fin n, 0 < ℓ i) (j : Fin (n - 2)) :
    torsionAngle (reedgePolygon P ℓ) j = torsionAngle P j := by
  simp only [torsionAngle_def, discreteBinormal_reedgePolygon hP hℓ,
    discreteNormal_reedgePolygon hP hℓ]

end EdgeLengthInvariance

section BenchmarkExample

/-- First unit edge tangent $T_0 = (4/5, 0, 3/5)$ of the discrete frame benchmark. -/
noncomputable def frameBasicT0 : ℝ³ := toLp 2 ![4 / 5, 0, 3 / 5]

/-- Second unit edge tangent $T_1 = (16/25, 12/25, 3/5)$ of the discrete frame benchmark. -/
noncomputable def frameBasicT1 : ℝ³ := toLp 2 ![16 / 25, 12 / 25, 3 / 5]

/-- Three-vertex unit-edge polygonal curve $(0, T_0, T_0 + T_1)$ of the discrete frame benchmark. -/
noncomputable def frameBasicPolygon : Fin 3 → ℝ³ := ![0, frameBasicT0, frameBasicT0 + frameBasicT1]

/-- The benchmark vector `frameBasicT0` has unit Euclidean norm. -/
theorem norm_frameBasicT0 : ‖frameBasicT0‖ = 1 := by
  have hsq : ‖frameBasicT0‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; norm_num [frameBasicT0]
  nlinarith [norm_nonneg frameBasicT0]

/-- The benchmark vector `frameBasicT1` has unit Euclidean norm. -/
theorem norm_frameBasicT1 : ‖frameBasicT1‖ = 1 := by
  have hsq : ‖frameBasicT1‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; norm_num [frameBasicT1]
  nlinarith [norm_nonneg frameBasicT1]

/-- Inner product of the benchmark edge tangents: $\langle T_0, T_1 \rangle = 109 / 125$. -/
theorem inner_frameBasicT0_frameBasicT1 : ⟪frameBasicT0, frameBasicT1⟫ = 109 / 125 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  norm_num [frameBasicT0, frameBasicT1, Fin.sum_univ_three, dotProduct]

/-- Edge vectors of `frameBasicPolygon`. -/
theorem edgeVec_frameBasicPolygon_zero : edgeVec frameBasicPolygon 0 = frameBasicT0 := by
  simp [edgeVec_def, frameBasicPolygon]

/-- Second edge vector of `frameBasicPolygon`. -/
theorem edgeVec_frameBasicPolygon_one : edgeVec frameBasicPolygon 1 = frameBasicT1 := by
  simp [edgeVec_def, frameBasicPolygon]

/-- Both edges of `frameBasicPolygon` have unit length. -/
theorem edgeLength_frameBasicPolygon (i : Fin 2) : edgeLength frameBasicPolygon i = 1 := by
  fin_cases i
  · simpa [edgeLength_def, edgeVec_frameBasicPolygon_zero] using norm_frameBasicT0
  · simpa [edgeLength_def, edgeVec_frameBasicPolygon_one] using norm_frameBasicT1

/-- The unit edge tangents of `frameBasicPolygon` reproduce `frameBasicT0` and `frameBasicT1`. -/
theorem unitEdgeTangent_frameBasicPolygon_zero :
    unitEdgeTangent frameBasicPolygon 0 = frameBasicT0 := by
  rw [unitEdgeTangent_def, edgeLength_frameBasicPolygon 0, inv_one, one_smul,
    edgeVec_frameBasicPolygon_zero]

/-- Second unit edge tangent of `frameBasicPolygon`. -/
theorem unitEdgeTangent_frameBasicPolygon_one :
    unitEdgeTangent frameBasicPolygon 1 = frameBasicT1 := by
  rw [unitEdgeTangent_def, edgeLength_frameBasicPolygon 1, inv_one, one_smul,
    edgeVec_frameBasicPolygon_one]

/-- `frameBasicPolygon` satisfies `IsFrenetPolygonalCurve`. -/
theorem isFrenetPolygonalCurve_frameBasicPolygon :
    IsFrenetPolygonalCurve frameBasicPolygon := by
  rw [isFrenetPolygonalCurve_iff_abs_inner_lt_one]
  refine ⟨?_, fun i => ?_⟩
  · rw [hasNonzeroEdges_iff]
    intro i
    rw [← norm_pos_iff, ← edgeLength_def, edgeLength_frameBasicPolygon i]
    exact one_pos
  · obtain rfl : i = 0 := Fin.ext (Fin.val_eq_zero i)
    have hp : prevEdgeIdx (0 : Fin (2 - 1)) = 0 := rfl
    have hc : currEdgeIdx (0 : Fin (2 - 1)) = 1 := rfl
    rw [hp, hc, unitEdgeTangent_frameBasicPolygon_zero, unitEdgeTangent_frameBasicPolygon_one,
      inner_frameBasicT0_frameBasicT1]
    norm_num

/-- Turning angle of `frameBasicPolygon` at its interior vertex: $\theta_1 = \arccos(109/125)$. -/
theorem turningAngle_frameBasicPolygon_zero :
    turningAngle frameBasicPolygon 0 = Real.arccos (109 / 125) := by
  have hp : prevEdgeIdx (0 : Fin (2 - 1)) = 0 := rfl
  have hc : currEdgeIdx (0 : Fin (2 - 1)) = 1 := rfl
  rw [turningAngle_def, hp, hc, unitEdgeTangent_frameBasicPolygon_zero,
    unitEdgeTangent_frameBasicPolygon_one, inner_frameBasicT0_frameBasicT1]

/-- The turning angle of `frameBasicPolygon` lies in $(0, \pi)$. -/
theorem turningAngle_frameBasicPolygon_zero_mem_Ioo :
    turningAngle frameBasicPolygon 0 ∈ Set.Ioo 0 π :=
  turningAngle_mem_Ioo isFrenetPolygonalCurve_frameBasicPolygon 0

end BenchmarkExample

end Papers.arxiv_2609_00673
