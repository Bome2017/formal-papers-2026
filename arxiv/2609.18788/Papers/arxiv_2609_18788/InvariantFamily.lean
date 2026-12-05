module

/- Source paper attribution (adapted work):
   Adapted from: Sergey Korotov and Jérôme Michaud, "Largest-dihedral-angle bisection algorithm
   does not preserve mesh regularity for tetrahedral partitions", arXiv:2609.18788v1,
   https://arxiv.org/abs/2609.18788v1. Copyright (c) 2026 Sergey Korotov, Jérôme Michaud, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2609_18788.DihedralBisection
public import Papers.arxiv_2609_18788.RecurrenceAlgebra

import Mathlib.Geometry.Euclidean.Angle.Unoriented.RightAngle
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Geometry.Euclidean.Volume.Triangle

/-!
# Invariant Tetrahedral Family, Exact Return Geometry, and Degenerating LAB Branch

This module constructs the spatial invariant tetrahedral family $T(a, b) = \mathrm{conv}\{O, P, A,
B\}$ in $\mathbb{R}^3$, the involutive base-ray swap reflection exchanging the two lateral rays, and
the embedded nested largest-dihedral-angle bisection (LAB) branch $T_n$ and unrefined sibling
sequence $S_n$ from Sergey Korotov and Jérôme Michaud, *Largest-dihedral-angle bisection algorithm
does not preserve mesh regularity for tetrahedral partitions* (`arXiv:2609.18788v1`), formalized in
standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_2609_18788`:

- **Base points, seed vertices, and involutive base-ray swap isometry**:
  `labOrigin`, `labApex`, `labVertexA`, `labVertexB`, `labSeedPointA0`, `labSeedPointB0`,
  `labSeedPointA0_eq_labVertexA`, `labSeedPointB0_eq_labVertexB`, `labRaySwap`,
  `labRaySwapAffine`, `labRaySwapIter`, `labRaySwap_apply_labRaySwap`,
  `labRaySwapIter_succ_apply`.
- **Model tetrahedral family $T(a, b)$, unique selected edge, and bisector return geometry**:
  `affineIndependent_labModelVertices`, `labModelTetrahedron`,
  `InLABParamRange.modelTetrahedron`,
  `outwardUnitNormal_labModelTetrahedron_zero`,
  `outwardUnitNormal_labModelTetrahedron_one`,
  `outwardUnitNormal_labModelTetrahedron_two`,
  `outwardUnitNormal_labModelTetrahedron_three`,
  `height_labModelTetrahedron_zero`,
  `height_labModelTetrahedron_one`,
  `height_labModelTetrahedron_two`,
  `height_labModelTetrahedron_three`,
  `volume_labModelTetrahedron`,
  `cos_edgeDihedralAngle_labModelTetrahedron_one_two`,
  `cos_edgeDihedralAngle_labModelTetrahedron_one_three`,
  `edgeDihedralAngle_labModelTetrahedron_zero_one`,
  `edgeDihedralAngle_labModelTetrahedron_zero_two`,
  `edgeDihedralAngle_labModelTetrahedron_zero_three`,
  `cos_edgeDihedralAngle_labModelTetrahedron_two_three`,
  `InLABParamRange.isUniqueLargestDihedralEdge`,
  `infDist_labOrigin_line_labApex_labVertexA`,
  `infDist_labVertexB_line_labApex_labVertexA`,
  `InLABParamRange.dihedralBisectorPoint_eq`,
  `InLABParamRange.dihedralBisectorPoint_ne_midpoint`,
  `InLABParamRange.maxEdgeLength_modelTetrahedron`,
  `InLABParamRange.diam_modelTetrahedron`,
  `InLABParamRange.inradius_modelTetrahedron_lt`,
  `InLABParamRange.diam_div_inradius_modelTetrahedron_ge`,
  `angle_labOrigin_labApex_labVertexA`,
  `angle_labOrigin_labVertexA_labVertexB`,
  `cos_angle_labApex_labVertexA_labVertexB`,
  `InLABParamRange.minDihedralAngle_modelTetrahedron_ge`,
  `InLABParamRange.maxDihedralAngle_modelTetrahedron_le`,
  `InLABParamRange.maxFaceAngle_modelTetrahedron_le`,
  `InLABParamRange.maxAngle_modelTetrahedron_le`.
- **Embedded nested branch $T_n$, sibling tetrahedra $S_n$, and degeneration/angle bounds**:
  `labBranchPointA`, `labBranchPointB`, `labBranchTetrahedron`, `labSeedTetrahedron`,
  `volume_labSeedTetrahedron`, `affineIndependent_labSiblingVertices`, `labSiblingTetrahedron`,
  `labBranchPointB_succ`, `dihedralBisectorPoint_labBranchTetrahedron`,
  `labBranchPointA_succ_mem_openSegment`, `labBranchPointA_mem_seed_segments`,
  `labBranchPointB_mem_seed_segments`, `isUniqueLargestDihedralEdge_labBranchTetrahedron`,
  `isTieFreeLABBisection_labBranchTetrahedron`,
  `closedSimplex_labBranchTetrahedron_succ_subset`,
  `antitone_labBranchTetrahedron_closedSimplex`,
  `angle_OPA_labBranchTetrahedron_le`, `minFaceAngle_labBranchTetrahedron_le`,
  `tendsto_minFaceAngle_labBranchTetrahedron_zero`,
  `diam_div_inradius_labBranchTetrahedron_ge`, `diam_labBranchTetrahedron_eq`,
  `one_le_diam_labBranchTetrahedron`, `tendsto_diam_labBranchTetrahedron_one`,
  `iInter_labBranchTetrahedron_closedSimplex`,
  `edgeDihedralAngle_labBranchTetrahedron_bounds`,
  `minDihedralAngle_labBranchTetrahedron_ge`, `maxDihedralAngle_labBranchTetrahedron_le`,
  `maxFaceAngle_labBranchTetrahedron_le`, `maxAngle_labBranchTetrahedron_le`,
  `labBranchTetrahedron_geometric_conclusions`.

## Source correspondence

Corresponds to `Version-ArXiV-CP.tex` (`arXiv:2609.18788v1`):
- Section 1: non-midpoint bisection remark (`InLABParamRange.dihedralBisectorPoint_ne_midpoint`),
  fixed seed Equation (1.1) and volume remark (`labSeedPointA0`, `labSeedPointB0`,
  `labSeedTetrahedron`, `volume_labSeedTetrahedron`).
- Section 2: invariant tetrahedral family Equation (2.2) (`labModelTetrahedron`,
  `InLABParamRange.modelTetrahedron`), outward unit normals, dihedral cosines Equation (2.5),
  and Lemma 2.1 (`InLABParamRange.isUniqueLargestDihedralEdge`), line distances and exact bisector
  return Equations (2.7)–(2.8) (`infDist_labOrigin_line_labApex_labVertexA`,
  `infDist_labVertexB_line_labApex_labVertexA`, `InLABParamRange.dihedralBisectorPoint_eq`).
- Section 3: Theorem 3.1 covering Equations (1.2)–(1.4) and Equations (3.2)–(3.3)
  (`labBranchTetrahedron_geometric_conclusions` and its component theorems).
- Section 4: embedded branch/sibling step Equation (4.1) and boundary-edge containment
  (`labSiblingTetrahedron`, `isTieFreeLABBisection_labBranchTetrahedron`,
  `labBranchPointA_mem_seed_segments`, `labBranchPointB_mem_seed_segments`).
-/

@[expose] public section

open scoped EuclideanGeometry RealInnerProductSpace

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace Papers.arxiv_2609_18788

open EuclideanGeometry

/-! ### 1. Base points, seed vertices, pairwise distances, and involutive base-ray swap -/

@[simp] private lemma vec3_zero (x y z : ℝ) : (![x, y, z] : Fin 3 → ℝ) 0 = x := rfl
@[simp] private lemma vec3_one (x y z : ℝ) : (![x, y, z] : Fin 3 → ℝ) 1 = y := rfl
@[simp] private lemma vec3_two (x y z : ℝ) : (![x, y, z] : Fin 3 → ℝ) 2 = z := rfl

private lemma dist_sq_eq_coord (u v : ℝ³) :
    dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 + (u 2 - v 2) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]; simp [Real.dist_eq, sq_abs]

private lemma norm_sq_eq_coord (u : ℝ³) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  simpa using dist_sq_eq_coord u 0

private lemma inner_eq_coord (u v : ℝ³) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; simp [mul_comm]

/-- The origin vertex $O = (0, 0, 0) \in \mathbb{R}^3$ of the invariant tetrahedral family. -/
noncomputable def labOrigin : ℝ³ := 0
theorem labOrigin_def : labOrigin = 0 := rfl
@[simp, grind =] theorem labOrigin_apply (i : Fin 3) : labOrigin i = 0 := rfl

/-- The apex vertex $P = (0, 0, 1) \in \mathbb{R}^3$ of the invariant tetrahedral family. -/
noncomputable def labApex : ℝ³ := WithLp.toLp 2 ![0, 0, 1]
theorem labApex_def : labApex = WithLp.toLp 2 ![0, 0, 1] := rfl
@[simp, grind =] theorem labApex_zero : labApex 0 = 0 := rfl
@[simp, grind =] theorem labApex_one : labApex 1 = 0 := rfl
@[simp, grind =] theorem labApex_two : labApex 2 = 1 := rfl

/-- The first lateral base vertex $A(a) = (a, 0, 0) \in \mathbb{R}^3$. -/
noncomputable def labVertexA (a : ℝ) : ℝ³ := WithLp.toLp 2 ![a, 0, 0]
theorem labVertexA_def (a : ℝ) : labVertexA a = WithLp.toLp 2 ![a, 0, 0] := rfl
@[simp, grind =] theorem labVertexA_zero (a : ℝ) : (labVertexA a) 0 = a := rfl
@[simp, grind =] theorem labVertexA_one (a : ℝ) : (labVertexA a) 1 = 0 := rfl
@[simp, grind =] theorem labVertexA_two (a : ℝ) : (labVertexA a) 2 = 0 := rfl

/-- The second lateral base vertex $B(b) = (b c, b s, 0) \in \mathbb{R}^3$. -/
noncomputable def labVertexB (b : ℝ) : ℝ³ := WithLp.toLp 2 ![b * labCos, b * labSin, 0]
theorem labVertexB_def (b : ℝ) : labVertexB b = WithLp.toLp 2 ![b * labCos, b * labSin, 0] := rfl
@[simp, grind =] theorem labVertexB_zero (b : ℝ) : (labVertexB b) 0 = b * labCos := rfl
@[simp, grind =] theorem labVertexB_one (b : ℝ) : (labVertexB b) 1 = b * labSin := rfl
@[simp, grind =] theorem labVertexB_two (b : ℝ) : (labVertexB b) 2 = 0 := rfl

/-- Initial lateral vertex $A_0 = (3 / 16, 0, 0) \in \mathbb{R}^3$ of the seed tetrahedron $T_0$. -/
noncomputable def labSeedPointA0 : ℝ³ := WithLp.toLp 2 ![3 / 16, 0, 0]
theorem labSeedPointA0_def : labSeedPointA0 = WithLp.toLp 2 ![3 / 16, 0, 0] := rfl
@[simp, grind =] theorem labSeedPointA0_zero : labSeedPointA0 0 = 3 / 16 := rfl
@[simp, grind =] theorem labSeedPointA0_one : labSeedPointA0 1 = 0 := rfl
@[simp, grind =] theorem labSeedPointA0_two : labSeedPointA0 2 = 0 := rfl

/-- Initial lateral vertex $B_0 = (7 / 32, \sqrt{15} / 32, 0) \in \mathbb{R}^3$ of the seed
tetrahedron $T_0$. -/
noncomputable def labSeedPointB0 : ℝ³ := WithLp.toLp 2 ![7 / 32, Real.sqrt 15 / 32, 0]
theorem labSeedPointB0_def : labSeedPointB0 = WithLp.toLp 2 ![7 / 32, Real.sqrt 15 / 32, 0] := rfl
@[simp, grind =] theorem labSeedPointB0_zero : labSeedPointB0 0 = 7 / 32 := rfl
@[simp, grind =] theorem labSeedPointB0_one : labSeedPointB0 1 = Real.sqrt 15 / 32 := rfl
@[simp, grind =] theorem labSeedPointB0_two : labSeedPointB0 2 = 0 := rfl

/-- The explicit seed vertex $A_0$ equals `labVertexA labSeedA`. -/
theorem labSeedPointA0_eq_labVertexA : labSeedPointA0 = labVertexA labSeedA := by
  ext i; fin_cases i <;> simp [labSeedA_def]

/-- The explicit seed vertex $B_0$ equals `labVertexB labSeedB`. -/
theorem labSeedPointB0_eq_labVertexB : labSeedPointB0 = labVertexB labSeedB := by
  ext i; fin_cases i <;> simp [labSeedB_def, labCos_def, labSin_def] <;> ring

/-- The vertical edge $OP$ has unit Euclidean length. -/
@[simp, grind =] theorem dist_labOrigin_labApex : dist labOrigin labApex = 1 :=
  (sq_eq_sq₀ dist_nonneg zero_le_one).mp (by rw [dist_sq_eq_coord]; simp)

/-- The Euclidean distance between $O$ and $A(a)$ equals $|a|$. -/
@[simp, grind =] theorem dist_labOrigin_labVertexA (a : ℝ) : dist labOrigin (labVertexA a) = |a| :=
  (sq_eq_sq₀ dist_nonneg (abs_nonneg a)).mp (by rw [dist_sq_eq_coord, sq_abs]; simp)

/-- The Euclidean distance between $O$ and $B(b)$ equals $|b|$. -/
@[simp, grind =] theorem dist_labOrigin_labVertexB (b : ℝ) : dist labOrigin (labVertexB b) = |b| :=
  (sq_eq_sq₀ dist_nonneg (abs_nonneg b)).mp <| by
    rw [dist_sq_eq_coord, sq_abs]
    simp only [labOrigin_apply, labVertexB_zero, labVertexB_one, labVertexB_two, zero_sub, neg_sq,
      sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    linear_combination b ^ 2 * labCos_sq_add_labSin_sq

/-- The Euclidean distance between $A(a)$ and $B(b)$ equals `labBaseEdge a b`. -/
@[simp, grind =] theorem dist_labVertexA_labVertexB (a b : ℝ) :
    dist (labVertexA a) (labVertexB b) = labBaseEdge a b :=
  (sq_eq_sq₀ dist_nonneg (labBaseEdge_nonneg a b)).mp <| by
    rw [dist_sq_eq_coord, labBaseEdge_sq_eq_sum_sq]; simp

/-- The Euclidean distance between $P$ and $A(a)$ equals $\sqrt{1 + a^2}$. -/
@[simp, grind =] theorem dist_labApex_labVertexA (a : ℝ) :
    dist labApex (labVertexA a) = Real.sqrt (1 + a ^ 2) :=
  (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp <| by
    rw [dist_sq_eq_coord, Real.sq_sqrt (by positivity)]; simp; ring

/-- The Euclidean distance between $P$ and $B(b)$ equals $\sqrt{1 + b^2}$. -/
@[simp, grind =] theorem dist_labApex_labVertexB (b : ℝ) :
    dist labApex (labVertexB b) = Real.sqrt (1 + b ^ 2) :=
  (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp <| by
    rw [dist_sq_eq_coord, Real.sq_sqrt (by positivity)]
    simp only [labApex_zero, labVertexB_zero, labApex_one, labVertexB_one, labApex_two,
      labVertexB_two, zero_sub, neg_sq, sub_zero]
    linear_combination b ^ 2 * labCos_sq_add_labSin_sq

/-- Underlying involutive linear map on $\mathbb{R}^3$ exchanging the two lateral base rays. -/
noncomputable def labRaySwapLinear : ℝ³ →ₗ[ℝ] ℝ³ where
  toFun v := WithLp.toLp 2 ![labCos * v 0 + labSin * v 1, labSin * v 0 - labCos * v 1, v 2]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp <;> ring

/-- `labRaySwapLinear` is an involution on $\mathbb{R}^3$. -/
theorem labRaySwapLinear_involutive : Function.Involutive labRaySwapLinear := fun v ↦ by
  ext i; fin_cases i
  · change labCos * (labCos * v 0 + labSin * v 1) + labSin * (labSin * v 0 - labCos * v 1) = v 0
    linear_combination v 0 * labCos_sq_add_labSin_sq
  · change labSin * (labCos * v 0 + labSin * v 1) - labCos * (labSin * v 0 - labCos * v 1) = v 1
    linear_combination v 1 * labCos_sq_add_labSin_sq
  · rfl

/-- `labRaySwapLinear` preserves the Euclidean norm on $\mathbb{R}^3$. -/
theorem norm_labRaySwapLinear (v : ℝ³) : ‖labRaySwapLinear v‖ = ‖v‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [norm_sq_eq_coord, norm_sq_eq_coord]
    change (labCos * v 0 + labSin * v 1) ^ 2 + (labSin * v 0 - labCos * v 1) ^ 2 + v 2 ^ 2 =
      v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2
    linear_combination (v 0 ^ 2 + v 1 ^ 2) * labCos_sq_add_labSin_sq

/-- Involutive linear isometry equivalence on $\mathbb{R}^3$ fixing the vertical axis $OP$ and
exchanging the two lateral base rays $x \mapsto (x, 0, 0)$ and $x \mapsto (x c, x s, 0)$. -/
noncomputable def labRaySwap : ℝ³ ≃ₗᵢ[ℝ] ℝ³ :=
  ⟨LinearEquiv.ofInvolutive labRaySwapLinear labRaySwapLinear_involutive, norm_labRaySwapLinear⟩

theorem labRaySwap_def :
    labRaySwap =
      ⟨LinearEquiv.ofInvolutive labRaySwapLinear labRaySwapLinear_involutive,
        norm_labRaySwapLinear⟩ := rfl

/-- Coordinate formula for `labRaySwap`. -/
theorem labRaySwap_apply (v : ℝ³) :
    labRaySwap v =
      WithLp.toLp 2 ![labCos * v 0 + labSin * v 1, labSin * v 0 - labCos * v 1, v 2] := rfl
@[simp, grind =] theorem labRaySwap_apply_zero (v : ℝ³) :
    (labRaySwap v) 0 = labCos * v 0 + labSin * v 1 := rfl
@[simp, grind =] theorem labRaySwap_apply_one (v : ℝ³) :
    (labRaySwap v) 1 = labSin * v 0 - labCos * v 1 := rfl
@[simp, grind =] theorem labRaySwap_apply_two (v : ℝ³) : (labRaySwap v) 2 = v 2 := rfl

/-- `labRaySwap` is an involution on $\mathbb{R}^3$. -/
@[simp, grind =] theorem labRaySwap_apply_labRaySwap (v : ℝ³) : labRaySwap (labRaySwap v) = v :=
  labRaySwapLinear_involutive v

@[simp, grind =] theorem labRaySwap_symm : labRaySwap.symm = labRaySwap := by
  ext v i; simpa using congrArg (fun w : ℝ³ ↦ w i) (labRaySwap.symm_apply_apply (labRaySwap v))

/-- `labRaySwap` fixes the origin $O$. -/
@[simp, grind =] theorem labRaySwap_labOrigin : labRaySwap labOrigin = labOrigin :=
  map_zero labRaySwap

/-- `labRaySwap` fixes the apex $P$. -/
@[simp, grind =] theorem labRaySwap_labApex : labRaySwap labApex = labApex := by
  ext i; fin_cases i <;> simp

/-- `labRaySwap` maps $A(a)$ to $B(a)$. -/
@[simp, grind =] theorem labRaySwap_labVertexA (a : ℝ) :
    labRaySwap (labVertexA a) = labVertexB a := by ext i; fin_cases i <;> simp [mul_comm]

/-- `labRaySwap` maps $B(b)$ to $A(b)$. -/
@[simp, grind =] theorem labRaySwap_labVertexB (b : ℝ) :
    labRaySwap (labVertexB b) = labVertexA b := by
  rw [← labRaySwap_labVertexA, labRaySwap_apply_labRaySwap]

/-- Affine isometry equivalence induced by `labRaySwap`. -/
noncomputable def labRaySwapAffine : ℝ³ ≃ᵃⁱ[ℝ] ℝ³ := labRaySwap.toAffineIsometryEquiv
theorem labRaySwapAffine_def : labRaySwapAffine = labRaySwap.toAffineIsometryEquiv := rfl
@[simp, grind =] theorem labRaySwapAffine_apply (v : ℝ³) : labRaySwapAffine v = labRaySwap v := rfl

/-- Parity-alternating affine isometry equivalence applying the identity for even $n$ and
`labRaySwapAffine` for odd $n$. -/
noncomputable def labRaySwapIter (n : ℕ) : ℝ³ ≃ᵃⁱ[ℝ] ℝ³ :=
  if n % 2 = 0 then AffineIsometryEquiv.refl ℝ ℝ³ else labRaySwapAffine

theorem labRaySwapIter_def (n : ℕ) :
    labRaySwapIter n =
      if n % 2 = 0 then AffineIsometryEquiv.refl ℝ ℝ³ else labRaySwapAffine := rfl
@[simp, grind =] theorem labRaySwapIter_zero : labRaySwapIter 0 = AffineIsometryEquiv.refl ℝ ℝ³ :=
  rfl
theorem labRaySwapIter_one : labRaySwapIter 1 = labRaySwapAffine := rfl

/-- Stepping from $n$ to $n + 1$ in `labRaySwapIter` precomposes with `labRaySwapAffine`. -/
theorem labRaySwapIter_succ_apply (n : ℕ) (v : ℝ³) :
    labRaySwapIter (n + 1) v = labRaySwapIter n (labRaySwapAffine v) := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [labRaySwapIter_def, Nat.add_mod, h]

@[simp, grind =] theorem labRaySwapIter_apply_self (n : ℕ) (v : ℝ³) :
    labRaySwapIter n (labRaySwapIter n v) = v := by
  by_cases h : n % 2 = 0 <;> simp [labRaySwapIter_def, h]
@[simp, grind =] theorem labRaySwapIter_apply_two (n : ℕ) (v : ℝ³) :
    (labRaySwapIter n v) 2 = v 2 := by
  by_cases h : n % 2 = 0 <;> simp [labRaySwapIter_def, h]

/-- `labRaySwapIter n` fixes the origin $O$ for every $n$. -/
@[simp, grind =] theorem labRaySwapIter_labOrigin (n : ℕ) :
    labRaySwapIter n labOrigin = labOrigin := by
  by_cases h : n % 2 = 0 <;> simp [labRaySwapIter_def, h]

/-- `labRaySwapIter n` fixes the apex $P$ for every $n$. -/
@[simp, grind =] theorem labRaySwapIter_labApex (n : ℕ) :
    labRaySwapIter n labApex = labApex := by
  by_cases h : n % 2 = 0 <;> simp [labRaySwapIter_def, h]

/-! ### 2. Model family $T(a, b)$, outward normals, heights, volume, and dihedral cosines -/

/-- For $a \ne 0$ and $b \ne 0$, the four vertices $O, P, A(a), B(b)$ are affinely independent in
$\mathbb{R}^3$. -/
theorem affineIndependent_labModelVertices {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    AffineIndependent ℝ ![labOrigin, labApex, labVertexA a, labVertexB b] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0, Fintype.linearIndependent_iff]
  intro g hg i
  have huniv : (Finset.univ : Finset {x : Fin 4 // x ≠ 0}) =
      {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by
    ext ⟨x, hx⟩; fin_cases x <;> [exact (hx rfl).elim; simp; simp; simp]
  change ∑ x ∈ (Finset.univ : Finset {x : Fin 4 // x ≠ 0}),
    g x • (![labOrigin, labApex, labVertexA a, labVertexB b] x -ᵥ labOrigin) = 0 at hg
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hg
  have hg1 : g ⟨1, by decide⟩ = 0 := by
    simpa [vsub_eq_sub, labOrigin_def] using congrArg (fun v : ℝ³ ↦ v 2) hg
  have hg3 : g ⟨3, by decide⟩ = 0 := by
    have hc1 := congrArg (fun v : ℝ³ ↦ v 1) hg
    simp only [vsub_eq_sub, labOrigin_def, sub_zero, PiLp.add_apply, PiLp.smul_apply,
      PiLp.zero_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero, labApex_one,
      mul_zero, zero_add] at hc1
    change g ⟨2, by decide⟩ * 0 + g ⟨3, by decide⟩ * (b * labSin) = 0 at hc1
    rw [mul_zero, zero_add, mul_eq_zero] at hc1
    exact hc1.resolve_right (mul_ne_zero hb labSin_pos.ne')
  have hg2 : g ⟨2, by decide⟩ = 0 := by
    have hc0 := congrArg (fun v : ℝ³ ↦ v 0) hg
    simp only [vsub_eq_sub, labOrigin_def, sub_zero, PiLp.add_apply, PiLp.smul_apply,
      PiLp.zero_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero, labApex_zero,
      mul_zero, zero_add] at hc0
    change g ⟨2, by decide⟩ * a + g ⟨3, by decide⟩ * (b * labCos) = 0 at hc0
    rw [hg3, zero_mul, add_zero, mul_eq_zero] at hc0; exact hc0.resolve_right ha
  rcases i with ⟨x, hx⟩; fin_cases x <;> [exact (hx rfl).elim; exact hg1; exact hg2; exact hg3]

/-- The nondegenerate model tetrahedron $T(a, b)$ on vertices $(O, P, A(a), B(b))$ for $a \ne 0$
and $b \ne 0$. -/
noncomputable def labModelTetrahedron (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    Affine.Simplex ℝ ℝ³ 3 :=
  ⟨![labOrigin, labApex, labVertexA a, labVertexB b], affineIndependent_labModelVertices ha hb⟩

theorem labModelTetrahedron_def (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    labModelTetrahedron a b ha hb =
      ⟨![labOrigin, labApex, labVertexA a, labVertexB b],
        affineIndependent_labModelVertices ha hb⟩ := rfl
@[simp, grind =] theorem labModelTetrahedron_points_zero (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (labModelTetrahedron a b ha hb).points 0 = labOrigin := rfl
@[simp, grind =] theorem labModelTetrahedron_points_one (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (labModelTetrahedron a b ha hb).points 1 = labApex := rfl
@[simp, grind =] theorem labModelTetrahedron_points_two (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (labModelTetrahedron a b ha hb).points 2 = labVertexA a := rfl
@[simp, grind =] theorem labModelTetrahedron_points_three (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (labModelTetrahedron a b ha hb).points 3 = labVertexB b := rfl

/-- The model tetrahedron $T(a, b)$ associated to a parameter pair in `InLABParamRange`. -/
noncomputable def InLABParamRange.modelTetrahedron {a b : ℝ} (h : InLABParamRange a b) :
    Affine.Simplex ℝ ℝ³ 3 :=
  labModelTetrahedron a b h.a_ne_zero h.b_ne_zero

theorem InLABParamRange.modelTetrahedron_def {a b : ℝ} (h : InLABParamRange a b) :
    h.modelTetrahedron = labModelTetrahedron a b h.a_ne_zero h.b_ne_zero := rfl
@[simp, grind =] theorem InLABParamRange.modelTetrahedron_points_zero {a b : ℝ}
    (h : InLABParamRange a b) : h.modelTetrahedron.points 0 = labOrigin := rfl
@[simp, grind =] theorem InLABParamRange.modelTetrahedron_points_one {a b : ℝ}
    (h : InLABParamRange a b) : h.modelTetrahedron.points 1 = labApex := rfl
@[simp, grind =] theorem InLABParamRange.modelTetrahedron_points_two {a b : ℝ}
    (h : InLABParamRange a b) : h.modelTetrahedron.points 2 = labVertexA a := rfl
@[simp, grind =] theorem InLABParamRange.modelTetrahedron_points_three {a b : ℝ}
    (h : InLABParamRange a b) : h.modelTetrahedron.points 3 = labVertexB b := rfl

private lemma eq_outwardUnitNormal_and_height (s : Affine.Simplex ℝ ℝ³ 3) {i j₀ : Fin 4}
    (hj₀ : j₀ ≠ i) {u : ℝ³} (hu_norm : ‖u‖ = 1)
    (hu_orth : ∀ k : Fin 4, k ≠ i → ⟪u, s.points k - s.points j₀⟫ = 0)
    (hu_pos : 0 < ⟪u, s.points j₀ - s.points i⟫) :
    s.outwardUnitNormal i = u ∧ s.height i = ⟪u, s.points j₀ - s.points i⟫ := by
  have hj₀_mem : s.points j₀ ∈ Set.range (s.faceOpposite i).points := by
    rw [Affine.Simplex.range_faceOpposite_points]; exact ⟨j₀, by simp [hj₀], rfl⟩
  have hu_mem : u ∈ (affineSpan ℝ (Set.range (s.faceOpposite i).points)).directionᗮ := by
    rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_left_ne ℝ hj₀_mem]
    intro w hw; rw [real_inner_comm]
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
      (fun _ _ _ hx ↦ by rw [real_inner_smul_right, hx, mul_zero]) hw
    rintro _ ⟨q, ⟨hq, -⟩, rfl⟩
    rw [Affine.Simplex.range_faceOpposite_points] at hq; obtain ⟨k, hk, rfl⟩ := hq
    change ⟪u, s.points j₀ -ᵥ s.points k⟫ = 0
    rw [vsub_eq_sub, ← neg_sub (s.points k) (s.points j₀), inner_neg_right,
      hu_orth k (by simpa using hk), neg_zero]
  have hspan : Submodule.span ℝ {u} =
      (affineSpan ℝ (Set.range (s.faceOpposite i).points)).directionᗮ := by
    refine Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu_mem)) ?_
    have hrank_F :
        Module.finrank ℝ (affineSpan ℝ (Set.range (s.faceOpposite i).points)).direction = 2 := by
      rw [direction_affineSpan,
        (s.faceOpposite i).independent.finrank_vectorSpan (Fintype.card_fin 3)]
    have hadd := Submodule.finrank_add_finrank_orthogonal
      (affineSpan ℝ (Set.range (s.faceOpposite i).points)).direction
    rw [hrank_F, finrank_euclideanSpace_fin] at hadd
    rw [finrank_span_singleton fun h0 ↦ by rw [h0, norm_zero] at hu_norm; norm_num at hu_norm]
    omega
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp <|
    hspan.symm ▸ s.outwardUnitNormal_mem_faceOpposite_orthogonal i
  have hc_abs : |c| = 1 := by
    have h1 := s.norm_outwardUnitNormal i
    rwa [← hc, norm_smul, hu_norm, mul_one, Real.norm_eq_abs] at h1
  have hdot := s.inner_outwardUnitNormal_sub_vertex hj₀
  rw [← hc, real_inner_smul_left] at hdot
  have hc_pos : 0 < c := by nlinarith [s.height_pos i]
  have hc1 : c = 1 := by rcases (abs_eq zero_le_one).mp hc_abs with rfl | rfl <;> [rfl; linarith]
  subst hc1; exact ⟨by simpa using hc.symm, by linarith⟩

private lemma outwardUnitNormal_and_height_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (labModelTetrahedron a b ha.ne' hb.ne').outwardUnitNormal 1 = WithLp.toLp 2 ![0, 0, -1] ∧
      (labModelTetrahedron a b ha.ne' hb.ne').height 1 = 1 := by
  have h := eq_outwardUnitNormal_and_height (labModelTetrahedron a b ha.ne' hb.ne')
    (i := 1) (j₀ := 0) (by decide) (u := WithLp.toLp 2 ![0, 0, -1])
    ((sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [norm_sq_eq_coord]; simp))
    (fun k hk ↦ by fin_cases k <;> [simp; exact (hk rfl).elim; (rw [inner_eq_coord]; simp);
      (rw [inner_eq_coord]; simp)])
    (by rw [inner_eq_coord]; simp)
  exact ⟨h.1, h.2.trans (by rw [inner_eq_coord]; simp)⟩

private lemma outwardUnitNormal_and_height_three {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (labModelTetrahedron a b ha.ne' hb.ne').outwardUnitNormal 3 = WithLp.toLp 2 ![0, -1, 0] ∧
      (labModelTetrahedron a b ha.ne' hb.ne').height 3 = b * labSin := by
  have h := eq_outwardUnitNormal_and_height (labModelTetrahedron a b ha.ne' hb.ne')
    (i := 3) (j₀ := 0) (by decide) (u := WithLp.toLp 2 ![0, -1, 0])
    ((sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [norm_sq_eq_coord]; simp))
    (fun k hk ↦ by fin_cases k <;> [simp; (rw [inner_eq_coord]; simp);
      (rw [inner_eq_coord]; simp); exact (hk rfl).elim])
    (by rw [inner_eq_coord]; simpa using mul_pos hb labSin_pos)
  exact ⟨h.1, h.2.trans (by rw [inner_eq_coord]; simp)⟩

private lemma outwardUnitNormal_and_height_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (labModelTetrahedron a b ha.ne' hb.ne').outwardUnitNormal 2 =
        WithLp.toLp 2 ![-labSin, labCos, 0] ∧
      (labModelTetrahedron a b ha.ne' hb.ne').height 2 = a * labSin := by
  have h := eq_outwardUnitNormal_and_height (labModelTetrahedron a b ha.ne' hb.ne')
    (i := 2) (j₀ := 0) (by decide) (u := WithLp.toLp 2 ![-labSin, labCos, 0])
    ((sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
      rw [norm_sq_eq_coord]; simp; linear_combination labCos_sq_add_labSin_sq)
    (fun k hk ↦ by fin_cases k <;> [simp; (rw [inner_eq_coord]; simp); exact (hk rfl).elim;
      (rw [inner_eq_coord]; simp; ring)])
    (by rw [inner_eq_coord]; simpa [mul_comm] using mul_pos ha labSin_pos)
  exact ⟨h.1, h.2.trans (by rw [inner_eq_coord]; simp [mul_comm])⟩

private lemma outwardUnitNormal_and_height_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (labModelTetrahedron a b ha.ne' hb.ne').outwardUnitNormal 0 =
        (labFaceDoubleArea a b)⁻¹ •
          WithLp.toLp 2 ![b * labSin, a - b * labCos, a * b * labSin] ∧
      (labModelTetrahedron a b ha.ne' hb.ne').height 0 =
        a * b * labSin / labFaceDoubleArea a b := by
  have hw := labFaceDoubleArea_pos (a := a) hb; have hs := labSin_pos
  let v : ℝ³ := WithLp.toLp 2 ![b * labSin, a - b * labCos, a * b * labSin]
  have hv_norm : ‖(labFaceDoubleArea a b)⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw.le),
      show ‖v‖ = labFaceDoubleArea a b from (sq_eq_sq₀ (norm_nonneg _) hw.le).mp
        (by rw [norm_sq_eq_coord, labFaceDoubleArea_sq_eq_sum_sq]; simp [v]),
      inv_mul_cancel₀ hw.ne']
  have hdot1 : ⟪(labFaceDoubleArea a b)⁻¹ • v,
      (labModelTetrahedron a b ha.ne' hb.ne').points 1 -
        (labModelTetrahedron a b ha.ne' hb.ne').points 0⟫ =
      a * b * labSin / labFaceDoubleArea a b := by
    rw [real_inner_smul_left, inner_eq_coord]
    simp only [v, labModelTetrahedron_points_one, labModelTetrahedron_points_zero, PiLp.sub_apply,
      labApex_zero, labOrigin_apply, sub_zero, labApex_one, labApex_two, vec3_zero, vec3_one,
      vec3_two]; ring
  have h := eq_outwardUnitNormal_and_height (labModelTetrahedron a b ha.ne' hb.ne')
    (i := 0) (j₀ := 1) (by decide) (u := (labFaceDoubleArea a b)⁻¹ • v) hv_norm
    (fun k hk ↦ by
      fin_cases k
      · exact (hk rfl).elim
      · simp
      · rw [real_inner_smul_left, inner_eq_coord]
        simp only [v, Fin.reduceFinMk, labModelTetrahedron_points_two,
          labModelTetrahedron_points_one, PiLp.sub_apply, labVertexA_zero, labApex_zero,
          labVertexA_one, labApex_one, labVertexA_two, labApex_two, vec3_zero, vec3_one, vec3_two]
        ring
      · rw [real_inner_smul_left, inner_eq_coord]
        simp only [v, Fin.reduceFinMk, labModelTetrahedron_points_three,
          labModelTetrahedron_points_one, PiLp.sub_apply, labVertexB_zero, labApex_zero,
          labVertexB_one, labApex_one, labVertexB_two, labApex_two, vec3_zero, vec3_one, vec3_two]
        ring)
    (by rw [hdot1]; positivity)
  exact ⟨h.1, h.2.trans hdot1⟩

/-- Outward unit normal to face $PAB$ (opposite $O$) of $T(a, b)$ for $a, b > 0$. -/
theorem outwardUnitNormal_labModelTetrahedron_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (labModelTetrahedron a b ha.ne' hb.ne').outwardUnitNormal 0 =
      (labFaceDoubleArea a b)⁻¹ •
        WithLp.toLp 2 ![b * labSin, a - b * labCos, a * b * labSin] :=
  (outwardUnitNormal_and_height_zero ha hb).1

/-- Outward unit normal to face $OAB$ (opposite $P$) of $T(a, b)$ for $a, b > 0$. -/
theorem outwardUnitNormal_labModelTetrahedron_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (labModelTetrahedron a b ha.ne' hb.ne').outwardUnitNormal 1 = WithLp.toLp 2 ![0, 0, -1] :=
  (outwardUnitNormal_and_height_one ha hb).1

/-- Outward unit normal to face $OPB$ (opposite $A$) of $T(a, b)$ for $a, b > 0$. -/
theorem outwardUnitNormal_labModelTetrahedron_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (labModelTetrahedron a b ha.ne' hb.ne').outwardUnitNormal 2 =
      WithLp.toLp 2 ![-labSin, labCos, 0] :=
  (outwardUnitNormal_and_height_two ha hb).1

/-- Outward unit normal to face $OPA$ (opposite $B$) of $T(a, b)$ for $a, b > 0$. -/
theorem outwardUnitNormal_labModelTetrahedron_three {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (labModelTetrahedron a b ha.ne' hb.ne').outwardUnitNormal 3 = WithLp.toLp 2 ![0, -1, 0] :=
  (outwardUnitNormal_and_height_three ha hb).1

/-- Altitude height from $O$ to face $PAB$ of $T(a, b)$ for $a, b > 0$. -/
theorem height_labModelTetrahedron_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (labModelTetrahedron a b ha.ne' hb.ne').height 0 =
      a * b * labSin / labFaceDoubleArea a b :=
  (outwardUnitNormal_and_height_zero ha hb).2

/-- Altitude height from $P$ to face $OAB$ of $T(a, b)$ for $a, b > 0$. -/
theorem height_labModelTetrahedron_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (labModelTetrahedron a b ha.ne' hb.ne').height 1 = 1 :=
  (outwardUnitNormal_and_height_one ha hb).2

/-- Altitude height from $A$ to face $OPB$ of $T(a, b)$ for $a, b > 0$. -/
theorem height_labModelTetrahedron_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (labModelTetrahedron a b ha.ne' hb.ne').height 2 = a * labSin :=
  (outwardUnitNormal_and_height_two ha hb).2

/-- Altitude height from $B$ to face $OPA$ of $T(a, b)$ for $a, b > 0$. -/
theorem height_labModelTetrahedron_three {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (labModelTetrahedron a b ha.ne' hb.ne').height 3 = b * labSin :=
  (outwardUnitNormal_and_height_three ha hb).2

private lemma angle_labApex_labOrigin_labVertexA (a : ℝ) :
    ∠ labApex labOrigin (labVertexA a) = Real.pi / 2 := by
  rw [← dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two, dist_labApex_labVertexA,
    dist_comm labApex labOrigin, dist_labOrigin_labApex, dist_comm (labVertexA a) labOrigin,
    dist_labOrigin_labVertexA]
  have hsq : Real.sqrt (1 + a ^ 2) * Real.sqrt (1 + a ^ 2) = 1 + a ^ 2 :=
    Real.mul_self_sqrt (by positivity)
  have habs : |a| * |a| = a ^ 2 := by rw [← sq, sq_abs]
  linarith

private lemma faceOpposite_three_volume {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ((labModelTetrahedron a b ha.ne' hb.ne').faceOpposite 3).volume = a / 2 := by
  let F : Affine.Triangle ℝ ℝ³ := (labModelTetrahedron a b ha.ne' hb.ne').faceOpposite 3
  have hp0 : F.points 0 = labOrigin := by
    simp [F, Affine.Simplex.faceOpposite_point_eq_point_succAbove, Fin.succAbove]
  have hp1 : F.points 1 = labApex := by
    simp [F, Affine.Simplex.faceOpposite_point_eq_point_succAbove, Fin.succAbove]
  have hp2 : F.points 2 = labVertexA a := by
    simp [F, Affine.Simplex.faceOpposite_point_eq_point_succAbove, Fin.succAbove]
  change F.volume = a / 2
  rw [F.volume_eq_mul_sin (i₁ := 1) (i₂ := 0) (i₃ := 2) (by decide) (by decide) (by decide),
    hp0, hp1, hp2, angle_labApex_labOrigin_labVertexA, Real.sin_pi_div_two,
    dist_comm labApex labOrigin, dist_labOrigin_labApex, dist_labOrigin_labVertexA, abs_of_pos ha]
  ring

/-- Three-dimensional volume $a b s / 6$ of the model tetrahedron $T(a, b)$ for $a, b > 0$. -/
theorem volume_labModelTetrahedron {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (labModelTetrahedron a b ha.ne' hb.ne').volume = a * b * labSin / 6 := by
  have hv : (labModelTetrahedron a b ha.ne' hb.ne').volume =
      (3 : ℝ)⁻¹ * (labModelTetrahedron a b ha.ne' hb.ne').height 3 *
        ((labModelTetrahedron a b ha.ne' hb.ne').faceOpposite 3).volume := by
    simpa using (labModelTetrahedron a b ha.ne' hb.ne').volume_eq 3
  rw [hv, height_labModelTetrahedron_three ha hb, faceOpposite_three_volume ha hb]; ring

private lemma faceOpposite_zero_volume {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ((labModelTetrahedron a b ha.ne' hb.ne').faceOpposite 0).volume =
      labFaceDoubleArea a b / 2 := by
  have hv : (labModelTetrahedron a b ha.ne' hb.ne').volume =
      (3 : ℝ)⁻¹ * (labModelTetrahedron a b ha.ne' hb.ne').height 0 *
        ((labModelTetrahedron a b ha.ne' hb.ne').faceOpposite 0).volume := by
    simpa using (labModelTetrahedron a b ha.ne' hb.ne').volume_eq 0
  rw [volume_labModelTetrahedron ha hb, height_labModelTetrahedron_zero ha hb] at hv
  have habs : a * b * labSin ≠ 0 := mul_ne_zero (mul_ne_zero ha.ne' hb.ne') labSin_pos.ne'
  have hw : labFaceDoubleArea a b ≠ 0 := (labFaceDoubleArea_pos hb).ne'
  exact mul_left_cancel₀ habs (by field_simp [hw] at hv ⊢; linarith)

/-- Cosine $(a - b c) / W(a, b)$ of the internal dihedral angle along edge $PA$ of $T(a, b)$ for
$a, b > 0$. -/
theorem cos_edgeDihedralAngle_labModelTetrahedron_one_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.cos (edgeDihedralAngle (labModelTetrahedron a b ha.ne' hb.ne') 1 2) =
      (a - b * labCos) / labFaceDoubleArea a b := by
  rw [edgeDihedralAngle_eq_dihedralAngle (labModelTetrahedron a b ha.ne' hb.ne')
      (k := 0) (l := 3) (by decide),
    Affine.Simplex.cos_dihedralAngle_eq_neg_inner_outwardUnitNormal,
    outwardUnitNormal_labModelTetrahedron_zero ha hb,
    outwardUnitNormal_labModelTetrahedron_three ha hb, real_inner_smul_left, inner_eq_coord]
  simp only [vec3_zero, vec3_one, vec3_two]; ring

/-- Cosine $(b - a c) / W(a, b)$ of the internal dihedral angle along edge $PB$ of $T(a, b)$ for
$a, b > 0$. -/
theorem cos_edgeDihedralAngle_labModelTetrahedron_one_three {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.cos (edgeDihedralAngle (labModelTetrahedron a b ha.ne' hb.ne') 1 3) =
      (b - a * labCos) / labFaceDoubleArea a b := by
  rw [edgeDihedralAngle_eq_dihedralAngle (labModelTetrahedron a b ha.ne' hb.ne')
      (k := 0) (l := 2) (by decide),
    Affine.Simplex.cos_dihedralAngle_eq_neg_inner_outwardUnitNormal,
    outwardUnitNormal_labModelTetrahedron_zero ha hb,
    outwardUnitNormal_labModelTetrahedron_two ha hb, real_inner_smul_left, inner_eq_coord]
  simp only [vec3_zero, vec3_one, vec3_two]
  have hnum : -((b * labSin) * -labSin + (a - b * labCos) * labCos + a * b * labSin * 0) =
      b - a * labCos := by linear_combination b * labCos_sq_add_labSin_sq
  calc
    -((labFaceDoubleArea a b)⁻¹ *
        ((b * labSin) * -labSin + (a - b * labCos) * labCos + a * b * labSin * 0)) =
      (-((b * labSin) * -labSin + (a - b * labCos) * labCos + a * b * labSin * 0)) /
        labFaceDoubleArea a b := by ring
    _ = (b - a * labCos) / labFaceDoubleArea a b := by rw [hnum]

private lemma edgeDihedralAngle_eq_of_cos_eq {s : Affine.Simplex ℝ ℝ³ 3} {i j : Fin 4}
    (hij : i ≠ j) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi)
    (hcos : Real.cos (edgeDihedralAngle s i j) = Real.cos θ) :
    edgeDihedralAngle s i j = θ :=
  Real.injOn_cos ⟨(edgeDihedralAngle_pos s hij).le, (edgeDihedralAngle_lt_pi s hij).le⟩
    ⟨hθ0, hθpi⟩ hcos

/-- Internal dihedral angle $\gamma = \arccos(7 / 8)$ along the vertical edge $OP$ of $T(a, b)$ for
$a, b > 0$. -/
theorem edgeDihedralAngle_labModelTetrahedron_zero_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    edgeDihedralAngle (labModelTetrahedron a b ha.ne' hb.ne') 0 1 = labMinDihedralBound :=
  edgeDihedralAngle_eq_of_cos_eq (by decide) labMinDihedralBound_pos.le
    (labMinDihedralBound_lt_labMaxAngleBound.trans labMaxAngleBound_lt_pi).le <| by
      rw [edgeDihedralAngle_eq_dihedralAngle (labModelTetrahedron a b ha.ne' hb.ne')
          (k := 2) (l := 3) (by decide),
        Affine.Simplex.cos_dihedralAngle_eq_neg_inner_outwardUnitNormal,
        outwardUnitNormal_labModelTetrahedron_two ha hb,
        outwardUnitNormal_labModelTetrahedron_three ha hb, inner_eq_coord, cos_labMinDihedralBound]
      simp

/-- Right internal dihedral angle $\pi / 2$ along edge $OA$ of $T(a, b)$ for $a, b > 0$. -/
theorem edgeDihedralAngle_labModelTetrahedron_zero_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    edgeDihedralAngle (labModelTetrahedron a b ha.ne' hb.ne') 0 2 = Real.pi / 2 :=
  edgeDihedralAngle_eq_of_cos_eq (by decide) (by positivity) (by linarith [Real.pi_pos]) <| by
    rw [edgeDihedralAngle_eq_dihedralAngle (labModelTetrahedron a b ha.ne' hb.ne')
        (k := 1) (l := 3) (by decide),
      Affine.Simplex.cos_dihedralAngle_eq_neg_inner_outwardUnitNormal,
      outwardUnitNormal_labModelTetrahedron_one ha hb,
      outwardUnitNormal_labModelTetrahedron_three ha hb, inner_eq_coord, Real.cos_pi_div_two]; simp

/-- Right internal dihedral angle $\pi / 2$ along edge $OB$ of $T(a, b)$ for $a, b > 0$. -/
theorem edgeDihedralAngle_labModelTetrahedron_zero_three {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    edgeDihedralAngle (labModelTetrahedron a b ha.ne' hb.ne') 0 3 = Real.pi / 2 :=
  edgeDihedralAngle_eq_of_cos_eq (by decide) (by positivity) (by linarith [Real.pi_pos]) <| by
    rw [edgeDihedralAngle_eq_dihedralAngle (labModelTetrahedron a b ha.ne' hb.ne')
        (k := 1) (l := 2) (by decide),
      Affine.Simplex.cos_dihedralAngle_eq_neg_inner_outwardUnitNormal,
      outwardUnitNormal_labModelTetrahedron_one ha hb,
      outwardUnitNormal_labModelTetrahedron_two ha hb, inner_eq_coord, Real.cos_pi_div_two]; simp

/-- Cosine $a b s / W(a, b)$ of the internal dihedral angle along edge $AB$ of $T(a, b)$ for
$a, b > 0$. -/
theorem cos_edgeDihedralAngle_labModelTetrahedron_two_three {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.cos (edgeDihedralAngle (labModelTetrahedron a b ha.ne' hb.ne') 2 3) =
      a * b * labSin / labFaceDoubleArea a b := by
  rw [edgeDihedralAngle_eq_dihedralAngle (labModelTetrahedron a b ha.ne' hb.ne')
      (k := 0) (l := 1) (by decide),
    Affine.Simplex.cos_dihedralAngle_eq_neg_inner_outwardUnitNormal,
    outwardUnitNormal_labModelTetrahedron_zero ha hb,
    outwardUnitNormal_labModelTetrahedron_one ha hb, real_inner_smul_left, inner_eq_coord]
  simp only [vec3_zero, vec3_one, vec3_two]; ring

/-! ### 3. Unique selected edge, bisector return step, and metric/angle bounds on $T(a, b)$ -/

private lemma edgeDihedralAngle_lt_of_cos_nonneg {s : Affine.Simplex ℝ ℝ³ 3} {i j p q : Fin 4}
    (hij : i ≠ j) (hpq : p ≠ q) (hneg : Real.cos (edgeDihedralAngle s p q) < 0)
    (hnonneg : 0 ≤ Real.cos (edgeDihedralAngle s i j)) :
    edgeDihedralAngle s i j < edgeDihedralAngle s p q := by
  rw [← Real.arccos_cos (edgeDihedralAngle_pos s hij).le (edgeDihedralAngle_lt_pi s hij).le,
    ← Real.arccos_cos (edgeDihedralAngle_pos s hpq).le (edgeDihedralAngle_lt_pi s hpq).le]
  exact Real.arccos_lt_arccos (Real.neg_one_le_cos _) (hneg.trans_le hnonneg) (Real.cos_le_one _)

/-- For `(a, b)` in `InLABParamRange`, the edge $PA$ (indices `1, 2`) carries the strictly unique
largest internal dihedral angle of `h.modelTetrahedron`. -/
theorem InLABParamRange.isUniqueLargestDihedralEdge {a b : ℝ} (h : InLABParamRange a b) :
    IsUniqueLargestDihedralEdge h.modelTetrahedron 1 2 := by
  rw [isUniqueLargestDihedralEdge_iff]
  refine ⟨by decide, fun i j hij hset ↦ ?_⟩
  have hPA_neg : Real.cos (edgeDihedralAngle h.modelTetrahedron 1 2) < 0 := by
    rw [h.modelTetrahedron_def, cos_edgeDihedralAngle_labModelTetrahedron_one_two h.a_pos h.b_pos]
    exact h.cos_dihedralPA_neg
  have h01 := edgeDihedralAngle_lt_of_cos_nonneg (i := 0) (j := 1) (by decide) (by decide) hPA_neg
    (by rw [h.modelTetrahedron_def, edgeDihedralAngle_labModelTetrahedron_zero_one h.a_pos h.b_pos,
          cos_labMinDihedralBound]; exact labCos_pos.le)
  have h02 := edgeDihedralAngle_lt_of_cos_nonneg (i := 0) (j := 2) (by decide) (by decide) hPA_neg
    (by rw [h.modelTetrahedron_def, edgeDihedralAngle_labModelTetrahedron_zero_two h.a_pos h.b_pos,
          Real.cos_pi_div_two])
  have h03 := edgeDihedralAngle_lt_of_cos_nonneg (i := 0) (j := 3) (by decide) (by decide) hPA_neg
    (by rw [h.modelTetrahedron_def,
          edgeDihedralAngle_labModelTetrahedron_zero_three h.a_pos h.b_pos, Real.cos_pi_div_two])
  have h13 := edgeDihedralAngle_lt_of_cos_nonneg (i := 1) (j := 3) (by decide) (by decide) hPA_neg
    (by rw [h.modelTetrahedron_def,
          cos_edgeDihedralAngle_labModelTetrahedron_one_three h.a_pos h.b_pos]
        exact h.cos_dihedralPB_pos.le)
  have h23 := edgeDihedralAngle_lt_of_cos_nonneg (i := 2) (j := 3) (by decide) (by decide) hPA_neg
    (by rw [h.modelTetrahedron_def,
          cos_edgeDihedralAngle_labModelTetrahedron_two_three h.a_pos h.b_pos]
        exact h.cos_dihedralAB_pos.le)
  fin_cases i <;> fin_cases j <;>
    first | exact (hij rfl).elim | exact (hset (by decide)).elim |
      exact h01 | exact h02 | exact h03 | exact h13 | exact h23

private lemma range_fin2 {α : Type*} (f : Fin 2 → α) : Set.range f = {f 0, f 1} := by
  ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi], by rintro (rfl | rfl) <;> exact ⟨_, rfl⟩⟩

private lemma triangle_height_eq_infDist (t : Affine.Triangle ℝ ℝ³) (k : Fin 3) :
    t.height k =
      Metric.infDist (t.points k)
        (affineSpan ℝ ({(t.faceOpposite k).points 0, (t.faceOpposite k).points 1} : Set ℝ³)) := by
  rw [Affine.Simplex.height, Affine.Simplex.altitudeFoot, Affine.Simplex.orthogonalProjectionSpan,
    EuclideanGeometry.dist_orthogonalProjection_eq_infDist, range_fin2]

/-- Orthogonal distance $a / \sqrt{1 + a^2}$ from $O$ to the line $PA(a)$ for $a > 0$. -/
theorem infDist_labOrigin_line_labApex_labVertexA {a : ℝ} (ha : 0 < a) :
    Metric.infDist labOrigin (affineSpan ℝ ({labApex, labVertexA a} : Set ℝ³)) =
      a / Real.sqrt (1 + a ^ 2) := by
  let F : Affine.Triangle ℝ ℝ³ := (labModelTetrahedron a 1 ha.ne' one_ne_zero).faceOpposite 3
  have hp0 : F.points 0 = labOrigin := by
    simp [F, Affine.Simplex.faceOpposite_point_eq_point_succAbove, Fin.succAbove]
  have hp1 : F.points 1 = labApex := by
    simp [F, Affine.Simplex.faceOpposite_point_eq_point_succAbove, Fin.succAbove]
  have hp2 : F.points 2 = labVertexA a := by
    simp [F, Affine.Simplex.faceOpposite_point_eq_point_succAbove, Fin.succAbove]
  have hq0 : (F.faceOpposite 0).points 0 = labApex :=
    (F.faceOpposite_point_eq_point_succAbove 0 0).trans hp1
  have hq1 : (F.faceOpposite 0).points 1 = labVertexA a :=
    (F.faceOpposite_point_eq_point_succAbove 0 1).trans hp2
  have hvol : F.volume = a / 2 := faceOpposite_three_volume ha zero_lt_one
  have hv := F.volume_eq_height_mul (i₁ := 0) (i₂ := 1) (i₃ := 2)
    (by decide) (by decide) (by decide)
  rw [hvol, triangle_height_eq_infDist, hp0, hp1, hp2, hq0, hq1, dist_labApex_labVertexA] at hv
  have hsqrt : (0 : ℝ) < Real.sqrt (1 + a ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [eq_div_iff hsqrt.ne']; linarith

/-- Orthogonal distance $W(a, b) / \sqrt{1 + a^2}$ from $B(b)$ to the line $PA(a)$ for
$a, b > 0$. -/
theorem infDist_labVertexB_line_labApex_labVertexA {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Metric.infDist (labVertexB b) (affineSpan ℝ ({labApex, labVertexA a} : Set ℝ³)) =
      labFaceDoubleArea a b / Real.sqrt (1 + a ^ 2) := by
  let F : Affine.Triangle ℝ ℝ³ := (labModelTetrahedron a b ha.ne' hb.ne').faceOpposite 0
  have hp0 : F.points 0 = labApex := by
    simp [F, Affine.Simplex.faceOpposite_point_eq_point_succAbove, Fin.succAbove]
  have hp1 : F.points 1 = labVertexA a := by
    simp [F, Affine.Simplex.faceOpposite_point_eq_point_succAbove, Fin.succAbove]
  have hp2 : F.points 2 = labVertexB b := by
    simp [F, Affine.Simplex.faceOpposite_point_eq_point_succAbove, Fin.succAbove]
  have hq0 : (F.faceOpposite 2).points 0 = labApex :=
    (F.faceOpposite_point_eq_point_succAbove 2 0).trans hp0
  have hq1 : (F.faceOpposite 2).points 1 = labVertexA a :=
    (F.faceOpposite_point_eq_point_succAbove 2 1).trans hp1
  have hvol : F.volume = labFaceDoubleArea a b / 2 := faceOpposite_zero_volume ha hb
  have hv := F.volume_eq_height_mul (i₁ := 2) (i₂ := 0) (i₃ := 1)
    (by decide) (by decide) (by decide)
  rw [hvol, triangle_height_eq_infDist, hp0, hp1, hp2, hq0, hq1, dist_labApex_labVertexA] at hv
  have hsqrt : (0 : ℝ) < Real.sqrt (1 + a ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [eq_div_iff hsqrt.ne']; linarith

/-- For `(a, b)` in `InLABParamRange`, the internal dihedral angle-bisector point opposite edge
$PA$ on edge $OB$ equals `labVertexB (labParamStep (a, b)).1`. -/
theorem InLABParamRange.dihedralBisectorPoint_eq {a b : ℝ} (h : InLABParamRange a b) :
    dihedralBisectorPoint h.modelTetrahedron 0 3 = labVertexB (labParamStep (a, b)).1 := by
  rw [dihedralBisectorPoint_def, h.modelTetrahedron_points_zero,
    h.modelTetrahedron_points_three, h.modelTetrahedron_def,
    height_labModelTetrahedron_zero h.a_pos h.b_pos,
    height_labModelTetrahedron_three h.a_pos h.b_pos]
  have haw : a + labFaceDoubleArea a b ≠ 0 := (add_pos h.a_pos h.labFaceDoubleArea_pos).ne'
  have hrat : (a * b * labSin / labFaceDoubleArea a b) /
      (a * b * labSin / labFaceDoubleArea a b + b * labSin) =
        a / (a + labFaceDoubleArea a b) := by
    field_simp [h.b_ne_zero, labSin_pos.ne', h.labFaceDoubleArea_pos.ne', haw]
  rw [hrat, AffineMap.lineMap_apply_module, labOrigin_def, smul_zero, zero_add]
  ext i; fin_cases i <;> simp [labParamStep_fst] <;> ring

/-- For `(a, b)` in `InLABParamRange`, the dihedral bisector point on $OB$ is strictly distinct
from the midpoint of $OB$, witnessing that largest-dihedral-angle bisection differs from
longest-edge bisection. -/
theorem InLABParamRange.dihedralBisectorPoint_ne_midpoint {a b : ℝ} (h : InLABParamRange a b) :
    dihedralBisectorPoint h.modelTetrahedron 0 3 ≠ midpoint ℝ labOrigin (labVertexB b) := by
  rw [h.dihedralBisectorPoint_eq]
  have hw_sq_lt : (labFaceDoubleArea a b) ^ 2 < a ^ 2 := by
    rw [sq_labFaceDoubleArea, labCos_def, labSin_sq]
    have h_a_sq : a ^ 2 ≤ 1 / 25 := by nlinarith [h.a_pos, h.a_le_one_fifth]
    nlinarith [h.three_fourths_b_le_a, h.b_pos, h.b_le_one_fourth]
  have hw_lt_a : labFaceDoubleArea a b < a := by
    simpa [Real.sqrt_sq h.labFaceDoubleArea_pos.le, Real.sqrt_sq h.a_nonneg] using
      Real.sqrt_lt_sqrt (sq_nonneg _) hw_sq_lt
  have haw_pos : 0 < a + labFaceDoubleArea a b := add_pos h.a_pos h.labFaceDoubleArea_pos
  have he_gt : b / 2 < (labParamStep (a, b)).1 := by
    rw [labParamStep_fst, lt_div_iff₀ haw_pos]; nlinarith [h.b_pos]
  intro heq
  have hc0 := congrArg (fun v : ℝ³ ↦ v 0) heq
  simp only [labVertexB_zero, midpoint_eq_smul_add, labOrigin_def, zero_add, PiLp.smul_apply,
    smul_eq_mul, invOf_eq_inv] at hc0
  nlinarith [labCos_pos]

/-- For `(a, b)` in `InLABParamRange`, the longest edge length of `h.modelTetrahedron` is
$\sqrt{1 + b^2}$ (attained by edge $PB$). -/
theorem InLABParamRange.maxEdgeLength_modelTetrahedron {a b : ℝ} (h : InLABParamRange a b) :
    h.modelTetrahedron.maxEdgeLength = Real.sqrt (1 + b ^ 2) := by
  refine le_antisymm ?_
    (by simpa [h.modelTetrahedron_points_one, h.modelTetrahedron_points_three] using
      h.modelTetrahedron.dist_points_le_maxEdgeLength 1 3)
  rw [Affine.Simplex.maxEdgeLength_def, Affine.Simplex.vertexMaxEdgeLength_le_iff]
  have h01 := h.one_le_sqrt_one_add_b_sq; have h02 := h.a_lt_sqrt_one_add_b_sq.le
  have h03 := h.b_lt_sqrt_one_add_b_sq.le; have h12 := h.sqrt_one_add_a_sq_lt_sqrt_one_add_b_sq.le
  have h23 := h.labBaseEdge_lt_sqrt_one_add_b_sq.le
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, dist_self, Real.sqrt_nonneg,
      h.modelTetrahedron_points_zero, h.modelTetrahedron_points_one,
      h.modelTetrahedron_points_two, h.modelTetrahedron_points_three]
  all_goals
    try rw [dist_comm labApex labOrigin]
    try rw [dist_comm (labVertexA a) labOrigin]
    try rw [dist_comm (labVertexB b) labOrigin]
    try rw [dist_comm (labVertexA a) labApex]
    try rw [dist_comm (labVertexB b) labApex]
    try rw [dist_comm (labVertexB b) (labVertexA a)]
    simp only [dist_labOrigin_labApex, dist_labOrigin_labVertexA, dist_labOrigin_labVertexB,
      dist_labApex_labVertexA, dist_labApex_labVertexB, dist_labVertexA_labVertexB,
      abs_of_pos h.a_pos, abs_of_pos h.b_pos]
    first | exact le_rfl | assumption

/-- For `(a, b)` in `InLABParamRange`, the Euclidean diameter of `h.modelTetrahedron.closedSimplex`
equals $\sqrt{1 + b^2}$. -/
theorem InLABParamRange.diam_modelTetrahedron {a b : ℝ} (h : InLABParamRange a b) :
    Metric.diam h.modelTetrahedron.closedSimplex = Real.sqrt (1 + b ^ 2) := by
  rw [Affine.Simplex.diam_closedSimplex_eq_maxEdgeLength, h.maxEdgeLength_modelTetrahedron]

private lemma inradius_lt_height_div_two (s : Affine.Simplex ℝ ℝ³ 3) (i : Fin 4) :
    s.inradius < s.height i / 2 := by
  have hi_pos : 0 < (s.height i)⁻¹ := inv_pos.mpr (s.height_pos i)
  have hlt := s.inv_height_lt_sum_inv_height i
  rw [Finset.filter_ne'] at hlt
  have hsum_split := Finset.add_sum_erase Finset.univ (fun j : Fin 4 ↦ (s.height j)⁻¹)
    (Finset.mem_univ i)
  have htwo_lt : 2 * (s.height i)⁻¹ < ∑ j : Fin 4, (s.height j)⁻¹ := by linarith
  have hsum_pos : 0 < ∑ j : Fin 4, (s.height j)⁻¹ := by linarith
  rw [s.inradius_eq_abs_inv_sum]
  simp_rw [Affine.Simplex.excenterWeightsUnnorm_empty_apply]
  rw [abs_of_pos (inv_pos.mpr hsum_pos)]
  exact (inv_strictAnti₀ (by positivity) htwo_lt).trans_eq
    (by rw [mul_inv, inv_inv, div_eq_mul_inv, mul_comm])

/-- For `(a, b)` in `InLABParamRange`, the inradius of `h.modelTetrahedron` is strictly less than
$b s / 2$. -/
theorem InLABParamRange.inradius_modelTetrahedron_lt {a b : ℝ} (h : InLABParamRange a b) :
    h.modelTetrahedron.inradius < b * labSin / 2 := by
  have hlt := inradius_lt_height_div_two h.modelTetrahedron 3
  rwa [h.modelTetrahedron_def, height_labModelTetrahedron_three h.a_pos h.b_pos] at hlt

/-- For `(a, b)` in `InLABParamRange`, the diameter-to-inradius ratio of `h.modelTetrahedron` is
at least $2 / (s b)$. -/
theorem InLABParamRange.diam_div_inradius_modelTetrahedron_ge {a b : ℝ} (h : InLABParamRange a b) :
    2 / (labSin * b) ≤
      Metric.diam h.modelTetrahedron.closedSimplex / h.modelTetrahedron.inradius := by
  have hr_pos := h.modelTetrahedron.inradius_pos
  calc
    2 / (labSin * b) = 1 / (b * labSin / 2) := by field_simp [h.b_ne_zero, labSin_pos.ne']
    _ ≤ 1 / h.modelTetrahedron.inradius :=
      one_div_le_one_div_of_le hr_pos h.inradius_modelTetrahedron_lt.le
    _ ≤ Metric.diam h.modelTetrahedron.closedSimplex / h.modelTetrahedron.inradius := by
      rw [h.diam_modelTetrahedron]
      exact div_le_div_of_nonneg_right h.one_le_sqrt_one_add_b_sq hr_pos.le

/-- For $a \ge 0$, the apex face angle $\angle O P A(a)$ equals $\arctan a$. -/
theorem angle_labOrigin_labApex_labVertexA {a : ℝ} (ha : 0 ≤ a) :
    ∠ labOrigin labApex (labVertexA a) = Real.arctan a := by
  have hne : labApex ≠ labOrigin := fun h ↦ by simpa using congrArg (fun v : ℝ³ ↦ v 2) h
  rw [angle_eq_arctan_of_angle_eq_pi_div_two
      (by rw [angle_comm]; exact angle_labApex_labOrigin_labVertexA a) hne,
    dist_comm (labVertexA a) labOrigin, dist_labOrigin_labVertexA, abs_of_nonneg ha,
    dist_comm labApex labOrigin, dist_labOrigin_labApex, div_one]

private lemma cos_angle_labOrigin_labVertexA_labVertexB {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.cos (∠ labOrigin (labVertexA a) (labVertexB b)) =
      (a - b * labCos) / labBaseEdge a b := by
  have hlaw := dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
    labOrigin (labVertexA a) (labVertexB b)
  rw [dist_labOrigin_labVertexB, abs_of_pos hb, dist_labOrigin_labVertexA, abs_of_pos ha,
    dist_comm (labVertexB b) (labVertexA a), dist_labVertexA_labVertexB] at hlaw
  rw [eq_div_iff (labBaseEdge_pos (a := a) hb).ne']
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero ha.ne') (by nlinarith [hlaw, sq_labBaseEdge a b])

/-- For $a, b > 0$, the base face angle $\angle O A(a) B(b)$ equals
$\arccos((a - b c) / L(a, b))$. -/
theorem angle_labOrigin_labVertexA_labVertexB {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∠ labOrigin (labVertexA a) (labVertexB b) =
      Real.arccos ((a - b * labCos) / labBaseEdge a b) := by
  rw [← cos_angle_labOrigin_labVertexA_labVertexB ha hb,
    Real.arccos_cos (angle_nonneg _ _ _) (angle_le_pi _ _ _)]

/-- For $a, b > 0$, the slanted face angle cosine $\cos \angle P A(a) B(b)$ equals
$(a / \sqrt{1 + a^2}) \cos \angle O A(a) B(b)$. -/
theorem cos_angle_labApex_labVertexA_labVertexB {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.cos (∠ labApex (labVertexA a) (labVertexB b)) =
      (a / Real.sqrt (1 + a ^ 2)) * Real.cos (∠ labOrigin (labVertexA a) (labVertexB b)) := by
  have hlaw := dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
    labApex (labVertexA a) (labVertexB b)
  rw [dist_labApex_labVertexB, dist_labApex_labVertexA,
    dist_comm (labVertexB b) (labVertexA a), dist_labVertexA_labVertexB] at hlaw
  have h1b : Real.sqrt (1 + b ^ 2) * Real.sqrt (1 + b ^ 2) = 1 + b ^ 2 :=
    Real.mul_self_sqrt (by positivity)
  have h1a : Real.sqrt (1 + a ^ 2) * Real.sqrt (1 + a ^ 2) = 1 + a ^ 2 :=
    Real.mul_self_sqrt (by positivity)
  have hLpos := labBaseEdge_pos (a := a) hb
  have hsqrt_pos : 0 < Real.sqrt (1 + a ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [cos_angle_labOrigin_labVertexA_labVertexB ha hb]
  have hmul : 2 * Real.sqrt (1 + a ^ 2) * labBaseEdge a b *
      Real.cos (∠ labApex (labVertexA a) (labVertexB b)) = 2 * a * (a - b * labCos) := by
    nlinarith [hlaw, h1b, h1a, sq_labBaseEdge a b]
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hsqrt_pos.ne') hLpos.ne')
  rw [hmul]; field_simp [hsqrt_pos.ne', hLpos.ne']

private lemma labMinDihedralBound_le_of_cos_le {s : Affine.Simplex ℝ ℝ³ 3} {i j : Fin 4}
    (hij : i ≠ j) (hcos : Real.cos (edgeDihedralAngle s i j) ≤ labCos) :
    labMinDihedralBound ≤ edgeDihedralAngle s i j := by
  rw [← Real.arccos_cos (edgeDihedralAngle_pos s hij).le (edgeDihedralAngle_lt_pi s hij).le]
  exact labMinDihedralBound_le_arccos hcos

/-- For `(a, b)` in `InLABParamRange`, every internal dihedral angle of `h.modelTetrahedron` is at
least `labMinDihedralBound` ($\gamma = \arccos(7 / 8)$). -/
theorem InLABParamRange.minDihedralAngle_modelTetrahedron_ge {a b : ℝ} (h : InLABParamRange a b) :
    labMinDihedralBound ≤ minDihedralAngle h.modelTetrahedron := by
  rw [le_minDihedralAngle_iff]
  have h12 := labMinDihedralBound_le_of_cos_le (s := h.modelTetrahedron) (i := 1) (j := 2)
    (by decide) (by rw [h.modelTetrahedron_def,
      cos_edgeDihedralAngle_labModelTetrahedron_one_two h.a_pos h.b_pos]
                    exact h.cos_dihedralPA_neg.le.trans labCos_pos.le)
  have h13 := labMinDihedralBound_le_of_cos_le (s := h.modelTetrahedron) (i := 1) (j := 3)
    (by decide) (by rw [h.modelTetrahedron_def,
      cos_edgeDihedralAngle_labModelTetrahedron_one_three h.a_pos h.b_pos]
                    exact h.cos_dihedralPB_lt_labCos.le)
  have h01 : labMinDihedralBound ≤ edgeDihedralAngle h.modelTetrahedron 0 1 := by
    rw [h.modelTetrahedron_def, edgeDihedralAngle_labModelTetrahedron_zero_one h.a_pos h.b_pos]
  have h02 : labMinDihedralBound ≤ edgeDihedralAngle h.modelTetrahedron 0 2 := by
    rw [h.modelTetrahedron_def, edgeDihedralAngle_labModelTetrahedron_zero_two h.a_pos h.b_pos]
    exact labMinDihedralBound_lt_pi_div_two.le
  have h03 : labMinDihedralBound ≤ edgeDihedralAngle h.modelTetrahedron 0 3 := by
    rw [h.modelTetrahedron_def, edgeDihedralAngle_labModelTetrahedron_zero_three h.a_pos h.b_pos]
    exact labMinDihedralBound_lt_pi_div_two.le
  have h23 := labMinDihedralBound_le_of_cos_le (s := h.modelTetrahedron) (i := 2) (j := 3)
    (by decide) (by rw [h.modelTetrahedron_def,
      cos_edgeDihedralAngle_labModelTetrahedron_two_three h.a_pos h.b_pos]
                    exact h.cos_dihedralAB_lt_labCos.le)
  intro k l hkl; fin_cases k <;> fin_cases l <;>
    first
    | exact (hkl rfl).elim
    | (rw [← edgeDihedralAngle_eq_dihedralAngle h.modelTetrahedron (i := 2) (j := 3) (by decide)];
       exact h23)
    | (rw [← edgeDihedralAngle_eq_dihedralAngle h.modelTetrahedron (i := 1) (j := 3) (by decide)];
       exact h13)
    | (rw [← edgeDihedralAngle_eq_dihedralAngle h.modelTetrahedron (i := 1) (j := 2) (by decide)];
       exact h12)
    | (rw [← edgeDihedralAngle_eq_dihedralAngle h.modelTetrahedron (i := 0) (j := 3) (by decide)];
       exact h03)
    | (rw [← edgeDihedralAngle_eq_dihedralAngle h.modelTetrahedron (i := 0) (j := 2) (by decide)];
       exact h02)
    | (rw [← edgeDihedralAngle_eq_dihedralAngle h.modelTetrahedron (i := 0) (j := 1) (by decide)];
       exact h01)

/-- For `(a, b)` in `InLABParamRange`, the maximum internal dihedral angle of `h.modelTetrahedron`
is bounded above by `labMaxAngleBound` ($G = \arccos(-1 / 4)$). -/
theorem InLABParamRange.maxDihedralAngle_modelTetrahedron_le {a b : ℝ} (h : InLABParamRange a b) :
    maxDihedralAngle h.modelTetrahedron ≤ labMaxAngleBound := by
  rw [← h.isUniqueLargestDihedralEdge.isLargestDihedralEdge.2,
    ← Real.arccos_cos (edgeDihedralAngle_pos h.modelTetrahedron (by decide)).le
      (edgeDihedralAngle_lt_pi h.modelTetrahedron (by decide)).le,
    h.modelTetrahedron_def, cos_edgeDihedralAngle_labModelTetrahedron_one_two h.a_pos h.b_pos]
  exact arccos_le_labMaxAngleBound h.neg_one_fourth_le_cos_dihedralPA

private lemma angle_le_labMaxAngleBound_of_sq_le {x y z : ℝ³} (hxy : x ≠ y) (hzy : z ≠ y)
    (hsq : dist x z ^ 2 ≤ dist x y ^ 2 + dist z y ^ 2) :
    ∠ x y z ≤ labMaxAngleBound := by
  have hlaw := dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle x y z
  have hprod_pos : 0 < 2 * dist x y * dist z y :=
    mul_pos (mul_pos zero_lt_two (dist_pos.mpr hxy)) (dist_pos.mpr hzy)
  have hcos_nonneg : 0 ≤ Real.cos (∠ x y z) :=
    nonneg_of_mul_nonneg_right (by nlinarith [hlaw, hsq]) hprod_pos
  rw [← Real.arccos_cos (angle_nonneg x y z) (angle_le_pi x y z)]
  exact arccos_le_labMaxAngleBound (by linarith)

/-- For `(a, b)` in `InLABParamRange`, every triangular face angle of `h.modelTetrahedron` is
bounded above by `labMaxAngleBound` ($G = \arccos(-1 / 4)$). -/
theorem InLABParamRange.maxFaceAngle_modelTetrahedron_le {a b : ℝ} (h : InLABParamRange a b) :
    maxFaceAngle h.modelTetrahedron ≤ labMaxAngleBound := by
  let s := h.modelTetrahedron
  have ha := h.a_pos; have hb := h.b_pos; have habc := mul_pos (mul_pos ha hb) labCos_pos
  have h1a : Real.sqrt (1 + a ^ 2) ^ 2 = 1 + a ^ 2 := Real.sq_sqrt (by positivity)
  have h1b : Real.sqrt (1 + b ^ 2) ^ 2 = 1 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hLsq := sq_labBaseEdge a b; have hbac := mul_pos hb h.b_sub_a_mul_labCos_pos
  have hac : ∀ (i₁ i₂ i₃ : Fin 4), i₁ ≠ i₂ → i₃ ≠ i₂ →
      dist (s.points i₁) (s.points i₃) ^ 2 ≤
        dist (s.points i₁) (s.points i₂) ^ 2 + dist (s.points i₃) (s.points i₂) ^ 2 →
      ∠ (s.points i₁) (s.points i₂) (s.points i₃) ≤ labMaxAngleBound :=
    fun _ _ _ h₁ h₃ hsq ↦
      angle_le_labMaxAngleBound_of_sq_le (s.independent.injective.ne h₁)
        (s.independent.injective.ne h₃) hsq
  have h023 : ∠ (s.points 0) (s.points 2) (s.points 3) ≤ labMaxAngleBound := by
    change ∠ labOrigin (labVertexA a) (labVertexB b) ≤ labMaxAngleBound
    rw [angle_labOrigin_labVertexA_labVertexB ha hb]
    exact arccos_le_labMaxAngleBound h.neg_one_fourth_le_cos_baseAngle
  have h123 : ∠ (s.points 1) (s.points 2) (s.points 3) ≤ labMaxAngleBound := by
    change ∠ labApex (labVertexA a) (labVertexB b) ≤ labMaxAngleBound
    rw [← Real.arccos_cos (angle_nonneg _ _ _) (angle_le_pi _ _ _),
      cos_angle_labApex_labVertexA_labVertexB ha hb,
      cos_angle_labOrigin_labVertexA_labVertexB ha hb]
    exact arccos_le_labMaxAngleBound h.neg_one_fourth_le_cos_facePAB
  have h012 := hac 0 1 2 (by decide) (by decide)
    (by simp [s, dist_comm (labVertexA a) labApex, abs_of_pos ha, h1a]; linarith)
  have h013 := hac 0 1 3 (by decide) (by decide)
    (by simp [s, dist_comm (labVertexB b) labApex, abs_of_pos hb, h1b]; linarith)
  have h213 := hac 2 1 3 (by decide) (by decide)
    (by simp [s, dist_comm (labVertexA a) labApex, dist_comm (labVertexB b) labApex, h1a, h1b, hLsq]
        linarith)
  have h102 := hac 1 0 2 (by decide) (by decide)
    (by simp [s, dist_comm labApex labOrigin, dist_comm (labVertexA a) labOrigin,
          abs_of_pos ha, h1a])
  have h103 := hac 1 0 3 (by decide) (by decide)
    (by simp [s, dist_comm labApex labOrigin, dist_comm (labVertexB b) labOrigin,
          abs_of_pos hb, h1b])
  have h203 := hac 2 0 3 (by decide) (by decide)
    (by simp [s, dist_comm (labVertexA a) labOrigin, dist_comm (labVertexB b) labOrigin,
          abs_of_pos ha, abs_of_pos hb, hLsq]; linarith)
  have h021 := hac 0 2 1 (by decide) (by decide) (by simp [s, abs_of_pos ha, h1a]; nlinarith)
  have h031 := hac 0 3 1 (by decide) (by decide) (by simp [s, abs_of_pos hb, h1b]; nlinarith)
  have h032 := hac 0 3 2 (by decide) (by decide)
    (by simp [s, abs_of_pos ha, abs_of_pos hb, hLsq]
        linarith [show 2 * b * (b - a * labCos) = b ^ 2 + b ^ 2 - 2 * a * b * labCos by ring])
  have h132 := hac 1 3 2 (by decide) (by decide)
    (by simp [s, h1a, h1b, hLsq]
        linarith [show 2 * b * (b - a * labCos) = b ^ 2 + b ^ 2 - 2 * a * b * labCos by ring])
  rw [maxFaceAngle_le_iff]
  intro i₁ i₂ i₃ h₁₂ h₁₃ h₂₃
  change ∠ (s.points i₁) (s.points i₂) (s.points i₃) ≤ labMaxAngleBound
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases i₃ <;>
    first | exact (h₁₂ rfl).elim | exact (h₁₃ rfl).elim | exact (h₂₃ rfl).elim |
      assumption | rwa [angle_comm]

/-- For `(a, b)` in `InLABParamRange`, the maximum-angle functional $\Gamma(T(a, b))$ is bounded
above by `labMaxAngleBound` ($G = \arccos(-1 / 4)$). -/
theorem InLABParamRange.maxAngle_modelTetrahedron_le {a b : ℝ} (h : InLABParamRange a b) :
    maxAngle h.modelTetrahedron ≤ labMaxAngleBound := by
  rw [maxAngle_le_iff]
  exact ⟨h.maxFaceAngle_modelTetrahedron_le, h.maxDihedralAngle_modelTetrahedron_le⟩

/-! ### 4. Actual embedded nested branch $T_n$, sibling tetrahedra $S_n$, and seed properties -/

private lemma range_fin4 {α : Type*} (f : Fin 4 → α) :
    Set.range f = {f 0, f 1, f 2, f 3} := by
  ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, by rintro (rfl | rfl | rfl | rfl) <;> exact ⟨_, rfl⟩⟩
  fin_cases i <;> simp [← hi]

private lemma map_toAffineIsometry (s : Affine.Simplex ℝ ℝ³ 3) (e : ℝ³ ≃ᵃⁱ[ℝ] ℝ³) :
    s.map e.toAffineMap e.injective =
      s.map e.toAffineIsometry.toAffineMap e.toAffineIsometry.injective := rfl

/-- Lateral vertex sequence $A_n \in \mathbb{R}^3$ of the embedded LAB branch $T_n$. -/
noncomputable def labBranchPointA (n : ℕ) : ℝ³ := labRaySwapIter n (labVertexA (labASeq n))
theorem labBranchPointA_def (n : ℕ) :
    labBranchPointA n = labRaySwapIter n (labVertexA (labASeq n)) := rfl

/-- Lateral vertex sequence $B_n \in \mathbb{R}^3$ of the embedded LAB branch $T_n$. -/
noncomputable def labBranchPointB (n : ℕ) : ℝ³ := labRaySwapIter n (labVertexB (labBSeq n))
theorem labBranchPointB_def (n : ℕ) :
    labBranchPointB n = labRaySwapIter n (labVertexB (labBSeq n)) := rfl

/-- Depth-$n$ nested LAB branch tetrahedron $T_n = \mathrm{conv}\{O, P, A_n, B_n\}$ in
$\mathbb{R}^3$. -/
noncomputable def labBranchTetrahedron (n : ℕ) : Affine.Simplex ℝ ℝ³ 3 :=
  (inLABParamRange_seq n).modelTetrahedron.map (labRaySwapIter n).toAffineMap
    (labRaySwapIter n).injective

theorem labBranchTetrahedron_def (n : ℕ) :
    labBranchTetrahedron n =
      (inLABParamRange_seq n).modelTetrahedron.map (labRaySwapIter n).toAffineMap
        (labRaySwapIter n).injective := rfl

/-- The fixed initial seed tetrahedron $T_0 = \mathrm{conv}\{O, P, A_0, B_0\}$. -/
noncomputable def labSeedTetrahedron : Affine.Simplex ℝ ℝ³ 3 := labBranchTetrahedron 0
theorem labSeedTetrahedron_def : labSeedTetrahedron = labBranchTetrahedron 0 := rfl

@[simp, grind =] theorem labBranchPointA_zero : labBranchPointA 0 = labSeedPointA0 := by
  rw [labBranchPointA_def, labRaySwapIter_zero, AffineIsometryEquiv.coe_refl, id_eq, labASeq_zero,
    labSeedPointA0_eq_labVertexA]
@[simp, grind =] theorem labBranchPointB_zero : labBranchPointB 0 = labSeedPointB0 := by
  rw [labBranchPointB_def, labRaySwapIter_zero, AffineIsometryEquiv.coe_refl, id_eq, labBSeq_zero,
    labSeedPointB0_eq_labVertexB]
@[simp, grind =] theorem labBranchPointA_two (n : ℕ) : (labBranchPointA n) 2 = 0 := by
  rw [labBranchPointA_def, labRaySwapIter_apply_two, labVertexA_two]
@[simp, grind =] theorem labBranchPointB_two (n : ℕ) : (labBranchPointB n) 2 = 0 := by
  rw [labBranchPointB_def, labRaySwapIter_apply_two, labVertexB_two]
@[simp, grind =] theorem labBranchTetrahedron_points_zero (n : ℕ) :
    (labBranchTetrahedron n).points 0 = labOrigin := labRaySwapIter_labOrigin n
@[simp, grind =] theorem labBranchTetrahedron_points_one (n : ℕ) :
    (labBranchTetrahedron n).points 1 = labApex := labRaySwapIter_labApex n
@[simp, grind =] theorem labBranchTetrahedron_points_two (n : ℕ) :
    (labBranchTetrahedron n).points 2 = labBranchPointA n := rfl
@[simp, grind =] theorem labBranchTetrahedron_points_three (n : ℕ) :
    (labBranchTetrahedron n).points 3 = labBranchPointB n := rfl

/-- Closed-simplex representation $T_n = \mathrm{conv}\{O, P, A_n, B_n\}$ for every $n$. -/
theorem labBranchTetrahedron_closedSimplex (n : ℕ) :
    (labBranchTetrahedron n).closedSimplex =
      convexHull ℝ {labOrigin, labApex, labBranchPointA n, labBranchPointB n} := by
  rw [Affine.Simplex.closedSimplex_def, range_fin4]; simp

@[simp, grind =] theorem labSeedTetrahedron_points_zero :
    labSeedTetrahedron.points 0 = labOrigin := by simp [labSeedTetrahedron_def]
@[simp, grind =] theorem labSeedTetrahedron_points_one :
    labSeedTetrahedron.points 1 = labApex := by simp [labSeedTetrahedron_def]
@[simp, grind =] theorem labSeedTetrahedron_points_two :
    labSeedTetrahedron.points 2 = labSeedPointA0 := by simp [labSeedTetrahedron_def]
@[simp, grind =] theorem labSeedTetrahedron_points_three :
    labSeedTetrahedron.points 3 = labSeedPointB0 := by simp [labSeedTetrahedron_def]

/-- Exact vertex tuple `![O, P, A_0, B_0]` of `labSeedTetrahedron`. -/
theorem labSeedTetrahedron_points :
    labSeedTetrahedron.points = ![labOrigin, labApex, labSeedPointA0, labSeedPointB0] := by
  ext i : 1; fin_cases i <;> simp

/-- Closed-simplex representation $T_0 = \mathrm{conv}\{O, P, A_0, B_0\}$ of
`labSeedTetrahedron`. -/
theorem labSeedTetrahedron_closedSimplex :
    labSeedTetrahedron.closedSimplex =
      convexHull ℝ {labOrigin, labApex, labSeedPointA0, labSeedPointB0} := by
  simpa [labSeedTetrahedron_def] using labBranchTetrahedron_closedSimplex 0

/-- Exact three-dimensional volume $\sqrt{15} / 1024$ of the initial seed tetrahedron $T_0$. -/
theorem volume_labSeedTetrahedron : labSeedTetrahedron.volume = Real.sqrt 15 / 1024 := by
  rw [labSeedTetrahedron_def, labBranchTetrahedron_def, map_toAffineIsometry,
    Affine.Simplex.volume_map, InLABParamRange.modelTetrahedron_def,
    volume_labModelTetrahedron (labASeq_pos 0) (labBSeq_pos 0), labASeq_zero, labBSeq_zero,
    labSeedA_def, labSeedB_def, labSin_def]; ring

/-- Vertex relabeling identity $B_{n + 1} = A_n$ along the embedded LAB branch. -/
theorem labBranchPointB_succ (n : ℕ) : labBranchPointB (n + 1) = labBranchPointA n := by
  rw [labBranchPointB_def, labBSeq_succ, labRaySwapIter_succ_apply, labRaySwapAffine_apply,
    labRaySwap_labVertexB, labBranchPointA_def]

/-- At step $n$, the internal dihedral bisector point of $T_n$ opposite $PA_n$ on edge $OB_n$
equals $A_{n + 1}$. -/
theorem dihedralBisectorPoint_labBranchTetrahedron (n : ℕ) :
    dihedralBisectorPoint (labBranchTetrahedron n) 0 3 = labBranchPointA (n + 1) := by
  have hstep : (labParamStep (labASeq n, labBSeq n)).1 = labASeq (n + 1) := by
    rw [labASeq_succ, labParamStep_fst]
  rw [labBranchTetrahedron_def, map_toAffineIsometry, dihedralBisectorPoint_map,
    AffineIsometryEquiv.coe_toAffineIsometry, (inLABParamRange_seq n).dihedralBisectorPoint_eq,
    hstep, ← labRaySwap_labVertexA, ← labRaySwapAffine_apply, ← labRaySwapIter_succ_apply,
    ← labBranchPointA_def]

/-- Every new vertex $A_{n + 1}$ lies in the open edge segment $(O, B_n)$. -/
theorem labBranchPointA_succ_mem_openSegment (n : ℕ) :
    labBranchPointA (n + 1) ∈ openSegment ℝ labOrigin (labBranchPointB n) := by
  rw [← dihedralBisectorPoint_labBranchTetrahedron n, ← labBranchTetrahedron_points_zero n,
    ← labBranchTetrahedron_points_three n]
  exact dihedralBisectorPoint_mem_openSegment (labBranchTetrahedron n) 0 3

private lemma labBranchPoint_mem_seed_segments_pair (n : ℕ) :
    (labBranchPointA n ∈ segment ℝ labOrigin labSeedPointA0 ∪
        segment ℝ labOrigin labSeedPointB0) ∧
      (labBranchPointB n ∈ segment ℝ labOrigin labSeedPointA0 ∪
        segment ℝ labOrigin labSeedPointB0) := by
  induction n with
  | zero =>
    exact ⟨Or.inl (by rw [labBranchPointA_zero]; exact right_mem_segment ℝ _ _),
      Or.inr (by rw [labBranchPointB_zero]; exact right_mem_segment ℝ _ _)⟩
  | succ n ih =>
    refine ⟨?_, by rw [labBranchPointB_succ]; exact ih.1⟩
    have hseg := openSegment_subset_segment ℝ _ _ (labBranchPointA_succ_mem_openSegment n)
    rcases ih.2 with hB | hB
    · exact Or.inl ((convex_segment labOrigin labSeedPointA0).segment_subset
        (left_mem_segment ℝ _ _) hB hseg)
    · exact Or.inr ((convex_segment labOrigin labSeedPointB0).segment_subset
        (left_mem_segment ℝ _ _) hB hseg)

/-- Every branch vertex $A_n$ lies on the union of the two initial boundary segments $[O, A_0]$
and $[O, B_0]$. -/
theorem labBranchPointA_mem_seed_segments (n : ℕ) :
    labBranchPointA n ∈
      segment ℝ labOrigin labSeedPointA0 ∪ segment ℝ labOrigin labSeedPointB0 :=
  (labBranchPoint_mem_seed_segments_pair n).1

/-- Every branch vertex $B_n$ lies on the union of the two initial boundary segments $[O, A_0]$
and $[O, B_0]$. -/
theorem labBranchPointB_mem_seed_segments (n : ℕ) :
    labBranchPointB n ∈
      segment ℝ labOrigin labSeedPointA0 ∪ segment ℝ labOrigin labSeedPointB0 :=
  (labBranchPoint_mem_seed_segments_pair n).2

/-- Affine independence of the four vertices $(P, A_n, B_n, A_{n + 1})$ of the unrefined sibling
tetrahedron $S_n$. -/
theorem affineIndependent_labSiblingVertices (n : ℕ) :
    AffineIndependent ℝ
      ![labApex, labBranchPointA n, labBranchPointB n, labBranchPointA (n + 1)] := by
  have hopen : labBranchPointA (n + 1) ∈
      openSegment ℝ ((labBranchTetrahedron n).points 3) ((labBranchTetrahedron n).points 0) := by
    rw [labBranchTetrahedron_points_three, labBranchTetrahedron_points_zero, openSegment_symm]
    exact labBranchPointA_succ_mem_openSegment n
  have hupd := affineIndependent_update_of_mem_openSegment (labBranchTetrahedron n)
    (k := 3) (l := 0) (by decide) hopen
  let f : Fin 4 → Fin 4 := ![1, 2, 3, 0]
  let cyc : Fin 4 ↪ Fin 4 :=
    ⟨f, fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [f]⟩
  have hcomp := hupd.comp_embedding cyc
  have heq : Function.update (labBranchTetrahedron n).points 0 (labBranchPointA (n + 1)) ∘ cyc =
      ![labApex, labBranchPointA n, labBranchPointB n, labBranchPointA (n + 1)] := by
    ext i : 1
    change Function.update (labBranchTetrahedron n).points 0 (labBranchPointA (n + 1)) (f i) = _
    fin_cases i <;> simp [f]
  rwa [heq] at hcomp

/-- Unrefined sibling tetrahedron $S_n = \mathrm{conv}\{P, A_n, B_n, A_{n + 1}\}$ split off at step
$n$ of the adaptive LAB process. -/
noncomputable def labSiblingTetrahedron (n : ℕ) : Affine.Simplex ℝ ℝ³ 3 :=
  ⟨![labApex, labBranchPointA n, labBranchPointB n, labBranchPointA (n + 1)],
    affineIndependent_labSiblingVertices n⟩

theorem labSiblingTetrahedron_def (n : ℕ) :
    labSiblingTetrahedron n =
      ⟨![labApex, labBranchPointA n, labBranchPointB n, labBranchPointA (n + 1)],
        affineIndependent_labSiblingVertices n⟩ := rfl
@[simp, grind =] theorem labSiblingTetrahedron_points_zero (n : ℕ) :
    (labSiblingTetrahedron n).points 0 = labApex := rfl
@[simp, grind =] theorem labSiblingTetrahedron_points_one (n : ℕ) :
    (labSiblingTetrahedron n).points 1 = labBranchPointA n := rfl
@[simp, grind =] theorem labSiblingTetrahedron_points_two (n : ℕ) :
    (labSiblingTetrahedron n).points 2 = labBranchPointB n := rfl
@[simp, grind =] theorem labSiblingTetrahedron_points_three (n : ℕ) :
    (labSiblingTetrahedron n).points 3 = labBranchPointA (n + 1) := rfl

/-- Closed-simplex representation $S_n = \mathrm{conv}\{P, A_n, B_n, A_{n + 1}\}$ for every $n$. -/
theorem labSiblingTetrahedron_closedSimplex (n : ℕ) :
    (labSiblingTetrahedron n).closedSimplex =
      convexHull ℝ {labApex, labBranchPointA n, labBranchPointB n, labBranchPointA (n + 1)} := by
  rw [Affine.Simplex.closedSimplex_def, range_fin4]; simp

/-- At every depth $n$, edge $PA_n$ (indices `1, 2`) carries the strictly unique largest internal
dihedral angle of $T_n$. -/
theorem isUniqueLargestDihedralEdge_labBranchTetrahedron (n : ℕ) :
    IsUniqueLargestDihedralEdge (labBranchTetrahedron n) 1 2 := by
  rw [labBranchTetrahedron_def, map_toAffineIsometry,
    isUniqueLargestDihedralEdge_map_iff]
  exact (inLABParamRange_seq n).isUniqueLargestDihedralEdge

/-- At every step $n$, $(T_{n + 1}, S_n)$ is a genuine tie-free largest-dihedral-angle bisection of
$T_n$. -/
theorem isTieFreeLABBisection_labBranchTetrahedron (n : ℕ) :
    IsTieFreeLABBisection (labBranchTetrahedron n)
      (labBranchTetrahedron (n + 1)) (labSiblingTetrahedron n) := by
  refine ⟨1, 2, 0, 3, by decide, isUniqueLargestDihedralEdge_labBranchTetrahedron n, ?_, ?_⟩
  · rw [← Finset.coe_inj, coe_vertexFinset, range_fin4]; ext x
    simp only [labBranchTetrahedron_points_zero, labBranchTetrahedron_points_one,
      labBranchTetrahedron_points_two, labBranchTetrahedron_points_three, labBranchPointB_succ,
      dihedralBisectorPoint_labBranchTetrahedron, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  · rw [← Finset.coe_inj, coe_vertexFinset, range_fin4]; ext x
    simp only [labSiblingTetrahedron_points_zero, labSiblingTetrahedron_points_one,
      labSiblingTetrahedron_points_two, labSiblingTetrahedron_points_three,
      labBranchTetrahedron_points_one, labBranchTetrahedron_points_two,
      labBranchTetrahedron_points_three, dihedralBisectorPoint_labBranchTetrahedron,
      Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

/-- Every child $T_{n + 1}$ is nested inside $T_n$. -/
theorem closedSimplex_labBranchTetrahedron_succ_subset (n : ℕ) :
    (labBranchTetrahedron (n + 1)).closedSimplex ⊆ (labBranchTetrahedron n).closedSimplex := by
  rw [← (isTieFreeLABBisection_labBranchTetrahedron n).isLABBisection.union_closedSimplex]
  exact Set.subset_union_left

/-- The sequence of closed tetrahedra $n \mapsto T_n$ is antitone under inclusion. -/
theorem antitone_labBranchTetrahedron_closedSimplex :
    Antitone (fun n ↦ (labBranchTetrahedron n).closedSimplex) :=
  antitone_nat_of_succ_le closedSimplex_labBranchTetrahedron_succ_subset

/-! ### 5. Degeneration rates, limiting segment, and uniform angle bounds on $T_n$ -/

/-- Exact evaluation $\angle O P A_n = \arctan a_n$ along the embedded LAB branch. -/
theorem angle_OPA_labBranchTetrahedron_eq (n : ℕ) :
    ∠ labOrigin labApex (labBranchPointA n) = Real.arctan (labASeq n) := by
  let f := (labRaySwapIter n).toAffineIsometry
  have hmap := f.angle_map labOrigin labApex (labVertexA (labASeq n))
  simp only [f, AffineIsometryEquiv.coe_toAffineIsometry, labRaySwapIter_labOrigin,
    labRaySwapIter_labApex] at hmap
  rw [labBranchPointA_def, hmap, angle_labOrigin_labApex_labVertexA (labASeq_pos n).le]

/-- Exponential face-angle decay $\angle O P A_n \le \frac{1}{5} \left(\frac{4}{5}\right)^n$ for
every $n$. -/
theorem angle_OPA_labBranchTetrahedron_le (n : ℕ) :
    ∠ labOrigin labApex (labBranchPointA n) ≤ (1 / 5 : ℝ) * (4 / 5 : ℝ) ^ n := by
  rw [angle_OPA_labBranchTetrahedron_eq]; exact arctan_labASeq_le n

/-- Exponential decay bound $\mathrm{minFaceAngle}(T_n) \le \frac{1}{5}\left(\frac{4}{5}\right)^n$
for every $n$. -/
theorem minFaceAngle_labBranchTetrahedron_le (n : ℕ) :
    minFaceAngle (labBranchTetrahedron n) ≤ (1 / 5 : ℝ) * (4 / 5 : ℝ) ^ n :=
  (minFaceAngle_le_angle (labBranchTetrahedron n) (i₁ := 0) (i₂ := 1) (i₃ := 2)
    (by decide) (by decide) (by decide)).trans (by simpa using angle_OPA_labBranchTetrahedron_le n)

/-- The minimum face angle of $T_n$ converges to $0$ as $n \to \infty$. -/
theorem tendsto_minFaceAngle_labBranchTetrahedron_zero :
    Filter.Tendsto (fun n ↦ minFaceAngle (labBranchTetrahedron n)) Filter.atTop (nhds 0) := by
  have hpow : Filter.Tendsto (fun n : ℕ ↦ (1 / 5 : ℝ) * (4 / 5 : ℝ) ^ n) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 4 / 5)
      (by norm_num : (4 / 5 : ℝ) < 1)).const_mul (1 / 5 : ℝ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
    (fun n ↦ (minFaceAngle_pos (labBranchTetrahedron n)).le) minFaceAngle_labBranchTetrahedron_le

/-- Exact diameter formula $h_{T_n} = \sqrt{1 + b_n^2}$ for every $n$. -/
theorem diam_labBranchTetrahedron_eq (n : ℕ) :
    Metric.diam (labBranchTetrahedron n).closedSimplex = Real.sqrt (1 + (labBSeq n) ^ 2) := by
  rw [Affine.Simplex.diam_closedSimplex_eq_maxEdgeLength, labBranchTetrahedron_def,
    Affine.Simplex.maxEdgeLength_map_isometry,
    (inLABParamRange_seq n).maxEdgeLength_modelTetrahedron]

/-- Uniform diameter lower bound $1 \le h_{T_n}$ for every $n$. -/
theorem one_le_diam_labBranchTetrahedron (n : ℕ) :
    1 ≤ Metric.diam (labBranchTetrahedron n).closedSimplex := by
  rw [diam_labBranchTetrahedron_eq]; exact (inLABParamRange_seq n).one_le_sqrt_one_add_b_sq

/-- The diameter $h_{T_n}$ converges to $1$ as $n \to \infty$. -/
theorem tendsto_diam_labBranchTetrahedron_one :
    Filter.Tendsto (fun n ↦ Metric.diam (labBranchTetrahedron n).closedSimplex)
      Filter.atTop (nhds 1) := by
  simp_rw [diam_labBranchTetrahedron_eq]; exact tendsto_sqrt_one_add_labBSeq_sq

/-- Exponential divergence $\frac{64}{\sqrt{15}} \left(\frac{5}{4}\right)^n \le h_{T_n} / r_{T_n}$
of the diameter-to-inradius ratio along $T_n$. -/
theorem diam_div_inradius_labBranchTetrahedron_ge (n : ℕ) :
    (64 / Real.sqrt 15) * (5 / 4 : ℝ) ^ n ≤
      Metric.diam (labBranchTetrahedron n).closedSimplex / (labBranchTetrahedron n).inradius := by
  have hinr : (labBranchTetrahedron n).inradius =
      (inLABParamRange_seq n).modelTetrahedron.inradius := by
    rw [labBranchTetrahedron_def, map_toAffineIsometry, Affine.Simplex.inradius_map]
  rw [diam_labBranchTetrahedron_eq, ← (inLABParamRange_seq n).diam_modelTetrahedron, hinr]
  exact (aspect_ratio_lower_bound n).trans
    (inLABParamRange_seq n).diam_div_inradius_modelTetrahedron_ge

/-- The nested branch intersection $\bigcap_{n \ge 0} T_n$ equals the unit vertical edge
$[O, P]$. -/
theorem iInter_labBranchTetrahedron_closedSimplex :
    (⋂ n : ℕ, (labBranchTetrahedron n).closedSimplex) = segment ℝ labOrigin labApex := by
  refine Set.Subset.antisymm ?_ (Set.subset_iInter fun n ↦ ?_)
  · intro x hx
    have hx_mem : ∀ n : ℕ, x ∈ (labBranchTetrahedron n).closedSimplex := Set.mem_iInter.mp hx
    have hnormA : ∀ n : ℕ, ‖labBranchPointA n‖ = labASeq n := fun n ↦ by
      rw [← dist_zero_left, ← labOrigin_def, ← labRaySwapIter_labOrigin n, labBranchPointA_def,
        (labRaySwapIter n).isometry.dist_eq, dist_labOrigin_labVertexA, abs_of_pos (labASeq_pos n)]
    have hnormB : ∀ n : ℕ, ‖labBranchPointB n‖ = labBSeq n := fun n ↦ by
      rw [← dist_zero_left, ← labOrigin_def, ← labRaySwapIter_labOrigin n, labBranchPointB_def,
        (labRaySwapIter n).isometry.dist_eq, dist_labOrigin_labVertexB, abs_of_pos (labBSeq_pos n)]
    have hstep : ∀ n : ℕ, 0 ≤ x 2 ∧ x 2 ≤ 1 ∧ ‖x - (x 2) • labApex‖ ≤ labBSeq n := fun n ↦ by
      obtain ⟨α, hα0, hα1, hαx⟩ := (labBranchTetrahedron n).mem_closedSimplex_iff.mp (hx_mem n)
      rw [Fin.sum_univ_four] at hα1 hαx
      simp only [labBranchTetrahedron_points_zero, labBranchTetrahedron_points_one,
        labBranchTetrahedron_points_two, labBranchTetrahedron_points_three, labOrigin_def,
        smul_zero, zero_add] at hαx
      have hx2 : x 2 = α 1 := by simpa using (congrArg (fun v : ℝ³ ↦ v 2) hαx).symm
      have hdiff : x - (x 2) • labApex = α 2 • labBranchPointA n + α 3 • labBranchPointB n := by
        rw [hx2, ← hαx]; abel
      have hn_le : ‖x - (x 2) • labApex‖ ≤ labBSeq n := by
        rw [hdiff]; refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (hα0 2), Real.norm_of_nonneg (hα0 3),
          hnormA n, hnormB n]
        nlinarith [hα0 0, hα0 1, hα0 2, hα0 3, (inLABParamRange_seq n).a_lt_b, labBSeq_pos n]
      exact ⟨hx2 ▸ hα0 1, hx2 ▸ by linarith [hα0 0, hα0 2, hα0 3], hn_le⟩
    have hn_zero : ‖x - (x 2) • labApex‖ ≤ 0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds tendsto_labBSeq_zero fun n ↦ (hstep n).2.2
    have hxeq : x = (x 2) • labApex :=
      sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hn_zero (norm_nonneg _)))
    rw [segment_eq_image, Set.mem_image]
    exact ⟨x 2, ⟨(hstep 0).1, (hstep 0).2.1⟩, by simp [labOrigin_def, ← hxeq]⟩
  · exact (labBranchTetrahedron n).convex_closedSimplex.segment_subset
      (labBranchTetrahedron_points_zero n ▸ (labBranchTetrahedron n).point_mem_closedSimplex 0)
      (labBranchTetrahedron_points_one n ▸ (labBranchTetrahedron n).point_mem_closedSimplex 1)

/-- Uniform lower bound $\gamma \le \mathrm{minDihedralAngle}(T_n)$ for every $n$. -/
theorem minDihedralAngle_labBranchTetrahedron_ge (n : ℕ) :
    labMinDihedralBound ≤ minDihedralAngle (labBranchTetrahedron n) := by
  rw [labBranchTetrahedron_def, map_toAffineIsometry, minDihedralAngle_map]
  exact (inLABParamRange_seq n).minDihedralAngle_modelTetrahedron_ge

/-- Uniform upper bound $\mathrm{maxDihedralAngle}(T_n) \le G$ for every $n$. -/
theorem maxDihedralAngle_labBranchTetrahedron_le (n : ℕ) :
    maxDihedralAngle (labBranchTetrahedron n) ≤ labMaxAngleBound := by
  rw [labBranchTetrahedron_def, map_toAffineIsometry, maxDihedralAngle_map]
  exact (inLABParamRange_seq n).maxDihedralAngle_modelTetrahedron_le

private lemma minDihedralAngle_le_edgeDihedralAngle (s : Affine.Simplex ℝ ℝ³ 3) {i j : Fin 4}
    (hij : i ≠ j) : minDihedralAngle s ≤ edgeDihedralAngle s i j := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact (hij rfl).elim
    | (rw [edgeDihedralAngle_eq_dihedralAngle s (k := 2) (l := 3) (by decide)];
       exact minDihedralAngle_le_dihedralAngle s (by decide))
    | (rw [edgeDihedralAngle_eq_dihedralAngle s (k := 1) (l := 3) (by decide)];
       exact minDihedralAngle_le_dihedralAngle s (by decide))
    | (rw [edgeDihedralAngle_eq_dihedralAngle s (k := 1) (l := 2) (by decide)];
       exact minDihedralAngle_le_dihedralAngle s (by decide))
    | (rw [edgeDihedralAngle_eq_dihedralAngle s (k := 0) (l := 3) (by decide)];
       exact minDihedralAngle_le_dihedralAngle s (by decide))
    | (rw [edgeDihedralAngle_eq_dihedralAngle s (k := 0) (l := 2) (by decide)];
       exact minDihedralAngle_le_dihedralAngle s (by decide))
    | (rw [edgeDihedralAngle_eq_dihedralAngle s (k := 0) (l := 1) (by decide)];
       exact minDihedralAngle_le_dihedralAngle s (by decide))

/-- Every internal edge dihedral angle of $T_n$ lies in $[\gamma, G]$. -/
theorem edgeDihedralAngle_labBranchTetrahedron_bounds (n : ℕ) {i j : Fin 4} (hij : i ≠ j) :
    labMinDihedralBound ≤ edgeDihedralAngle (labBranchTetrahedron n) i j ∧
      edgeDihedralAngle (labBranchTetrahedron n) i j ≤ labMaxAngleBound :=
  ⟨(minDihedralAngle_labBranchTetrahedron_ge n).trans
      (minDihedralAngle_le_edgeDihedralAngle _ hij),
    (edgeDihedralAngle_le_maxDihedralAngle (labBranchTetrahedron n) hij).trans
      (maxDihedralAngle_labBranchTetrahedron_le n)⟩

/-- Uniform upper bound $\mathrm{maxFaceAngle}(T_n) \le G$ for every $n$. -/
theorem maxFaceAngle_labBranchTetrahedron_le (n : ℕ) :
    maxFaceAngle (labBranchTetrahedron n) ≤ labMaxAngleBound := by
  rw [labBranchTetrahedron_def, map_toAffineIsometry, maxFaceAngle_map]
  exact (inLABParamRange_seq n).maxFaceAngle_modelTetrahedron_le

/-- Uniform maximum-angle condition $\Gamma(T_n) \le G$ for every $n$. -/
theorem maxAngle_labBranchTetrahedron_le (n : ℕ) :
    maxAngle (labBranchTetrahedron n) ≤ labMaxAngleBound := by
  rw [labBranchTetrahedron_def, map_toAffineIsometry, maxAngle_map]
  exact (inLABParamRange_seq n).maxAngle_modelTetrahedron_le

/-- Combined degeneration, limit, and angle-bound theorem for the nested LAB branch $T_n$
generated from the fixed seed $T_0$. -/
theorem labBranchTetrahedron_geometric_conclusions :
    (∀ n : ℕ, ∠ labOrigin labApex (labBranchPointA n) ≤ (1 / 5 : ℝ) * (4 / 5 : ℝ) ^ n) ∧
      (∀ n : ℕ,
        (64 / Real.sqrt 15) * (5 / 4 : ℝ) ^ n ≤
          Metric.diam (labBranchTetrahedron n).closedSimplex /
            (labBranchTetrahedron n).inradius) ∧
      Filter.Tendsto (fun n ↦ Metric.diam (labBranchTetrahedron n).closedSimplex)
        Filter.atTop (nhds 1) ∧
      (⋂ n : ℕ, (labBranchTetrahedron n).closedSimplex) = segment ℝ labOrigin labApex ∧
      (∀ n : ℕ, ∀ {i j : Fin 4}, i ≠ j →
        labMinDihedralBound ≤ edgeDihedralAngle (labBranchTetrahedron n) i j ∧
          edgeDihedralAngle (labBranchTetrahedron n) i j ≤ labMaxAngleBound) ∧
      (∀ n : ℕ, maxAngle (labBranchTetrahedron n) ≤ labMaxAngleBound) ∧
      labMaxAngleBound < Real.pi :=
  ⟨angle_OPA_labBranchTetrahedron_le,
    diam_div_inradius_labBranchTetrahedron_ge,
    tendsto_diam_labBranchTetrahedron_one,
    iInter_labBranchTetrahedron_closedSimplex,
    fun n _ _ hij ↦ edgeDihedralAngle_labBranchTetrahedron_bounds n hij,
    maxAngle_labBranchTetrahedron_le,
    labMaxAngleBound_lt_pi⟩

end Papers.arxiv_2609_18788
