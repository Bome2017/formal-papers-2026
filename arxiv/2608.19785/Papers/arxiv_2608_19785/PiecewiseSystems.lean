module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Murari, Erik Jansson, Chris Budd OBE,
   and Carola-Bibiane Schönlieb, "Learning piecewise-smooth dynamical systems", arXiv:2608.19785,
   https://arxiv.org/abs/2608.19785. Original paper copyright (c) 2026 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Filippov
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Piecewise-Smooth Dynamical Systems, Affine Hyperplanes, and Filippov Regularization

Formalizes Section 2, the hyperplane error and tangent-projection definitions of Sections 3 and 5,
and the event projection of Appendix D of Davide Murari, Erik Jansson, Chris Budd OBE, and
Carola-Bibiane Schönlieb, *Learning piecewise-smooth dynamical systems* (`arXiv:2608.19785`, dated
`2026-08-20`).

## Main declarations

- **Affine hyperplanes, projections, and error metrics**:
  `Papers.arxiv_2608_19785.AffineHyperplane`,
  `Papers.arxiv_2608_19785.AffineHyperplane.eval`,
  `Papers.arxiv_2608_19785.AffineHyperplane.evalVec`,
  `Papers.arxiv_2608_19785.AffineHyperplane.normalize`,
  `Papers.arxiv_2608_19785.AffineHyperplane.orientTo`,
  `Papers.arxiv_2608_19785.hyperplaneAngleError`,
  `Papers.arxiv_2608_19785.hyperplaneOffsetError`,
  `Papers.arxiv_2608_19785.projectToHyperplane`,
  `Papers.arxiv_2608_19785.tangentProjMatrix`,
  `Papers.arxiv_2608_19785.tangentProj`,
  `Papers.arxiv_2608_19785.volume_surface_eq_zero`,
  `Papers.arxiv_2608_19785.volume_surfaceVec_eq_zero`.
- **Polyhedral partitions and piecewise-`C^1` systems**:
  `Papers.arxiv_2608_19785.PolyhedralCell`,
  `Papers.arxiv_2608_19785.PolyhedralCell.region`,
  `Papers.arxiv_2608_19785.PolyhedralPartition`,
  `Papers.arxiv_2608_19785.IsPartitionCover`,
  `Papers.arxiv_2608_19785.PolyhedralPartition.ofArrangement`,
  `Papers.arxiv_2608_19785.IsPiecewiseC1System`,
  `Papers.arxiv_2608_19785.piecewisePartitionField`.
- **Single-hyperplane Filippov systems**:
  `Papers.arxiv_2608_19785.HyperplaneSwitching`,
  `Papers.arxiv_2608_19785.normalCLM`,
  `Papers.arxiv_2608_19785.normalVelPlus`,
  `Papers.arxiv_2608_19785.normalVelMinus`,
  `Papers.arxiv_2608_19785.IsCrossingAt`,
  `Papers.arxiv_2608_19785.IsAttractingAt`,
  `Papers.arxiv_2608_19785.IsEscapingAt`,
  `Papers.arxiv_2608_19785.slidingAlpha`,
  `Papers.arxiv_2608_19785.slidingField`,
  `Papers.arxiv_2608_19785.singleHyperplaneField`.
- **Low-dimensional Euclidean vector constructors**:
  `Papers.arxiv_2608_19785.vec2`, `Papers.arxiv_2608_19785.vec3`.

## Source correspondence

From `arXiv:2608.19785` (`arXiv:2608.19785`, dated `2026-08-20`):
- `\label{eq:partitioning}`, `\label{eq:main-system_na}` (`mainArxiv.tex:204-227`):
  `PolyhedralCell`, `PolyhedralPartition`, `IsPartitionCover`, `PolyhedralPartition.ofArrangement`,
  `IsPiecewiseC1System`, `volume_surface_eq_zero`, `volume_surfaceVec_eq_zero`.
- `\label{eq:main-system}` (`mainArxiv.tex:229-275`): `AffineHyperplane`, `HyperplaneSwitching`,
  `normalCLM`, `normalVelPlus`, `normalVelMinus`, `IsCrossingAt`, `IsAttractingAt`,
  `IsEscapingAt`, `slidingAlpha`, `slidingField`, `singleHyperplaneField`.
- Section 3.3 tangent projection (`mainArxiv.tex:460-462`): `tangentProjMatrix`, `tangentProj`.
- Section 5.1 hyperplane errors (`mainArxiv.tex:1079-1096`): `hyperplaneAngleError`,
  `hyperplaneOffsetError`.
- `\label{app:filippovSolver}` (`appendix.tex:219`): `projectToHyperplane`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_19785

open Filter MeasureTheory Set
open scoped InnerProductSpace

/-! ### 1. Affine Hyperplanes, Projections, and Error Metrics -/

section AffineHyperplanes

/-- An affine hyperplane `{x | ⟪normal, x⟫ + offset = 0}` in `ℝ^d`. Nondegeneracy (`normal ≠ 0`)
and unit normalization (`‖normal‖ = 1`) are kept as separate hypotheses. -/
@[ext]
structure AffineHyperplane (d : ℕ) where
  /-- Normal vector `a ∈ ℝ^d`. -/
  normal : EuclideanSpace ℝ (Fin d)
  /-- Scalar offset `b ∈ ℝ`. -/
  offset : ℝ

namespace AffineHyperplane

variable {d : ℕ}

/-- Scalar switching function `s(x) = ⟪a, x⟫ + b` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def eval (H : AffineHyperplane d) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪H.normal, x⟫_ℝ + H.offset

lemma eval_def (H : AffineHyperplane d) (x : EuclideanSpace ℝ (Fin d)) :
    H.eval x = ⟪H.normal, x⟫_ℝ + H.offset := rfl

/-- Scalar switching function `s(x) = a ⬝ᵥ x + b` on coordinate vectors `Fin d → ℝ`. -/
def evalVec (H : AffineHyperplane d) (x : Fin d → ℝ) : ℝ :=
  H.normal.ofLp ⬝ᵥ x + H.offset

lemma evalVec_def (H : AffineHyperplane d) (x : Fin d → ℝ) :
    H.evalVec x = H.normal.ofLp ⬝ᵥ x + H.offset := rfl

@[simp, grind =]
lemma eval_toLp (H : AffineHyperplane d) (x : Fin d → ℝ) :
    H.eval (WithLp.toLp 2 x) = H.evalVec x := by
  simp [eval_def, evalVec_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

@[simp, grind =]
lemma evalVec_ofLp (H : AffineHyperplane d) (x : EuclideanSpace ℝ (Fin d)) :
    H.evalVec x.ofLp = H.eval x := by
  simpa using (eval_toLp H x.ofLp).symm

/-- Switching hyperplane surface `{x | H.eval x = 0}` in `EuclideanSpace ℝ (Fin d)`. -/
def surface (H : AffineHyperplane d) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | H.eval x = 0}

@[simp, grind =]
lemma mem_surface_iff {H : AffineHyperplane d} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ H.surface ↔ H.eval x = 0 := Iff.rfl

/-- Switching hyperplane surface `{x | H.evalVec x = 0}` in `Fin d → ℝ`. -/
def surfaceVec (H : AffineHyperplane d) : Set (Fin d → ℝ) :=
  {x | H.evalVec x = 0}

@[simp, grind =]
lemma mem_surfaceVec_iff {H : AffineHyperplane d} {x : Fin d → ℝ} :
    x ∈ H.surfaceVec ↔ H.evalVec x = 0 := Iff.rfl

/-- Positive half-space `{x | 0 < H.eval x}`. -/
def posHalfSpace (H : AffineHyperplane d) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | 0 < H.eval x}

@[simp, grind =]
lemma mem_posHalfSpace_iff {H : AffineHyperplane d} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ H.posHalfSpace ↔ 0 < H.eval x := Iff.rfl

/-- Negative half-space `{x | H.eval x < 0}`. -/
def negHalfSpace (H : AffineHyperplane d) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | H.eval x < 0}

@[simp, grind =]
lemma mem_negHalfSpace_iff {H : AffineHyperplane d} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ H.negHalfSpace ↔ H.eval x < 0 := Iff.rfl

/-- Scaling `(a, b)` by `c : ℝ`. -/
def smul (c : ℝ) (H : AffineHyperplane d) : AffineHyperplane d :=
  ⟨c • H.normal, c * H.offset⟩

@[simp, grind =]
lemma smul_normal (c : ℝ) (H : AffineHyperplane d) : (H.smul c).normal = c • H.normal := rfl

@[simp, grind =]
lemma smul_offset (c : ℝ) (H : AffineHyperplane d) : (H.smul c).offset = c * H.offset := rfl

@[simp, grind =]
lemma eval_smul (c : ℝ) (H : AffineHyperplane d) (x : EuclideanSpace ℝ (Fin d)) :
    (H.smul c).eval x = c * H.eval x := by
  simp only [eval_def, smul_normal, smul_offset, real_inner_smul_left]
  ring

/-- Negating `(a, b)` to `(-a, -b)`. -/
def neg (H : AffineHyperplane d) : AffineHyperplane d :=
  ⟨-H.normal, -H.offset⟩

@[simp, grind =]
lemma neg_normal (H : AffineHyperplane d) : H.neg.normal = -H.normal := rfl

@[simp, grind =]
lemma neg_offset (H : AffineHyperplane d) : H.neg.offset = -H.offset := rfl

@[simp, grind =]
lemma eval_neg (H : AffineHyperplane d) (x : EuclideanSpace ℝ (Fin d)) :
    H.neg.eval x = -H.eval x := by
  simp only [eval_def, neg_normal, neg_offset, inner_neg_left]
  ring

lemma neg_eq_smul (H : AffineHyperplane d) : H.neg = H.smul (-1) := by
  ext i <;> simp

/-- Unit-norm rescaling `(‖a‖⁻¹ • a, ‖a‖⁻¹ * b)`. When `H.normal ≠ 0`, `‖H.normalize.normal‖ = 1`
and `H.normalize.surface = H.surface`. -/
noncomputable def normalize (H : AffineHyperplane d) : AffineHyperplane d :=
  H.smul (‖H.normal‖⁻¹)

lemma normalize_def (H : AffineHyperplane d) :
    H.normalize = H.smul (‖H.normal‖⁻¹) := rfl

/-- Normalization yields a unit normal whenever `H.normal ≠ 0`. -/
theorem norm_normalize_normal {H : AffineHyperplane d} (hH : H.normal ≠ 0) :
    ‖H.normalize.normal‖ = 1 := by
  rw [normalize_def, smul_normal, norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hH)

/-- Normalization preserves the switching hyperplane surface whenever `H.normal ≠ 0`. -/
theorem surface_normalize {H : AffineHyperplane d} (hH : H.normal ≠ 0) :
    H.normalize.surface = H.surface := by
  ext x
  simp only [mem_surface_iff, normalize_def, eval_smul, mul_eq_zero, inv_eq_zero,
    norm_eq_zero, hH, false_or]

/-- Normalization is invariant under scaling by any `c > 0`. -/
theorem normalize_smul_pos {H : AffineHyperplane d} {c : ℝ} (hc : 0 < c) :
    (H.smul c).normalize = H.normalize := by
  ext i
  · simp only [normalize_def, smul_normal, PiLp.smul_apply, smul_eq_mul, norm_smul,
      Real.norm_of_nonneg hc.le, mul_inv_rev]
    field_simp [hc.ne']
  · simp only [normalize_def, smul_offset, smul_normal, norm_smul,
      Real.norm_of_nonneg hc.le, mul_inv_rev]
    field_simp [hc.ne']

/-- Normalization negates under scaling by `c < 0`. -/
theorem normalize_smul_neg {H : AffineHyperplane d} {c : ℝ} (hc : c < 0) :
    (H.smul c).normalize = H.normalize.neg := by
  have hc_abs : ‖c‖ = -c := Real.norm_of_nonpos hc.le
  ext i
  · simp only [normalize_def, smul_normal, neg_normal, PiLp.neg_apply, PiLp.smul_apply,
      smul_eq_mul, norm_smul, hc_abs, mul_inv_rev]
    have hmul : (-c)⁻¹ * c = -1 := by field_simp [hc.ne]
    calc (‖H.normal‖⁻¹ * (-c)⁻¹) * (c * H.normal.ofLp i)
        = ‖H.normal‖⁻¹ * (((-c)⁻¹ * c) * H.normal.ofLp i) := by ring
      _ = ‖H.normal‖⁻¹ * (-1 * H.normal.ofLp i) := by rw [hmul]
      _ = -(‖H.normal‖⁻¹ * H.normal.ofLp i) := by ring
  · simp only [normalize_def, smul_offset, smul_normal, neg_offset, norm_smul, hc_abs,
      mul_inv_rev]
    have hmul : (-c)⁻¹ * c = -1 := by field_simp [hc.ne]
    calc (‖H.normal‖⁻¹ * (-c)⁻¹) * (c * H.offset)
        = ‖H.normal‖⁻¹ * (((-c)⁻¹ * c) * H.offset) := by ring
      _ = ‖H.normal‖⁻¹ * (-1 * H.offset) := by rw [hmul]
      _ = -(‖H.normal‖⁻¹ * H.offset) := by ring

/-- Normalization commutes with negation. -/
theorem normalize_neg (H : AffineHyperplane d) : H.neg.normalize = H.normalize.neg := by
  rw [neg_eq_smul]
  exact normalize_smul_neg (by norm_num)

/-- Orient `H` so that `0 ≤ ⟪orient.normal, Hstar.normal⟫`. -/
noncomputable def orientTo (H Hstar : AffineHyperplane d) : AffineHyperplane d :=
  if 0 ≤ ⟪H.normal, Hstar.normal⟫_ℝ then H else H.neg

lemma orientTo_def (H Hstar : AffineHyperplane d) :
    H.orientTo Hstar = if 0 ≤ ⟪H.normal, Hstar.normal⟫_ℝ then H else H.neg := rfl

lemma inner_orientTo_normal (H Hstar : AffineHyperplane d) :
    ⟪(H.orientTo Hstar).normal, Hstar.normal⟫_ℝ = |⟪H.normal, Hstar.normal⟫_ℝ| := by
  rw [orientTo_def]
  split_ifs with h
  · exact (abs_of_nonneg h).symm
  · simp only [neg_normal, inner_neg_left]
    exact (abs_of_neg (lt_of_not_ge h)).symm

end AffineHyperplane

/-- Angle error in degrees `(180 / π) * arccos ⟪aHat, aHatStar⟫` between two hyperplanes after
unit normalization and alignment so `0 ≤ ⟪aHat, aHatStar⟫` (Section 5.1). -/
noncomputable def hyperplaneAngleError {d : ℕ} (H Hstar : AffineHyperplane d) : ℝ :=
  (180 / Real.pi) *
    Real.arccos ⟪(H.normalize.orientTo Hstar.normalize).normal, Hstar.normalize.normal⟫_ℝ

lemma hyperplaneAngleError_eq_abs {d : ℕ} (H Hstar : AffineHyperplane d) :
    hyperplaneAngleError H Hstar =
      (180 / Real.pi) * Real.arccos |⟪H.normalize.normal, Hstar.normalize.normal⟫_ℝ| := by
  rw [hyperplaneAngleError, AffineHyperplane.inner_orientTo_normal]

/-- The hyperplane angle error is always nonnegative. -/
theorem hyperplaneAngleError_nonneg {d : ℕ} (H Hstar : AffineHyperplane d) :
    0 ≤ hyperplaneAngleError H Hstar := by
  rw [hyperplaneAngleError_eq_abs]
  exact mul_nonneg (by positivity) (Real.arccos_nonneg _)

/-- Any hyperplane with nonzero normal has zero angle error relative to itself. -/
theorem hyperplaneAngleError_self {d : ℕ} {H : AffineHyperplane d} (hH : H.normal ≠ 0) :
    hyperplaneAngleError H H = 0 := by
  rw [hyperplaneAngleError_eq_abs, real_inner_self_eq_norm_sq, H.norm_normalize_normal hH]
  simp

/-- The hyperplane angle error is invariant under any nonzero scaling `c ≠ 0` of `H`. -/
theorem hyperplaneAngleError_smul_left {d : ℕ} (H Hstar : AffineHyperplane d) {c : ℝ}
    (hc : c ≠ 0) :
    hyperplaneAngleError (H.smul c) Hstar = hyperplaneAngleError H Hstar := by
  rw [hyperplaneAngleError_eq_abs, hyperplaneAngleError_eq_abs]
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · rw [H.normalize_smul_neg hc_neg]
    simp [abs_neg]
  · rw [H.normalize_smul_pos hc_pos]

/-- The hyperplane angle error is invariant under sign flip of `H`. -/
theorem hyperplaneAngleError_neg_left {d : ℕ} (H Hstar : AffineHyperplane d) :
    hyperplaneAngleError H.neg Hstar = hyperplaneAngleError H Hstar := by
  rw [H.neg_eq_smul]
  exact hyperplaneAngleError_smul_left H Hstar (by norm_num)

/-- Offset error `|bHat - bHatStar|` after unit normalization and normal alignment (Section 5.1). -/
noncomputable def hyperplaneOffsetError {d : ℕ} (H Hstar : AffineHyperplane d) : ℝ :=
  |(H.normalize.orientTo Hstar.normalize).offset - Hstar.normalize.offset|

/-- The hyperplane offset error is always nonnegative. -/
theorem hyperplaneOffsetError_nonneg {d : ℕ} (H Hstar : AffineHyperplane d) :
    0 ≤ hyperplaneOffsetError H Hstar :=
  abs_nonneg _

/-- Any hyperplane has zero offset error relative to itself. -/
theorem hyperplaneOffsetError_self {d : ℕ} (H : AffineHyperplane d) :
    hyperplaneOffsetError H H = 0 := by
  rw [hyperplaneOffsetError, AffineHyperplane.orientTo_def,
    ite_eq_left (real_inner_self_nonneg)]
  simp

/-- Positive scaling `c > 0` leaves `hyperplaneOffsetError` invariant. -/
theorem hyperplaneOffsetError_smul_pos_left {d : ℕ} (H Hstar : AffineHyperplane d) {c : ℝ}
    (hc : 0 < c) :
    hyperplaneOffsetError (H.smul c) Hstar = hyperplaneOffsetError H Hstar := by
  rw [hyperplaneOffsetError, hyperplaneOffsetError, H.normalize_smul_pos hc]

/-- When two hyperplanes are non-orthogonal (`⟪H.normal, Hstar.normal⟫ ≠ 0`),
`hyperplaneOffsetError` is invariant under any nonzero scaling `c ≠ 0` of `H`. -/
theorem hyperplaneOffsetError_smul_left {d : ℕ} (H Hstar : AffineHyperplane d) {c : ℝ}
    (hc : c ≠ 0) (hnorth : ⟪H.normal, Hstar.normal⟫_ℝ ≠ 0) :
    hyperplaneOffsetError (H.smul c) Hstar = hyperplaneOffsetError H Hstar := by
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · rw [hyperplaneOffsetError, hyperplaneOffsetError, H.normalize_smul_neg hc_neg]
    have hnorm : ⟪H.normalize.normal, Hstar.normalize.normal⟫_ℝ ≠ 0 := by
      simp only [AffineHyperplane.normalize_def, AffineHyperplane.smul_normal,
        real_inner_smul_left, real_inner_smul_right]
      have hH : H.normal ≠ 0 := fun h ↦ hnorth (by simp [h])
      have hHs : Hstar.normal ≠ 0 := fun h ↦ hnorth (by simp [h])
      exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hHs))
        (mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hH)) hnorth)
    have hneg_neg : H.normalize.neg.neg = H.normalize := by ext <;> simp
    rw [AffineHyperplane.orientTo_def, AffineHyperplane.orientTo_def]
    simp only [AffineHyperplane.neg_normal, inner_neg_left, hneg_neg]
    by_cases hpos : 0 ≤ ⟪H.normalize.normal, Hstar.normalize.normal⟫_ℝ
    · have hlt : 0 < ⟪H.normalize.normal, Hstar.normalize.normal⟫_ℝ :=
        lt_of_le_of_ne hpos hnorm.symm
      rw [ite_eq_right (not_le_of_gt (neg_lt_zero.mpr hlt)), ite_eq_left hpos]
    · have hlt : ⟪H.normalize.normal, Hstar.normalize.normal⟫_ℝ < 0 := lt_of_not_ge hpos
      rw [ite_eq_left (neg_nonneg.mpr hlt.le), ite_eq_right hpos]
  · exact hyperplaneOffsetError_smul_pos_left H Hstar hc_pos

/-- Orthogonal projection `x - (s(x) / ‖a‖^2) • a` onto `H.surface` (`app:filippovSolver`). -/
noncomputable def projectToHyperplane {d : ℕ} (H : AffineHyperplane d)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x - (H.eval x / ‖H.normal‖ ^ 2) • H.normal

/-- `projectToHyperplane H x` lies on `H.surface` whenever `H.normal ≠ 0`. -/
theorem projectToHyperplane_mem_surface {d : ℕ} {H : AffineHyperplane d} (hH : H.normal ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    projectToHyperplane H x ∈ H.surface := by
  rw [AffineHyperplane.mem_surface_iff, AffineHyperplane.eval_def, projectToHyperplane,
    inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hnorm : ‖H.normal‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hH)
  rw [div_mul_cancel₀ _ hnorm, AffineHyperplane.eval_def]
  ring

/-- `projectToHyperplane H` fixes every point already on `H.surface`. -/
theorem projectToHyperplane_of_mem_surface {d : ℕ} {H : AffineHyperplane d}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ H.surface) :
    projectToHyperplane H x = x := by
  rw [AffineHyperplane.mem_surface_iff] at hx
  simp [projectToHyperplane, hx]

/-- Tangent projection matrix `I_d - a a^T` for a vector `a : EuclideanSpace ℝ (Fin d)`. -/
def tangentProjMatrix {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  1 - Matrix.of fun i j ↦ a.ofLp i * a.ofLp j

/-- Tangent projection vector `v - ⟪a, v⟫ • a`. -/
noncomputable def tangentProj {d : ℕ} (a v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  v - ⟪a, v⟫_ℝ • a

/-- Matrix multiplication by `tangentProjMatrix a` agrees with `tangentProj a` in coordinates. -/
theorem tangentProjMatrix_mulVec {d : ℕ} (a v : EuclideanSpace ℝ (Fin d)) :
    (tangentProjMatrix a).mulVec v.ofLp = (tangentProj a v).ofLp := by
  rw [tangentProjMatrix, Matrix.sub_mulVec, Matrix.one_mulVec]
  ext i
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, tangentProj, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  congr 1
  calc ∑ j : Fin d, a.ofLp i * a.ofLp j * v.ofLp j
      = ∑ j : Fin d, a.ofLp i * (v.ofLp j * a.ofLp j) :=
        Finset.sum_congr rfl fun j _ ↦ by ring
    _ = a.ofLp i * ∑ j : Fin d, v.ofLp j * a.ofLp j := (Finset.mul_sum _ _ _).symm
    _ = (∑ j : Fin d, v.ofLp j * a.ofLp j) * a.ofLp i := mul_comm _ _

/-- `tangentProjMatrix a` is symmetric. -/
theorem transpose_tangentProjMatrix {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) :
    (tangentProjMatrix a).transpose = tangentProjMatrix a := by
  ext i j
  simp [tangentProjMatrix, Matrix.one_apply, eq_comm, mul_comm]

/-- `tangentProj a v` is orthogonal to `a` whenever `‖a‖ = 1`. -/
theorem inner_tangentProj_eq_zero {d : ℕ} {a : EuclideanSpace ℝ (Fin d)} (ha : ‖a‖ = 1)
    (v : EuclideanSpace ℝ (Fin d)) :
    ⟪a, tangentProj a v⟫_ℝ = 0 := by
  rw [tangentProj, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, ha]
  ring

/-- `tangentProj a` is idempotent whenever `‖a‖ = 1`. -/
theorem tangentProj_idem {d : ℕ} {a : EuclideanSpace ℝ (Fin d)} (ha : ‖a‖ = 1)
    (v : EuclideanSpace ℝ (Fin d)) :
    tangentProj a (tangentProj a v) = tangentProj a v := by
  rw [tangentProj, inner_tangentProj_eq_zero ha v, zero_smul, sub_zero]

/-- `tangentProjMatrix a` is idempotent whenever `‖a‖ = 1`. -/
theorem tangentProjMatrix_mul_self {d : ℕ} {a : EuclideanSpace ℝ (Fin d)} (ha : ‖a‖ = 1) :
    tangentProjMatrix a * tangentProjMatrix a = tangentProjMatrix a := by
  let A : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ a.ofLp i * a.ofLp j
  have hsq : ‖a‖ ^ 2 = 1 := by rw [ha]; norm_num
  have hnorm : ∑ k : Fin d, a.ofLp k * a.ofLp k = 1 := by
    have hin : ⟪a, a⟫_ℝ = 1 := (real_inner_self_eq_norm_sq a).trans hsq
    rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] at hin
  have hAA : A * A = A := by
    ext i j
    simp only [Matrix.mul_apply, A, Matrix.of_apply]
    calc ∑ k : Fin d, a.ofLp i * a.ofLp k * (a.ofLp k * a.ofLp j)
        = a.ofLp i * (∑ k : Fin d, a.ofLp k * a.ofLp k) * a.ofLp j := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = a.ofLp i * a.ofLp j := by rw [hnorm, mul_one]
  change (1 - A) * (1 - A) = 1 - A
  rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, hAA]
  simp

/-- Pythagorean decomposition `‖tangentProj a v‖^2 + ⟪a, v⟫^2 = ‖v‖^2` when `‖a‖ = 1`. -/
theorem norm_tangentProj_sq_add {d : ℕ} {a : EuclideanSpace ℝ (Fin d)} (ha : ‖a‖ = 1)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖tangentProj a v‖ ^ 2 + ⟪a, v⟫_ℝ ^ 2 = ‖v‖ ^ 2 := by
  have hdecomp : tangentProj a v + ⟪a, v⟫_ℝ • a = v := by simp [tangentProj]
  have hzero : ⟪tangentProj a v, a⟫_ℝ = 0 :=
    (real_inner_comm a (tangentProj a v)).trans (inner_tangentProj_eq_zero ha v)
  have horth : ⟪tangentProj a v, ⟪a, v⟫_ℝ • a⟫_ℝ = 0 := by
    rw [real_inner_smul_right, hzero, mul_zero]
  have hsq : ‖v‖ ^ 2 = ‖tangentProj a v‖ ^ 2 + ‖⟪a, v⟫_ℝ • a‖ ^ 2 := by
    simpa only [sq, hdecomp] using
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (tangentProj a v) (⟪a, v⟫_ℝ • a) horth
  rw [hsq, norm_smul, ha, mul_one, Real.norm_eq_abs, sq_abs]

private lemma volume_linear_level_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]
    (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) (c : ℝ) :
    volume {x : E | ℓ x = c} = 0 := by
  rcases Set.eq_empty_or_nonempty {x : E | ℓ x = c} with hemp | ⟨x₀, hx₀⟩
  · rw [hemp, measure_empty]
  · have hker : LinearMap.ker ℓ ≠ ⊤ := by
      intro htop
      apply hℓ
      ext x
      have hx : x ∈ LinearMap.ker ℓ := htop ▸ Submodule.mem_top
      exact LinearMap.mem_ker.mp hx
    have hshift : {x : E | ℓ x = c} = (fun y : E ↦ y + (-x₀)) ⁻¹' (LinearMap.ker ℓ : Set E) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_ker,
        ← sub_eq_add_neg, map_sub, show ℓ x₀ = c from hx₀, sub_eq_zero]
    rw [hshift, measure_preimage_add_right]
    exact Measure.addHaar_submodule volume (LinearMap.ker ℓ) hker

/-- Any nondegenerate affine hyperplane has Lebesgue measure zero in `EuclideanSpace ℝ (Fin d)`. -/
theorem volume_surface_eq_zero {d : ℕ} {H : AffineHyperplane d} (hH : H.normal ≠ 0) :
    MeasureTheory.volume H.surface = 0 := by
  let ℓ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ := (innerSL ℝ H.normal).toLinearMap
  have hℓ : ℓ ≠ 0 := fun h ↦ by
    have h0 : ℓ H.normal = 0 := by simp [h]
    simp only [ℓ, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
      real_inner_self_eq_norm_sq] at h0
    exact hH (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  have heq : H.surface = {x | ℓ x = -H.offset} := by
    ext x
    simp only [AffineHyperplane.mem_surface_iff, AffineHyperplane.eval_def, Set.mem_ofPred_eq,
      ℓ, ContinuousLinearMap.coe_coe, innerSL_apply_apply]
    exact add_eq_zero_iff_eq_neg
  rw [heq]
  exact volume_linear_level_eq_zero ℓ hℓ (-H.offset)

/-- Any nondegenerate affine hyperplane has Lebesgue measure zero in `Fin d → ℝ`. -/
theorem volume_surfaceVec_eq_zero {d : ℕ} {H : AffineHyperplane d} (hH : H.normal ≠ 0) :
    MeasureTheory.volume H.surfaceVec = 0 := by
  let ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ H.normal.ofLp ⬝ᵥ x
      map_add' := fun x y ↦ dotProduct_add _ x y
      map_smul' := fun c x ↦ by simp [dotProduct_smul] }
  have hℓ : ℓ ≠ 0 := fun h ↦ by
    have h0 : ℓ H.normal.ofLp = 0 := by simp [h]
    have hin : ⟪H.normal, H.normal⟫_ℝ = 0 := by
      simpa [ℓ, EuclideanSpace.inner_eq_star_dotProduct] using h0
    rw [real_inner_self_eq_norm_sq] at hin
    exact hH (norm_eq_zero.mp (sq_eq_zero_iff.mp hin))
  have heq : H.surfaceVec = {x | ℓ x = -H.offset} := by
    ext x
    simp only [AffineHyperplane.mem_surfaceVec_iff, AffineHyperplane.evalVec_def,
      Set.mem_ofPred_eq, ℓ, LinearMap.coe_mk, AddHom.coe_mk]
    exact add_eq_zero_iff_eq_neg
  rw [heq]
  exact volume_linear_level_eq_zero ℓ hℓ (-H.offset)

end AffineHyperplanes

/-! ### 2. Polyhedral Partitions and Piecewise-`C^1` Dynamical Systems -/

section PolyhedralPartitions

/-- A convex polyhedral cell `{x ∈ ℝ^d | coeffMatrix *ᵥ x < rhs}` specified by `numConstraints`
strict linear inequalities (`eq:partitioning`). -/
@[ext]
structure PolyhedralCell (d : ℕ) where
  /-- Number of linear inequality constraints `m_k`. -/
  numConstraints : ℕ
  /-- Constraint matrix `A_k ∈ ℝ^{m_k × d}`. -/
  coeffMatrix : Matrix (Fin numConstraints) (Fin d) ℝ
  /-- Right-hand side vector `b_k ∈ ℝ^{m_k}`. -/
  rhs : Fin numConstraints → ℝ

namespace PolyhedralCell

/-- Open convex cell `{x | coeffMatrix *ᵥ x < rhs}` (componentwise strict inequality). -/
def region {d : ℕ} (C : PolyhedralCell d) : Set (Fin d → ℝ) :=
  {x | ∀ i : Fin C.numConstraints, C.coeffMatrix.mulVec x i < C.rhs i}

lemma region_def {d : ℕ} (C : PolyhedralCell d) :
    C.region = {x | ∀ i : Fin C.numConstraints, C.coeffMatrix.mulVec x i < C.rhs i} := rfl

@[simp, grind =]
lemma mem_region_iff {d : ℕ} {C : PolyhedralCell d} {x : Fin d → ℝ} :
    x ∈ C.region ↔ ∀ i : Fin C.numConstraints, C.coeffMatrix.mulVec x i < C.rhs i := Iff.rfl

/-- Every polyhedral cell region is open in `Fin d → ℝ`. -/
theorem isOpen_region {d : ℕ} (C : PolyhedralCell d) : IsOpen C.region := by
  have h_eq :
      C.region = ⋂ i : Fin C.numConstraints, {x | C.coeffMatrix.mulVec x i < C.rhs i} := by
    ext x; simp
  rw [h_eq]
  refine isOpen_iInter_of_finite fun i ↦ ?_
  have hcont : Continuous (fun x : Fin d → ℝ ↦ C.coeffMatrix.mulVec x i) := by
    change Continuous fun x : Fin d → ℝ ↦ ∑ j : Fin d, C.coeffMatrix i j * x j
    fun_prop
  exact isOpen_lt hcont continuous_const

/-- Every polyhedral cell region is convex in `Fin d → ℝ`. -/
theorem convex_region {d : ℕ} (C : PolyhedralCell d) : Convex ℝ C.region := by
  intro x hx y hy a b ha hb hab i
  simp only [mem_region_iff] at hx hy ⊢
  have hmul : C.coeffMatrix.mulVec (a • x + b • y) i =
      a * C.coeffMatrix.mulVec x i + b * C.coeffMatrix.mulVec y i := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  rw [hmul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab
    subst hab
    simpa using hy i
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · rw [add_zero] at hab
      subst hab
      simpa using hx i
    · have h1 := mul_lt_mul_of_pos_left (hx i) ha_pos
      have h2 := mul_lt_mul_of_pos_left (hy i) hb_pos
      calc a * C.coeffMatrix.mulVec x i + b * C.coeffMatrix.mulVec y i
          < a * C.rhs i + b * C.rhs i := add_lt_add h1 h2
        _ = (a + b) * C.rhs i := by ring
        _ = C.rhs i := by rw [hab, one_mul]

/-- The closure of any nonempty open polyhedral cell `{A x < b}` is the closed polyhedron
`{A x ≤ b}`. -/
theorem mem_closure_region_iff {d : ℕ} {C : PolyhedralCell d} (hne : C.region.Nonempty)
    {x : Fin d → ℝ} :
    x ∈ closure C.region ↔
      ∀ i : Fin C.numConstraints, C.coeffMatrix.mulVec x i ≤ C.rhs i := by
  constructor
  · intro hx i
    have hcont : Continuous (fun y : Fin d → ℝ ↦ C.coeffMatrix.mulVec y i) := by
      change Continuous fun y : Fin d → ℝ ↦ ∑ j : Fin d, C.coeffMatrix i j * y j
      fun_prop
    have hcl : IsClosed {y : Fin d → ℝ | C.coeffMatrix.mulVec y i ≤ C.rhs i} :=
      isClosed_le hcont continuous_const
    have hsub : C.region ⊆ {y : Fin d → ℝ | C.coeffMatrix.mulVec y i ≤ C.rhs i} :=
      fun y hy ↦ (mem_region_iff.mp hy i).le
    exact closure_minimal hsub hcl hx
  · intro hle
    obtain ⟨z₀, hz₀⟩ := hne
    let seq : ℕ → Fin d → ℝ :=
      fun n ↦ (1 - (1 : ℝ) / ((n : ℝ) + 1)) • x + ((1 : ℝ) / ((n : ℝ) + 1)) • z₀
    have hzero : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have htend : Tendsto seq atTop (nhds x) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 - (1 : ℝ) / ((n : ℝ) + 1)) • x) atTop (nhds x) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hzero).smul_const x
      have h2 : Tendsto (fun n : ℕ ↦ ((1 : ℝ) / ((n : ℝ) + 1)) • z₀) atTop (nhds 0) := by
        simpa using hzero.smul_const z₀
      simpa [seq] using h1.add h2
    refine mem_closure_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)
    rw [mem_region_iff]
    intro i
    have ht_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have ht_le1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have h1mt : 0 ≤ 1 - (1 : ℝ) / ((n : ℝ) + 1) := sub_nonneg.mpr ht_le1
    have hmul : C.coeffMatrix.mulVec (seq n) i =
        (1 - (1 : ℝ) / ((n : ℝ) + 1)) * C.coeffMatrix.mulVec x i +
          ((1 : ℝ) / ((n : ℝ) + 1)) * C.coeffMatrix.mulVec z₀ i := by
      simp only [seq, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
    rw [hmul]
    have h1 := mul_le_mul_of_nonneg_left (hle i) h1mt
    have h2 := mul_lt_mul_of_pos_left (mem_region_iff.mp hz₀ i) ht_pos
    linarith

end PolyhedralCell

/-- A finite collection `P` of `K` polyhedral cells in `ℝ^d` (`eq:partitioning`). -/
@[ext]
structure PolyhedralPartition (d K : ℕ) where
  /-- Indexed family of polyhedral cells `P_k`. -/
  cells : Fin K → PolyhedralCell d

/-- Partition-cover condition: the cells are pairwise disjoint and their closures cover `ℝ^d`. -/
def IsPartitionCover {d K : ℕ} (P : PolyhedralPartition d K) : Prop :=
  Pairwise (fun i j ↦ Disjoint (P.cells i).region (P.cells j).region) ∧
    (⋃ k : Fin K, closure (P.cells k).region) = Set.univ

lemma isPartitionCover_def {d K : ℕ} (P : PolyhedralPartition d K) :
    IsPartitionCover P =
      (Pairwise (fun i j ↦ Disjoint (P.cells i).region (P.cells j).region) ∧
        (⋃ k : Fin K, closure (P.cells k).region) = Set.univ) := rfl

/-- Bijection between boolean sign patterns on `Fin R` and `Fin (2 ^ R)`. -/
noncomputable def signPatternEquiv (R : ℕ) : (Fin R → Bool) ≃ Fin (2 ^ R) :=
  Fintype.equivFinOfCardEq (by simp)

/-- Polyhedral cell corresponding to sign pattern `(signPatternEquiv R).symm k`. -/
noncomputable def signCell {d R : ℕ} (H : Fin R → AffineHyperplane d) (k : Fin (2 ^ R)) :
    PolyhedralCell d where
  numConstraints := R
  coeffMatrix := Matrix.of fun r j ↦
    if (signPatternEquiv R).symm k r then -(H r).normal.ofLp j else (H r).normal.ofLp j
  rhs := fun r ↦ if (signPatternEquiv R).symm k r then (H r).offset else -(H r).offset

private lemma mem_signCell_iff {d R : ℕ} (H : Fin R → AffineHyperplane d)
    (k : Fin (2 ^ R)) (x : Fin d → ℝ) :
    x ∈ (signCell H k).region ↔
      ∀ r : Fin R,
        if (signPatternEquiv R).symm k r then 0 < (H r).evalVec x else (H r).evalVec x < 0 := by
  rw [PolyhedralCell.mem_region_iff]
  refine forall_congr' fun r ↦ ?_
  have hrow : (signCell H k).coeffMatrix.mulVec x r =
      if (signPatternEquiv R).symm k r then -((H r).normal.ofLp ⬝ᵥ x)
      else (H r).normal.ofLp ⬝ᵥ x := by
    change (∑ j : Fin d,
        (if (signPatternEquiv R).symm k r then -(H r).normal.ofLp j else (H r).normal.ofLp j) *
          x j) = _
    by_cases hb : (signPatternEquiv R).symm k r = true
    · simp only [hb, ↓reduceIte, neg_mul, Finset.sum_neg_distrib, dotProduct]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, dotProduct]
  have hrhs : (signCell H k).rhs r =
      if (signPatternEquiv R).symm k r then (H r).offset else -(H r).offset := rfl
  rw [hrow, hrhs, AffineHyperplane.evalVec_def]
  split_ifs <;> constructor <;> intro h <;> linarith

private lemma exists_forall_dotProduct_ne_zero {d R : ℕ} (H : Fin R → AffineHyperplane d)
    (hH : ∀ r : Fin R, (H r).normal ≠ 0) :
    ∃ v : Fin d → ℝ, ∀ r : Fin R, (H r).normal.ofLp ⬝ᵥ v ≠ 0 := by
  let polyOf : Fin R → Polynomial ℝ := fun r ↦
    ∑ i : Fin d, Polynomial.C ((H r).normal.ofLp i) * Polynomial.X ^ (i : ℕ)
  have hpoly_ne : ∀ r : Fin R, polyOf r ≠ 0 := by
    intro r hr
    apply hH r
    ext i
    have hcoeff : (polyOf r).coeff (i : ℕ) = 0 := by rw [hr]; simp
    have hval : (polyOf r).coeff (i : ℕ) = (H r).normal.ofLp i := by
      simp [polyOf, Fin.val_inj]
    simpa [hval] using hcoeff
  let badRoots : Finset ℝ := Finset.univ.biUnion fun r ↦ (polyOf r).roots.toFinset
  obtain ⟨t₀, ht₀⟩ := Infinite.exists_notMem_finset badRoots
  refine ⟨fun i ↦ t₀ ^ (i : ℕ), fun r hzero ↦ ht₀ ?_⟩
  refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, Multiset.mem_toFinset.mpr ?_⟩
  rw [Polynomial.mem_roots (hpoly_ne r), Polynomial.IsRoot]
  have heval : Polynomial.eval t₀ (polyOf r) = (H r).normal.ofLp ⬝ᵥ fun i ↦ t₀ ^ (i : ℕ) := by
    dsimp only [polyOf, dotProduct]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp
  rw [heval]
  exact hzero

/-- Canonical `2^R`-cell polyhedral partition induced by a finite affine hyperplane arrangement
`{H_0, ..., H_{R-1}}` (`eq:partitioning`, `mainArxiv.tex:204-215`). -/
noncomputable def PolyhedralPartition.ofArrangement {d R : ℕ}
    (H : Fin R → AffineHyperplane d) : PolyhedralPartition d (2 ^ R) where
  cells := signCell H

/-- The cells of `PolyhedralPartition.ofArrangement H` are pairwise disjoint. -/
theorem pairwise_disjoint_ofArrangement {d R : ℕ} (H : Fin R → AffineHyperplane d) :
    Pairwise (fun i j ↦
      Disjoint ((PolyhedralPartition.ofArrangement H).cells i).region
        ((PolyhedralPartition.ofArrangement H).cells j).region) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro x hxi hxj
  rw [PolyhedralPartition.ofArrangement] at hxi hxj
  dsimp only at hxi hxj
  rw [mem_signCell_iff] at hxi hxj
  have hne : (signPatternEquiv R).symm i ≠ (signPatternEquiv R).symm j :=
    fun h ↦ hij ((signPatternEquiv R).symm.injective h)
  obtain ⟨r, hr⟩ := Function.ne_iff.mp hne
  have hi_r := hxi r
  have hj_r := hxj r
  cases hbi : (signPatternEquiv R).symm i r <;> cases hbj : (signPatternEquiv R).symm j r
  · simp [hbi, hbj] at hr
  · simp only [hbi, Bool.false_eq_true, ↓reduceIte] at hi_r
    simp only [hbj, ↓reduceIte] at hj_r
    linarith
  · simp only [hbi, ↓reduceIte] at hi_r
    simp only [hbj, Bool.false_eq_true, ↓reduceIte] at hj_r
    linarith
  · simp [hbi, hbj] at hr

/-- The union of the open cells in `PolyhedralPartition.ofArrangement H` equals the complement of
the union of the hyperplanes `H r`. -/
theorem iUnion_region_ofArrangement {d R : ℕ} (H : Fin R → AffineHyperplane d) :
    (⋃ k : Fin (2 ^ R), ((PolyhedralPartition.ofArrangement H).cells k).region) =
      (⋃ r : Fin R, (H r).surfaceVec)ᶜ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_compl_iff, AffineHyperplane.mem_surfaceVec_iff,
    PolyhedralPartition.ofArrangement]
  constructor
  · rintro ⟨k, hk⟩ ⟨r, hr⟩
    rw [mem_signCell_iff] at hk
    have hk_r := hk r
    split_ifs at hk_r <;> linarith
  · intro hne
    push Not at hne
    let σ : Fin R → Bool := fun r ↦ decide (0 < (H r).evalVec x)
    refine ⟨signPatternEquiv R σ, (mem_signCell_iff H (signPatternEquiv R σ) x).2 fun r ↦ ?_⟩
    rw [Equiv.symm_apply_apply]
    by_cases hpos : 0 < (H r).evalVec x
    · simp [σ, hpos]
    · simp [σ, hpos, lt_of_le_of_ne (not_lt.mp hpos) (hne r)]

/-- Whenever every hyperplane in the arrangement is nondegenerate (`(H r).normal ≠ 0`),
`PolyhedralPartition.ofArrangement H` satisfies `IsPartitionCover`. -/
theorem isPartitionCover_ofArrangement {d R : ℕ} (H : Fin R → AffineHyperplane d)
    (hH : ∀ r : Fin R, (H r).normal ≠ 0) :
    IsPartitionCover (PolyhedralPartition.ofArrangement H) := by
  refine ⟨pairwise_disjoint_ofArrangement H, Set.eq_univ_iff_forall.mpr fun x ↦ ?_⟩
  obtain ⟨v, hv⟩ := exists_forall_dotProduct_ne_zero H hH
  let roots : Finset ℝ := Finset.univ.image fun r : Fin R ↦
    -(H r).evalVec x / ((H r).normal.ofLp ⬝ᵥ v)
  let seq : ℕ → Fin d → ℝ := fun n ↦ x + ((1 : ℝ) / ((n : ℝ) + 1)) • v
  have hseq_tendsto : Tendsto seq atTop (nhds x) := by
    have hzero : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [seq] using tendsto_const_nhds.add (hzero.smul_const v)
  let badNats : Finset ℕ := roots.preimage (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1))
    (fun a _ b _ hab ↦ by
      simp only [one_div, inv_inj] at hab
      exact Nat.cast_injective (by linarith : (a : ℝ) = b))
  let N₀ : ℕ := badNats.sup id + 1
  have hmem_union : ∀ n : ℕ, N₀ ≤ n →
      seq n ∈ ⋃ k : Fin (2 ^ R), ((PolyhedralPartition.ofArrangement H).cells k).region := by
    intro n hn
    rw [iUnion_region_ofArrangement H, Set.mem_compl_iff, Set.mem_iUnion]
    rintro ⟨r, hr⟩
    rw [AffineHyperplane.mem_surfaceVec_iff, AffineHyperplane.evalVec_def,
      show seq n = x + ((1 : ℝ) / ((n : ℝ) + 1)) • v from rfl,
      dotProduct_add, dotProduct_smul, smul_eq_mul] at hr
    have hev : (H r).evalVec x + ((1 : ℝ) / ((n : ℝ) + 1)) * ((H r).normal.ofLp ⬝ᵥ v) = 0 := by
      rw [AffineHyperplane.evalVec_def]
      linarith
    have hroot : (1 : ℝ) / ((n : ℝ) + 1) = -(H r).evalVec x / ((H r).normal.ofLp ⬝ᵥ v) := by
      rw [eq_div_iff (hv r)]
      linarith
    have hn_bad : n ∈ badNats :=
      Finset.mem_preimage.mpr (hroot ▸ Finset.mem_image_of_mem _ (Finset.mem_univ r))
    have hle : n ≤ badNats.sup id := Finset.le_sup (f := id) hn_bad
    omega
  have hex_freq :
      ∃ k : Fin (2 ^ R), ∃ᶠ n in atTop,
        seq n ∈ ((PolyhedralPartition.ofArrangement H).cells k).region := by
    by_contra hall
    push Not at hall
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (Filter.eventually_all.mpr hall)
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hmem_union (max N₀ N₁) (le_max_left _ _))
    exact hN₁ (max N₀ N₁) (le_max_right _ _) k hk
  obtain ⟨k, hfk⟩ := hex_freq
  refine Set.mem_iUnion.mpr ⟨k, mem_closure_iff_frequently.mpr ?_⟩
  exact hseq_tendsto.frequently hfk

/-- Piecewise-`C^1` dynamical system on a polyhedral partition `P` (`eq:main-system_na`,
`mainArxiv.tex:216-226`): each cell `k` has a `C^1` extension
`fExt k : (Fin d → ℝ) × ℝ → (Fin d → ℝ)` agreeing with `f` on `(P.cells k).region ×ˢ Set.univ`. -/
def IsPiecewiseC1System {d K : ℕ} (P : PolyhedralPartition d K)
    (f : (Fin d → ℝ) → ℝ → (Fin d → ℝ))
    (fExt : Fin K → (Fin d → ℝ) × ℝ → (Fin d → ℝ)) : Prop :=
  (∀ k : Fin K, ContDiff ℝ 1 (fExt k)) ∧
    (∀ k : Fin K, ∀ x ∈ (P.cells k).region, ∀ t : ℝ, f x t = fExt k (x, t))

/-- Vector field assembled from cell extensions `fExt` by selecting the first cell containing `x`
(used as a canonical evaluation of `eq:main-system_na`). -/
noncomputable def piecewisePartitionField {d K : ℕ} (P : PolyhedralPartition d K)
    (fExt : Fin K → (Fin d → ℝ) × ℝ → (Fin d → ℝ)) (x : Fin d → ℝ) (t : ℝ) : Fin d → ℝ :=
  by
    classical
    exact if h : ∃ k : Fin K, x ∈ (P.cells k).region then fExt h.choose (x, t) else 0

/-- `piecewisePartitionField P fExt` defines a `IsPiecewiseC1System` whenever cells are pairwise
disjoint and each `fExt k` is `C^1`. -/
theorem isPiecewiseC1_piecewisePartitionField {d K : ℕ} {P : PolyhedralPartition d K}
    (hdisj : Pairwise (fun i j ↦ Disjoint (P.cells i).region (P.cells j).region))
    {fExt : Fin K → (Fin d → ℝ) × ℝ → (Fin d → ℝ)} (hc1 : ∀ k : Fin K, ContDiff ℝ 1 (fExt k)) :
    IsPiecewiseC1System P (piecewisePartitionField P fExt) fExt := by
  refine ⟨hc1, fun k x hx t ↦ ?_⟩
  classical
  have hex : ∃ j : Fin K, x ∈ (P.cells j).region := ⟨k, hx⟩
  simp only [piecewisePartitionField, hex, ↓reduceDIte]
  have hsame : hex.choose = k := by
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) hex.choose_spec hx
  rw [hsame]

end PolyhedralPartitions

/-! ### 3. Single-Hyperplane Filippov Systems -/

section SingleHyperplaneFilippov

/-- Single-hyperplane discontinuous dynamical system `x' = fPlus(x,t)` on `s(x) > 0` and
`x' = fMinus(x,t)` on `s(x) < 0` (`eq:main-system`, `mainArxiv.tex:229-275`). -/
structure HyperplaneSwitching (d : ℕ) where
  /-- Switching affine hyperplane `Σ = {x | H.eval x = 0}`. -/
  hyperplane : AffineHyperplane d
  /-- Vector field on the positive side `s(x) > 0`. -/
  fPlus : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)
  /-- Vector field on the negative side `s(x) < 0`. -/
  fMinus : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)

/-- Linear normal functional `v ↦ ⟪H.normal, v⟫`. -/
noncomputable def normalCLM {d : ℕ} (H : AffineHyperplane d) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ :=
  (innerSL ℝ H.normal).toLinearMap

@[simp, grind =]
lemma normalCLM_apply {d : ℕ} (H : AffineHyperplane d) (v : EuclideanSpace ℝ (Fin d)) :
    normalCLM H v = ⟪H.normal, v⟫_ℝ := rfl

/-- Normal velocity `ν^+(x,t) = ⟪a, f^+(x,t)⟫` from the positive side. -/
noncomputable def normalVelPlus {d : ℕ} (S : HyperplaneSwitching d)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  ⟪S.hyperplane.normal, S.fPlus x t⟫_ℝ

lemma normalVelPlus_def {d : ℕ} (S : HyperplaneSwitching d)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    normalVelPlus S x t = ⟪S.hyperplane.normal, S.fPlus x t⟫_ℝ := rfl

/-- Normal velocity `ν^-(x,t) = ⟪a, f^-(x,t)⟫` from the negative side. -/
noncomputable def normalVelMinus {d : ℕ} (S : HyperplaneSwitching d)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  ⟪S.hyperplane.normal, S.fMinus x t⟫_ℝ

lemma normalVelMinus_def {d : ℕ} (S : HyperplaneSwitching d)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    normalVelMinus S x t = ⟪S.hyperplane.normal, S.fMinus x t⟫_ℝ := rfl

/-- Transversal crossing predicate: `ν^+` and `ν^-` have the same strict sign
(`mainArxiv.tex:248`). -/
def IsCrossingAt {d : ℕ} (S : HyperplaneSwitching d) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    Prop :=
  0 < normalVelPlus S x t * normalVelMinus S x t

lemma isCrossingAt_iff {d : ℕ} (S : HyperplaneSwitching d) (x : EuclideanSpace ℝ (Fin d))
    (t : ℝ) :
    IsCrossingAt S x t ↔ 0 < normalVelPlus S x t * normalVelMinus S x t := Iff.rfl

/-- Attracting sliding predicate `ν^+ < 0 < ν^-` (`mainArxiv.tex:250`). -/
def IsAttractingAt {d : ℕ} (S : HyperplaneSwitching d) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    Prop :=
  normalVelPlus S x t < 0 ∧ 0 < normalVelMinus S x t

lemma isAttractingAt_iff {d : ℕ} (S : HyperplaneSwitching d) (x : EuclideanSpace ℝ (Fin d))
    (t : ℝ) :
    IsAttractingAt S x t ↔ normalVelPlus S x t < 0 ∧ 0 < normalVelMinus S x t := Iff.rfl

/-- Escaping / repelling predicate `ν^- < 0 < ν^+` (`mainArxiv.tex:273`). -/
def IsEscapingAt {d : ℕ} (S : HyperplaneSwitching d) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    Prop :=
  normalVelMinus S x t < 0 ∧ 0 < normalVelPlus S x t

lemma isEscapingAt_iff {d : ℕ} (S : HyperplaneSwitching d) (x : EuclideanSpace ℝ (Fin d))
    (t : ℝ) :
    IsEscapingAt S x t ↔ normalVelMinus S x t < 0 ∧ 0 < normalVelPlus S x t := Iff.rfl

/-- Filippov sliding combination coefficient `α = ν^- / (ν^- - ν^+)` (`mainArxiv.tex:268`). -/
noncomputable def slidingAlpha {d : ℕ} (S : HyperplaneSwitching d)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  normalVelMinus S x t / (normalVelMinus S x t - normalVelPlus S x t)

lemma slidingAlpha_def {d : ℕ} (S : HyperplaneSwitching d)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    slidingAlpha S x t = normalVelMinus S x t / (normalVelMinus S x t - normalVelPlus S x t) :=
  rfl

/-- Filippov sliding vector field `f_Σ = α f^+ + (1 - α) f^-` (`mainArxiv.tex:254-258`). -/
noncomputable def slidingField {d : ℕ} (S : HyperplaneSwitching d)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  slidingAlpha S x t • S.fPlus x t + (1 - slidingAlpha S x t) • S.fMinus x t

lemma slidingField_def {d : ℕ} (S : HyperplaneSwitching d)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    slidingField S x t =
      slidingAlpha S x t • S.fPlus x t + (1 - slidingAlpha S x t) • S.fMinus x t := rfl

/-- Piecewise single-hyperplane vector field (`eq:main-system`) agreeing with `fPlus` on `s > 0`,
`fMinus` on `s < 0`, and `onSurface` on `s = 0`. -/
noncomputable def singleHyperplaneField {d : ℕ} (S : HyperplaneSwitching d)
    (onSurface : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  if 0 < S.hyperplane.eval x then S.fPlus x t
  else if S.hyperplane.eval x < 0 then S.fMinus x t
  else onSurface x t

/-- Equivalence between `IsCrossingAt` and `ODE.IsFilippovCrossing`. -/
theorem isCrossingAt_iff_isFilippovCrossing {d : ℕ} (S : HyperplaneSwitching d)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    IsCrossingAt S x t ↔
      ODE.IsFilippovCrossing (normalCLM S.hyperplane) (S.fPlus x t) (S.fMinus x t) :=
  Iff.rfl

/-- Equivalence between `IsAttractingAt` and `ODE.IsFilippovAttracting`. -/
theorem isAttractingAt_iff_isFilippovAttracting {d : ℕ} (S : HyperplaneSwitching d)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    IsAttractingAt S x t ↔
      ODE.IsFilippovAttracting (normalCLM S.hyperplane) (S.fPlus x t) (S.fMinus x t) :=
  Iff.rfl

/-- Equivalence between `IsEscapingAt` and `ODE.IsFilippovEscaping`. -/
theorem isEscapingAt_iff_isFilippovEscaping {d : ℕ} (S : HyperplaneSwitching d)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    IsEscapingAt S x t ↔
      ODE.IsFilippovEscaping (normalCLM S.hyperplane) (S.fPlus x t) (S.fMinus x t) :=
  and_comm

/-- Equality between `slidingAlpha` and `ODE.filippovWeight`. -/
theorem slidingAlpha_eq_filippovWeight {d : ℕ} (S : HyperplaneSwitching d)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    slidingAlpha S x t =
      ODE.filippovWeight (normalCLM S.hyperplane) (S.fPlus x t) (S.fMinus x t) :=
  rfl

/-- Equality between `slidingField` and `ODE.filippovSlidingVec`. -/
theorem slidingField_eq_filippovSlidingVec {d : ℕ} (S : HyperplaneSwitching d)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    slidingField S x t =
      ODE.filippovSlidingVec (normalCLM S.hyperplane) (S.fPlus x t) (S.fMinus x t) :=
  rfl

/-- At every attracting sliding point, `slidingAlpha ∈ (0, 1)`. -/
theorem slidingAlpha_mem_Ioo_of_attracting {d : ℕ} {S : HyperplaneSwitching d}
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ} (h : IsAttractingAt S x t) :
    0 < slidingAlpha S x t ∧ slidingAlpha S x t < 1 :=
  ODE.filippovWeight_mem_Ioo_of_sliding
    ((isAttractingAt_iff_isFilippovAttracting S x t).mp h).isFilippovSliding

/-- Tangency (`mainArxiv.tex:262`): whenever `ν^+ ≠ ν^-`, `⟪a, f_Σ(x,t)⟫ = 0`. -/
theorem inner_slidingField_eq_zero {d : ℕ} {S : HyperplaneSwitching d}
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ} (hne : normalVelPlus S x t ≠ normalVelMinus S x t) :
    ⟪S.hyperplane.normal, slidingField S x t⟫_ℝ = 0 :=
  ODE.map_filippovSlidingVec_eq_zero (ν := normalCLM S.hyperplane) hne

/-- At every attracting sliding point, `slidingField` lies in the open segment joining `f^+` and
`f^-`. -/
theorem slidingField_mem_openSegment_of_attracting {d : ℕ} {S : HyperplaneSwitching d}
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ} (h : IsAttractingAt S x t) :
    slidingField S x t ∈ openSegment ℝ (S.fPlus x t) (S.fMinus x t) :=
  ODE.filippovSlidingVec_mem_openSegment
    ((isAttractingAt_iff_isFilippovAttracting S x t).mp h).isFilippovSliding

end SingleHyperplaneFilippov

/-! ### 4. Low-Dimensional Euclidean Vector Constructors -/

section SmallEuclideanVectors

/-- Planar helper constructing `EuclideanSpace ℝ (Fin 2)` from `(q, p)`. -/
def vec2 (q p : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![q, p]

lemma vec2_def (q p : ℝ) : vec2 q p = WithLp.toLp 2 ![q, p] := rfl

@[simp, grind =] lemma vec2_zero (q p : ℝ) : (vec2 q p).ofLp 0 = q := rfl
@[simp, grind =] lemma vec2_one (q p : ℝ) : (vec2 q p).ofLp 1 = p := rfl

lemma inner_vec2 (a₁ a₂ b₁ b₂ : ℝ) : ⟪vec2 a₁ a₂, vec2 b₁ b₂⟫_ℝ = a₁ * b₁ + a₂ * b₂ := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  ring

/-- 3D helper constructing `EuclideanSpace ℝ (Fin 3)` from `(v, a, c)`. -/
def vec3 (v a c : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![v, a, c]

lemma vec3_def (v a c : ℝ) : vec3 v a c = WithLp.toLp 2 ![v, a, c] := rfl

@[simp, grind =] lemma vec3_zero (v a c : ℝ) : (vec3 v a c).ofLp 0 = v := rfl
@[simp, grind =] lemma vec3_one (v a c : ℝ) : (vec3 v a c).ofLp 1 = a := rfl
@[simp, grind =] lemma vec3_two (v a c : ℝ) : (vec3 v a c).ofLp 2 = c := rfl

end SmallEuclideanVectors

end Papers.arxiv_2608_19785
