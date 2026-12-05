module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanyi Wang, Yifan Yang, Su Lu, Yanggan Gu,
   Pengkai Wang, Wenjun Wang, Zhaoyi Yan, Congkai Xie, Jianmin Wu, Jialun Cao, Shing-Chi Cheung,
   Hongxia Yang, "Geometry Conflict: Explaining and Controlling Forgetting in LLM Continual
   Post-Training", arXiv:2605.09608 (v1), https://arxiv.org/abs/2605.09608. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Gaussian.Basic

import PaperLib.MeasureTheory.OptimalTransport.GaussianBures

/-!
# Task Covariance Geometry, Bures–Wasserstein Conflict, and Compatibility Signals

Formalizes the task-geometry definitions and compatibility diagnostics of Wang et al.,
*Geometry Conflict: Explaining and Controlling Forgetting in LLM Continual Post-Training*
(`arXiv:2605.09608v1`):

- Task parameter updates and regularized covariance matrices `C_i = Δ_iᵀ Δ_i + λ I`;
- Shared-basis projected covariance geometries `B_i = Qᵀ C_i Q` and truncated-SVD projections;
- Squared Bures–Wasserstein distance `d_B^2(A, B)` via `TauCeti.gaussianWassersteinSq 0 0 A B`,
  normalized pairwise geometry conflict `γ_{ij}`, layer-wise geometry conflict `g`, and the
  sigmoid conflict gate `α`;
- Auxiliary analysis diagnostics (update norm, subspace alignment ratio, gradient cosine).

## Main declarations

- `Papers.arxiv_2605_09608.taskUpdate`, `Papers.arxiv_2605_09608.taskCovariance`,
  `Papers.arxiv_2605_09608.projectedGeometry`,
  `Papers.arxiv_2605_09608.svdProjectedGeometry`.
- `Papers.arxiv_2605_09608.buresDistSq`, `Papers.arxiv_2605_09608.geometryConflict`,
  `Papers.arxiv_2605_09608.layerGeometryConflict`, `Papers.arxiv_2605_09608.conflictGate`.
- `Papers.arxiv_2605_09608.updateNorm`, `Papers.arxiv_2605_09608.subspaceAlignmentRatio`,
  `Papers.arxiv_2605_09608.symSubspaceAlignmentRatio`,
  `Papers.arxiv_2605_09608.gradCosineSimilarity`.

## Source correspondence

- `main.tex` (`arXiv:2605.09608v1`), Section 2.1–2.2,
  Section 4.1, Appendix B
  (`\label{app:algorithm}`, Algorithm 1 `\label{alg:rcwm_impl}`), and Appendix E.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_09608

open scoped Matrix MatrixOrder InnerProductSpace RealInnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Task Updates and Regularized Covariance Geometry -/

section CovarianceGeometry

/-- Task-specific parameter update `Δ_t = θ_t - θ_{pre}` relative to a pretrained model. -/
def taskUpdate {E : Type*} [Sub E] (θ θPre : E) : E := θ - θPre

/-- Definitional expansion of `taskUpdate`. -/
lemma taskUpdate_def {E : Type*} [Sub E] (θ θPre : E) : taskUpdate θ θPre = θ - θPre := rfl

@[simp, grind =]
lemma taskUpdate_self {E : Type*} [AddGroup E] (θ : E) : taskUpdate θ θ = 0 := sub_self θ

/-- Regularized task covariance geometry `C_i = Δ_iᵀ Δ_i + λ I` for a layer update matrix `Δ_i`
and regularization parameter `λ`. -/
def taskCovariance {dOut dIn : Type*} [Fintype dOut] [DecidableEq dIn]
    (Δ : Matrix dOut dIn ℝ) (lam : ℝ) : Matrix dIn dIn ℝ :=
  Δᵀ * Δ + lam • (1 : Matrix dIn dIn ℝ)

/-- Definitional expansion of `taskCovariance`. -/
lemma taskCovariance_def {dOut dIn : Type*} [Fintype dOut] [DecidableEq dIn]
    (Δ : Matrix dOut dIn ℝ) (lam : ℝ) :
    taskCovariance Δ lam = Δᵀ * Δ + lam • (1 : Matrix dIn dIn ℝ) := rfl

/-- The regularized task covariance `taskCovariance Δ lam` is symmetric. -/
lemma isSymm_taskCovariance {dOut dIn : Type*} [Fintype dOut] [DecidableEq dIn]
    (Δ : Matrix dOut dIn ℝ) (lam : ℝ) : (taskCovariance Δ lam).IsSymm := by
  rw [taskCovariance_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_smul, Matrix.transpose_one]

/-- The regularized task covariance is positive semidefinite whenever `0 ≤ lam`. -/
lemma posSemidef_taskCovariance {dOut dIn : Type*} [Fintype dOut] [Finite dIn] [DecidableEq dIn]
    (Δ : Matrix dOut dIn ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    (taskCovariance Δ lam).PosSemidef := by
  rw [taskCovariance_def]
  have hgram : (Δᵀ * Δ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self Δ
  exact hgram.add (Matrix.PosSemidef.one.smul hlam)

/-- The regularized task covariance is positive definite whenever `0 < lam`. -/
lemma posDef_taskCovariance {dOut dIn : Type*} [Fintype dOut] [Finite dIn] [DecidableEq dIn]
    (Δ : Matrix dOut dIn ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (taskCovariance Δ lam).PosDef := by
  rw [taskCovariance_def]
  have hgram : (Δᵀ * Δ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self Δ
  exact Matrix.PosDef.posSemidef_add hgram (Matrix.PosDef.one.smul hlam)

/-- Shared-basis projected covariance geometry `B_i = Qᵀ C_i Q`. -/
def projectedGeometry {dIn r : Type*} [Fintype dIn]
    (C : Matrix dIn dIn ℝ) (Q : Matrix dIn r ℝ) : Matrix r r ℝ :=
  Qᵀ * C * Q

/-- Definitional expansion of `projectedGeometry`. -/
lemma projectedGeometry_def {dIn r : Type*} [Fintype dIn]
    (C : Matrix dIn dIn ℝ) (Q : Matrix dIn r ℝ) :
    projectedGeometry C Q = Qᵀ * C * Q := rfl

/-- The projected geometry `Qᵀ C Q` is symmetric whenever `C` is symmetric. -/
lemma isSymm_projectedGeometry {dIn r : Type*} [Fintype dIn]
    {C : Matrix dIn dIn ℝ} (hC : C.IsSymm) (Q : Matrix dIn r ℝ) :
    (projectedGeometry C Q).IsSymm := by
  rw [projectedGeometry_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hC.eq, Matrix.mul_assoc]

/-- The projected geometry `Qᵀ C Q` is positive semidefinite whenever `C` is positive
semidefinite. -/
lemma posSemidef_projectedGeometry {dIn r : Type*} [Fintype dIn] [Finite r]
    {C : Matrix dIn dIn ℝ} (hC : C.PosSemidef) (Q : Matrix dIn r ℝ) :
    (projectedGeometry C Q).PosSemidef := by
  rw [projectedGeometry_def]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hC.conjTranspose_mul_mul_same Q

/-- An isometry matrix `Q` with orthonormal columns (`Qᵀ * Q = 1`) has injective `mulVec`. -/
lemma injective_mulVec_of_transpose_mul_self {dIn r : Type*} [Fintype dIn] [Fintype r]
    [DecidableEq r] {Q : Matrix dIn r ℝ} (hQ : Qᵀ * Q = 1) : Function.Injective Q.mulVec := by
  intro x y hxy
  have h := congrArg (Qᵀ *ᵥ ·) hxy
  simpa only [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec] using h

/-- The projected geometry `Qᵀ C Q` is positive definite whenever `C` is positive definite and `Q`
has orthonormal columns (`Qᵀ * Q = 1`). -/
lemma posDef_projectedGeometry {dIn r : Type*} [Fintype dIn] [Finite r] [DecidableEq r]
    {C : Matrix dIn dIn ℝ} (hC : C.PosDef) {Q : Matrix dIn r ℝ} (hQ : Qᵀ * Q = 1) :
    (projectedGeometry C Q).PosDef := by
  let : Fintype r := Fintype.ofFinite r
  rw [projectedGeometry_def]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hC.conjTranspose_mul_mul_same (injective_mulVec_of_transpose_mul_self hQ)

/-- Regularized projected covariance geometry `Qᵀ V diag(S^2) Vᵀ Q + λ I` constructed from a
right-singular basis `V`, singular values `S`, and shared orthonormal basis `Q`. -/
def svdProjectedGeometry {dIn r k : Type*} [Fintype dIn] [Fintype k] [DecidableEq k]
    [DecidableEq r] (Q : Matrix dIn r ℝ) (V : Matrix dIn k ℝ) (S : k → ℝ) (lam : ℝ) :
    Matrix r r ℝ :=
  Qᵀ * V * Matrix.diagonal (fun j ↦ (S j) ^ 2) * Vᵀ * Q + lam • (1 : Matrix r r ℝ)

/-- Definitional expansion of `svdProjectedGeometry`. -/
lemma svdProjectedGeometry_def {dIn r k : Type*} [Fintype dIn] [Fintype k] [DecidableEq k]
    [DecidableEq r] (Q : Matrix dIn r ℝ) (V : Matrix dIn k ℝ) (S : k → ℝ) (lam : ℝ) :
    svdProjectedGeometry Q V S lam =
      Qᵀ * V * Matrix.diagonal (fun j ↦ (S j) ^ 2) * Vᵀ * Q + lam • (1 : Matrix r r ℝ) := rfl

/-- The truncated-SVD projected geometry is positive semidefinite for `0 ≤ lam`. -/
lemma posSemidef_svdProjectedGeometry {dIn r k : Type*} [Fintype dIn] [Fintype k] [Finite r]
    [DecidableEq k] [DecidableEq r] (Q : Matrix dIn r ℝ) (V : Matrix dIn k ℝ) (S : k → ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    (svdProjectedGeometry Q V S lam).PosSemidef := by
  rw [svdProjectedGeometry_def]
  have hdiag : (Matrix.diagonal (fun j ↦ (S j) ^ 2)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun j ↦ sq_nonneg (S j)
  have hconj : ((Vᵀ * Q)ᴴ * Matrix.diagonal (fun j ↦ (S j) ^ 2) * (Vᵀ * Q)).PosSemidef :=
    hdiag.conjTranspose_mul_mul_same (Vᵀ * Q)
  have heq : (Vᵀ * Q)ᴴ * Matrix.diagonal (fun j ↦ (S j) ^ 2) * (Vᵀ * Q) =
      Qᵀ * V * Matrix.diagonal (fun j ↦ (S j) ^ 2) * Vᵀ * Q := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
  rw [← heq]
  exact hconj.add (Matrix.PosSemidef.one.smul hlam)

/-- The truncated-SVD projected geometry is positive definite for `0 < lam`. -/
lemma posDef_svdProjectedGeometry {dIn r k : Type*} [Fintype dIn] [Fintype k] [Finite r]
    [DecidableEq k] [DecidableEq r] (Q : Matrix dIn r ℝ) (V : Matrix dIn k ℝ) (S : k → ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    (svdProjectedGeometry Q V S lam).PosDef := by
  rw [svdProjectedGeometry_def]
  have hdiag : (Matrix.diagonal (fun j ↦ (S j) ^ 2)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun j ↦ sq_nonneg (S j)
  have hconj : ((Vᵀ * Q)ᴴ * Matrix.diagonal (fun j ↦ (S j) ^ 2) * (Vᵀ * Q)).PosSemidef :=
    hdiag.conjTranspose_mul_mul_same (Vᵀ * Q)
  have heq : (Vᵀ * Q)ᴴ * Matrix.diagonal (fun j ↦ (S j) ^ 2) * (Vᵀ * Q) =
      Qᵀ * V * Matrix.diagonal (fun j ↦ (S j) ^ 2) * Vᵀ * Q := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
  rw [← heq]
  exact Matrix.PosDef.posSemidef_add hconj (Matrix.PosDef.one.smul hlam)

end CovarianceGeometry

/-! ### 2. Bures–Wasserstein Distance, Geometry Conflict, and Conflict Gate -/

section BuresAndConflict

/-- Squared Bures–Wasserstein distance
`d_B^2(A, B) = tr(A) + tr(B) - 2 tr((A^{1/2} B A^{1/2})^{1/2})`
defined via `TauCeti.gaussianWassersteinSq 0 0 A B`. -/
def buresDistSq {r : Type*} [Fintype r] [DecidableEq r] (A B : Matrix r r ℝ) : ℝ :=
  TauCeti.gaussianWassersteinSq 0 0 A B

/-- Unfolded Bures–Wasserstein trace formula matching the paper's definition. -/
lemma buresDistSq_def {r : Type*} [Fintype r] [DecidableEq r] (A B : Matrix r r ℝ) :
    buresDistSq A B =
      A.trace + B.trace - 2 * (CFC.sqrt (CFC.sqrt A * B * CFC.sqrt A)).trace := by
  rw [buresDistSq, TauCeti.gaussianWassersteinSq_def]
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_add]

/-- Nonnegativity of `buresDistSq` on positive semidefinite matrices. -/
lemma buresDistSq_nonneg {r : Type*} [Fintype r] [DecidableEq r]
    {A B : Matrix r r ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ buresDistSq A B :=
  MeasureTheory.gaussianWassersteinSq_nonneg_of_posSemidef hA hB 0 0

/-- Symmetry of `buresDistSq` on positive semidefinite matrices. -/
lemma buresDistSq_comm {r : Type*} [Fintype r] [DecidableEq r]
    {A B : Matrix r r ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    buresDistSq A B = buresDistSq B A :=
  MeasureTheory.gaussianWassersteinSq_comm hA hB 0 0

/-- `buresDistSq A A = 0` for any positive semidefinite matrix `A`. -/
@[simp, grind =]
lemma buresDistSq_self {r : Type*} [Fintype r] [DecidableEq r]
    {A : Matrix r r ℝ} (hA : A.PosSemidef) : buresDistSq A A = 0 :=
  MeasureTheory.gaussianWassersteinSq_self hA 0

/-- Separation of `buresDistSq` on positive semidefinite matrices: `d_B^2(A, B) = 0 ↔ A = B`. -/
lemma buresDistSq_eq_zero_iff {r : Type*} [Fintype r] [DecidableEq r]
    {A B : Matrix r r ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    buresDistSq A B = 0 ↔ A = B := by
  constructor
  · intro hzero
    have hw : TauCeti.wassersteinEDist 2
        (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ r) A)
        (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ r) B) ^ (2 : ℝ) = 0 := by
      rw [MeasureTheory.wassersteinEDist_two_multivariateGaussian_rpow_two_of_posSemidef hA hB,
        show TauCeti.gaussianWassersteinSq 0 0 A B = buresDistSq A B from rfl, hzero,
        ENNReal.ofReal_zero]
    have hw0 : TauCeti.wassersteinEDist 2
        (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ r) A)
        (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ r) B) = 0 :=
      (ENNReal.rpow_eq_zero_iff.mp hw).elim And.left fun h ↦ by norm_num at h
    have hlaw : ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ r) A =
        ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ r) B :=
      TauCeti.eq_of_wassersteinEDist_eq_zero two_ne_zero _ _ hw0
    have hcov := congrArg TauCeti.covMatrix hlaw
    simpa only [TauCeti.Probability.covMatrix_multivariateGaussian _ hA,
      TauCeti.Probability.covMatrix_multivariateGaussian _ hB] using hcov
  · rintro rfl
    exact buresDistSq_self hA

/-- Upper bound `d_B^2(A, B) ≤ tr(A) + tr(B)` for arbitrary square matrices. -/
lemma buresDistSq_le_trace_add {r : Type*} [Fintype r] [DecidableEq r]
    (A B : Matrix r r ℝ) : buresDistSq A B ≤ A.trace + B.trace := by
  rw [buresDistSq_def]
  have hsqrt : (CFC.sqrt (CFC.sqrt A * B * CFC.sqrt A)).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  linarith [hsqrt.trace_nonneg]

/-- Normalized pairwise geometry conflict
`γ_{ij} = d_B^2(A, B) / (tr(A) + tr(B) + ε)`. -/
def geometryConflict {r : Type*} [Fintype r] [DecidableEq r]
    (A B : Matrix r r ℝ) (eps : ℝ) : ℝ :=
  buresDistSq A B / (A.trace + B.trace + eps)

/-- Definitional expansion of `geometryConflict`. -/
lemma geometryConflict_def {r : Type*} [Fintype r] [DecidableEq r]
    (A B : Matrix r r ℝ) (eps : ℝ) :
    geometryConflict A B eps = buresDistSq A B / (A.trace + B.trace + eps) := rfl

/-- Pairwise geometry conflict is nonnegative for PSD matrices and `0 ≤ eps`. -/
lemma geometryConflict_nonneg {r : Type*} [Fintype r] [DecidableEq r]
    {A B : Matrix r r ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) {eps : ℝ} (heps : 0 ≤ eps) :
    0 ≤ geometryConflict A B eps := by
  rw [geometryConflict_def]
  exact div_nonneg (buresDistSq_nonneg hA hB) (by linarith [hA.trace_nonneg, hB.trace_nonneg])

/-- Pairwise geometry conflict is strictly bounded by `1` for PSD matrices and `0 < eps`. -/
lemma geometryConflict_lt_one {r : Type*} [Fintype r] [DecidableEq r]
    {A B : Matrix r r ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) {eps : ℝ} (heps : 0 < eps) :
    geometryConflict A B eps < 1 := by
  rw [geometryConflict_def, div_lt_one (by linarith [hA.trace_nonneg, hB.trace_nonneg])]
  linarith [buresDistSq_le_trace_add A B]

/-- Symmetry of pairwise geometry conflict on positive semidefinite matrices. -/
lemma geometryConflict_comm {r : Type*} [Fintype r] [DecidableEq r]
    {A B : Matrix r r ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) (eps : ℝ) :
    geometryConflict A B eps = geometryConflict B A eps := by
  rw [geometryConflict_def, geometryConflict_def, buresDistSq_comm hA hB, add_comm A.trace B.trace]

/-- Self-conflict vanishes for any positive semidefinite matrix. -/
@[simp, grind =]
lemma geometryConflict_self {r : Type*} [Fintype r] [DecidableEq r]
    {A : Matrix r r ℝ} (hA : A.PosSemidef) (eps : ℝ) :
    geometryConflict A A eps = 0 := by
  rw [geometryConflict_def, buresDistSq_self hA, zero_div]

/-- Exact recovery of `buresDistSq` from normalized conflict when the denominator is positive. -/
lemma geometryConflict_mul_denom {r : Type*} [Fintype r] [DecidableEq r]
    {A B : Matrix r r ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) {eps : ℝ} (heps : 0 < eps) :
    geometryConflict A B eps * (A.trace + B.trace + eps) = buresDistSq A B := by
  rw [geometryConflict_def, div_mul_cancel₀]
  linarith [hA.trace_nonneg, hB.trace_nonneg]

/-- Layer-wise aggregated geometry conflict `g = ∑_{i < j} w_{ij} γ_{ij}` across `m` active
tasks. -/
def layerGeometryConflict {m : ℕ} {r : Type*} [Fintype r] [DecidableEq r]
    (B : Fin m → Matrix r r ℝ) (w : Fin m → Fin m → ℝ) (eps : ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, w i j * geometryConflict (B i) (B j) eps

/-- Definitional expansion of `layerGeometryConflict`. -/
lemma layerGeometryConflict_def {m : ℕ} {r : Type*} [Fintype r] [DecidableEq r]
    (B : Fin m → Matrix r r ℝ) (w : Fin m → Fin m → ℝ) (eps : ℝ) :
    layerGeometryConflict B w eps =
      ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, w i j * geometryConflict (B i) (B j) eps := rfl

/-- When `m ≤ 1`, there are no pairs `i < j`, so `layerGeometryConflict` vanishes. -/
lemma layerGeometryConflict_eq_zero_of_le_one {m : ℕ} (hm : m ≤ 1) {r : Type*} [Fintype r]
    [DecidableEq r] (B : Fin m → Matrix r r ℝ) (w : Fin m → Fin m → ℝ) (eps : ℝ) :
    layerGeometryConflict B w eps = 0 := by
  rw [layerGeometryConflict_def]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j hj
  rw [Finset.mem_Ioi] at hj
  omega

/-- Layer-wise geometry conflict is nonnegative when weights are nonnegative and `0 ≤ eps`. -/
lemma layerGeometryConflict_nonneg {m : ℕ} {r : Type*} [Fintype r] [DecidableEq r]
    {B : Fin m → Matrix r r ℝ} (hB : ∀ i, (B i).PosSemidef)
    {w : Fin m → Fin m → ℝ} (hw : ∀ i j, i < j → 0 ≤ w i j)
    {eps : ℝ} (heps : 0 ≤ eps) :
    0 ≤ layerGeometryConflict B w eps := by
  rw [layerGeometryConflict_def]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j hj ↦ ?_
  exact mul_nonneg (hw i j (Finset.mem_Ioi.mp hj))
    (geometryConflict_nonneg (hB i) (hB j) heps)

/-- Layer-wise geometry conflict is strictly less than `1` when pairwise weights are nonnegative,
sum to `1`, and `0 < eps`. -/
lemma layerGeometryConflict_lt_one {m : ℕ} {r : Type*} [Fintype r] [DecidableEq r]
    {B : Fin m → Matrix r r ℝ} (hB : ∀ i, (B i).PosSemidef)
    {w : Fin m → Fin m → ℝ} (hw : ∀ i j, i < j → 0 ≤ w i j)
    (hwSum : ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, w i j = 1)
    {eps : ℝ} (heps : 0 < eps) :
    layerGeometryConflict B w eps < 1 := by
  rw [layerGeometryConflict_def, ← hwSum]
  have hle : ∀ i : Fin m, ∀ j ∈ Finset.Ioi i,
      w i j * geometryConflict (B i) (B j) eps ≤ w i j := fun i j hj ↦ by
    have hlt := (geometryConflict_lt_one (hB i) (hB j) heps).le
    calc w i j * geometryConflict (B i) (B j) eps ≤ w i j * 1 :=
          mul_le_mul_of_nonneg_left hlt (hw i j (Finset.mem_Ioi.mp hj))
      _ = w i j := mul_one _
  have hpos_pair : ∃ i₀ : Fin m, ∃ j₀ ∈ Finset.Ioi i₀, 0 < w i₀ j₀ := by
    by_contra hnot
    push Not at hnot
    have hzero : ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, w i j = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦
        le_antisymm (hnot i j hj) (hw i j (Finset.mem_Ioi.mp hj))
    linarith
  obtain ⟨i₀, j₀, hj₀, hwij₀⟩ := hpos_pair
  refine Finset.sum_lt_sum (fun i _ ↦ Finset.sum_le_sum fun j hj ↦ hle i j hj)
    ⟨i₀, Finset.mem_univ i₀, Finset.sum_lt_sum (fun j hj ↦ hle i₀ j hj) ⟨j₀, hj₀, ?_⟩⟩
  have hlt := geometryConflict_lt_one (hB i₀) (hB j₀) heps
  nlinarith

/-- Layer-wise conflict gate `α = α_min + (α_max - α_min) * σ(κ * (g - τ))`. -/
def conflictGate (αMin αMax kappa tau g : ℝ) : ℝ :=
  αMin + (αMax - αMin) * Real.sigmoid (kappa * (g - tau))

/-- Definitional expansion of `conflictGate`. -/
lemma conflictGate_def (αMin αMax kappa tau g : ℝ) :
    conflictGate αMin αMax kappa tau g =
      αMin + (αMax - αMin) * Real.sigmoid (kappa * (g - tau)) := rfl

/-- The conflict gate lies in `[α_min, α_max]` whenever `α_min ≤ α_max`. -/
lemma conflictGate_mem_Icc {αMin αMax : ℝ} (hα : αMin ≤ αMax) (kappa tau g : ℝ) :
    conflictGate αMin αMax kappa tau g ∈ Set.Icc αMin αMax := by
  rw [conflictGate_def]
  have hs0 : 0 ≤ Real.sigmoid (kappa * (g - tau)) := Real.sigmoid_nonneg _
  have hs1 : Real.sigmoid (kappa * (g - tau)) ≤ 1 := Real.sigmoid_le_one _
  have hdiff : 0 ≤ αMax - αMin := sub_nonneg.mpr hα
  constructor
  · linarith [mul_nonneg hdiff hs0]
  · nlinarith

/-- Nonnegativity of `conflictGate` when `0 ≤ α_min ≤ α_max`. -/
lemma conflictGate_nonneg {αMin αMax : ℝ} (h0 : 0 ≤ αMin) (hα : αMin ≤ αMax)
    (kappa tau g : ℝ) : 0 ≤ conflictGate αMin αMax kappa tau g :=
  h0.trans (conflictGate_mem_Icc hα kappa tau g).1

/-- Upper bound `conflictGate ≤ 1` when `α_min ≤ α_max ≤ 1`. -/
lemma conflictGate_le_one {αMin αMax : ℝ} (hα : αMin ≤ αMax) (h1 : αMax ≤ 1)
    (kappa tau g : ℝ) : conflictGate αMin αMax kappa tau g ≤ 1 :=
  (conflictGate_mem_Icc hα kappa tau g).2.trans h1

/-- Nonnegativity of `1 - conflictGate` when `α_min ≤ α_max ≤ 1`. -/
lemma one_sub_conflictGate_nonneg {αMin αMax : ℝ} (hα : αMin ≤ αMax) (h1 : αMax ≤ 1)
    (kappa tau g : ℝ) : 0 ≤ 1 - conflictGate αMin αMax kappa tau g :=
  sub_nonneg.mpr (conflictGate_le_one hα h1 kappa tau g)

/-- Low-conflict regime: if `g ≤ τ` and `0 ≤ κ`, then the gate stays at or below the midpoint
`(α_min + α_max) / 2`. -/
lemma conflictGate_le_mid_of_le {αMin αMax kappa tau g : ℝ} (hα : αMin ≤ αMax)
    (hκ : 0 ≤ kappa) (hg : g ≤ tau) :
    conflictGate αMin αMax kappa tau g ≤ (αMin + αMax) / 2 := by
  rw [conflictGate_def]
  have harg : kappa * (g - tau) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hκ (sub_nonpos.mpr hg)
  have hsig : Real.sigmoid (kappa * (g - tau)) ≤ 2⁻¹ := by
    simpa only [Real.sigmoid_zero] using Real.sigmoid_le harg
  have hdiff : 0 ≤ αMax - αMin := sub_nonneg.mpr hα
  linarith [mul_le_mul_of_nonneg_left hsig hdiff]

/-- High-conflict regime: if `τ ≤ g` and `0 ≤ κ`, then the gate stays at or above the midpoint
`(α_min + α_max) / 2`. -/
lemma mid_le_conflictGate_of_ge {αMin αMax kappa tau g : ℝ} (hα : αMin ≤ αMax)
    (hκ : 0 ≤ kappa) (hg : tau ≤ g) :
    (αMin + αMax) / 2 ≤ conflictGate αMin αMax kappa tau g := by
  rw [conflictGate_def]
  have harg : 0 ≤ kappa * (g - tau) := mul_nonneg hκ (sub_nonneg.mpr hg)
  have hsig : 2⁻¹ ≤ Real.sigmoid (kappa * (g - tau)) := by
    simpa only [Real.sigmoid_zero] using Real.sigmoid_le harg
  have hdiff : 0 ≤ αMax - αMin := sub_nonneg.mpr hα
  linarith [mul_le_mul_of_nonneg_left hsig hdiff]

end BuresAndConflict

/-! ### 3. Auxiliary Analysis Diagnostics (Update Norm, SAR, Gradient Cosine) -/

section AuxiliaryDiagnostics

/-- Frobenius norm across layers: `n_t = (∑_l ‖Δ^{(l)}‖_F^2)^{1/2}`. -/
def updateNorm {Λ : Type*} [Fintype Λ] {dOut dIn : Λ → Type*}
    [∀ l, Fintype (dOut l)] [∀ l, Fintype (dIn l)]
    (Δ : ∀ l, Matrix (dOut l) (dIn l) ℝ) : ℝ :=
  Real.sqrt (∑ l : Λ, ‖Δ l‖ ^ 2)

/-- Definitional expansion of `updateNorm`. -/
lemma updateNorm_def {Λ : Type*} [Fintype Λ] {dOut dIn : Λ → Type*}
    [∀ l, Fintype (dOut l)] [∀ l, Fintype (dIn l)]
    (Δ : ∀ l, Matrix (dOut l) (dIn l) ℝ) :
    updateNorm Δ = Real.sqrt (∑ l : Λ, ‖Δ l‖ ^ 2) := rfl

/-- Nonnegativity of `updateNorm`. -/
lemma updateNorm_nonneg {Λ : Type*} [Fintype Λ] {dOut dIn : Λ → Type*}
    [∀ l, Fintype (dOut l)] [∀ l, Fintype (dIn l)]
    (Δ : ∀ l, Matrix (dOut l) (dIn l) ℝ) : 0 ≤ updateNorm Δ :=
  Real.sqrt_nonneg _

/-- Squared identity `(updateNorm Δ)^2 = ∑_l ‖Δ^{(l)}‖_F^2`. -/
lemma updateNorm_sq {Λ : Type*} [Fintype Λ] {dOut dIn : Λ → Type*}
    [∀ l, Fintype (dOut l)] [∀ l, Fintype (dIn l)]
    (Δ : ∀ l, Matrix (dOut l) (dIn l) ℝ) :
    updateNorm Δ ^ 2 = ∑ l : Λ, ‖Δ l‖ ^ 2 := by
  rw [updateNorm_def, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

/-- Orthogonal column projection does not increase Frobenius norm: if `Vᵀ * V = 1`, then
`‖Δ * V‖_F ≤ ‖Δ‖_F`. -/
lemma frobenius_norm_mul_le_of_isometry {dOut dIn k : Type*} [Fintype dOut] [Fintype dIn]
    [Fintype k] [DecidableEq k]
    (Δ : Matrix dOut dIn ℝ) {V : Matrix dIn k ℝ} (hV : Vᵀ * V = 1) :
    ‖Δ * V‖ ≤ ‖Δ‖ := by
  classical
  have hsq : ∀ A : Matrix dOut dIn ℝ, ‖A‖ ^ 2 = (A * Aᵀ).trace := fun A ↦ by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.trace_mul_comm]
  have hsqV : ‖Δ * V‖ ^ 2 = (Δ * (V * Vᵀ) * Δᵀ).trace := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.trace_mul_comm, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have hP_symm : (V * Vᵀ)ᵀ = V * Vᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hP_idem : (V * Vᵀ) * (V * Vᵀ) = V * Vᵀ := by
    calc (V * Vᵀ) * (V * Vᵀ) = V * (Vᵀ * V) * Vᵀ := by simp only [Matrix.mul_assoc]
      _ = V * Vᵀ := by rw [hV, Matrix.mul_one]
  have hproj : (1 - V * Vᵀ).PosSemidef := by
    have heq : (1 - V * Vᵀ)ᴴ * (1 - V * Vᵀ) = 1 - V * Vᵀ := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
        Matrix.transpose_one, hP_symm, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
        hP_idem]
      simp only [Matrix.one_mul, Matrix.mul_one]
      abel
    rw [← heq]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hquad : (Δ * (1 - V * Vᵀ) * Δᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hproj.mul_mul_conjTranspose_same Δ
  have hdiff : ‖Δ‖ ^ 2 - ‖Δ * V‖ ^ 2 = (Δ * (1 - V * Vᵀ) * Δᵀ).trace := by
    rw [hsq, hsqV, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.trace_sub]
  have hle : ‖Δ * V‖ ^ 2 ≤ ‖Δ‖ ^ 2 := by linarith [hquad.trace_nonneg]
  exact le_of_sq_le_sq hle (norm_nonneg Δ)

/-- Directed subspace alignment ratio `SAR_{i → j} = ‖Δ_i V_j‖_F / (‖Δ_i‖_F + ε)`. -/
def subspaceAlignmentRatio {dOut dIn k : Type*} [Fintype dOut] [Fintype dIn] [Fintype k]
    (Δ : Matrix dOut dIn ℝ) (V : Matrix dIn k ℝ) (eps : ℝ) : ℝ :=
  ‖Δ * V‖ / (‖Δ‖ + eps)

/-- Definitional expansion of `subspaceAlignmentRatio`. -/
lemma subspaceAlignmentRatio_def {dOut dIn k : Type*} [Fintype dOut] [Fintype dIn] [Fintype k]
    (Δ : Matrix dOut dIn ℝ) (V : Matrix dIn k ℝ) (eps : ℝ) :
    subspaceAlignmentRatio Δ V eps = ‖Δ * V‖ / (‖Δ‖ + eps) := rfl

/-- Directed SAR is nonnegative whenever `0 ≤ eps`. -/
lemma subspaceAlignmentRatio_nonneg {dOut dIn k : Type*} [Fintype dOut] [Fintype dIn] [Fintype k]
    (Δ : Matrix dOut dIn ℝ) (V : Matrix dIn k ℝ) {eps : ℝ} (heps : 0 ≤ eps) :
    0 ≤ subspaceAlignmentRatio Δ V eps := by
  rw [subspaceAlignmentRatio_def]
  exact div_nonneg (norm_nonneg _) (by linarith [norm_nonneg Δ])

/-- Directed SAR is at most `1` when `V` has orthonormal columns (`Vᵀ * V = 1`) and `0 ≤ eps`. -/
lemma subspaceAlignmentRatio_le_one {dOut dIn k : Type*} [Fintype dOut] [Fintype dIn] [Fintype k]
    [DecidableEq k] (Δ : Matrix dOut dIn ℝ) {V : Matrix dIn k ℝ}
    (hV : Vᵀ * V = 1) {eps : ℝ} (heps : 0 ≤ eps) :
    subspaceAlignmentRatio Δ V eps ≤ 1 := by
  rw [subspaceAlignmentRatio_def]
  have hnorm : ‖Δ * V‖ ≤ ‖Δ‖ := frobenius_norm_mul_le_of_isometry Δ hV
  have hden : 0 ≤ ‖Δ‖ + eps := by linarith [norm_nonneg Δ]
  exact div_le_one_of_le₀ (by linarith) hden

/-- Symmetric subspace alignment ratio `SAR_{ij} = (SAR_{i → j} + SAR_{j → i}) / 2`. -/
def symSubspaceAlignmentRatio {dOut dIn k₁ k₂ : Type*} [Fintype dOut] [Fintype dIn]
    [Fintype k₁] [Fintype k₂]
    (Δ₁ Δ₂ : Matrix dOut dIn ℝ) (V₁ : Matrix dIn k₁ ℝ) (V₂ : Matrix dIn k₂ ℝ) (eps : ℝ) : ℝ :=
  (subspaceAlignmentRatio Δ₁ V₂ eps + subspaceAlignmentRatio Δ₂ V₁ eps) / 2

/-- Definitional expansion of `symSubspaceAlignmentRatio`. -/
lemma symSubspaceAlignmentRatio_def {dOut dIn k₁ k₂ : Type*} [Fintype dOut] [Fintype dIn]
    [Fintype k₁] [Fintype k₂]
    (Δ₁ Δ₂ : Matrix dOut dIn ℝ) (V₁ : Matrix dIn k₁ ℝ) (V₂ : Matrix dIn k₂ ℝ) (eps : ℝ) :
    symSubspaceAlignmentRatio Δ₁ Δ₂ V₁ V₂ eps =
      (subspaceAlignmentRatio Δ₁ V₂ eps + subspaceAlignmentRatio Δ₂ V₁ eps) / 2 := rfl

/-- Symmetric SAR is symmetric in the two tasks. -/
lemma symSubspaceAlignmentRatio_comm {dOut dIn k₁ k₂ : Type*} [Fintype dOut] [Fintype dIn]
    [Fintype k₁] [Fintype k₂]
    (Δ₁ Δ₂ : Matrix dOut dIn ℝ) (V₁ : Matrix dIn k₁ ℝ) (V₂ : Matrix dIn k₂ ℝ) (eps : ℝ) :
    symSubspaceAlignmentRatio Δ₁ Δ₂ V₁ V₂ eps =
      symSubspaceAlignmentRatio Δ₂ Δ₁ V₂ V₁ eps := by
  rw [symSubspaceAlignmentRatio_def, symSubspaceAlignmentRatio_def, add_comm]

/-- Symmetric SAR lies in `[0, 1]` when both subspace bases have orthonormal columns and
`0 ≤ eps`. -/
lemma symSubspaceAlignmentRatio_mem_Icc {dOut dIn k₁ k₂ : Type*} [Fintype dOut] [Fintype dIn]
    [Fintype k₁] [Fintype k₂] [DecidableEq k₁] [DecidableEq k₂]
    (Δ₁ Δ₂ : Matrix dOut dIn ℝ) {V₁ : Matrix dIn k₁ ℝ} {V₂ : Matrix dIn k₂ ℝ}
    (hV₁ : V₁ᵀ * V₁ = 1) (hV₂ : V₂ᵀ * V₂ = 1) {eps : ℝ} (heps : 0 ≤ eps) :
    symSubspaceAlignmentRatio Δ₁ Δ₂ V₁ V₂ eps ∈ Set.Icc 0 1 := by
  rw [symSubspaceAlignmentRatio_def]
  have h1 := subspaceAlignmentRatio_nonneg Δ₁ V₂ heps
  have h2 := subspaceAlignmentRatio_nonneg Δ₂ V₁ heps
  have h3 := subspaceAlignmentRatio_le_one Δ₁ hV₂ heps
  have h4 := subspaceAlignmentRatio_le_one Δ₂ hV₁ heps
  constructor <;> linarith

/-- Regularized gradient cosine similarity `c_{ij} = ⟪g_i, g_j⟫ / (‖g_i‖ * ‖g_j‖ + ε)`. -/
def gradCosineSimilarity {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g₁ g₂ : E) (eps : ℝ) : ℝ :=
  ⟪g₁, g₂⟫_ℝ / (‖g₁‖ * ‖g₂‖ + eps)

/-- Definitional expansion of `gradCosineSimilarity`. -/
lemma gradCosineSimilarity_def {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g₁ g₂ : E) (eps : ℝ) :
    gradCosineSimilarity g₁ g₂ eps = ⟪g₁, g₂⟫_ℝ / (‖g₁‖ * ‖g₂‖ + eps) := rfl

/-- Symmetry of `gradCosineSimilarity`. -/
lemma gradCosineSimilarity_comm {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g₁ g₂ : E) (eps : ℝ) :
    gradCosineSimilarity g₁ g₂ eps = gradCosineSimilarity g₂ g₁ eps := by
  rw [gradCosineSimilarity_def, gradCosineSimilarity_def, real_inner_comm, mul_comm ‖g₁‖ ‖g₂‖]

/-- Cauchy–Schwarz bound `|c_{ij}| ≤ 1` for `0 ≤ eps`. -/
lemma abs_gradCosineSimilarity_le_one {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (g₁ g₂ : E) {eps : ℝ} (heps : 0 ≤ eps) :
    |gradCosineSimilarity g₁ g₂ eps| ≤ 1 := by
  rw [gradCosineSimilarity_def]
  have hden : 0 ≤ ‖g₁‖ * ‖g₂‖ + eps := by positivity
  rw [abs_div, abs_of_nonneg hden]
  exact div_le_one_of_le₀ ((abs_real_inner_le_norm g₁ g₂).trans (by linarith)) hden

end AuxiliaryDiagnostics

end Papers.arxiv_2605_09608

end
end
