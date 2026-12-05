module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Skifstad, Xinyue Annie Yang, Glen
   Chou, "Local Linearity of LLMs Enables Activation Steering via Model-Based Linear Optimal
   Control", arXiv:2604.19018 (v1), https://arxiv.org/abs/2604.19018. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.WeightedNorm
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Papers.arxiv_2604_19018.TrackingBounds

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lyapunov $P$-Norm Contraction, Empirical Linearization Constants, and Normalized Tracking Bounds

Formalization of Section 5.2 (`\label{sec:linearization_tracking_bound}`,
`arxiv_version.tex:399-405`) and Figure 3 (`\label{fig:gemma_tracking_bound}`,
`arxiv_version.tex:350-355`) of Julian Skifstad, Xinyue Annie Yang, and Glen Chou, *"Local
Linearity of LLMs Enables Activation Steering via Model-Based Linear Optimal Control"*
(`arXiv:2604.19018v1`), built directly on `PaperLib.Analysis.Matrix.WeightedNorm`,
`PaperLib.Optimization.Control.DiscreteLyapunov.Stein`, and `TrackingBounds`:

- **Lyapunov $P$-norm and $P$-induced operator norm**:
  `Papers.arxiv_2604_19018.lyapunovNorm` ($\|x\|_P = \sqrt{\langle x, P x \rangle}$ via
  `Matrix.weightedNorm`), Cholesky whitening equivalence
  `Papers.arxiv_2604_19018.lyapunovEquiv`, matrix operator norm
  `Papers.arxiv_2604_19018.lyapunovOpNorm` (via `Matrix.singleMetricStretching`), continuous
  linear map operator norm `Papers.arxiv_2604_19018.lyapunovClmNorm`, norm-equivalence with
  Euclidean `‖·‖`, submultiplicativity, and unit-sphere attainment (`Matrix.l2OpNormMaximizer`).
- **Closed-loop Stein contractivity** (`arxiv_version.tex:404`):
  `Papers.arxiv_2604_19018.alqrClosedLoopMatrix` ($A_k - K_k$),
  `Papers.arxiv_2604_19018.steinLyapunovMatrix` (via `Matrix.steinSeries`), strict
  $P$-operator-norm contraction
  `Papers.arxiv_2604_19018.lyapunovOpNorm_lt_one_of_steinLinearMap_eq` from Stein's equation
  $P - A_{\mathrm{cl}}^\top P A_{\mathrm{cl}} = Q$ ($P, Q \succ 0$), and
  `Papers.arxiv_2604_19018.lyapunovOpNorm_steinSeries_lt_one_of_isSchurStable` for every
  Schur-stable closed-loop matrix.
- **Theorem 4.2 in the Lyapunov $P$-norm**:
  `Papers.arxiv_2604_19018.lyapunovTrackingErrorBound`,
  `Papers.arxiv_2604_19018.lyapunovNorm_stateDeviation_le_trackingErrorBound`,
  `Papers.arxiv_2604_19018.lyapunovNorm_stateDeviation_le_of_contDiff_nhds`,
  `Papers.arxiv_2604_19018.lyapunovNorm_stateDeviation_oneIndexed_le_trackingErrorBound`, and
  exponential closed-loop transition decay
  `Papers.arxiv_2604_19018.lyapunovClmNorm_closedLoopTransition_le_pow`.
- **Empirical quadratic remainder constant & mean activation $P$-norm normalization**:
  `Papers.arxiv_2604_19018.empiricalQuadraticConst`
  ($\hat{L}_i = \frac{2\|\hat{r}_i\|}{\|\delta z_i\|^2}$),
  `Papers.arxiv_2604_19018.lyapunovEmpiricalQuadraticConst`,
  `Papers.arxiv_2604_19018.maxEmpiricalQuadraticConst` ($L_i \approx \max \hat{L}_i$),
  `Papers.arxiv_2604_19018.lyapunovNorm_stateDeviation_le_of_maxEmpiricalConst`,
  `Papers.arxiv_2604_19018.meanActivationLyapunovNorm`, and normalized tracking inequalities
  `Papers.arxiv_2604_19018.normalizedLyapunovTrackingError_le` and
  `Papers.arxiv_2604_19018.normalizedLyapunovTrackingError_le_of_maxEmpiricalConst` (Figure 3).

## Main declarations

- `Papers.arxiv_2604_19018.lyapunovNorm`, `Papers.arxiv_2604_19018.lyapunovEquiv`,
  `Papers.arxiv_2604_19018.lyapunovOpNorm`, `Papers.arxiv_2604_19018.lyapunovClmNorm`,
  `Papers.arxiv_2604_19018.lyapunovClmNorm_toEuclideanCLM`,
  `Papers.arxiv_2604_19018.exists_unit_lyapunovNorm_attaining`,
  `Papers.arxiv_2604_19018.exists_norm_equiv_lyapunovNorm`.
- `Papers.arxiv_2604_19018.alqrClosedLoopMatrix`,
  `Papers.arxiv_2604_19018.steinLyapunovMatrix`,
  `Papers.arxiv_2604_19018.lyapunovOpNorm_lt_one_of_steinLinearMap_eq`,
  `Papers.arxiv_2604_19018.lyapunovOpNorm_steinSeries_lt_one_of_isSchurStable`.
- `Papers.arxiv_2604_19018.lyapunovTrackingErrorBound`,
  `Papers.arxiv_2604_19018.lyapunovNorm_stateDeviation_le_trackingErrorBound`,
  `Papers.arxiv_2604_19018.lyapunovNorm_stateDeviation_le_of_contDiff_nhds`,
  `Papers.arxiv_2604_19018.lyapunovNorm_stateDeviation_oneIndexed_le_trackingErrorBound`,
  `Papers.arxiv_2604_19018.lyapunovClmNorm_closedLoopTransition_le_pow`.
- `Papers.arxiv_2604_19018.empiricalQuadraticConst`,
  `Papers.arxiv_2604_19018.norm_layerRemainder_le_empiricalQuadraticConst`,
  `Papers.arxiv_2604_19018.lyapunovEmpiricalQuadraticConst`,
  `Papers.arxiv_2604_19018.lyapunovNorm_layerRemainder_le_empiricalConst`,
  `Papers.arxiv_2604_19018.maxEmpiricalQuadraticConst`,
  `Papers.arxiv_2604_19018.norm_layerRemainder_le_of_mem_maxEmpiricalConst`,
  `Papers.arxiv_2604_19018.lyapunovNorm_layerRemainder_le_of_mem_maxEmpiricalConst`,
  `Papers.arxiv_2604_19018.meanActivationLyapunovNorm`,
  `Papers.arxiv_2604_19018.normalizedLyapunovTrackingError`,
  `Papers.arxiv_2604_19018.normalizedLyapunovTrackingErrorBound`,
  `Papers.arxiv_2604_19018.normalizedLyapunovTrackingError_le`,
  `Papers.arxiv_2604_19018.lyapunovNorm_stateDeviation_le_of_maxEmpiricalConst`,
  `Papers.arxiv_2604_19018.normalizedLyapunovTrackingError_le_of_maxEmpiricalConst`.

## Source correspondence

- `arxiv_version.tex`, Section 5.2
  (`\label{sec:linearization_tracking_bound}`, `arxiv_version.tex:399-405`), Section 4.3
  (`arxiv_version.tex:336,348`), and Figure 3 (`\label{fig:gemma_tracking_bound}`,
  `arxiv_version.tex:350-355`).

## Formalization Notes

None in Section 5.2 (note that when normalizing Theorem 4.2 by mean activation $P$-norm as in
Figure 3, the repaired sign $\|r_i(\delta z_i) - \varepsilon_i\|$ from `TrackingBounds` applies).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2604_19018

/-! ### 1. Lyapunov $P$-norm and $P$-induced operator norm -/

section LyapunovNorms

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Lyapunov $P$-norm $\|x\|_P := \sqrt{\langle x, P x \rangle}$ on `EuclideanSpace ℝ ι`,
defined directly via canonical `Matrix.weightedNorm` (`PaperLib.Analysis.Matrix.WeightedNorm`,
Section 5.2). -/
noncomputable def lyapunovNorm (P : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  Matrix.weightedNorm P x

theorem lyapunovNorm_def (P : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    lyapunovNorm P x = Matrix.weightedNorm P x := by rfl

theorem lyapunovNorm_nonneg (P : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    0 ≤ lyapunovNorm P x :=
  Matrix.weightedNorm_nonneg P x

@[simp, grind =]
theorem lyapunovNorm_zero (P : Matrix ι ι ℝ) : lyapunovNorm P 0 = 0 :=
  Matrix.weightedNorm_zero P

@[simp, grind =]
theorem lyapunovNorm_neg (P : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    lyapunovNorm P (-x) = lyapunovNorm P x :=
  Matrix.weightedNorm_neg P x

@[simp, grind =]
theorem lyapunovNorm_smul (P : Matrix ι ι ℝ) (c : ℝ) (x : EuclideanSpace ℝ ι) :
    lyapunovNorm P (c • x) = |c| * lyapunovNorm P x :=
  Matrix.weightedNorm_smul P c x

theorem lyapunovNorm_add_le_of_posSemidef {P : Matrix ι ι ℝ} (hP : P.PosSemidef)
    (x y : EuclideanSpace ℝ ι) :
    lyapunovNorm P (x + y) ≤ lyapunovNorm P x + lyapunovNorm P y :=
  Matrix.weightedNorm_add_le_of_posSemidef hP x y

theorem lyapunovNorm_eq_zero_iff_of_posDef {P : Matrix ι ι ℝ} (hP : P.PosDef)
    {x : EuclideanSpace ℝ ι} :
    lyapunovNorm P x = 0 ↔ x = 0 :=
  Matrix.weightedNorm_eq_zero_iff_of_posDef hP

theorem lyapunovNorm_sq_of_posSemidef {P : Matrix ι ι ℝ} (hP : P.PosSemidef)
    (x : EuclideanSpace ℝ ι) :
    lyapunovNorm P x ^ 2 = ⟪x, P.toEuclideanLin x⟫_ℝ :=
  Matrix.weightedNorm_sq_of_posSemidef hP x

variable [LinearOrder ι]

/-- Cholesky whitening isomorphism $x \mapsto L x$ ($P = L^\top L$) mapping
`EuclideanSpace ℝ ι` endowed with $\|\cdot\|_P$ isometrically onto Euclidean `‖·‖`. -/
noncomputable def lyapunovEquiv (P : Matrix ι ι ℝ) (hP : P.PosDef) :
    EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι :=
  hP.posSemidef.choleskyLower.toEuclideanCLE
    ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_choleskyLower_of_posDef hP)).ne_zero

theorem lyapunovEquiv_def (P : Matrix ι ι ℝ) (hP : P.PosDef) :
    lyapunovEquiv P hP =
      hP.posSemidef.choleskyLower.toEuclideanCLE
        ((Matrix.isUnit_iff_isUnit_det _).mp
          (Matrix.isUnit_choleskyLower_of_posDef hP)).ne_zero := by rfl

theorem lyapunovEquiv_apply (P : Matrix ι ι ℝ) (hP : P.PosDef) (x : EuclideanSpace ℝ ι) :
    lyapunovEquiv P hP x = hP.posSemidef.choleskyLower.toEuclideanLin x := by
  rw [lyapunovEquiv_def, Matrix.toEuclideanCLE_apply]

theorem lyapunovEquiv_symm_apply (P : Matrix ι ι ℝ) (hP : P.PosDef) (y : EuclideanSpace ℝ ι) :
    (lyapunovEquiv P hP).symm y = hP.posSemidef.choleskyLower⁻¹.toEuclideanLin y := by
  rw [lyapunovEquiv_def, Matrix.toEuclideanCLE_symm_apply]

@[simp, grind =]
theorem norm_lyapunovEquiv (P : Matrix ι ι ℝ) (hP : P.PosDef) (x : EuclideanSpace ℝ ι) :
    ‖lyapunovEquiv P hP x‖ = lyapunovNorm P x := by
  rw [lyapunovEquiv_apply, lyapunovNorm_def, hP.posSemidef.weightedNorm_eq_norm_choleskyLower]

/-- Lyapunov $P$-induced matrix operator norm $\|F\|_P := \|L F L^{-1}\|_{2 \to 2}$ where
$L^\top L = P$ is the Cholesky factorization of $P \succ 0$, expressed directly via canonical
`Matrix.singleMetricStretching` (Section 5.2, `arxiv_version.tex:404`). -/
noncomputable def lyapunovOpNorm (P : Matrix ι ι ℝ) (hP : P.PosDef) (F : Matrix ι ι ℝ) : ℝ :=
  Matrix.singleMetricStretching hP.posSemidef.choleskyLower F

theorem lyapunovOpNorm_def (P : Matrix ι ι ℝ) (hP : P.PosDef) (F : Matrix ι ι ℝ) :
    lyapunovOpNorm P hP F = Matrix.singleMetricStretching hP.posSemidef.choleskyLower F := by rfl

theorem lyapunovOpNorm_nonneg (P : Matrix ι ι ℝ) (hP : P.PosDef) (F : Matrix ι ι ℝ) :
    0 ≤ lyapunovOpNorm P hP F := by
  rw [lyapunovOpNorm_def, Matrix.singleMetricStretching_def]
  exact norm_nonneg _

@[simp, grind =]
theorem lyapunovOpNorm_zero (P : Matrix ι ι ℝ) (hP : P.PosDef) :
    lyapunovOpNorm P hP 0 = 0 :=
  Matrix.singleMetricStretching_zero _

@[simp, grind =]
theorem lyapunovOpNorm_smul (P : Matrix ι ι ℝ) (hP : P.PosDef) (c : ℝ) (F : Matrix ι ι ℝ) :
    lyapunovOpNorm P hP (c • F) = |c| * lyapunovOpNorm P hP F :=
  Matrix.singleMetricStretching_smul _ c F

theorem lyapunovNorm_toEuclideanLin_le (P : Matrix ι ι ℝ) (hP : P.PosDef)
    (F : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    lyapunovNorm P (F.toEuclideanLin x) ≤ lyapunovOpNorm P hP F * lyapunovNorm P x := by
  rw [lyapunovOpNorm_def, ← Matrix.stretchingFactor_self, lyapunovNorm_def]
  exact Matrix.weightedNorm_toEuclideanLin_le_stretchingFactor_mul
    hP.posSemidef.transpose_choleskyLower_mul_self
    hP.posSemidef.transpose_choleskyLower_mul_self
    (Matrix.isUnit_choleskyLower_of_posDef hP) F x

theorem lyapunovOpNorm_mul_le (P : Matrix ι ι ℝ) (hP : P.PosDef) (F G : Matrix ι ι ℝ) :
    lyapunovOpNorm P hP (F * G) ≤ lyapunovOpNorm P hP F * lyapunovOpNorm P hP G := by
  simp only [lyapunovOpNorm_def, ← Matrix.stretchingFactor_self]
  exact Matrix.stretchingFactor_comp_le (Matrix.isUnit_choleskyLower_of_posDef hP)

/-- On any nonempty finite-dimensional space `EuclideanSpace ℝ ι`, `lyapunovOpNorm P hP F` is
attained on the $P$-unit sphere $\{x : \|x\|_P = 1\}$, proving equality with the induced operator
norm $\sup_{\|x\|_P = 1} \|F x\|_P$. -/
theorem exists_unit_lyapunovNorm_attaining [Nonempty ι] (P : Matrix ι ι ℝ) (hP : P.PosDef)
    (F : Matrix ι ι ℝ) :
    ∃ x : EuclideanSpace ℝ ι, lyapunovNorm P x = 1 ∧
      lyapunovNorm P (F.toEuclideanLin x) = lyapunovOpNorm P hP F := by
  let L := hP.posSemidef.choleskyLower
  let B := L * F * L⁻¹
  let u := B.l2OpNormMaximizer
  let x := (lyapunovEquiv P hP).symm u
  refine ⟨x, ?_, ?_⟩
  · rw [← norm_lyapunovEquiv P hP x, ContinuousLinearEquiv.apply_symm_apply]
    exact Matrix.norm_l2OpNormMaximizer B
  · have hx : x = L⁻¹.toEuclideanLin u := lyapunovEquiv_symm_apply P hP u
    rw [← norm_lyapunovEquiv P hP (F.toEuclideanLin x), lyapunovEquiv_apply, hx,
      ← Matrix.mul_toEuclideanLin_apply, ← Matrix.mul_toEuclideanLin_apply]
    change ‖B.toEuclideanLin u‖ = Matrix.singleMetricStretching L F
    rw [Matrix.norm_toEuclideanLin_l2OpNormMaximizer B, Matrix.singleMetricStretching_def]

/-- Cholesky-conjugated continuous linear operator $L T L^{-1}$ in whitened coordinates. -/
noncomputable def lyapunovConjClm (P : Matrix ι ι ℝ) (hP : P.PosDef)
    (T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  ((lyapunovEquiv P hP : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι).comp
    (T.comp ((lyapunovEquiv P hP).symm : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)))

theorem lyapunovConjClm_def (P : Matrix ι ι ℝ) (hP : P.PosDef)
    (T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    lyapunovConjClm P hP T =
      ((lyapunovEquiv P hP : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι).comp
        (T.comp ((lyapunovEquiv P hP).symm : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι))) := by
  rfl

@[simp, grind =]
theorem lyapunovConjClm_apply (P : Matrix ι ι ℝ) (hP : P.PosDef)
    (T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ ι) :
    lyapunovConjClm P hP T y = lyapunovEquiv P hP (T ((lyapunovEquiv P hP).symm y)) := by rfl

@[simp, grind =]
lemma lyapunovConjClm_id (P : Matrix ι ι ℝ) (hP : P.PosDef) :
    lyapunovConjClm P hP (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) := by
  ext y
  simp

@[simp, grind =]
lemma lyapunovConjClm_sub (P : Matrix ι ι ℝ) (hP : P.PosDef)
    (S T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    lyapunovConjClm P hP (S - T) = lyapunovConjClm P hP S - lyapunovConjClm P hP T := by
  ext y
  simp

@[simp, grind =]
lemma lyapunovConjClm_comp (P : Matrix ι ι ℝ) (hP : P.PosDef)
    (S T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    lyapunovConjClm P hP (S.comp T) =
      (lyapunovConjClm P hP S).comp (lyapunovConjClm P hP T) := by
  ext y
  simp

/-- Lyapunov $P$-induced operator norm $\|T\|_P := \|L T L^{-1}\|_{\mathrm{op}}$ for any
continuous linear operator `T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι`. -/
noncomputable def lyapunovClmNorm (P : Matrix ι ι ℝ) (hP : P.PosDef)
    (T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) : ℝ :=
  ‖lyapunovConjClm P hP T‖

theorem lyapunovClmNorm_def (P : Matrix ι ι ℝ) (hP : P.PosDef)
    (T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    lyapunovClmNorm P hP T = ‖lyapunovConjClm P hP T‖ := by rfl

theorem lyapunovClmNorm_nonneg (P : Matrix ι ι ℝ) (hP : P.PosDef)
    (T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    0 ≤ lyapunovClmNorm P hP T :=
  norm_nonneg _

theorem lyapunovNorm_apply_le (P : Matrix ι ι ℝ) (hP : P.PosDef)
    (T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    lyapunovNorm P (T x) ≤ lyapunovClmNorm P hP T * lyapunovNorm P x := by
  rw [← norm_lyapunovEquiv P hP (T x), ← norm_lyapunovEquiv P hP x, lyapunovClmNorm_def]
  have hrew : lyapunovEquiv P hP (T x) = lyapunovConjClm P hP T (lyapunovEquiv P hP x) := by
    rw [lyapunovConjClm_apply, ContinuousLinearEquiv.symm_apply_apply]
  rw [hrew]
  exact ContinuousLinearMap.le_opNorm _ _

theorem lyapunovClmNorm_comp_le (P : Matrix ι ι ℝ) (hP : P.PosDef)
    (S T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    lyapunovClmNorm P hP (S.comp T) ≤ lyapunovClmNorm P hP S * lyapunovClmNorm P hP T := by
  rw [lyapunovClmNorm_def, lyapunovClmNorm_def, lyapunovClmNorm_def, lyapunovConjClm_comp]
  exact ContinuousLinearMap.opNorm_comp_le _ _

/-- For every matrix `F`, `lyapunovClmNorm P hP (Matrix.toEuclideanCLM F)` agrees identically
with the matrix $P$-operator norm `lyapunovOpNorm P hP F`. -/
theorem lyapunovClmNorm_toEuclideanCLM (P : Matrix ι ι ℝ) (hP : P.PosDef)
    (F : Matrix ι ι ℝ) :
    lyapunovClmNorm P hP (Matrix.toEuclideanCLM (𝕜 := ℝ) F) = lyapunovOpNorm P hP F := by
  let L := hP.posSemidef.choleskyLower
  have hconj :
      lyapunovConjClm P hP (Matrix.toEuclideanCLM (𝕜 := ℝ) F) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (L * F * L⁻¹) := by
    ext y i
    rw [lyapunovConjClm_apply, Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply]
    have h1 : lyapunovEquiv P hP (F.toEuclideanLin ((lyapunovEquiv P hP).symm y)) =
        (L * F * L⁻¹).toEuclideanLin y := by
      rw [lyapunovEquiv_apply, lyapunovEquiv_symm_apply, ← Matrix.mul_toEuclideanLin_apply,
        ← Matrix.mul_toEuclideanLin_apply]
    rw [h1]
  rw [lyapunovClmNorm_def, hconj, Matrix.l2_opNorm_toEuclideanCLM, lyapunovOpNorm_def,
    Matrix.singleMetricStretching_def]

/-- Norm equivalence between `lyapunovNorm P` and the ambient Euclidean norm `‖·‖` for any
positive-definite matrix `P`. -/
theorem exists_norm_equiv_lyapunovNorm (P : Matrix ι ι ℝ) (hP : P.PosDef) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ x : EuclideanSpace ℝ ι, c₁ * ‖x‖ ≤ lyapunovNorm P x ∧ lyapunovNorm P x ≤ c₂ * ‖x‖ := by
  let C := lyapunovEquiv P hP
  let a : ℝ := ‖C.symm.toContinuousLinearMap‖ + 1
  let b : ℝ := ‖C.toContinuousLinearMap‖ + 1
  have ha : 0 < a := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have hb : 0 < b := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  refine ⟨a⁻¹, b, inv_pos.mpr ha, hb, fun x ↦ ⟨?_, ?_⟩⟩
  · have hx : ‖x‖ ≤ a * lyapunovNorm P x := by
      calc ‖x‖ = ‖C.symm.toContinuousLinearMap (C x)‖ := by simp [C]
        _ ≤ ‖C.symm.toContinuousLinearMap‖ * ‖C x‖ := C.symm.toContinuousLinearMap.le_opNorm _
        _ ≤ a * ‖C x‖ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
            (norm_nonneg _)
        _ = a * lyapunovNorm P x := by rw [norm_lyapunovEquiv P hP x]
    rw [inv_mul_le_iff₀ ha]
    exact hx
  · rw [← norm_lyapunovEquiv P hP x]
    calc ‖C x‖ = ‖C.toContinuousLinearMap x‖ := rfl
      _ ≤ ‖C.toContinuousLinearMap‖ * ‖x‖ := C.toContinuousLinearMap.le_opNorm x
      _ ≤ b * ‖x‖ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
          (norm_nonneg _)

end LyapunovNorms

/-! ### 2. Closed-loop Stein equation and strict Lyapunov $P$-norm contraction -/

section ClosedLoopMatrix

/-- Closed-loop A-LQR state matrix $A_{\mathrm{cl},k} := A_k - K_k$ for $B_k = I$
(Section 5.2, `arxiv_version.tex:404`). -/
def alqrClosedLoopMatrix {ι : Type*} (A K : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  A - K

theorem alqrClosedLoopMatrix_def {ι : Type*} (A K : Matrix ι ι ℝ) :
    alqrClosedLoopMatrix A K = A - K := by rfl

end ClosedLoopMatrix

section SteinContraction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Closed-loop discrete Lyapunov matrix $P := \sum_{j=0}^\infty (A_{\mathrm{cl}}^\top)^j Q
A_{\mathrm{cl}}^j$ constructed via canonical `Matrix.steinSeries`
(`PaperLib.Optimization.Control.DiscreteLyapunov.Stein`). -/
noncomputable def steinLyapunovMatrix (A_cl Q : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.steinSeries A_cl Q

theorem steinLyapunovMatrix_def (A_cl Q : Matrix ι ι ℝ) :
    steinLyapunovMatrix A_cl Q = Matrix.steinSeries A_cl Q := by rfl

theorem posDef_steinLyapunovMatrix {A_cl Q : Matrix ι ι ℝ}
    (hA : A_cl.IsSchurStable) (hQ : Q.PosDef) :
    (steinLyapunovMatrix A_cl Q).PosDef :=
  hA.posDef_steinSeries hQ

/-- **Strict Lyapunov $P$-norm contraction from Stein's equation** (`arxiv_version.tex:404`):
whenever $P, Q \succ 0$ solve the discrete Lyapunov equation $P - A_{\mathrm{cl}}^\top P
A_{\mathrm{cl}} = Q$, the closed-loop operator norm satisfies $\|A_{\mathrm{cl}}\|_P < 1$, and
$A_{\mathrm{cl}}$ strictly contracts nonzero vectors in $\|\cdot\|_P$. -/
theorem lyapunovOpNorm_lt_one_of_steinLinearMap_eq [LinearOrder ι]
    {A_cl P Q : Matrix ι ι ℝ} (hP : P.PosDef) (hQ : Q.PosDef)
    (hstein : Matrix.steinLinearMap A_cl P = Q) :
    lyapunovOpNorm P hP A_cl < 1 ∧
      ∀ x : EuclideanSpace ℝ ι,
        lyapunovNorm P (A_cl.toEuclideanLin x) ≤ lyapunovOpNorm P hP A_cl * lyapunovNorm P x := by
  refine ⟨?_, fun x ↦ lyapunovNorm_toEuclideanLin_le P hP A_cl x⟩
  by_cases hne : Nonempty ι
  · obtain ⟨x, hx_unit, hx_att⟩ := exists_unit_lyapunovNorm_attaining P hP A_cl
    have hx_ne : x.ofLp ≠ 0 := by
      intro h0
      have hx0 : x = 0 := WithLp.ofLp_injective 2 h0
      rw [hx0, lyapunovNorm_zero] at hx_unit
      exact zero_ne_one hx_unit
    have hQpos : 0 < x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) := by
      simpa only [star_trivial] using hQ.dotProduct_mulVec_pos hx_ne
    have hAx_sq : lyapunovNorm P (A_cl.toEuclideanLin x) ^ 2 =
        lyapunovNorm P x ^ 2 - x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) := by
      rw [lyapunovNorm_sq_of_posSemidef hP.posSemidef, lyapunovNorm_sq_of_posSemidef hP.posSemidef,
        ← Matrix.toEuclideanCLM_apply P, ← Matrix.toEuclideanCLM_apply P,
        Matrix.inner_toEuclideanCLM, Matrix.inner_toEuclideanCLM,
        ← Matrix.toEuclideanCLM_apply A_cl, Matrix.ofLp_toEuclideanCLM,
        ← hstein, ← Matrix.dotProduct_steinLinearMap_mulVec A_cl P x.ofLp]
      ring
    rw [hx_att, hx_unit, one_pow] at hAx_sq
    have hsq_lt : lyapunovOpNorm P hP A_cl ^ 2 < 1 := by linarith
    have hnonneg : 0 ≤ lyapunovOpNorm P hP A_cl := lyapunovOpNorm_nonneg P hP A_cl
    nlinarith
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    have hzero : hP.posSemidef.choleskyLower * A_cl * hP.posSemidef.choleskyLower⁻¹ = 0 :=
      Subsingleton.elim _ _
    rw [lyapunovOpNorm_def, Matrix.singleMetricStretching_def, hzero, norm_zero]
    exact zero_lt_one

/-- For every nonzero state $x$ and Stein pair $P - A_{\mathrm{cl}}^\top P A_{\mathrm{cl}} = Q$
with $P, Q \succ 0$, `lyapunovNorm P (A_cl.toEuclideanLin x) < lyapunovNorm P x`. -/
theorem lyapunovNorm_toEuclideanLin_lt_of_steinLinearMap_eq [LinearOrder ι]
    {A_cl P Q : Matrix ι ι ℝ} (hP : P.PosDef) (hQ : Q.PosDef)
    (hstein : Matrix.steinLinearMap A_cl P = Q) {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    lyapunovNorm P (A_cl.toEuclideanLin x) < lyapunovNorm P x := by
  have hlt := (lyapunovOpNorm_lt_one_of_steinLinearMap_eq hP hQ hstein).1
  have hle := (lyapunovOpNorm_lt_one_of_steinLinearMap_eq hP hQ hstein).2 x
  have hxpos : 0 < lyapunovNorm P x :=
    lt_of_le_of_ne (lyapunovNorm_nonneg P x)
      (fun h ↦ hx ((lyapunovNorm_eq_zero_iff_of_posDef hP).mp h.symm))
  exact hle.trans_lt (mul_lt_of_lt_one_left hxpos hlt)

/-- **Schur-stable Stein Lyapunov contraction**: for any Schur-stable closed-loop matrix
$A_{\mathrm{cl}} = A_k - K_k$ and positive-definite $Q$ (such as $Q = I$), the Stein matrix
$P = \mathrm{steinSeries}(A_{\mathrm{cl}}, Q)$ is positive definite and satisfies
$\|A_{\mathrm{cl}}\|_P < 1$. -/
theorem lyapunovOpNorm_steinSeries_lt_one_of_isSchurStable [LinearOrder ι]
    {A_cl Q : Matrix ι ι ℝ} (hA : A_cl.IsSchurStable) (hQ : Q.PosDef) :
    let P := steinLyapunovMatrix A_cl Q
    have hP : P.PosDef := posDef_steinLyapunovMatrix hA hQ
    lyapunovOpNorm P hP A_cl < 1 ∧
      ∀ x : EuclideanSpace ℝ ι,
        lyapunovNorm P (A_cl.toEuclideanLin x) ≤ lyapunovOpNorm P hP A_cl * lyapunovNorm P x := by
  intro P hP
  exact lyapunovOpNorm_lt_one_of_steinLinearMap_eq hP hQ (hA.steinLinearMap_steinSeries Q)

/-- Under a uniform per-layer closed-loop $P$-operator contraction factor
$\|A_i - K_i\|_P \le \gamma$ ($\gamma \ge 0$), the closed-loop transition operator norm decays as
$\|\hat{\Phi}_{k,j}\|_P \le \gamma^{k - j}$ for $j \le k$ (`arxiv_version.tex:336, 348`). -/
theorem lyapunovClmNorm_closedLoopTransition_le_pow [LinearOrder ι]
    (P : Matrix ι ι ℝ) (hP : P.PosDef)
    (Ahat : ℕ → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    {γ : ℝ} (hγ : 0 ≤ γ) (hstep : ∀ i, lyapunovClmNorm P hP (Ahat i) ≤ γ)
    {k j : ℕ} (hjk : j ≤ k) :
    lyapunovClmNorm P hP (closedLoopTransition Ahat k j) ≤ γ ^ (k - j) := by
  induction k with
  | zero =>
    obtain rfl : j = 0 := Nat.le_zero.mp hjk
    rw [closedLoopTransition_self, Nat.sub_self, pow_zero, lyapunovClmNorm_def,
      lyapunovConjClm_id]
    exact ContinuousLinearMap.norm_id_le
  | succ k ih =>
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · rw [closedLoopTransition_self, Nat.sub_self, pow_zero, lyapunovClmNorm_def,
        lyapunovConjClm_id]
      exact ContinuousLinearMap.norm_id_le
    · have hjle : j ≤ k := Nat.lt_succ_iff.mp hlt
      rw [closedLoopTransition_succ_of_le Ahat hjle, Nat.succ_sub hjle, pow_succ']
      exact (lyapunovClmNorm_comp_le P hP (Ahat k) (closedLoopTransition Ahat k j)).trans
        (mul_le_mul (hstep k) (ih hjle) (lyapunovClmNorm_nonneg P hP _) hγ)

end SteinContraction

/-! ### 3. Theorem 4.2 in the Lyapunov $P$-norm -/

section LyapunovTrackingBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]

private lemma fderiv_lyapunovConj_eq
    (P : Matrix ι ι ℝ) (hP : P.PosDef)
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (z : EuclideanSpace ℝ ι) :
    fderiv ℝ (fun y ↦ lyapunovEquiv P hP (f ((lyapunovEquiv P hP).symm y)))
        (lyapunovEquiv P hP z) =
      lyapunovConjClm P hP (fderiv ℝ f z) := by
  let C := lyapunovEquiv P hP
  by_cases hf : DifferentiableAt ℝ f z
  · have hf' : DifferentiableAt ℝ f (C.symm (C z)) := by
      simpa only [C.symm_apply_apply] using hf
    have hinner : HasFDerivAt (fun y ↦ f (C.symm y))
        ((fderiv ℝ f (C.symm (C z))).comp C.symm.toContinuousLinearMap) (C z) :=
      hf'.hasFDerivAt.comp (C z) C.symm.toContinuousLinearMap.hasFDerivAt
    have hcomp : HasFDerivAt (fun y ↦ C (f (C.symm y)))
        (C.toContinuousLinearMap.comp
          ((fderiv ℝ f (C.symm (C z))).comp C.symm.toContinuousLinearMap)) (C z) :=
      C.toContinuousLinearMap.hasFDerivAt.comp (C z) hinner
    rw [hcomp.fderiv]
    ext y
    simp [C]
  · have hnf : ¬ DifferentiableAt ℝ (fun y ↦ C (f (C.symm y))) (C z) := by
      intro hdiff
      have hback : DifferentiableAt ℝ (fun x ↦ C.symm (C (f (C.symm (C x))))) z :=
        C.symm.toContinuousLinearMap.differentiableAt.comp _
          (hdiff.comp z C.toContinuousLinearMap.differentiableAt)
      have heq : (fun x ↦ C.symm (C (f (C.symm (C x))))) = f := by
        ext x i
        simp [C]
      rw [heq] at hback
      exact hf hback
    rw [fderiv_zero_of_not_differentiableAt hnf, fderiv_zero_of_not_differentiableAt hf]
    ext y
    simp [lyapunovConjClm_apply]

private lemma layerRemainder_lyapunovConj
    (P : Matrix ι ι ℝ) (hP : P.PosDef)
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (zBar δz : EuclideanSpace ℝ ι) :
    layerRemainder (fun y ↦ lyapunovEquiv P hP (f ((lyapunovEquiv P hP).symm y)))
        (lyapunovEquiv P hP zBar) (lyapunovEquiv P hP δz) =
      lyapunovEquiv P hP (layerRemainder f zBar δz) := by
  let C := lyapunovEquiv P hP
  rw [layerRemainder_def, layerRemainder_def, fderiv_lyapunovConj_eq P hP f zBar,
    lyapunovConjClm_apply, ← map_add C zBar δz, C.symm_apply_apply, C.symm_apply_apply,
    C.symm_apply_apply, map_sub, map_sub]

private lemma controlResidual_lyapunovConj
    (P : Matrix ι ι ℝ) (hP : P.PosDef)
    (ϕ : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (zBar : ℕ → EuclideanSpace ℝ ι) (i : ℕ) :
    controlResidual (fun k y ↦ lyapunovEquiv P hP (ϕ k ((lyapunovEquiv P hP).symm y)))
        (fun k ↦ lyapunovEquiv P hP (zBar k)) i =
      lyapunovEquiv P hP (controlResidual ϕ zBar i) := by
  rw [controlResidual_def, controlResidual_def, ContinuousLinearEquiv.symm_apply_apply, map_sub]

private lemma closedLoopTransition_lyapunovConj
    (P : Matrix ι ι ℝ) (hP : P.PosDef)
    (ϕ : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (zBar : ℕ → EuclideanSpace ℝ ι)
    (K : ℕ → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (k j : ℕ) :
    closedLoopTransition
        (fun i ↦ closedLoopOperator
          (fderiv ℝ (fun y ↦ lyapunovEquiv P hP (ϕ i ((lyapunovEquiv P hP).symm y)))
            (lyapunovEquiv P hP (zBar i)))
          (lyapunovConjClm P hP (K i))) k j =
      lyapunovConjClm P hP
        (closedLoopTransition (fun i ↦ closedLoopOperator (fderiv ℝ (ϕ i) (zBar i)) (K i))
          k j) := by
  induction k with
  | zero =>
    rw [closedLoopTransition_of_le _ (Nat.zero_le j),
      closedLoopTransition_of_le _ (Nat.zero_le j), lyapunovConjClm_id]
  | succ k ih =>
    by_cases hjk : j ≤ k
    · rw [closedLoopTransition_succ_of_le _ hjk, closedLoopTransition_succ_of_le _ hjk, ih,
        lyapunovConjClm_comp, closedLoopOperator_def, closedLoopOperator_def,
        fderiv_lyapunovConj_eq, lyapunovConjClm_sub]
    · have hk1 : k + 1 ≤ j := Nat.lt_of_not_ge hjk
      rw [closedLoopTransition_of_le _ hk1, closedLoopTransition_of_le _ hk1, lyapunovConjClm_id]

private lemma closedLoopTrackingRollout_lyapunovConj
    (P : Matrix ι ι ℝ) (hP : P.PosDef)
    (ϕ : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (zBar : ℕ → EuclideanSpace ℝ ι)
    (K : ℕ → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (z₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    closedLoopTrackingRollout
        (fun i y ↦ lyapunovEquiv P hP (ϕ i ((lyapunovEquiv P hP).symm y)))
        (fun i ↦ lyapunovEquiv P hP (zBar i))
        (fun i ↦ lyapunovConjClm P hP (K i))
        (lyapunovEquiv P hP z₀) k =
      lyapunovEquiv P hP (closedLoopTrackingRollout ϕ zBar K z₀ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [closedLoopTrackingRollout_succ, ih, ContinuousLinearEquiv.symm_apply_apply,
      lyapunovConjClm_apply, map_sub]

private lemma stateDeviation_lyapunovConj
    (P : Matrix ι ι ℝ) (hP : P.PosDef)
    (ϕ : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (zBar : ℕ → EuclideanSpace ℝ ι)
    (K : ℕ → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (z₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    stateDeviation
        (fun i y ↦ lyapunovEquiv P hP (ϕ i ((lyapunovEquiv P hP).symm y)))
        (fun i ↦ lyapunovEquiv P hP (zBar i))
        (fun i ↦ lyapunovConjClm P hP (K i))
        (lyapunovEquiv P hP z₀) k =
      lyapunovEquiv P hP (stateDeviation ϕ zBar K z₀ k) := by
  rw [stateDeviation_def, stateDeviation_def, closedLoopTrackingRollout_lyapunovConj, map_sub]

/-- Theorem 4.2 worst-case tracking error bound evaluated in the Lyapunov $P$-norm and
$P$-induced operator norm (Section 5.2, `arxiv_version.tex:404`). -/
noncomputable def lyapunovTrackingErrorBound (P : Matrix ι ι ℝ) (hP : P.PosDef)
    (ϕ : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (zBar : ℕ → EuclideanSpace ℝ ι)
    (K : ℕ → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (L : ℕ → ℝ) (z₀ : EuclideanSpace ℝ ι) (k : ℕ) : ℝ :=
  let Ahat := fun i ↦ closedLoopOperator (fderiv ℝ (ϕ i) (zBar i)) (K i)
  let δz := stateDeviation ϕ zBar K z₀
  lyapunovClmNorm P hP (closedLoopTransition Ahat k 0) * lyapunovNorm P (δz 0) +
    ∑ i ∈ Finset.range k,
      lyapunovClmNorm P hP (closedLoopTransition Ahat k (i + 1)) *
        (lyapunovNorm P (controlResidual ϕ zBar i) + L i / 2 * lyapunovNorm P (δz i) ^ 2)

theorem lyapunovTrackingErrorBound_def (P : Matrix ι ι ℝ) (hP : P.PosDef)
    (ϕ : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (zBar : ℕ → EuclideanSpace ℝ ι)
    (K : ℕ → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (L : ℕ → ℝ) (z₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    lyapunovTrackingErrorBound P hP ϕ zBar K L z₀ k =
      let Ahat := fun i ↦ closedLoopOperator (fderiv ℝ (ϕ i) (zBar i)) (K i)
      let δz := stateDeviation ϕ zBar K z₀
      lyapunovClmNorm P hP (closedLoopTransition Ahat k 0) * lyapunovNorm P (δz 0) +
        ∑ i ∈ Finset.range k,
          lyapunovClmNorm P hP (closedLoopTransition Ahat k (i + 1)) *
            (lyapunovNorm P (controlResidual ϕ zBar i) + L i / 2 * lyapunovNorm P (δz i) ^ 2) := by
  rfl

private lemma trackingErrorBound_lyapunovConj_eq
    (P : Matrix ι ι ℝ) (hP : P.PosDef)
    (ϕ : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (zBar : ℕ → EuclideanSpace ℝ ι)
    (K : ℕ → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (L : ℕ → ℝ) (z₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    trackingErrorBound
        (fun i y ↦ lyapunovEquiv P hP (ϕ i ((lyapunovEquiv P hP).symm y)))
        (fun i ↦ lyapunovEquiv P hP (zBar i))
        (fun i ↦ lyapunovConjClm P hP (K i))
        L (lyapunovEquiv P hP z₀) k =
      lyapunovTrackingErrorBound P hP ϕ zBar K L z₀ k := by
  rw [trackingErrorBound_def, lyapunovTrackingErrorBound_def]
  simp only [stateDeviation_lyapunovConj, controlResidual_lyapunovConj,
    closedLoopTransition_lyapunovConj, norm_lyapunovEquiv, ← lyapunovClmNorm_def]

/-- **Theorem 4.2 in the Lyapunov $P$-norm (Section 5.2, `arxiv_version.tex:404`)**: if the
Taylor remainders satisfy $\|r_i(\delta z_i)\|_P \le \frac{1}{2} L_i \|\delta z_i\|_P^2$ for all
$i < k$, then $\|\delta z_k\|_P \le \mathrm{lyapunovTrackingErrorBound}(P, \phi, \bar{z}, K, L,
z_0, k)$. -/
theorem lyapunovNorm_stateDeviation_le_trackingErrorBound
    (P : Matrix ι ι ℝ) (hP : P.PosDef)
    (ϕ : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (zBar : ℕ → EuclideanSpace ℝ ι)
    (K : ℕ → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (L : ℕ → ℝ) (z₀ : EuclideanSpace ℝ ι) {k : ℕ}
    (hrem : ∀ i < k,
      lyapunovNorm P (layerRemainder (ϕ i) (zBar i) (stateDeviation ϕ zBar K z₀ i)) ≤
        L i / 2 * lyapunovNorm P (stateDeviation ϕ zBar K z₀ i) ^ 2) :
    lyapunovNorm P (stateDeviation ϕ zBar K z₀ k) ≤
      lyapunovTrackingErrorBound P hP ϕ zBar K L z₀ k := by
  have hbound := norm_stateDeviation_le_trackingErrorBound
    (fun i y ↦ lyapunovEquiv P hP (ϕ i ((lyapunovEquiv P hP).symm y)))
    (fun i ↦ lyapunovEquiv P hP (zBar i))
    (fun i ↦ lyapunovConjClm P hP (K i))
    L (lyapunovEquiv P hP z₀) (k := k) fun i hi ↦ by
      rw [stateDeviation_lyapunovConj, layerRemainder_lyapunovConj, norm_lyapunovEquiv,
        norm_lyapunovEquiv]
      exact hrem i hi
  rw [stateDeviation_lyapunovConj, norm_lyapunovEquiv, trackingErrorBound_lyapunovConj_eq]
    at hbound
  exact hbound

/-- **$C^2$-derived Lyapunov $P$-norm tracking bound (Section 5.2)**: if $\phi_i \in C^2$ for
$i < k$, then there exist neighborhoods $U_i \in \mathcal{N}(0)$ and constants $L_i \ge 0$ such
that every trajectory remaining in $U_i$ satisfies Theorem 4.2 in the Lyapunov $P$-norm. -/
theorem lyapunovNorm_stateDeviation_le_of_contDiff_nhds
    (P : Matrix ι ι ℝ) (hP : P.PosDef)
    (ϕ : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (zBar : ℕ → EuclideanSpace ℝ ι)
    (K : ℕ → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) {k : ℕ}
    (hϕ : ∀ i < k, ContDiff ℝ 2 (ϕ i)) :
    ∃ (U : ℕ → Set (EuclideanSpace ℝ ι)) (L : ℕ → ℝ),
      (∀ i < k, U i ∈ nhds (0 : EuclideanSpace ℝ ι)) ∧
      (∀ i < k, 0 ≤ L i) ∧
      ∀ z₀ : EuclideanSpace ℝ ι, (∀ i < k, stateDeviation ϕ zBar K z₀ i ∈ U i) →
        lyapunovNorm P (stateDeviation ϕ zBar K z₀ k) ≤
          lyapunovTrackingErrorBound P hP ϕ zBar K L z₀ k := by
  let C := lyapunovEquiv P hP
  have hϕP : ∀ i < k,
      ContDiff ℝ 2 (fun y ↦ C (ϕ i (C.symm y))) := fun i hi ↦
    C.toContinuousLinearMap.contDiff.comp ((hϕ i hi).comp C.symm.toContinuousLinearMap.contDiff)
  obtain ⟨UP, L, hUP, hL, hbd⟩ := norm_stateDeviation_le_of_contDiff_nhds
    (fun i y ↦ C (ϕ i (C.symm y))) (fun i ↦ C (zBar i))
    (fun i ↦ lyapunovConjClm P hP (K i)) hϕP
  refine ⟨fun i ↦ C ⁻¹' UP i, L, fun i hi ↦ ?_, hL, fun z₀ hmem ↦ ?_⟩
  · exact C.continuous.continuousAt.preimage_mem_nhds (by simpa [C] using hUP i hi)
  · have hmemP : ∀ i < k,
        stateDeviation (fun i y ↦ C (ϕ i (C.symm y))) (fun i ↦ C (zBar i))
          (fun i ↦ lyapunovConjClm P hP (K i)) (C z₀) i ∈ UP i := fun i hi ↦ by
      rw [stateDeviation_lyapunovConj]
      exact hmem i hi
    have res := hbd (C z₀) hmemP
    rwa [stateDeviation_lyapunovConj, norm_lyapunovEquiv, trackingErrorBound_lyapunovConj_eq]
      at res

/-- **1-indexed Lyapunov $P$-norm tracking error bound** ($k \ge 1$, matching $i \in
\{1, \dots, k - 1\}$ in Section 5.2 and Figure 3). -/
theorem lyapunovNorm_stateDeviation_oneIndexed_le_trackingErrorBound
    (P : Matrix ι ι ℝ) (hP : P.PosDef)
    (ϕ : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (zBar : ℕ → EuclideanSpace ℝ ι)
    (K : ℕ → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (L : ℕ → ℝ) (z₁ : EuclideanSpace ℝ ι) {k : ℕ} (hk : 1 ≤ k)
    (hrem : ∀ i, 1 ≤ i → i < k →
      lyapunovNorm P
          (layerRemainder (ϕ i) (zBar i) (stateDeviation (fun j ↦ ϕ (j + 1))
            (fun j ↦ zBar (j + 1)) (fun j ↦ K (j + 1)) z₁ (i - 1))) ≤
        L i / 2 *
          lyapunovNorm P (stateDeviation (fun j ↦ ϕ (j + 1)) (fun j ↦ zBar (j + 1))
            (fun j ↦ K (j + 1)) z₁ (i - 1)) ^ 2) :
    let Ahat := fun i ↦ closedLoopOperator (fderiv ℝ (ϕ i) (zBar i)) (K i)
    let δz := fun m ↦ stateDeviation (fun j ↦ ϕ (j + 1)) (fun j ↦ zBar (j + 1))
      (fun j ↦ K (j + 1)) z₁ (m - 1)
    lyapunovNorm P (δz k) ≤
      lyapunovClmNorm P hP (closedLoopTransition Ahat k 1) * lyapunovNorm P (δz 1) +
        ∑ i ∈ Finset.Ico 1 k,
          lyapunovClmNorm P hP (closedLoopTransition Ahat k (i + 1)) *
            (lyapunovNorm P (controlResidual ϕ zBar i) + L i / 2 * lyapunovNorm P (δz i) ^ 2) := by
  have h1 := norm_stateDeviation_oneIndexed_le_quadratic_bound
    (fun i y ↦ lyapunovEquiv P hP (ϕ i ((lyapunovEquiv P hP).symm y)))
    (fun i ↦ lyapunovEquiv P hP (zBar i))
    (fun i ↦ lyapunovConjClm P hP (K i))
    L (lyapunovEquiv P hP z₁) hk fun i hi ↦ by
      dsimp only
      rw [Finset.mem_Ico] at hi
      rw [stateDeviation_lyapunovConj, layerRemainder_lyapunovConj, norm_lyapunovEquiv,
        norm_lyapunovEquiv]
      exact hrem i hi.1 hi.2
  simp only [stateDeviation_lyapunovConj, norm_lyapunovEquiv, controlResidual_lyapunovConj,
    closedLoopTransition_lyapunovConj, ← lyapunovClmNorm_def] at h1
  exact h1

end LyapunovTrackingBound

/-! ### 4. Empirical remainder constant and mean activation $P$-norm normalization -/

section EmpiricalAndNormalized

/-- Observed local quadratic constant $\hat{L}_i := \frac{2 \|\hat{r}_i\|}{\|\delta z_i\|^2}$
(Section 5.2, `arxiv_version.tex:402`). -/
noncomputable def empiricalQuadraticConst {E : Type*} [NormedAddCommGroup E] (r δz : E) : ℝ :=
  2 * ‖r‖ / ‖δz‖ ^ 2

theorem empiricalQuadraticConst_def {E : Type*} [NormedAddCommGroup E] (r δz : E) :
    empiricalQuadraticConst r δz = 2 * ‖r‖ / ‖δz‖ ^ 2 := by rfl

theorem empiricalQuadraticConst_nonneg {E : Type*} [NormedAddCommGroup E] (r δz : E) :
    0 ≤ empiricalQuadraticConst r δz := by
  rw [empiricalQuadraticConst_def]
  positivity

/-- Exact remainder bound at a single sample in terms of its empirical quadratic constant:
$\|r(\delta z)\| \le \frac{1}{2} \hat{L}(\delta z) \|\delta z\|^2$ (`arxiv_version.tex:402`). -/
theorem norm_layerRemainder_le_empiricalQuadraticConst
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ϕ : E → E) (zBar δz : E) :
    ‖layerRemainder ϕ zBar δz‖ ≤
      empiricalQuadraticConst (layerRemainder ϕ zBar δz) δz / 2 * ‖δz‖ ^ 2 := by
  rcases eq_or_ne δz 0 with rfl | hne
  · simp
  · have hnz : ‖δz‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
    rw [empiricalQuadraticConst_def]
    apply le_of_eq
    field_simp [hnz]

/-- Empirical quadratic constant evaluated in the Lyapunov $P$-norm:
$\hat{L}_{i,P} := \frac{2 \|\hat{r}_i\|_P}{\|\delta z_i\|_P^2}$
(Section 5.2, `arxiv_version.tex:402-404`). -/
noncomputable def lyapunovEmpiricalQuadraticConst {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (r δz : EuclideanSpace ℝ ι) : ℝ :=
  2 * lyapunovNorm P r / lyapunovNorm P δz ^ 2

theorem lyapunovEmpiricalQuadraticConst_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (r δz : EuclideanSpace ℝ ι) :
    lyapunovEmpiricalQuadraticConst P r δz = 2 * lyapunovNorm P r / lyapunovNorm P δz ^ 2 := by
  rfl

theorem lyapunovEmpiricalQuadraticConst_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (r δz : EuclideanSpace ℝ ι) :
    0 ≤ lyapunovEmpiricalQuadraticConst P r δz := by
  rw [lyapunovEmpiricalQuadraticConst_def]
  exact div_nonneg (mul_nonneg zero_le_two (lyapunovNorm_nonneg P r))
    (sq_nonneg (lyapunovNorm P δz))

/-- Exact $P$-norm remainder bound at a single sample in terms of its $P$-norm empirical
quadratic constant (`arxiv_version.tex:402-404`). -/
theorem lyapunovNorm_layerRemainder_le_empiricalConst
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : P.PosDef) (ϕ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (zBar δz : EuclideanSpace ℝ ι) :
    lyapunovNorm P (layerRemainder ϕ zBar δz) ≤
      lyapunovEmpiricalQuadraticConst P (layerRemainder ϕ zBar δz) δz / 2 *
        lyapunovNorm P δz ^ 2 := by
  rcases eq_or_ne δz 0 with rfl | hne
  · simp [lyapunovNorm_zero]
  · have hnz : lyapunovNorm P δz ≠ 0 :=
      fun h ↦ hne ((lyapunovNorm_eq_zero_iff_of_posDef hP).mp h)
    have hsq : lyapunovNorm P δz ^ 2 ≠ 0 := pow_ne_zero 2 hnz
    rw [lyapunovEmpiricalQuadraticConst_def]
    apply le_of_eq
    field_simp [hsq]

/-- Sample maximum empirical remainder constant $L_i \approx \max_{s \in S} \hat{L}_i^{(s)}$
over sampled prompt rollouts $S$ (`arxiv_version.tex:403`). -/
def maxEmpiricalQuadraticConst {α : Type*} (S : Finset α) (Lhat : α → ℝ) : ℝ :=
  if h : S.Nonempty then S.sup' h Lhat else 0

theorem maxEmpiricalQuadraticConst_def {α : Type*} (S : Finset α) (Lhat : α → ℝ) :
    maxEmpiricalQuadraticConst S Lhat = if h : S.Nonempty then S.sup' h Lhat else 0 := by rfl

theorem le_maxEmpiricalQuadraticConst {α : Type*} {S : Finset α} (Lhat : α → ℝ)
    {s : α} (hs : s ∈ S) :
    Lhat s ≤ maxEmpiricalQuadraticConst S Lhat := by
  rw [maxEmpiricalQuadraticConst_def]
  split_ifs with hne
  · exact Finset.le_sup' Lhat hs
  · exact absurd ⟨s, hs⟩ hne

theorem maxEmpiricalQuadraticConst_nonneg {α : Type*} (S : Finset α) (Lhat : α → ℝ)
    (hnn : ∀ s ∈ S, 0 ≤ Lhat s) :
    0 ≤ maxEmpiricalQuadraticConst S Lhat := by
  rw [maxEmpiricalQuadraticConst_def]
  split_ifs with hne
  · obtain ⟨s, hs⟩ := hne
    exact (hnn s hs).trans (Finset.le_sup' Lhat hs)
  · exact le_rfl

/-- For every sampled perturbation $s \in S$, the remainder satisfies the quadratic bound with
constant `maxEmpiricalQuadraticConst`. -/
theorem norm_layerRemainder_le_of_mem_maxEmpiricalConst
    {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ϕ : E → E) (zBar : E) (S : Finset α) (δz : α → E) {s : α} (hs : s ∈ S) :
    let L := maxEmpiricalQuadraticConst S fun a ↦
      empiricalQuadraticConst (layerRemainder ϕ zBar (δz a)) (δz a)
    ‖layerRemainder ϕ zBar (δz s)‖ ≤ L / 2 * ‖δz s‖ ^ 2 := by
  intro L
  have hle := le_maxEmpiricalQuadraticConst
    (fun a ↦ empiricalQuadraticConst (layerRemainder ϕ zBar (δz a)) (δz a)) hs
  refine (norm_layerRemainder_le_empiricalQuadraticConst ϕ zBar (δz s)).trans ?_
  dsimp only [L]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hle zero_le_two) (sq_nonneg _)

/-- For every sampled perturbation $s \in S$, the $P$-norm remainder satisfies the quadratic bound
with constant `maxEmpiricalQuadraticConst` (`arxiv_version.tex:402-404`). -/
theorem lyapunovNorm_layerRemainder_le_of_mem_maxEmpiricalConst
    {ι α : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : P.PosDef) (ϕ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (zBar : EuclideanSpace ℝ ι) (S : Finset α) (δz : α → EuclideanSpace ℝ ι)
    {s : α} (hs : s ∈ S) :
    let L := maxEmpiricalQuadraticConst S fun a ↦
      lyapunovEmpiricalQuadraticConst P (layerRemainder ϕ zBar (δz a)) (δz a)
    lyapunovNorm P (layerRemainder ϕ zBar (δz s)) ≤ L / 2 * lyapunovNorm P (δz s) ^ 2 := by
  intro L
  have hle := le_maxEmpiricalQuadraticConst
    (fun a ↦ lyapunovEmpiricalQuadraticConst P (layerRemainder ϕ zBar (δz a)) (δz a)) hs
  refine (lyapunovNorm_layerRemainder_le_empiricalConst hP ϕ zBar (δz s)).trans ?_
  dsimp only [L]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hle zero_le_two) (sq_nonneg _)

/-- Sampled mean activation $P$-norm $\frac{1}{|S|} \sum_{s \in S} \|z_k^{(s)}\|_P$ used to
normalize tracking error and tracking bounds at each layer (Figure 3, `arxiv_version.tex:353,
404`). -/
noncomputable def meanActivationLyapunovNorm {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset α) (P : Matrix ι ι ℝ) (act : α → EuclideanSpace ℝ ι) : ℝ :=
  (∑ s ∈ S, lyapunovNorm P (act s)) / (S.card : ℝ)

theorem meanActivationLyapunovNorm_def {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset α) (P : Matrix ι ι ℝ) (act : α → EuclideanSpace ℝ ι) :
    meanActivationLyapunovNorm S P act = (∑ s ∈ S, lyapunovNorm P (act s)) / (S.card : ℝ) := by
  rfl

theorem meanActivationLyapunovNorm_pos {ι α : Type*} [Fintype ι] [DecidableEq ι]
    {S : Finset α} {P : Matrix ι ι ℝ} (hP : P.PosDef) (act : α → EuclideanSpace ℝ ι)
    {s₀ : α} (hs₀ : s₀ ∈ S) (hnz : act s₀ ≠ 0) :
    0 < meanActivationLyapunovNorm S P act := by
  rw [meanActivationLyapunovNorm_def]
  have hne : S.Nonempty := ⟨s₀, hs₀⟩
  have hcard : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have hterm : 0 < lyapunovNorm P (act s₀) :=
    lt_of_le_of_ne (lyapunovNorm_nonneg P _)
      (fun h ↦ hnz ((lyapunovNorm_eq_zero_iff_of_posDef hP).mp h.symm))
  have hsum : 0 < ∑ s ∈ S, lyapunovNorm P (act s) :=
    lt_of_lt_of_le hterm (Finset.single_le_sum (fun s _ ↦ lyapunovNorm_nonneg P _) hs₀)
  exact div_pos hsum hcard

/-- State tracking error $\|\delta z_k\|_P / \bar{n}_k$ normalized by layer activation scale
`normFactor k` (Figure 3, `arxiv_version.tex:353, 404`). -/
noncomputable def normalizedLyapunovTrackingError {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (ϕ : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (zBar : ℕ → EuclideanSpace ℝ ι) (K : ℕ → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (z₀ : EuclideanSpace ℝ ι) (normFactor : ℕ → ℝ) (k : ℕ) : ℝ :=
  lyapunovNorm P (stateDeviation ϕ zBar K z₀ k) / normFactor k

theorem normalizedLyapunovTrackingError_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (ϕ : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (zBar : ℕ → EuclideanSpace ℝ ι) (K : ℕ → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (z₀ : EuclideanSpace ℝ ι) (normFactor : ℕ → ℝ) (k : ℕ) :
    normalizedLyapunovTrackingError P ϕ zBar K z₀ normFactor k =
      lyapunovNorm P (stateDeviation ϕ zBar K z₀ k) / normFactor k := by rfl

/-- Normalized Theorem 4.2 tracking bound `lyapunovTrackingErrorBound ... / normFactor k`
(Figure 3, `arxiv_version.tex:353, 404`). -/
noncomputable def normalizedLyapunovTrackingErrorBound {ι : Type*}
    [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (P : Matrix ι ι ℝ) (hP : P.PosDef) (ϕ : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (zBar : ℕ → EuclideanSpace ℝ ι) (K : ℕ → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (L : ℕ → ℝ) (z₀ : EuclideanSpace ℝ ι) (normFactor : ℕ → ℝ) (k : ℕ) : ℝ :=
  lyapunovTrackingErrorBound P hP ϕ zBar K L z₀ k / normFactor k

theorem normalizedLyapunovTrackingErrorBound_def {ι : Type*}
    [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (P : Matrix ι ι ℝ) (hP : P.PosDef) (ϕ : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (zBar : ℕ → EuclideanSpace ℝ ι) (K : ℕ → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (L : ℕ → ℝ) (z₀ : EuclideanSpace ℝ ι) (normFactor : ℕ → ℝ) (k : ℕ) :
    normalizedLyapunovTrackingErrorBound P hP ϕ zBar K L z₀ normFactor k =
      lyapunovTrackingErrorBound P hP ϕ zBar K L z₀ k / normFactor k := by rfl

/-- **Normalized Lyapunov $P$-norm tracking error bound** (Figure 3, Section 5.2): dividing both
sides of Theorem 4.2 in the
$P$-norm by any positive layer activation scale $\bar{n}_k > 0$ (in particular
`meanActivationLyapunovNorm`) preserves the tracking inequality. -/
theorem normalizedLyapunovTrackingError_le {ι : Type*}
    [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (P : Matrix ι ι ℝ) (hP : P.PosDef) (ϕ : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (zBar : ℕ → EuclideanSpace ℝ ι) (K : ℕ → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (L : ℕ → ℝ) (z₀ : EuclideanSpace ℝ ι) (normFactor : ℕ → ℝ) {k : ℕ}
    (hnorm : 0 < normFactor k)
    (hrem : ∀ i < k,
      lyapunovNorm P (layerRemainder (ϕ i) (zBar i) (stateDeviation ϕ zBar K z₀ i)) ≤
        L i / 2 * lyapunovNorm P (stateDeviation ϕ zBar K z₀ i) ^ 2) :
    normalizedLyapunovTrackingError P ϕ zBar K z₀ normFactor k ≤
      normalizedLyapunovTrackingErrorBound P hP ϕ zBar K L z₀ normFactor k := by
  rw [normalizedLyapunovTrackingError_def, normalizedLyapunovTrackingErrorBound_def]
  exact div_le_div_of_nonneg_right
    (lyapunovNorm_stateDeviation_le_trackingErrorBound P hP ϕ zBar K L z₀ hrem) hnorm.le

/-- **Sample-wise Lyapunov $P$-norm tracking error bound from `maxEmpiricalQuadraticConst`**
(Section 5.2, `arxiv_version.tex:402-404`): for any sampled rollout $s \in S$, setting
$L_i = \max_{a \in S} \hat{L}_{i,P}^{(a)}$ automatically fulfills Theorem 4.2's quadratic
remainder condition along trajectory $s$. -/
theorem lyapunovNorm_stateDeviation_le_of_maxEmpiricalConst
    {ι α : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (P : Matrix ι ι ℝ) (hP : P.PosDef)
    (ϕ : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (zBar : ℕ → EuclideanSpace ℝ ι)
    (K : ℕ → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (S : Finset α) (z₀Samples : α → EuclideanSpace ℝ ι) {s : α} (hs : s ∈ S) (k : ℕ) :
    let L : ℕ → ℝ := fun i ↦ maxEmpiricalQuadraticConst S fun a ↦
      lyapunovEmpiricalQuadraticConst P
        (layerRemainder (ϕ i) (zBar i) (stateDeviation ϕ zBar K (z₀Samples a) i))
        (stateDeviation ϕ zBar K (z₀Samples a) i)
    lyapunovNorm P (stateDeviation ϕ zBar K (z₀Samples s) k) ≤
      lyapunovTrackingErrorBound P hP ϕ zBar K L (z₀Samples s) k :=
  lyapunovNorm_stateDeviation_le_trackingErrorBound P hP ϕ zBar K _ (z₀Samples s)
    fun i _ ↦ lyapunovNorm_layerRemainder_le_of_mem_maxEmpiricalConst hP (ϕ i) (zBar i) S
      (fun a ↦ stateDeviation ϕ zBar K (z₀Samples a) i) hs

/-- **Normalized Figure 3 tracking bound under `maxEmpiricalQuadraticConst`**
(`\label{fig:gemma_tracking_bound}`, Section 5.2): normalizing both sides by any positive layer
activation scale `normFactor k > 0` (such as `meanActivationLyapunovNorm`) preserves the bound
for every sampled rollout $s \in S$. -/
theorem normalizedLyapunovTrackingError_le_of_maxEmpiricalConst
    {ι α : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (P : Matrix ι ι ℝ) (hP : P.PosDef)
    (ϕ : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (zBar : ℕ → EuclideanSpace ℝ ι)
    (K : ℕ → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (S : Finset α) (z₀Samples : α → EuclideanSpace ℝ ι) {s : α} (hs : s ∈ S)
    (normFactor : ℕ → ℝ) {k : ℕ} (hnorm : 0 < normFactor k) :
    let L : ℕ → ℝ := fun i ↦ maxEmpiricalQuadraticConst S fun a ↦
      lyapunovEmpiricalQuadraticConst P
        (layerRemainder (ϕ i) (zBar i) (stateDeviation ϕ zBar K (z₀Samples a) i))
        (stateDeviation ϕ zBar K (z₀Samples a) i)
    normalizedLyapunovTrackingError P ϕ zBar K (z₀Samples s) normFactor k ≤
      normalizedLyapunovTrackingErrorBound P hP ϕ zBar K L (z₀Samples s) normFactor k :=
  normalizedLyapunovTrackingError_le P hP ϕ zBar K _ (z₀Samples s) normFactor hnorm
    fun i _ ↦ lyapunovNorm_layerRemainder_le_of_mem_maxEmpiricalConst hP (ϕ i) (zBar i) S
      (fun a ↦ stateDeviation ϕ zBar K (z₀Samples a) i) hs

end EmpiricalAndNormalized

end Papers.arxiv_2604_19018
