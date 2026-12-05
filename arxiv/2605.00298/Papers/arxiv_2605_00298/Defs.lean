module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Param Budhraja, Aditya Gangrade, Alex
   Olshevsky, Venkatesh Saligrama, "Data Deletion Can Help in Adaptive RL", arXiv:2605.00298
   (v1), https://arxiv.org/abs/2605.00298v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2605_00298.Hessian
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Regularized ERM, Data Deletion, and Ridge Regression Setup (`arXiv:2605.00298v1`)

Core mathematical definitions, smoothness and strong-convexity assumptions, inherited regularity
of the leave-one-out deletion path, and ridge-regression carriers for Section VI and Appendices A–B
of Budhraja, Gangrade, Olshevsky, and Saligrama, *Data Deletion Can Help in Adaptive RL*
(`arXiv:2605.00298v1`), formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_00298.empiricalObjective`, `deletedObjective`, `pathObjective`,
  `testRisk`: regularized empirical objective `F_S`, leave-one-out objective `F_{S,-i}`,
  continuous deletion path `F_{S,t,i}`, and population test risk `L`.
* `Papers.arxiv_2605_00298.fullMinimizer`, `deletedMinimizer`, `pathMinimizer`, `pathTestLoss`,
  `deletionLossDiff`, `expectedDeletedTestLoss`, `deletionDescentScalar`, `curvatureBoundConst`:
  estimators `ŵ`, `ŵ_{-i}`, `w_i(t)`, path test loss `f_i(t)`, deletion test-loss change `Δ_i`,
  expected post-deletion test loss, descent scalar `D`, and curvature bound constant `C`.
* `Papers.arxiv_2605_00298.SmoothLoss`, `SmoothRegularizer`, `SmoothRegularizerLiteral`,
  `AllSamplesStronglyConvex`: Assumptions VI.1–VI.3 (`as:smooth`, `as:reg`, `as:strong convexity`).
* `Papers.arxiv_2605_00298.ridgeLoss`, `ridgeRegularizer`, `ridgeSample`, `ridgeNoiseMeasure`,
  `IsCleanIsotropicTestDist`, `ridgeGramMatrix`, `ridgeMaxEigenvalue`, `ridgeSNR`,
  `ridgeCurvatureConst`, `ridgeExpectedDescentScalar`, `ridgeThresholdGap`: ridge-regression setup
  and spectral quantities in Section VI and Appendix B.

## Source correspondence

* Section VI ERM setup (`root.tex:641-648, 731-744`): `empiricalObjective`, `deletedObjective`,
  `pathObjective`, `testRisk`, `fullMinimizer`, `deletedMinimizer`, `pathMinimizer`,
  `pathTestLoss`, `deletionLossDiff`, `expectedDeletedTestLoss`, `fullHessian`, `pathHessian`,
  `deletionDescentScalar`, `curvatureBoundConst`.
* Assumption `as:smooth` (`root.tex:677-690`): `SmoothLoss`.
* Assumption `as:reg` (`root.tex:692-697`): `SmoothRegularizerLiteral` and `SmoothRegularizer`.
* Assumption `as:strong convexity` (`root.tex:699-706`): `AllSamplesStronglyConvex`.
* Section VI & Appendix B ridge regression (`root.tex:779-806, 1274-1281`): `ridgeLoss`,
  `ridgeRegularizer`, `ridgeSample`, `ridgeNoiseMeasure`, `IsCleanIsotropicTestDist`,
  `ridgeGramMatrix`, `ridgeMaxEigenvalue`, `ridgeSNR`, `ridgeCurvatureConst` (`eq:C ridge`),
  `ridgeExpectedDescentScalar` (`eq:D ridge`), `ridgeThresholdGap` (`eq:k1k2k3 condn`).

## Formalization Notes

* Assumption `as:reg` (`root.tex:692-697`) includes a global gradient bound `‖∇R(w)‖ ≤ G_R` (never
  used in the paper's proofs) that conflicts with global `α`-strong convexity (`α > 0`) on `ℝ^d`
  for `d ≥ 1` when paired with `‖∇ℓ(w; z)‖ ≤ G`. `SmoothRegularizerLiteral` records the verbatim
  bundle (disproved for `d ≥ 1, α > 0` in `Counterexamples.lean`), and `SmoothRegularizer` drops
  only the unused `G_R` bound. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2605_00298

open MeasureTheory
open scoped RealInnerProductSpace

/-! ### Regularized ERM and Data Deletion Definitions -/

/-- Regularized empirical objective `F_S(w) := ∑_{i=1}^N ℓ(w; z_i) + λ R(w)`. -/
def empiricalObjective {d N : ℕ} {Z : Type*}
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (R : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : ℝ) (S : Fin N → Z) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ i : Fin N, ℓ w (S i)) + lam * R w

theorem empiricalObjective_def {d N : ℕ} {Z : Type*}
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (R : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : ℝ) (S : Fin N → Z) :
    empiricalObjective ℓ R lam S = fun w ↦ (∑ i : Fin N, ℓ w (S i)) + lam * R w := by rfl

@[simp]
theorem empiricalObjective_apply {d N : ℕ} {Z : Type*}
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (R : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : ℝ) (S : Fin N → Z) (w : EuclideanSpace ℝ (Fin d)) :
    empiricalObjective ℓ R lam S w = (∑ i : Fin N, ℓ w (S i)) + lam * R w := by rfl

/-- Leave-one-out empirical objective `F_{S,-i}(w) := F_S(w) - ℓ(w; z_i)` with training point `i`
removed. -/
def deletedObjective {d N : ℕ} {Z : Type*}
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (R : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : ℝ) (S : Fin N → Z) (i : Fin N) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  empiricalObjective ℓ R lam S w - ℓ w (S i)

theorem deletedObjective_def {d N : ℕ} {Z : Type*}
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (R : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : ℝ) (S : Fin N → Z) (i : Fin N) :
    deletedObjective ℓ R lam S i = fun w ↦ empiricalObjective ℓ R lam S w - ℓ w (S i) := by rfl

@[simp]
theorem deletedObjective_apply {d N : ℕ} {Z : Type*}
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (R : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : ℝ) (S : Fin N → Z) (i : Fin N) (w : EuclideanSpace ℝ (Fin d)) :
    deletedObjective ℓ R lam S i w = empiricalObjective ℓ R lam S w - ℓ w (S i) := by rfl

/-- Continuous deletion-path objective `F_{S,t,i}(w) := F_S(w) - t ℓ(w; z_i)` interpolating
between `F_S` at `t = 0` and `F_{S,-i}` at `t = 1`. -/
def pathObjective {d N : ℕ} {Z : Type*}
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (R : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : ℝ) (S : Fin N → Z) (i : Fin N) (t : ℝ) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  empiricalObjective ℓ R lam S w - t * ℓ w (S i)

theorem pathObjective_def {d N : ℕ} {Z : Type*}
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (R : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : ℝ) (S : Fin N → Z) (i : Fin N) (t : ℝ) :
    pathObjective ℓ R lam S i t = fun w ↦ empiricalObjective ℓ R lam S w - t * ℓ w (S i) := by rfl

@[simp]
theorem pathObjective_apply {d N : ℕ} {Z : Type*}
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (R : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : ℝ) (S : Fin N → Z) (i : Fin N) (t : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    pathObjective ℓ R lam S i t w = empiricalObjective ℓ R lam S w - t * ℓ w (S i) := by rfl

@[simp]
theorem pathObjective_zero {d N : ℕ} {Z : Type*}
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (R : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : ℝ) (S : Fin N → Z) (i : Fin N) :
    pathObjective ℓ R lam S i 0 = empiricalObjective ℓ R lam S := by
  ext w; simp

@[simp]
theorem pathObjective_one {d N : ℕ} {Z : Type*}
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (R : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : ℝ) (S : Fin N → Z) (i : Fin N) :
    pathObjective ℓ R lam S i 1 = deletedObjective ℓ R lam S i := by
  ext w; simp

/-- Affine decomposition `F_{S,t,i}(w) = (1 - t) F_S(w) + t F_{S,-i}(w)`. -/
theorem pathObjective_eq_affine_comb {d N : ℕ} {Z : Type*}
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (R : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : ℝ) (S : Fin N → Z) (i : Fin N) (t : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    pathObjective ℓ R lam S i t w =
      (1 - t) * empiricalObjective ℓ R lam S w + t * deletedObjective ℓ R lam S i w := by
  simp only [pathObjective_apply, deletedObjective_apply]
  ring

/-- Population test risk `L(w) := ∫ ℓ(w; z) dP_test(z)`. -/
noncomputable def testRisk {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (P_test : Measure Z)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z, ℓ w z ∂P_test

theorem testRisk_def {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (P_test : Measure Z) :
    testRisk ℓ P_test = fun w ↦ ∫ z, ℓ w z ∂P_test := by rfl

@[simp]
theorem testRisk_apply {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (P_test : Measure Z)
    (w : EuclideanSpace ℝ (Fin d)) :
    testRisk ℓ P_test w = ∫ z, ℓ w z ∂P_test := by rfl

/-- Full-sample ERM estimator `ŵ := arg min_w F_S(w)`. -/
noncomputable def fullMinimizer {d N : ℕ} {Z : Type*}
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (R : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : ℝ) (S : Fin N → Z) : EuclideanSpace ℝ (Fin d) :=
  globalMinimizer (empiricalObjective ℓ R lam S)

theorem fullMinimizer_def {d N : ℕ} {Z : Type*}
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (R : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : ℝ) (S : Fin N → Z) :
    fullMinimizer ℓ R lam S = globalMinimizer (empiricalObjective ℓ R lam S) := by rfl

/-- Leave-one-out ERM estimator `ŵ_{-i} := arg min_w F_{S,-i}(w)`. -/
noncomputable def deletedMinimizer {d N : ℕ} {Z : Type*}
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (R : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : ℝ) (S : Fin N → Z) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  globalMinimizer (deletedObjective ℓ R lam S i)

theorem deletedMinimizer_def {d N : ℕ} {Z : Type*}
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (R : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : ℝ) (S : Fin N → Z) (i : Fin N) :
    deletedMinimizer ℓ R lam S i = globalMinimizer (deletedObjective ℓ R lam S i) := by rfl

/-- Continuous deletion-path minimizer `w_i(t) := arg min_w F_{S,t,i}(w)`. -/
noncomputable def pathMinimizer {d N : ℕ} {Z : Type*}
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (R : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : ℝ) (S : Fin N → Z) (i : Fin N) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  globalMinimizer (pathObjective ℓ R lam S i t)

theorem pathMinimizer_def {d N : ℕ} {Z : Type*}
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (R : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : ℝ) (S : Fin N → Z) (i : Fin N) :
    pathMinimizer ℓ R lam S i = fun t ↦ globalMinimizer (pathObjective ℓ R lam S i t) := by rfl

@[simp]
theorem pathMinimizer_zero {d N : ℕ} {Z : Type*}
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (R : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : ℝ) (S : Fin N → Z) (i : Fin N) :
    pathMinimizer ℓ R lam S i 0 = fullMinimizer ℓ R lam S := by
  simp [pathMinimizer_def, fullMinimizer_def]

@[simp]
theorem pathMinimizer_one {d N : ℕ} {Z : Type*}
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (R : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : ℝ) (S : Fin N → Z) (i : Fin N) :
    pathMinimizer ℓ R lam S i 1 = deletedMinimizer ℓ R lam S i := by
  simp [pathMinimizer_def, deletedMinimizer_def]

/-- Test loss along the deletion path `f_i(t) := L(w_i(t))`. -/
noncomputable def pathTestLoss {d N : ℕ} {Z : Type*} [MeasurableSpace Z]
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (R : EuclideanSpace ℝ (Fin d) → ℝ)
    (P_test : Measure Z) (lam : ℝ) (S : Fin N → Z) (i : Fin N) (t : ℝ) : ℝ :=
  testRisk ℓ P_test (pathMinimizer ℓ R lam S i t)

theorem pathTestLoss_def {d N : ℕ} {Z : Type*} [MeasurableSpace Z]
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (R : EuclideanSpace ℝ (Fin d) → ℝ)
    (P_test : Measure Z) (lam : ℝ) (S : Fin N → Z) (i : Fin N) :
    pathTestLoss ℓ R P_test lam S i =
      fun t ↦ testRisk ℓ P_test (pathMinimizer ℓ R lam S i t) := by rfl

@[simp]
theorem pathTestLoss_apply {d N : ℕ} {Z : Type*} [MeasurableSpace Z]
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (R : EuclideanSpace ℝ (Fin d) → ℝ)
    (P_test : Measure Z) (lam : ℝ) (S : Fin N → Z) (i : Fin N) (t : ℝ) :
    pathTestLoss ℓ R P_test lam S i t = testRisk ℓ P_test (pathMinimizer ℓ R lam S i t) := by rfl

theorem pathTestLoss_zero {d N : ℕ} {Z : Type*} [MeasurableSpace Z]
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (R : EuclideanSpace ℝ (Fin d) → ℝ)
    (P_test : Measure Z) (lam : ℝ) (S : Fin N → Z) (i : Fin N) :
    pathTestLoss ℓ R P_test lam S i 0 = testRisk ℓ P_test (fullMinimizer ℓ R lam S) := by
  simp

theorem pathTestLoss_one {d N : ℕ} {Z : Type*} [MeasurableSpace Z]
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (R : EuclideanSpace ℝ (Fin d) → ℝ)
    (P_test : Measure Z) (lam : ℝ) (S : Fin N → Z) (i : Fin N) :
    pathTestLoss ℓ R P_test lam S i 1 = testRisk ℓ P_test (deletedMinimizer ℓ R lam S i) := by
  simp

/-- Pointwise change in test loss `Δ_i := L(ŵ_{-i}) - L(ŵ)` upon deleting training example `i`. -/
noncomputable def deletionLossDiff {d N : ℕ} {Z : Type*} [MeasurableSpace Z]
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (R : EuclideanSpace ℝ (Fin d) → ℝ)
    (P_test : Measure Z) (lam : ℝ) (S : Fin N → Z) (i : Fin N) : ℝ :=
  testRisk ℓ P_test (deletedMinimizer ℓ R lam S i) -
    testRisk ℓ P_test (fullMinimizer ℓ R lam S)

theorem deletionLossDiff_def {d N : ℕ} {Z : Type*} [MeasurableSpace Z]
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (R : EuclideanSpace ℝ (Fin d) → ℝ)
    (P_test : Measure Z) (lam : ℝ) (S : Fin N → Z) :
    deletionLossDiff ℓ R P_test lam S = fun i ↦
      testRisk ℓ P_test (deletedMinimizer ℓ R lam S i) -
        testRisk ℓ P_test (fullMinimizer ℓ R lam S) := by rfl

@[simp]
theorem deletionLossDiff_apply {d N : ℕ} {Z : Type*} [MeasurableSpace Z]
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (R : EuclideanSpace ℝ (Fin d) → ℝ)
    (P_test : Measure Z) (lam : ℝ) (S : Fin N → Z) (i : Fin N) :
    deletionLossDiff ℓ R P_test lam S i =
      testRisk ℓ P_test (deletedMinimizer ℓ R lam S i) -
        testRisk ℓ P_test (fullMinimizer ℓ R lam S) := by rfl

/-- Expected test loss `(1 / N) ∑_{i=1}^N L(ŵ_{-i})` after deleting a single uniformly chosen
training example from a sample of size `N`. -/
noncomputable def expectedDeletedTestLoss {d N : ℕ} {Z : Type*} [MeasurableSpace Z]
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (R : EuclideanSpace ℝ (Fin d) → ℝ)
    (P_test : Measure Z) (lam : ℝ) (S : Fin N → Z) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, testRisk ℓ P_test (deletedMinimizer ℓ R lam S i)

theorem expectedDeletedTestLoss_def {d N : ℕ} {Z : Type*} [MeasurableSpace Z]
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (R : EuclideanSpace ℝ (Fin d) → ℝ)
    (P_test : Measure Z) (lam : ℝ) (S : Fin N → Z) :
    expectedDeletedTestLoss ℓ R P_test lam S =
      (N : ℝ)⁻¹ * ∑ i : Fin N, testRisk ℓ P_test (deletedMinimizer ℓ R lam S i) := by rfl

/-- Full-sample Hessian operator `H_0 := ∇²F_S(ŵ)`. -/
noncomputable def fullHessian {d N : ℕ} {Z : Type*}
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (R : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : ℝ) (S : Fin N → Z) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  hessianOp (empiricalObjective ℓ R lam S) (fullMinimizer ℓ R lam S)

theorem fullHessian_def {d N : ℕ} {Z : Type*}
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (R : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : ℝ) (S : Fin N → Z) :
    fullHessian ℓ R lam S =
      hessianOp (empiricalObjective ℓ R lam S) (fullMinimizer ℓ R lam S) := by rfl

/-- Deletion-path Hessian operator `H_{i,t} := ∇²F_{S,t,i}(w_i(t))`. -/
noncomputable def pathHessian {d N : ℕ} {Z : Type*}
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (R : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : ℝ) (S : Fin N → Z) (i : Fin N) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  hessianOp (pathObjective ℓ R lam S i t) (pathMinimizer ℓ R lam S i t)

theorem pathHessian_def {d N : ℕ} {Z : Type*}
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (R : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : ℝ) (S : Fin N → Z) (i : Fin N) (t : ℝ) :
    pathHessian ℓ R lam S i t =
      hessianOp (pathObjective ℓ R lam S i t) (pathMinimizer ℓ R lam S i t) := by rfl

@[simp]
theorem pathHessian_zero {d N : ℕ} {Z : Type*}
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (R : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : ℝ) (S : Fin N → Z) (i : Fin N) :
    pathHessian ℓ R lam S i 0 = fullHessian ℓ R lam S := by
  simp [pathHessian_def, fullHessian_def]

/-- First-order deletion descent scalar
`D := ⟨∇L(ŵ), H_0⁻¹ ((-1 / λ) ∑_{i=1}^N ∇ℓ(ŵ; z_i))⟩`. -/
noncomputable def deletionDescentScalar {d N : ℕ} {Z : Type*} [MeasurableSpace Z]
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (R : EuclideanSpace ℝ (Fin d) → ℝ)
    (P_test : Measure Z) (lam : ℝ) (S : Fin N → Z) : ℝ :=
  ⟪gradient (testRisk ℓ P_test) (fullMinimizer ℓ R lam S),
    hessianInv (empiricalObjective ℓ R lam S) (fullMinimizer ℓ R lam S)
      ((-1 / lam) • ∑ i : Fin N, gradient (fun w ↦ ℓ w (S i)) (fullMinimizer ℓ R lam S))⟫

theorem deletionDescentScalar_def {d N : ℕ} {Z : Type*} [MeasurableSpace Z]
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (R : EuclideanSpace ℝ (Fin d) → ℝ)
    (P_test : Measure Z) (lam : ℝ) (S : Fin N → Z) :
    deletionDescentScalar ℓ R P_test lam S =
      ⟪gradient (testRisk ℓ P_test) (fullMinimizer ℓ R lam S),
        hessianInv (empiricalObjective ℓ R lam S) (fullMinimizer ℓ R lam S)
          ((-1 / lam) • ∑ i : Fin N, gradient (fun w ↦ ℓ w (S i)) (fullMinimizer ℓ R lam S))⟫ := by
  rfl

/-- Uniform deletion-path curvature bound constant
`C := 3 H G² / α² + (G³ / α³) (N β + λ β_R)`. -/
noncomputable def curvatureBoundConst (N : ℕ) (G H β β_R lam α : ℝ) : ℝ :=
  3 * H * G ^ 2 / α ^ 2 + G ^ 3 / α ^ 3 * ((N : ℝ) * β + lam * β_R)

theorem curvatureBoundConst_def (N : ℕ) (G H β β_R lam α : ℝ) :
    curvatureBoundConst N G H β β_R lam α =
      3 * H * G ^ 2 / α ^ 2 + G ^ 3 / α ^ 3 * ((N : ℝ) * β + lam * β_R) := by rfl

/-! ### Smoothness and Strong Convexity Assumptions -/

/-- Smooth loss condition: for every `z`, `ℓ(·; z)` is `C²`, has gradient norm bounded by `G`,
Hessian operator norm bounded by `H`, and `β`-Lipschitz Hessian. -/
structure SmoothLoss {d : ℕ} {Z : Type*} (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (G H β : ℝ) : Prop where
  /-- Twice continuous differentiability in the parameter `w`. -/
  contDiff : ∀ z, ContDiff ℝ 2 (fun w ↦ ℓ w z)
  /-- Uniform gradient norm bound `‖∇ℓ(w; z)‖ ≤ G`. -/
  grad_norm_le : ∀ w z, ‖gradient (fun u ↦ ℓ u z) w‖ ≤ G
  /-- Uniform Hessian operator-norm bound `‖∇²ℓ(w; z)‖_op ≤ H`. -/
  hessian_norm_le : ∀ w z, ‖hessianOp (fun u ↦ ℓ u z) w‖ ≤ H
  /-- `β`-Lipschitz continuity of `w ↦ ∇²ℓ(w; z)`. -/
  hessian_lipschitz : ∀ w v z,
    ‖hessianOp (fun u ↦ ℓ u z) w - hessianOp (fun u ↦ ℓ u z) v‖ ≤ β * ‖w - v‖
  /-- Nonnegativity of the Lipschitz modulus `β`. -/
  β_nonneg : 0 ≤ β

/-- Verbatim smooth-regularizer condition including the global gradient bound `‖∇R(w)‖ ≤ G_R`
alongside `C²` regularity, Hessian operator-norm bound `H_R`, and `β_R`-Lipschitz Hessian. -/
structure SmoothRegularizerLiteral {d : ℕ} (R : EuclideanSpace ℝ (Fin d) → ℝ)
    (G_R H_R β_R : ℝ) : Prop where
  /-- Twice continuous differentiability of `R`. -/
  contDiff : ContDiff ℝ 2 R
  /-- Global regularizer gradient bound `‖∇R(w)‖ ≤ G_R`. -/
  grad_norm_le : ∀ w, ‖gradient R w‖ ≤ G_R
  /-- Global regularizer Hessian operator-norm bound `‖∇²R(w)‖_op ≤ H_R`. -/
  hessian_norm_le : ∀ w, ‖hessianOp R w‖ ≤ H_R
  /-- `β_R`-Lipschitz continuity of `∇²R`. -/
  hessian_lipschitz : ∀ w v, ‖hessianOp R w - hessianOp R v‖ ≤ β_R * ‖w - v‖
  /-- Nonnegativity of `β_R`. -/
  β_R_nonneg : 0 ≤ β_R

/-- Smooth regularizer condition omitting the unused global gradient bound `G_R`: `R` is `C²`,
has Hessian operator norm bounded by `H_R`, and has `β_R`-Lipschitz Hessian. -/
structure SmoothRegularizer {d : ℕ} (R : EuclideanSpace ℝ (Fin d) → ℝ)
    (H_R β_R : ℝ) : Prop where
  /-- Twice continuous differentiability of `R`. -/
  contDiff : ContDiff ℝ 2 R
  /-- Global regularizer Hessian operator-norm bound `‖∇²R(w)‖_op ≤ H_R`. -/
  hessian_norm_le : ∀ w, ‖hessianOp R w‖ ≤ H_R
  /-- `β_R`-Lipschitz continuity of `∇²R`. -/
  hessian_lipschitz : ∀ w v, ‖hessianOp R w - hessianOp R v‖ ≤ β_R * ‖w - v‖
  /-- Nonnegativity of `β_R`. -/
  β_R_nonneg : 0 ≤ β_R

/-- Projection from `SmoothRegularizerLiteral` to `SmoothRegularizer`. -/
theorem SmoothRegularizerLiteral.toSmoothRegularizer {d : ℕ}
    {R : EuclideanSpace ℝ (Fin d) → ℝ} {G_R H_R β_R : ℝ}
    (h : SmoothRegularizerLiteral R G_R H_R β_R) :
    SmoothRegularizer R H_R β_R :=
  ⟨h.contDiff, h.hessian_norm_le, h.hessian_lipschitz, h.β_R_nonneg⟩

/-- Uniform sample strong convexity: for every finite sample `S`, `F_S` is `α`-strongly convex
(`∇²F_S(w) ⪰ α I_d` for all `w`). -/
def AllSamplesStronglyConvex {d : ℕ} {Z : Type*}
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (R : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam α : ℝ) : Prop :=
  ∀ (m : ℕ) (S : Fin m → Z), IsStronglyConvexHessian (empiricalObjective ℓ R lam S) α

@[simp]
theorem allSamplesStronglyConvex_iff {d : ℕ} {Z : Type*}
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (R : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam α : ℝ) :
    AllSamplesStronglyConvex ℓ R lam α ↔
      ∀ (m : ℕ) (S : Fin m → Z), IsStronglyConvexHessian (empiricalObjective ℓ R lam S) α := by
  rfl

/-! ### Inherited Smoothness and Strong Convexity of `F_S`, `F_{S,-i}`, and `F_{S,t,i}` -/

/-- `F_S` is `C²` under `SmoothLoss` and `SmoothRegularizer`. -/
theorem contDiff_empiricalObjective {d N : ℕ} {Z : Type*}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {R : EuclideanSpace ℝ (Fin d) → ℝ}
    {G H β H_R β_R : ℝ} (hL : SmoothLoss ℓ G H β) (hR : SmoothRegularizer R H_R β_R)
    (lam : ℝ) (S : Fin N → Z) :
    ContDiff ℝ 2 (empiricalObjective ℓ R lam S) :=
  (ContDiff.sum fun i _ ↦ hL.contDiff (S i)).add (contDiff_const.mul hR.contDiff)

/-- `F_{S,-i}` is `C²` under `SmoothLoss` and `SmoothRegularizer`. -/
theorem contDiff_deletedObjective {d N : ℕ} {Z : Type*}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {R : EuclideanSpace ℝ (Fin d) → ℝ}
    {G H β H_R β_R : ℝ} (hL : SmoothLoss ℓ G H β) (hR : SmoothRegularizer R H_R β_R)
    (lam : ℝ) (S : Fin N → Z) (i : Fin N) :
    ContDiff ℝ 2 (deletedObjective ℓ R lam S i) :=
  (contDiff_empiricalObjective hL hR lam S).sub (hL.contDiff (S i))

/-- `F_{S,t,i}` is `C²` under `SmoothLoss` and `SmoothRegularizer`. -/
theorem contDiff_pathObjective {d N : ℕ} {Z : Type*}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {R : EuclideanSpace ℝ (Fin d) → ℝ}
    {G H β H_R β_R : ℝ} (hL : SmoothLoss ℓ G H β) (hR : SmoothRegularizer R H_R β_R)
    (lam : ℝ) (S : Fin N → Z) (i : Fin N) (t : ℝ) :
    ContDiff ℝ 2 (pathObjective ℓ R lam S i t) :=
  (contDiff_empiricalObjective hL hR lam S).sub (contDiff_const.mul (hL.contDiff (S i)))

/-- Re-indexing identity expressing `F_{S,-i}` as `F_{S ∘ i.succAbove}` on a `(m + 1)`-sample. -/
theorem deletedObjective_eq_empiricalObjective_succAbove {d m : ℕ} {Z : Type*}
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (R : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : ℝ) (S : Fin (m + 1) → Z) (i : Fin (m + 1)) :
    deletedObjective ℓ R lam S i = empiricalObjective ℓ R lam (S ∘ i.succAbove) := by
  ext w
  simp only [deletedObjective_apply, empiricalObjective_apply, Function.comp_apply]
  rw [Fin.sum_univ_succAbove (fun j ↦ ℓ w (S j)) i]
  ring

/-- `F_{S,-i}` inherits `α`-strong convexity from `AllSamplesStronglyConvex`. -/
theorem stronglyConvex_deletedObjective {d N : ℕ} {Z : Type*}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {R : EuclideanSpace ℝ (Fin d) → ℝ}
    {lam α : ℝ} (hSC : AllSamplesStronglyConvex ℓ R lam α)
    (S : Fin N → Z) (i : Fin N) :
    IsStronglyConvexHessian (deletedObjective ℓ R lam S i) α := by
  rcases N with _ | m
  · exact Fin.elim0 i
  · rw [deletedObjective_eq_empiricalObjective_succAbove]
    exact hSC m (S ∘ i.succAbove)

/-- `F_{S,t,i}` is `α`-strongly convex for every `t ∈ [0, 1]`. -/
theorem stronglyConvex_pathObjective_of_mem_Icc {d N : ℕ} {Z : Type*}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {R : EuclideanSpace ℝ (Fin d) → ℝ}
    {G H β H_R β_R lam α : ℝ}
    (hL : SmoothLoss ℓ G H β) (hR : SmoothRegularizer R H_R β_R)
    (hSC : AllSamplesStronglyConvex ℓ R lam α)
    (S : Fin N → Z) (i : Fin N) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsStronglyConvexHessian (pathObjective ℓ R lam S i t) α := by
  rw [isStronglyConvexHessian_iff]
  intro w v
  have h1 : ContDiff ℝ 2 (empiricalObjective ℓ R lam S) := contDiff_empiricalObjective hL hR lam S
  have h2 : ContDiff ℝ 2 (deletedObjective ℓ R lam S i) := contDiff_deletedObjective hL hR lam S i
  have hcomb : pathObjective ℓ R lam S i t =
      fun u ↦ (1 - t) * empiricalObjective ℓ R lam S u + t * deletedObjective ℓ R lam S i u := by
    ext u; exact pathObjective_eq_affine_comb ℓ R lam S i t u
  rw [hcomb, hessianOp_add_of_contDiff_two (contDiff_const.mul h1) (contDiff_const.mul h2) w,
    hessianOp_const_mul_of_contDiff_two (1 - t) h1 w,
    hessianOp_const_mul_of_contDiff_two t h2 w]
  simp only [add_apply, smul_apply, inner_add_left, real_inner_smul_left]
  have hFS := (isStronglyConvexHessian_iff _ _).mp (hSC N S) w v
  have hFdel := (isStronglyConvexHessian_iff _ _).mp (stronglyConvex_deletedObjective hSC S i) w v
  have ht0 : 0 ≤ t := ht.1
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  nlinarith

/-- Gradient formula for `F_S(w)`. -/
theorem gradient_empiricalObjective {d N : ℕ} {Z : Type*}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {R : EuclideanSpace ℝ (Fin d) → ℝ}
    {G H β H_R β_R : ℝ} (hL : SmoothLoss ℓ G H β) (hR : SmoothRegularizer R H_R β_R)
    (lam : ℝ) (S : Fin N → Z) (w : EuclideanSpace ℝ (Fin d)) :
    gradient (empiricalObjective ℓ R lam S) w =
      (∑ i : Fin N, gradient (fun u ↦ ℓ u (S i)) w) + lam • gradient R w := by
  have hsum : ContDiff ℝ 2 (fun u ↦ ∑ i : Fin N, ℓ u (S i)) :=
    ContDiff.sum fun i _ ↦ hL.contDiff (S i)
  rw [empiricalObjective_def, gradient_add_of_contDiff_two hsum (contDiff_const.mul hR.contDiff) w,
    gradient_finset_sum_of_contDiff_two Finset.univ (fun i _ ↦ hL.contDiff (S i)) w,
    gradient_const_mul_of_contDiff_two lam hR.contDiff w]

/-- Gradient formula for `F_{S,-i}(w)`. -/
theorem gradient_deletedObjective {d N : ℕ} {Z : Type*}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {R : EuclideanSpace ℝ (Fin d) → ℝ}
    {G H β H_R β_R : ℝ} (hL : SmoothLoss ℓ G H β) (hR : SmoothRegularizer R H_R β_R)
    (lam : ℝ) (S : Fin N → Z) (i : Fin N) (w : EuclideanSpace ℝ (Fin d)) :
    gradient (deletedObjective ℓ R lam S i) w =
      gradient (empiricalObjective ℓ R lam S) w - gradient (fun u ↦ ℓ u (S i)) w := by
  rw [deletedObjective_def]
  exact gradient_sub_of_contDiff_two (contDiff_empiricalObjective hL hR lam S)
    (hL.contDiff (S i)) w

/-- Gradient formula for `F_{S,t,i}(w)`. -/
theorem gradient_pathObjective {d N : ℕ} {Z : Type*}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {R : EuclideanSpace ℝ (Fin d) → ℝ}
    {G H β H_R β_R : ℝ} (hL : SmoothLoss ℓ G H β) (hR : SmoothRegularizer R H_R β_R)
    (lam : ℝ) (S : Fin N → Z) (i : Fin N) (t : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    gradient (pathObjective ℓ R lam S i t) w =
      gradient (empiricalObjective ℓ R lam S) w - t • gradient (fun u ↦ ℓ u (S i)) w := by
  rw [pathObjective_def,
    gradient_sub_of_contDiff_two (contDiff_empiricalObjective hL hR lam S)
      (contDiff_const.mul (hL.contDiff (S i))) w,
    gradient_const_mul_of_contDiff_two t (hL.contDiff (S i)) w]

/-- Hessian formula for `F_S(w)`. -/
theorem hessianOp_empiricalObjective {d N : ℕ} {Z : Type*}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {R : EuclideanSpace ℝ (Fin d) → ℝ}
    {G H β H_R β_R : ℝ} (hL : SmoothLoss ℓ G H β) (hR : SmoothRegularizer R H_R β_R)
    (lam : ℝ) (S : Fin N → Z) (w : EuclideanSpace ℝ (Fin d)) :
    hessianOp (empiricalObjective ℓ R lam S) w =
      (∑ i : Fin N, hessianOp (fun u ↦ ℓ u (S i)) w) + lam • hessianOp R w := by
  have hsum : ContDiff ℝ 2 (fun u ↦ ∑ i : Fin N, ℓ u (S i)) :=
    ContDiff.sum fun i _ ↦ hL.contDiff (S i)
  rw [empiricalObjective_def,
    hessianOp_add_of_contDiff_two hsum (contDiff_const.mul hR.contDiff) w,
    hessianOp_finset_sum_of_contDiff_two Finset.univ (fun i _ ↦ hL.contDiff (S i)) w,
    hessianOp_const_mul_of_contDiff_two lam hR.contDiff w]

/-- Hessian formula for `F_{S,-i}(w)`. -/
theorem hessianOp_deletedObjective {d N : ℕ} {Z : Type*}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {R : EuclideanSpace ℝ (Fin d) → ℝ}
    {G H β H_R β_R : ℝ} (hL : SmoothLoss ℓ G H β) (hR : SmoothRegularizer R H_R β_R)
    (lam : ℝ) (S : Fin N → Z) (i : Fin N) (w : EuclideanSpace ℝ (Fin d)) :
    hessianOp (deletedObjective ℓ R lam S i) w =
      hessianOp (empiricalObjective ℓ R lam S) w - hessianOp (fun u ↦ ℓ u (S i)) w := by
  rw [deletedObjective_def]
  exact hessianOp_sub_of_contDiff_two (contDiff_empiricalObjective hL hR lam S)
    (hL.contDiff (S i)) w

/-- Hessian formula for `F_{S,t,i}(w)`. -/
theorem hessianOp_pathObjective {d N : ℕ} {Z : Type*}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {R : EuclideanSpace ℝ (Fin d) → ℝ}
    {G H β H_R β_R : ℝ} (hL : SmoothLoss ℓ G H β) (hR : SmoothRegularizer R H_R β_R)
    (lam : ℝ) (S : Fin N → Z) (i : Fin N) (t : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    hessianOp (pathObjective ℓ R lam S i t) w =
      hessianOp (empiricalObjective ℓ R lam S) w - t • hessianOp (fun u ↦ ℓ u (S i)) w := by
  rw [pathObjective_def,
    hessianOp_sub_of_contDiff_two (contDiff_empiricalObjective hL hR lam S)
      (contDiff_const.mul (hL.contDiff (S i))) w,
    hessianOp_const_mul_of_contDiff_two t (hL.contDiff (S i)) w]

/-- `F_{S,t,i}` remains `(α / 2)`-strongly convex on the open neighborhood
`(-α / (2 (max H 0 + 1)), 1 + α / (2 (max H 0 + 1)))` of `[0, 1]` when `α > 0`, ensuring two-sided
differentiability of `w_i(t)` at the endpoints `t = 0` and `t = 1`. -/
theorem stronglyConvex_pathObjective_of_open_nhd {d N : ℕ} {Z : Type*}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {R : EuclideanSpace ℝ (Fin d) → ℝ}
    {G H β H_R β_R lam α : ℝ}
    (hL : SmoothLoss ℓ G H β) (hR : SmoothRegularizer R H_R β_R)
    (hSC : AllSamplesStronglyConvex ℓ R lam α) (hα : 0 < α)
    (S : Fin N → Z) (i : Fin N) {t : ℝ}
    (ht_lo : -(α / (2 * (max H 0 + 1))) < t)
    (ht_hi : t < 1 + α / (2 * (max H 0 + 1))) :
    IsStronglyConvexHessian (pathObjective ℓ R lam S i t) (α / 2) := by
  rw [isStronglyConvexHessian_iff]
  intro w v
  by_cases ht0 : t < 0
  · rw [hessianOp_pathObjective hL hR lam S i t w]
    simp only [sub_apply, smul_apply, inner_sub_left, real_inner_smul_left]
    have hFS := (isStronglyConvexHessian_iff _ _).mp (hSC N S) w v
    have hpert : |t * ⟪hessianOp (fun u ↦ ℓ u (S i)) w v, v⟫| ≤ (-t) * (max H 0 * ‖v‖ ^ 2) := by
      have h1 : |⟪hessianOp (fun u ↦ ℓ u (S i)) w v, v⟫| ≤
          ‖hessianOp (fun u ↦ ℓ u (S i)) w‖ * ‖v‖ ^ 2 := by
        calc |⟪hessianOp (fun u ↦ ℓ u (S i)) w v, v⟫|
            ≤ ‖hessianOp (fun u ↦ ℓ u (S i)) w v‖ * ‖v‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖hessianOp (fun u ↦ ℓ u (S i)) w‖ * ‖v‖) * ‖v‖ := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
          _ = ‖hessianOp (fun u ↦ ℓ u (S i)) w‖ * ‖v‖ ^ 2 := by ring
      have hHle : ‖hessianOp (fun u ↦ ℓ u (S i)) w‖ ≤ max H 0 :=
        (hL.hessian_norm_le w (S i)).trans (le_max_left H 0)
      have h2 : |⟪hessianOp (fun u ↦ ℓ u (S i)) w v, v⟫| ≤ max H 0 * ‖v‖ ^ 2 :=
        h1.trans (mul_le_mul_of_nonneg_right hHle (sq_nonneg ‖v‖))
      rw [abs_mul, abs_of_neg ht0]
      exact mul_le_mul_of_nonneg_left h2 (by linarith)
    have hden : 0 < 2 * (max H 0 + 1) := by positivity
    have ht_bound : (-t) * (2 * (max H 0 + 1)) < α := by
      have : -t < α / (2 * (max H 0 + 1)) := by linarith
      exact (lt_div_iff₀ hden).mp this
    have hcoef : (-t) * max H 0 ≤ α / 2 := by
      have : 0 ≤ -t := by linarith
      nlinarith [le_max_right H 0]
    have hpert' : |t * ⟪hessianOp (fun u ↦ ℓ u (S i)) w v, v⟫| ≤ α / 2 * ‖v‖ ^ 2 := by
      calc |t * ⟪hessianOp (fun u ↦ ℓ u (S i)) w v, v⟫|
          ≤ ((-t) * max H 0) * ‖v‖ ^ 2 := by linarith [hpert]
        _ ≤ α / 2 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖v‖)
    have habs := (abs_le.mp hpert').2
    linarith
  · by_cases ht1 : t ≤ 1
    · have hIcc :=
        (isStronglyConvexHessian_iff _ _).mp
          (stronglyConvex_pathObjective_of_mem_Icc hL hR hSC S i ⟨not_lt.mp ht0, ht1⟩) w v
      nlinarith [sq_nonneg ‖v‖]
    · have ht_gt1 : 1 < t := not_le.mp ht1
      have hcomb : pathObjective ℓ R lam S i t =
          fun u ↦ deletedObjective ℓ R lam S i u - (t - 1) * ℓ u (S i) := by
        ext u; simp [pathObjective_apply, deletedObjective_apply]; ring
      rw [hcomb, hessianOp_sub_of_contDiff_two (contDiff_deletedObjective hL hR lam S i)
        (contDiff_const.mul (hL.contDiff (S i))) w,
        hessianOp_const_mul_of_contDiff_two (t - 1) (hL.contDiff (S i)) w]
      simp only [sub_apply, smul_apply, inner_sub_left, real_inner_smul_left]
      have hFdel :=
        (isStronglyConvexHessian_iff _ _).mp (stronglyConvex_deletedObjective hSC S i) w v
      have hpert : |(t - 1) * ⟪hessianOp (fun u ↦ ℓ u (S i)) w v, v⟫| ≤
          (t - 1) * (max H 0 * ‖v‖ ^ 2) := by
        have h1 : |⟪hessianOp (fun u ↦ ℓ u (S i)) w v, v⟫| ≤
            ‖hessianOp (fun u ↦ ℓ u (S i)) w‖ * ‖v‖ ^ 2 := by
          calc |⟪hessianOp (fun u ↦ ℓ u (S i)) w v, v⟫|
              ≤ ‖hessianOp (fun u ↦ ℓ u (S i)) w v‖ * ‖v‖ := abs_real_inner_le_norm _ _
            _ ≤ (‖hessianOp (fun u ↦ ℓ u (S i)) w‖ * ‖v‖) * ‖v‖ := by
              gcongr; exact ContinuousLinearMap.le_opNorm _ _
            _ = ‖hessianOp (fun u ↦ ℓ u (S i)) w‖ * ‖v‖ ^ 2 := by ring
        have hHle : ‖hessianOp (fun u ↦ ℓ u (S i)) w‖ ≤ max H 0 :=
          (hL.hessian_norm_le w (S i)).trans (le_max_left H 0)
        have h2 : |⟪hessianOp (fun u ↦ ℓ u (S i)) w v, v⟫| ≤ max H 0 * ‖v‖ ^ 2 :=
          h1.trans (mul_le_mul_of_nonneg_right hHle (sq_nonneg ‖v‖))
        rw [abs_mul, abs_of_pos (sub_pos.mpr ht_gt1)]
        exact mul_le_mul_of_nonneg_left h2 (by linarith)
      have hden : 0 < 2 * (max H 0 + 1) := by positivity
      have ht_bound : (t - 1) * (2 * (max H 0 + 1)) < α := by
        have : t - 1 < α / (2 * (max H 0 + 1)) := by linarith
        exact (lt_div_iff₀ hden).mp this
      have hcoef : (t - 1) * max H 0 ≤ α / 2 := by
        have : 0 ≤ t - 1 := by linarith
        nlinarith [le_max_right H 0]
      have hpert' : |(t - 1) * ⟪hessianOp (fun u ↦ ℓ u (S i)) w v, v⟫| ≤ α / 2 * ‖v‖ ^ 2 := by
        calc |(t - 1) * ⟪hessianOp (fun u ↦ ℓ u (S i)) w v, v⟫|
            ≤ ((t - 1) * max H 0) * ‖v‖ ^ 2 := by linarith [hpert]
          _ ≤ α / 2 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖v‖)
      have habs := (abs_le.mp hpert').2
      linarith

/-! ### Ridge Regression Carriers and Spectral Quantities -/

/-- Squared linear-prediction loss `ℓ(w; (x, y)) := (⟨w, x⟩ - y)²` for ridge regression. -/
noncomputable def ridgeLoss {d : ℕ} (w : EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  (⟪w, z.1⟫ - z.2) ^ 2

theorem ridgeLoss_def {d : ℕ} :
    ridgeLoss (d := d) = fun w z ↦ (⟪w, z.1⟫ - z.2) ^ 2 := by rfl

@[simp]
theorem ridgeLoss_apply {d : ℕ} (w : EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d) × ℝ) :
    ridgeLoss w z = (⟪w, z.1⟫ - z.2) ^ 2 := by rfl

/-- Squared Euclidean norm regularizer `R(w) := ‖w‖²` for ridge regression. -/
noncomputable def ridgeRegularizer {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖w‖ ^ 2

theorem ridgeRegularizer_def {d : ℕ} :
    ridgeRegularizer (d := d) = fun w ↦ ‖w‖ ^ 2 := by rfl

@[simp]
theorem ridgeRegularizer_apply {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    ridgeRegularizer w = ‖w‖ ^ 2 := by rfl

/-- Noisy linear-regression training sample `z_i = (x_i, ⟨w_⋆, x_i⟩ + η_i)`. -/
noncomputable def ridgeSample {d N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (w_star : EuclideanSpace ℝ (Fin d)) (η : Fin N → ℝ) (i : Fin N) :
    EuclideanSpace ℝ (Fin d) × ℝ :=
  (x i, ⟪w_star, x i⟫ + η i)

theorem ridgeSample_def {d N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (w_star : EuclideanSpace ℝ (Fin d)) (η : Fin N → ℝ) :
    ridgeSample x w_star η = fun i ↦ (x i, ⟪w_star, x i⟫ + η i) := by rfl

@[simp]
theorem ridgeSample_apply {d N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (w_star : EuclideanSpace ℝ (Fin d)) (η : Fin N → ℝ) (i : Fin N) :
    ridgeSample x w_star η i = (x i, ⟪w_star, x i⟫ + η i) := by rfl

/-- Product Gaussian label-noise distribution `N(0, σ² I_N)` on `Fin N → ℝ`. -/
noncomputable def ridgeNoiseMeasure (N : ℕ) (σ : ℝ) : Measure (Fin N → ℝ) :=
  Measure.pi fun _ : Fin N ↦ ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩

theorem ridgeNoiseMeasure_def (N : ℕ) (σ : ℝ) :
    ridgeNoiseMeasure N σ =
      Measure.pi fun _ : Fin N ↦ ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ := by
  rfl

/-- Clean isotropic test distribution condition: `x = z.1` is square-integrable with covariance
`E[x xᵀ] = I_d` and noiseless target `y = ⟨w_⋆, x⟩` almost surely under `P_test`. -/
structure IsCleanIsotropicTestDist {d : ℕ}
    (P_test : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (w_star : EuclideanSpace ℝ (Fin d)) : Prop where
  /-- Square-integrability of the feature vector `x = z.1` under `P_test`. -/
  integrable_norm_sq : Integrable (fun z ↦ ‖z.1‖ ^ 2) P_test
  /-- Clean test labels `y = ⟨w_⋆, x⟩` almost surely under `P_test`. -/
  label_ae_eq : ∀ᵐ z ∂P_test, z.2 = ⟪w_star, z.1⟫
  /-- Isotropic test feature covariance `E[⟨u, x⟩ ⟨v, x⟩] = ⟨u, v⟩` for all `u, v ∈ ℝ^d`. -/
  cov_isotropic : ∀ u v : EuclideanSpace ℝ (Fin d),
    ∫ z, ⟪u, z.1⟫ * ⟪v, z.1⟫ ∂P_test = ⟪u, v⟫

/-- Feature Gram matrix `M := X Xᵀ = ∑_{i=1}^N x_i x_iᵀ` in `Matrix (Fin d) (Fin d) ℝ`. -/
def ridgeGramMatrix {d N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun a b ↦ ∑ i : Fin N, x i a * x i b

theorem ridgeGramMatrix_def {d N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    ridgeGramMatrix x = fun a b ↦ ∑ i : Fin N, x i a * x i b := by rfl

@[simp]
theorem ridgeGramMatrix_apply {d N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (a b : Fin d) :
    ridgeGramMatrix x a b = ∑ i : Fin N, x i a * x i b := by rfl

/-- The feature Gram matrix `M = X Xᵀ` is real symmetric (`Matrix.IsHermitian`). -/
theorem ridgeGramMatrix_isHermitian {d N : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    (ridgeGramMatrix x).IsHermitian := by
  ext a b
  simp [Matrix.conjTranspose_apply, ridgeGramMatrix_apply, mul_comm]

/-- Largest eigenvalue `μ_max := max_j μ_j` of the Gram matrix `M = X Xᵀ` for `d ≥ 1`. -/
noncomputable def ridgeMaxEigenvalue {d N : ℕ} [NeZero d]
    (x : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (ridgeGramMatrix_isHermitian x).eigenvalues

theorem ridgeMaxEigenvalue_def {d N : ℕ} [NeZero d]
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    ridgeMaxEigenvalue x =
      Finset.univ.sup' Finset.univ_nonempty (ridgeGramMatrix_isHermitian x).eigenvalues := by
  rfl

/-- Pointwise signal-to-noise ratio `SNR := R² ‖w_⋆‖² / σ²` for ridge regression. -/
noncomputable def ridgeSNR {d : ℕ} (R_feat : ℝ)
    (w_star : EuclideanSpace ℝ (Fin d)) (σ : ℝ) : ℝ :=
  R_feat ^ 2 * ‖w_star‖ ^ 2 / σ ^ 2

theorem ridgeSNR_def {d : ℕ} (R_feat : ℝ)
    (w_star : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    ridgeSNR R_feat w_star σ = R_feat ^ 2 * ‖w_star‖ ^ 2 / σ ^ 2 := by rfl

@[simp]
theorem ridgeSNR_apply {d : ℕ} (R_feat : ℝ)
    (w_star : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    ridgeSNR R_feat w_star σ = R_feat ^ 2 * ‖w_star‖ ^ 2 / σ ^ 2 := by rfl

/-- Ridge-regression expected curvature bound constant
`2 (3 R⁴ / λ² ‖w_⋆‖² + σ² (R² / λ² + (19 / 4) R⁴ / λ³ + (3 / 4) R⁶ / λ⁴))`. -/
noncomputable def ridgeCurvatureConst {d : ℕ} (R_feat lam σ : ℝ)
    (w_star : EuclideanSpace ℝ (Fin d)) : ℝ :=
  2 * (3 * R_feat ^ 4 / lam ^ 2 * ‖w_star‖ ^ 2 +
    σ ^ 2 * (R_feat ^ 2 / lam ^ 2 + 19 / 4 * (R_feat ^ 4 / lam ^ 3) +
      3 / 4 * (R_feat ^ 6 / lam ^ 4)))

theorem ridgeCurvatureConst_def {d : ℕ} (R_feat lam σ : ℝ)
    (w_star : EuclideanSpace ℝ (Fin d)) :
    ridgeCurvatureConst R_feat lam σ w_star =
      2 * (3 * R_feat ^ 4 / lam ^ 2 * ‖w_star‖ ^ 2 +
        σ ^ 2 * (R_feat ^ 2 / lam ^ 2 + 19 / 4 * (R_feat ^ 4 / lam ^ 3) +
          3 / 4 * (R_feat ^ 6 / lam ^ 4))) := by rfl

/-- Ridge-regression spectral expected descent scalar
`2 ∑_{j=1}^d (μ_j / (μ_j + λ)³) (σ² - λ w̃_j²)`, where `M = U diag(μ_j) Uᵀ` and `w̃ = Uᵀ w_⋆`. -/
noncomputable def ridgeExpectedDescentScalar {d N : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w_star : EuclideanSpace ℝ (Fin d))
    (lam σ : ℝ) : ℝ :=
  2 * ∑ j : Fin d,
    (ridgeGramMatrix_isHermitian x).eigenvalues j /
      ((ridgeGramMatrix_isHermitian x).eigenvalues j + lam) ^ 3 *
      (σ ^ 2 - lam * ⟪(ridgeGramMatrix_isHermitian x).eigenvectorBasis j, w_star⟫ ^ 2)

theorem ridgeExpectedDescentScalar_def {d N : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w_star : EuclideanSpace ℝ (Fin d))
    (lam σ : ℝ) :
    ridgeExpectedDescentScalar x w_star lam σ =
      2 * ∑ j : Fin d,
        (ridgeGramMatrix_isHermitian x).eigenvalues j /
          ((ridgeGramMatrix_isHermitian x).eigenvalues j + lam) ^ 3 *
          (σ ^ 2 - lam * ⟪(ridgeGramMatrix_isHermitian x).eigenvectorBasis j, w_star⟫ ^ 2) := by
  rfl

/-- Constant-tuning margin `2 (1 - k_3) / (1 + k_1)³ - (1 + 2 k_2)` for the ridge-regression
SNR threshold. -/
noncomputable def ridgeThresholdGap (k₁ k₂ k₃ : ℝ) : ℝ :=
  2 * (1 - k₃) / (1 + k₁) ^ 3 - (1 + 2 * k₂)

theorem ridgeThresholdGap_def (k₁ k₂ k₃ : ℝ) :
    ridgeThresholdGap k₁ k₂ k₃ = 2 * (1 - k₃) / (1 + k₁) ^ 3 - (1 + 2 * k₂) := by rfl

@[simp]
theorem ridgeThresholdGap_apply (k₁ k₂ k₃ : ℝ) :
    ridgeThresholdGap k₁ k₂ k₃ = 2 * (1 - k₃) / (1 + k₁) ^ 3 - (1 + 2 * k₂) := by rfl

end Papers.arxiv_2605_00298
