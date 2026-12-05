module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyuan Ye, Xue-Xin Wei, "A Flow Matching
   Framework for Neural Representational Dissimilarity", arXiv:2609.31544 (v1),
   https://arxiv.org/abs/2609.31544v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_31544.Defs
public import TauCeti.Analysis.ODE.DysonSeries
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Affine Gaussian Flows, Moment ODEs, and Continuous Normalizing Flow Log-Density

This module formalizes the affine-flow Gaussian preservation theory, deterministic mean and
covariance ordinary differential equations, closed-form Gaussian endpoint Jeffreys divergence,
Liouville determinant-trace identity, and continuous normalizing flow change-of-variables
log-density formula of Zeyuan Ye and Xue-Xin Wei, *A Flow Matching Framework for Neural
Representational Dissimilarity* (`arXiv:2609.31544v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_31544.affineVel`, `centeredAffineVel_eq_affineVel`: state-affine velocity
  $v(x, t) = A_t x + r_t$ and bridge from `centeredAffineVel`.
- `Papers.arxiv_2609_31544.affinePropagator`, `affineShift`, `affineFlowMap`,
  `eq_affineFlowMap_of_hasDerivWithinAt`, `map_affineFlowMap_multivariateGaussian`,
  `map_affineFlowMap_stdGaussianSource`: propagator $\Phi_t$, shift $\eta_t$, affine flow map
  $T_t(x_0) = \Phi_t x_0 + \eta_t$, Grönwall uniqueness on $[0, 1]$, and Gaussian pushforwards.
- `Papers.arxiv_2609_31544.affineMean`, `affineCov`, `hasDerivWithinAt_affineMean`,
  `eq_affineMean_of_hasDerivWithinAt`, `hasDerivWithinAt_affineCov`,
  `eq_affineCov_of_hasDerivWithinAt`, `posDef_affineCov`, `flowJeffreysReal_affineEndpoint`:
  moment ODEs and uniqueness, positive-definiteness preservation, and endpoint Jeffreys formula.
- `Papers.arxiv_2609_31544.log_det_affinePropagator`, `affineFlowInv`, `affineFlowHomeomorph`,
  `log_multivariateGaussianPDFReal_affineEndpoint`: Liouville trace formula, inverse flow
  homeomorphism, and continuous normalizing flow log-density identity.

## Source correspondence

- `representational_flow_matching_arxiv.tex`:
  - Appendix A: `\label{lem:affine-flow-gaussian}`, `\label{eq:affine-flow-gaussian-law}`.
  - Appendix A: `\label{eq:affine-moment-odes}`,
    `\label{eq:affine-gaussian-jeffreys-evaluation}`.
  - Appendix B: `\label{eq:cnf-log-density}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_31544

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability InformationTheory
open scoped ENNReal NNReal Matrix RealInnerProductSpace Topology

/-! ### 1. Affine ODE Propagator, Shift, Trajectory Uniqueness, and Gaussian Pushforward -/

section AffinePropagatorAndFlow

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Time-dependent state-affine velocity field $v(x, t) = A_t x + r_t$ on `EuclideanSpace ℝ ι`. -/
def affineVel (A : ℝ → Matrix ι ι ℝ) (r : ℝ → EuclideanSpace ℝ ι) (t : ℝ)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (A t).toEuclideanLin x + r t

lemma affineVel_def (A : ℝ → Matrix ι ι ℝ) (r : ℝ → EuclideanSpace ℝ ι) :
    affineVel A r = fun t x ↦ (A t).toEuclideanLin x + r t := by rfl

@[simp, grind =]
theorem affineVel_apply (A : ℝ → Matrix ι ι ℝ) (r : ℝ → EuclideanSpace ℝ ι) (t : ℝ)
    (x : EuclideanSpace ℝ ι) : affineVel A r t x = (A t).toEuclideanLin x + r t := by rfl

/-- The centered affine velocity $\dot\beta_t b_c + A_t(x - \beta_t b_c)$ is an instance of
`affineVel` with drift $r_t = \dot\beta_t b_c - \beta_t A_t b_c$. -/
theorem centeredAffineVel_eq_affineVel (β : ℝ → ℝ) (A : ℝ → Matrix ι ι ℝ)
    (b_c : EuclideanSpace ℝ ι) :
    centeredAffineVel β A b_c =
      affineVel A (fun t ↦ deriv β t • b_c - β t • (A t).toEuclideanLin b_c) := by
  funext t x; simp only [centeredAffineVel_apply, affineVel_apply, map_sub, map_smul]; abel

/-- Spatial Fréchet derivative of `affineVel A r t` at any state `x`. -/
theorem hasFDerivAt_affineVel (A : ℝ → Matrix ι ι ℝ) (r : ℝ → EuclideanSpace ℝ ι) (t : ℝ)
    (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (affineVel A r t) (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (A t)) x := by
  have h : affineVel A r t = fun y ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (A t) y + r t := by
    funext y; rw [affineVel_apply, Matrix.toEuclideanCLM_apply]
  exact h ▸ (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (A t)).hasFDerivAt.add_const (r t)

/-- Spatial divergence $\nabla_x \cdot (A_t x + r_t) = \mathrm{tr}(A_t)$ over the standard basis. -/
theorem sum_fderiv_affineVel_single (A : ℝ → Matrix ι ι ℝ) (r : ℝ → EuclideanSpace ℝ ι)
    (t : ℝ) (x : EuclideanSpace ℝ ι) :
    (∑ i : ι, fderiv ℝ (affineVel A r t) x (EuclideanSpace.single i 1) i) = (A t).trace := by
  rw [(hasFDerivAt_affineVel A r t x).fderiv]; simp [Matrix.trace]

/-- Fundamental matrix propagator $\Phi_t$ solving $\dot\Phi_t = A_t \Phi_t$ on $[0, 1]$ with
$\Phi_0 = I$, constructed via the left Dyson series of $A_t$ clamped to $[0, 1]$. -/
def affinePropagator (A : ℝ → Matrix ι ι ℝ) (t : ℝ) : Matrix ι ι ℝ :=
  (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).symm
    (TauCeti.dysonSeriesLeft
      (fun s ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (A (Set.projIcc 0 1 zero_le_one s))) t)

lemma affinePropagator_def (A : ℝ → Matrix ι ι ℝ) (t : ℝ) :
    affinePropagator A t = (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).symm
      (TauCeti.dysonSeriesLeft
        (fun s ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
          (A (Set.projIcc 0 1 zero_le_one s))) t) := by rfl

/-- Variation-of-constants shift $\eta_t$ solving $\dot\eta_t = A_t \eta_t + r_t$ on $[0, 1]$
with $\eta_0 = 0$. -/
def affineShift (A : ℝ → Matrix ι ι ℝ) (r : ℝ → EuclideanSpace ℝ ι) (t : ℝ) :
    EuclideanSpace ℝ ι :=
  let M := fun s ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (A (Set.projIcc 0 1 zero_le_one s))
  TauCeti.dysonSeriesLeft M t
    (∫ s in (0 : ℝ)..t, TauCeti.dysonSeries (-M) s (r (Set.projIcc 0 1 zero_le_one s)))

lemma affineShift_def (A : ℝ → Matrix ι ι ℝ) (r : ℝ → EuclideanSpace ℝ ι) (t : ℝ) :
    affineShift A r t =
      let M := fun s ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (A (Set.projIcc 0 1 zero_le_one s))
      TauCeti.dysonSeriesLeft M t
        (∫ s in (0 : ℝ)..t,
          TauCeti.dysonSeries (-M) s (r (Set.projIcc 0 1 zero_le_one s))) := by rfl

/-- Time-$t$ affine flow map $T_t(x_0) = \Phi_t x_0 + \eta_t$ generated by `(A, r)`. -/
def affineFlowMap (A : ℝ → Matrix ι ι ℝ) (r : ℝ → EuclideanSpace ℝ ι) (t : ℝ)
    (x₀ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (affinePropagator A t).toEuclideanLin x₀ + affineShift A r t

lemma affineFlowMap_def (A : ℝ → Matrix ι ι ℝ) (r : ℝ → EuclideanSpace ℝ ι) :
    affineFlowMap A r = fun t x₀ ↦ (affinePropagator A t).toEuclideanLin x₀ + affineShift A r t :=
  by rfl

theorem affineFlowMap_apply (A : ℝ → Matrix ι ι ℝ) (r : ℝ → EuclideanSpace ℝ ι) (t : ℝ)
    (x₀ : EuclideanSpace ℝ ι) :
    affineFlowMap A r t x₀ = (affinePropagator A t).toEuclideanLin x₀ + affineShift A r t := by rfl

private def clampedOp (A : ℝ → Matrix ι ι ℝ) (s : ℝ) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (A (Set.projIcc 0 1 zero_le_one s))

omit [Fintype ι] [DecidableEq ι] in
private lemma continuous_clampedMatrix {A : ℝ → Matrix ι ι ℝ} (hA : ContinuousOn A (Icc 0 1)) :
    Continuous (fun s : ℝ ↦ A (Set.projIcc (0 : ℝ) 1 zero_le_one s)) :=
  hA.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
    fun s ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one s).2

private lemma continuous_clampedOp {A : ℝ → Matrix ι ι ℝ} (hA : ContinuousOn A (Icc 0 1)) :
    Continuous (clampedOp A) :=
  Matrix.continuous_toEuclideanCLM.comp (continuous_clampedMatrix hA)

omit [Fintype ι] [DecidableEq ι] in
private lemma continuous_clampedVec {r : ℝ → EuclideanSpace ℝ ι} (hr : ContinuousOn r (Icc 0 1)) :
    Continuous (fun s : ℝ ↦ r (Set.projIcc (0 : ℝ) 1 zero_le_one s)) :=
  hr.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
    fun s ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one s).2

private lemma toEuclideanCLM_affinePropagator (A : ℝ → Matrix ι ι ℝ) (t : ℝ) :
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (affinePropagator A t) =
      TauCeti.dysonSeriesLeft (clampedOp A) t :=
  (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).apply_symm_apply _

private lemma hasDerivAt_toEuclideanCLM_affinePropagator_clamped {A : ℝ → Matrix ι ι ℝ}
    (hA : ContinuousOn A (Icc 0 1)) (t : ℝ) :
    HasDerivAt (fun s ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (affinePropagator A s))
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
        (A (Set.projIcc 0 1 zero_le_one t) * affinePropagator A t)) t := by
  have hfun : (fun s ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (affinePropagator A s)) =
      TauCeti.dysonSeriesLeft (clampedOp A) := funext (toEuclideanCLM_affinePropagator A)
  rw [hfun, map_mul]
  change HasDerivAt (TauCeti.dysonSeriesLeft (clampedOp A))
    (clampedOp A t * Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (affinePropagator A t)) t
  rw [toEuclideanCLM_affinePropagator]
  exact TauCeti.hasDerivAt_dysonSeriesLeft (continuous_clampedOp hA) t

/-- Initial condition $\Phi_0 = I$ for the affine propagator. -/
@[simp]
theorem affinePropagator_zero (A : ℝ → Matrix ι ι ℝ) : affinePropagator A 0 = 1 := by
  rw [affinePropagator_def, TauCeti.dysonSeriesLeft_zero, map_one]

/-- Continuity of $t \mapsto \Phi_t$ when $A$ is continuous on $[0, 1]$. -/
theorem continuous_affinePropagator {A : ℝ → Matrix ι ι ℝ} (hA : ContinuousOn A (Icc 0 1)) :
    Continuous (affinePropagator A) :=
  Matrix.continuous_toEuclideanCLM_symm.comp
    (TauCeti.continuous_dysonSeriesLeft (continuous_clampedOp hA))

/-- Invertibility of $\Phi_t$ in the matrix ring for continuous $A$ on $[0, 1]$. -/
theorem isUnit_affinePropagator {A : ℝ → Matrix ι ι ℝ} (hA : ContinuousOn A (Icc 0 1)) (t : ℝ) :
    IsUnit (affinePropagator A t) :=
  (TauCeti.isUnit_dysonSeriesLeft (continuous_clampedOp hA) t).map
    (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).symm.toRingEquiv.toMonoidHom

/-- Nonvanishing determinant $\det \Phi_t \neq 0$ for continuous $A$ on $[0, 1]$. -/
theorem det_affinePropagator_ne_zero {A : ℝ → Matrix ι ι ℝ} (hA : ContinuousOn A (Icc 0 1))
    (t : ℝ) : (affinePropagator A t).det ≠ 0 :=
  (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_affinePropagator hA t) |>.ne_zero

/-- Strict positivity $\det \Phi_t > 0$ along the flow for continuous $A$ on $[0, 1]$. -/
theorem det_affinePropagator_pos {A : ℝ → Matrix ι ι ℝ} (hA : ContinuousOn A (Icc 0 1))
    (t : ℝ) : 0 < (affinePropagator A t).det := by
  by_contra hnot
  have hlt : (affinePropagator A t).det < 0 :=
    lt_of_le_of_ne (not_lt.mp hnot) (det_affinePropagator_ne_zero hA t)
  have h0 : (affinePropagator A 0).det = 1 := by simp
  have hmem : (0 : ℝ) ∈ uIcc ((affinePropagator A 0).det) ((affinePropagator A t).det) :=
    mem_uIcc.mpr (Or.inr ⟨hlt.le, h0 ▸ zero_le_one⟩)
  rcases intermediate_value_uIcc (continuous_affinePropagator hA).matrix_det.continuousOn hmem
    with ⟨s, _, hs⟩
  exact det_affinePropagator_ne_zero hA s hs

/-- Operator-level derivative of $s \mapsto \Phi_s$ at any $t \in [0, 1]$. -/
theorem hasDerivAt_toEuclideanCLM_affinePropagator_of_mem_Icc {A : ℝ → Matrix ι ι ℝ}
    (hA : ContinuousOn A (Icc 0 1)) {t : ℝ} (ht : t ∈ Icc 0 1) :
    HasDerivAt (fun s ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (affinePropagator A s))
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (A t * affinePropagator A t)) t := by
  simpa [Set.coe_projIcc, Set.projIcc_of_mem zero_le_one ht] using
    hasDerivAt_toEuclideanCLM_affinePropagator_clamped hA t

/-- Operator-level derivative within $[0, 1]$ of $s \mapsto \Phi_s$. -/
theorem hasDerivWithinAt_toEuclideanCLM_affinePropagator {A : ℝ → Matrix ι ι ℝ}
    (hA : ContinuousOn A (Icc 0 1)) {t : ℝ} (ht : t ∈ Icc 0 1) :
    HasDerivWithinAt (fun s ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (affinePropagator A s))
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (A t * affinePropagator A t)) (Icc 0 1) t :=
  (hasDerivAt_toEuclideanCLM_affinePropagator_of_mem_Icc hA ht).hasDerivWithinAt

private lemma hasDerivAt_affinePropagator_clamped {A : ℝ → Matrix ι ι ℝ}
    (hA : ContinuousOn A (Icc 0 1)) (t : ℝ) (i j : ι) :
    HasDerivAt (fun s ↦ affinePropagator A s i j)
      ((A (Set.projIcc 0 1 zero_le_one t) * affinePropagator A t) i j) t := by
  let L : (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) →L[ℝ] ℝ :=
    (EuclideanSpace.proj i).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι) (EuclideanSpace.single j 1))
  have hentry : ∀ B : Matrix ι ι ℝ, L (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) B) = B i j :=
    fun B ↦ by simp [L]
  simpa only [Function.comp_def, hentry] using
    L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_toEuclideanCLM_affinePropagator_clamped hA t)

/-- Entrywise derivative of $s \mapsto (\Phi_s)_{i j}$ at any $t \in [0, 1]$. -/
theorem hasDerivAt_affinePropagator_of_mem_Icc {A : ℝ → Matrix ι ι ℝ}
    (hA : ContinuousOn A (Icc 0 1)) {t : ℝ} (ht : t ∈ Icc 0 1) (i j : ι) :
    HasDerivAt (fun s ↦ affinePropagator A s i j) ((A t * affinePropagator A t) i j) t := by
  simpa [Set.projIcc_of_mem zero_le_one ht] using hasDerivAt_affinePropagator_clamped hA t i j

/-- Entrywise derivative within $[0, 1]$ of the propagator $\dot\Phi_t = A_t \Phi_t$. -/
theorem hasDerivWithinAt_affinePropagator {A : ℝ → Matrix ι ι ℝ}
    (hA : ContinuousOn A (Icc 0 1)) {t : ℝ} (ht : t ∈ Icc 0 1) (i j : ι) :
    HasDerivWithinAt (fun s ↦ affinePropagator A s i j)
      ((A t * affinePropagator A t) i j) (Icc 0 1) t :=
  (hasDerivAt_affinePropagator_of_mem_Icc hA ht i j).hasDerivWithinAt

/-- Initial condition $\eta_0 = 0$ for the affine shift. -/
@[simp]
theorem affineShift_zero (A : ℝ → Matrix ι ι ℝ) (r : ℝ → EuclideanSpace ℝ ι) :
    affineShift A r 0 = 0 := by simp [affineShift_def]

private lemma hasDerivAt_affineShift_clamped {A : ℝ → Matrix ι ι ℝ}
    (hA : ContinuousOn A (Icc 0 1)) {r : ℝ → EuclideanSpace ℝ ι}
    (hr : ContinuousOn r (Icc 0 1)) (t : ℝ) :
    HasDerivAt (affineShift A r)
      ((A (Set.projIcc 0 1 zero_le_one t)).toEuclideanLin (affineShift A r t) +
        r (Set.projIcc 0 1 zero_le_one t)) t := by
  have h := TauCeti.hasDerivAt_dysonSeriesLeft_apply_add_integral
    (continuous_clampedOp hA) (continuous_clampedVec hr) 0 t
  simp only [zero_add] at h
  exact h.congr_deriv (by rw [clampedOp, Matrix.toEuclideanCLM_apply]; rfl)

/-- Continuity of $t \mapsto \eta_t$ when $A$ and $r$ are continuous on $[0, 1]$. -/
theorem continuous_affineShift {A : ℝ → Matrix ι ι ℝ} (hA : ContinuousOn A (Icc 0 1))
    {r : ℝ → EuclideanSpace ℝ ι} (hr : ContinuousOn r (Icc 0 1)) :
    Continuous (affineShift A r) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_affineShift_clamped hA hr t).continuousAt

/-- Derivative of $s \mapsto \eta_s$ at any $t \in [0, 1]$. -/
theorem hasDerivAt_affineShift_of_mem_Icc {A : ℝ → Matrix ι ι ℝ} (hA : ContinuousOn A (Icc 0 1))
    {r : ℝ → EuclideanSpace ℝ ι} (hr : ContinuousOn r (Icc 0 1)) {t : ℝ} (ht : t ∈ Icc 0 1) :
    HasDerivAt (affineShift A r) ((A t).toEuclideanLin (affineShift A r t) + r t) t := by
  simpa [Set.projIcc_of_mem zero_le_one ht] using hasDerivAt_affineShift_clamped hA hr t

/-- Derivative within $[0, 1]$ of the shift $\dot\eta_t = A_t \eta_t + r_t$. -/
theorem hasDerivWithinAt_affineShift {A : ℝ → Matrix ι ι ℝ} (hA : ContinuousOn A (Icc 0 1))
    {r : ℝ → EuclideanSpace ℝ ι} (hr : ContinuousOn r (Icc 0 1)) {t : ℝ} (ht : t ∈ Icc 0 1) :
    HasDerivWithinAt (affineShift A r)
      ((A t).toEuclideanLin (affineShift A r t) + r t) (Icc 0 1) t :=
  (hasDerivAt_affineShift_of_mem_Icc hA hr ht).hasDerivWithinAt

/-- Initial condition $T_0(x_0) = x_0$ for the affine flow map. -/
@[simp]
theorem affineFlowMap_zero (A : ℝ → Matrix ι ι ℝ) (r : ℝ → EuclideanSpace ℝ ι)
    (x₀ : EuclideanSpace ℝ ι) : affineFlowMap A r 0 x₀ = x₀ := by simp [affineFlowMap_def]

/-- Time derivative of $s \mapsto T_s(x_0)$ at any $t \in [0, 1]$. -/
theorem hasDerivAt_affineFlowMap_of_mem_Icc {A : ℝ → Matrix ι ι ℝ}
    (hA : ContinuousOn A (Icc 0 1)) {r : ℝ → EuclideanSpace ℝ ι}
    (hr : ContinuousOn r (Icc 0 1)) (x₀ : EuclideanSpace ℝ ι) {t : ℝ} (ht : t ∈ Icc 0 1) :
    HasDerivAt (fun s ↦ affineFlowMap A r s x₀)
      (affineVel A r t (affineFlowMap A r t x₀)) t := by
  have h := (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι) x₀).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_toEuclideanCLM_affinePropagator_of_mem_Icc hA ht)
  simp only [Function.comp_def, ContinuousLinearMap.apply_apply, Matrix.toEuclideanCLM_apply] at h
  have hlin : HasDerivAt (fun s ↦ (affinePropagator A s).toEuclideanLin x₀)
      ((A t).toEuclideanLin ((affinePropagator A t).toEuclideanLin x₀)) t :=
    h.congr_deriv (by simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec])
  refine (hlin.add (hasDerivAt_affineShift_of_mem_Icc hA hr ht)).congr_deriv ?_
  simp only [affineVel_apply, affineFlowMap_apply, map_add]; abel

/-- Time derivative within $[0, 1]$ of the affine flow trajectory:
$\frac{d}{dt} T_t(x_0) = A_t T_t(x_0) + r_t$. -/
theorem hasDerivWithinAt_affineFlowMap {A : ℝ → Matrix ι ι ℝ} (hA : ContinuousOn A (Icc 0 1))
    {r : ℝ → EuclideanSpace ℝ ι} (hr : ContinuousOn r (Icc 0 1)) (x₀ : EuclideanSpace ℝ ι)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    HasDerivWithinAt (fun s ↦ affineFlowMap A r s x₀)
      (affineVel A r t (affineFlowMap A r t x₀)) (Icc 0 1) t :=
  (hasDerivAt_affineFlowMap_of_mem_Icc hA hr x₀ ht).hasDerivWithinAt

/-- Uniqueness of solutions to the affine ODE $\dot X_t = A_t X_t + r_t$ on $[0, 1]$: every
solution agrees with $X_t = \Phi_t X_0 + \eta_t$ for all $t \in [0, 1]$. -/
theorem eq_affineFlowMap_of_hasDerivWithinAt {A : ℝ → Matrix ι ι ℝ}
    (hA : ContinuousOn A (Icc 0 1)) {r : ℝ → EuclideanSpace ℝ ι}
    (hr : ContinuousOn r (Icc 0 1)) {X : ℝ → EuclideanSpace ℝ ι}
    (hX : ∀ t ∈ Icc 0 1, HasDerivWithinAt X (affineVel A r t (X t)) (Icc 0 1) t) :
    ∀ t ∈ Icc 0 1, X t = affineFlowMap A r t (X 0) := by
  let f : ℝ → EuclideanSpace ℝ ι := fun t ↦ X t - affineFlowMap A r t (X 0)
  let f' : ℝ → EuclideanSpace ℝ ι := fun t ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (A t) (f t)
  have hf : ∀ t ∈ Icc 0 1, HasDerivWithinAt f (f' t) (Icc 0 1) t := fun t ht ↦
    ((hX t ht).sub (hasDerivWithinAt_affineFlowMap hA hr (X 0) ht)).congr_deriv
      (by simp only [f, f', affineVel_apply, Matrix.toEuclideanCLM_apply, map_sub]; abel)
  have hcont : ContinuousOn (fun t ↦ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (A t)‖) (Icc 0 1) :=
    continuous_norm.comp_continuousOn (Matrix.continuous_toEuclideanCLM.comp_continuousOn hA)
  rcases isCompact_Icc.exists_bound_of_continuousOn hcont with ⟨K, hK⟩
  have hbound : ∀ t ∈ Icc 0 1, ‖f' t‖ ≤ K * ‖f t‖ := fun t ht ↦ by
    have h2 : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (A t)‖ ≤ K := by
      simpa only [Real.norm_eq_abs] using (le_abs_self _).trans (hK t ht)
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  intro t ht
  exact sub_eq_zero.mp (TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc hf hbound
    (left_mem_Icc.mpr zero_le_one) (by simp [f]) t ht)

/-- Pushforward of $\mathcal{N}(m_0, S_0)$ along `affineFlowMap A r t` equals
$\mathcal{N}(\Phi_t m_0 + \eta_t, \Phi_t S_0 \Phi_t^\top)$. -/
theorem map_affineFlowMap_multivariateGaussian (A : ℝ → Matrix ι ι ℝ)
    (r : ℝ → EuclideanSpace ℝ ι) (m₀ : EuclideanSpace ℝ ι) {S₀ : Matrix ι ι ℝ}
    (hS₀ : S₀.PosSemidef) (t : ℝ) :
    (multivariateGaussian m₀ S₀).map (affineFlowMap A r t) =
      multivariateGaussian ((affinePropagator A t).toEuclideanLin m₀ + affineShift A r t)
        (affinePropagator A t * S₀ * (affinePropagator A t)ᵀ) :=
  map_affine_multivariateGaussian m₀ hS₀ (affinePropagator A t) (affineShift A r t)

/-- Pushforward of the standard Gaussian source $\rho_0 = \mathcal{N}(0, I)$ along
`affineFlowMap A r t` equals $\mathcal{N}(\eta_t, \Phi_t \Phi_t^\top)$. -/
theorem map_affineFlowMap_stdGaussianSource (A : ℝ → Matrix ι ι ℝ)
    (r : ℝ → EuclideanSpace ℝ ι) (t : ℝ) :
    (stdGaussianSource ι).map (affineFlowMap A r t) =
      multivariateGaussian (affineShift A r t)
        (affinePropagator A t * (affinePropagator A t)ᵀ) := by
  rw [stdGaussianSource_def,
    map_affineFlowMap_multivariateGaussian A r 0 (Matrix.PosDef.one (n := ι) (R := ℝ)).posSemidef]
  simp

end AffinePropagatorAndFlow

/-! ### 2. Deterministic Moment ODEs, Covariance Uniqueness, and Endpoint Jeffreys Formula -/

section AffineMomentsAndJeffreys

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Propagated Gaussian mean trajectory $m_t = \Phi_t m_0 + \eta_t$. -/
def affineMean (A : ℝ → Matrix ι ι ℝ) (r : ℝ → EuclideanSpace ℝ ι)
    (m₀ : EuclideanSpace ℝ ι) (t : ℝ) : EuclideanSpace ℝ ι :=
  (affinePropagator A t).toEuclideanLin m₀ + affineShift A r t

lemma affineMean_def (A : ℝ → Matrix ι ι ℝ) (r : ℝ → EuclideanSpace ℝ ι)
    (m₀ : EuclideanSpace ℝ ι) :
    affineMean A r m₀ = fun t ↦ (affinePropagator A t).toEuclideanLin m₀ + affineShift A r t :=
  by rfl

/-- `affineMean` coincides with evaluating `affineFlowMap` at the initial mean $m_0$. -/
theorem affineMean_eq_affineFlowMap (A : ℝ → Matrix ι ι ℝ) (r : ℝ → EuclideanSpace ℝ ι)
    (m₀ : EuclideanSpace ℝ ι) (t : ℝ) : affineMean A r m₀ t = affineFlowMap A r t m₀ := by rfl

/-- Propagated covariance trajectory $S_t = \Phi_t S_0 \Phi_t^\top$. -/
def affineCov (A : ℝ → Matrix ι ι ℝ) (S₀ : Matrix ι ι ℝ) (t : ℝ) : Matrix ι ι ℝ :=
  affinePropagator A t * S₀ * (affinePropagator A t)ᵀ

lemma affineCov_def (A : ℝ → Matrix ι ι ℝ) (S₀ : Matrix ι ι ℝ) :
    affineCov A S₀ = fun t ↦ affinePropagator A t * S₀ * (affinePropagator A t)ᵀ := by rfl

@[simp]
theorem affineMean_zero (A : ℝ → Matrix ι ι ℝ) (r : ℝ → EuclideanSpace ℝ ι)
    (m₀ : EuclideanSpace ℝ ι) : affineMean A r m₀ 0 = m₀ := by simp [affineMean_def]

@[simp]
theorem affineCov_zero (A : ℝ → Matrix ι ι ℝ) (S₀ : Matrix ι ι ℝ) : affineCov A S₀ 0 = S₀ := by
  simp [affineCov_def]

@[simp]
theorem affineMean_zero_source (A : ℝ → Matrix ι ι ℝ) (r : ℝ → EuclideanSpace ℝ ι) (t : ℝ) :
    affineMean A r 0 t = affineShift A r t := by simp [affineMean_def]

@[simp]
theorem affineCov_one_source (A : ℝ → Matrix ι ι ℝ) (t : ℝ) :
    affineCov A 1 t = affinePropagator A t * (affinePropagator A t)ᵀ := by simp [affineCov_def]

/-- Preservation of positive semidefiniteness along `affineCov`. -/
theorem posSemidef_affineCov (A : ℝ → Matrix ι ι ℝ) {S₀ : Matrix ι ι ℝ}
    (hS₀ : S₀.PosSemidef) (t : ℝ) : (affineCov A S₀ t).PosSemidef := by
  simpa [affineCov_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hS₀.mul_mul_conjTranspose_same (affinePropagator A t)

/-- Preservation of positive definiteness along `affineCov` when $A$ is continuous on $[0, 1]$
and $S_0$ is positive definite. -/
theorem posDef_affineCov {A : ℝ → Matrix ι ι ℝ} (hA : ContinuousOn A (Icc 0 1))
    {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (t : ℝ) : (affineCov A S₀ t).PosDef := by
  have hunit : IsUnit (affinePropagator A t).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_affinePropagator hA t)
  have hinj : Function.Injective (affinePropagator A t).vecMul := fun x y hxy ↦ by
    simpa only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hunit, Matrix.vecMul_one] using
      congr_arg (fun v ↦ v ᵥ* (affinePropagator A t)⁻¹) hxy
  simpa [affineCov_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hS₀.mul_mul_conjTranspose_same hinj

/-- Expectation of the pushed-forward Gaussian law at time $t$ equals `affineMean A r m₀ t`. -/
theorem integral_id_map_affineFlowMap (A : ℝ → Matrix ι ι ℝ) (r : ℝ → EuclideanSpace ℝ ι)
    (m₀ : EuclideanSpace ℝ ι) {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosSemidef) (t : ℝ) :
    ∫ x, x ∂((multivariateGaussian m₀ S₀).map (affineFlowMap A r t)) = affineMean A r m₀ t := by
  rw [map_affineFlowMap_multivariateGaussian A r m₀ hS₀ t, integral_id_multivariateGaussian,
    affineMean_def]

/-- Covariance matrix of the pushed-forward Gaussian law at time $t$ equals `affineCov A S₀ t`. -/
theorem covMatrix_map_affineFlowMap (A : ℝ → Matrix ι ι ℝ) (r : ℝ → EuclideanSpace ℝ ι)
    (m₀ : EuclideanSpace ℝ ι) {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosSemidef) (t : ℝ) :
    TauCeti.covMatrix ((multivariateGaussian m₀ S₀).map (affineFlowMap A r t)) =
      affineCov A S₀ t := by
  rw [map_affineFlowMap_multivariateGaussian A r m₀ hS₀ t]
  exact covMatrix_multivariateGaussian _ (posSemidef_affineCov A hS₀ t)

/-- Deterministic mean ODE within $[0, 1]$: $\dot m_t = A_t m_t + r_t$. -/
theorem hasDerivWithinAt_affineMean {A : ℝ → Matrix ι ι ℝ} (hA : ContinuousOn A (Icc 0 1))
    {r : ℝ → EuclideanSpace ℝ ι} (hr : ContinuousOn r (Icc 0 1))
    (m₀ : EuclideanSpace ℝ ι) {t : ℝ} (ht : t ∈ Icc 0 1) :
    HasDerivWithinAt (affineMean A r m₀)
      ((A t).toEuclideanLin (affineMean A r m₀ t) + r t) (Icc 0 1) t :=
  hasDerivWithinAt_affineFlowMap hA hr m₀ ht

/-- Uniqueness of the deterministic mean ODE $\dot m_t = A_t m_t + r_t$ on $[0, 1]$. -/
theorem eq_affineMean_of_hasDerivWithinAt {A : ℝ → Matrix ι ι ℝ} (hA : ContinuousOn A (Icc 0 1))
    {r : ℝ → EuclideanSpace ℝ ι} (hr : ContinuousOn r (Icc 0 1)) {m₀ : EuclideanSpace ℝ ι}
    {m : ℝ → EuclideanSpace ℝ ι} (hm0 : m 0 = m₀)
    (hm : ∀ t ∈ Icc 0 1, HasDerivWithinAt m ((A t).toEuclideanLin (m t) + r t) (Icc 0 1) t) :
    ∀ t ∈ Icc 0 1, m t = affineMean A r m₀ t := by
  intro t ht; rw [affineMean_eq_affineFlowMap, ← hm0]
  exact eq_affineFlowMap_of_hasDerivWithinAt hA hr hm t ht

/-- Entrywise derivative of $s \mapsto (S_s)_{i j}$ at any $t \in [0, 1]$. -/
theorem hasDerivAt_affineCov_of_mem_Icc {A : ℝ → Matrix ι ι ℝ} (hA : ContinuousOn A (Icc 0 1))
    (S₀ : Matrix ι ι ℝ) {t : ℝ} (ht : t ∈ Icc 0 1) (i j : ι) :
    HasDerivAt (fun s ↦ affineCov A S₀ s i j)
      ((A t * affineCov A S₀ t + affineCov A S₀ t * (A t)ᵀ) i j) t := by
  have hfun : (fun s ↦ affineCov A S₀ s i j) =
      fun s ↦ ∑ k : ι, ∑ l : ι, (affinePropagator A s i k * S₀ k l) * affinePropagator A s j l :=
    funext fun s ↦ by
      simp only [affineCov_def, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      exact Finset.sum_comm
  rw [hfun]
  refine (HasDerivAt.fun_sum fun k _ ↦ HasDerivAt.fun_sum fun l _ ↦
    ((hasDerivAt_affinePropagator_of_mem_Icc hA ht i k).mul_const (S₀ k l)).mul
      (hasDerivAt_affinePropagator_of_mem_Icc hA ht j l)).congr_deriv ?_
  simp only [affineCov_def, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦
      Finset.sum_congr rfl fun k _ ↦ by ring
  · rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦
      Finset.sum_congr rfl fun k _ ↦ by ring

/-- Deterministic Lyapunov covariance ODE within $[0, 1]$: $\dot S_t = A_t S_t + S_t A_t^\top$. -/
theorem hasDerivWithinAt_affineCov {A : ℝ → Matrix ι ι ℝ} (hA : ContinuousOn A (Icc 0 1))
    (S₀ : Matrix ι ι ℝ) {t : ℝ} (ht : t ∈ Icc 0 1) (i j : ι) :
    HasDerivWithinAt (fun s ↦ affineCov A S₀ s i j)
      ((A t * affineCov A S₀ t + affineCov A S₀ t * (A t)ᵀ) i j) (Icc 0 1) t :=
  (hasDerivAt_affineCov_of_mem_Icc hA S₀ ht i j).hasDerivWithinAt

/-- Uniqueness of the Lyapunov covariance ODE $\dot Q_t = A_t Q_t + Q_t A_t^\top$ on $[0, 1]$
with initial condition $Q_0 = S_0$. -/
theorem eq_affineCov_of_hasDerivWithinAt {A : ℝ → Matrix ι ι ℝ}
    (hA : ContinuousOn A (Icc 0 1)) {S₀ : Matrix ι ι ℝ} {Q : ℝ → Matrix ι ι ℝ} (hQ0 : Q 0 = S₀)
    (hQ : ∀ t ∈ Icc 0 1, ∀ i j,
      HasDerivWithinAt (fun s ↦ Q s i j) ((A t * Q t + Q t * (A t)ᵀ) i j) (Icc 0 1) t) :
    ∀ t ∈ Icc 0 1, Q t = affineCov A S₀ t := by
  let f : ℝ → (ι → ι → ℝ) := fun t i j ↦ Q t i j - affineCov A S₀ t i j
  let f' : ℝ → (ι → ι → ℝ) :=
    fun t i j ↦ (A t * (Q t - affineCov A S₀ t) + (Q t - affineCov A S₀ t) * (A t)ᵀ) i j
  have hf : ∀ t ∈ Icc 0 1, HasDerivWithinAt f (f' t) (Icc 0 1) t := fun t ht ↦
    hasDerivWithinAt_pi.mpr fun i ↦ hasDerivWithinAt_pi.mpr fun j ↦
      ((hQ t ht i j).sub (hasDerivWithinAt_affineCov hA S₀ ht i j)).congr_deriv (by
        simp only [f', Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
          Matrix.transpose_apply, sub_mul, mul_sub]; ring)
  have hA_cont : ContinuousOn (fun t ↦ 2 * ∑ m : ι, ∑ n : ι, |A t m n|) (Icc 0 1) :=
    continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun m _ ↦
      continuousOn_finsetSum Finset.univ fun n _ ↦ continuous_abs.comp_continuousOn
        (((continuous_apply n).comp
          (continuous_apply (A := fun _ : ι ↦ ι → ℝ) m)).comp_continuousOn hA))
  rcases isCompact_Icc.exists_bound_of_continuousOn hA_cont with ⟨K₀, hK₀⟩
  let K : ℝ := max K₀ 0
  have hbound : ∀ t ∈ Icc 0 1, ‖f' t‖ ≤ K * ‖f t‖ := fun t ht ↦ by
    have hKf : 0 ≤ K * ‖f t‖ := mul_nonneg (le_max_right _ _) (norm_nonneg _)
    have hentry : ∀ m n : ι, |f t m n| ≤ ‖f t‖ := fun m n ↦ by
      rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm (f t m) n).trans (norm_le_pi_norm (f t) m)
    have hsum : ∀ (g h : ι → ℝ), (∀ k, |h k| ≤ ‖f t‖) →
        |∑ k : ι, g k * h k| ≤ (∑ k : ι, |g k|) * ‖f t‖ := fun g h hh ↦ by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun k _ ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hh k) (abs_nonneg _)
    have hrow : ∀ r : ι, (∑ k : ι, |A t r k|) ≤ ∑ m : ι, ∑ n : ι, |A t m n| := fun r ↦
      Finset.single_le_sum (f := fun m ↦ ∑ n : ι, |A t m n|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ r)
    have h2A : 2 * (∑ m : ι, ∑ n : ι, |A t m n|) ≤ K :=
      ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hK₀ t ht)).trans
        (le_max_left _ _)
    refine (pi_norm_le_iff_of_nonneg hKf).mpr fun i ↦ (pi_norm_le_iff_of_nonneg hKf).mpr fun j ↦ ?_
    rw [Real.norm_eq_abs]
    have hf' : f' t i j = (∑ k : ι, A t i k * f t k j) + ∑ k : ι, A t j k * f t i k := by
      simp only [f', f, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
        Matrix.transpose_apply, mul_comm]
    rw [hf']
    refine ((abs_add_le _ _).trans
      (add_le_add (hsum _ _ (hentry · j)) (hsum _ _ (hentry i ·)))).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [hrow i, hrow j, h2A]) (norm_nonneg _)
  intro t ht
  have hzero := TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc hf hbound
    (left_mem_Icc.mpr zero_le_one) (by ext i j; simp [f, hQ0]) t ht
  ext i j; exact sub_eq_zero.mp (congr_fun (congr_fun hzero i) j)

/-- Closed-form endpoint Jeffreys divergence between affine-flow pushforwards of a positive
definite Gaussian source $\mathcal{N}(m_0, S_0)$ for two conditions $a, b$. -/
theorem flowJeffreysReal_affineEndpoint {C : Type*} (A : C → ℝ → Matrix ι ι ℝ)
    (r : C → ℝ → EuclideanSpace ℝ ι) (m₀ : EuclideanSpace ℝ ι) {S₀ : Matrix ι ι ℝ}
    (hS₀ : S₀.PosDef) (hA : ∀ c, ContinuousOn (A c) (Icc 0 1)) (a b : C) :
    flowJeffreysReal
      (fun c ↦ (multivariateGaussian m₀ S₀).map (affineFlowMap (A c) (r c) 1)) a b =
      2⁻¹ * (((affineCov (A b) S₀ 1)⁻¹ * affineCov (A a) S₀ 1).trace +
        ((affineCov (A a) S₀ 1)⁻¹ * affineCov (A b) S₀ 1).trace -
        2 * (Fintype.card ι : ℝ) +
        ⟪affineMean (A a) (r a) m₀ 1 - affineMean (A b) (r b) m₀ 1,
          ((affineCov (A a) S₀ 1)⁻¹ + (affineCov (A b) S₀ 1)⁻¹).toEuclideanLin
            (affineMean (A a) (r a) m₀ 1 - affineMean (A b) (r b) m₀ 1)⟫) := by
  rw [flowJeffreysReal_def,
    map_affineFlowMap_multivariateGaussian (A a) (r a) m₀ hS₀.posSemidef 1,
    map_affineFlowMap_multivariateGaussian (A b) (r b) m₀ hS₀.posSemidef 1]
  change (jeffreysDiv
      (multivariateGaussian (affineMean (A a) (r a) m₀ 1) (affineCov (A a) S₀ 1))
      (multivariateGaussian (affineMean (A b) (r b) m₀ 1) (affineCov (A b) S₀ 1))).toReal = _
  rw [toReal_jeffreysDiv_multivariateGaussian _ _
    (posDef_affineCov (hA a) hS₀ 1) (posDef_affineCov (hA b) hS₀ 1)]
  have hneg : affineMean (A b) (r b) m₀ 1 - affineMean (A a) (r a) m₀ 1 =
      -(affineMean (A a) (r a) m₀ 1 - affineMean (A b) (r b) m₀ 1) := by abel
  rw [hneg, map_neg, inner_neg_left, inner_neg_right, neg_neg]

end AffineMomentsAndJeffreys

/-! ### 3. Liouville Trace Formula and Affine Continuous Normalizing Flow Log-Density -/

section LiouvilleAndLogDensity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma hasDerivAt_det_affinePropagator_clamped {A : ℝ → Matrix ι ι ℝ}
    (hA : ContinuousOn A (Icc 0 1)) (s : ℝ) :
    HasDerivAt (fun τ ↦ (affinePropagator A τ).det)
      ((affinePropagator A s).det * (A (Set.projIcc 0 1 zero_le_one s)).trace) s := by
  let detML : ContinuousMultilinearMap ℝ (fun _ : ι ↦ ι → ℝ) ℝ :=
    { (Matrix.detRowAlternating : (ι → ℝ) [⋀^ι]→ₗ[ℝ] ℝ).toMultilinearMap with
      cont := by
        change Continuous (fun M : ι → ι → ℝ ↦ (Matrix.of M).det)
        simp only [Matrix.det_apply, Matrix.of_apply]; fun_prop }
  let f : ℝ → (ι → ι → ℝ) := fun τ i j ↦ affinePropagator A τ i j
  let f' : ι → ι → ℝ := fun i j ↦ (A (Set.projIcc 0 1 zero_le_one s) * affinePropagator A s) i j
  have hf : HasDerivAt f f' s :=
    hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ hasDerivAt_affinePropagator_clamped hA s i j
  have hcomp := (detML.hasFDerivAt (f s)).comp_hasDerivAt s hf
  have hfun : detML ∘ f = fun τ ↦ (affinePropagator A τ).det := rfl
  rw [hfun, ContinuousMultilinearMap.linearDeriv_apply] at hcomp
  refine hcomp.congr_deriv ?_
  have hsum : (∑ i : ι, detML (Function.update (f s) i (f' i))) =
      ∑ i : ι, ((affinePropagator A s).updateRow i
        ((A (Set.projIcc 0 1 zero_le_one s) * affinePropagator A s) i)).det := rfl
  have hunit : IsUnit (affinePropagator A s).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_affinePropagator hA s)
  rw [hsum, Matrix.sum_det_updateRow_eq_trace_adjugate_mul,
    Matrix.adjugate_eq_det_smul_of_mul_eq_one (Matrix.mul_nonsing_inv _ hunit),
    smul_mul_assoc, Matrix.trace_smul, smul_eq_mul,
    Matrix.trace_mul_comm, mul_assoc, Matrix.mul_nonsing_inv _ hunit, mul_one]

/-- Liouville determinant-trace formula $\log \det \Phi_t = \int_0^t \mathrm{tr}(A_s)\,ds$ for
continuous $A$ on $[0, 1]$ and $t \in [0, 1]$. -/
theorem log_det_affinePropagator {A : ℝ → Matrix ι ι ℝ} (hA : ContinuousOn A (Icc 0 1))
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    Real.log (affinePropagator A t).det = ∫ s in (0 : ℝ)..t, (A s).trace := by
  have hderiv : ∀ s : ℝ, HasDerivAt (fun τ ↦ Real.log (affinePropagator A τ).det)
      (A (Set.projIcc 0 1 zero_le_one s)).trace s := fun s ↦ by
    have hpos := (det_affinePropagator_pos hA s).ne'
    exact ((hasDerivAt_det_affinePropagator_clamped hA s).log hpos).congr_deriv
      (mul_div_cancel_left₀ _ hpos)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
    ((continuous_clampedMatrix hA).matrix_trace.intervalIntegrable 0 t)
  simp only [affinePropagator_zero, Matrix.det_one, Real.log_one, sub_zero] at hftc
  rw [← hftc]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht.1] at hs
  simp [Set.projIcc_of_mem zero_le_one ⟨hs.1, hs.2.trans ht.2⟩]

/-- Explicit inverse flow map $(T_t)^{-1}(x) = \Phi_t^{-1}(x - \eta_t)$. -/
def affineFlowInv (A : ℝ → Matrix ι ι ℝ) (r : ℝ → EuclideanSpace ℝ ι) (t : ℝ)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (affinePropagator A t)⁻¹.toEuclideanLin (x - affineShift A r t)

lemma affineFlowInv_def (A : ℝ → Matrix ι ι ℝ) (r : ℝ → EuclideanSpace ℝ ι) :
    affineFlowInv A r = fun t x ↦ (affinePropagator A t)⁻¹.toEuclideanLin (x - affineShift A r t) :=
  by rfl

@[simp, grind =]
theorem affineFlowInv_apply (A : ℝ → Matrix ι ι ℝ) (r : ℝ → EuclideanSpace ℝ ι) (t : ℝ)
    (x : EuclideanSpace ℝ ι) :
    affineFlowInv A r t x = (affinePropagator A t)⁻¹.toEuclideanLin (x - affineShift A r t) :=
  by rfl

/-- Right-inverse identity $T_t((T_t)^{-1}(x)) = x$ for continuous $A$ on $[0, 1]$. -/
theorem affineFlowMap_affineFlowInv {A : ℝ → Matrix ι ι ℝ} (hA : ContinuousOn A (Icc 0 1))
    (r : ℝ → EuclideanSpace ℝ ι) (t : ℝ) (x : EuclideanSpace ℝ ι) :
    affineFlowMap A r t (affineFlowInv A r t x) = x := by
  have h := Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply
    (det_affinePropagator_ne_zero hA t) (x - affineShift A r t)
  simp only [Matrix.toEuclideanCLM_apply] at h
  rw [affineFlowMap_apply, affineFlowInv_apply, h, sub_add_cancel]

/-- Left-inverse identity $(T_t)^{-1}(T_t(x_0)) = x_0$ for continuous $A$ on $[0, 1]$. -/
theorem affineFlowInv_affineFlowMap {A : ℝ → Matrix ι ι ℝ} (hA : ContinuousOn A (Icc 0 1))
    (r : ℝ → EuclideanSpace ℝ ι) (t : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    affineFlowInv A r t (affineFlowMap A r t x₀) = x₀ := by
  have hunit : IsUnit (affinePropagator A t).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_affinePropagator hA t)
  rw [affineFlowInv_apply, affineFlowMap_apply, add_sub_cancel_right]
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit]

/-- Homeomorphism of `EuclideanSpace ℝ ι` induced by the time-$t$ affine flow map. -/
def affineFlowHomeomorph {A : ℝ → Matrix ι ι ℝ} (hA : ContinuousOn A (Icc 0 1))
    (r : ℝ → EuclideanSpace ℝ ι) (t : ℝ) : EuclideanSpace ℝ ι ≃ₜ EuclideanSpace ℝ ι where
  toFun := affineFlowMap A r t
  invFun := affineFlowInv A r t
  left_inv := affineFlowInv_affineFlowMap hA r t
  right_inv := affineFlowMap_affineFlowInv hA r t
  continuous_toFun := ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
    (affinePropagator A t)).continuous.add (continuous_const (y := affineShift A r t))).congr
      fun x₀ ↦ by simp [affineFlowMap_apply, Matrix.toEuclideanCLM_apply]
  continuous_invFun := ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
    (affinePropagator A t)⁻¹).continuous.comp
      (continuous_id.sub (continuous_const (y := affineShift A r t)))).congr
      fun x ↦ by simp [affineFlowInv_apply, Matrix.toEuclideanCLM_apply]

@[simp]
theorem affineFlowHomeomorph_apply {A : ℝ → Matrix ι ι ℝ} (hA : ContinuousOn A (Icc 0 1))
    (r : ℝ → EuclideanSpace ℝ ι) (t : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    affineFlowHomeomorph hA r t x₀ = affineFlowMap A r t x₀ := by rfl

@[simp]
theorem affineFlowHomeomorph_symm_apply {A : ℝ → Matrix ι ι ℝ} (hA : ContinuousOn A (Icc 0 1))
    (r : ℝ → EuclideanSpace ℝ ι) (t : ℝ) (x : EuclideanSpace ℝ ι) :
    (affineFlowHomeomorph hA r t).symm x = affineFlowInv A r t x := by rfl

/-- Exact continuous normalizing flow change-of-variables log-density identity at $t = 1$ for an
affine Gaussian flow:
$\log q_1(x_1) = \log \rho_0(T_1^{-1}(x_1)) - \int_0^1 \mathrm{tr}(A_t)\,dt$. -/
theorem log_multivariateGaussianPDFReal_affineEndpoint {A : ℝ → Matrix ι ι ℝ}
    (hA : ContinuousOn A (Icc 0 1)) (r : ℝ → EuclideanSpace ℝ ι)
    (m₀ : EuclideanSpace ℝ ι) {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (x₁ : EuclideanSpace ℝ ι) :
    Real.log (multivariateGaussianPDFReal (affineMean A r m₀ 1) (affineCov A S₀ 1) x₁) =
      Real.log (multivariateGaussianPDFReal m₀ S₀ (affineFlowInv A r 1 x₁)) -
        ∫ t in (0 : ℝ)..1, (A t).trace := by
  set Φ := affinePropagator A 1
  set x₀ := affineFlowInv A r 1 x₁
  set m₁ := affineMean A r m₀ 1
  set S₁ := affineCov A S₀ 1
  have hΦ_pos : 0 < Φ.det := det_affinePropagator_pos hA 1
  have hΦ_unit : IsUnit Φ.det := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_affinePropagator hA 1)
  have hΦT_unit : IsUnit Φᵀ.det := by rwa [Matrix.det_transpose]
  have hS₀_pos : 0 < S₀.det := hS₀.det_pos
  have hS₀_unit : IsUnit S₀.det := isUnit_iff_ne_zero.mpr hS₀_pos.ne'
  have hc_pos : 0 < (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hlog : ∀ (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ), 0 < S.det → ∀ x,
      Real.log (multivariateGaussianPDFReal m S x) =
        Real.log ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2)) + (-(1 : ℝ) / 2) * Real.log S.det +
          (-⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2) := fun m S hSp x ↦ by
    have hrp : 0 < S.det ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hSp _
    rw [congr_fun (multivariateGaussianPDFReal_def m S) x,
      Real.log_mul (mul_pos hc_pos hrp).ne' (Real.exp_pos _).ne',
      Real.log_mul hc_pos.ne' hrp.ne', Real.log_rpow hSp, Real.log_exp]
  rw [hlog m₁ S₁ (posDef_affineCov hA hS₀ 1).det_pos x₁, hlog m₀ S₀ hS₀_pos x₀]
  have hdet_S₁ : Real.log S₁.det = Real.log S₀.det + 2 * Real.log Φ.det := by
    have hd : S₁.det = (Φ.det * S₀.det) * Φ.det := by
      simp [S₁, Φ, affineCov_def, Matrix.det_mul, Matrix.det_transpose]
    rw [hd, Real.log_mul (mul_pos hΦ_pos hS₀_pos).ne' hΦ_pos.ne',
      Real.log_mul hΦ_pos.ne' hS₀_pos.ne']; ring
  have hx_diff : x₁ - m₁ = Φ.toEuclideanLin (x₀ - m₀) := by
    rw [← affineFlowMap_affineFlowInv hA r 1 x₁, affineFlowMap_apply]
    simp only [m₁, Φ, x₀, affineMean_def, map_sub]; abel
  have hS₁_inv : S₁⁻¹ = (Φᵀ)⁻¹ * S₀⁻¹ * Φ⁻¹ := Matrix.inv_eq_right_inv <| by
    change (Φ * S₀ * Φᵀ) * ((Φᵀ)⁻¹ * S₀⁻¹ * Φ⁻¹) = 1
    calc (Φ * S₀ * Φᵀ) * ((Φᵀ)⁻¹ * S₀⁻¹ * Φ⁻¹)
        = Φ * S₀ * (Φᵀ * (Φᵀ)⁻¹) * S₀⁻¹ * Φ⁻¹ := by simp only [mul_assoc]
      _ = Φ * (S₀ * S₀⁻¹) * Φ⁻¹ := by
          rw [Matrix.mul_nonsing_inv _ hΦT_unit, mul_one, mul_assoc Φ S₀ S₀⁻¹]
      _ = 1 := by rw [Matrix.mul_nonsing_inv _ hS₀_unit, mul_one, Matrix.mul_nonsing_inv _ hΦ_unit]
  have hquad : ⟪x₁ - m₁, S₁⁻¹.toEuclideanLin (x₁ - m₁)⟫ =
      ⟪x₀ - m₀, S₀⁻¹.toEuclideanLin (x₀ - m₀)⟫ := by
    rw [hx_diff, Matrix.inner_toEuclideanLin_toEuclideanLin,
      Matrix.conjTranspose_eq_transpose_of_trivial, hS₁_inv]
    have hmat : Φᵀ * ((Φᵀ)⁻¹ * S₀⁻¹ * Φ⁻¹) * Φ = S₀⁻¹ := by
      calc Φᵀ * ((Φᵀ)⁻¹ * S₀⁻¹ * Φ⁻¹) * Φ
          = (Φᵀ * (Φᵀ)⁻¹) * S₀⁻¹ * (Φ⁻¹ * Φ) := by simp only [mul_assoc]
        _ = S₀⁻¹ := by rw [Matrix.mul_nonsing_inv _ hΦT_unit, Matrix.nonsing_inv_mul _ hΦ_unit,
            one_mul, mul_one]
    rw [hmat]
  rw [hdet_S₁, hquad, log_det_affinePropagator hA (right_mem_Icc.mpr zero_le_one)]; ring

end LiouvilleAndLogDensity

end Papers.arxiv_2609_31544
