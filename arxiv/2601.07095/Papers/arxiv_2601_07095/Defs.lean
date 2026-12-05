module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tadashi Wadayama, Takumi Takahashi,
   "Score-Based VAMP with Fisher-Information-Based Onsager Correction", arXiv:2601.07095 (v1),
   https://arxiv.org/abs/2601.07095. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Euclidean
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.Trace

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Core Definitions and API for Score-Based VAMP (`arXiv:2601.07095v1`)

Core mathematical definitions and evaluation API for Tadashi Wadayama and Takumi Takahashi,
*"Score-Based VAMP with Fisher-Information-Based Onsager Correction"* (`arXiv:2601.07095v1`,
`main.tex`), built on canonical `Mathlib` and `PaperLib`
carriers (`EuclideanSpace ℝ (Fin N)`, `InformationTheory.isotropicGaussianPDF`, and
`InformationTheory.densityFisherInfo`).

## Main declarations

- **Score, Fisher information, and divergence**: `scoreFn`, `scoreFn_def`, `scoreFn_apply`,
  `norm_scoreFn_eq_norm_fderiv_log`, `densityFisherInfo_eq_integral_norm_scoreFn_sq`,
  `scoreFn_eq_inv_smul_gradient`, `condScoreFn`, `condScoreFn_def`, `condScoreFn_apply`,
  `condFisherInfo`, `condFisherInfo_def`, `condFisherInfo_apply`, `condFisherInfo_nonneg`,
  `vecDiv`, `vecDiv_def`, `vecDiv_apply`, `vecDiv_eq_sum`.
- **SISO module and SC-VAMP recursion**: `sisoPosteriorMean`, `onsagerCoeff`, `sisoPosteriorVar`,
  `sisoExtrinsicMean`, `sisoExtrinsicVar`, `SisoUpdate`, `sisoUpdateFromScore`,
  `witnessSisoUpdate`, `ScVampIterate`, `scVampInit`, `scVampStep`, `scVampTrajectory`,
  `witnessScVampIterate`.
- **Gaussian transition kernel**: `gaussKernel`, `gaussKernel_of_pos`, `gaussKernel_pos`,
  `hasGradientAt_gaussKernel`, `scoreFn_gaussKernel`, `smul_gaussKernel_eq_add_smul_gradient`.
- **Linear observation LMMSE and scalar channel scores**: `lmmsePrecision`, `lmmsePosteriorCov`,
  `lmmseGainMatrix`, `lmmseEstimator`, `scalarLikelihoodScore`, `scalarGaussianPriorScore`.

## Source correspondence

- `main.tex`:
  - Section II-A (lines 322–329): `scoreFn`, `condScoreFn`,
    `densityFisherInfo_eq_integral_norm_scoreFn_sq`, `condFisherInfo`.
  - Section III-A (`\eqref{eq:tweedie}`–`\eqref{eq:onsager}`, line 499): `sisoPosteriorMean`,
    `onsagerCoeff`, `sisoPosteriorVar`, `sisoExtrinsicMean`, `sisoExtrinsicVar`, `SisoUpdate`,
    `sisoUpdateFromScore`.
  - Section III-B (`\eqref{eq:extrinsic}`–line 558): `ScVampIterate`, `scVampInit`, `scVampStep`,
    `scVampTrajectory`.
  - Section III-C2 & III-C6 (`\eqref{eq:stein_identity}`, `\eqref{eq:score_Onsager}`):
    `gaussKernel`, `hasGradientAt_gaussKernel`, `scoreFn_gaussKernel`,
    `smul_gaussKernel_eq_add_smul_gradient`, `vecDiv`.
  - Section III-D & IV-B (`\eqref{eq:lmmse_def}`–`\eqref{eq:alpha_standard}`,
    `\eqref{eq:linear_score}`–line 991): `lmmsePrecision`, `lmmsePosteriorCov`,
    `lmmseGainMatrix`, `lmmseEstimator`, `scalarLikelihoodScore`, `scalarGaussianPriorScore`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Real
open scoped RealInnerProductSpace Matrix

namespace Papers.arxiv_2601_07095

/-! ### 1. Score, Conditional Fisher Information, and Vector Divergence -/

section ScoreAndFisher

/-- Multivariate score function $s_p(x) = \nabla_x \log p(x)$ of a real-valued density `p` on
`EuclideanSpace ℝ (Fin N)`. -/
noncomputable def scoreFn {N : ℕ} (p : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  gradient (fun u ↦ Real.log (p u)) x

theorem scoreFn_def {N : ℕ} (p : EuclideanSpace ℝ (Fin N) → ℝ) :
    scoreFn p = fun x ↦ gradient (fun u ↦ Real.log (p u)) x := by rfl

@[simp, grind =]
theorem scoreFn_apply {N : ℕ} (p : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    scoreFn p x = gradient (fun u ↦ Real.log (p u)) x := by rfl

/-- The Euclidean norm of `scoreFn p x` equals the operator norm of `fderiv ℝ (log ∘ p) x`. -/
theorem norm_scoreFn_eq_norm_fderiv_log {N : ℕ} (p : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    ‖scoreFn p x‖ = ‖fderiv ℝ (fun u ↦ Real.log (p u)) x‖ := by
  rw [scoreFn_apply, gradient, LinearIsometryEquiv.norm_map]

/-- Canonical `InformationTheory.densityFisherInfo p` coincides with the expected squared Euclidean
norm $\int \|s_p(x)\|^2 p(x)\,\mathrm{d}x$ of `scoreFn p`. -/
theorem densityFisherInfo_eq_integral_norm_scoreFn_sq {N : ℕ}
    (p : EuclideanSpace ℝ (Fin N) → ℝ) :
    InformationTheory.densityFisherInfo p =
      ∫ x : EuclideanSpace ℝ (Fin N), ‖scoreFn p x‖ ^ 2 * p x := by
  rw [InformationTheory.densityFisherInfo_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [norm_scoreFn_eq_norm_fderiv_log, mul_comm]

/-- At any point `x` where `p` is differentiable and strictly positive, `scoreFn p x` equals
`(p x)⁻¹ • gradient p x`. -/
theorem scoreFn_eq_inv_smul_gradient {N : ℕ} {p : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hp : DifferentiableAt ℝ p x) (hpos : 0 < p x) :
    scoreFn p x = (p x)⁻¹ • gradient p x := by
  have hlog : HasFDerivAt (fun u ↦ Real.log (p u)) ((p x)⁻¹ • fderiv ℝ p x) x :=
    hp.hasFDerivAt.log hpos.ne'
  rw [scoreFn_apply, hlog.hasGradientAt.gradient, gradient, map_smul]

/-- Conditional score function $s(x \mid y) = \nabla_x \log p(x \mid y)$ of a conditional density
`p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ`. -/
noncomputable def condScoreFn {N M : ℕ}
    (p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin N) :=
  scoreFn (fun u ↦ p u y) x

theorem condScoreFn_def {N M : ℕ}
    (p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ) :
    condScoreFn p = fun x y ↦ scoreFn (fun u ↦ p u y) x := by rfl

@[simp, grind =]
theorem condScoreFn_apply {N M : ℕ}
    (p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) :
    condScoreFn p x y = scoreFn (fun u ↦ p u y) x := by rfl

/-- Conditional Fisher information $J_{X \mid Y} = \int J_{p(\cdot \mid y)} p_Y(y)\,\mathrm{d}y$
built from `InformationTheory.densityFisherInfo` on each conditional slice `pCond · y`. -/
noncomputable def condFisherInfo {N M : ℕ}
    (pCond : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (pY : EuclideanSpace ℝ (Fin M) → ℝ) : ℝ :=
  ∫ y : EuclideanSpace ℝ (Fin M), InformationTheory.densityFisherInfo (fun x ↦ pCond x y) * pY y

theorem condFisherInfo_def {N M : ℕ}
    (pCond : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (pY : EuclideanSpace ℝ (Fin M) → ℝ) :
    condFisherInfo pCond pY =
      ∫ y : EuclideanSpace ℝ (Fin M),
        InformationTheory.densityFisherInfo (fun x ↦ pCond x y) * pY y := by rfl

@[simp, grind =]
theorem condFisherInfo_apply {N M : ℕ}
    (pCond : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (pY : EuclideanSpace ℝ (Fin M) → ℝ) :
    condFisherInfo pCond pY =
      ∫ y : EuclideanSpace ℝ (Fin M),
        InformationTheory.densityFisherInfo (fun x ↦ pCond x y) * pY y := by rfl

/-- Conditional Fisher information is nonnegative whenever `pCond` and `pY` are nonnegative. -/
theorem condFisherInfo_nonneg {N M : ℕ}
    {pCond : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {pY : EuclideanSpace ℝ (Fin M) → ℝ}
    (hCond : ∀ x y, 0 ≤ pCond x y) (hY : ∀ y, 0 ≤ pY y) :
    0 ≤ condFisherInfo pCond pY :=
  integral_nonneg fun y ↦
    mul_nonneg (InformationTheory.fisherInfo_nonneg fun x ↦ hCond x y) (hY y)

/-- Divergence $\nabla \cdot \eta(x) = \mathrm{Tr}(D\eta(x))$ of a vector field
`η : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)` at `x`. -/
noncomputable def vecDiv {N : ℕ} (η : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N)) (fderiv ℝ η x).toLinearMap

theorem vecDiv_def {N : ℕ} (η : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) :
    vecDiv η = fun x ↦
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N)) (fderiv ℝ η x).toLinearMap := by rfl

@[simp, grind =]
theorem vecDiv_apply {N : ℕ} (η : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) :
    vecDiv η x = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N)) (fderiv ℝ η x).toLinearMap := by rfl

/-- Coordinate sum representation of `vecDiv` in the standard orthonormal basis of
`EuclideanSpace ℝ (Fin N)`. -/
theorem vecDiv_eq_sum {N : ℕ} (η : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) :
    vecDiv η x = ∑ i : Fin N, fderiv ℝ η x (EuclideanSpace.single i 1) i := by
  let b := PiLp.basisFun 2 ℝ (Fin N)
  rw [vecDiv_apply, LinearMap.trace_eq_matrix_trace ℝ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, b,
    PiLp.basisFun_apply]
  rfl

end ScoreAndFisher

/-! ### 2. SISO Module Equations and SC-VAMP Recursion -/

section SisoAndVamp

/-- Tweedie posterior mean $\bm{x}_{\mathrm{post}} = \bm{x}_{\mathrm{in}} + v_{\mathrm{in}} s$
of a score-based SISO module. -/
def sisoPosteriorMean {N : ℕ} (xIn : EuclideanSpace ℝ (Fin N)) (vIn : ℝ)
    (s : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  xIn + vIn • s

theorem sisoPosteriorMean_def {N : ℕ} (xIn : EuclideanSpace ℝ (Fin N)) (vIn : ℝ)
    (s : EuclideanSpace ℝ (Fin N)) :
    sisoPosteriorMean xIn vIn s = xIn + vIn • s := by rfl

@[simp, grind =]
theorem sisoPosteriorMean_apply {N : ℕ} (xIn : EuclideanSpace ℝ (Fin N)) (vIn : ℝ)
    (s : EuclideanSpace ℝ (Fin N)) :
    sisoPosteriorMean xIn vIn s = xIn + vIn • s := by rfl

/-- Fisher-information-based Onsager coefficient
$\alpha(v_{\mathrm{in}}) = 1 - \frac{v_{\mathrm{in}}}{N} J$. -/
noncomputable def onsagerCoeff (N : ℕ) (vIn J : ℝ) : ℝ :=
  1 - (vIn / N) * J

theorem onsagerCoeff_def (N : ℕ) (vIn J : ℝ) :
    onsagerCoeff N vIn J = 1 - (vIn / N) * J := by rfl

@[simp, grind =]
theorem onsagerCoeff_apply (N : ℕ) (vIn J : ℝ) :
    onsagerCoeff N vIn J = 1 - (vIn / N) * J := by rfl

/-- Posterior error variance $v_{\mathrm{post}} = v_{\mathrm{in}} \alpha$ of a SISO module. -/
def sisoPosteriorVar (vIn alpha : ℝ) : ℝ :=
  vIn * alpha

theorem sisoPosteriorVar_def (vIn alpha : ℝ) :
    sisoPosteriorVar vIn alpha = vIn * alpha := by rfl

@[simp, grind =]
theorem sisoPosteriorVar_apply (vIn alpha : ℝ) :
    sisoPosteriorVar vIn alpha = vIn * alpha := by rfl

/-- Extrinsic mean
$\bm{x}_{\mathrm{out}} = \frac{\bm{x}_{\mathrm{post}} - \alpha \bm{x}_{\mathrm{in}}}{1 - \alpha}$
produced by a SISO module for `alpha ≠ 1`. -/
noncomputable def sisoExtrinsicMean {N : ℕ} (xPost xIn : EuclideanSpace ℝ (Fin N)) (alpha : ℝ) :
    EuclideanSpace ℝ (Fin N) :=
  (1 - alpha)⁻¹ • (xPost - alpha • xIn)

theorem sisoExtrinsicMean_def {N : ℕ} (xPost xIn : EuclideanSpace ℝ (Fin N)) (alpha : ℝ) :
    sisoExtrinsicMean xPost xIn alpha = (1 - alpha)⁻¹ • (xPost - alpha • xIn) := by rfl

@[simp, grind =]
theorem sisoExtrinsicMean_apply {N : ℕ} (xPost xIn : EuclideanSpace ℝ (Fin N)) (alpha : ℝ) :
    sisoExtrinsicMean xPost xIn alpha = (1 - alpha)⁻¹ • (xPost - alpha • xIn) := by rfl

/-- Extrinsic variance $v_{\mathrm{out}} = \frac{\alpha}{1 - \alpha} v_{\mathrm{in}}$
produced by a SISO module for `alpha ≠ 1`. -/
noncomputable def sisoExtrinsicVar (vIn alpha : ℝ) : ℝ :=
  (alpha / (1 - alpha)) * vIn

theorem sisoExtrinsicVar_def (vIn alpha : ℝ) :
    sisoExtrinsicVar vIn alpha = (alpha / (1 - alpha)) * vIn := by rfl

@[simp, grind =]
theorem sisoExtrinsicVar_apply (vIn alpha : ℝ) :
    sisoExtrinsicVar vIn alpha = (alpha / (1 - alpha)) * vIn := by rfl

/-- Extrinsic output pair $(\bm{x}_{\mathrm{out}}, v_{\mathrm{out}})$ returned by a SISO module
in `EuclideanSpace ℝ (Fin N)`. -/
@[ext]
structure SisoUpdate (N : ℕ) where
  /-- Extrinsic mean vector $\bm{x}_{\mathrm{out}} \in \mathbb{R}^N$. -/
  xOut : EuclideanSpace ℝ (Fin N)
  /-- Extrinsic scalar variance $v_{\mathrm{out}} \in \mathbb{R}$. -/
  vOut : ℝ

/-- Evaluates a score-based SISO module from input $(\bm{x}_{\mathrm{in}}, v_{\mathrm{in}})$,
score vector `s`, and Fisher information `J`. -/
noncomputable def sisoUpdateFromScore {N : ℕ} (xIn : EuclideanSpace ℝ (Fin N)) (vIn : ℝ)
    (s : EuclideanSpace ℝ (Fin N)) (J : ℝ) : SisoUpdate N :=
  let alpha := onsagerCoeff N vIn J
  let xPost := sisoPosteriorMean xIn vIn s
  { xOut := sisoExtrinsicMean xPost xIn alpha
    vOut := sisoExtrinsicVar vIn alpha }

theorem sisoUpdateFromScore_def {N : ℕ} (xIn : EuclideanSpace ℝ (Fin N)) (vIn : ℝ)
    (s : EuclideanSpace ℝ (Fin N)) (J : ℝ) :
    sisoUpdateFromScore xIn vIn s J =
      { xOut := sisoExtrinsicMean (sisoPosteriorMean xIn vIn s) xIn (onsagerCoeff N vIn J)
        vOut := sisoExtrinsicVar vIn (onsagerCoeff N vIn J) } := by rfl

@[simp, grind =]
theorem sisoUpdateFromScore_xOut {N : ℕ} (xIn : EuclideanSpace ℝ (Fin N)) (vIn : ℝ)
    (s : EuclideanSpace ℝ (Fin N)) (J : ℝ) :
    (sisoUpdateFromScore xIn vIn s J).xOut =
      sisoExtrinsicMean (sisoPosteriorMean xIn vIn s) xIn (onsagerCoeff N vIn J) := by rfl

@[simp, grind =]
theorem sisoUpdateFromScore_vOut {N : ℕ} (xIn : EuclideanSpace ℝ (Fin N)) (vIn : ℝ)
    (s : EuclideanSpace ℝ (Fin N)) (J : ℝ) :
    (sisoUpdateFromScore xIn vIn s J).vOut =
      sisoExtrinsicVar vIn (onsagerCoeff N vIn J) := by rfl

/-- Non-degenerate 2D intended-domain witness for `SisoUpdate 2` (standard Gaussian prior in 2D
with `vIn = 1`, `J = 1`, `xIn = (1, 0)`, `s = (-1/2, 0)`). -/
noncomputable def witnessSisoUpdate : SisoUpdate 2 :=
  sisoUpdateFromScore (EuclideanSpace.single 0 1) 1 (EuclideanSpace.single 0 (-1 / 2)) 1

/-- State of one full iteration of two-module SC-VAMP exchanging extrinsic means and variances
between Module A (observation) and Module B (denoiser). -/
@[ext]
structure ScVampIterate (N : ℕ) where
  /-- Extrinsic mean output of Module A. -/
  xOutA : EuclideanSpace ℝ (Fin N)
  /-- Extrinsic variance output of Module A. -/
  vOutA : ℝ
  /-- Extrinsic mean output of Module B. -/
  xOutB : EuclideanSpace ℝ (Fin N)
  /-- Extrinsic variance output of Module B. -/
  vOutB : ℝ

/-- Standard SC-VAMP initialization at `t = 0`: $\bm{x}_{\mathrm{out}, B}^{(0)} = \bm{0}$ and
$v_{\mathrm{out}, B}^{(0)} = v_{\mathrm{init}}$. -/
def scVampInit (N : ℕ) (vInit : ℝ) : ScVampIterate N :=
  { xOutA := 0
    vOutA := vInit
    xOutB := 0
    vOutB := vInit }

theorem scVampInit_def (N : ℕ) (vInit : ℝ) :
    scVampInit N vInit =
      { xOutA := 0, vOutA := vInit, xOutB := 0, vOutB := vInit } := by rfl

@[simp, grind =]
theorem scVampInit_xOutA (N : ℕ) (vInit : ℝ) : (scVampInit N vInit).xOutA = 0 := by rfl

@[simp, grind =]
theorem scVampInit_vOutA (N : ℕ) (vInit : ℝ) : (scVampInit N vInit).vOutA = vInit := by rfl

@[simp, grind =]
theorem scVampInit_xOutB (N : ℕ) (vInit : ℝ) : (scVampInit N vInit).xOutB = 0 := by rfl

@[simp, grind =]
theorem scVampInit_vOutB (N : ℕ) (vInit : ℝ) : (scVampInit N vInit).vOutB = vInit := by rfl

/-- One synchronous cycle of SC-VAMP: Module A consumes
$(\bm{x}_{\mathrm{out}, B}, v_{\mathrm{out}, B})$ and passes its extrinsic output
$(\bm{x}_{\mathrm{out}, A}, v_{\mathrm{out}, A})$ to Module B. -/
noncomputable def scVampStep {N : ℕ}
    (scoreA : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N))
    (fisherA : ℝ → ℝ)
    (scoreB : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N))
    (fisherB : ℝ → ℝ)
    (st : ScVampIterate N) : ScVampIterate N :=
  let upA := sisoUpdateFromScore st.xOutB st.vOutB (scoreA st.xOutB st.vOutB) (fisherA st.vOutB)
  let upB :=
    sisoUpdateFromScore upA.xOut upA.vOut (scoreB upA.xOut upA.vOut) (fisherB upA.vOut)
  { xOutA := upA.xOut
    vOutA := upA.vOut
    xOutB := upB.xOut
    vOutB := upB.vOut }

theorem scVampStep_def {N : ℕ}
    (scoreA : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N))
    (fisherA : ℝ → ℝ)
    (scoreB : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N))
    (fisherB : ℝ → ℝ)
    (st : ScVampIterate N) :
    scVampStep scoreA fisherA scoreB fisherB st =
      let upA :=
        sisoUpdateFromScore st.xOutB st.vOutB (scoreA st.xOutB st.vOutB) (fisherA st.vOutB)
      let upB :=
        sisoUpdateFromScore upA.xOut upA.vOut (scoreB upA.xOut upA.vOut) (fisherB upA.vOut)
      { xOutA := upA.xOut, vOutA := upA.vOut, xOutB := upB.xOut, vOutB := upB.vOut } := by rfl

@[simp, grind =]
theorem scVampStep_xOutA {N : ℕ}
    (scoreA : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N))
    (fisherA : ℝ → ℝ)
    (scoreB : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N))
    (fisherB : ℝ → ℝ)
    (st : ScVampIterate N) :
    (scVampStep scoreA fisherA scoreB fisherB st).xOutA =
      (sisoUpdateFromScore st.xOutB st.vOutB (scoreA st.xOutB st.vOutB) (fisherA st.vOutB)).xOut :=
  by rfl

@[simp, grind =]
theorem scVampStep_vOutA {N : ℕ}
    (scoreA : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N))
    (fisherA : ℝ → ℝ)
    (scoreB : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N))
    (fisherB : ℝ → ℝ)
    (st : ScVampIterate N) :
    (scVampStep scoreA fisherA scoreB fisherB st).vOutA =
      (sisoUpdateFromScore st.xOutB st.vOutB (scoreA st.xOutB st.vOutB) (fisherA st.vOutB)).vOut :=
  by rfl

@[simp, grind =]
theorem scVampStep_xOutB {N : ℕ}
    (scoreA : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N))
    (fisherA : ℝ → ℝ)
    (scoreB : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N))
    (fisherB : ℝ → ℝ)
    (st : ScVampIterate N) :
    (scVampStep scoreA fisherA scoreB fisherB st).xOutB =
      let upA :=
        sisoUpdateFromScore st.xOutB st.vOutB (scoreA st.xOutB st.vOutB) (fisherA st.vOutB)
      (sisoUpdateFromScore upA.xOut upA.vOut (scoreB upA.xOut upA.vOut) (fisherB upA.vOut)).xOut :=
  by rfl

@[simp, grind =]
theorem scVampStep_vOutB {N : ℕ}
    (scoreA : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N))
    (fisherA : ℝ → ℝ)
    (scoreB : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N))
    (fisherB : ℝ → ℝ)
    (st : ScVampIterate N) :
    (scVampStep scoreA fisherA scoreB fisherB st).vOutB =
      let upA :=
        sisoUpdateFromScore st.xOutB st.vOutB (scoreA st.xOutB st.vOutB) (fisherA st.vOutB)
      (sisoUpdateFromScore upA.xOut upA.vOut (scoreB upA.xOut upA.vOut) (fisherB upA.vOut)).vOut :=
  by rfl

/-- Iterative trajectory `t ↦ st^(t)` of SC-VAMP starting from `scVampInit N vInit`. -/
noncomputable def scVampTrajectory {N : ℕ}
    (scoreA : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N))
    (fisherA : ℝ → ℝ)
    (scoreB : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N))
    (fisherB : ℝ → ℝ)
    (vInit : ℝ) : ℕ → ScVampIterate N
  | 0 => scVampInit N vInit
  | t + 1 => scVampStep scoreA fisherA scoreB fisherB
      (scVampTrajectory scoreA fisherA scoreB fisherB vInit t)

@[simp, grind =]
theorem scVampTrajectory_zero {N : ℕ}
    (scoreA : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N))
    (fisherA : ℝ → ℝ)
    (scoreB : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N))
    (fisherB : ℝ → ℝ)
    (vInit : ℝ) :
    scVampTrajectory scoreA fisherA scoreB fisherB vInit 0 = scVampInit N vInit := by rfl

@[simp, grind =]
theorem scVampTrajectory_succ {N : ℕ}
    (scoreA : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N))
    (fisherA : ℝ → ℝ)
    (scoreB : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N))
    (fisherB : ℝ → ℝ)
    (vInit : ℝ) (t : ℕ) :
    scVampTrajectory scoreA fisherA scoreB fisherB vInit (t + 1) =
      scVampStep scoreA fisherA scoreB fisherB
        (scVampTrajectory scoreA fisherA scoreB fisherB vInit t) := by rfl

theorem scVampTrajectory_def {N : ℕ}
    (scoreA : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N))
    (fisherA : ℝ → ℝ)
    (scoreB : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N))
    (fisherB : ℝ → ℝ)
    (vInit : ℝ) (t : ℕ) :
    scVampTrajectory scoreA fisherA scoreB fisherB vInit t =
      Nat.rec (scVampInit N vInit)
        (fun _ prev ↦ scVampStep scoreA fisherA scoreB fisherB prev) t := by
  induction t with
  | zero => rfl
  | succ k ih => rw [scVampTrajectory_succ, ih]

/-- Non-degenerate 2D Gaussian-channel witness for `ScVampIterate 2` at `t = 1` with `P = 1`,
`sigma2 = 1`, `vInit = 1`, and observation `y = (1, 1)`. -/
noncomputable def witnessScVampIterate : ScVampIterate 2 :=
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ 1
  scVampTrajectory
    (fun xIn vIn ↦ (1 + vIn)⁻¹ • (y - xIn))
    (fun vIn ↦ 2 * (1 + vIn)⁻¹)
    (fun xIn vIn ↦ -(1 + vIn)⁻¹ • xIn)
    (fun vIn ↦ 2 * (1 + vIn)⁻¹)
    1 1

end SisoAndVamp

/-! ### 3. Isotropic Gaussian Transition Kernel -/

section GaussianKernel

/-- Isotropic $N$-dimensional Gaussian transition density
$p(\bm{x}_{\mathrm{in}} \mid \bm{x}) =
\mathrm{isotropicGaussianPDF}_v(\bm{x}_{\mathrm{in}} - \bm{x})$ on `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def gaussKernel (N : ℕ) (v : ℝ) (xIn x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  InformationTheory.isotropicGaussianPDF v (xIn - x)

theorem gaussKernel_def (N : ℕ) (v : ℝ) (xIn x : EuclideanSpace ℝ (Fin N)) :
    gaussKernel N v xIn x = InformationTheory.isotropicGaussianPDF v (xIn - x) := by rfl

@[simp, grind =]
theorem gaussKernel_apply (N : ℕ) (v : ℝ) (xIn x : EuclideanSpace ℝ (Fin N)) :
    gaussKernel N v xIn x = InformationTheory.isotropicGaussianPDF v (xIn - x) := by rfl

/-- Closed-form exponential formula for `gaussKernel` when `0 < v`. -/
theorem gaussKernel_of_pos {N : ℕ} {v : ℝ} (hv : 0 < v) (xIn x : EuclideanSpace ℝ (Fin N)) :
    gaussKernel N v xIn x =
      (2 * Real.pi * v) ^ (-(N : ℝ) / 2) * Real.exp (-‖xIn - x‖ ^ 2 / (2 * v)) := by
  rw [gaussKernel_apply, InformationTheory.isotropicGaussianPDF_apply hv, finrank_euclideanSpace,
    Fintype.card_fin]

/-- For `v ≤ 0`, `gaussKernel` vanishes identically. -/
theorem gaussKernel_of_nonpos {N : ℕ} {v : ℝ} (hv : v ≤ 0) (xIn x : EuclideanSpace ℝ (Fin N)) :
    gaussKernel N v xIn x = 0 := by
  rw [gaussKernel_apply, InformationTheory.isotropicGaussianPDF_of_nonpos hv]

/-- Strict positivity of `gaussKernel` for `v > 0`. -/
theorem gaussKernel_pos {N : ℕ} {v : ℝ} (hv : 0 < v) (xIn x : EuclideanSpace ℝ (Fin N)) :
    0 < gaussKernel N v xIn x :=
  InformationTheory.isotropicGaussianPDF_pos hv (xIn - x)

/-- Nonnegativity of `gaussKernel` for all `v : ℝ`. -/
theorem gaussKernel_nonneg {N : ℕ} (v : ℝ) (xIn x : EuclideanSpace ℝ (Fin N)) :
    0 ≤ gaussKernel N v xIn x :=
  InformationTheory.isotropicGaussianPDF_nonneg v (xIn - x)

/-- Symmetry `gaussKernel N v xIn x = gaussKernel N v x xIn`. -/
theorem gaussKernel_symm {N : ℕ} (v : ℝ) (xIn x : EuclideanSpace ℝ (Fin N)) :
    gaussKernel N v xIn x = gaussKernel N v x xIn := by
  rw [gaussKernel_apply, gaussKernel_apply, ← neg_sub x xIn,
    InformationTheory.isotropicGaussianPDF_neg]

/-- Exact spatial gradient of the isotropic Gaussian kernel `u ↦ gaussKernel N v u x` at `xIn`
for `v > 0`:
$\nabla_{\bm{x}_{\mathrm{in}}} p(\bm{x}_{\mathrm{in}} \mid \bm{x}) =
-\frac{p(\bm{x}_{\mathrm{in}} \mid \bm{x})}{v} (\bm{x}_{\mathrm{in}} - \bm{x})$. -/
theorem hasGradientAt_gaussKernel {N : ℕ} {v : ℝ} (hv : 0 < v)
    (xIn x : EuclideanSpace ℝ (Fin N)) :
    HasGradientAt (fun u ↦ gaussKernel N v u x)
      (-(gaussKernel N v xIn x / v) • (xIn - x)) xIn := by
  have hsub : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin N) ↦ u - x)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) xIn :=
    (hasFDerivAt_id xIn).sub_const x
  have hnorm : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin N) ↦ ‖u - x‖ ^ 2)
      (2 • innerSL ℝ (xIn - x)) xIn := by
    simpa only [ContinuousLinearMap.comp_id] using hsub.norm_sq
  have hexp_arg : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin N) ↦ -‖u - x‖ ^ 2 / (2 * v))
      ((-(2 * v)⁻¹) • (2 • innerSL ℝ (xIn - x))) xIn := by
    have hneg : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin N) ↦ -‖u - x‖ ^ 2)
        (-(2 • innerSL ℝ (xIn - x))) xIn := hnorm.neg
    simpa only [div_eq_mul_inv, mul_comm, smul_neg, neg_smul] using hneg.const_mul (2 * v)⁻¹
  have hexp : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin N) ↦ Real.exp (-‖u - x‖ ^ 2 / (2 * v)))
      (Real.exp (-‖xIn - x‖ ^ 2 / (2 * v)) •
        ((-(2 * v)⁻¹) • (2 • innerSL ℝ (xIn - x)))) xIn :=
    hexp_arg.exp
  have hfull : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin N) ↦ gaussKernel N v u x)
      ((2 * Real.pi * v) ^ (-(N : ℝ) / 2) •
        (Real.exp (-‖xIn - x‖ ^ 2 / (2 * v)) •
          ((-(2 * v)⁻¹) • (2 • innerSL ℝ (xIn - x))))) xIn := by
    have heq : (fun u ↦ gaussKernel N v u x) =
        fun u ↦ (2 * Real.pi * v) ^ (-(N : ℝ) / 2) * Real.exp (-‖u - x‖ ^ 2 / (2 * v)) :=
      funext fun u ↦ gaussKernel_of_pos hv u x
    rw [heq]
    exact hexp.const_mul ((2 * Real.pi * v) ^ (-(N : ℝ) / 2))
  have hdual :
      ((2 * Real.pi * v) ^ (-(N : ℝ) / 2) •
        (Real.exp (-‖xIn - x‖ ^ 2 / (2 * v)) •
          ((-(2 * v)⁻¹) • (2 • innerSL ℝ (xIn - x))))) =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))
          (-(gaussKernel N v xIn x / v) • (xIn - x)) := by
    ext w
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      innerSL_apply_apply, map_smul, InnerProductSpace.toDual_apply_apply,
      gaussKernel_of_pos hv]
    field_simp [hv.ne']
  simpa only [LinearIsometryEquiv.symm_apply_apply] using (hfull.congr_fderiv hdual).hasGradientAt

/-- Analytical conditional score of the isotropic Gaussian noise channel `X_in = X + Z`
($Z \sim \mathcal{N}(\bm{0}, v\bm{I}_N)$) for `v > 0`:
$\nabla_{\bm{x}_{\mathrm{in}}} \log p(\bm{x}_{\mathrm{in}} \mid \bm{x}) =
-v^{-1}(\bm{x}_{\mathrm{in}} - \bm{x})$. -/
theorem scoreFn_gaussKernel {N : ℕ} {v : ℝ} (hv : 0 < v)
    (xIn x : EuclideanSpace ℝ (Fin N)) :
    scoreFn (fun u ↦ gaussKernel N v u x) xIn = -v⁻¹ • (xIn - x) := by
  have hg := hasGradientAt_gaussKernel hv xIn x
  have hpos := gaussKernel_pos hv xIn x
  rw [scoreFn_eq_inv_smul_gradient hg.differentiableAt hpos, hg.gradient, smul_smul]
  congr 1
  field_simp [hv.ne']

/-- Pointwise Gaussian kernel identity
$p(\bm{x}_{\mathrm{in}} \mid \bm{x})\,\bm{x} =
p(\bm{x}_{\mathrm{in}} \mid \bm{x})\,\bm{x}_{\mathrm{in}} +
v \nabla_{\bm{x}_{\mathrm{in}}} p(\bm{x}_{\mathrm{in}} \mid \bm{x})$ for `v > 0`. -/
theorem smul_gaussKernel_eq_add_smul_gradient {N : ℕ} {v : ℝ} (hv : 0 < v)
    (xIn x : EuclideanSpace ℝ (Fin N)) :
    gaussKernel N v xIn x • x =
      gaussKernel N v xIn x • xIn + v • gradient (fun u ↦ gaussKernel N v u x) xIn := by
  rw [(hasGradientAt_gaussKernel hv xIn x).gradient, smul_smul]
  have hmul : v * -(gaussKernel N v xIn x / v) = -gaussKernel N v xIn x := by
    field_simp [hv.ne']
  rw [hmul, neg_smul, smul_sub]
  abel

end GaussianKernel

/-! ### 4. Linear MMSE Estimator and Scalar Gaussian Channel Scores -/

section LinearAndScalarScores

/-- Posterior precision matrix
$\bm{\Sigma}_{\mathrm{post}}^{-1} = v_{\mathrm{in}}^{-1}\bm{I}_N + \sigma_w^{-2}\bm{A}^\top\bm{A}$
for the standard linear model $\bm{y} = \bm{A}\bm{x} + \bm{n}$. -/
noncomputable def lmmsePrecision {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (vIn sigmaW2 : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  vIn⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ) + sigmaW2⁻¹ • (Aᵀ * A)

theorem lmmsePrecision_def {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (vIn sigmaW2 : ℝ) :
    lmmsePrecision A vIn sigmaW2 =
      vIn⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ) + sigmaW2⁻¹ • (Aᵀ * A) := by rfl

@[simp, grind =]
theorem lmmsePrecision_apply {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (vIn sigmaW2 : ℝ) :
    lmmsePrecision A vIn sigmaW2 =
      vIn⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ) + sigmaW2⁻¹ • (Aᵀ * A) := by rfl

/-- Posterior covariance matrix
$\bm{\Sigma}_{\mathrm{post}} =
(v_{\mathrm{in}}^{-1}\bm{I}_N + \sigma_w^{-2}\bm{A}^\top\bm{A})^{-1}$. -/
noncomputable def lmmsePosteriorCov {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (vIn sigmaW2 : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (lmmsePrecision A vIn sigmaW2)⁻¹

theorem lmmsePosteriorCov_def {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (vIn sigmaW2 : ℝ) :
    lmmsePosteriorCov A vIn sigmaW2 = (lmmsePrecision A vIn sigmaW2)⁻¹ := by rfl

@[simp, grind =]
theorem lmmsePosteriorCov_apply {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (vIn sigmaW2 : ℝ) :
    lmmsePosteriorCov A vIn sigmaW2 = (lmmsePrecision A vIn sigmaW2)⁻¹ := by rfl

/-- Linear gain matrix $\bm{K} = v_{\mathrm{in}}^{-1}\bm{\Sigma}_{\mathrm{post}}$ of the LMMSE
estimator with respect to $\bm{x}_{\mathrm{in}}$. -/
noncomputable def lmmseGainMatrix {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (vIn sigmaW2 : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  vIn⁻¹ • lmmsePosteriorCov A vIn sigmaW2

theorem lmmseGainMatrix_def {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (vIn sigmaW2 : ℝ) :
    lmmseGainMatrix A vIn sigmaW2 = vIn⁻¹ • lmmsePosteriorCov A vIn sigmaW2 := by rfl

@[simp, grind =]
theorem lmmseGainMatrix_apply {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (vIn sigmaW2 : ℝ) :
    lmmseGainMatrix A vIn sigmaW2 = vIn⁻¹ • lmmsePosteriorCov A vIn sigmaW2 := by rfl

/-- Wiener / LMMSE estimator
$\hat{\bm{x}}_{\mathrm{LMMSE}} =
\bm{\Sigma}_{\mathrm{post}}(v_{\mathrm{in}}^{-1}\bm{x}_{\mathrm{in}} +
\sigma_w^{-2}\bm{A}^\top\bm{y})$. -/
noncomputable def lmmseEstimator {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (vIn sigmaW2 : ℝ)
    (xIn : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) :
    EuclideanSpace ℝ (Fin N) :=
  (lmmsePosteriorCov A vIn sigmaW2).toEuclideanLin
    (vIn⁻¹ • xIn + sigmaW2⁻¹ • Aᵀ.toEuclideanLin y)

theorem lmmseEstimator_def {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (vIn sigmaW2 : ℝ)
    (xIn : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) :
    lmmseEstimator A vIn sigmaW2 xIn y =
      (lmmsePosteriorCov A vIn sigmaW2).toEuclideanLin
        (vIn⁻¹ • xIn + sigmaW2⁻¹ • Aᵀ.toEuclideanLin y) := by rfl

@[simp, grind =]
theorem lmmseEstimator_apply {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (vIn sigmaW2 : ℝ)
    (xIn : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) :
    lmmseEstimator A vIn sigmaW2 xIn y =
      (lmmsePosteriorCov A vIn sigmaW2).toEuclideanLin
        (vIn⁻¹ • xIn + sigmaW2⁻¹ • Aᵀ.toEuclideanLin y) := by rfl

/-- Likelihood-only smoothed conditional score
$s_A(x_{\mathrm{in}} \mid y) = \frac{y - x_{\mathrm{in}}}{\sigma^2 + v_{\mathrm{in}, A}}$
for Module A on the scalar AWGN channel $Y = X + Z$. -/
noncomputable def scalarLikelihoodScore (sigma2 vInA xIn y : ℝ) : ℝ :=
  (y - xIn) / (sigma2 + vInA)

theorem scalarLikelihoodScore_def (sigma2 vInA xIn y : ℝ) :
    scalarLikelihoodScore sigma2 vInA xIn y = (y - xIn) / (sigma2 + vInA) := by rfl

@[simp, grind =]
theorem scalarLikelihoodScore_apply (sigma2 vInA xIn y : ℝ) :
    scalarLikelihoodScore sigma2 vInA xIn y = (y - xIn) / (sigma2 + vInA) := by rfl

/-- Marginal score $s_B(x_{\mathrm{in}}) = -\frac{x_{\mathrm{in}}}{P + v_{\mathrm{in}, B}}$ for
Module B with Gaussian prior $X \sim \mathcal{N}(0, P)$ and input variance $v_{\mathrm{in}, B}$. -/
noncomputable def scalarGaussianPriorScore (P vInB xIn : ℝ) : ℝ :=
  -xIn / (P + vInB)

theorem scalarGaussianPriorScore_def (P vInB xIn : ℝ) :
    scalarGaussianPriorScore P vInB xIn = -xIn / (P + vInB) := by rfl

@[simp, grind =]
theorem scalarGaussianPriorScore_apply (P vInB xIn : ℝ) :
    scalarGaussianPriorScore P vInB xIn = -xIn / (P + vInB) := by rfl

end LinearAndScalarScores

end Papers.arxiv_2601_07095
