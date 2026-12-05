module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Abhisek Ganguly, Santosh Ansumali, and Sauro Succi, "Kinetic-based regularization: Learning spatial
derivatives and PDE applications", arXiv:2603.06380, https://arxiv.org/abs/2603.06380v1. Original
paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2603_06380/README.md. -/

public import PaperLib.Analysis.PDE.CompressibleEuler
public import PaperLib.Analysis.PDE.ConservationLaw
public import PaperLib.NumericalAnalysis.Approximation.GridError
public import PaperLib.NumericalAnalysis.FiniteDifference.NonuniformThreePoint
public import PaperLib.NumericalAnalysis.FiniteVolume.Euler1DRoe
public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import PaperLib.NumericalAnalysis.FiniteVolume.RoeSolver
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Benchmark Test Functions, Error Metrics, Non-Uniform FD Orders, and Hyperbolic PDE Schemes

Formalization in `namespace Papers.arxiv_2603_06380` of the benchmark test functions,
error/shock-capturing metrics, non-uniform finite-difference convergence theory, and conservative
hyperbolic PDE discretizations from Ganguly–Ansumali–Succi (`arXiv:2603.06380`, Section 3 and
Appendix A.4):

1. **Camel & Rastrigin benchmark functions**: `camelFunction` (positivity, $C^\infty$ regularity,
   unit Lebesgue integral over $\mathbb{R}^D$, and $D$-dim/1D derivatives including
   `hasDerivAt_deriv_camelFunction_one`) and `rastriginFunction` (nonnegativity, integer-lattice
   evaluation `rastriginFunction_int`, global minimum iff $x = 0$, $C^\infty$ regularity, and
   1D/$D$-dim derivatives).
2. **Normalized RMSE & shock metrics**: `supAbsGrid`, `normalizedMaxRMSE`, `l1GridError`,
   `linfGridError`, `gridRange` comparison (`linfGridError_eq_supAbsGrid_sub`,
   `gridRange_le_two_mul_supAbsGrid`), `postShockOscillation`, `shockTransitionThresholds`,
   `shockThickness`, `totalVariationWindow`, and `splineSmoothingFactor`.
3. **Non-uniform 3-point FD orders**: transparent recalls of
   `NumericalAnalysis.FiniteDifference.{nonUniformFD1, nonUniformFD2}`, quadratic exactness,
   $(M/6) h_- h_+$ and $(M/3)\max(h_-, h_+)$ error bounds, and cubic sharpness witnesses.
4. **Hyperbolic PDEs & conservative schemes**: Burgers' Riemann datum `burgersSodInit` and traveling
   shock `burgersShockWave` (Rankine–Hugoniot speed $1/2$ and Table 4 boundary values at $t = 0.3$),
   uniform/non-uniform MacCormack and KBR-MacCormack discrete conservation (including finite-domain
   `sum_Icc_kbrMacCormackUniformStep` and cell-width-weighted midpoint conservation
   `sum_Icc_mul_kbrMacCormackStep_midpoint`), transparent recalls of
   `NumericalAnalysis.FiniteVolume.{euler1DPrimToCons, euler1DFlux, embed1DTo3D, euler1DRoe*, ...}`,
   Sod shock tube admissibility and jump decomposition, and 1D Roe / KBR-Roe conservation bridges.

## Main declarations

* `Papers.arxiv_2603_06380.camelFunction`, `Papers.arxiv_2603_06380.camelFunction_pos`,
  `Papers.arxiv_2603_06380.camelFunction_one_fifth_pos`,
  `Papers.arxiv_2603_06380.contDiff_camelFunction`,
  `Papers.arxiv_2603_06380.integral_camelFunction_eq_one`,
  `Papers.arxiv_2603_06380.integral_camelFunction_one_fifth_eq_one`,
  `Papers.arxiv_2603_06380.camelGradient`, `Papers.arxiv_2603_06380.hasFDerivAt_camelFunction`,
  `Papers.arxiv_2603_06380.hasDerivAt_camelFunction_one`,
  `Papers.arxiv_2603_06380.hasDerivAt_deriv_camelFunction_one`,
  `Papers.arxiv_2603_06380.rastriginFunction`, `Papers.arxiv_2603_06380.rastriginFunction_zero`,
  `Papers.arxiv_2603_06380.rastriginFunction_int`,
  `Papers.arxiv_2603_06380.rastriginFunction_nonneg`,
  `Papers.arxiv_2603_06380.rastriginFunction_eq_zero_iff`,
  `Papers.arxiv_2603_06380.rastriginFunction_ten_nonneg`,
  `Papers.arxiv_2603_06380.rastriginFunction_ten_eq_zero_iff`,
  `Papers.arxiv_2603_06380.contDiff_rastriginFunction`,
  `Papers.arxiv_2603_06380.rastriginGradient`,
  `Papers.arxiv_2603_06380.hasFDerivAt_rastriginFunction`,
  `Papers.arxiv_2603_06380.hasDerivAt_rastriginFunction_one`,
  `Papers.arxiv_2603_06380.hasDerivAt_deriv_rastriginFunction_one`.
* `Papers.arxiv_2603_06380.supAbsGrid`, `Papers.arxiv_2603_06380.normalizedMaxRMSE`,
  `Papers.arxiv_2603_06380.normalizedMaxRMSE_nonneg`,
  `Papers.arxiv_2603_06380.normalizedMaxRMSE_self`,
  `Papers.arxiv_2603_06380.normalizedMaxRMSE_eq_zero_of_zero`,
  `Papers.arxiv_2603_06380.normalizedMaxRMSE_eq_zero_iff`,
  `Papers.arxiv_2603_06380.normalizedMaxRMSE_pos_iff`,
  `Papers.arxiv_2603_06380.normalizedMaxRMSE_const_mul`, `Papers.arxiv_2603_06380.l1GridError`,
  `Papers.arxiv_2603_06380.linfGridError`,
  `Papers.arxiv_2603_06380.linfGridError_eq_supAbsGrid_sub`,
  `Papers.arxiv_2603_06380.gridRange_le_two_mul_supAbsGrid`,
  `Papers.arxiv_2603_06380.l1GridError_le_rootMeanSquareError`,
  `Papers.arxiv_2603_06380.rootMeanSquareError_le_linfGridError`,
  `Papers.arxiv_2603_06380.postShockOscillation`,
  `Papers.arxiv_2603_06380.shockTransitionThresholds`,
  `Papers.arxiv_2603_06380.shockThickness`, `Papers.arxiv_2603_06380.totalVariationWindow`,
  `Papers.arxiv_2603_06380.splineSmoothingFactor`,
  `Papers.arxiv_2603_06380.splineSmoothingFactor_eq`.
* `Papers.arxiv_2603_06380.nonUniformFD1`, `Papers.arxiv_2603_06380.nonUniformFD2`,
  `Papers.arxiv_2603_06380.nonUniformFD1_uniform`,
  `Papers.arxiv_2603_06380.nonUniformFD2_uniform`,
  `Papers.arxiv_2603_06380.nonUniformFD1_quadratic`,
  `Papers.arxiv_2603_06380.nonUniformFD2_quadratic`,
  `Papers.arxiv_2603_06380.nonUniformFD1_cube`, `Papers.arxiv_2603_06380.nonUniformFD2_cube`,
  `Papers.arxiv_2603_06380.nonUniformFD2_cube_sub_deriv2`,
  `Papers.arxiv_2603_06380.nonUniformFD1_error_le`,
  `Papers.arxiv_2603_06380.nonUniformFD2_error_le`,
  `Papers.arxiv_2603_06380.nonUniformFD1_cubic_sharp_witness`,
  `Papers.arxiv_2603_06380.nonUniformFD2_cubic_sharp_witness`.
* `Papers.arxiv_2603_06380.burgersSodInit`, `Papers.arxiv_2603_06380.burgersShockWave`,
  `Papers.arxiv_2603_06380.isStrictLaxShock_burgersSodInit`,
  `Papers.arxiv_2603_06380.rankineHugoniotSpeed_burgersSodInit`,
  `Papers.arxiv_2603_06380.macCormackNonUniformStep`,
  `Papers.arxiv_2603_06380.macCormackUniformStep`,
  `Papers.arxiv_2603_06380.sum_zmod_macCormackUniformStep`,
  `Papers.arxiv_2603_06380.sum_Icc_macCormackUniformStep`,
  `Papers.arxiv_2603_06380.kbrMacCormackStep`,
  `Papers.arxiv_2603_06380.kbrMacCormackUniformStep`,
  `Papers.arxiv_2603_06380.sum_zmod_kbrMacCormackUniformStep`,
  `Papers.arxiv_2603_06380.sum_Icc_kbrMacCormackUniformStep`,
  `Papers.arxiv_2603_06380.sum_Icc_mul_kbrMacCormackStep_midpoint`,
  `Papers.arxiv_2603_06380.sum_Icc_mul_kbrMacCormackStep_midpoint_eq_of_flux_balance`,
  `Papers.arxiv_2603_06380.kbrMacCormackUniformStep_not_conserved_witness`,
  `Papers.arxiv_2603_06380.euler1DPressure`, `Papers.arxiv_2603_06380.euler1DPrimToCons`,
  `Papers.arxiv_2603_06380.euler1DConsToPrim`, `Papers.arxiv_2603_06380.euler1DFlux`,
  `Papers.arxiv_2603_06380.euler1DIsPhysical`, `Papers.arxiv_2603_06380.embed1DTo3D`,
  `Papers.arxiv_2603_06380.isClassicalEulerSolution_embed1DTo3D`,
  `Papers.arxiv_2603_06380.euler1DRoeSpeed`, `Papers.arxiv_2603_06380.euler1DRoeEnthalpy`,
  `Papers.arxiv_2603_06380.euler1DRoeSoundSpeedSq`,
  `Papers.arxiv_2603_06380.euler1DRoeSoundSpeed`,
  `Papers.arxiv_2603_06380.euler1DRoeWaveSpeeds`,
  `Papers.arxiv_2603_06380.euler1DRoeWaveStrengths`,
  `Papers.arxiv_2603_06380.euler1DRoeRightEigenvectors`,
  `Papers.arxiv_2603_06380.euler1DRoeMatrix`, `Papers.arxiv_2603_06380.euler1DRoeDissip`,
  `Papers.arxiv_2603_06380.euler1DRoeFlux`, `Papers.arxiv_2603_06380.sodShockInit`,
  `Papers.arxiv_2603_06380.isConservativeRoeMatrix_euler1DRoeMatrix`,
  `Papers.arxiv_2603_06380.euler1DRoe_sod_witness`,
  `Papers.arxiv_2603_06380.euler1DIsPhysical_sodShockInit`,
  `Papers.arxiv_2603_06380.euler1DRoeSoundSpeedSq_sodShockInit_pos`,
  `Papers.arxiv_2603_06380.euler1DRoe_sodShockInit_jump`,
  `Papers.arxiv_2603_06380.roeFlux`, `Papers.arxiv_2603_06380.roeFlux_eq_roeWaveFlux`,
  `Papers.arxiv_2603_06380.roeFlux_euler1D_eq_euler1DRoeFlux`,
  `Papers.arxiv_2603_06380.kbrRoeFlux`,
  `Papers.arxiv_2603_06380.sum_Icc_conservativeUpdate_kbrRoe`,
  `Papers.arxiv_2603_06380.sum_Icc_smul_nonUniformConservativeUpdate_kbrRoe`,
  `Papers.arxiv_2603_06380.sum_zmod_conservativeUpdate_kbrRoe`.

## Source correspondence

`iclr2026_conference.tex`:
* Section 3 (lines 104–125, Eq. (4)): `camelFunction`,
  `hasDerivAt_deriv_camelFunction_one`, `rastriginFunction`, `rastriginFunction_int`.
* Section 3 (line 150): `nonUniformFD1`, `nonUniformFD2`, `nonUniformFD1_error_le`,
  `nonUniformFD2_error_le`, `nonUniformFD2_cube`, `nonUniformFD1_cubic_sharp_witness`,
  `nonUniformFD2_cubic_sharp_witness`.
* Section 3 & Appendix A.4 (lines 184–233, Table 2; lines 625–751, Tables 3–4): `supAbsGrid`,
  `normalizedMaxRMSE`, `l1GridError`, `linfGridError`, `postShockOscillation`,
  `shockTransitionThresholds`, `shockThickness`, `totalVariationWindow`, `splineSmoothingFactor`,
  `burgersSodInit`, `burgersShockWave`, `macCormackNonUniformStep`, `macCormackUniformStep`,
  `kbrMacCormackStep`, `kbrMacCormackUniformStep`, `sum_Icc_mul_kbrMacCormackStep_midpoint`,
  `euler1DPrimToCons`, `euler1DFlux`, `euler1DRoeFlux`, `sodShockInit`,
  `euler1DRoe_sodShockInit_jump`, `roeFlux`, `kbrRoeFlux`, `euler1DRoeDissip`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_06380

open scoped RealInnerProductSpace

/-! ### 1. Camel and Rastrigin Benchmark Test Functions -/

section BenchmarkFunctions

/-- The $D$-dimensional bimodal Gaussian Camel function on `EuclideanSpace ℝ (Fin D)`. -/
noncomputable def camelFunction (D : ℕ) (k : ℝ) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  (1 / (2 * (k * Real.sqrt Real.pi) ^ D)) *
    (Real.exp (-∑ i : Fin D, (x i - 1 / 3) ^ 2 / k ^ 2) +
     Real.exp (-∑ i : Fin D, (x i - 2 / 3) ^ 2 / k ^ 2))
/-- Definitional expansion of `camelFunction`. -/
theorem camelFunction_def (D : ℕ) (k : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    camelFunction D k x = (1 / (2 * (k * Real.sqrt Real.pi) ^ D)) *
      (Real.exp (-∑ i : Fin D, (x i - 1 / 3) ^ 2 / k ^ 2) +
       Real.exp (-∑ i : Fin D, (x i - 2 / 3) ^ 2 / k ^ 2)) := rfl
/-- Strict positivity of `camelFunction D k` whenever `0 < k`. -/
theorem camelFunction_pos {D : ℕ} {k : ℝ} (hk : 0 < k) (x : EuclideanSpace ℝ (Fin D)) :
    0 < camelFunction D k x := by
  rw [camelFunction_def]
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  exact mul_pos (one_div_pos.mpr (by positivity)) (add_pos (Real.exp_pos _) (Real.exp_pos _))
/-- Strict positivity of the benchmark Camel function at `k = 0.2 = 1 / 5`. -/
theorem camelFunction_one_fifth_pos {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) :
    0 < camelFunction D (1 / 5) x := camelFunction_pos (by norm_num) x
private lemma contDiff_camelTerm {D : ℕ} (k c : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin D) ↦
      Real.exp (-∑ i : Fin D, (x i - c) ^ 2 / k ^ 2)) := by
  refine ContDiff.exp (ContDiff.neg (ContDiff.sum fun i _ ↦ ?_))
  have hc : ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin D) ↦ x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin D) i).contDiff
  exact ((hc.sub contDiff_const).pow 2).div_const (k ^ 2)
/-- Smoothness (`ContDiff ℝ n`) of `camelFunction D k` for every `k : ℝ` and order `n`. -/
theorem contDiff_camelFunction (D : ℕ) (k : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (camelFunction D k) := by
  rw [show camelFunction D k = fun x : EuclideanSpace ℝ (Fin D) ↦
      (1 / (2 * (k * Real.sqrt Real.pi) ^ D)) *
        (Real.exp (-∑ i : Fin D, (x i - 1 / 3) ^ 2 / k ^ 2) +
         Real.exp (-∑ i : Fin D, (x i - 2 / 3) ^ 2 / k ^ 2)) from funext (camelFunction_def D k)]
  exact contDiff_const.mul ((contDiff_camelTerm k (1 / 3) n).add (contDiff_camelTerm k (2 / 3) n))
private lemma integrable_exp_neg_sub_sq_div {k : ℝ} (hk : 0 < k) (c : ℝ) :
    MeasureTheory.Integrable (fun t : ℝ ↦ Real.exp (-((t - c) ^ 2 / k ^ 2))) := by
  refine ((integrable_exp_neg_mul_sq (by positivity : 0 < k⁻¹ ^ 2)).comp_sub_right c).congr
    (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only [Function.comp_apply]; congr 1; field_simp [hk.ne']
private lemma integral_exp_neg_sub_sq_div {k : ℝ} (hk : 0 < k) (c : ℝ) :
    ∫ t : ℝ, Real.exp (-((t - c) ^ 2 / k ^ 2)) = k * Real.sqrt Real.pi := by
  have hsub : ∫ t : ℝ, Real.exp (-((t - c) ^ 2 / k ^ 2)) =
      ∫ t : ℝ, Real.exp (-(k⁻¹ ^ 2) * t ^ 2) := by
    rw [← MeasureTheory.integral_sub_right_eq_self
      (fun t : ℝ ↦ Real.exp (-(k⁻¹ ^ 2) * t ^ 2)) c]
    congr 1; ext t; congr 1; field_simp [hk.ne']
  rw [hsub, integral_gaussian (k⁻¹ ^ 2),
    show Real.pi / k⁻¹ ^ 2 = k ^ 2 * Real.pi by field_simp [hk.ne'],
    Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk.le, mul_comm]
private lemma camelTerm_eq_prod {D : ℕ} (k c : ℝ) (x : Fin D → ℝ) :
    Real.exp (-∑ i : Fin D, (x i - c) ^ 2 / k ^ 2) =
      ∏ i : Fin D, Real.exp (-((x i - c) ^ 2 / k ^ 2)) := by
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
private lemma integrable_camelTerm {D : ℕ} {k : ℝ} (hk : 0 < k) (c : ℝ) :
    MeasureTheory.Integrable (fun x : EuclideanSpace ℝ (Fin D) ↦
      Real.exp (-∑ i : Fin D, (x i - c) ^ 2 / k ^ 2)) := by
  rw [← (PiLp.volume_preserving_toLp (Fin D)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin D → ℝ)).measurableEmbedding]
  refine (MeasureTheory.Integrable.fintype_prod fun _ ↦
    integrable_exp_neg_sub_sq_div hk c).congr (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only [Function.comp_apply]; exact (camelTerm_eq_prod k c y).symm
private lemma integral_camelTerm {D : ℕ} {k : ℝ} (hk : 0 < k) (c : ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin D), Real.exp (-∑ i : Fin D, (x i - c) ^ 2 / k ^ 2) =
      (k * Real.sqrt Real.pi) ^ D := by
  rw [← (PiLp.volume_preserving_toLp (Fin D)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin D → ℝ)).measurableEmbedding,
    show (fun y : Fin D → ℝ ↦
        Real.exp (-∑ i : Fin D, ((WithLp.toLp 2 y) i - c) ^ 2 / k ^ 2)) =
      fun y : Fin D → ℝ ↦ ∏ i : Fin D, Real.exp (-((y i - c) ^ 2 / k ^ 2)) from
      funext fun y ↦ camelTerm_eq_prod k c y,
    MeasureTheory.integral_fintype_prod_volume_eq_pow
      (fun t : ℝ ↦ Real.exp (-((t - c) ^ 2 / k ^ 2))),
    Fintype.card_fin, integral_exp_neg_sub_sq_div hk c]
/-- Probability normalization: `∫ x, camelFunction D k x = 1` over `EuclideanSpace ℝ (Fin D)`. -/
theorem integral_camelFunction_eq_one {D : ℕ} {k : ℝ} (hk : 0 < k) :
    ∫ x : EuclideanSpace ℝ (Fin D), camelFunction D k x = 1 := by
  rw [show camelFunction D k = fun x : EuclideanSpace ℝ (Fin D) ↦
      (1 / (2 * (k * Real.sqrt Real.pi) ^ D)) *
        (Real.exp (-∑ i : Fin D, (x i - 1 / 3) ^ 2 / k ^ 2) +
         Real.exp (-∑ i : Fin D, (x i - 2 / 3) ^ 2 / k ^ 2)) from funext (camelFunction_def D k),
    MeasureTheory.integral_const_mul,
    MeasureTheory.integral_add (integrable_camelTerm hk (1 / 3)) (integrable_camelTerm hk (2 / 3)),
    integral_camelTerm hk (1 / 3), integral_camelTerm hk (2 / 3)]
  have hne : (k * Real.sqrt Real.pi) ^ D ≠ 0 :=
    pow_ne_zero D (mul_pos hk (Real.sqrt_pos.mpr Real.pi_pos)).ne'
  field_simp [hne]; ring
/-- Unit integral normalization for the benchmark parameter `k = 0.2 = 1 / 5`. -/
theorem integral_camelFunction_one_fifth_eq_one (D : ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin D), camelFunction D (1 / 5) x = 1 :=
  integral_camelFunction_eq_one (by norm_num)
/-- Explicit gradient vector field of `camelFunction D k` in `EuclideanSpace ℝ (Fin D)`. -/
noncomputable def camelGradient (D : ℕ) (k : ℝ)
    (x : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) :=
  WithLp.toLp 2 fun i : Fin D ↦
    -(1 / (k ^ 2 * (k * Real.sqrt Real.pi) ^ D)) *
      ((x i - 1 / 3) * Real.exp (-∑ j : Fin D, (x j - 1 / 3) ^ 2 / k ^ 2) +
       (x i - 2 / 3) * Real.exp (-∑ j : Fin D, (x j - 2 / 3) ^ 2 / k ^ 2))
private lemma hasFDerivAt_camelTerm {D : ℕ} (k c : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin D) ↦ Real.exp (-∑ i : Fin D, (y i - c) ^ 2 / k ^ 2))
      ((Real.exp (-∑ i : Fin D, (x i - c) ^ 2 / k ^ 2)) •
        (-∑ i : Fin D, (2 * (x i - c) / k ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) i)) x := by
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin D)),
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin D) ↦ (y i - c) ^ 2 / k ^ 2)
        ((2 * (x i - c) / k ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) i) x := fun i _ ↦ by
    have hi := ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x i).sub_const c).pow 2 |>.mul_const (k ^ 2)⁻¹
    rw [show (fun y : EuclideanSpace ℝ (Fin D) ↦ (y i - c) ^ 2 * (k ^ 2)⁻¹) =
        fun y ↦ (y i - c) ^ 2 / k ^ 2 from funext fun _ ↦ (div_eq_mul_inv _ _).symm] at hi
    refine hi.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [smul_apply, smul_eq_mul, PiLp.proj_apply]; ring
  exact (HasFDerivAt.fun_sum hterm).neg.exp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
/-- Exact $D$-dimensional Fréchet derivative of `camelFunction D k`. -/
theorem hasFDerivAt_camelFunction {D : ℕ} (k : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    HasFDerivAt (camelFunction D k) (innerSL ℝ (camelGradient D k x)) x := by
  have hd := ((hasFDerivAt_camelTerm k (1 / 3) x).add
    (hasFDerivAt_camelTerm k (2 / 3) x)).const_mul (1 / (2 * (k * Real.sqrt Real.pi) ^ D))
  rw [show camelFunction D k = fun y : EuclideanSpace ℝ (Fin D) ↦
      (1 / (2 * (k * Real.sqrt Real.pi) ^ D)) *
        (Real.exp (-∑ i : Fin D, (y i - 1 / 3) ^ 2 / k ^ 2) +
         Real.exp (-∑ i : Fin D, (y i - 2 / 3) ^ 2 / k ^ 2)) from funext (camelFunction_def D k)]
  refine hd.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    camelGradient, smul_apply, add_apply, neg_apply, FunLike.coe_sum, Finset.sum_apply,
    smul_eq_mul, PiLp.proj_apply]
  rw [mul_add]; simp_rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
/-- Exact 1D derivative of `camelFunction 1 k` along `t ↦ WithLp.toLp 2 (fun _ ↦ t)`. -/
theorem hasDerivAt_camelFunction_one (k t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ camelFunction 1 k (WithLp.toLp 2 fun _ : Fin 1 ↦ s))
      (-(1 / (k ^ 3 * Real.sqrt Real.pi)) *
        ((t - 1 / 3) * Real.exp (-((t - 1 / 3) ^ 2 / k ^ 2)) +
         (t - 2 / 3) * Real.exp (-((t - 2 / 3) ^ 2 / k ^ 2)))) t := by
  have hclm := (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
    (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ))).hasDerivAt (x := t)
  have hfun : (⇑(ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)))) = fun s : ℝ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ s :=
    funext fun s ↦ by ext i; simp
  nth_rw 1 [hfun] at hclm
  have hline : HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ s)
      (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)) t := by simpa using hclm
  refine ((hasFDerivAt_camelFunction k _).comp_hasDerivAt t hline).congr_deriv ?_
  rw [innerSL_apply_apply, PiLp.inner_apply]
  simp only [camelGradient, PiLp.toLp_apply, RCLike.inner_apply, conj_trivial, pow_one, one_mul,
    Fin.sum_univ_one]; ring
private lemma hasDerivAt_camelCenterTerm (k c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s - c) * Real.exp (-((s - c) ^ 2 / k ^ 2)))
      ((1 - 2 * (t - c) ^ 2 / k ^ 2) * Real.exp (-((t - c) ^ 2 / k ^ 2))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ s - c) 1 t := (hasDerivAt_id' t).sub_const c
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-((s - c) ^ 2 / k ^ 2)))
      (Real.exp (-((t - c) ^ 2 / k ^ 2)) * (-(2 * (t - c) / k ^ 2))) t := by
    refine (((hlin.fun_pow 2).div_const (k ^ 2)).neg.exp).congr_deriv ?_
    simp only [Pi.neg_apply]; ring
  refine (hlin.mul hexp).congr_deriv ?_; ring
/-- Exact 1D second derivative of `camelFunction 1 k` along
`s ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ s)`. -/
theorem hasDerivAt_deriv_camelFunction_one (k t : ℝ) :
    HasDerivAt (deriv fun s : ℝ ↦ camelFunction 1 k (WithLp.toLp 2 fun _ : Fin 1 ↦ s))
      (-(1 / (k ^ 3 * Real.sqrt Real.pi)) *
        ((1 - 2 * (t - 1 / 3) ^ 2 / k ^ 2) * Real.exp (-((t - 1 / 3) ^ 2 / k ^ 2)) +
         (1 - 2 * (t - 2 / 3) ^ 2 / k ^ 2) * Real.exp (-((t - 2 / 3) ^ 2 / k ^ 2)))) t := by
  rw [show (deriv fun s : ℝ ↦ camelFunction 1 k (WithLp.toLp 2 fun _ : Fin 1 ↦ s)) =
      fun s : ℝ ↦ -(1 / (k ^ 3 * Real.sqrt Real.pi)) *
        ((s - 1 / 3) * Real.exp (-((s - 1 / 3) ^ 2 / k ^ 2)) +
         (s - 2 / 3) * Real.exp (-((s - 2 / 3) ^ 2 / k ^ 2))) from
    funext fun s ↦ (hasDerivAt_camelFunction_one k s).deriv]
  exact ((hasDerivAt_camelCenterTerm k (1 / 3) t).add
    (hasDerivAt_camelCenterTerm k (2 / 3) t)).const_mul _
/-- The $D$-dimensional separable Rastrigin function on `EuclideanSpace ℝ (Fin D)`. -/
noncomputable def rastriginFunction (D : ℕ) (A : ℝ) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∑ i : Fin D, (x i ^ 2 - A * Real.cos (2 * Real.pi * x i) + A)
/-- Definitional expansion of `rastriginFunction`. -/
theorem rastriginFunction_def (D : ℕ) (A : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    rastriginFunction D A x = ∑ i : Fin D, (x i ^ 2 - A * Real.cos (2 * Real.pi * x i) + A) := rfl
/-- Vanishing of `rastriginFunction D A` at the origin `0`. -/
@[simp, grind =] theorem rastriginFunction_zero (D : ℕ) (A : ℝ) :
    rastriginFunction D A 0 = 0 := by simp [rastriginFunction_def]
/-- Evaluation of `rastriginFunction D A` at any integer-lattice point `n : Fin D → ℤ`. -/
@[simp] theorem rastriginFunction_int (D : ℕ) (A : ℝ) (n : Fin D → ℤ) :
    rastriginFunction D A (WithLp.toLp 2 fun i : Fin D ↦ (n i : ℝ)) =
      ∑ i : Fin D, (n i : ℝ) ^ 2 := by
  rw [rastriginFunction_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only
  rw [mul_comm (2 * Real.pi) (n i : ℝ), Real.cos_int_mul_two_pi]; ring
private lemma rastriginTerm_nonneg {A : ℝ} (hA : 0 ≤ A) (t : ℝ) :
    0 ≤ t ^ 2 - A * Real.cos (2 * Real.pi * t) + A := by
  linarith [mul_le_of_le_one_right hA (Real.cos_le_one (2 * Real.pi * t)), sq_nonneg t]
/-- Nonnegativity of `rastriginFunction D A` whenever `0 ≤ A`. -/
theorem rastriginFunction_nonneg {D : ℕ} {A : ℝ} (hA : 0 ≤ A) (x : EuclideanSpace ℝ (Fin D)) :
    0 ≤ rastriginFunction D A x := Finset.sum_nonneg fun i _ ↦ rastriginTerm_nonneg hA (x i)
/-- Global minimum characterization: for `0 ≤ A`, `rastriginFunction D A x = 0 ↔ x = 0`. -/
theorem rastriginFunction_eq_zero_iff {D : ℕ} {A : ℝ} (hA : 0 ≤ A)
    (x : EuclideanSpace ℝ (Fin D)) : rastriginFunction D A x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rw [rastriginFunction_def, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    rastriginTerm_nonneg hA (x i)] at h
  ext i; have hi := h i (Finset.mem_univ i)
  have hcos : 0 ≤ A - A * Real.cos (2 * Real.pi * x i) := by
    linarith [mul_le_of_le_one_right hA (Real.cos_le_one (2 * Real.pi * x i))]
  simp [sq_eq_zero_iff.mp (by linarith [sq_nonneg (x i)] : x i ^ 2 = 0)]
/-- Nonnegativity of the benchmark Rastrigin function at `A = 10`. -/
theorem rastriginFunction_ten_nonneg {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) :
    0 ≤ rastriginFunction D 10 x := rastriginFunction_nonneg (by norm_num) x
/-- Global minimum characterization for the benchmark Rastrigin function at `A = 10`. -/
theorem rastriginFunction_ten_eq_zero_iff {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) :
    rastriginFunction D 10 x = 0 ↔ x = 0 := rastriginFunction_eq_zero_iff (by norm_num) x
/-- Smoothness (`ContDiff ℝ n`) of `rastriginFunction D A` for every `A` and order `n`. -/
theorem contDiff_rastriginFunction (D : ℕ) (A : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (rastriginFunction D A) := by
  rw [show rastriginFunction D A = fun x : EuclideanSpace ℝ (Fin D) ↦
      ∑ i : Fin D, (x i ^ 2 - A * Real.cos (2 * Real.pi * x i) + A) from
    funext (rastriginFunction_def D A)]
  refine ContDiff.sum fun i _ ↦ ?_
  have hc : ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin D) ↦ x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin D) i).contDiff
  exact ((hc.pow 2).sub (contDiff_const.mul (Real.contDiff_cos.comp
    (contDiff_const.mul hc)))).add contDiff_const
/-- Explicit gradient vector field of `rastriginFunction D A` in `EuclideanSpace ℝ (Fin D)`. -/
noncomputable def rastriginGradient (D : ℕ) (A : ℝ)
    (x : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) :=
  WithLp.toLp 2 fun i : Fin D ↦ 2 * x i + 2 * Real.pi * A * Real.sin (2 * Real.pi * x i)
/-- Exact $D$-dimensional Fréchet derivative of `rastriginFunction D A`. -/
theorem hasFDerivAt_rastriginFunction (D : ℕ) (A : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    HasFDerivAt (rastriginFunction D A) (innerSL ℝ (rastriginGradient D A x)) x := by
  rw [show rastriginFunction D A = fun y : EuclideanSpace ℝ (Fin D) ↦
      ∑ i : Fin D, (y i ^ 2 - A * Real.cos (2 * Real.pi * y i) + A) from
    funext (rastriginFunction_def D A)]
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin D)),
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin D) ↦
        y i ^ 2 - A * Real.cos (2 * Real.pi * y i) + A)
        ((2 * x i + 2 * Real.pi * A * Real.sin (2 * Real.pi * x i)) •
          EuclideanSpace.proj (𝕜 := ℝ) i) x := fun i _ ↦ by
    have hi := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x i
    have hcos := (Real.hasDerivAt_cos (2 * Real.pi * x i)).comp_hasFDerivAt x
      (hi.const_mul (2 * Real.pi))
    refine (((hi.pow 2).sub (hcos.const_mul A)).add_const A).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [smul_apply, sub_apply, smul_eq_mul, PiLp.proj_apply]; ring
  refine (HasFDerivAt.fun_sum hterm).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    rastriginGradient, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, PiLp.proj_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by ring
/-- Exact 1D first derivative of `rastriginFunction 1 A`. -/
theorem hasDerivAt_rastriginFunction_one (A t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ rastriginFunction 1 A (WithLp.toLp 2 fun _ : Fin 1 ↦ s))
      (2 * t + 2 * Real.pi * A * Real.sin (2 * Real.pi * t)) t := by
  rw [show (fun s : ℝ ↦ rastriginFunction 1 A (WithLp.toLp 2 fun _ : Fin 1 ↦ s)) =
      fun s : ℝ ↦ s ^ 2 - A * Real.cos (2 * Real.pi * s) + A from
    funext fun s ↦ by simp [rastriginFunction_def]]
  have hcos := (Real.hasDerivAt_cos (2 * Real.pi * t)).comp t
    ((hasDerivAt_id' t).const_mul (2 * Real.pi))
  refine (((hasDerivAt_pow 2 t).sub (hcos.const_mul A)).add_const A).congr_deriv ?_; ring
/-- Exact 1D second derivative of `rastriginFunction 1 A`. -/
theorem hasDerivAt_deriv_rastriginFunction_one (A t : ℝ) :
    HasDerivAt (deriv fun s : ℝ ↦ rastriginFunction 1 A (WithLp.toLp 2 fun _ : Fin 1 ↦ s))
      (2 + 4 * Real.pi ^ 2 * A * Real.cos (2 * Real.pi * t)) t := by
  rw [show (deriv fun s : ℝ ↦ rastriginFunction 1 A (WithLp.toLp 2 fun _ : Fin 1 ↦ s)) =
      fun s : ℝ ↦ 2 * s + 2 * Real.pi * A * Real.sin (2 * Real.pi * s) from
    funext fun s ↦ (hasDerivAt_rastriginFunction_one A s).deriv]
  have hsin := (Real.hasDerivAt_sin (2 * Real.pi * t)).comp t
    ((hasDerivAt_id' t).const_mul (2 * Real.pi))
  refine (((hasDerivAt_id' t).const_mul 2).add (hsin.const_mul (2 * Real.pi * A))).congr_deriv ?_
  ring

end BenchmarkFunctions

/-! ### 2. Normalized RMSE and Shock-Capturing Metrics -/

section ShockAndErrorMetrics

section SupAndNormalizedRMSE

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Maximum absolute value `max_i |u i|` of a profile `u` on a finite nonempty grid. -/
noncomputable def supAbsGrid (u : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |u i|)
/-- Definitional expansion of `supAbsGrid`. -/
theorem supAbsGrid_def (u : ι → ℝ) :
    supAbsGrid u = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |u i|) := rfl
/-- Nonnegativity of `supAbsGrid`. -/
theorem supAbsGrid_nonneg (u : ι → ℝ) : 0 ≤ supAbsGrid u := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact (abs_nonneg (u i₀)).trans (Finset.le_sup' (fun i ↦ |u i|) (Finset.mem_univ i₀))
/-- Every nodal magnitude `|u i|` is bounded above by `supAbsGrid u`. -/
theorem abs_le_supAbsGrid (u : ι → ℝ) (i : ι) : |u i| ≤ supAbsGrid u :=
  Finset.le_sup' (fun j ↦ |u j|) (Finset.mem_univ i)
/-- A grid profile has zero `supAbsGrid` if and only if it is identically zero. -/
theorem supAbsGrid_eq_zero_iff (u : ι → ℝ) : supAbsGrid u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ abs_nonpos_iff.mp (h ▸ abs_le_supAbsGrid u i), fun h ↦ ?_⟩
  subst h; exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by simp) (supAbsGrid_nonneg 0)
/-- A grid profile has strictly positive `supAbsGrid` if and only if it is nonzero. -/
theorem supAbsGrid_pos_iff (u : ι → ℝ) : 0 < supAbsGrid u ↔ u ≠ 0 := by
  rw [lt_iff_le_and_ne]
  exact ⟨fun ⟨_, h⟩ h0 ↦ h ((supAbsGrid_eq_zero_iff u).mpr h0).symm,
    fun h ↦ ⟨supAbsGrid_nonneg u, fun h0 ↦ h ((supAbsGrid_eq_zero_iff u).mp h0.symm)⟩⟩
/-- Positive homogeneity of `supAbsGrid` under scalar multiplication. -/
@[simp] theorem supAbsGrid_const_mul (a : ℝ) (u : ι → ℝ) :
    supAbsGrid (fun i ↦ a * u i) = |a| * supAbsGrid u := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ |u i|)
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le_supAbsGrid u i) (abs_nonneg a)
  · rw [supAbsGrid_def, hi₀, ← abs_mul]; exact abs_le_supAbsGrid (fun i ↦ a * u i) i₀
/-- Maximum-magnitude-normalized RMSE `rootMeanSquareError uHat u / supAbsGrid u`. -/
noncomputable def normalizedMaxRMSE (uHat u : ι → ℝ) : ℝ :=
  NumericalAnalysis.rootMeanSquareError uHat u / supAbsGrid u
/-- Definitional expansion of `normalizedMaxRMSE`. -/
theorem normalizedMaxRMSE_def (uHat u : ι → ℝ) :
    normalizedMaxRMSE uHat u = NumericalAnalysis.rootMeanSquareError uHat u / supAbsGrid u := rfl
/-- Nonnegativity of `normalizedMaxRMSE`. -/
theorem normalizedMaxRMSE_nonneg (uHat u : ι → ℝ) : 0 ≤ normalizedMaxRMSE uHat u :=
  div_nonneg (NumericalAnalysis.rootMeanSquareError_nonneg uHat u) (supAbsGrid_nonneg u)
/-- Reflexivity: `normalizedMaxRMSE` of any profile with itself vanishes. -/
@[simp, grind =] theorem normalizedMaxRMSE_self (u : ι → ℝ) : normalizedMaxRMSE u u = 0 := by
  rw [normalizedMaxRMSE_def, NumericalAnalysis.rootMeanSquareError_self, zero_div]
/-- Guarded totalized behavior: on `u = 0`, `normalizedMaxRMSE uHat 0 = 0`. -/
theorem normalizedMaxRMSE_eq_zero_of_zero (uHat : ι → ℝ) :
    normalizedMaxRMSE uHat (0 : ι → ℝ) = 0 := by
  rw [normalizedMaxRMSE_def, (supAbsGrid_eq_zero_iff 0).mpr rfl, div_zero]
/-- Definiteness on nonzero reference profiles: `normalizedMaxRMSE uHat u = 0 ↔ uHat = u`. -/
theorem normalizedMaxRMSE_eq_zero_iff {uHat u : ι → ℝ} (hu : u ≠ 0) :
    normalizedMaxRMSE uHat u = 0 ↔ uHat = u := by
  rw [normalizedMaxRMSE_def, div_eq_zero_iff]
  simp only [((supAbsGrid_pos_iff u).mpr hu).ne', or_false,
    NumericalAnalysis.rootMeanSquareError_eq_zero_iff]
/-- Strict positivity on nonzero reference profiles: `0 < normalizedMaxRMSE uHat u ↔ uHat ≠ u`. -/
theorem normalizedMaxRMSE_pos_iff {uHat u : ι → ℝ} (hu : u ≠ 0) :
    0 < normalizedMaxRMSE uHat u ↔ uHat ≠ u := by
  rw [normalizedMaxRMSE_def, div_pos_iff_of_pos_right ((supAbsGrid_pos_iff u).mpr hu),
    NumericalAnalysis.rootMeanSquareError_pos_iff]
/-- Scale invariance of `normalizedMaxRMSE` under nonzero multiplicative rescaling `a ≠ 0`. -/
theorem normalizedMaxRMSE_const_mul {a : ℝ} (ha : a ≠ 0) (uHat u : ι → ℝ) :
    normalizedMaxRMSE (fun i ↦ a * uHat i) (fun i ↦ a * u i) = normalizedMaxRMSE uHat u := by
  rw [normalizedMaxRMSE_def, NumericalAnalysis.rootMeanSquareError_const_mul,
    supAbsGrid_const_mul, mul_div_mul_left _ _ (abs_ne_zero.mpr ha), ← normalizedMaxRMSE_def]

end SupAndNormalizedRMSE

section L1AndLinfErrors

variable {ι : Type*} [Fintype ι]

/-- Discrete mean absolute error ($\ell^1$ error) `(∑ i, |uHat i - u i|) / |ι|`. -/
noncomputable def l1GridError (uHat u : ι → ℝ) : ℝ :=
  NumericalAnalysis.meanGridValue (fun i ↦ |uHat i - u i|)
/-- Definitional expansion of `l1GridError`. -/
theorem l1GridError_def (uHat u : ι → ℝ) :
    l1GridError uHat u = (∑ i, |uHat i - u i|) / (Fintype.card ι : ℝ) :=
  NumericalAnalysis.meanGridValue_def _
/-- Nonnegativity of `l1GridError`. -/
theorem l1GridError_nonneg (uHat u : ι → ℝ) : 0 ≤ l1GridError uHat u :=
  NumericalAnalysis.meanGridValue_nonneg fun _ ↦ abs_nonneg _
/-- Reflexivity of `l1GridError`. -/
@[simp, grind =] theorem l1GridError_self (u : ι → ℝ) : l1GridError u u = 0 := by
  simp [l1GridError_def]
/-- Discrete maximum absolute error ($\ell^\infty$ error) `max_i |uHat i - u i|`. -/
noncomputable def linfGridError [Nonempty ι] (uHat u : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |uHat i - u i|)
/-- Definitional expansion of `linfGridError`. -/
theorem linfGridError_def [Nonempty ι] (uHat u : ι → ℝ) :
    linfGridError uHat u = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |uHat i - u i|) := rfl
/-- Nonnegativity of `linfGridError`. -/
theorem linfGridError_nonneg [Nonempty ι] (uHat u : ι → ℝ) : 0 ≤ linfGridError uHat u :=
  supAbsGrid_nonneg (fun i ↦ uHat i - u i)
/-- Reflexivity of `linfGridError`. -/
@[simp, grind =] theorem linfGridError_self [Nonempty ι] (u : ι → ℝ) : linfGridError u u = 0 := by
  simp [linfGridError_def]
/-- Comparison `l1GridError ≤ rootMeanSquareError` by Cauchy–Schwarz on any finite grid. -/
theorem l1GridError_le_rootMeanSquareError (uHat u : ι → ℝ) :
    l1GridError uHat u ≤ NumericalAnalysis.rootMeanSquareError uHat u := by
  by_cases hne : Nonempty ι
  · have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : ι ↦ (1 : ℝ)) (fun i ↦ |uHat i - u i|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      sq_abs] at hcs
    have hsq : l1GridError uHat u ^ 2 ≤ NumericalAnalysis.rootMeanSquareError uHat u ^ 2 := by
      rw [l1GridError_def, NumericalAnalysis.rootMeanSquareError_sq, div_pow,
        div_le_div_iff₀ (sq_pos_of_pos hcard) hcard]; nlinarith
    rw [← Real.sqrt_sq (l1GridError_nonneg uHat u),
      ← Real.sqrt_sq (NumericalAnalysis.rootMeanSquareError_nonneg uHat u)]
    exact Real.sqrt_le_sqrt hsq
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    simp [l1GridError_def, NumericalAnalysis.rootMeanSquareError_def]
/-- Comparison `rootMeanSquareError ≤ linfGridError` on any finite nonempty grid. -/
theorem rootMeanSquareError_le_linfGridError [Nonempty ι] (uHat u : ι → ℝ) :
    NumericalAnalysis.rootMeanSquareError uHat u ≤ linfGridError uHat u :=
  NumericalAnalysis.rootMeanSquareError_le_sup uHat u
/-- Exact identification `linfGridError uHat u = supAbsGrid (uHat - u)` on any nonempty grid. -/
theorem linfGridError_eq_supAbsGrid_sub [Nonempty ι] (uHat u : ι → ℝ) :
    linfGridError uHat u = supAbsGrid (uHat - u) := by
  simp only [linfGridError_def, supAbsGrid_def, Pi.sub_apply]
/-- Dynamic-range bound in terms of supremum magnitude: `gridRange u ≤ 2 * supAbsGrid u`. -/
theorem gridRange_le_two_mul_supAbsGrid [Nonempty ι] (u : ι → ℝ) :
    NumericalAnalysis.gridRange u ≤ 2 * supAbsGrid u := by
  rw [NumericalAnalysis.gridRange_le_iff]; intro i j
  have hi := (abs_le.mp (abs_le_supAbsGrid u i)).2
  have hj := (abs_le.mp (abs_le_supAbsGrid u j)).1; linarith

end L1AndLinfErrors

section ShockMetrics

/-- Post-shock oscillation metric: maximum absolute deviation `max_{i ∈ S} |uHat i - u i|`
over a nonempty post-shock window `S : Finset ι` (Table 3). -/
noncomputable def postShockOscillation {ι : Type*}
    (uHat u : ι → ℝ) (S : Finset ι) (hS : S.Nonempty) : ℝ :=
  S.sup' hS (fun i ↦ |uHat i - u i|)
/-- Definitional expansion of `postShockOscillation`. -/
theorem postShockOscillation_def {ι : Type*}
    (uHat u : ι → ℝ) (S : Finset ι) (hS : S.Nonempty) :
    postShockOscillation uHat u S hS = S.sup' hS (fun i ↦ |uHat i - u i|) := rfl
/-- Nonnegativity of `postShockOscillation`. -/
theorem postShockOscillation_nonneg {ι : Type*}
    (uHat u : ι → ℝ) (S : Finset ι) (hS : S.Nonempty) :
    0 ≤ postShockOscillation uHat u S hS := by
  obtain ⟨i₀, hi₀⟩ := hS
  exact (abs_nonneg (uHat i₀ - u i₀)).trans (Finset.le_sup' (fun i ↦ |uHat i - u i|) hi₀)
/-- Reflexivity: `postShockOscillation` of any profile with itself vanishes. -/
@[simp, grind =] theorem postShockOscillation_self {ι : Type*}
    (u : ι → ℝ) (S : Finset ι) (hS : S.Nonempty) :
    postShockOscillation u u S hS = 0 := by
  rw [postShockOscillation_def]
  exact le_antisymm (Finset.sup'_le hS _ fun i _ ↦ by simp) (postShockOscillation_nonneg u u S hS)
/-- Dominance by the global $\ell^\infty$ error:
`postShockOscillation uHat u S hS ≤ linfGridError uHat u`. -/
theorem postShockOscillation_le_linfGridError {ι : Type*} [Fintype ι] [Nonempty ι]
    (uHat u : ι → ℝ) (S : Finset ι) (hS : S.Nonempty) :
    postShockOscillation uHat u S hS ≤ linfGridError uHat u := by
  rw [postShockOscillation_def, linfGridError_def]
  exact Finset.sup'_mono (fun i ↦ |uHat i - u i|) (Finset.subset_univ S) hS
/-- When the post-shock window is `Finset.univ`, `postShockOscillation` equals `linfGridError`. -/
@[simp] theorem postShockOscillation_univ {ι : Type*} [Fintype ι] [Nonempty ι]
    (uHat u : ι → ℝ) :
    postShockOscillation uHat u Finset.univ Finset.univ_nonempty = linfGridError uHat u := rfl
/-- The 10% and 90% transition threshold levels
`(uLow + 0.1 * (uHigh - uLow), uLow + 0.9 * (uHigh - uLow))` for Table 3 shock width. -/
noncomputable def shockTransitionThresholds (uLow uHigh : ℝ) : ℝ × ℝ :=
  (uLow + (1 / 10 : ℝ) * (uHigh - uLow), uLow + (9 / 10 : ℝ) * (uHigh - uLow))
/-- Definitional expansion of `shockTransitionThresholds`. -/
theorem shockTransitionThresholds_def (uLow uHigh : ℝ) :
    shockTransitionThresholds uLow uHigh =
      (uLow + (1 / 10 : ℝ) * (uHigh - uLow), uLow + (9 / 10 : ℝ) * (uHigh - uLow)) := rfl
/-- The jump between the 90% and 10% transition thresholds is `(4 / 5) * (uHigh - uLow)`. -/
theorem shockTransitionThresholds_diff (uLow uHigh : ℝ) :
    (shockTransitionThresholds uLow uHigh).2 - (shockTransitionThresholds uLow uHigh).1 =
      (4 / 5 : ℝ) * (uHigh - uLow) := by
  rw [shockTransitionThresholds_def]; ring
/-- Shock thickness `|x90 - x10|` measuring the 10%–90% transition width (Table 3). -/
noncomputable def shockThickness (x10 x90 : ℝ) : ℝ := |x90 - x10|
/-- Definitional expansion of `shockThickness`. -/
theorem shockThickness_def (x10 x90 : ℝ) : shockThickness x10 x90 = |x90 - x10| := rfl
/-- Nonnegativity of `shockThickness`. -/
theorem shockThickness_nonneg (x10 x90 : ℝ) : 0 ≤ shockThickness x10 x90 := abs_nonneg _
/-- Symmetry of `shockThickness` with respect to endpoint ordering. -/
theorem shockThickness_symm (x10 x90 : ℝ) : shockThickness x10 x90 = shockThickness x90 x10 :=
  abs_sub_comm x90 x10

end ShockMetrics

section TotalVariationAndSpline

/-- Discrete total variation of `u : Fin (N + 1) → ℝ` over the window `[i₀, i₁]`. -/
noncomputable def totalVariationWindow {N : ℕ} (u : Fin (N + 1) → ℝ) (i₀ i₁ : Fin (N + 1)) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ i₀ ≤ k.castSucc ∧ k.castSucc < i₁),
    |u k.succ - u k.castSucc|
/-- Definitional expansion of `totalVariationWindow`. -/
theorem totalVariationWindow_def {N : ℕ} (u : Fin (N + 1) → ℝ) (i₀ i₁ : Fin (N + 1)) :
    totalVariationWindow u i₀ i₁ =
      ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ i₀ ≤ k.castSucc ∧ k.castSucc < i₁),
        |u k.succ - u k.castSucc| := rfl
/-- Nonnegativity of `totalVariationWindow`. -/
theorem totalVariationWindow_nonneg {N : ℕ} (u : Fin (N + 1) → ℝ) (i₀ i₁ : Fin (N + 1)) :
    0 ≤ totalVariationWindow u i₀ i₁ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
/-- Any constant grid profile has zero total variation on every window. -/
@[simp] theorem totalVariationWindow_const {N : ℕ} (c : ℝ) (i₀ i₁ : Fin (N + 1)) :
    totalVariationWindow (fun _ ↦ c) i₀ i₁ = 0 := by simp [totalVariationWindow_def]
/-- Translation invariance of `totalVariationWindow` under adding a constant offset. -/
@[simp] theorem totalVariationWindow_add_const {N : ℕ} (u : Fin (N + 1) → ℝ) (c : ℝ)
    (i₀ i₁ : Fin (N + 1)) :
    totalVariationWindow (fun i ↦ u i + c) i₀ i₁ = totalVariationWindow u i₀ i₁ := by
  simp [totalVariationWindow_def]
/-- Subadditivity (triangle inequality) of `totalVariationWindow`. -/
theorem totalVariationWindow_add_le {N : ℕ} (u v : Fin (N + 1) → ℝ) (i₀ i₁ : Fin (N + 1)) :
    totalVariationWindow (u + v) i₀ i₁ ≤
      totalVariationWindow u i₀ i₁ + totalVariationWindow v i₀ i₁ := by
  rw [totalVariationWindow_def, totalVariationWindow_def, totalVariationWindow_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  simpa [Pi.add_apply, add_sub_add_comm] using
    abs_add_le (u k.succ - u k.castSucc) (v k.succ - v k.castSucc)
/-- Positive homogeneity of `totalVariationWindow` under scalar multiplication. -/
@[simp] theorem totalVariationWindow_const_mul {N : ℕ} (a : ℝ) (u : Fin (N + 1) → ℝ)
    (i₀ i₁ : Fin (N + 1)) :
    totalVariationWindow (fun i ↦ a * u i) i₀ i₁ = |a| * totalVariationWindow u i₀ i₁ := by
  rw [totalVariationWindow_def, totalVariationWindow_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← mul_sub, abs_mul]
/-- Additivity of `totalVariationWindow` across contiguous windows `[i₀, i₁]` and `[i₁, i₂]`. -/
theorem totalVariationWindow_split {N : ℕ} (u : Fin (N + 1) → ℝ)
    {i₀ i₁ i₂ : Fin (N + 1)} (h01 : i₀ ≤ i₁) (h12 : i₁ ≤ i₂) :
    totalVariationWindow u i₀ i₂ =
      totalVariationWindow u i₀ i₁ + totalVariationWindow u i₁ i₂ := by
  rw [totalVariationWindow_def, totalVariationWindow_def, totalVariationWindow_def]
  have hpart :
      Finset.univ.filter (fun k : Fin N ↦ i₀ ≤ k.castSucc ∧ k.castSucc < i₂) =
        Finset.univ.filter (fun k : Fin N ↦ i₀ ≤ k.castSucc ∧ k.castSucc < i₁) ∪
          Finset.univ.filter (fun k : Fin N ↦ i₁ ≤ k.castSucc ∧ k.castSucc < i₂) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]; omega
  have hdisj : Disjoint
      (Finset.univ.filter fun k : Fin N ↦ i₀ ≤ k.castSucc ∧ k.castSucc < i₁)
      (Finset.univ.filter fun k : Fin N ↦ i₁ ≤ k.castSucc ∧ k.castSucc < i₂) := by
    rw [Finset.disjoint_left]; intro k h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  rw [hpart, Finset.sum_union hdisj]
private lemma sum_Ico_nat_sub (g : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (g (k + 1) - g k) = g b - g a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih => rw [Finset.sum_Ico_succ_top hab, ih]; ring
/-- Endpoint jump bound: for `i₀ ≤ i₁`, `|u i₁ - u i₀| ≤ totalVariationWindow u i₀ i₁`. -/
theorem abs_sub_le_totalVariationWindow {N : ℕ} (u : Fin (N + 1) → ℝ)
    {i₀ i₁ : Fin (N + 1)} (h01 : i₀ ≤ i₁) :
    |u i₁ - u i₀| ≤ totalVariationWindow u i₀ i₁ := by
  let g : ℕ → ℝ := fun n ↦ if h : n ≤ N then u ⟨n, Nat.lt_succ_of_le h⟩ else 0
  have hsum : u i₁ - u i₀ = ∑ k ∈ Finset.Ico i₀.1 i₁.1, (g (k + 1) - g k) := by
    have hg0 : g i₀.1 = u i₀ := by simp [g, Nat.le_of_lt_succ i₀.2]
    have hg1 : g i₁.1 = u i₁ := by simp [g, Nat.le_of_lt_succ i₁.2]
    rw [← hg0, ← hg1, sum_Ico_nat_sub g h01]
  have htv : ∑ k ∈ Finset.Ico i₀.1 i₁.1, |g (k + 1) - g k| = totalVariationWindow u i₀ i₁ := by
    rw [totalVariationWindow_def]
    refine Finset.sum_bij
      (fun k hk ↦ (⟨k, by have := (Finset.mem_Ico.mp hk).2; omega⟩ : Fin N))
      (fun k hk ↦ by simpa [Fin.le_def, Fin.lt_def] using Finset.mem_Ico.mp hk)
      (fun _ _ _ _ h ↦ by simpa using congrArg Fin.val h) (fun k hk ↦ ?_) (fun k hk ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.lt_def,
        Fin.val_castSucc] at hk
      exact ⟨k.1, Finset.mem_Ico.mpr hk, rfl⟩
    · have hk' := Finset.mem_Ico.mp hk
      simp [g, show k ≤ N by omega, show k + 1 ≤ N by omega]
  rw [hsum, ← htv]; exact Finset.abs_sum_le_sum_abs _ _
/-- Heuristic cubic smoothing spline factor `N * (noisePercent / 100 / 3) ^ 2`. -/
noncomputable def splineSmoothingFactor (N : ℕ) (noisePercent : ℝ) : ℝ :=
  (N : ℝ) * (noisePercent / 100 / 3) ^ 2
/-- Definitional expansion of `splineSmoothingFactor`. -/
theorem splineSmoothingFactor_def (N : ℕ) (noisePercent : ℝ) :
    splineSmoothingFactor N noisePercent = (N : ℝ) * (noisePercent / 100 / 3) ^ 2 := rfl
/-- Nonnegativity of `splineSmoothingFactor`. -/
theorem splineSmoothingFactor_nonneg (N : ℕ) (noisePercent : ℝ) :
    0 ≤ splineSmoothingFactor N noisePercent := by rw [splineSmoothingFactor_def]; positivity
/-- Closed-form algebraic evaluation `splineSmoothingFactor N p = N * p ^ 2 / 90000`. -/
theorem splineSmoothingFactor_eq (N : ℕ) (noisePercent : ℝ) :
    splineSmoothingFactor N noisePercent = (N : ℝ) * noisePercent ^ 2 / 90000 := by
  rw [splineSmoothingFactor_def]; ring

end TotalVariationAndSpline

end ShockAndErrorMetrics

/-! ### 3. Non-Uniform Three-Point Finite-Difference Convergence Order -/

section NonUniformFiniteDifference

/-- Non-uniform 3-point finite-difference approximation of `f'(x₀)`. -/
public noncomputable abbrev nonUniformFD1 := NumericalAnalysis.FiniteDifference.nonUniformFD1
/-- Definitional expansion of `nonUniformFD1`. -/
theorem nonUniformFD1_def (f : ℝ → ℝ) (x₀ hMinus hPlus : ℝ) :
    nonUniformFD1 f x₀ hMinus hPlus =
      (hMinus ^ 2 * (f (x₀ + hPlus) - f x₀) - hPlus ^ 2 * (f (x₀ - hMinus) - f x₀)) /
        (hMinus * hPlus * (hMinus + hPlus)) :=
  NumericalAnalysis.FiniteDifference.nonUniformFD1_def f x₀ hMinus hPlus
/-- Non-uniform 3-point finite-difference approximation of `f''(x₀)`. -/
public noncomputable abbrev nonUniformFD2 := NumericalAnalysis.FiniteDifference.nonUniformFD2
/-- Definitional expansion of `nonUniformFD2`. -/
theorem nonUniformFD2_def (f : ℝ → ℝ) (x₀ hMinus hPlus : ℝ) :
    nonUniformFD2 f x₀ hMinus hPlus =
      2 * (hMinus * (f (x₀ + hPlus) - f x₀) + hPlus * (f (x₀ - hMinus) - f x₀)) /
        (hMinus * hPlus * (hMinus + hPlus)) :=
  NumericalAnalysis.FiniteDifference.nonUniformFD2_def f x₀ hMinus hPlus
/-- Uniform-grid reduction of `nonUniformFD1` to the centered first difference. -/
theorem nonUniformFD1_uniform (f : ℝ → ℝ) (x₀ : ℝ) {h : ℝ} (hh : h ≠ 0) :
    nonUniformFD1 f x₀ h h = (f (x₀ + h) - f (x₀ - h)) / (2 * h) :=
  NumericalAnalysis.FiniteDifference.nonUniformFD1_uniform f x₀ hh
/-- Uniform-grid reduction of `nonUniformFD2` to the centered second difference. -/
theorem nonUniformFD2_uniform (f : ℝ → ℝ) (x₀ : ℝ) {h : ℝ} (hh : h ≠ 0) :
    nonUniformFD2 f x₀ h h = (f (x₀ + h) - 2 * f x₀ + f (x₀ - h)) / h ^ 2 :=
  NumericalAnalysis.FiniteDifference.nonUniformFD2_uniform f x₀ hh
/-- Exactness of `nonUniformFD1` on all quadratic polynomials `a * x ^ 2 + b * x + c`. -/
theorem nonUniformFD1_quadratic (a b c x₀ : ℝ) {hMinus hPlus : ℝ}
    (hm : hMinus ≠ 0) (hp : hPlus ≠ 0) (hsum : hMinus + hPlus ≠ 0) :
    nonUniformFD1 (fun x ↦ a * x ^ 2 + b * x + c) x₀ hMinus hPlus = 2 * a * x₀ + b :=
  NumericalAnalysis.FiniteDifference.nonUniformFD1_quadratic a b c x₀ hm hp hsum
/-- Exactness of `nonUniformFD2` on all quadratic polynomials `a * x ^ 2 + b * x + c`. -/
theorem nonUniformFD2_quadratic (a b c x₀ : ℝ) {hMinus hPlus : ℝ}
    (hm : hMinus ≠ 0) (hp : hPlus ≠ 0) (hsum : hMinus + hPlus ≠ 0) :
    nonUniformFD2 (fun x ↦ a * x ^ 2 + b * x + c) x₀ hMinus hPlus = 2 * a :=
  NumericalAnalysis.FiniteDifference.nonUniformFD2_quadratic a b c x₀ hm hp hsum
/-- Sharp cubic witness for `nonUniformFD1`: error equals `hMinus * hPlus` on `(x - x₀) ^ 3`. -/
theorem nonUniformFD1_cube (x₀ : ℝ) {hMinus hPlus : ℝ}
    (hm : hMinus ≠ 0) (hp : hPlus ≠ 0) (hsum : hMinus + hPlus ≠ 0) :
    nonUniformFD1 (fun x ↦ (x - x₀) ^ 3) x₀ hMinus hPlus = hMinus * hPlus :=
  NumericalAnalysis.FiniteDifference.nonUniformFD1_cube x₀ hm hp hsum
/-- Exact cubic sharpness witness for `nonUniformFD2`: asymmetry error `2 * (hPlus - hMinus)`. -/
theorem nonUniformFD2_cube (x₀ : ℝ) {hMinus hPlus : ℝ}
    (hm : hMinus ≠ 0) (hp : hPlus ≠ 0) (hsum : hMinus + hPlus ≠ 0) :
    nonUniformFD2 (fun x ↦ (x - x₀) ^ 3) x₀ hMinus hPlus = 2 * (hPlus - hMinus) :=
  NumericalAnalysis.FiniteDifference.nonUniformFD2_cube x₀ hm hp hsum
/-- Exact cubic second-derivative error `2 * (hPlus - hMinus)` on `x ↦ x ^ 3` around `x₀`. -/
theorem nonUniformFD2_cube_sub_deriv2 (x₀ : ℝ) {hMinus hPlus : ℝ}
    (hm : hMinus ≠ 0) (hp : hPlus ≠ 0) (hsum : hMinus + hPlus ≠ 0) :
    nonUniformFD2 (fun x ↦ x ^ 3) x₀ hMinus hPlus -
      deriv (deriv fun x : ℝ ↦ x ^ 3) x₀ = 2 * (hPlus - hMinus) :=
  NumericalAnalysis.FiniteDifference.nonUniformFD2_cube_sub_deriv2 x₀ hm hp hsum
/-- Second-order convergence bound for `nonUniformFD1` on `C^3` functions. -/
theorem nonUniformFD1_error_le {f : ℝ → ℝ} {x₀ hMinus hPlus M : ℝ}
    (hm : 0 < hMinus) (hp : 0 < hPlus)
    (hf : ContDiffOn ℝ 3 f (Set.Icc (x₀ - hMinus) (x₀ + hPlus)))
    (hM : ∀ y ∈ Set.Icc (x₀ - hMinus) (x₀ + hPlus), |iteratedDeriv 3 f y| ≤ M) :
    |nonUniformFD1 f x₀ hMinus hPlus - deriv f x₀| ≤ (M / 6) * (hMinus * hPlus) :=
  NumericalAnalysis.FiniteDifference.nonUniformFD1_error_le hm hp hf hM
/-- First-order convergence bound for `nonUniformFD2` on `C^3` functions. -/
theorem nonUniformFD2_error_le {f : ℝ → ℝ} {x₀ hMinus hPlus M : ℝ}
    (hm : 0 < hMinus) (hp : 0 < hPlus)
    (hf : ContDiffOn ℝ 3 f (Set.Icc (x₀ - hMinus) (x₀ + hPlus)))
    (hM : ∀ y ∈ Set.Icc (x₀ - hMinus) (x₀ + hPlus), |iteratedDeriv 3 f y| ≤ M) :
    |nonUniformFD2 f x₀ hMinus hPlus - deriv (deriv f) x₀| ≤ (M / 3) * max hMinus hPlus :=
  NumericalAnalysis.FiniteDifference.nonUniformFD2_error_le hm hp hf hM
/-- Concrete sharpness and non-vacuity witness for `nonUniformFD1_error_le`. -/
theorem nonUniformFD1_cubic_sharp_witness (x₀ : ℝ) {hMinus hPlus : ℝ}
    (hm : 0 < hMinus) (hp : 0 < hPlus) :
    ContDiffOn ℝ 3 (fun x : ℝ ↦ (x - x₀) ^ 3) (Set.Icc (x₀ - hMinus) (x₀ + hPlus)) ∧
      (∀ y ∈ Set.Icc (x₀ - hMinus) (x₀ + hPlus),
        |iteratedDeriv 3 (fun x : ℝ ↦ (x - x₀) ^ 3) y| ≤ 6) ∧
      |nonUniformFD1 (fun x : ℝ ↦ (x - x₀) ^ 3) x₀ hMinus hPlus -
        deriv (fun x : ℝ ↦ (x - x₀) ^ 3) x₀| = (6 / 6) * (hMinus * hPlus) :=
  NumericalAnalysis.FiniteDifference.nonUniformFD1_cubic_sharp_witness x₀ hm hp
/-- Concrete non-vacuity and first-order asymmetry witness for `nonUniformFD2_error_le`. -/
theorem nonUniformFD2_cubic_sharp_witness (x₀ : ℝ) :
    ContDiffOn ℝ 3 (fun x : ℝ ↦ (x - x₀) ^ 3) (Set.Icc (x₀ - 1) (x₀ + 2)) ∧
      (∀ y ∈ Set.Icc (x₀ - 1) (x₀ + 2),
        |iteratedDeriv 3 (fun x : ℝ ↦ (x - x₀) ^ 3) y| ≤ 6) ∧
      |nonUniformFD2 (fun x : ℝ ↦ (x - x₀) ^ 3) x₀ 1 2 -
        deriv (deriv fun x : ℝ ↦ (x - x₀) ^ 3) x₀| = 2 :=
  NumericalAnalysis.FiniteDifference.nonUniformFD2_cubic_sharp_witness x₀

end NonUniformFiniteDifference

/-! ### 4. Hyperbolic PDEs and Conservative Numerical Schemes -/

section BurgersAndMacCormack

/-- Riemann initial condition for 1D inviscid Burgers: `1` for `x < 1 / 2` and `0` otherwise. -/
noncomputable def burgersSodInit (x : ℝ) : ℝ := if x < 1 / 2 then 1 else 0
/-- Definitional expansion of `burgersSodInit`. -/
theorem burgersSodInit_def (x : ℝ) : burgersSodInit x = if x < 1 / 2 then 1 else 0 := rfl
/-- Left state `burgersSodInit x = 1` for `x < 1 / 2`. -/
theorem burgersSodInit_left {x : ℝ} (hx : x < 1 / 2) : burgersSodInit x = 1 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h
/-- Right state `burgersSodInit x = 0` for `1 / 2 ≤ x`. -/
theorem burgersSodInit_right {x : ℝ} (hx : 1 / 2 ≤ x) : burgersSodInit x = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)
/-- The Burgers Riemann datum `(1, 0)` forms a strict Lax entropy shock. -/
theorem isStrictLaxShock_burgersSodInit :
    TauCeti.PDE.IsStrictLaxShock TauCeti.PDE.burgersFlux 1 0 := by
  rw [TauCeti.PDE.isStrictLaxShock_burgersFlux_iff]; norm_num
/-- The Rankine–Hugoniot shock speed of `TauCeti.PDE.burgersFlux` for `(1, 0)` is `1 / 2`. -/
theorem rankineHugoniotSpeed_burgersSodInit :
    TauCeti.PDE.rankineHugoniotSpeed TauCeti.PDE.burgersFlux 1 0 = 1 / 2 := by
  rw [TauCeti.PDE.rankineHugoniotSpeed_burgersFlux (by norm_num : (1 : ℝ) ≠ 0)]; norm_num
/-- Exact traveling shock solution `u(x, t) = burgersSodInit (x - (1 / 2) * t)` (Table 4). -/
noncomputable def burgersShockWave (x t : ℝ) : ℝ := burgersSodInit (x - (1 / 2 : ℝ) * t)
/-- Definitional expansion of `burgersShockWave`. -/
theorem burgersShockWave_def (x t : ℝ) :
    burgersShockWave x t = burgersSodInit (x - (1 / 2 : ℝ) * t) := rfl
/-- At `t = 0`, `burgersShockWave x 0` reduces to `burgersSodInit x`. -/
@[simp] theorem burgersShockWave_zero (x : ℝ) : burgersShockWave x 0 = burgersSodInit x := by
  simp [burgersShockWave_def]
/-- Exact Rankine–Hugoniot jump balance `f(0) - f(1) = (1 / 2) * (0 - 1)` for Burgers. -/
theorem burgersShockWave_rankineHugoniot :
    TauCeti.PDE.burgersFlux 0 - TauCeti.PDE.burgersFlux 1 = (1 / 2 : ℝ) * (0 - 1) := by
  simp only [TauCeti.PDE.burgersFlux_apply]; norm_num
/-- Left boundary condition `u(0, 0.3) = 1` at final time `t = 3 / 10` (Table 4). -/
theorem burgersShockWave_zero_three_tenths : burgersShockWave 0 (3 / 10) = 1 := by
  rw [burgersShockWave_def]; exact burgersSodInit_left (by norm_num)
/-- Right boundary condition `u(1, 0.3) = 0` at final time `t = 3 / 10` (Table 4). -/
theorem burgersShockWave_one_three_tenths : burgersShockWave 1 (3 / 10) = 0 := by
  rw [burgersShockWave_def]; exact burgersSodInit_right (by norm_num)

/-- Non-uniform MacCormack predictor stage. -/
noncomputable def macCormackNonUniformPredictor (F : ℝ → ℝ) (dt : ℝ)
    (x U : ℤ → ℝ) (i : ℤ) : ℝ :=
  U i - (dt / (x (i + 1) - x i)) * (F (U (i + 1)) - F (U i))
/-- Non-uniform MacCormack predictor-corrector step. -/
noncomputable def macCormackNonUniformStep (F : ℝ → ℝ) (dt : ℝ) (x U : ℤ → ℝ) (i : ℤ) : ℝ :=
  let UStar := macCormackNonUniformPredictor F dt x U
  (1 / 2 : ℝ) * (U i + UStar i - (dt / (x i - x (i - 1))) * (F (UStar i) - F (UStar (i - 1))))
/-- Constant-state preservation for the non-uniform MacCormack step. -/
@[simp] theorem macCormackNonUniformStep_const (F : ℝ → ℝ) (dt : ℝ) (x : ℤ → ℝ) (c : ℝ)
    (i : ℤ) : macCormackNonUniformStep F dt x (fun _ ↦ c) i = c := by
  simp [macCormackNonUniformStep, macCormackNonUniformPredictor]; ring
/-- Uniform-grid MacCormack predictor stage on `ℤ` or periodic `ZMod (N + 1)`. -/
noncomputable def macCormackUniformPredictor {ι : Type*} [AddCommGroup ι] [One ι]
    (F : ℝ → ℝ) (dt dx : ℝ) (U : ι → ℝ) (i : ι) : ℝ :=
  U i - (dt / dx) * (F (U (i + 1)) - F (U i))
/-- Uniform-grid MacCormack predictor-corrector step on `ℤ` or periodic `ZMod (N + 1)`. -/
noncomputable def macCormackUniformStep {ι : Type*} [AddCommGroup ι] [One ι]
    (F : ℝ → ℝ) (dt dx : ℝ) (U : ι → ℝ) (i : ι) : ℝ :=
  let UStar := macCormackUniformPredictor F dt dx U
  (1 / 2 : ℝ) * (U i + UStar i - (dt / dx) * (F (UStar i) - F (UStar (i - 1))))
/-- Agreement of `macCormackUniformStep` with `macCormackNonUniformStep` on `cellCenter dx`. -/
theorem macCormackUniformStep_eq_nonUniform (F : ℝ → ℝ) (dt dx : ℝ) (U : ℤ → ℝ) (i : ℤ) :
    macCormackUniformStep F dt dx U i =
      macCormackNonUniformStep F dt (NumericalAnalysis.FiniteVolume.cellCenter dx) U i := by
  simp only [macCormackUniformStep, macCormackNonUniformStep, macCormackUniformPredictor,
    macCormackNonUniformPredictor, NumericalAnalysis.FiniteVolume.cellCenter_def,
    Int.cast_add, Int.cast_sub, Int.cast_one]
  ring_nf
/-- Conservative flux-difference form of `macCormackUniformStep` via `conservativeUpdate`. -/
theorem macCormackUniformStep_eq_conservativeUpdate (F : ℝ → ℝ) (dt dx : ℝ) (U : ℤ → ℝ)
    (i : ℤ) :
    macCormackUniformStep F dt dx U i =
      NumericalAnalysis.FiniteVolume.conservativeUpdate dt dx U
        (fun k ↦ (1 / 2 : ℝ) * (F (U (k + 1)) + F (macCormackUniformPredictor F dt dx U k))) i := by
  rw [macCormackUniformStep, macCormackUniformPredictor,
    NumericalAnalysis.FiniteVolume.conservativeUpdate_def, smul_eq_mul, sub_add_cancel]
  dsimp only [macCormackUniformPredictor]; ring
/-- Constant-state preservation for `macCormackUniformStep`. -/
@[simp] theorem macCormackUniformStep_const {ι : Type*} [AddCommGroup ι] [One ι]
    (F : ℝ → ℝ) (dt dx c : ℝ) (i : ι) :
    macCormackUniformStep F dt dx (fun _ ↦ c) i = c := by
  simp [macCormackUniformStep, macCormackUniformPredictor]; ring

private lemma sum_zmod_shift_one {N : ℕ} (g : ZMod (N + 1) → ℝ) :
    ∑ i : ZMod (N + 1), g (i + 1) = ∑ i : ZMod (N + 1), g i :=
  Fintype.sum_equiv (Equiv.addRight (1 : ZMod (N + 1))) _ _ fun _ ↦ rfl

private lemma sum_zmod_sub_one {N : ℕ} (g : ZMod (N + 1) → ℝ) :
    ∑ i : ZMod (N + 1), g (i - 1) = ∑ i : ZMod (N + 1), g i :=
  Fintype.sum_equiv (Equiv.subRight (1 : ZMod (N + 1))) _ _ fun _ ↦ rfl

/-- Exact periodic discrete conservation of `macCormackUniformStep` on `ZMod (N + 1) → ℝ`. -/
theorem sum_zmod_macCormackUniformStep (N : ℕ) (F : ℝ → ℝ) (dt dx : ℝ)
    (U : ZMod (N + 1) → ℝ) :
    ∑ i : ZMod (N + 1), macCormackUniformStep F dt dx U i = ∑ i : ZMod (N + 1), U i := by
  let UStar := macCormackUniformPredictor F dt dx U
  have hstep : ∀ i : ZMod (N + 1), macCormackUniformStep F dt dx U i =
      U i - (dt / (2 * dx)) * (F (U (i + 1)) - F (U i)) -
        (dt / (2 * dx)) * (F (UStar i) - F (UStar (i - 1))) := fun i ↦ by
    rw [macCormackUniformStep, macCormackUniformPredictor]
    dsimp only [UStar, macCormackUniformPredictor]; ring
  simp_rw [hstep, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sum_zmod_shift_one (fun i ↦ F (U i)),
    sum_zmod_sub_one (fun i ↦ F (UStar i)), sub_self, sub_self, mul_zero, sub_zero, sub_zero]

/-- Exact discrete conservation law of `macCormackUniformStep` over `Finset.Icc jMin jMax`. -/
theorem sum_Icc_macCormackUniformStep (F : ℝ → ℝ) (dt dx : ℝ) (U : ℤ → ℝ)
    {jMin jMax : ℤ} (h : jMin ≤ jMax) :
    let G : ℤ → ℝ :=
      fun k ↦ (1 / 2 : ℝ) * (F (U (k + 1)) + F (macCormackUniformPredictor F dt dx U k))
    ∑ i ∈ Finset.Icc jMin jMax, macCormackUniformStep F dt dx U i =
      (∑ i ∈ Finset.Icc jMin jMax, U i) - (dt / dx) * (G jMax - G (jMin - 1)) := by
  simp_rw [macCormackUniformStep_eq_conservativeUpdate]
  exact NumericalAnalysis.FiniteVolume.sum_Icc_conservativeUpdate dt dx U _ h

/-- Exact discrete mass conservation of `macCormackUniformStep` over `Finset.Icc jMin jMax`
when outgoing and incoming effective boundary fluxes match. -/
theorem sum_Icc_macCormackUniformStep_eq_of_flux_eq (F : ℝ → ℝ) (dt dx : ℝ) (U : ℤ → ℝ)
    {jMin jMax : ℤ} (h : jMin ≤ jMax)
    (hflux : F (U (jMax + 1)) + F (macCormackUniformPredictor F dt dx U jMax) =
      F (U jMin) + F (macCormackUniformPredictor F dt dx U (jMin - 1))) :
    ∑ i ∈ Finset.Icc jMin jMax, macCormackUniformStep F dt dx U i =
      ∑ i ∈ Finset.Icc jMin jMax, U i := by
  rw [sum_Icc_macCormackUniformStep F dt dx U h]
  dsimp only; rw [sub_add_cancel, hflux, sub_self, mul_zero, sub_zero]

/-- KBR-integrated MacCormack predictor stage at half-cell interface `xHalf i = x_{i + 1/2}`. -/
noncomputable def kbrMacCormackPredictor {ι : Type*}
    (F : ℝ → ℝ) (kbrFlux : (ι → ℝ) → ι → ℝ) (dt : ℝ) (x xHalf U : ι → ℝ) (i : ι) : ℝ :=
  U i - (dt / (xHalf i - x i)) * (kbrFlux U i - F (U i))
/-- KBR-integrated MacCormack predictor-corrector step. -/
noncomputable def kbrMacCormackStep {ι : Type*} [AddCommGroup ι] [One ι]
    (F : ℝ → ℝ) (kbrFlux : (ι → ℝ) → ι → ℝ) (dt : ℝ) (x xHalf U : ι → ℝ) (i : ι) : ℝ :=
  let UStar := kbrMacCormackPredictor F kbrFlux dt x xHalf U
  (1 / 2 : ℝ) *
    (U i + UStar i - (dt / (x i - xHalf (i - 1))) * (F (UStar i) - kbrFlux UStar (i - 1)))
/-- Constant-state preservation for `kbrMacCormackStep` whenever `kbrFlux` reproduces `F c`. -/
theorem kbrMacCormackStep_const {ι : Type*} [AddCommGroup ι] [One ι]
    (F : ℝ → ℝ) (kbrFlux : (ι → ℝ) → ι → ℝ) (dt : ℝ) (x xHalf : ι → ℝ) (c : ℝ)
    (hkbr : ∀ k, kbrFlux (fun _ ↦ c) k = F c) (i : ι) :
    kbrMacCormackStep F kbrFlux dt x xHalf (fun _ ↦ c) i = c := by
  have hpred : kbrMacCormackPredictor F kbrFlux dt x xHalf (fun _ ↦ c) = fun _ ↦ c := by
    ext k; simp [kbrMacCormackPredictor, hkbr k]
  rw [kbrMacCormackStep]; simp only [hpred, hkbr, sub_self, mul_zero, sub_zero]; ring
/-- Uniform-grid KBR-MacCormack predictor stage with half-cell spacing `dx / 2`. -/
noncomputable def kbrMacCormackUniformPredictor {ι : Type*}
    (F : ℝ → ℝ) (kbrFlux : (ι → ℝ) → ι → ℝ) (dt dx : ℝ) (U : ι → ℝ) (i : ι) : ℝ :=
  U i - (dt / (dx / 2)) * (kbrFlux U i - F (U i))
/-- Uniform-grid KBR-MacCormack predictor-corrector step with half-cell spacing `dx / 2`. -/
noncomputable def kbrMacCormackUniformStep {ι : Type*} [AddCommGroup ι] [One ι]
    (F : ℝ → ℝ) (kbrFlux : (ι → ℝ) → ι → ℝ) (dt dx : ℝ) (U : ι → ℝ) (i : ι) : ℝ :=
  let UStar := kbrMacCormackUniformPredictor F kbrFlux dt dx U
  (1 / 2 : ℝ) * (U i + UStar i - (dt / (dx / 2)) * (F (UStar i) - kbrFlux UStar (i - 1)))
/-- Specialization of `kbrMacCormackStep` to `cellCenter dx` and `cellRightEdge dx` on `ℤ`. -/
theorem kbrMacCormackStep_cellCenter_cellRightEdge (F : ℝ → ℝ) (kbrFlux : (ℤ → ℝ) → ℤ → ℝ)
    (dt dx : ℝ) (U : ℤ → ℝ) (i : ℤ) :
    kbrMacCormackStep F kbrFlux dt (NumericalAnalysis.FiniteVolume.cellCenter dx)
      (NumericalAnalysis.FiniteVolume.cellRightEdge dx) U i =
      kbrMacCormackUniformStep F kbrFlux dt dx U i := by
  have hpred : kbrMacCormackPredictor F kbrFlux dt (NumericalAnalysis.FiniteVolume.cellCenter dx)
      (NumericalAnalysis.FiniteVolume.cellRightEdge dx) U =
      kbrMacCormackUniformPredictor F kbrFlux dt dx U := by
    ext k; rw [kbrMacCormackPredictor, kbrMacCormackUniformPredictor,
      NumericalAnalysis.FiniteVolume.cellRightEdge_def,
      NumericalAnalysis.FiniteVolume.cellCenter_def,
      show ((k : ℝ) + 1 / 2) * dx - (k : ℝ) * dx = dx / 2 by ring]
  rw [kbrMacCormackStep, kbrMacCormackUniformStep, hpred,
    NumericalAnalysis.FiniteVolume.cellCenter_def,
    NumericalAnalysis.FiniteVolume.cellRightEdge_def, Int.cast_sub, Int.cast_one,
    show (i : ℝ) * dx - ((i : ℝ) - 1 + 1 / 2) * dx = dx / 2 by ring]
/-- Constant-state preservation for `kbrMacCormackUniformStep`. -/
theorem kbrMacCormackUniformStep_const {ι : Type*} [AddCommGroup ι] [One ι]
    (F : ℝ → ℝ) (kbrFlux : (ι → ℝ) → ι → ℝ) (dt dx c : ℝ)
    (hkbr : ∀ k, kbrFlux (fun _ ↦ c) k = F c) (i : ι) :
    kbrMacCormackUniformStep F kbrFlux dt dx (fun _ ↦ c) i = c := by
  have hpred : kbrMacCormackUniformPredictor F kbrFlux dt dx (fun _ ↦ c) = fun _ ↦ c := by
    ext k; simp [kbrMacCormackUniformPredictor, hkbr k]
  rw [kbrMacCormackUniformStep]; simp only [hpred, hkbr, sub_self, mul_zero, sub_zero]; ring
/-- Exact periodic discrete mass-balance formula for `kbrMacCormackUniformStep`. -/
theorem sum_zmod_kbrMacCormackUniformStep (N : ℕ) (F : ℝ → ℝ)
    (kbrFlux : (ZMod (N + 1) → ℝ) → ZMod (N + 1) → ℝ) (dt dx : ℝ) (U : ZMod (N + 1) → ℝ) :
    let UStar := kbrMacCormackUniformPredictor F kbrFlux dt dx U
    ∑ i : ZMod (N + 1), kbrMacCormackUniformStep F kbrFlux dt dx U i =
      (∑ i : ZMod (N + 1), U i) - (dt / dx) *
        ∑ i : ZMod (N + 1), (kbrFlux U i - F (U i) + (F (UStar i) - kbrFlux UStar i)) := by
  let UStar := kbrMacCormackUniformPredictor F kbrFlux dt dx U
  have hhalf : (1 / 2 : ℝ) * (dt / (dx / 2)) = dt / dx := by
    by_cases hdx : dx = 0 <;> simp [hdx]; field_simp [hdx]
  have hstep : ∀ i : ZMod (N + 1), kbrMacCormackUniformStep F kbrFlux dt dx U i =
      U i - (dt / dx) * (kbrFlux U i - F (U i) + (F (UStar i) - kbrFlux UStar (i - 1))) := by
    intro i; rw [kbrMacCormackUniformStep, kbrMacCormackUniformPredictor]
    dsimp only [UStar, kbrMacCormackUniformPredictor]
    linear_combination -((kbrFlux U i - F (U i) + (F (UStar i) - kbrFlux UStar (i - 1))) * hhalf)
  simp_rw [hstep, Finset.sum_sub_distrib, ← Finset.mul_sum]; dsimp only [UStar]; congr 2
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [sum_zmod_sub_one (fun i ↦ kbrFlux (kbrMacCormackUniformPredictor F kbrFlux dt dx U) i)]
/-- Exact periodic mass conservation of `kbrMacCormackUniformStep` under zero net flux
discrepancy. -/
theorem sum_zmod_kbrMacCormackUniformStep_eq_of_flux_balance (N : ℕ) (F : ℝ → ℝ)
    (kbrFlux : (ZMod (N + 1) → ℝ) → ZMod (N + 1) → ℝ) (dt dx : ℝ) (U : ZMod (N + 1) → ℝ)
    (hbal : let UStar := kbrMacCormackUniformPredictor F kbrFlux dt dx U
      ∑ i : ZMod (N + 1), (kbrFlux U i - F (U i) + (F (UStar i) - kbrFlux UStar i)) = 0) :
    ∑ i : ZMod (N + 1), kbrMacCormackUniformStep F kbrFlux dt dx U i = ∑ i : ZMod (N + 1), U i := by
  rw [sum_zmod_kbrMacCormackUniformStep, hbal, mul_zero, sub_zero]
/-- Exact finite-domain discrete mass balance for `kbrMacCormackUniformStep`. -/
theorem sum_Icc_kbrMacCormackUniformStep (F : ℝ → ℝ) (kbrFlux : (ℤ → ℝ) → ℤ → ℝ)
    (dt dx : ℝ) (U : ℤ → ℝ) {jMin jMax : ℤ} (h : jMin ≤ jMax) :
    let UStar := kbrMacCormackUniformPredictor F kbrFlux dt dx U
    ∑ i ∈ Finset.Icc jMin jMax, kbrMacCormackUniformStep F kbrFlux dt dx U i =
      (∑ i ∈ Finset.Icc jMin jMax, U i) -
        (dt / dx) * (kbrFlux UStar jMax - kbrFlux UStar (jMin - 1)) -
        (dt / dx) * ∑ i ∈ Finset.Icc jMin jMax, (kbrFlux U i - F (U i) +
          (F (UStar i) - kbrFlux UStar i)) := by
  let UStar := kbrMacCormackUniformPredictor F kbrFlux dt dx U
  have hhalf : (1 / 2 : ℝ) * (dt / (dx / 2)) = dt / dx := by
    by_cases hdx : dx = 0 <;> simp [hdx]; field_simp [hdx]
  have hstep : ∀ i : ℤ, kbrMacCormackUniformStep F kbrFlux dt dx U i =
      U i - (dt / dx) * (kbrFlux UStar i - kbrFlux UStar (i - 1)) -
        (dt / dx) * (kbrFlux U i - F (U i) + (F (UStar i) - kbrFlux UStar i)) := by
    intro i; rw [kbrMacCormackUniformStep, kbrMacCormackUniformPredictor]
    dsimp only [UStar, kbrMacCormackUniformPredictor]
    linear_combination -((kbrFlux U i - F (U i) + (F (UStar i) - kbrFlux UStar (i - 1))) * hhalf)
  simp_rw [hstep, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [NumericalAnalysis.FiniteVolume.sum_Icc_sub_pred_int (kbrFlux UStar) h]
/-- Exact finite-domain mass conservation of `kbrMacCormackUniformStep`. -/
theorem sum_Icc_kbrMacCormackUniformStep_eq_of_flux_balance (F : ℝ → ℝ)
    (kbrFlux : (ℤ → ℝ) → ℤ → ℝ) (dt dx : ℝ) (U : ℤ → ℝ) {jMin jMax : ℤ} (h : jMin ≤ jMax)
    (hbdy : let UStar := kbrMacCormackUniformPredictor F kbrFlux dt dx U
      kbrFlux UStar jMax = kbrFlux UStar (jMin - 1))
    (hbal : let UStar := kbrMacCormackUniformPredictor F kbrFlux dt dx U
      ∑ i ∈ Finset.Icc jMin jMax, (kbrFlux U i - F (U i) + (F (UStar i) - kbrFlux UStar i)) = 0) :
    ∑ i ∈ Finset.Icc jMin jMax, kbrMacCormackUniformStep F kbrFlux dt dx U i =
      ∑ i ∈ Finset.Icc jMin jMax, U i := by
  rw [sum_Icc_kbrMacCormackUniformStep F kbrFlux dt dx U h]
  dsimp only at hbdy ⊢; rw [hbdy, hbal, sub_self, mul_zero, sub_zero, sub_zero]
/-- Exact cell-width-weighted finite-volume conservation for non-uniform `kbrMacCormackStep`. -/
theorem sum_Icc_mul_kbrMacCormackStep_midpoint (F : ℝ → ℝ) (kbrFlux : (ℤ → ℝ) → ℤ → ℝ)
    (dt : ℝ) (xHalf U : ℤ → ℝ) {jMin jMax : ℤ} (h : jMin ≤ jMax)
    (hdx : ∀ i ∈ Finset.Icc jMin jMax, xHalf i - xHalf (i - 1) ≠ 0) :
    let x : ℤ → ℝ := fun i ↦ (xHalf (i - 1) + xHalf i) / 2
    let dxCell : ℤ → ℝ := fun i ↦ xHalf i - xHalf (i - 1)
    let UStar := kbrMacCormackPredictor F kbrFlux dt x xHalf U
    ∑ i ∈ Finset.Icc jMin jMax, dxCell i * kbrMacCormackStep F kbrFlux dt x xHalf U i =
      (∑ i ∈ Finset.Icc jMin jMax, dxCell i * U i) -
        dt * (kbrFlux UStar jMax - kbrFlux UStar (jMin - 1)) -
        dt * ∑ i ∈ Finset.Icc jMin jMax,
          (kbrFlux U i - F (U i) + (F (UStar i) - kbrFlux UStar i)) := by
  intro x dxCell UStar
  have hterm : ∀ i ∈ Finset.Icc jMin jMax,
      dxCell i * kbrMacCormackStep F kbrFlux dt x xHalf U i =
        dxCell i * U i - dt * (kbrFlux UStar i - kbrFlux UStar (i - 1)) -
          dt * (kbrFlux U i - F (U i) + (F (UStar i) - kbrFlux UStar i)) := fun i hi ↦ by
    have hi0 : xHalf i - xHalf (i - 1) ≠ 0 := hdx i hi
    have hr : xHalf i - x i = (xHalf i - xHalf (i - 1)) / 2 := by dsimp only [x]; ring
    have hl : x i - xHalf (i - 1) = (xHalf i - xHalf (i - 1)) / 2 := by dsimp only [x]; ring
    rw [kbrMacCormackStep, kbrMacCormackPredictor]
    dsimp only [UStar, kbrMacCormackPredictor, dxCell]; rw [hr, hl]; field_simp [hi0]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum,
    NumericalAnalysis.FiniteVolume.sum_Icc_sub_pred_int (kbrFlux UStar) h]
/-- Exact cell-width-weighted finite-volume mass conservation on a non-uniform mesh. -/
theorem sum_Icc_mul_kbrMacCormackStep_midpoint_eq_of_flux_balance (F : ℝ → ℝ)
    (kbrFlux : (ℤ → ℝ) → ℤ → ℝ) (dt : ℝ) (xHalf U : ℤ → ℝ) {jMin jMax : ℤ} (h : jMin ≤ jMax)
    (hdx : ∀ i ∈ Finset.Icc jMin jMax, xHalf i - xHalf (i - 1) ≠ 0)
    (hbdy : let x : ℤ → ℝ := fun i ↦ (xHalf (i - 1) + xHalf i) / 2
      let UStar := kbrMacCormackPredictor F kbrFlux dt x xHalf U
      kbrFlux UStar jMax = kbrFlux UStar (jMin - 1))
    (hbal : let x : ℤ → ℝ := fun i ↦ (xHalf (i - 1) + xHalf i) / 2
      let UStar := kbrMacCormackPredictor F kbrFlux dt x xHalf U
      ∑ i ∈ Finset.Icc jMin jMax,
        (kbrFlux U i - F (U i) + (F (UStar i) - kbrFlux UStar i)) = 0) :
    let x : ℤ → ℝ := fun i ↦ (xHalf (i - 1) + xHalf i) / 2
    let dxCell : ℤ → ℝ := fun i ↦ xHalf i - xHalf (i - 1)
    ∑ i ∈ Finset.Icc jMin jMax, dxCell i * kbrMacCormackStep F kbrFlux dt x xHalf U i =
      ∑ i ∈ Finset.Icc jMin jMax, dxCell i * U i := by
  intro x dxCell
  rw [sum_Icc_mul_kbrMacCormackStep_midpoint F kbrFlux dt xHalf U h hdx]
  dsimp only [x] at hbdy hbal ⊢; rw [hbdy, hbal, sub_self, mul_zero, sub_zero, sub_zero]
/-- Non-conservation witness on `ZMod 3` for `kbrMacCormackUniformStep`. -/
theorem kbrMacCormackUniformStep_not_conserved_witness :
    let kbrFlux : (ZMod 3 → ℝ) → ZMod 3 → ℝ :=
      fun V k ↦ TauCeti.PDE.burgersFlux ((V k + V (k + 1)) / 2)
    let U : ZMod 3 → ℝ := fun i ↦ if i = 0 then 2 else 0
    (∀ c k, kbrFlux (fun _ ↦ c) k = TauCeti.PDE.burgersFlux c) ∧
      ∑ i : ZMod 3, kbrMacCormackUniformStep TauCeti.PDE.burgersFlux kbrFlux 1 1 U i ≠
        ∑ i : ZMod 3, U i := by
  intro kbrFlux U
  refine ⟨fun c k ↦ ?_, ?_⟩
  · dsimp [kbrFlux]; ring_nf
  · rw [sum_zmod_kbrMacCormackUniformStep 2 TauCeti.PDE.burgersFlux kbrFlux 1 1 U]
    have hsum3 : ∀ f : ZMod 3 → ℝ, ∑ i : ZMod 3, f i = f 0 + f 1 + f 2 := fun f ↦ by
      rw [show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide, Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc]
    rw [hsum3, hsum3]; have h20 : (2 : ZMod 3) ≠ 0 := by decide
    dsimp [kbrFlux, kbrMacCormackUniformPredictor, U]; simp only [TauCeti.PDE.burgersFlux_apply]
    have ha : (0 : ZMod 3) + 1 = 1 := rfl
    have hb : (1 : ZMod 3) + 1 = 2 := rfl
    have hc : (2 : ZMod 3) + 1 = 0 := rfl
    rw [ha, hb, hc]; simp only [h20, ↓reduceIte]; norm_num

end BurgersAndMacCormack

section Euler1DAndRoe

open NumericalAnalysis.FiniteVolume (IsConservativeRoeMatrix roeWaveFlux conservativeUpdate
  sum_Icc_conservativeUpdate sum_Icc_conservativeUpdate_eq_of_flux_eq conservativeUpdate_const
  sum_Icc_sub_pred_int)

/-- Ideal-gas pressure `p = (γ - 1) * (ρE - (ρu)^2 / (2 * ρ))` for 1D state `(ρ, ρu, ρE)`. -/
public noncomputable abbrev euler1DPressure := NumericalAnalysis.FiniteVolume.euler1DPressure
/-- Map from 1D primitive variables `(ρ, u, p)` to conservative variables `(ρ, ρu, ρE)`. -/
public noncomputable abbrev euler1DPrimToCons := NumericalAnalysis.FiniteVolume.euler1DPrimToCons
/-- Map from 1D conservative variables `(ρ, ρu, ρE)` to primitive variables `(ρ, u, p)`. -/
public noncomputable abbrev euler1DConsToPrim := NumericalAnalysis.FiniteVolume.euler1DConsToPrim
/-- 1D compressible Euler flux `(ρu, (ρu)^2 / ρ + p, (ρE + p) * (ρu) / ρ)`. -/
public noncomputable abbrev euler1DFlux := NumericalAnalysis.FiniteVolume.euler1DFlux
/-- Physical admissibility predicate for a 1D ideal-gas state: `1 < γ`, `0 < ρ`, and `0 < p`. -/
public abbrev euler1DIsPhysical := NumericalAnalysis.FiniteVolume.euler1DIsPhysical
/-- Canonical embedding of `(ρ, ρu, ρE)` into `(ρ, ρu, 0, 0, ρE)`. -/
public abbrev embed1DTo3D := NumericalAnalysis.FiniteVolume.embed1DTo3D

/-- Definitional expansion of `euler1DPressure`. -/
theorem euler1DPressure_def (γ : ℝ) (Q : Fin 3 → ℝ) :
    euler1DPressure γ Q = (γ - 1) * (Q 2 - (Q 1) ^ 2 / (2 * Q 0)) :=
  NumericalAnalysis.FiniteVolume.euler1DPressure_def γ Q
/-- Definitional expansion of `euler1DFlux`. -/
theorem euler1DFlux_def (γ : ℝ) (Q : Fin 3 → ℝ) :
    euler1DFlux γ Q = ![Q 1, Q 1 * Q 1 / Q 0 + euler1DPressure γ Q,
      (Q 2 + euler1DPressure γ Q) * Q 1 / Q 0] :=
  NumericalAnalysis.FiniteVolume.euler1DFlux_def γ Q
/-- Compatibility of `embed1DTo3D` with `euler1DPrimToCons`. -/
theorem embed1DTo3D_primToCons (γ : ℝ) (V : Fin 3 → ℝ) :
    embed1DTo3D (euler1DPrimToCons γ V) =
      TauCeti.PDE.CompressibleEuler.primToCons γ ![V 0, V 1, 0, 0, V 2] :=
  NumericalAnalysis.FiniteVolume.embed1DTo3D_primToCons γ V
/-- Exact pressure bridge between `TauCeti.PDE.CompressibleEuler.pressure` and `euler1DPressure`. -/
theorem pressure_embed1DTo3D (γ : ℝ) (Q : Fin 3 → ℝ) :
    TauCeti.PDE.CompressibleEuler.pressure γ (embed1DTo3D Q) = euler1DPressure γ Q :=
  NumericalAnalysis.FiniteVolume.pressure_embed1DTo3D γ Q
/-- Physical admissibility of `embed1DTo3D Q` in 3D is equivalent to `euler1DIsPhysical γ Q`. -/
theorem isPhysical_embed1DTo3D_iff (γ : ℝ) (Q : Fin 3 → ℝ) :
    TauCeti.PDE.CompressibleEuler.IsPhysical γ (embed1DTo3D Q) ↔ euler1DIsPhysical γ Q :=
  NumericalAnalysis.FiniteVolume.isPhysical_embed1DTo3D_iff γ Q
/-- Exact flux bridge: `eulerFlux γ (embed1DTo3D Q) 0 = embed1DTo3D (euler1DFlux γ Q)`. -/
theorem eulerFlux_zero_embed1DTo3D (γ : ℝ) (Q : Fin 3 → ℝ) :
    TauCeti.PDE.CompressibleEuler.eulerFlux γ (embed1DTo3D Q) 0 =
      embed1DTo3D (euler1DFlux γ Q) :=
  NumericalAnalysis.FiniteVolume.eulerFlux_zero_embed1DTo3D γ Q
/-- Primitive-variable form of the 1D Euler flux `(ρ u, ρ u ^ 2 + p, u * (ρE + p))`. -/
theorem euler1DFlux_primToCons {γ ρ u p : ℝ} (hγ : γ ≠ 1) (hρ : ρ ≠ 0) :
    euler1DFlux γ (euler1DPrimToCons γ ![ρ, u, p]) =
      ![ρ * u, ρ * u ^ 2 + p, u * (euler1DPrimToCons γ ![ρ, u, p] 2 + p)] :=
  NumericalAnalysis.FiniteVolume.euler1DFlux_primToCons hγ hρ
/-- Lifting smooth 1D classical Euler solutions to 3D classical Euler solutions. -/
theorem isClassicalEulerSolution_embed1DTo3D {γ : ℝ} {Q : ℝ → ℝ → (Fin 3 → ℝ)}
    (hphys : ∀ x t, euler1DIsPhysical γ (Q x t))
    (hdt : ∀ x t, DifferentiableAt ℝ (fun s ↦ Q x s) t)
    (hdx : ∀ x t, DifferentiableAt ℝ (fun s ↦ euler1DFlux γ (Q s t)) x)
    (hpde : ∀ x t, deriv (fun s ↦ Q x s) t + deriv (fun s ↦ euler1DFlux γ (Q s t)) x = 0) :
    TauCeti.PDE.CompressibleEuler.IsClassicalEulerSolution
      γ (fun (x : Fin 3 → ℝ) (t : ℝ) ↦ embed1DTo3D (Q (x 0) t)) Set.univ :=
  NumericalAnalysis.FiniteVolume.isClassicalEulerSolution_embed1DTo3D hphys hdt hdx hpde

/-- Roe square-root-averaged velocity for 1D ideal-gas Euler. -/
public noncomputable abbrev euler1DRoeSpeed := NumericalAnalysis.FiniteVolume.euler1DRoeSpeed
/-- Roe square-root-averaged total specific enthalpy for 1D ideal-gas Euler. -/
public noncomputable abbrev euler1DRoeEnthalpy := NumericalAnalysis.FiniteVolume.euler1DRoeEnthalpy
/-- Roe squared sound speed `cTilde ^ 2` for 1D ideal-gas Euler. -/
public noncomputable abbrev euler1DRoeSoundSpeedSq :=
  NumericalAnalysis.FiniteVolume.euler1DRoeSoundSpeedSq
/-- Roe acoustic speed `cTilde = √(cTilde ^ 2)` for 1D ideal-gas Euler. -/
public noncomputable abbrev euler1DRoeSoundSpeed :=
  NumericalAnalysis.FiniteVolume.euler1DRoeSoundSpeed
/-- Roe characteristic wave speeds `(uTilde - cTilde, uTilde, uTilde + cTilde)`. -/
public noncomputable abbrev euler1DRoeWaveSpeeds :=
  NumericalAnalysis.FiniteVolume.euler1DRoeWaveSpeeds
/-- Roe characteristic wave strengths decomposing `qR - qL` along right eigenvectors. -/
public noncomputable abbrev euler1DRoeWaveStrengths :=
  NumericalAnalysis.FiniteVolume.euler1DRoeWaveStrengths
/-- Right eigenvectors of the 1D Roe Jacobian matrix. -/
public noncomputable abbrev euler1DRoeRightEigenvectors :=
  NumericalAnalysis.FiniteVolume.euler1DRoeRightEigenvectors
/-- Roe `3 × 3` Jacobian matrix evaluated at `(uTilde, HTilde)`. -/
public noncomputable abbrev euler1DRoeMatrix := NumericalAnalysis.FiniteVolume.euler1DRoeMatrix
/-- 1D Roe characteristic wave-strength dissipation `(1 / 2) • ∑ k, (α_k * |λ_k|) • r_k`. -/
public noncomputable abbrev euler1DRoeDissip := NumericalAnalysis.FiniteVolume.euler1DRoeDissip
/-- Roe approximate Riemann solver numerical flux for 1D ideal-gas Euler. -/
public noncomputable abbrev euler1DRoeFlux := NumericalAnalysis.FiniteVolume.euler1DRoeFlux

/-- Exact Rankine–Hugoniot jump conservation (`IsConservativeRoeMatrix`) for `euler1DRoeMatrix`. -/
theorem isConservativeRoeMatrix_euler1DRoeMatrix {γ : ℝ} (hγ : 1 < γ) :
    IsConservativeRoeMatrix (euler1DFlux γ) (euler1DRoeMatrix γ) {Q | euler1DIsPhysical γ Q} :=
  NumericalAnalysis.FiniteVolume.isConservativeRoeMatrix_euler1DRoeMatrix hγ
/-- Sod shock-tube non-vacuity and Rankine–Hugoniot jump witness for 1D Roe. -/
theorem euler1DRoe_sod_witness :
    let γ : ℝ := 7 / 5
    let qL := euler1DPrimToCons γ ![1, 0, 1]
    let qR := euler1DPrimToCons γ ![1 / 8, 0, 1 / 10]
    euler1DIsPhysical γ qL ∧ euler1DIsPhysical γ qR ∧
      0 < euler1DRoeSoundSpeedSq γ qL qR ∧ qL ≠ qR ∧
      ∑ k : Fin 3,
          (euler1DRoeWaveStrengths γ qL qR k * euler1DRoeWaveSpeeds γ qL qR k) •
            euler1DRoeRightEigenvectors γ qL qR k =
        euler1DFlux γ qR - euler1DFlux γ qL :=
  NumericalAnalysis.FiniteVolume.euler1DRoe_sod_witness
/-- Vanishing of `euler1DRoeDissip` on identical states `qL = qR = q`. -/
theorem euler1DRoeDissip_self (γ : ℝ) (q : Fin 3 → ℝ) : euler1DRoeDissip γ q q = 0 :=
  NumericalAnalysis.FiniteVolume.euler1DRoeDissip_self γ q
/-- Consistency of the 1D Euler Roe flux on identical states. -/
theorem euler1DRoeFlux_self (γ : ℝ) (q : Fin 3 → ℝ) :
    euler1DRoeFlux γ q q = euler1DFlux γ q :=
  NumericalAnalysis.FiniteVolume.euler1DRoeFlux_self γ q

/-- Sod shock tube primitive initial condition `(ρ, u, p)`. -/
noncomputable def sodShockInit (x : ℝ) : Fin 3 → ℝ :=
  if x < 1 / 2 then ![1, 0, 1] else ![1 / 8, 0, 1 / 10]
/-- Strict positivity of initial density and pressure for `sodShockInit` at every `x ∈ ℝ`. -/
theorem sodShockInit_pos (x : ℝ) : 0 < sodShockInit x 0 ∧ 0 < sodShockInit x 2 := by
  rw [sodShockInit]; split_ifs <;> norm_num
/-- Physical admissibility of the conservative Sod shock tube initial state for any `1 < γ`. -/
theorem euler1DIsPhysical_sodShockInit {γ : ℝ} (hγ : 1 < γ) (x : ℝ) :
    euler1DIsPhysical γ (euler1DPrimToCons γ (sodShockInit x)) :=
  NumericalAnalysis.FiniteVolume.isPhysical_euler1DPrimToCons_iff.mpr
    ⟨hγ, (sodShockInit_pos x).1, (sodShockInit_pos x).2⟩
/-- 3D `TauCeti.PDE.CompressibleEuler.IsPhysical` admissibility of the Sod shock initial state. -/
theorem isPhysical_embed1DTo3D_sodShockInit {γ : ℝ} (hγ : 1 < γ) (x : ℝ) :
    TauCeti.PDE.CompressibleEuler.IsPhysical γ
      (embed1DTo3D (euler1DPrimToCons γ (sodShockInit x))) :=
  (isPhysical_embed1DTo3D_iff γ _).mpr (euler1DIsPhysical_sodShockInit hγ x)
/-- Strict positivity of Roe squared sound speed across Sod shock tube initial states. -/
theorem euler1DRoeSoundSpeedSq_sodShockInit_pos {γ : ℝ} (hγ : 1 < γ) (xL xR : ℝ) :
    0 < euler1DRoeSoundSpeedSq γ
      (euler1DPrimToCons γ (sodShockInit xL)) (euler1DPrimToCons γ (sodShockInit xR)) :=
  NumericalAnalysis.FiniteVolume.euler1DRoeSoundSpeedSq_pos
    (euler1DIsPhysical_sodShockInit hγ xL) (euler1DIsPhysical_sodShockInit hγ xR)
/-- Exact Roe Rankine–Hugoniot jump decomposition across Sod shock tube initial states. -/
theorem euler1DRoe_sodShockInit_jump {γ : ℝ} (hγ : 1 < γ) (xL xR : ℝ) :
    ∑ k : Fin 3,
        (euler1DRoeWaveStrengths γ (euler1DPrimToCons γ (sodShockInit xL))
            (euler1DPrimToCons γ (sodShockInit xR)) k *
          euler1DRoeWaveSpeeds γ (euler1DPrimToCons γ (sodShockInit xL))
            (euler1DPrimToCons γ (sodShockInit xR)) k) •
          euler1DRoeRightEigenvectors γ (euler1DPrimToCons γ (sodShockInit xL))
            (euler1DPrimToCons γ (sodShockInit xR)) k =
      euler1DFlux γ (euler1DPrimToCons γ (sodShockInit xR)) -
        euler1DFlux γ (euler1DPrimToCons γ (sodShockInit xL)) :=
  NumericalAnalysis.FiniteVolume.sum_euler1DRoeWaveStrengths_mul_speed_smul_rightEigenvector
    (sodShockInit_pos xL).1 (sodShockInit_pos xR).1 hγ.ne'
    (euler1DRoeSoundSpeedSq_sodShockInit_pos hγ xL xR)

/-- General Roe-style numerical interface flux `(1 / 2) • (f qL + f qR) - dissip qL qR`. -/
noncomputable def roeFlux {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (dissip : E → E → E) (qL qR : E) : E :=
  (1 / 2 : ℝ) • (f qL + f qR) - dissip qL qR
/-- Consistency of `roeFlux` on identical states whenever `dissip q q = 0`. -/
theorem roeFlux_self {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (dissip : E → E → E) {q : E} (hd : dissip q q = 0) :
    roeFlux f dissip q q = f q := by
  rw [roeFlux, hd, sub_zero, smul_add, ← add_smul]; norm_num
/-- Reduction of `roeFlux` with scalar viscosity to `laxFriedrichsFlux`. -/
theorem roeFlux_eq_laxFriedrichsFlux {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (L : ℝ) (qL qR : E) :
    roeFlux f (fun a b ↦ (L / 2) • (b - a)) qL qR =
      NumericalAnalysis.FiniteVolume.laxFriedrichsFlux f L qL qR := by
  rw [roeFlux, NumericalAnalysis.FiniteVolume.laxFriedrichsFlux_def]; module
/-- Equivalence between `roeFlux` with wave-strength dissipation and `roeWaveFlux`. -/
theorem roeFlux_eq_roeWaveFlux {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (s lam : E → E → Fin n → ℝ) (r : E → E → Fin n → E) (qL qR : E) :
    roeFlux f (fun a b ↦ (1 / 2 : ℝ) • ∑ k, (s a b k * |lam a b k|) • r a b k) qL qR =
      roeWaveFlux f (s qL qR) (lam qL qR) (r qL qR) qL qR := by
  rw [roeFlux, NumericalAnalysis.FiniteVolume.roeWaveFlux_def, smul_sub]
/-- Agreement of `roeFlux (euler1DFlux γ) (euler1DRoeDissip γ)` with `euler1DRoeFlux γ`. -/
theorem roeFlux_euler1D_eq_euler1DRoeFlux (γ : ℝ) (qL qR : Fin 3 → ℝ) :
    roeFlux (euler1DFlux γ) (euler1DRoeDissip γ) qL qR = euler1DRoeFlux γ qL qR :=
  (NumericalAnalysis.FiniteVolume.euler1DRoeFlux_eq_sub_dissip γ qL qR).symm
/-- KBR-Roe numerical interface flux `Fhat j - dissip (Q j) (Q (j + 1))`. -/
def kbrRoeFlux {ι E : Type*} [Add ι] [One ι] [Sub E]
    (Fhat : ι → E) (dissip : E → E → E) (Q : ι → E) (j : ι) : E :=
  Fhat j - dissip (Q j) (Q (j + 1))
/-- Reduction of `kbrRoeFlux` to `roeFlux` for central arithmetic mean flux. -/
theorem kbrRoeFlux_eq_roeFlux {ι E : Type*} [Add ι] [One ι] [AddCommGroup E] [Module ℝ E]
    (f : E → E) (dissip : E → E → E) (Q : ι → E) (j : ι) :
    kbrRoeFlux (fun k ↦ (1 / 2 : ℝ) • (f (Q k) + f (Q (k + 1)))) dissip Q j =
      roeFlux f dissip (Q j) (Q (j + 1)) := rfl

/-- Exact discrete conservation over `Finset.Icc jMin jMax` for uniform KBR-Roe updates. -/
theorem sum_Icc_conservativeUpdate_kbrRoe {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dt dx : ℝ) (Fhat : ℤ → E) (dissip : E → E → E) (Q : ℤ → E)
    {jMin jMax : ℤ} (h : jMin ≤ jMax) :
    ∑ j ∈ Finset.Icc jMin jMax, conservativeUpdate dt dx Q (kbrRoeFlux Fhat dissip Q) j =
      (∑ j ∈ Finset.Icc jMin jMax, Q j) -
        (dt / dx) • (kbrRoeFlux Fhat dissip Q jMax - kbrRoeFlux Fhat dissip Q (jMin - 1)) :=
  sum_Icc_conservativeUpdate dt dx Q (kbrRoeFlux Fhat dissip Q) h
/-- Exact discrete mass conservation over `Finset.Icc jMin jMax` when boundary fluxes match. -/
theorem sum_Icc_conservativeUpdate_kbrRoe_eq_of_flux_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dt dx : ℝ) (Fhat : ℤ → E) (dissip : E → E → E) (Q : ℤ → E)
    {jMin jMax : ℤ} (h : jMin ≤ jMax)
    (hflux : kbrRoeFlux Fhat dissip Q jMax = kbrRoeFlux Fhat dissip Q (jMin - 1)) :
    ∑ j ∈ Finset.Icc jMin jMax, conservativeUpdate dt dx Q (kbrRoeFlux Fhat dissip Q) j =
      ∑ j ∈ Finset.Icc jMin jMax, Q j :=
  sum_Icc_conservativeUpdate_eq_of_flux_eq dt dx Q (kbrRoeFlux Fhat dissip Q) h hflux
/-- Constant-state preservation for KBR-Roe finite-volume updates. -/
theorem conservativeUpdate_kbrRoe_const {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dt dx : ℝ) (f : E → E) (dissip : E → E → E) {c : E} (hd : dissip c c = 0) (j : ℤ) :
    conservativeUpdate dt dx (fun _ ↦ c) (kbrRoeFlux (fun _ ↦ f c) dissip (fun _ ↦ c)) j = c := by
  have hflux : kbrRoeFlux (ι := ℤ) (fun _ ↦ f c) dissip (fun _ ↦ c) = fun _ ↦ f c := by
    ext k; simp [kbrRoeFlux, hd]
  rw [hflux]; exact conservativeUpdate_const dt dx c (f c) j

/-- Conservative finite-volume update on a non-uniform 1D grid with cell widths `dxCell`. -/
noncomputable def nonUniformConservativeUpdate {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dt : ℝ) (dxCell : ℤ → ℝ) (Q F : ℤ → E) (j : ℤ) : E :=
  Q j - (dt / dxCell j) • (F j - F (j - 1))
/-- Exact cell-width-weighted discrete conservation over `Finset.Icc jMin jMax` on non-uniform
grids (`dxCell j ≠ 0`) for arbitrary KBR central interface fluxes `Fhat`. -/
theorem sum_Icc_smul_nonUniformConservativeUpdate_kbrRoe {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dt : ℝ) (dxCell : ℤ → ℝ) (Fhat : ℤ → E) (dissip : E → E → E) (Q : ℤ → E)
    {jMin jMax : ℤ} (h : jMin ≤ jMax) (hdx : ∀ j ∈ Finset.Icc jMin jMax, dxCell j ≠ 0) :
    ∑ j ∈ Finset.Icc jMin jMax,
        dxCell j • nonUniformConservativeUpdate dt dxCell Q (kbrRoeFlux Fhat dissip Q) j =
      (∑ j ∈ Finset.Icc jMin jMax, dxCell j • Q j) -
        dt • (kbrRoeFlux Fhat dissip Q jMax - kbrRoeFlux Fhat dissip Q (jMin - 1)) := by
  have hterm : ∀ j ∈ Finset.Icc jMin jMax,
      dxCell j • nonUniformConservativeUpdate dt dxCell Q (kbrRoeFlux Fhat dissip Q) j =
        dxCell j • Q j -
          dt • (kbrRoeFlux Fhat dissip Q j - kbrRoeFlux Fhat dissip Q (j - 1)) := fun j hj ↦ by
    rw [nonUniformConservativeUpdate, smul_sub, smul_smul, mul_div_cancel₀ dt (hdx j hj)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.smul_sum,
    sum_Icc_sub_pred_int (kbrRoeFlux Fhat dissip Q) h]
/-- Exact periodic discrete conservation on `ZMod (N + 1) → E` for uniform KBR-Roe updates. -/
theorem sum_zmod_conservativeUpdate_kbrRoe {E : Type*} [AddCommGroup E] [Module ℝ E]
    (N : ℕ) (dt dx : ℝ) (Fhat : ZMod (N + 1) → E) (dissip : E → E → E) (Q : ZMod (N + 1) → E) :
    ∑ j : ZMod (N + 1),
        (Q j - (dt / dx) • (kbrRoeFlux Fhat dissip Q j - kbrRoeFlux Fhat dissip Q (j - 1))) =
      ∑ j : ZMod (N + 1), Q j := by
  have hshift : ∑ j : ZMod (N + 1), kbrRoeFlux Fhat dissip Q (j - 1) =
      ∑ j : ZMod (N + 1), kbrRoeFlux Fhat dissip Q j :=
    Fintype.sum_equiv (Equiv.subRight (1 : ZMod (N + 1))) _ _ fun _ ↦ rfl
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_sub_distrib, hshift, sub_self,
    smul_zero, sub_zero]

end Euler1DAndRoe

end Papers.arxiv_2603_06380
