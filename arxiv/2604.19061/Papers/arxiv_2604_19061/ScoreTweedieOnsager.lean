module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tadashi Wadayama, Takumi Takahashi,
   "Three-Module SC-VAMP for LDPC-Coded Nonlinear Channels", arXiv:2604.19061 (v1),
   https://arxiv.org/abs/2604.19061v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.StamInequality
public import PaperLib.Statistics.Bayesian.TweedieFreeEnergy
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Score Functions, Multivariate Tweedie's Formula, Onsager Correction, and Tilted Distributions

This module formalizes the score-function calculus, multivariate Tweedie posterior-mean and
posterior-variance identities, Brown's Fisher-information identity, universal
expectation-propagation extrinsic message updates with Onsager clipping, and generic kernel-based
tilted-distribution identities for three-module score-based vector approximate message passing
(SC-VAMP) in Tadashi Wadayama and Takumi Takahashi, *Three-Module SC-VAMP for LDPC-Coded Nonlinear
Channels* (`arXiv:2604.19061v1`).

## Main declarations

- `gaussianKernel`, `smoothedDensity`, `smoothedDensity_pos`, `scoreFun`,
  `hasDerivAt_smoothedDensity_update`, `hasFDerivAt_smoothedDensity`, `scalarFisherInfo`:
  isotropic Gaussian kernel, positive smoothed density, Fréchet differentiability, score,
  and scalar Fisher information (under `Papers.arxiv_2604_19061`).
- `tweediePostMean`, `tweediePostVar`, `tweediePostMean_eq_add_smul_score`, `scoreFun_eq_sub_div`,
  `tweediePostVar_nonneg`, `avg_deriv_tweediePostMean_eq_div`, `brown_onsager_fisher_identity_1d`,
  `expected_tweediePostVar_div_eq_sub_fisher`: Tweedie formula, divergence-variance identity,
  1D Brown–MMSE bridge, and $\mathbb{E}[v_{\mathrm{post}}]/v = 1 - (v / n) J_{U,v}$.
- `extrinsicMean`, `extrinsicVar`, `onsagerCoeff`, `clipOnsager`, `extrinsicVar_pos`,
  `inv_extrinsicVar_add_inv`, `extrinsicMean_div_add_div`, `gaussian_product_exponent_identity`,
  `clipOnsager_mem_Icc`, `clipOnsager_pos`, `clipOnsager_lt_one`, `one_sub_clipOnsager_pos`,
  `clipOnsager_eq_self`: extrinsic updates, EP quadratic completion, and Onsager clipping.
- `tiltedPartitionZC`, `tiltedPostMeanCX`, `tiltedPostMeanCW`, `tiltedPostMeanCX_eq_tweedie`,
  `tiltedPostMeanCW_eq_tweedie`, `tiltedPartitionZA`, `tiltedPostMeanAW`,
  `tiltedPostMeanAW_eq_tweedie`, `tiltedPostMeanAW_eq_tweedie_of_bdd`: tilted partition functions
  and posterior-mean Tweedie identities for Modules C and A.

## Source correspondence

From `main.tex` (`arXiv:2604.19061v1`):
- Section II-A: score function $s_U$, scalar Fisher information $J_U$.
- Section II-C (`\label{sec:review}`, Eqs. (3)--(5)): Tweedie formula, extrinsic output,
  and Onsager variance-Fisher identity $\alpha = v_{\mathrm{post}} / v_{\mathrm{in}} =
  1 - (v_{\mathrm{in}} / N) J$.
- Section III-A (`\label{sec:generic_modules}`, Eqs. (6)--(15)): tilted distributions
  $\tilde{p}^C(\bm{x}, \bm{w})$, $\tilde{p}^A(\bm{w})$ and Tweedie identities.
- Section III-B3: Onsager coefficient clipping to $[\epsilon, 1 - \epsilon]$.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Real Topology

namespace Papers.arxiv_2604_19061

/-! ### 1. Multivariate Gaussian-Smoothed Density, Score, and Scalar Fisher Information -/

section MultivariateGaussianSmoothing

/-- Isotropic multivariate Gaussian kernel on `Fin n → ℝ` with mean vector `u` and scalar
variance `v`: `∏ i : Fin n, gaussianPDFReal (u i) v.toNNReal (r i)`. -/
noncomputable def gaussianKernel {n : ℕ} (r u : Fin n → ℝ) (v : ℝ) : ℝ :=
  ∏ i : Fin n, ProbabilityTheory.gaussianPDFReal (u i) v.toNNReal (r i)

/-- Unfolding equation for `gaussianKernel`. -/
@[grind =] lemma gaussianKernel_def {n : ℕ} (r u : Fin n → ℝ) (v : ℝ) :
    gaussianKernel r u v =
      ∏ i : Fin n, ProbabilityTheory.gaussianPDFReal (u i) v.toNNReal (r i) := rfl

/-- In dimension zero, `gaussianKernel` equals `1`. -/
@[simp, grind =] lemma gaussianKernel_zero_dim (r u : Fin 0 → ℝ) (v : ℝ) :
    gaussianKernel r u v = 1 := by simp [gaussianKernel_def]

/-- Nonnegativity of `gaussianKernel`. -/
lemma gaussianKernel_nonneg {n : ℕ} (r u : Fin n → ℝ) (v : ℝ) : 0 ≤ gaussianKernel r u v :=
  Finset.prod_nonneg fun i _ ↦ ProbabilityTheory.gaussianPDFReal_nonneg (u i) v.toNNReal (r i)

/-- Strict positivity of `gaussianKernel` for positive variance `0 < v`. -/
lemma gaussianKernel_pos {n : ℕ} (r u : Fin n → ℝ) {v : ℝ} (hv : 0 < v) :
    0 < gaussianKernel r u v := Finset.prod_pos fun i _ ↦
  ProbabilityTheory.gaussianPDFReal_pos (u i) v.toNNReal (r i) (Real.toNNReal_pos.mpr hv).ne'

private lemma gaussianPDFReal_symm {v : ℝ} (hv : 0 < v) (x y : ℝ) :
    ProbabilityTheory.gaussianPDFReal x v.toNNReal y =
      ProbabilityTheory.gaussianPDFReal y v.toNNReal x := by
  rw [ProbabilityTheory.gaussianPDFReal_toNNReal_of_pos hv x y,
    ProbabilityTheory.gaussianPDFReal_toNNReal_of_pos hv y x, sub_sq_comm]

private lemma gaussianPDFReal_le_inv_sqrt_self {v : ℝ} (hv : 0 < v) (x y : ℝ) :
    ProbabilityTheory.gaussianPDFReal x v.toNNReal y ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ :=
  (ProbabilityTheory.gaussianPDFReal_toNNReal_of_pos hv x y).symm ▸ mul_le_of_le_one_right
    (by positivity) (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
      (sq_nonneg _)) (by positivity)))

private lemma prod_nonneg_le {ι : Type*} (s : Finset ι) {f g : ι → ℝ} (hf0 : ∀ i ∈ s, 0 ≤ f i)
    (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
      rw [Finset.prod_cons, Finset.prod_cons]
      exact mul_le_mul (hfg i (Finset.mem_cons_self i s)) (ih (fun j hj ↦ hf0 j
        (Finset.mem_cons_of_mem hj)) (fun j hj ↦ hfg j (Finset.mem_cons_of_mem hj)))
        (Finset.prod_nonneg fun j hj ↦ hf0 j (Finset.mem_cons_of_mem hj))
        ((hf0 i (Finset.mem_cons_self i s)).trans (hfg i (Finset.mem_cons_self i s)))

private lemma erase_prod_gaussianPDFReal_nonneg {n : ℕ} (r u : Fin n → ℝ) (v : ℝ) (i : Fin n) :
    0 ≤ ∏ j ∈ Finset.univ.erase i, ProbabilityTheory.gaussianPDFReal (u j) v.toNNReal (r j) :=
  Finset.prod_nonneg fun _ _ ↦ ProbabilityTheory.gaussianPDFReal_nonneg _ _ _

private lemma erase_prod_gaussianPDFReal_le_const {n : ℕ} (r u : Fin n → ℝ) {v : ℝ}
    (hv : 0 < v) (i : Fin n) : ∏ j ∈ Finset.univ.erase i,
      ProbabilityTheory.gaussianPDFReal (u j) v.toNNReal (r j) ≤
      (Real.sqrt (2 * Real.pi * v))⁻¹ ^ (n - 1) :=
  (prod_nonneg_le _ (fun _ _ ↦ ProbabilityTheory.gaussianPDFReal_nonneg _ _ _) fun j _ ↦
    gaussianPDFReal_le_inv_sqrt_self hv (u j) (r j)).trans_eq (by simp)

/-- Uniform upper bound on `gaussianKernel` for `0 < v`. -/
lemma gaussianKernel_le {n : ℕ} (r u : Fin n → ℝ) {v : ℝ} (hv : 0 < v) :
    gaussianKernel r u v ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ ^ n :=
  (prod_nonneg_le _ (fun _ _ ↦ ProbabilityTheory.gaussianPDFReal_nonneg _ _ _) fun i _ ↦
    gaussianPDFReal_le_inv_sqrt_self hv (u i) (r i)).trans_eq (by simp)

/-- Continuity of `u ↦ gaussianKernel r u v` for `0 < v`. -/
lemma continuous_gaussianKernel_right {n : ℕ} (r : Fin n → ℝ) {v : ℝ} (hv : 0 < v) :
    Continuous (fun u : Fin n → ℝ ↦ gaussianKernel r u v) := by
  simp_rw [gaussianKernel_def, ProbabilityTheory.gaussianPDFReal_toNNReal_of_pos hv]; fun_prop

/-- Continuity of `r ↦ gaussianKernel r u v` for `0 < v`. -/
lemma continuous_gaussianKernel_left {n : ℕ} (u : Fin n → ℝ) {v : ℝ} (hv : 0 < v) :
    Continuous (fun r : Fin n → ℝ ↦ gaussianKernel r u v) := by
  simp_rw [gaussianKernel_def, ProbabilityTheory.gaussianPDFReal_toNNReal_of_pos hv]; fun_prop

/-- Integrability of `u ↦ gaussianKernel r u v` against any finite measure for `0 < v`. -/
lemma integrable_gaussianKernel {n : ℕ} (P_U : Measure (Fin n → ℝ)) [IsFiniteMeasure P_U]
    {v : ℝ} (hv : 0 < v) (r : Fin n → ℝ) :
    Integrable (fun u : Fin n → ℝ ↦ gaussianKernel r u v) P_U :=
  (integrable_const ((Real.sqrt (2 * Real.pi * v))⁻¹ ^ n)).mono'
    (continuous_gaussianKernel_right r hv).measurable.aestronglyMeasurable (ae_of_all P_U fun u ↦
      (Real.norm_of_nonneg (gaussianKernel_nonneg r u v)).trans_le (gaussianKernel_le r u hv))

/-- Gaussian-smoothed density of `P_U` on `Fin n → ℝ` at variance `v`. -/
noncomputable def smoothedDensity {n : ℕ} (P_U : Measure (Fin n → ℝ)) (v : ℝ) (r : Fin n → ℝ) :
    ℝ := ∫ u : Fin n → ℝ, gaussianKernel r u v ∂P_U

/-- Unfolding equation for `smoothedDensity`. -/
@[grind =] lemma smoothedDensity_def {n : ℕ} (P_U : Measure (Fin n → ℝ)) (v : ℝ) (r : Fin n → ℝ) :
    smoothedDensity P_U v r = ∫ u : Fin n → ℝ, gaussianKernel r u v ∂P_U := rfl

/-- The Gaussian-smoothed density vanishes under the zero measure. -/
@[simp, grind =] lemma smoothedDensity_zero_measure {n : ℕ} (v : ℝ) (r : Fin n → ℝ) :
    smoothedDensity (0 : Measure (Fin n → ℝ)) v r = 0 := by simp [smoothedDensity_def]

/-- Nonnegativity of `smoothedDensity`. -/
lemma smoothedDensity_nonneg {n : ℕ} (P_U : Measure (Fin n → ℝ)) (v : ℝ) (r : Fin n → ℝ) :
    0 ≤ smoothedDensity P_U v r := integral_nonneg fun u ↦ gaussianKernel_nonneg r u v

/-- Strict positivity of `smoothedDensity` for any probability measure `P_U` and `0 < v`. -/
theorem smoothedDensity_pos {n : ℕ} (P_U : Measure (Fin n → ℝ)) [IsProbabilityMeasure P_U]
    {v : ℝ} (hv : 0 < v) (r : Fin n → ℝ) : 0 < smoothedDensity P_U v r := by
  rw [smoothedDensity_def, integral_pos_iff_support_of_nonneg (fun u ↦ gaussianKernel_nonneg r u v)
    (integrable_gaussianKernel P_U hv r), show Function.support (fun u ↦ gaussianKernel r u v) =
      Set.univ from Set.eq_univ_iff_forall.mpr fun u ↦ (gaussianKernel_pos r u hv).ne',
    measure_univ]; exact zero_lt_one

private lemma inv_sqrt_two_pi_mul_eq {v : ℝ} (hv : 0 < v) :
    (Real.sqrt (2 * Real.pi * v))⁻¹ = Real.sqrt 2 * (Real.sqrt (2 * Real.pi * (2 * v)))⁻¹ := by
  have h2π : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr Real.two_pi_pos
  have hv' : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  rw [show 2 * Real.pi * (2 * v) = 2 * (2 * Real.pi * v) by ring, Real.sqrt_mul zero_le_two,
    Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi), mul_inv, mul_inv]
  field_simp [h2π.ne', hv'.ne', h2.ne']

private lemma gaussianPDFReal_le_sqrt_two_mul_double {v : ℝ} (hv : 0 < v) (x y : ℝ) :
    ProbabilityTheory.gaussianPDFReal x v.toNNReal y ≤
      Real.sqrt 2 * ProbabilityTheory.gaussianPDFReal x (2 * v).toNNReal y := by
  rw [ProbabilityTheory.gaussianPDFReal_toNNReal_of_pos hv x y,
    ProbabilityTheory.gaussianPDFReal_toNNReal_of_pos (by positivity : 0 < 2 * v) x y,
    inv_sqrt_two_pi_mul_eq hv, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (by positivity)) (Real.sqrt_nonneg 2)
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)

private lemma u_sq_exp_neg_sq_le_one (u : ℝ) : u ^ 2 * Real.exp (-u ^ 2) ≤ 1 :=
  (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (u ^ 2)] : u ^ 2 ≤ Real.exp (u ^ 2))
    (Real.exp_pos (-u ^ 2)).le).trans_eq (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])

private lemma u_exp_neg_sq_le_two (u : ℝ) : u * Real.exp (-u ^ 2) ≤ 2 := by
  nlinarith [sq_nonneg (u - 1), u_sq_exp_neg_sq_le_one u, Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (sq_nonneg u)), mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (u - 1)] : u ≤ u ^ 2 + 1)
    (Real.exp_pos (-u ^ 2)).le]

private lemma exp_neg_div_three_le_double {v : ℝ} (hv : 0 < v) (x r₀ t : ℝ)
    (ht : t ∈ Set.Icc (r₀ - 1) (r₀ + 1)) :
    Real.exp (-(t - x) ^ 2 / (3 * v)) ≤ Real.exp (1 / v) * Real.exp (-(r₀ - x) ^ 2 / (4 * v)) := by
  rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
  have htr : (t - r₀) ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  have hsq : 0 ≤ (x - 4 * t + 3 * r₀) ^ 2 := sq_nonneg _
  rw [show (1 : ℝ) / v + -(r₀ - x) ^ 2 / (4 * v) = (4 - (r₀ - x) ^ 2) / (4 * v) by
    field_simp [hv.ne']; ring, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left htr hv.le]

private lemma abs_sub_div_mul_exp_neg_div_six_le {v : ℝ} (hv : 0 < v) (x t : ℝ) :
    |(x - t) / v| * Real.exp (-(t - x) ^ 2 / (6 * v)) ≤ 2 * Real.sqrt 6 / Real.sqrt v := by
  have h6v : 0 < 6 * v := by positivity
  set u := |x - t| / Real.sqrt (6 * v)
  have hu_sq : -u ^ 2 = -(t - x) ^ 2 / (6 * v) := by
    dsimp [u]; rw [div_pow, sq_abs, Real.sq_sqrt h6v.le]; ring
  rw [show |(x - t) / v| * Real.exp (-(t - x) ^ 2 / (6 * v)) = (Real.sqrt 6 / Real.sqrt v) *
      (u * Real.exp (-u ^ 2)) by
    dsimp [u]; rw [hu_sq, abs_div, abs_of_pos hv, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 6)]
    have hvv : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv.le
    field_simp [hv.ne', (Real.sqrt_pos.mpr hv).ne']; rw [hvv]]
  exact (mul_le_mul_of_nonneg_left (u_exp_neg_sq_le_two u) (by positivity)).trans_eq (by ring)

private lemma mul_gaussianPDFReal_le_double {v : ℝ} (hv : 0 < v) (x r₀ t a C : ℝ)
    (ht : t ∈ Set.Icc (r₀ - 1) (r₀ + 1)) (ha : |a| * Real.exp (-(t - x) ^ 2 / (6 * v)) ≤ C) :
    |a * ProbabilityTheory.gaussianPDFReal x v.toNNReal t| ≤ (C * Real.sqrt 2 * Real.exp (1 / v)) *
      ProbabilityTheory.gaussianPDFReal x (2 * v).toNNReal r₀ := by
  have hC : 0 ≤ C := (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans ha
  have h2 := exp_neg_div_three_le_double hv x r₀ t ht
  rw [abs_mul, abs_of_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _),
    ProbabilityTheory.gaussianPDFReal_toNNReal_of_pos hv x t,
    ProbabilityTheory.gaussianPDFReal_toNNReal_of_pos (by positivity : 0 < 2 * v) x r₀,
    inv_sqrt_two_pi_mul_eq hv, show -(t - x) ^ 2 / (2 * v) = -(t - x) ^ 2 / (6 * v) +
      -(t - x) ^ 2 / (3 * v) by ring, Real.exp_add, show (2 : ℝ) * (2 * v) = 4 * v by ring]
  have h1 : |a| * Real.exp (-(t - x) ^ 2 / (6 * v)) * Real.exp (-(t - x) ^ 2 / (3 * v)) ≤
      C * (Real.exp (1 / v) * Real.exp (-(r₀ - x) ^ 2 / (4 * v))) := by gcongr
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ Real.sqrt 2 *
    (Real.sqrt (2 * Real.pi * (2 * v)))⁻¹ by positivity)
  convert h3 using 1 <;> ring

private lemma abs_mul_sub_div_mul_gaussianPDFReal_le_double {v : ℝ} (hv : 0 < v) (x r₀ t : ℝ)
    (ht : t ∈ Set.Icc (r₀ - 1) (r₀ + 1)) :
    |x * ((x - t) / v) * ProbabilityTheory.gaussianPDFReal x v.toNNReal t| ≤
      ((6 + (|r₀| + 1) * (2 * Real.sqrt 6 / Real.sqrt v)) * Real.sqrt 2 * Real.exp (1 / v)) *
        ProbabilityTheory.gaussianPDFReal x (2 * v).toNNReal r₀ := by
  have h6v : 0 < 6 * v := by positivity
  set u := |x - t| / Real.sqrt (6 * v)
  have hu_sq : -u ^ 2 = -(t - x) ^ 2 / (6 * v) := by
    dsimp [u]; rw [div_pow, sq_abs, Real.sq_sqrt h6v.le]; ring
  have h_sq_part : ((x - t) ^ 2 / v) * Real.exp (-(t - x) ^ 2 / (6 * v)) ≤ 6 := by
    rw [show ((x - t) ^ 2 / v) * Real.exp (-(t - x) ^ 2 / (6 * v)) = 6 * (u ^ 2 * Real.exp (-u ^ 2))
      by dsimp [u]; rw [hu_sq, div_pow, sq_abs, Real.sq_sqrt h6v.le]; field_simp [hv.ne']]
    exact (mul_le_mul_of_nonneg_left (u_sq_exp_neg_sq_le_one u) (by positivity)).trans_eq (by ring)
  have ht_abs : |t| ≤ |r₀| + 1 := by
    have habs : |t - r₀| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
    linarith [abs_add_le (t - r₀) r₀, show |(t - r₀) + r₀| = |t| by ring_nf]
  have hx_bound : |x * ((x - t) / v)| ≤ (x - t) ^ 2 / v + (|r₀| + 1) * |(x - t) / v| := by
    rw [abs_mul]
    have hx_le : |x| ≤ |x - t| + (|r₀| + 1) := by
      linarith [abs_add_le (x - t) t, show |(x - t) + t| = |x| by ring_nf]
    exact (mul_le_mul_of_nonneg_right hx_le (abs_nonneg _)).trans_eq
      (by rw [add_mul, abs_div, abs_of_pos hv, ← mul_div_assoc, ← sq, sq_abs])
  refine mul_gaussianPDFReal_le_double hv x r₀ t (x * ((x - t) / v)) _ ht ?_
  have h_lin := abs_sub_div_mul_exp_neg_div_six_le hv x t
  have h_mul : |x * ((x - t) / v)| * Real.exp (-(t - x) ^ 2 / (6 * v)) ≤
      ((x - t) ^ 2 / v + (|r₀| + 1) * |(x - t) / v|) * Real.exp (-(t - x) ^ 2 / (6 * v)) :=
    mul_le_mul_of_nonneg_right hx_bound (Real.exp_pos _).le
  rw [add_mul, mul_assoc (|r₀| + 1)] at h_mul
  exact h_mul.trans (add_le_add h_sq_part (mul_le_mul_of_nonneg_left h_lin (by positivity)))

private lemma gaussianKernel_le_pow_double {n : ℕ} (r u : Fin n → ℝ) {v : ℝ} (hv : 0 < v) :
    gaussianKernel r u v ≤ Real.sqrt 2 ^ n * gaussianKernel r u (2 * v) := by
  simp_rw [gaussianKernel_def]
  exact (prod_nonneg_le _ (fun _ _ ↦ ProbabilityTheory.gaussianPDFReal_nonneg _ _ _) fun i _ ↦
    gaussianPDFReal_le_sqrt_two_mul_double hv (u i) (r i)).trans_eq (by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin])

private lemma gaussianKernel_update_eq {n : ℕ} (r u : Fin n → ℝ) (v : ℝ) (i : Fin n) (t : ℝ) :
    gaussianKernel (Function.update r i t) u v =
      ProbabilityTheory.gaussianPDFReal (u i) v.toNNReal t *
        ∏ j ∈ Finset.univ.erase i, ProbabilityTheory.gaussianPDFReal (u j) v.toNNReal (r j) := by
  rw [gaussianKernel_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    Function.update_self]
  exact congrArg _ (Finset.prod_congr rfl fun j hj ↦ by
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1])

private lemma gaussianKernel_update_factor_le {n : ℕ} (r u : Fin n → ℝ) {v : ℝ} (hv : 0 < v)
    (i : Fin n) (t a C : ℝ) (ha : |a * ProbabilityTheory.gaussianPDFReal (u i) v.toNNReal t| ≤
      C * ProbabilityTheory.gaussianPDFReal (u i) (2 * v).toNNReal (r i)) :
    |a * gaussianKernel (Function.update r i t) u v| ≤
      (C * Real.sqrt 2 ^ (n - 1)) * gaussianKernel r u (2 * v) := by
  rw [gaussianKernel_update_eq, gaussianKernel_def, ← Finset.mul_prod_erase Finset.univ _
    (Finset.mem_univ i), ← mul_assoc, abs_mul,
    abs_of_nonneg (erase_prod_gaussianPDFReal_nonneg r u v i)]
  have hprod : ∏ j ∈ Finset.univ.erase i, ProbabilityTheory.gaussianPDFReal (u j) v.toNNReal (r j)
      ≤ Real.sqrt 2 ^ (n - 1) * ∏ j ∈ Finset.univ.erase i, ProbabilityTheory.gaussianPDFReal (u j)
        (2 * v).toNNReal (r j) := (prod_nonneg_le _ (fun _ _ ↦
    ProbabilityTheory.gaussianPDFReal_nonneg _ _ _) fun j _ ↦
    gaussianPDFReal_le_sqrt_two_mul_double hv (u j) (r j)).trans_eq (by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin])
  exact (mul_le_mul ha hprod (erase_prod_gaussianPDFReal_nonneg r u v i)
    ((abs_nonneg _).trans ha)).trans_eq (by ring)

private lemma hasDerivAt_gaussianKernel_update {n : ℕ} (r u : Fin n → ℝ) {v : ℝ} (hv : 0 < v)
    (i : Fin n) (t : ℝ) : HasDerivAt (fun s ↦ gaussianKernel (Function.update r i s) u v)
      (((u i - t) / v) * gaussianKernel (Function.update r i t) u v) t := by
  have hd : HasDerivAt (fun s ↦ ProbabilityTheory.gaussianPDFReal (u i) v.toNNReal s)
      (((u i - t) / v) * ProbabilityTheory.gaussianPDFReal (u i) v.toNNReal t) t := by
    refine (TauCeti.Probability.hasDerivAt_gaussianPDFReal (u i) v.toNNReal t).congr_deriv ?_
    rw [Real.coe_toNNReal _ hv.le]; ring
  refine ((hd.mul_const (∏ j ∈ Finset.univ.erase i, ProbabilityTheory.gaussianPDFReal (u j)
    v.toNNReal (r j))).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
    rw [gaussianKernel_update_eq])).congr_deriv (by rw [gaussianKernel_update_eq]; ring)

private lemma hasDerivAt_and_integrable_gaussianKernel_update
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ} (coord : Ω → Fin n → ℝ)
    (hcoord : Measurable coord) (a : Ω → ℝ) (ha_meas : Measurable a)
    {v : ℝ} (hv : 0 < v) (r : Fin n → ℝ) (i : Fin n)
    (hF_int : Integrable (fun ω ↦ a ω * gaussianKernel r (coord ω) v) μ)
    (B : Ω → ℝ) (hB_int : Integrable B μ)
    (hB_bound : ∀ ω : Ω, ∀ t ∈ Set.Icc (r i - 1) (r i + 1),
      |a ω * (((coord ω i - t) / v) *
        gaussianKernel (Function.update r i t) (coord ω) v)| ≤ B ω) :
    Integrable (fun ω ↦ a ω * (((coord ω i - r i) / v) * gaussianKernel r (coord ω) v)) μ ∧
    HasDerivAt (fun t ↦ ∫ ω, a ω * gaussianKernel (Function.update r i t) (coord ω) v ∂μ)
      (∫ ω, a ω * (((coord ω i - r i) / v) * gaussianKernel r (coord ω) v) ∂μ) (r i) := by
  set F : ℝ → Ω → ℝ := fun t ω ↦ a ω * gaussianKernel (Function.update r i t) (coord ω) v
  set F' : ℝ → Ω → ℝ := fun t ω ↦
    a ω * (((coord ω i - t) / v) * gaussianKernel (Function.update r i t) (coord ω) v)
  have h_meas : ∀ t : ℝ, AEStronglyMeasurable (F t) μ := fun t ↦ (ha_meas.mul
    ((continuous_gaussianKernel_right _ hv).measurable.comp hcoord)).aestronglyMeasurable
  have hF_int' : Integrable (F (r i)) μ :=
    hF_int.congr (ae_of_all μ fun ω ↦ by simp only [F, Function.update_eq_self])
  have hF'_meas : AEStronglyMeasurable (F' (r i)) μ := (ha_meas.mul (Measurable.mul
    ((((continuous_apply i).measurable.comp hcoord).sub_const _).div_const _)
    ((continuous_gaussianKernel_right _ hv).measurable.comp hcoord))).aestronglyMeasurable
  have h_diff : ∀ ω : Ω, ∀ t ∈ Set.Icc (r i - 1) (r i + 1), HasDerivAt (fun s ↦ F s ω) (F' t ω)
      t := fun ω t _ ↦ (hasDerivAt_gaussianKernel_update r (coord ω) hv i t).const_mul (a ω)
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Icc_mem_nhds (by linarith :
    r i - 1 < r i) (by linarith : r i < r i + 1)) (Eventually.of_forall h_meas) hF_int' hF'_meas
    (ae_of_all μ fun ω t ht ↦ by rw [Real.norm_eq_abs]; exact hB_bound ω t ht) hB_int
    (ae_of_all μ h_diff)
  exact ⟨hres.1.congr (ae_of_all μ fun ω ↦ by dsimp only [F']; simp only [Function.update_eq_self]),
    hres.2.congr_deriv (by dsimp only [F']; simp only [Function.update_eq_self])⟩

private lemma integrable_weighted_gaussianKernel {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n : ℕ} (coord : Ω → Fin n → ℝ) (hcoord : Measurable coord) (g : Ω → ℝ)
    (hg_meas : Measurable g) (hg_nn : ∀ ω, 0 ≤ g ω) {v : ℝ} (hv : 0 < v) (r : Fin n → ℝ)
    (hg_int : Integrable (fun ω ↦ g ω * gaussianKernel r (coord ω) (2 * v)) μ) :
    Integrable (fun ω ↦ g ω * gaussianKernel r (coord ω) v) μ :=
  (hg_int.const_mul (Real.sqrt 2 ^ n)).mono'
    (hg_meas.mul ((continuous_gaussianKernel_right r hv).measurable.comp
      hcoord)).aestronglyMeasurable
    (ae_of_all μ fun ω ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (hg_nn ω) (gaussianKernel_nonneg r (coord ω) v))]
      exact (mul_le_mul_of_nonneg_left (gaussianKernel_le_pow_double r (coord ω) hv)
        (hg_nn ω)).trans_eq (by ring))

private lemma hasDerivAt_and_integrable_weighted_gaussianKernel_update
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ} (coord : Ω → Fin n → ℝ)
    (hcoord : Measurable coord) (g : Ω → ℝ) (hg_meas : Measurable g) (hg_nn : ∀ ω, 0 ≤ g ω)
    {v : ℝ} (hv : 0 < v) (r : Fin n → ℝ)
    (hg_int : Integrable (fun ω ↦ g ω * gaussianKernel r (coord ω) (2 * v)) μ) (i : Fin n) :
    Integrable (fun ω ↦ g ω * (((coord ω i - r i) / v) * gaussianKernel r (coord ω) v)) μ ∧
    HasDerivAt (fun t ↦ ∫ ω, g ω * gaussianKernel (Function.update r i t) (coord ω) v ∂μ)
      (∫ ω, g ω * (((coord ω i - r i) / v) * gaussianKernel r (coord ω) v) ∂μ) (r i) := by
  set C_d : ℝ := (2 * Real.sqrt 6 / Real.sqrt v * Real.sqrt 2 * Real.exp (1 / v)) *
    Real.sqrt 2 ^ (n - 1)
  refine hasDerivAt_and_integrable_gaussianKernel_update μ coord hcoord g hg_meas hv r i
    (integrable_weighted_gaussianKernel μ coord hcoord g hg_meas hg_nn hv r hg_int)
    (fun ω ↦ C_d * (g ω * gaussianKernel r (coord ω) (2 * v))) (hg_int.const_mul C_d)
    fun ω t ht ↦ ?_
  rw [abs_mul, abs_of_nonneg (hg_nn ω)]
  exact (mul_le_mul_of_nonneg_left (gaussianKernel_update_factor_le r (coord ω) hv i t
    ((coord ω i - t) / v) (2 * Real.sqrt 6 / Real.sqrt v * Real.sqrt 2 * Real.exp (1 / v))
    (mul_gaussianPDFReal_le_double hv (coord ω i) (r i) t _ _ ht
      (abs_sub_div_mul_exp_neg_div_six_le hv (coord ω i) t))) (hg_nn ω)).trans_eq (by ring)

private lemma integrable_coord_mul_weighted_gaussianKernel
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ} (coord : Ω → Fin n → ℝ)
    (hcoord : Measurable coord) (g : Ω → ℝ) (hg_meas : Measurable g) (hg_nn : ∀ ω, 0 ≤ g ω)
    {v : ℝ} (hv : 0 < v) (r : Fin n → ℝ)
    (hg_int : Integrable (fun ω ↦ g ω * gaussianKernel r (coord ω) (2 * v)) μ) (i : Fin n) :
    Integrable (fun ω ↦ coord ω i * g ω * gaussianKernel r (coord ω) v) μ := by
  have h1 := integrable_weighted_gaussianKernel μ coord hcoord g hg_meas hg_nn hv r hg_int
  have h2 := (hasDerivAt_and_integrable_weighted_gaussianKernel_update μ coord hcoord g hg_meas
    hg_nn hv r hg_int i).1
  refine ((h2.const_mul v).add (h1.const_mul (r i))).congr (ae_of_all μ fun ω ↦ ?_)
  simp only [Pi.add_apply]; field_simp [hv.ne']; ring

private lemma tweedie_master_identity {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n : ℕ} (coord : Ω → Fin n → ℝ) (hcoord : Measurable coord) (g : Ω → ℝ)
    (hg_meas : Measurable g) (hg_nn : ∀ ω, 0 ≤ g ω) {v : ℝ} (hv : 0 < v) (r : Fin n → ℝ)
    (hg_int : Integrable (fun ω ↦ g ω * gaussianKernel r (coord ω) (2 * v)) μ)
    (hZ_pos : 0 < ∫ ω, g ω * gaussianKernel r (coord ω) v ∂μ) (i : Fin n) :
    (∫ ω, coord ω i * g ω * gaussianKernel r (coord ω) v ∂μ) /
        (∫ ω, g ω * gaussianKernel r (coord ω) v ∂μ) = r i + v * deriv (fun t ↦ Real.log (∫ ω,
      g ω * gaussianKernel (Function.update r i t) (coord ω) v ∂μ)) (r i) := by
  set Z := ∫ ω, g ω * gaussianKernel r (coord ω) v ∂μ
  have hZ_ne : Z ≠ 0 := hZ_pos.ne'
  have hdlog : HasDerivAt (fun t ↦ Real.log (∫ ω,
      g ω * gaussianKernel (Function.update r i t) (coord ω) v ∂μ))
      ((∫ ω, g ω * (((coord ω i - r i) / v) * gaussianKernel r (coord ω) v) ∂μ) / Z) (r i) := by
    simpa only [Z, Function.update_eq_self] using
      (hasDerivAt_and_integrable_weighted_gaussianKernel_update μ coord hcoord g hg_meas
        hg_nn hv r hg_int i).2.log (by simpa [Z] using hZ_ne)
  have hint0 := integrable_weighted_gaussianKernel μ coord hcoord g hg_meas hg_nn hv r hg_int
  have hint1 := integrable_coord_mul_weighted_gaussianKernel μ coord hcoord g hg_meas hg_nn
    hv r hg_int i
  have hsplit : ∫ ω, g ω * (((coord ω i - r i) / v) * gaussianKernel r (coord ω) v) ∂μ =
      (∫ ω, coord ω i * g ω * gaussianKernel r (coord ω) v ∂μ) / v - (r i / v) * Z := by
    rw [show (fun ω ↦ g ω * (((coord ω i - r i) / v) * gaussianKernel r (coord ω) v)) =
        fun ω ↦ (coord ω i * g ω * gaussianKernel r (coord ω) v) / v -
          (r i / v) * (g ω * gaussianKernel r (coord ω) v) from funext fun ω ↦ by ring,
      integral_sub (hint1.div_const v) (hint0.const_mul (r i / v)),
      integral_div, integral_const_mul]
  rw [hdlog.deriv, hsplit]; field_simp [hv.ne', hZ_ne]; ring

/-- Coordinate partial differentiability of `smoothedDensity` under the integral sign:
for any probability measure `P_U`, `0 < v`, `r : Fin n → ℝ`, and `i : Fin n`,
`t ↦ smoothedDensity P_U v (Function.update r i t)` has derivative
`∫ u, ((u i - r i) / v) * gaussianKernel r u v ∂P_U` at `r i`. -/
theorem hasDerivAt_smoothedDensity_update {n : ℕ} (P_U : Measure (Fin n → ℝ))
    [IsProbabilityMeasure P_U] {v : ℝ} (hv : 0 < v) (r : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun t ↦ smoothedDensity P_U v (Function.update r i t))
      (∫ u, ((u i - r i) / v) * gaussianKernel r u v ∂P_U) (r i) := by
  simpa [smoothedDensity_def] using (hasDerivAt_and_integrable_weighted_gaussianKernel_update P_U id
    measurable_id (fun _ ↦ 1) measurable_const (fun _ ↦ zero_le_one) hv r
    (by simpa using integrable_gaussianKernel P_U (by positivity : 0 < 2 * v) r) i).2

/-- Full Fréchet differentiability of `smoothedDensity` on `Fin n → ℝ` for any probability
measure `P_U` and `0 < v`. -/
theorem hasFDerivAt_smoothedDensity {n : ℕ} (P_U : Measure (Fin n → ℝ))
    [IsProbabilityMeasure P_U] {v : ℝ} (hv : 0 < v) (r : Fin n → ℝ) :
    HasFDerivAt (smoothedDensity P_U v) (∑ i : Fin n, (∫ u, ((u i - r i) / v) *
      gaussianKernel r u v ∂P_U) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i)
      r := by
  let proj : Fin n → (Fin n → ℝ) →L[ℝ] ℝ :=
    fun i ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i
  have hproj_norm : ∀ i : Fin n, ‖proj i‖ ≤ 1 := fun i ↦ ContinuousLinearMap.opNorm_le_bound
    (proj i) zero_le_one fun h ↦ (norm_le_pi_norm h i).trans_eq (one_mul ‖h‖).symm
  let F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun x u ↦ gaussianKernel x u v
  let F' : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] ℝ := fun x u ↦
    ∑ i : Fin n, (((u i - x i) / v) * gaussianKernel x u v) • proj i
  have hF_meas : ∀ x : Fin n → ℝ, AEStronglyMeasurable (F x) P_U := fun x ↦
    (integrable_gaussianKernel P_U hv x).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' r) P_U := (Finset.measurable_sum Finset.univ fun i _ ↦
    ((((continuous_apply i).measurable.sub_const _).div_const _).mul
      (continuous_gaussianKernel_right r hv).measurable).smul_const (proj i)).aestronglyMeasurable
  have h_diff : ∀ u : Fin n → ℝ, ∀ x ∈ Metric.ball r 1,
      HasFDerivAt (fun y ↦ F y u) (F' x u) x := fun u x _ ↦ by
    have hcoord : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        HasFDerivAt (fun y : Fin n → ℝ ↦ ProbabilityTheory.gaussianPDFReal (u i) v.toNNReal (y i))
          ((((u i - x i) / v) * ProbabilityTheory.gaussianPDFReal (u i) v.toNNReal (x i)) •
            proj i) x := fun i _ ↦ by
      have hd : HasDerivAt (fun s : ℝ ↦ ProbabilityTheory.gaussianPDFReal (u i) v.toNNReal s)
          (((u i - x i) / v) * ProbabilityTheory.gaussianPDFReal (u i) v.toNNReal (x i))
          ((proj i) x) := by
        refine (TauCeti.Probability.hasDerivAt_gaussianPDFReal (u i) v.toNNReal (x i)).congr_deriv
          ?_
        rw [Real.coe_toNNReal _ hv.le]; ring
      exact hd.comp_hasFDerivAt x (proj i).hasFDerivAt
    refine (HasFDerivAt.finsetProd hcoord).congr_fderiv ?_; ext h
    simp only [F', FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [gaussianKernel_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]; ring
  have h_bound_1d : ∀ a b : ℝ, |((a - b) / v) * ProbabilityTheory.gaussianPDFReal a v.toNNReal b| ≤
      (4 / Real.sqrt v) * (Real.sqrt (2 * Real.pi * v))⁻¹ := fun a b ↦ by
    have h2v : 0 < 2 * v := by positivity
    set w := |a - b| / Real.sqrt (2 * v)
    have hw_sq : -w ^ 2 = -(b - a) ^ 2 / (2 * v) := by
      dsimp [w]; rw [div_pow, sq_abs, Real.sq_sqrt h2v.le]; ring
    rw [abs_mul, abs_of_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _),
      ProbabilityTheory.gaussianPDFReal_toNNReal_of_pos hv a b,
      show |(a - b) / v| * ((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(b - a) ^ 2 / (2 * v))) =
        (Real.sqrt 2 / Real.sqrt v) * (w * Real.exp (-w ^ 2)) * (Real.sqrt (2 * Real.pi * v))⁻¹ by
      dsimp [w]; rw [hw_sq, abs_div, abs_of_pos hv, Real.sqrt_mul zero_le_two]
      have hvv : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv.le
      field_simp [hv.ne', (Real.sqrt_pos.mpr hv).ne']; rw [hvv]]
    have hsqrt2_le : Real.sqrt 2 ≤ 2 :=
      (Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 2 ^ 2)).trans_eq (Real.sqrt_sq zero_le_two)
    exact (by gcongr; exact u_exp_neg_sq_le_two w :
      (Real.sqrt 2 / Real.sqrt v) * (w * Real.exp (-w ^ 2)) * (Real.sqrt (2 * Real.pi * v))⁻¹ ≤
        (2 / Real.sqrt v) * 2 * (Real.sqrt (2 * Real.pi * v))⁻¹).trans_eq (by ring)
  set C1 : ℝ := (4 / Real.sqrt v) * (Real.sqrt (2 * Real.pi * v))⁻¹ *
    (Real.sqrt (2 * Real.pi * v))⁻¹ ^ (n - 1)
  have hker_coord : ∀ x u : Fin n → ℝ, ∀ i : Fin n,
      |((u i - x i) / v) * gaussianKernel x u v| ≤ C1 := fun x u i ↦ by
    rw [gaussianKernel_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← mul_assoc, abs_mul, abs_of_nonneg (erase_prod_gaussianPDFReal_nonneg x u v i)]
    exact mul_le_mul (h_bound_1d (u i) (x i)) (erase_prod_gaussianPDFReal_le_const x u hv i)
      (erase_prod_gaussianPDFReal_nonneg x u v i) (by positivity)
  have h_bound : ∀ u : Fin n → ℝ, ∀ x ∈ Metric.ball r 1, ‖F' x u‖ ≤ n * C1 := fun u x _ ↦ by
    refine (norm_sum_le Finset.univ _).trans ?_
    calc ∑ i : Fin n, ‖(((u i - x i) / v) * gaussianKernel x u v) • proj i‖
        ≤ ∑ _i : Fin n, C1 := Finset.sum_le_sum fun i _ ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact ((mul_le_mul_of_nonneg_left (hproj_norm i) (abs_nonneg _)).trans_eq
            (mul_one _)).trans (hker_coord x u i)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hres := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds r zero_lt_one) (Eventually.of_forall hF_meas)
    (integrable_gaussianKernel P_U hv r) hF'_meas
    (ae_of_all P_U h_bound) (integrable_const (n * C1)) (ae_of_all P_U h_diff)
  have hint_sum : ∫ u, F' r u ∂P_U =
      ∑ i : Fin n, (∫ u, ((u i - r i) / v) * gaussianKernel r u v ∂P_U) • proj i := by
    have hint_i : ∀ i : Fin n, Integrable (fun u : Fin n → ℝ ↦
        (((u i - r i) / v) * gaussianKernel r u v) • proj i) P_U := fun i ↦
      (integrable_const C1).mono' (((((continuous_apply i).measurable.sub_const (r i)).div_const
        v).mul (continuous_gaussianKernel_right r hv).measurable).smul_const (proj i)
        |>.aestronglyMeasurable) (ae_of_all P_U fun u ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact ((mul_le_mul_of_nonneg_left (hproj_norm i) (abs_nonneg _)).trans_eq
          (mul_one _)).trans (hker_coord r u i))
    rw [integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
    exact Finset.sum_congr rfl fun i _ ↦
      integral_smul_const (fun u ↦ ((u i - r i) / v) * gaussianKernel r u v) (proj i)
  rwa [hint_sum] at hres

/-- Multivariate score function $s_{U,v}(r) = \nabla_r \log p_{U,v}(r)$ of the
Gaussian-smoothed density `smoothedDensity P_U v` at `r : Fin n → ℝ`. -/
noncomputable def scoreFun {n : ℕ} (P_U : Measure (Fin n → ℝ)) (v : ℝ) (r : Fin n → ℝ) :
    Fin n → ℝ :=
  fun i ↦ deriv (fun t ↦ Real.log (smoothedDensity P_U v (Function.update r i t))) (r i)

/-- Unfolding equation for `scoreFun`. -/
@[grind =] lemma scoreFun_def {n : ℕ} (P_U : Measure (Fin n → ℝ)) (v : ℝ) (r : Fin n → ℝ) :
    scoreFun P_U v r =
      fun i ↦ deriv (fun t ↦ Real.log (smoothedDensity P_U v (Function.update r i t))) (r i) := rfl

/-- Coordinate evaluation of `scoreFun`. -/
@[simp] lemma scoreFun_apply {n : ℕ} (P_U : Measure (Fin n → ℝ)) (v : ℝ) (r : Fin n → ℝ)
    (i : Fin n) : scoreFun P_U v r i =
  deriv (fun t ↦ Real.log (smoothedDensity P_U v (Function.update r i t))) (r i) := rfl

/-- Scalar (trace) Fisher information $J_{U,v} = \mathbb{E}[\|s_{U,v}(R)\|^2]$ of the
Gaussian-smoothed distribution of `P_U` at noise variance `v`. -/
noncomputable def scalarFisherInfo {n : ℕ} (P_U : Measure (Fin n → ℝ)) (v : ℝ) : ℝ :=
  ∫ r : Fin n → ℝ, (∑ i : Fin n, (scoreFun P_U v r i) ^ 2) * smoothedDensity P_U v r

/-- Unfolding equation for `scalarFisherInfo`. -/
@[grind =] lemma scalarFisherInfo_def {n : ℕ} (P_U : Measure (Fin n → ℝ)) (v : ℝ) :
    scalarFisherInfo P_U v =
      ∫ r : Fin n → ℝ, (∑ i : Fin n, (scoreFun P_U v r i) ^ 2) * smoothedDensity P_U v r := rfl

/-- Nonnegativity of `scalarFisherInfo`. -/
lemma scalarFisherInfo_nonneg {n : ℕ} (P_U : Measure (Fin n → ℝ)) (v : ℝ) :
    0 ≤ scalarFisherInfo P_U v :=
  integral_nonneg fun r ↦ mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (smoothedDensity_nonneg P_U v r)

end MultivariateGaussianSmoothing

/-! ### 2. Multivariate Tweedie's Formula, Pointwise Divergence Identity & Brown's Identity -/

section MultivariateTweedieAndBrown

/-- Gaussian-tilted posterior expectation $\mathbb{E}[U \mid R = r]$ given pseudo-observation
`r` at noise variance `v`. -/
noncomputable def tweediePostMean {n : ℕ} (P_U : Measure (Fin n → ℝ)) (v : ℝ) (r : Fin n → ℝ) :
    Fin n → ℝ := fun i ↦ (∫ u, u i * gaussianKernel r u v ∂P_U) / smoothedDensity P_U v r

/-- Unfolding equation for `tweediePostMean`. -/
@[grind =] lemma tweediePostMean_def {n : ℕ} (P_U : Measure (Fin n → ℝ)) (v : ℝ)
    (r : Fin n → ℝ) : tweediePostMean P_U v r =
  fun i ↦ (∫ u, u i * gaussianKernel r u v ∂P_U) / smoothedDensity P_U v r := rfl

/-- Coordinate evaluation of `tweediePostMean`. -/
@[simp] lemma tweediePostMean_apply {n : ℕ} (P_U : Measure (Fin n → ℝ)) (v : ℝ)
    (r : Fin n → ℝ) (i : Fin n) : tweediePostMean P_U v r i =
  (∫ u, u i * gaussianKernel r u v ∂P_U) / smoothedDensity P_U v r := rfl

/-- Scalar Gaussian-tilted posterior variance
$\frac{1}{n} \mathrm{Tr}(\mathrm{Cov}(U \mid R = r))$ averaged across coordinates. -/
noncomputable def tweediePostVar {n : ℕ} (P_U : Measure (Fin n → ℝ)) (v : ℝ) (r : Fin n → ℝ) :
    ℝ := (∑ i : Fin n, ((∫ u, (u i) ^ 2 * gaussianKernel r u v ∂P_U) /
  smoothedDensity P_U v r - (tweediePostMean P_U v r i) ^ 2)) / n

/-- Unfolding equation for `tweediePostVar`. -/
@[grind =] lemma tweediePostVar_def {n : ℕ} (P_U : Measure (Fin n → ℝ)) (v : ℝ) (r : Fin n → ℝ) :
    tweediePostVar P_U v r = (∑ i : Fin n, ((∫ u, (u i) ^ 2 * gaussianKernel r u v ∂P_U) /
      smoothedDensity P_U v r - (tweediePostMean P_U v r i) ^ 2)) / n := rfl

private lemma tweediePostMean_coord_eq {n : ℕ} (P_U : Measure (Fin n → ℝ))
    [IsProbabilityMeasure P_U] {v : ℝ} (hv : 0 < v) (r : Fin n → ℝ) (i : Fin n) :
    tweediePostMean P_U v r i = r i + v * scoreFun P_U v r i := by
  simpa [tweediePostMean_apply, smoothedDensity_def, scoreFun_apply] using
    tweedie_master_identity P_U id measurable_id (fun _ ↦ 1) measurable_const
      (fun _ ↦ zero_le_one) hv r
      (by simpa using integrable_gaussianKernel P_U (by positivity : 0 < 2 * v) r)
      (by simpa [smoothedDensity_def] using smoothedDensity_pos P_U hv r) i

/-- **Multivariate Tweedie's formula**: for any probability measure `P_U`, variance `0 < v`, and
pseudo-observation `r : Fin n → ℝ`,
`tweediePostMean P_U v r = r + v • scoreFun P_U v r`. -/
theorem tweediePostMean_eq_add_smul_score {n : ℕ} (P_U : Measure (Fin n → ℝ))
    [IsProbabilityMeasure P_U] {v : ℝ} (hv : 0 < v) (r : Fin n → ℝ) :
    tweediePostMean P_U v r = r + v • scoreFun P_U v r :=
  funext fun i ↦ tweediePostMean_coord_eq P_U hv r i

/-- Score recovery from Tweedie's formula:
`scoreFun P_U v r i = (tweediePostMean P_U v r i - r i) / v`. -/
theorem scoreFun_eq_sub_div {n : ℕ} (P_U : Measure (Fin n → ℝ))
    [IsProbabilityMeasure P_U] {v : ℝ} (hv : 0 < v) (r : Fin n → ℝ) (i : Fin n) :
    scoreFun P_U v r i = (tweediePostMean P_U v r i - r i) / v := by
  rw [tweediePostMean_coord_eq P_U hv r i]; field_simp [hv.ne']; ring

private lemma abs_pow_mul_gaussianPDFReal_le {v : ℝ} (hv : 0 < v) (x y : ℝ) (k : ℕ) (hk : k ≤ 2) :
    |x| ^ k * ProbabilityTheory.gaussianPDFReal x v.toNNReal y ≤
      (4 * v + 2 * y ^ 2 + 1) * (Real.sqrt (2 * Real.pi * v))⁻¹ := by
  have h2v : 0 < 2 * v := by positivity
  have h_pow_le : |x| ^ k ≤ 2 * (x - y) ^ 2 + 2 * y ^ 2 + 1 := by
    interval_cases k
    · simp only [pow_zero]; linarith [sq_nonneg (x - y), sq_nonneg y]
    · simp only [pow_one]; nlinarith [sq_nonneg (|x| - 1), sq_abs x, sq_nonneg (x - 2 * y)]
    · simp only [sq_abs]; nlinarith [sq_nonneg (x - 2 * y)]
  set w := (x - y) / Real.sqrt (2 * v)
  have hw_sq : -w ^ 2 = -(y - x) ^ 2 / (2 * v) := by
    dsimp [w]; rw [div_pow, Real.sq_sqrt h2v.le]; ring
  have hsub : (x - y) ^ 2 * Real.exp (-(y - x) ^ 2 / (2 * v)) ≤ 2 * v := by
    rw [show (x - y) ^ 2 * Real.exp (-(y - x) ^ 2 / (2 * v)) = (2 * v) * (w ^ 2 * Real.exp (-w ^ 2))
      by dsimp [w]; rw [hw_sq, div_pow, Real.sq_sqrt h2v.le]; field_simp [hv.ne']]
    exact (mul_le_mul_of_nonneg_left (u_sq_exp_neg_sq_le_one w) h2v.le).trans_eq (mul_one _)
  have hexp1 : Real.exp (-(y - x) ^ 2 / (2 * v)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) h2v.le)
  rw [ProbabilityTheory.gaussianPDFReal_toNNReal_of_pos hv x y]
  have h1 : |x| ^ k * Real.exp (-(y - x) ^ 2 / (2 * v)) ≤
      (2 * (x - y) ^ 2 + 2 * y ^ 2 + 1) * Real.exp (-(y - x) ^ 2 / (2 * v)) :=
    mul_le_mul_of_nonneg_right h_pow_le (Real.exp_pos _).le
  have h2 : 2 * ((x - y) ^ 2 * Real.exp (-(y - x) ^ 2 / (2 * v))) +
      (2 * y ^ 2 + 1) * Real.exp (-(y - x) ^ 2 / (2 * v)) ≤ 2 * (2 * v) + (2 * y ^ 2 + 1) * 1 := by
    gcongr
  nlinarith [show 0 ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ by positivity]

private lemma integrable_coord_mul_gaussianKernel {n : ℕ} (P_U : Measure (Fin n → ℝ))
    [IsFiniteMeasure P_U] {v : ℝ} (hv : 0 < v) (r : Fin n → ℝ) (i : Fin n) :
    Integrable (fun u : Fin n → ℝ ↦ u i * gaussianKernel r u v) P_U := by
  simpa using integrable_coord_mul_weighted_gaussianKernel P_U id measurable_id
    (fun _ ↦ 1) measurable_const (fun _ ↦ zero_le_one) hv r
    (by simpa using integrable_gaussianKernel P_U (by positivity : 0 < 2 * v) r) i

private lemma integrable_coord_sq_mul_gaussianKernel {n : ℕ} (P_U : Measure (Fin n → ℝ))
    [IsFiniteMeasure P_U] {v : ℝ} (hv : 0 < v) (r : Fin n → ℝ) (i : Fin n) :
    Integrable (fun u : Fin n → ℝ ↦ (u i) ^ 2 * gaussianKernel r u v) P_U := by
  set C : ℝ := (4 * v + 2 * (r i) ^ 2 + 1) * (Real.sqrt (2 * Real.pi * v))⁻¹ *
    (Real.sqrt (2 * Real.pi * v))⁻¹ ^ (n - 1)
  refine (integrable_const C).mono' (((continuous_apply i).pow 2).mul
    (continuous_gaussianKernel_right r hv)).measurable.aestronglyMeasurable
    (ae_of_all P_U fun u ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gaussianKernel_nonneg r u v)),
    gaussianKernel_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), ← mul_assoc]
  have h1 := abs_pow_mul_gaussianPDFReal_le hv (u i) (r i) 2 le_rfl; rw [sq_abs] at h1
  exact mul_le_mul h1 (erase_prod_gaussianPDFReal_le_const r u hv i)
    (erase_prod_gaussianPDFReal_nonneg r u v i) (by positivity)

private lemma postVarCoord_eq_integral_sq_sub {n : ℕ} (P_U : Measure (Fin n → ℝ))
    [IsProbabilityMeasure P_U] {v : ℝ} (hv : 0 < v) (r : Fin n → ℝ) (i : Fin n) :
    (∫ u, (u i) ^ 2 * gaussianKernel r u v ∂P_U) / smoothedDensity P_U v r -
        (tweediePostMean P_U v r i) ^ 2 =
      (∫ u, (u i - tweediePostMean P_U v r i) ^ 2 * gaussianKernel r u v ∂P_U) /
        smoothedDensity P_U v r := by
  set Z := smoothedDensity P_U v r; set μ := tweediePostMean P_U v r i
  have hZ_pos : 0 < Z := smoothedDensity_pos P_U hv r
  have hint0 := integrable_gaussianKernel P_U hv r
  have hint1 := integrable_coord_mul_gaussianKernel P_U hv r i
  have hint2 := integrable_coord_sq_mul_gaussianKernel P_U hv r i
  have hint12 : Integrable
      (fun u : Fin n → ℝ ↦ (u i) ^ 2 * gaussianKernel r u v - 2 * μ * (u i * gaussianKernel r u v))
      P_U := hint2.sub (hint1.const_mul (2 * μ))
  have hexp : ∫ u, (u i - μ) ^ 2 * gaussianKernel r u v ∂P_U =
      (∫ u, (u i) ^ 2 * gaussianKernel r u v ∂P_U) -
        2 * μ * (∫ u, u i * gaussianKernel r u v ∂P_U) + μ ^ 2 * Z := by
    rw [show (fun u : Fin n → ℝ ↦ (u i - μ) ^ 2 * gaussianKernel r u v) =
        fun u ↦ ((u i) ^ 2 * gaussianKernel r u v - 2 * μ * (u i * gaussianKernel r u v)) +
          μ ^ 2 * gaussianKernel r u v from funext fun u ↦ by ring,
      integral_add hint12 (hint0.const_mul (μ ^ 2)),
      integral_sub hint2 (hint1.const_mul (2 * μ)), integral_const_mul, integral_const_mul,
      ← smoothedDensity_def]
  have hμZ : ∫ u, u i * gaussianKernel r u v ∂P_U = μ * Z := by
    dsimp [μ, Z]; rw [div_mul_cancel₀ _ hZ_pos.ne']
  rw [hexp, hμZ]; field_simp [hZ_pos.ne']; ring

private lemma postVarCoord_nonneg {n : ℕ} (P_U : Measure (Fin n → ℝ))
    [IsProbabilityMeasure P_U] {v : ℝ} (hv : 0 < v) (r : Fin n → ℝ) (i : Fin n) :
    0 ≤ (∫ u, (u i) ^ 2 * gaussianKernel r u v ∂P_U) / smoothedDensity P_U v r -
      (tweediePostMean P_U v r i) ^ 2 :=
  (postVarCoord_eq_integral_sq_sub P_U hv r i).symm ▸ div_nonneg
    (integral_nonneg fun u ↦ mul_nonneg (sq_nonneg _) (gaussianKernel_nonneg r u v))
    (smoothedDensity_pos P_U hv r).le

/-- Nonnegativity of the scalar posterior variance `tweediePostVar`. -/
theorem tweediePostVar_nonneg {n : ℕ} (P_U : Measure (Fin n → ℝ))
    [IsProbabilityMeasure P_U] {v : ℝ} (hv : 0 < v) (r : Fin n → ℝ) :
    0 ≤ tweediePostVar P_U v r :=
  div_nonneg (Finset.sum_nonneg fun i _ ↦ postVarCoord_nonneg P_U hv r i) (Nat.cast_nonneg n)

private lemma hasDerivAt_integral_mul_gaussianKernel_update {n : ℕ} (P_U : Measure (Fin n → ℝ))
    [IsProbabilityMeasure P_U] {v : ℝ} (hv : 0 < v) (r : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun t ↦ ∫ u, u i * gaussianKernel (Function.update r i t) u v ∂P_U)
      (∫ u, u i * ((u i - r i) / v) * gaussianKernel r u v ∂P_U) (r i) := by
  set C_d : ℝ := (6 + (|r i| + 1) * (2 * Real.sqrt 6 / Real.sqrt v)) * Real.sqrt 2 *
    Real.exp (1 / v) * Real.sqrt 2 ^ (n - 1)
  exact ((hasDerivAt_and_integrable_gaussianKernel_update P_U (fun u : Fin n → ℝ ↦ u)
    measurable_id (fun u ↦ u i) (continuous_apply i).measurable hv r i
    (integrable_coord_mul_gaussianKernel P_U hv r i)
    (fun u ↦ C_d * gaussianKernel r u (2 * v))
    ((integrable_gaussianKernel P_U (by positivity : 0 < 2 * v) r).const_mul C_d)
    fun u t ht ↦ by
      rw [show u i * (((u i - t) / v) * gaussianKernel (Function.update r i t) u v) =
          (u i * ((u i - t) / v)) * gaussianKernel (Function.update r i t) u v by ring]
      exact gaussianKernel_update_factor_le r u hv i t (u i * ((u i - t) / v))
        ((6 + (|r i| + 1) * (2 * Real.sqrt 6 / Real.sqrt v)) * Real.sqrt 2 * Real.exp (1 / v))
        (abs_mul_sub_div_mul_gaussianPDFReal_le_double hv (u i) (r i) t ht)).2).congr_deriv
    (integral_congr_ae (ae_of_all P_U fun u ↦ by dsimp only; ring))

private lemma deriv_tweediePostMean_coord {n : ℕ} (P_U : Measure (Fin n → ℝ))
    [IsProbabilityMeasure P_U] {v : ℝ} (hv : 0 < v) (r : Fin n → ℝ) (i : Fin n) :
    deriv (fun t ↦ tweediePostMean P_U v (Function.update r i t) i) (r i) =
      ((∫ u, (u i) ^ 2 * gaussianKernel r u v ∂P_U) / smoothedDensity P_U v r -
        (tweediePostMean P_U v r i) ^ 2) / v := by
  set Z := smoothedDensity P_U v r; set M₁ := ∫ u, u i * gaussianKernel r u v ∂P_U
  set M₂ := ∫ u, (u i) ^ 2 * gaussianKernel r u v ∂P_U
  have hZ_pos : 0 < Z := smoothedDensity_pos P_U hv r
  have hint0 := integrable_gaussianKernel P_U hv r
  have hint1 := integrable_coord_mul_gaussianKernel P_U hv r i
  have hint2 := integrable_coord_sq_mul_gaussianKernel P_U hv r i
  have hdD : HasDerivAt (fun t ↦ smoothedDensity P_U v (Function.update r i t))
      ((M₁ - r i * Z) / v) (r i) := (hasDerivAt_smoothedDensity_update P_U hv r i).congr_deriv <|
    by rw [show (fun u : Fin n → ℝ ↦ ((u i - r i) / v) * gaussianKernel r u v) = fun u ↦
      (u i * gaussianKernel r u v) / v - (r i / v) * gaussianKernel r u v from funext fun u ↦
      by ring, integral_sub (hint1.div_const v) (hint0.const_mul (r i / v)),
      integral_div, integral_const_mul, ← smoothedDensity_def]; ring
  have hdN : HasDerivAt (fun t ↦ ∫ u, u i * gaussianKernel (Function.update r i t) u v ∂P_U)
      ((M₂ - r i * M₁) / v) (r i) :=
    (hasDerivAt_integral_mul_gaussianKernel_update P_U hv r i).congr_deriv <| by
      rw [show (fun u : Fin n → ℝ ↦ u i * ((u i - r i) / v) * gaussianKernel r u v) = fun u ↦
        ((u i) ^ 2 * gaussianKernel r u v) / v - (r i / v) * (u i * gaussianKernel r u v) from
        funext fun u ↦ by ring, integral_sub (hint2.div_const v) (hint1.const_mul (r i / v)),
        integral_div, integral_const_mul]; ring
  rw [((hdN.div hdD (by simpa [Z] using hZ_pos.ne')).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ by simp only [Pi.div_apply, tweediePostMean_apply])).deriv]
  simp only [Function.update_eq_self]
  change (((M₂ - r i * M₁) / v) * Z - M₁ * ((M₁ - r i * Z) / v)) / Z ^ 2 =
    (M₂ / Z - (M₁ / Z) ^ 2) / v
  field_simp [hv.ne', hZ_pos.ne']; ring

/-- **Pointwise divergence-variance identity**: for `0 < n`, any probability measure `P_U`,
`0 < v`, and `r : Fin n → ℝ`, the average coordinate partial derivative of `tweediePostMean` equals
`tweediePostVar P_U v r / v`. -/
theorem avg_deriv_tweediePostMean_eq_div {n : ℕ} (hn : 0 < n) (P_U : Measure (Fin n → ℝ))
    [IsProbabilityMeasure P_U] {v : ℝ} (hv : 0 < v) (r : Fin n → ℝ) :
    (∑ i : Fin n, deriv (fun t ↦ tweediePostMean P_U v (Function.update r i t) i) (r i)) / n =
      tweediePostVar P_U v r / v := by
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  simp_rw [deriv_tweediePostMean_coord P_U hv r]
  rw [← Finset.sum_div, tweediePostVar_def]; field_simp [hn_ne, hv.ne']

private lemma integrable_deriv_gaussianSmoothedPDF (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    {v : ℝ} (hv : 0 < v) :
    Integrable (deriv (ProbabilityTheory.gaussianSmoothedPDF P₀ v)) volume := by
  have h2v : 0 < 2 * v := by positivity
  have hd_cont : Continuous (deriv (ProbabilityTheory.gaussianSmoothedPDF P₀ v)) :=
    continuous_iff_continuousAt.mpr fun y ↦
      (ProbabilityTheory.hasDerivAt_deriv_gaussianSmoothedPDF P₀ hv y).continuousAt
  set C : ℝ := 2 * Real.sqrt 6 / Real.sqrt v * Real.sqrt 2 * Real.exp (1 / v)
  have hpt : ∀ x y : ℝ, |(x - y) / v * ProbabilityTheory.gaussianPDFReal x v.toNNReal y| ≤
      C * ProbabilityTheory.gaussianPDFReal x (2 * v).toNNReal y := fun x y ↦
    mul_gaussianPDFReal_le_double hv x y y _ _ ⟨by linarith, by linarith⟩
      (abs_sub_div_mul_exp_neg_div_six_le hv x y)
  refine ((ProbabilityTheory.integrable_gaussianSmoothedPDF P₀ h2v).const_mul C).mono'
    hd_cont.measurable.aestronglyMeasurable (ae_of_all volume fun y ↦ ?_)
  rw [Real.norm_eq_abs, ProbabilityTheory.deriv_gaussianSmoothedPDF P₀ hv y]
  have hmaj : Integrable (fun x ↦ C * ProbabilityTheory.gaussianPDFReal x (2 * v).toNNReal y)
      P₀ := (ProbabilityTheory.integrable_gaussianPDFReal_left P₀ h2v y).const_mul C
  exact abs_integral_le_integral_abs.trans <| (integral_mono (hmaj.mono'
    (by simp only [ProbabilityTheory.gaussianPDFReal_def]; fun_prop)
    (ae_of_all P₀ fun x ↦ by rw [Real.norm_eq_abs, abs_abs]; exact hpt x y)) hmaj
    fun x ↦ hpt x y).trans_eq (by
    rw [integral_const_mul, ProbabilityTheory.gaussianSmoothedPDF_def])

private lemma conv_gaussianReal_eq_withDensity (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    {v : ℝ≥0} (hv : v ≠ 0) : P₀ ∗ ProbabilityTheory.gaussianReal 0 v =
      volume.withDensity (fun y ↦ ENNReal.ofReal (ProbabilityTheory.gaussianSmoothedPDF P₀ v y)) :=
  by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hv_coe : (v : ℝ).toNNReal = v := by ext; simp
  ext s hs
  rw [Measure.conv, Measure.map_apply measurable_add hs,
    Measure.prod_apply (measurable_add hs), withDensity_apply _ hs]
  have h1 : ∀ x : ℝ, (ProbabilityTheory.gaussianReal 0 v)
      (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' s)) =
      ∫⁻ y in s, ProbabilityTheory.gaussianPDF x v y ∂volume := fun x ↦ by
    have hmap : (ProbabilityTheory.gaussianReal 0 v).map (fun z : ℝ ↦ x + z) =
        ProbabilityTheory.gaussianReal x v := by
      simpa using ProbabilityTheory.gaussianReal_map_const_add (μ := 0) (v := v) x
    rw [show (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' s)) = (fun z : ℝ ↦ x + z) ⁻¹' s from
        rfl, ← Measure.map_apply (measurable_const_add x) hs, hmap,
      ProbabilityTheory.gaussianReal_of_var_ne_zero x hv, withDensity_apply _ hs]
  simp_rw [h1]
  have hm_prod : Measurable
      (Function.uncurry (fun x y : ℝ ↦ ProbabilityTheory.gaussianPDF x v y)) := by
    simp only [ProbabilityTheory.gaussianPDF_def]; fun_prop
  rw [lintegral_lintegral_swap hm_prod.aemeasurable]
  refine setLIntegral_congr_fun hs fun y _ ↦ ?_
  rw [ProbabilityTheory.gaussianSmoothedPDF_def]; simp_rw [hv_coe]
  rw [ofReal_integral_eq_lintegral_ofReal
    (by simpa [hv_coe] using ProbabilityTheory.integrable_gaussianPDFReal_left P₀ hv_pos y)
    (ae_of_all P₀ fun x ↦ ProbabilityTheory.gaussianPDFReal_nonneg x v y)]
  exact lintegral_congr_ae (ae_of_all P₀ fun _ ↦ rfl)

/-- **One-dimensional Brown–Onsager Fisher identity**: connects `InformationTheory.gaussianMMSE`,
`InformationTheory.locationFisherInfo`, and `ProbabilityTheory.deriv_gaussianSmoothedPDF_div_eq`
for any 1D probability measure with finite second moment. -/
theorem brown_onsager_fisher_identity_1d (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    (h2 : MemLp id 2 P₀) {v : ℝ≥0} (hv : v ≠ 0) :
    InformationTheory.gaussianMMSE P₀ h2 hv / (v : ℝ) = 1 - (v : ℝ) *
      (InformationTheory.locationFisherInfo (P₀ ∗ ProbabilityTheory.gaussianReal 0 v)).toReal ∧
    1 - (v : ℝ) * (InformationTheory.locationFisherInfo
        (P₀ ∗ ProbabilityTheory.gaussianReal 0 v)).toReal = 1 - (v : ℝ) *
      ∫ y, ProbabilityTheory.gaussianSmoothedPDF P₀ v y *
        ((ProbabilityTheory.tiltedPosteriorMean P₀ (v : ℝ)⁻¹ (y / v) - y) / v) ^ 2 := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hpart1 : InformationTheory.gaussianMMSE P₀ h2 hv / (v : ℝ) = 1 - (v : ℝ) *
      (InformationTheory.locationFisherInfo (P₀ ∗ ProbabilityTheory.gaussianReal 0 v)).toReal := by
    rw [InformationTheory.gaussianMMSE_eq_sub_sq_mul_locationFisherInfo P₀ h2 hv]
    field_simp [hv_pos.ne']
  have hfish_eq : InformationTheory.locationFisherInfo (P₀ ∗ ProbabilityTheory.gaussianReal 0 v) =
      ENNReal.ofReal (ProbabilityTheory.gaussianSmoothedFisherInfo P₀ v) := by
    rw [conv_gaussianReal_eq_withDensity P₀ hv,
      InformationTheory.locationFisherInfo_withDensity_of_differentiable
        (fun y ↦ (ProbabilityTheory.hasDerivAt_gaussianSmoothedPDF P₀ hv_pos y).differentiableAt)
        (fun y ↦ (ProbabilityTheory.gaussianSmoothedPDF_pos P₀ hv_pos y).le)
        (ProbabilityTheory.integral_gaussianSmoothedPDF_eq_one P₀ hv_pos)
        (integrable_deriv_gaussianSmoothedPDF P₀ hv_pos)
        (ProbabilityTheory.integrable_gaussianSmoothedFisherInfo P₀ hv_pos),
      ProbabilityTheory.gaussianSmoothedFisherInfo_def]
  have hfish_nn : 0 ≤ ProbabilityTheory.gaussianSmoothedFisherInfo P₀ v :=
    integral_nonneg fun y ↦ div_nonneg (sq_nonneg _)
      (ProbabilityTheory.gaussianSmoothedPDF_pos P₀ hv_pos y).le
  refine ⟨hpart1, ?_⟩
  rw [hfish_eq, ENNReal.toReal_ofReal hfish_nn, ProbabilityTheory.gaussianSmoothedFisherInfo_def]
  refine congrArg (1 - (v : ℝ) * ·) (integral_congr_ae (ae_of_all volume fun y ↦ ?_))
  have hq_pos := ProbabilityTheory.gaussianSmoothedPDF_pos P₀ hv_pos y
  have hscore := ProbabilityTheory.deriv_gaussianSmoothedPDF_div_eq P₀ hv_pos y
  dsimp only; rw [← hscore]; field_simp [hq_pos.ne']

private lemma update_insertNth_eq {m : ℕ} (i : Fin (m + 1)) (t s : ℝ) (r' : Fin m → ℝ) :
    Function.update (Fin.insertNth (α := fun _ ↦ ℝ) i t r') i s =
      Fin.insertNth (α := fun _ ↦ ℝ) i s r' := by
  ext j; exact Fin.succAboveCases i (by simp) (fun k ↦ by simp [Fin.succAbove_ne]) j

private lemma integrable_pi_gaussianPDFReal {m : ℕ} (u : Fin (m + 1) → ℝ) (v : ℝ)
    (i : Fin (m + 1)) : Integrable (fun r' : Fin m → ℝ ↦ ∏ k : Fin m,
      ProbabilityTheory.gaussianPDFReal (u (i.succAbove k)) v.toNNReal (r' k)) volume :=
  MeasureTheory.Integrable.fintype_prod fun k ↦
    ProbabilityTheory.integrable_gaussianPDFReal (u (i.succAbove k)) v.toNNReal

private lemma integral_pi_gaussianPDFReal {m : ℕ} (u : Fin (m + 1) → ℝ) {v : ℝ} (hv : 0 < v)
    (i : Fin (m + 1)) : ∫ r' : Fin m → ℝ, (∏ k : Fin m,
      ProbabilityTheory.gaussianPDFReal (u (i.succAbove k)) v.toNNReal (r' k)) = 1 := by
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod]
  simp [ProbabilityTheory.integral_gaussianPDFReal_eq_one _ (Real.toNNReal_pos.mpr hv).ne']

private lemma continuous_integral_pow_mul_gaussianKernel {n : ℕ} (P_U : Measure (Fin n → ℝ))
    [IsFiniteMeasure P_U] {v : ℝ} (hv : 0 < v) (i : Fin n) (k : ℕ) (hk : k ≤ 2) :
    Continuous (fun r : Fin n → ℝ ↦ ∫ u, (u i) ^ k * gaussianKernel r u v ∂P_U) := by
  refine continuous_iff_continuousAt.mpr fun r₀ ↦ ?_
  set C : ℝ := (4 * v + 2 * (|r₀ i| + 1) ^ 2 + 1) * (Real.sqrt (2 * Real.pi * v))⁻¹ *
    (Real.sqrt (2 * Real.pi * v))⁻¹ ^ (n - 1)
  refine continuousAt_of_dominated (bound := fun _ ↦ C)
    (Eventually.of_forall fun r ↦ (((continuous_apply i).pow k).mul
      (continuous_gaussianKernel_right r hv)).measurable.aestronglyMeasurable)
    (eventually_nhds_iff.mpr ⟨Metric.ball r₀ 1, fun r hr ↦ ae_of_all P_U fun u ↦ ?_,
      Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one⟩) (integrable_const C)
    (ae_of_all P_U fun u ↦
      Continuous.tendsto (continuous_const.mul (continuous_gaussianKernel_left u hv)) r₀)
  have hr_abs : |r i| ≤ |r₀ i| + 1 := by
    have hdist : |r i - r₀ i| < 1 := (dist_le_pi_dist r r₀ i).trans_lt (Metric.mem_ball.mp hr)
    linarith [abs_add_le (r i - r₀ i) (r₀ i), show |(r i - r₀ i) + r₀ i| = |r i| by ring_nf]
  have hr_sq : (r i) ^ 2 ≤ (|r₀ i| + 1) ^ 2 :=
    sq_abs (r i) ▸ sq_le_sq' (by linarith [abs_nonneg (r i)]) hr_abs
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (gaussianKernel_nonneg r u v),
    gaussianKernel_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), ← mul_assoc]
  exact mul_le_mul ((abs_pow_mul_gaussianPDFReal_le hv (u i) (r i) k hk).trans (by gcongr))
    (erase_prod_gaussianPDFReal_le_const r u hv i)
    (erase_prod_gaussianPDFReal_nonneg r u v i) (by positivity)

private lemma continuous_smoothedDensity {n : ℕ} (P_U : Measure (Fin n → ℝ))
    [IsProbabilityMeasure P_U] {v : ℝ} (hv : 0 < v) : Continuous (smoothedDensity P_U v) :=
  continuous_iff_continuousAt.mpr fun r ↦ (hasFDerivAt_smoothedDensity P_U hv r).continuousAt

private lemma continuous_scoreFun_coord {n : ℕ} (P_U : Measure (Fin n → ℝ))
    [IsProbabilityMeasure P_U] {v : ℝ} (hv : 0 < v) (i : Fin n) :
    Continuous (fun r : Fin n → ℝ ↦ scoreFun P_U v r i) := by
  rw [show (fun r : Fin n → ℝ ↦ scoreFun P_U v r i) = fun r ↦ ((∫ u, u i * gaussianKernel r u v
      ∂P_U) / smoothedDensity P_U v r - r i) / v from funext fun r ↦ scoreFun_eq_sub_div P_U hv r i]
  have hnum : Continuous (fun r : Fin n → ℝ ↦ ∫ u, u i * gaussianKernel r u v ∂P_U) := by
    simpa using continuous_integral_pow_mul_gaussianKernel P_U hv i 1 (by norm_num)
  exact ((hnum.div (continuous_smoothedDensity P_U hv)
    fun r ↦ (smoothedDensity_pos P_U hv r).ne').sub (continuous_apply i)).div_const v

private lemma continuous_postVarCoord {n : ℕ} (P_U : Measure (Fin n → ℝ))
    [IsProbabilityMeasure P_U] {v : ℝ} (hv : 0 < v) (i : Fin n) :
    Continuous (fun r : Fin n → ℝ ↦ (∫ u, (u i) ^ 2 * gaussianKernel r u v ∂P_U) /
      smoothedDensity P_U v r - (tweediePostMean P_U v r i) ^ 2) := by
  have h1 : Continuous (fun r : Fin n → ℝ ↦ ∫ u, u i * gaussianKernel r u v ∂P_U) := by
    simpa using continuous_integral_pow_mul_gaussianKernel P_U hv i 1 (by norm_num)
  exact ((continuous_integral_pow_mul_gaussianKernel P_U hv i 2 le_rfl).div
    (continuous_smoothedDensity P_U hv) fun r ↦ (smoothedDensity_pos P_U hv r).ne').sub
    ((h1.div (continuous_smoothedDensity P_U hv)
      fun r ↦ (smoothedDensity_pos P_U hv r).ne').pow 2)

private lemma coord_slice_fisher_and_postVar_eq {m : ℕ} (P_U : Measure (Fin (m + 1) → ℝ))
    [IsProbabilityMeasure P_U] {v : ℝ} (hv : 0 < v) (i : Fin (m + 1))
    (hu_sq_int : Integrable (fun u : Fin (m + 1) → ℝ ↦ (u i) ^ 2) P_U)
    (W : (Fin m → ℝ) → (Fin (m + 1) → ℝ) → ℝ)
    (hW_def : W = fun r' u ↦
      ∏ k : Fin m, ProbabilityTheory.gaussianPDFReal (u (i.succAbove k)) v.toNNReal (r' k))
    (hW_meas : Measurable (Function.uncurry W)) (r' : Fin m → ℝ) :
    let g : (Fin (m + 1) → ℝ) → ℝ := fun r ↦ scoreFun P_U v r i ^ 2 * smoothedDensity P_U v r
    let h : (Fin (m + 1) → ℝ) → ℝ := fun r ↦
      ((∫ u, (u i) ^ 2 * gaussianKernel r u v ∂P_U) / smoothedDensity P_U v r -
        tweediePostMean P_U v r i ^ 2) * smoothedDensity P_U v r
    Integrable (fun t : ℝ ↦ g (Fin.insertNth i t r')) volume ∧
    Integrable (fun t : ℝ ↦ h (Fin.insertNth i t r')) volume ∧
    ∫ t : ℝ, h (Fin.insertNth i t r') =
      v * (∫ u, W r' u ∂P_U) - v ^ 2 * ∫ t : ℝ, g (Fin.insertNth i t r') := by
  intro g h; set c : ℝ := ∫ u, W r' u ∂P_U
  have hW_pos : ∀ u, 0 < W r' u := fun u ↦ hW_def ▸ Finset.prod_pos fun _ _ ↦
    ProbabilityTheory.gaussianPDFReal_pos _ _ _ (Real.toNNReal_pos.mpr hv).ne'
  have hW_le : ∀ u, W r' u ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ ^ m := fun u ↦ hW_def ▸
    (prod_nonneg_le _ (fun _ _ ↦ ProbabilityTheory.gaussianPDFReal_nonneg _ _ _) fun k _ ↦
      gaussianPDFReal_le_inv_sqrt_self hv _ _).trans_eq (by simp)
  have hW_int : Integrable (W r') P_U :=
    (integrable_const ((Real.sqrt (2 * Real.pi * v))⁻¹ ^ m)).mono'
      (hW_meas.comp measurable_prodMk_left).aestronglyMeasurable
      (ae_of_all P_U fun u ↦ (Real.norm_of_nonneg (hW_pos u).le).trans_le (hW_le u))
  have hc_pos : 0 < c := by
    rw [integral_pos_iff_support_of_nonneg (fun u ↦ (hW_pos u).le) hW_int, show Function.support
      (W r') = Set.univ from Set.eq_univ_iff_forall.mpr fun u ↦ (hW_pos u).ne', measure_univ]
    exact zero_lt_one
  let dens : (Fin (m + 1) → ℝ) → ENNReal := fun u ↦ ENNReal.ofReal (W r' u / c)
  have hdens_meas : Measurable dens :=
    ((hW_meas.comp measurable_prodMk_left).div_const c).ennreal_ofReal
  let P_w : Measure (Fin (m + 1) → ℝ) := P_U.withDensity dens
  have hPw_prob : IsProbabilityMeasure P_w := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hW_int.div_const c)
        (ae_of_all P_U fun u ↦ div_nonneg (hW_pos u).le hc_pos.le),
      integral_div, div_self hc_pos.ne', ENNReal.ofReal_one]⟩
  let μ₀ : Measure ℝ := P_w.map (fun u ↦ u i)
  have hμ₀_prob : IsProbabilityMeasure μ₀ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).mpr hPw_prob
  have h_int_w_sq : Integrable (fun u ↦ W r' u * (u i) ^ 2) P_U :=
    (hu_sq_int.const_mul ((Real.sqrt (2 * Real.pi * v))⁻¹ ^ m)).mono' ((hW_meas.comp
      measurable_prodMk_left).mul ((continuous_apply i).pow 2).measurable).aestronglyMeasurable
      (ae_of_all P_U fun u ↦ (Real.norm_of_nonneg (mul_nonneg (hW_pos u).le (sq_nonneg _))).trans_le
        (mul_le_mul_of_nonneg_right (hW_le u) (sq_nonneg _)))
  have hμ₀_int_eq : ∀ φ : ℝ → ℝ, AEStronglyMeasurable φ μ₀ →
      ∫ x, φ x ∂μ₀ = (∫ u, W r' u * φ (u i) ∂P_U) / c := fun φ hφ ↦ by
    dsimp only [μ₀]; rw [integral_map (measurable_pi_apply i).aemeasurable hφ,
      integral_withDensity_eq_integral_toReal_smul hdens_meas (ae_of_all P_U fun _ ↦
      ENNReal.ofReal_lt_top), ← integral_div]
    exact integral_congr_ae (ae_of_all P_U fun u ↦ by dsimp only [Function.comp_def, dens]; rw [
      smul_eq_mul, ENNReal.toReal_ofReal (div_nonneg (hW_pos u).le hc_pos.le)]; ring)
  have hμ₀_sq_int : Integrable (fun x : ℝ ↦ x ^ 2) μ₀ := by
    have hx2m : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2) (P_w.map (fun u ↦ u i)) :=
      (continuous_pow 2).aestronglyMeasurable
    dsimp only [μ₀]
    rw [integrable_map_measure hx2m (measurable_pi_apply i).aemeasurable,
      integrable_withDensity_iff_integrable_smul' hdens_meas
        (ae_of_all P_U fun _ ↦ ENNReal.ofReal_lt_top)]
    refine (h_int_w_sq.div_const c).congr (ae_of_all P_U fun u ↦ ?_)
    dsimp only [Function.comp_def, dens]
    rw [smul_eq_mul, ENNReal.toReal_ofReal (div_nonneg (hW_pos u).le hc_pos.le)]; ring
  have hμ₀_2 : MemLp id 2 μ₀ := (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr hμ₀_sq_int
  have hμ₀_m2 : c * ∫ x, x ^ 2 ∂μ₀ = ∫ u, W r' u * (u i) ^ 2 ∂P_U := by
    rw [hμ₀_int_eq _ (continuous_pow 2).aestronglyMeasurable, mul_div_cancel₀ _ hc_pos.ne']
  have hker_split : ∀ t u, gaussianKernel (Fin.insertNth i t r') u v =
      ProbabilityTheory.gaussianPDFReal (u i) v.toNNReal t * W r' u := fun t u ↦ by
    rw [gaussianKernel_def, Fin.prod_univ_succAbove _ i, Fin.insertNth_apply_same, hW_def]
    exact congrArg _ (Finset.prod_congr rfl fun k _ ↦ by rw [Fin.insertNth_apply_succAbove])
  have hq_eq : ∀ t : ℝ, smoothedDensity P_U v (Fin.insertNth i t r') = c *
      ProbabilityTheory.gaussianSmoothedPDF μ₀ v t := fun t ↦ by
    have hm : Measurable (fun x : ℝ ↦ ProbabilityTheory.gaussianPDFReal x v.toNNReal t) := by
      simp only [ProbabilityTheory.gaussianPDFReal_def]; fun_prop
    rw [ProbabilityTheory.gaussianSmoothedPDF_def, hμ₀_int_eq _ hm.aestronglyMeasurable,
      mul_div_cancel₀ _ hc_pos.ne', smoothedDensity_def]
    exact integral_congr_ae (ae_of_all P_U fun u ↦ by dsimp only; rw [hker_split t u, mul_comm])
  have hscore_eq : ∀ t : ℝ, scoreFun P_U v (Fin.insertNth i t r') i = deriv
      (ProbabilityTheory.gaussianSmoothedPDF μ₀ v) t /
      ProbabilityTheory.gaussianSmoothedPDF μ₀ v t := fun t ↦ by
    have hd1 := ((ProbabilityTheory.hasDerivAt_gaussianSmoothedPDF μ₀ hv t).congr_deriv
      (ProbabilityTheory.deriv_gaussianSmoothedPDF μ₀ hv t).symm).log
      (ProbabilityTheory.gaussianSmoothedPDF_pos μ₀ hv t).ne'
    rw [scoreFun_apply, Fin.insertNth_apply_same, show (fun s ↦ Real.log (smoothedDensity P_U v
      (Function.update (Fin.insertNth i t r') i s))) = fun s ↦ Real.log c + Real.log
      (ProbabilityTheory.gaussianSmoothedPDF μ₀ v s) from funext fun s ↦ by
      rw [update_insertNth_eq, hq_eq s, Real.log_mul hc_pos.ne'
        (ProbabilityTheory.gaussianSmoothedPDF_pos μ₀ hv s).ne']]
    exact (hd1.const_add (Real.log c)).deriv
  have hg_slice : (fun t : ℝ ↦ g (Fin.insertNth i t r')) =
      fun t ↦ c * ((deriv (ProbabilityTheory.gaussianSmoothedPDF μ₀ v) t) ^ 2 /
        ProbabilityTheory.gaussianSmoothedPDF μ₀ v t) := funext fun t ↦ by
    change scoreFun P_U v (Fin.insertNth i t r') i ^ 2 *
      smoothedDensity P_U v (Fin.insertNth i t r') = _
    rw [hscore_eq t, hq_eq t]
    have hq0 := (ProbabilityTheory.gaussianSmoothedPDF_pos μ₀ hv t).ne'; field_simp [hq0]
  have hg_int : Integrable (fun t : ℝ ↦ g (Fin.insertNth i t r')) volume :=
    hg_slice ▸ (ProbabilityTheory.integrable_gaussianSmoothedFisherInfo μ₀ hv).const_mul c
  have h_m2_prod : Integrable (fun p : ℝ × (Fin (m + 1) → ℝ) ↦
      (W r' p.2 * (p.2 i) ^ 2) * ProbabilityTheory.gaussianPDFReal (p.2 i) v.toNNReal p.1)
      (volume.prod P_U) := by
    have hm : Measurable (fun p : ℝ × (Fin (m + 1) → ℝ) ↦
        (W r' p.2 * (p.2 i) ^ 2) * ProbabilityTheory.gaussianPDFReal (p.2 i) v.toNNReal p.1) := by
      simp only [ProbabilityTheory.gaussianPDFReal_def]
      exact ((hW_meas.comp (measurable_prodMk_left.comp measurable_snd)).mul
        ((measurable_pi_apply i).comp measurable_snd |>.pow_const 2)).mul (by fun_prop)
    refine (MeasureTheory.integrable_prod_iff' hm.aestronglyMeasurable).mpr
      ⟨ae_of_all P_U fun u ↦ (ProbabilityTheory.integrable_gaussianPDFReal (u i) v.toNNReal
        |>.const_mul (W r' u * (u i) ^ 2)), ?_⟩
    rw [show (fun u : Fin (m + 1) → ℝ ↦ ∫ t : ℝ,
        ‖(W r' u * (u i) ^ 2) * ProbabilityTheory.gaussianPDFReal (u i) v.toNNReal t‖) =
        fun u ↦ W r' u * (u i) ^ 2 from funext fun u ↦ by
      rw [integral_congr_ae (ae_of_all volume fun t ↦ Real.norm_of_nonneg (mul_nonneg (mul_nonneg
        (hW_pos u).le (sq_nonneg _)) (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _))),
        integral_const_mul, ProbabilityTheory.integral_gaussianPDFReal_eq_one (u i)
        (Real.toNNReal_pos.mpr hv).ne', mul_one]]
    exact h_int_w_sq
  have ht_m2_eq : (fun t : ℝ ↦ ∫ u, (u i) ^ 2 * gaussianKernel (Fin.insertNth i t r') u v ∂P_U) =
      fun t ↦ ∫ u, (W r' u * (u i) ^ 2) *
        ProbabilityTheory.gaussianPDFReal (u i) v.toNNReal t ∂P_U := funext fun t ↦
    integral_congr_ae (ae_of_all P_U fun u ↦ by
      change (u i) ^ 2 * gaussianKernel (Fin.insertNth i t r') u v = _; rw [hker_split t u]; ring)
  have ht_m2_int : Integrable
      (fun t : ℝ ↦ ∫ u, (u i) ^ 2 * gaussianKernel (Fin.insertNth i t r') u v ∂P_U) volume :=
    ht_m2_eq ▸ h_m2_prod.integral_prod_left
  have ht_m2_val : ∫ t : ℝ, ∫ u, (u i) ^ 2 * gaussianKernel (Fin.insertNth i t r') u v ∂P_U =
      ∫ u, W r' u * (u i) ^ 2 ∂P_U := by
    rw [ht_m2_eq, MeasureTheory.integral_integral_swap h_m2_prod]
    exact integral_congr_ae (ae_of_all P_U fun u ↦ by dsimp only; rw [integral_const_mul,
      ProbabilityTheory.integral_gaussianPDFReal_eq_one (u i) (Real.toNNReal_pos.mpr hv).ne',
      mul_one])
  have hh_slice : (fun t : ℝ ↦ h (Fin.insertNth i t r')) = fun t ↦
      ((∫ u, (u i) ^ 2 * gaussianKernel (Fin.insertNth i t r') u v ∂P_U) -
        c * (t ^ 2 * ProbabilityTheory.gaussianSmoothedPDF μ₀ v t)) -
      2 * v * c * (t * deriv (ProbabilityTheory.gaussianSmoothedPDF μ₀ v) t) -
      v ^ 2 * g (Fin.insertNth i t r') := by
    ext t
    have hq_pos := smoothedDensity_pos P_U hv (Fin.insertNth i t r')
    have htw := tweediePostMean_coord_eq P_U hv (Fin.insertNth i t r') i
    rw [Fin.insertNth_apply_same] at htw
    have hds : scoreFun P_U v (Fin.insertNth i t r') i *
        smoothedDensity P_U v (Fin.insertNth i t r') =
        c * deriv (ProbabilityTheory.gaussianSmoothedPDF μ₀ v) t := by
      rw [hscore_eq t, hq_eq t]
      have hq0 := (ProbabilityTheory.gaussianSmoothedPDF_pos μ₀ hv t).ne'; field_simp [hq0]
    change ((∫ u, (u i) ^ 2 * gaussianKernel (Fin.insertNth i t r') u v ∂P_U) /
        smoothedDensity P_U v (Fin.insertNth i t r') -
      tweediePostMean P_U v (Fin.insertNth i t r') i ^ 2) *
        smoothedDensity P_U v (Fin.insertNth i t r') = _
    rw [sub_mul, div_mul_cancel₀ _ hq_pos.ne', htw]
    have halg : (∫ u, (u i) ^ 2 * gaussianKernel (Fin.insertNth i t r') u v ∂P_U) -
          (t + v * scoreFun P_U v (Fin.insertNth i t r') i) ^ 2 *
            smoothedDensity P_U v (Fin.insertNth i t r') =
        (∫ u, (u i) ^ 2 * gaussianKernel (Fin.insertNth i t r') u v ∂P_U) -
          t ^ 2 * smoothedDensity P_U v (Fin.insertNth i t r') -
          2 * v * (t * (scoreFun P_U v (Fin.insertNth i t r') i *
            smoothedDensity P_U v (Fin.insertNth i t r'))) -
          v ^ 2 * (scoreFun P_U v (Fin.insertNth i t r') i ^ 2 *
            smoothedDensity P_U v (Fin.insertNth i t r')) := by ring
    rw [halg, hds]; dsimp only [g]; rw [hq_eq t]; ring
  have hi_t2 : Integrable
      (fun t : ℝ ↦ c * (t ^ 2 * ProbabilityTheory.gaussianSmoothedPDF μ₀ v t)) volume :=
    (((ProbabilityTheory.integrable_one_add_sq_mul_gaussianSmoothedPDF μ₀ hμ₀_2 hv).sub
      (ProbabilityTheory.integrable_gaussianSmoothedPDF μ₀ hv)).congr
      (ae_of_all volume fun t ↦ by dsimp; ring)).const_mul c
  have hi_td : Integrable
      (fun t : ℝ ↦ 2 * v * c * (t * deriv (ProbabilityTheory.gaussianSmoothedPDF μ₀ v) t))
      volume := (ProbabilityTheory.integrable_mul_deriv_gaussianSmoothedPDF μ₀ hμ₀_2 hv).const_mul _
  have h12 : Integrable (fun t : ℝ ↦
      (∫ u, (u i) ^ 2 * gaussianKernel (Fin.insertNth i t r') u v ∂P_U) -
        c * (t ^ 2 * ProbabilityTheory.gaussianSmoothedPDF μ₀ v t)) volume := ht_m2_int.sub hi_t2
  have h123 : Integrable (fun t : ℝ ↦
      ((∫ u, (u i) ^ 2 * gaussianKernel (Fin.insertNth i t r') u v ∂P_U) -
        c * (t ^ 2 * ProbabilityTheory.gaussianSmoothedPDF μ₀ v t)) -
      2 * v * c * (t * deriv (ProbabilityTheory.gaussianSmoothedPDF μ₀ v) t)) volume :=
    h12.sub hi_td
  refine ⟨hg_int, hh_slice ▸ h123.sub (hg_int.const_mul (v ^ 2)), ?_⟩
  rw [hh_slice, integral_sub h123 (hg_int.const_mul (v ^ 2)), integral_sub h12 hi_td,
    integral_sub ht_m2_int hi_t2, ht_m2_val, integral_const_mul, integral_const_mul,
    integral_const_mul, ProbabilityTheory.integral_sq_mul_gaussianSmoothedPDF μ₀ hμ₀_2 hv,
    ProbabilityTheory.integral_mul_deriv_gaussianSmoothedPDF_eq_neg_one μ₀ hμ₀_2 hv,
    mul_add, ← hμ₀_m2]; ring

private lemma coord_fisher_and_postVar_eq {m : ℕ} (P_U : Measure (Fin (m + 1) → ℝ))
    [IsProbabilityMeasure P_U]
    (hU : Integrable (fun u : Fin (m + 1) → ℝ ↦ ∑ i : Fin (m + 1), (u i) ^ 2) P_U)
    {v : ℝ} (hv : 0 < v) (i : Fin (m + 1)) :
    Integrable (fun r : Fin (m + 1) → ℝ ↦
      scoreFun P_U v r i ^ 2 * smoothedDensity P_U v r) volume ∧
    Integrable (fun r : Fin (m + 1) → ℝ ↦ ((∫ u, (u i) ^ 2 * gaussianKernel r u v ∂P_U) /
      smoothedDensity P_U v r - tweediePostMean P_U v r i ^ 2) * smoothedDensity P_U v r) volume ∧
    ∫ r : Fin (m + 1) → ℝ, ((∫ u, (u i) ^ 2 * gaussianKernel r u v ∂P_U) /
      smoothedDensity P_U v r - tweediePostMean P_U v r i ^ 2) * smoothedDensity P_U v r =
      v - v ^ 2 * ∫ r : Fin (m + 1) → ℝ, scoreFun P_U v r i ^ 2 * smoothedDensity P_U v r := by
  let g : (Fin (m + 1) → ℝ) → ℝ := fun r ↦ scoreFun P_U v r i ^ 2 * smoothedDensity P_U v r
  let h : (Fin (m + 1) → ℝ) → ℝ := fun r ↦ ((∫ u, (u i) ^ 2 * gaussianKernel r u v ∂P_U) /
    smoothedDensity P_U v r - tweediePostMean P_U v r i ^ 2) * smoothedDensity P_U v r
  have hg_cont : Continuous g :=
    ((continuous_scoreFun_coord P_U hv i).pow 2).mul (continuous_smoothedDensity P_U hv)
  have hh_cont : Continuous h :=
    (continuous_postVarCoord P_U hv i).mul (continuous_smoothedDensity P_U hv)
  have hg_nn : ∀ r, 0 ≤ g r := fun r ↦ mul_nonneg (sq_nonneg _) (smoothedDensity_nonneg P_U v r)
  have hh_nn : ∀ r, 0 ≤ h r := fun r ↦
    mul_nonneg (postVarCoord_nonneg P_U hv r i) (smoothedDensity_nonneg P_U v r)
  have hu_sq_int : Integrable (fun u : Fin (m + 1) → ℝ ↦ (u i) ^ 2) P_U := hU.mono'
    ((continuous_apply i).pow 2).measurable.aestronglyMeasurable (ae_of_all P_U fun u ↦
      (Real.norm_of_nonneg (sq_nonneg _)).trans_le
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (u j)) (Finset.mem_univ i)))
  let W : (Fin m → ℝ) → (Fin (m + 1) → ℝ) → ℝ := fun r' u ↦
    ∏ k : Fin m, ProbabilityTheory.gaussianPDFReal (u (i.succAbove k)) v.toNNReal (r' k)
  let c : (Fin m → ℝ) → ℝ := fun r' ↦ ∫ u, W r' u ∂P_U
  have hW_meas : Measurable (Function.uncurry W) := Finset.measurable_prod Finset.univ fun k _ ↦
    by simp only [ProbabilityTheory.gaussianPDFReal_def]; fun_prop
  have hW_int_prod : Integrable (Function.uncurry W) (volume.prod P_U) := by
    refine (MeasureTheory.integrable_prod_iff' hW_meas.aestronglyMeasurable).mpr
      ⟨ae_of_all P_U fun u ↦ integrable_pi_gaussianPDFReal u v i, ?_⟩
    rw [show (fun u : Fin (m + 1) → ℝ ↦ ∫ r' : Fin m → ℝ, ‖Function.uncurry W (r', u)‖) =
        fun _ ↦ 1 from funext fun u ↦ by dsimp only [Function.uncurry]; rw [integral_congr_ae
      (ae_of_all volume fun r' ↦ Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦
        ProbabilityTheory.gaussianPDFReal_nonneg _ _ _))]; exact integral_pi_gaussianPDFReal u hv i]
    exact integrable_const 1
  have hc_int : Integrable c volume := hW_int_prod.integral_prod_left
  have hc_integral : ∫ r' : Fin m → ℝ, c r' = 1 := by
    rw [MeasureTheory.integral_integral_swap hW_int_prod]; dsimp only [W]
    simp_rw [integral_pi_gaussianPDFReal _ hv i, integral_const, probReal_univ, one_smul]
  have hslice := fun r' : Fin m → ℝ ↦
    coord_slice_fisher_and_postVar_eq P_U hv i hu_sq_int W rfl hW_meas r'
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i).symm
  have hgm : AEStronglyMeasurable (fun r' : Fin m → ℝ ↦ ∫ t : ℝ, g (Fin.insertNth i t r'))
      volume := (hg_cont.measurable.comp
    e.measurable).stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
  have hhm : AEStronglyMeasurable (fun r' : Fin m → ℝ ↦ ∫ t : ℝ, h (Fin.insertNth i t r'))
      volume := (hh_cont.measurable.comp
    e.measurable).stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
  have hg_slice_int :
      Integrable (fun r' : Fin m → ℝ ↦ ∫ t : ℝ, g (Fin.insertNth i t r')) volume := by
    refine (hc_int.div_const v).mono' hgm (ae_of_all volume fun r' ↦ ?_)
    have hnn : 0 ≤ ∫ t : ℝ, g (Fin.insertNth i t r') := integral_nonneg fun t ↦ hg_nn _
    have hnn_h : 0 ≤ ∫ t : ℝ, h (Fin.insertNth i t r') := integral_nonneg fun t ↦ hh_nn _
    rw [Real.norm_of_nonneg hnn, le_div_iff₀ hv]
    have heq := (hslice r').2.2
    have hvS : v * ∫ t : ℝ, g (Fin.insertNth i t r') ≤ c r' := le_of_mul_le_mul_left
      (by nlinarith : v * (v * ∫ t : ℝ, g (Fin.insertNth i t r')) ≤ v * c r') hv
    linarith
  have hh_slice_int :
      Integrable (fun r' : Fin m → ℝ ↦ ∫ t : ℝ, h (Fin.insertNth i t r')) volume := by
    refine (hc_int.const_mul v).mono' hhm (ae_of_all volume fun r' ↦ ?_)
    have hnn : 0 ≤ ∫ t : ℝ, h (Fin.insertNth i t r') := integral_nonneg fun t ↦ hh_nn _
    have hnn_g : 0 ≤ ∫ t : ℝ, g (Fin.insertNth i t r') := integral_nonneg fun t ↦ hg_nn _
    rw [Real.norm_of_nonneg hnn]
    have heq := (hslice r').2.2
    have h0 : 0 ≤ v ^ 2 * ∫ t : ℝ, g (Fin.insertNth i t r') := mul_nonneg (sq_nonneg v) hnn_g
    linarith
  have he_mp : MeasurePreserving e (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i).symm
  have hg_prod_int : Integrable (fun p : ℝ × (Fin m → ℝ) ↦ g (Fin.insertNth i p.1 p.2))
      (volume.prod volume) := (MeasureTheory.integrable_prod_iff'
    (hg_cont.measurable.comp e.measurable).aestronglyMeasurable).mpr
    ⟨ae_of_all volume fun r' ↦ (hslice r').1, hg_slice_int.congr (ae_of_all volume fun r' ↦
      integral_congr_ae (ae_of_all volume fun t ↦ (Real.norm_of_nonneg (hg_nn _)).symm))⟩
  have hh_prod_int : Integrable (fun p : ℝ × (Fin m → ℝ) ↦ h (Fin.insertNth i p.1 p.2))
      (volume.prod volume) := (MeasureTheory.integrable_prod_iff'
    (hh_cont.measurable.comp e.measurable).aestronglyMeasurable).mpr
    ⟨ae_of_all volume fun r' ↦ (hslice r').2.1, hh_slice_int.congr (ae_of_all volume fun r' ↦
      integral_congr_ae (ae_of_all volume fun t ↦ (Real.norm_of_nonneg (hh_nn _)).symm))⟩
  refine ⟨(he_mp.integrable_comp_emb e.measurableEmbedding).mp hg_prod_int,
    (he_mp.integrable_comp_emb e.measurableEmbedding).mp hh_prod_int, ?_⟩
  rw [show ∫ r, h r = ∫ r' : Fin m → ℝ, ∫ t : ℝ, h (Fin.insertNth i t r') from by
      rw [← he_mp.integral_comp']; exact MeasureTheory.integral_prod_symm _ hh_prod_int,
    show ∫ r, g r = ∫ r' : Fin m → ℝ, ∫ t : ℝ, g (Fin.insertNth i t r') from by
      rw [← he_mp.integral_comp']; exact MeasureTheory.integral_prod_symm _ hg_prod_int,
    integral_congr_ae (ae_of_all volume fun r' ↦ (hslice r').2.2),
    integral_sub (hc_int.const_mul v) (hg_slice_int.const_mul (v ^ 2)),
    integral_const_mul, integral_const_mul, hc_integral, mul_one]

/-- **Multivariate expectation identity (Brown's identity in `ℝⁿ`)**: for `0 < n`, any
probability measure `P_U` on `Fin n → ℝ` with finite second moment
`∫ u, ∑ i, (u i)^2 ∂P_U < ∞`, and `0 < v`,
`E[tweediePostVar] / v = 1 - (v / n) * scalarFisherInfo P_U v`. -/
theorem expected_tweediePostVar_div_eq_sub_fisher {n : ℕ} (hn : 0 < n)
    (P_U : Measure (Fin n → ℝ)) [IsProbabilityMeasure P_U]
    (hU : Integrable (fun u : Fin n → ℝ ↦ ∑ i : Fin n, (u i) ^ 2) P_U)
    {v : ℝ} (hv : 0 < v) : (∫ r : Fin n → ℝ, tweediePostVar P_U v r * smoothedDensity P_U v r) / v =
      1 - (v / n) * scalarFisherInfo P_U v := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hcoord := fun i : Fin (m + 1) ↦ coord_fisher_and_postVar_eq P_U hU hv i
  have hfish_sum : scalarFisherInfo P_U v = ∑ i : Fin (m + 1),
      ∫ r : Fin (m + 1) → ℝ, scoreFun P_U v r i ^ 2 * smoothedDensity P_U v r := by
    rw [scalarFisherInfo_def, ← integral_finsetSum Finset.univ fun i _ ↦ (hcoord i).1]
    exact integral_congr_ae (ae_of_all volume fun r ↦ by dsimp only; rw [Finset.sum_mul])
  have hvar_sum : (∑ i : Fin (m + 1), ∫ r : Fin (m + 1) → ℝ, ((∫ u, (u i) ^ 2 * gaussianKernel r u v
      ∂P_U) / smoothedDensity P_U v r - tweediePostMean P_U v r i ^ 2) * smoothedDensity P_U v r) =
      (m + 1 : ℕ) * v - v ^ 2 * scalarFisherInfo P_U v := by
    simp_rw [fun i ↦ (hcoord i).2.2]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, ← hfish_sum]
  rw [show (∫ r : Fin (m + 1) → ℝ, tweediePostVar P_U v r * smoothedDensity P_U v r) =
      (∑ i : Fin (m + 1), ∫ r : Fin (m + 1) → ℝ, ((∫ u, (u i) ^ 2 * gaussianKernel r u v ∂P_U) /
        smoothedDensity P_U v r - tweediePostMean P_U v r i ^ 2) * smoothedDensity P_U v r) /
        (m + 1 : ℕ) from by
      rw [← integral_finsetSum Finset.univ fun i _ ↦ (hcoord i).2.1, ← integral_div]
      exact integral_congr_ae (ae_of_all volume fun r ↦ by
        dsimp only; rw [tweediePostVar_def, div_mul_eq_mul_div, Finset.sum_mul]), hvar_sum]
  have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  field_simp [hm_ne, hv.ne']

end MultivariateTweedieAndBrown

/-! ### 3. Universal Extrinsic Output & Expectation-Propagation Identities -/

section ExtrinsicOutputAndEP

/-- Universal SC-VAMP extrinsic mean
$\bm{x}_{\mathrm{out}} = (\bm{x}_{\mathrm{post}} - \alpha \bm{r}_{\mathrm{in}}) / (1 - \alpha)$. -/
noncomputable def extrinsicMean {n : ℕ} (xPost rIn : Fin n → ℝ) (α : ℝ) : Fin n → ℝ :=
  fun i ↦ (xPost i - α * rIn i) / (1 - α)

/-- Unfolding equation for `extrinsicMean`. -/
@[grind =] lemma extrinsicMean_def {n : ℕ} (xPost rIn : Fin n → ℝ) (α : ℝ) :
    extrinsicMean xPost rIn α = fun i ↦ (xPost i - α * rIn i) / (1 - α) := rfl

/-- Coordinate evaluation of `extrinsicMean`. -/
@[simp] lemma extrinsicMean_apply {n : ℕ} (xPost rIn : Fin n → ℝ) (α : ℝ) (i : Fin n) :
    extrinsicMean xPost rIn α i = (xPost i - α * rIn i) / (1 - α) := rfl

/-- Universal SC-VAMP extrinsic variance
$v_{\mathrm{out}} = (\alpha / (1 - \alpha)) v_{\mathrm{in}}$. -/
noncomputable def extrinsicVar (vIn α : ℝ) : ℝ := (α / (1 - α)) * vIn

/-- Unfolding equation for `extrinsicVar`. -/
@[grind =] lemma extrinsicVar_def (vIn α : ℝ) : extrinsicVar vIn α = (α / (1 - α)) * vIn := rfl

/-- Onsager variance-ratio coefficient $\alpha = v_{\mathrm{post}} / v_{\mathrm{in}}$. -/
noncomputable def onsagerCoeff (vPost vIn : ℝ) : ℝ := vPost / vIn

/-- Unfolding equation for `onsagerCoeff`. -/
@[grind =] lemma onsagerCoeff_def (vPost vIn : ℝ) : onsagerCoeff vPost vIn = vPost / vIn := rfl

/-- Clipped Onsager coefficient $\max(\epsilon, \min(1 - \epsilon, \alpha))$. -/
noncomputable def clipOnsager (α eps : ℝ) : ℝ := max eps (min (1 - eps) α)

/-- Unfolding equation for `clipOnsager`. -/
@[grind =] lemma clipOnsager_def (α eps : ℝ) : clipOnsager α eps = max eps (min (1 - eps) α) := rfl

/-- Strict positivity of `extrinsicVar` when `0 < vIn` and `α ∈ (0, 1)`. -/
theorem extrinsicVar_pos {vIn α : ℝ} (hv : 0 < vIn) (hα₀ : 0 < α) (hα₁ : α < 1) :
    0 < extrinsicVar vIn α := mul_pos (div_pos hα₀ (sub_pos.mpr hα₁)) hv

/-- Precision additivity for the universal extrinsic variance:
`(extrinsicVar vIn α)⁻¹ + vIn⁻¹ = (α * vIn)⁻¹`. -/
theorem inv_extrinsicVar_add_inv {vIn α : ℝ} (hv : vIn ≠ 0) (hα₀ : α ≠ 0) (hα₁ : α ≠ 1) :
    (extrinsicVar vIn α)⁻¹ + vIn⁻¹ = (α * vIn)⁻¹ := by
  have h1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα₁.symm; rw [extrinsicVar_def]; field_simp [hv, hα₀, h1]
  ring

/-- Precision-weighted mean additivity for the universal extrinsic mean:
`extrinsicMean xPost rIn α i / extrinsicVar vIn α + rIn i / vIn = xPost i / (α * vIn)`. -/
theorem extrinsicMean_div_add_div {n : ℕ} (xPost rIn : Fin n → ℝ) {vIn α : ℝ} (hv : vIn ≠ 0)
    (hα₀ : α ≠ 0) (hα₁ : α ≠ 1) (i : Fin n) : extrinsicMean xPost rIn α i / extrinsicVar vIn α +
      rIn i / vIn = xPost i / (α * vIn) := by
  have h1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα₁.symm
  rw [extrinsicMean_apply, extrinsicVar_def]; field_simp [hv, hα₀, h1]; ring

/-- **Expectation-propagation Gaussian product quadratic completion identity**:
`(x - rIn)^2 / vIn + (x - xOut)^2 / vOut = (x - xPost)^2 / vPost + (rIn - xOut)^2 / (vIn + vOut)`
for `xOut = (xPost - α * rIn) / (1 - α)`, `vOut = extrinsicVar vIn α`, `vPost = α * vIn`. -/
theorem gaussian_product_exponent_identity (x xPost rIn vIn α : ℝ) (hv : 0 < vIn) (hα₀ : 0 < α)
    (hα₁ : α < 1) : (x - rIn) ^ 2 / vIn + (x - (xPost - α * rIn) / (1 - α)) ^ 2 /
      extrinsicVar vIn α = (x - xPost) ^ 2 / (α * vIn) +
      (rIn - (xPost - α * rIn) / (1 - α)) ^ 2 / (vIn + extrinsicVar vIn α) := by
  have h1 : 1 - α ≠ 0 := (sub_pos.mpr hα₁).ne'
  rw [show vIn + extrinsicVar vIn α = vIn / (1 - α) from by
    rw [extrinsicVar_def]; field_simp [h1]; ring, extrinsicVar_def]
  field_simp [hv.ne', hα₀.ne', h1]; ring

/-- Clipped Onsager coefficient lies in `[eps, 1 - eps]` for `eps ≤ 1 / 2`. -/
theorem clipOnsager_mem_Icc (α : ℝ) {eps : ℝ} (h1 : eps ≤ 1 / 2) :
    clipOnsager α eps ∈ Set.Icc eps (1 - eps) :=
  clipOnsager_def α eps ▸ ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- Strict positivity of `clipOnsager` for `0 < eps`. -/
theorem clipOnsager_pos (α : ℝ) {eps : ℝ} (h0 : 0 < eps) : 0 < clipOnsager α eps :=
  h0.trans_le (le_max_left _ _)

/-- Strict upper bound `clipOnsager α eps < 1` for `0 < eps` and `eps < 1 / 2`. -/
theorem clipOnsager_lt_one (α : ℝ) {eps : ℝ} (h0 : 0 < eps) (h1 : eps < 1 / 2) :
    clipOnsager α eps < 1 := (clipOnsager_mem_Icc α h1.le).2.trans_lt (by linarith)

/-- Strict positivity of `1 - clipOnsager α eps` for `0 < eps` and `eps < 1 / 2`. -/
theorem one_sub_clipOnsager_pos (α : ℝ) {eps : ℝ} (h0 : 0 < eps) (h1 : eps < 1 / 2) :
    0 < 1 - clipOnsager α eps := sub_pos.mpr (clipOnsager_lt_one α h0 h1)

/-- `clipOnsager α eps = α` whenever `α ∈ [eps, 1 - eps]`. -/
theorem clipOnsager_eq_self {α eps : ℝ} (hα : α ∈ Set.Icc eps (1 - eps)) :
    clipOnsager α eps = α := by rw [clipOnsager_def, min_eq_right hα.2, max_eq_right hα.1]

end ExtrinsicOutputAndEP

/-! ### 4. Generic Kernel-Based 3-Module Tilted Distributions -/

section GenericTiltedModules

/-- Normalization partition function $Z_C(\bm{r}_x, \bm{r}_w)$ of the coupling module (Module C). -/
noncomputable def tiltedPartitionZC {N M : ℕ} (p_WX : (Fin N → ℝ) → (Fin M → ℝ) → ℝ) (v_x v_w : ℝ)
    (r_x : Fin N → ℝ) (r_w : Fin M → ℝ) : ℝ := ∫ p : (Fin N → ℝ) × (Fin M → ℝ), p_WX p.1 p.2 *
  gaussianKernel r_x p.1 v_x * gaussianKernel r_w p.2 v_w

/-- Unfolding equation for `tiltedPartitionZC`. -/
@[grind =] lemma tiltedPartitionZC_def {N M : ℕ} (p_WX : (Fin N → ℝ) → (Fin M → ℝ) → ℝ)
    (v_x v_w : ℝ) (r_x : Fin N → ℝ) (r_w : Fin M → ℝ) : tiltedPartitionZC p_WX v_x v_w r_x r_w =
  ∫ p : (Fin N → ℝ) × (Fin M → ℝ), p_WX p.1 p.2 * gaussianKernel r_x p.1 v_x *
    gaussianKernel r_w p.2 v_w := rfl

/-- Posterior mean $\mathbb{E}_{\tilde{p}^C}[\bm{x}]$ of the coupling module ($X$-side). -/
noncomputable def tiltedPostMeanCX {N M : ℕ} (p_WX : (Fin N → ℝ) → (Fin M → ℝ) → ℝ) (v_x v_w : ℝ)
    (r_x : Fin N → ℝ) (r_w : Fin M → ℝ) : Fin N → ℝ := fun i ↦ (∫ p : (Fin N → ℝ) × (Fin M → ℝ),
  p.1 i * p_WX p.1 p.2 * gaussianKernel r_x p.1 v_x * gaussianKernel r_w p.2 v_w) /
  tiltedPartitionZC p_WX v_x v_w r_x r_w

/-- Unfolding equation for `tiltedPostMeanCX`. -/
@[grind =] lemma tiltedPostMeanCX_def {N M : ℕ} (p_WX : (Fin N → ℝ) → (Fin M → ℝ) → ℝ) (v_x v_w : ℝ)
    (r_x : Fin N → ℝ) (r_w : Fin M → ℝ) : tiltedPostMeanCX p_WX v_x v_w r_x r_w = fun i ↦ (∫ p :
  (Fin N → ℝ) × (Fin M → ℝ), p.1 i * p_WX p.1 p.2 * gaussianKernel r_x p.1 v_x *
  gaussianKernel r_w p.2 v_w) / tiltedPartitionZC p_WX v_x v_w r_x r_w := rfl

/-- Coordinate evaluation of `tiltedPostMeanCX`. -/
@[simp] lemma tiltedPostMeanCX_apply {N M : ℕ} (p_WX : (Fin N → ℝ) → (Fin M → ℝ) → ℝ) (v_x v_w : ℝ)
    (r_x : Fin N → ℝ) (r_w : Fin M → ℝ) (i : Fin N) : tiltedPostMeanCX p_WX v_x v_w r_x r_w i =
  (∫ p : (Fin N → ℝ) × (Fin M → ℝ), p.1 i * p_WX p.1 p.2 * gaussianKernel r_x p.1 v_x *
    gaussianKernel r_w p.2 v_w) / tiltedPartitionZC p_WX v_x v_w r_x r_w := rfl

/-- Posterior mean $\mathbb{E}_{\tilde{p}^C}[\bm{w}]$ of the coupling module ($W$-side). -/
noncomputable def tiltedPostMeanCW {N M : ℕ} (p_WX : (Fin N → ℝ) → (Fin M → ℝ) → ℝ) (v_x v_w : ℝ)
    (r_x : Fin N → ℝ) (r_w : Fin M → ℝ) : Fin M → ℝ := fun m ↦ (∫ p : (Fin N → ℝ) × (Fin M → ℝ),
  p.2 m * p_WX p.1 p.2 * gaussianKernel r_x p.1 v_x * gaussianKernel r_w p.2 v_w) /
  tiltedPartitionZC p_WX v_x v_w r_x r_w

/-- Unfolding equation for `tiltedPostMeanCW`. -/
@[grind =] lemma tiltedPostMeanCW_def {N M : ℕ} (p_WX : (Fin N → ℝ) → (Fin M → ℝ) → ℝ) (v_x v_w : ℝ)
    (r_x : Fin N → ℝ) (r_w : Fin M → ℝ) : tiltedPostMeanCW p_WX v_x v_w r_x r_w = fun m ↦ (∫ p :
  (Fin N → ℝ) × (Fin M → ℝ), p.2 m * p_WX p.1 p.2 * gaussianKernel r_x p.1 v_x *
  gaussianKernel r_w p.2 v_w) / tiltedPartitionZC p_WX v_x v_w r_x r_w := rfl

/-- Coordinate evaluation of `tiltedPostMeanCW`. -/
@[simp] lemma tiltedPostMeanCW_apply {N M : ℕ} (p_WX : (Fin N → ℝ) → (Fin M → ℝ) → ℝ) (v_x v_w : ℝ)
    (r_x : Fin N → ℝ) (r_w : Fin M → ℝ) (m : Fin M) : tiltedPostMeanCW p_WX v_x v_w r_x r_w m =
  (∫ p : (Fin N → ℝ) × (Fin M → ℝ), p.2 m * p_WX p.1 p.2 * gaussianKernel r_x p.1 v_x *
    gaussianKernel r_w p.2 v_w) / tiltedPartitionZC p_WX v_x v_w r_x r_w := rfl

/-- **Tweedie's formula for Module C ($X$-side)**: for any nonnegative measurable coupling kernel
`p_WX` with integrable Gaussian envelope and `0 < tiltedPartitionZC p_WX v_x v_w r_x r_w`,
`tiltedPostMeanCX p_WX v_x v_w r_x r_w i = r_x i + v_x * ∂_{r_{x,i}} log Z_C(r_x, r_w)`. -/
theorem tiltedPostMeanCX_eq_tweedie {N M : ℕ} (p_WX : (Fin N → ℝ) → (Fin M → ℝ) → ℝ)
    (hp_meas : Measurable (Function.uncurry p_WX)) (hp_nn : ∀ x w, 0 ≤ p_WX x w) {v_x v_w : ℝ}
    (hv_x : 0 < v_x) (hv_w : 0 < v_w) (r_x : Fin N → ℝ) (r_w : Fin M → ℝ) (hp_int : Integrable
      (fun p : (Fin N → ℝ) × (Fin M → ℝ) ↦ p_WX p.1 p.2 * gaussianKernel r_x p.1 (2 * v_x) *
        gaussianKernel r_w p.2 v_w)) (hZ_pos : 0 < tiltedPartitionZC p_WX v_x v_w r_x r_w)
    (i : Fin N) : tiltedPostMeanCX p_WX v_x v_w r_x r_w i = r_x i + v_x * deriv (fun t ↦
      Real.log (tiltedPartitionZC p_WX v_x v_w (Function.update r_x i t) r_w)) (r_x i) := by
  let g : (Fin N → ℝ) × (Fin M → ℝ) → ℝ := fun p ↦ p_WX p.1 p.2 * gaussianKernel r_w p.2 v_w
  have hrw : ∀ t, tiltedPartitionZC p_WX v_x v_w (Function.update r_x i t) r_w = ∫ p, g p *
      gaussianKernel (Function.update r_x i t) p.1 v_x :=
    fun t ↦ integral_congr_ae (ae_of_all volume fun p ↦ by simp only [g]; ring)
  rw [tiltedPostMeanCX_apply, show (∫ p : (Fin N → ℝ) × (Fin M → ℝ), p.1 i * p_WX p.1 p.2 *
      gaussianKernel r_x p.1 v_x * gaussianKernel r_w p.2 v_w) = ∫ p, p.1 i * g p *
      gaussianKernel r_x p.1 v_x from integral_congr_ae (ae_of_all volume fun p ↦ by
      simp only [g]; ring), tiltedPartitionZC_def, show (∫ p : (Fin N → ℝ) × (Fin M → ℝ),
      p_WX p.1 p.2 * gaussianKernel r_x p.1 v_x * gaussianKernel r_w p.2 v_w) = ∫ p, g p *
      gaussianKernel r_x p.1 v_x from integral_congr_ae (ae_of_all volume fun p ↦ by
      simp only [g]; ring)]
  simp_rw [hrw]
  exact tweedie_master_identity volume Prod.fst measurable_fst g (hp_meas.mul
    ((continuous_gaussianKernel_right r_w hv_w).measurable.comp measurable_snd)) (fun p ↦
    mul_nonneg (hp_nn p.1 p.2) (gaussianKernel_nonneg _ _ _)) hv_x r_x (hp_int.congr
    (ae_of_all volume fun p ↦ by simp only [g]; ring))
    (hZ_pos.trans_eq (by simpa using hrw (r_x i))) i

/-- **Tweedie's formula for Module C ($W$-side)**: for any nonnegative measurable coupling kernel
`p_WX` with integrable Gaussian envelope and `0 < tiltedPartitionZC p_WX v_x v_w r_x r_w`,
`tiltedPostMeanCW p_WX v_x v_w r_x r_w m = r_w m + v_w * ∂_{r_{w,m}} log Z_C(r_x, r_w)`. -/
theorem tiltedPostMeanCW_eq_tweedie {N M : ℕ} (p_WX : (Fin N → ℝ) → (Fin M → ℝ) → ℝ)
    (hp_meas : Measurable (Function.uncurry p_WX)) (hp_nn : ∀ x w, 0 ≤ p_WX x w) {v_x v_w : ℝ}
    (hv_x : 0 < v_x) (hv_w : 0 < v_w) (r_x : Fin N → ℝ) (r_w : Fin M → ℝ) (hp_int : Integrable
      (fun p : (Fin N → ℝ) × (Fin M → ℝ) ↦ p_WX p.1 p.2 * gaussianKernel r_x p.1 v_x *
        gaussianKernel r_w p.2 (2 * v_w))) (hZ_pos : 0 < tiltedPartitionZC p_WX v_x v_w r_x r_w)
    (m : Fin M) : tiltedPostMeanCW p_WX v_x v_w r_x r_w m = r_w m + v_w * deriv (fun t ↦
      Real.log (tiltedPartitionZC p_WX v_x v_w r_x (Function.update r_w m t))) (r_w m) := by
  let g : (Fin N → ℝ) × (Fin M → ℝ) → ℝ := fun p ↦ p_WX p.1 p.2 * gaussianKernel r_x p.1 v_x
  rw [tiltedPostMeanCW_apply, show (∫ p : (Fin N → ℝ) × (Fin M → ℝ), p.2 m * p_WX p.1 p.2 *
      gaussianKernel r_x p.1 v_x * gaussianKernel r_w p.2 v_w) = ∫ p, p.2 m * g p *
      gaussianKernel r_w p.2 v_w from integral_congr_ae (ae_of_all volume fun p ↦ by
      simp only [g]; ring)]
  exact tweedie_master_identity volume Prod.snd measurable_snd g (hp_meas.mul
    ((continuous_gaussianKernel_right r_x hv_x).measurable.comp measurable_fst)) (fun p ↦
    mul_nonneg (hp_nn p.1 p.2) (gaussianKernel_nonneg _ _ _)) hv_w r_w hp_int hZ_pos m

/-- Normalization partition function $Z_A(\bm{r}_w, \bm{y})$ of the likelihood module (Module A). -/
noncomputable def tiltedPartitionZA {M : ℕ} {Y : Type*} (p_YW : (Fin M → ℝ) → Y → ℝ) (v_w : ℝ)
    (r_w : Fin M → ℝ) (y : Y) : ℝ := ∫ w : Fin M → ℝ, p_YW w y * gaussianKernel r_w w v_w

/-- Unfolding equation for `tiltedPartitionZA`. -/
@[grind =] lemma tiltedPartitionZA_def {M : ℕ} {Y : Type*} (p_YW : (Fin M → ℝ) → Y → ℝ) (v_w : ℝ)
    (r_w : Fin M → ℝ) (y : Y) : tiltedPartitionZA p_YW v_w r_w y =
  ∫ w : Fin M → ℝ, p_YW w y * gaussianKernel r_w w v_w := rfl

/-- Posterior mean $\mathbb{E}_{\tilde{p}^A}[\bm{w}]$ of the likelihood module (Module A). -/
noncomputable def tiltedPostMeanAW {M : ℕ} {Y : Type*} (p_YW : (Fin M → ℝ) → Y → ℝ) (v_w : ℝ)
    (r_w : Fin M → ℝ) (y : Y) : Fin M → ℝ := fun m ↦ (∫ w : Fin M → ℝ, w m * p_YW w y *
  gaussianKernel r_w w v_w) / tiltedPartitionZA p_YW v_w r_w y

/-- Unfolding equation for `tiltedPostMeanAW`. -/
@[grind =] lemma tiltedPostMeanAW_def {M : ℕ} {Y : Type*} (p_YW : (Fin M → ℝ) → Y → ℝ) (v_w : ℝ)
    (r_w : Fin M → ℝ) (y : Y) : tiltedPostMeanAW p_YW v_w r_w y = fun m ↦ (∫ w : Fin M → ℝ,
  w m * p_YW w y * gaussianKernel r_w w v_w) / tiltedPartitionZA p_YW v_w r_w y := rfl

/-- Coordinate evaluation of `tiltedPostMeanAW`. -/
@[simp] lemma tiltedPostMeanAW_apply {M : ℕ} {Y : Type*} (p_YW : (Fin M → ℝ) → Y → ℝ) (v_w : ℝ)
    (r_w : Fin M → ℝ) (y : Y) (m : Fin M) : tiltedPostMeanAW p_YW v_w r_w y m = (∫ w : Fin M → ℝ,
  w m * p_YW w y * gaussianKernel r_w w v_w) / tiltedPartitionZA p_YW v_w r_w y := rfl

/-- **Tweedie's formula for Module A (likelihood module)**: for any nonnegative measurable
likelihood kernel `p_YW` with integrable Gaussian envelope and
`0 < tiltedPartitionZA p_YW v_w r_w y`,
`tiltedPostMeanAW p_YW v_w r_w y m = r_w m + v_w * ∂_{r_{w,m}} log Z_A(r_w, y)`. -/
theorem tiltedPostMeanAW_eq_tweedie {M : ℕ} {Y : Type*} (p_YW : (Fin M → ℝ) → Y → ℝ) (y : Y)
    (hp_meas : Measurable (fun w ↦ p_YW w y)) (hp_nn : ∀ w, 0 ≤ p_YW w y) {v_w : ℝ}
    (hv_w : 0 < v_w) (r_w : Fin M → ℝ) (hp_int : Integrable (fun w : Fin M → ℝ ↦ p_YW w y *
      gaussianKernel r_w w (2 * v_w))) (hZ_pos : 0 < tiltedPartitionZA p_YW v_w r_w y)
    (m : Fin M) : tiltedPostMeanAW p_YW v_w r_w y m = r_w m + v_w * deriv (fun t ↦
      Real.log (tiltedPartitionZA p_YW v_w (Function.update r_w m t) y)) (r_w m) := by
  simpa [tiltedPostMeanAW_apply, tiltedPartitionZA_def] using tweedie_master_identity volume id
    measurable_id (fun w ↦ p_YW w y) hp_meas hp_nn hv_w r_w hp_int hZ_pos m

private lemma integrable_gaussianKernel_volume {n : ℕ} (r : Fin n → ℝ) {v : ℝ} (hv : 0 < v) :
    Integrable (fun u : Fin n → ℝ ↦ gaussianKernel r u v) volume :=
  (MeasureTheory.Integrable.fintype_prod fun i : Fin n ↦
    ProbabilityTheory.integrable_gaussianPDFReal (r i) v.toNNReal).congr
    (ae_of_all volume fun u ↦ Finset.prod_congr rfl fun i _ ↦
      (gaussianPDFReal_symm hv (u i) (r i)).symm)

/-- Bounded-likelihood corollary of `tiltedPostMeanAW_eq_tweedie`: any nonnegative measurable
bounded likelihood kernel `p_YW · y ≤ B` automatically satisfies the Gaussian-envelope
integrability hypothesis. -/
theorem tiltedPostMeanAW_eq_tweedie_of_bdd {M : ℕ} {Y : Type*} (p_YW : (Fin M → ℝ) → Y → ℝ)
    (y : Y) (hp_meas : Measurable (fun w ↦ p_YW w y)) (hp_nn : ∀ w, 0 ≤ p_YW w y) {B : ℝ}
    (hp_bdd : ∀ w, p_YW w y ≤ B) {v_w : ℝ} (hv_w : 0 < v_w) (r_w : Fin M → ℝ)
    (hZ_pos : 0 < tiltedPartitionZA p_YW v_w r_w y) (m : Fin M) : tiltedPostMeanAW p_YW v_w r_w
      y m = r_w m + v_w * deriv (fun t ↦ Real.log (tiltedPartitionZA p_YW v_w
      (Function.update r_w m t) y)) (r_w m) :=
  tiltedPostMeanAW_eq_tweedie p_YW y hp_meas hp_nn hv_w r_w
    (((integrable_gaussianKernel_volume r_w (by positivity)).const_mul B).mono' (hp_meas.mul
      (continuous_gaussianKernel_right r_w (by positivity)).measurable).aestronglyMeasurable
      (ae_of_all volume fun w ↦ (Real.norm_of_nonneg (mul_nonneg (hp_nn w)
        (gaussianKernel_nonneg _ _ _))).trans_le (mul_le_mul_of_nonneg_right (hp_bdd w)
        (gaussianKernel_nonneg _ _ _)))) hZ_pos m

end GenericTiltedModules

end Papers.arxiv_2604_19061
