module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pipi Hu, "Drifting to Boltzmann:
   Million-Fold Acceleration in Boltzmann Sampling with Force-Guided Drifting", arXiv:2603.05527
   (v1), https://arxiv.org/abs/2603.05527. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_05527.ForceGuidedMethods
public import Papers.arxiv_2603_05527.DriftingScoreIdentity

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.Density

/-!
# Equilibrium Analysis of Force-Guided Drifting Fields

Formalizes Section 4 of Pipi Hu, *Drifting to Boltzmann: Million-Fold Acceleration in Boltzmann
Sampling with Force-Guided Drifting* (`arXiv:2603.05527v1`) under standard Lean axioms.

## Main declarations

- **Gaussian Convolution Injectivity**: `gaussianConvolution_injective`.
- **Equilibrium Shift (`prop:equilibrium`, Part (a))**:
  `forceSubstitutedDriftingField_at_data`, `exists_forceSubstitutedDriftingField_at_data_ne_zero`.
- **Exact Equilibrium at the Boltzmann Target (`prop:equilibrium`, Part (b))**:
  `forceSubstitutedDriftingField_at_boltzmann_eq_zero_of_eq`,
  `forceSubstitutedDriftingField_at_boltzmann_eq_zero_iff_kernelForceAvg_eq`,
  `hasGradientAt_quadratic`, `molecularForce_quadratic`,
  `equilibrium_at_boltzmann_iff_of_quadratic`, `equilibrium_at_boltzmann_iff_of_harmonic`,
  `equilibrium_at_boltzmann_iff_of_strictAnti_force_monotone_ratio`,
  `empirical_forceSubstituted_equilibrium_counterexample`.
- **Tilted Target Distribution (`rem:approx-equilibrium`)**:
  `tiltedBoltzmannDensity`, `tiltedBoltzmannDensity_zero`, `tiltedBoltzmannDensity_one`,
  `energyReweightedPopulationAttraction_eq_tiltedAttraction`.
- **Broken Anti-Symmetry of Force Alignment (`rem:antisymmetry`)**:
  `forceAlignedDriftingField_not_antisymm`.

## Source correspondence

- `sec:theory`, `sec:equilibrium`: Proposition `prop:equilibrium` (Parts (a) and (b), including
  non-degenerate quadratic potentials, 1D strictly decreasing force fields with monotone
  likelihood ratios, and a 4-point empirical counterexample showing structural force hypotheses
  are required), Remark `rem:approx-equilibrium`, and Remark `rem:antisymmetry`.

## Source notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_05527

open Filter MeasureTheory
open scoped Topology InnerProductSpace

private abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

section GaussianConvolutionInjectivity

private lemma fourierIntegral_gaussian_1d_ne_zero {τ : ℝ} (hτ : τ ≠ 0) (ξ : ℝ) :
    (∫ t : ℝ, Complex.exp (((ξ * t : ℝ) : ℂ) * Complex.I) *
      (Real.exp (-t ^ 2 / (2 * τ ^ 2)) : ℂ)) ≠ 0 := by
  let b : ℂ := ((2 * τ ^ 2)⁻¹ : ℝ)
  have hb_re : 0 < b.re := by simp only [b, Complex.ofReal_re]; positivity
  have hb_ne : b ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hb_re; exact lt_irrefl 0 hb_re
  have hfn : (fun t : ℝ ↦ Complex.exp (((ξ * t : ℝ) : ℂ) * Complex.I) *
      (Real.exp (-t ^ 2 / (2 * τ ^ 2)) : ℂ)) =
      fun t : ℝ ↦ Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) *
        Complex.exp (-b * (t : ℂ) ^ 2) := funext fun t ↦ by
    rw [Complex.ofReal_exp]; congr 1
    · congr 1; push_cast; ring
    · congr 1; simp only [b]; push_cast; ring
  rw [hfn, fourierIntegral_gaussian hb_re (ξ : ℂ)]
  refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
  rw [Ne, Complex.cpow_eq_zero_iff]; rintro ⟨hdiv, _⟩
  exact div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hb_ne hdiv

private lemma integrable_gaussian_1d {τ : ℝ} (hτ : τ ≠ 0) :
    Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2 / (2 * τ ^ 2))) volume := by
  rw [show (fun t : ℝ ↦ Real.exp (-t ^ 2 / (2 * τ ^ 2))) =
    fun t : ℝ ↦ Real.exp (-(2 * τ ^ 2)⁻¹ * t ^ 2) from funext fun _ ↦ by ring_nf]
  exact integrable_exp_neg_mul_sq (by positivity)

private lemma gaussianKernel_zero_eq_prod {d : ℕ} (τ : ℝ) (x : Fin d → ℝ) :
    gaussianKernel τ (0 : Vec d) (WithLp.toLp 2 x) =
      ∏ i : Fin d, Real.exp (-(x i) ^ 2 / (2 * τ ^ 2)) := by
  rw [gaussianKernel_def, zero_sub, norm_neg, PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_neg_distrib,
    Real.exp_sum]

private lemma integrable_gaussianKernel_zero {d : ℕ} {τ : ℝ} (hτ : τ ≠ 0) :
    Integrable (fun z : Vec d ↦ gaussianKernel τ 0 z) volume := by
  have hΦ := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
  rw [← hΦ.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  simp only [MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp, gaussianKernel_zero_eq_prod τ]
  rw [show (volume : Measure (Fin d → ℝ)) = Measure.pi (fun _ : Fin d ↦ volume) from volume_pi]
  exact Integrable.fintype_prod fun _ : Fin d ↦ integrable_gaussian_1d hτ

private lemma integral_gaussianKernel_zero_pos {d : ℕ} {τ : ℝ} (hτ : τ ≠ 0) :
    0 < ∫ z : Vec d, gaussianKernel τ 0 z := by
  have hΦ := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
  rw [← hΦ.integral_comp']; simp only [MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp]
  have hint0 : Integrable (fun u : Fin d → ℝ ↦ gaussianKernel τ 0 (WithLp.toLp 2 u)) volume := by
    simpa only [MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp, Function.comp_def] using
      (hΦ.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding).mpr
        (integrable_gaussianKernel_zero hτ)
  have hpos : ∀ u : Fin d → ℝ, 0 < gaussianKernel τ 0 (WithLp.toLp 2 u) :=
    fun _ ↦ gaussianKernel_pos τ 0 _
  rw [integral_pos_iff_support_of_nonneg (fun u ↦ (hpos u).le) hint0,
    Function.support_eq_univ fun u ↦ (hpos u).ne']
  exact Measure.measure_univ_pos.mpr (NeZero.ne _)

private lemma charFunDual_gaussianKernel_zero_ne_zero {d : ℕ} {τ : ℝ} (hτ : τ ≠ 0)
    (L : StrongDual ℝ (Vec d)) :
    (∫ z : Vec d, Complex.exp ((L z : ℂ) * Complex.I) * (gaussianKernel τ 0 z : ℂ)) ≠ 0 := by
  have hΦ := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
  rw [← hΦ.integral_comp']; simp only [MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp]
  let ξ : Fin d → ℝ := fun i ↦ L (EuclideanSpace.single i 1)
  have hfn : (fun x : Fin d → ℝ ↦ Complex.exp ((L (WithLp.toLp 2 x) : ℂ) * Complex.I) *
      (gaussianKernel τ 0 (WithLp.toLp 2 x) : ℂ)) =
      fun x : Fin d → ℝ ↦ ∏ i : Fin d, (Complex.exp (((ξ i * x i : ℝ) : ℂ) * Complex.I) *
        (Real.exp (-(x i) ^ 2 / (2 * τ ^ 2)) : ℂ)) := funext fun x ↦ by
    have hL : L (WithLp.toLp 2 x) = ∑ i : Fin d, ξ i * x i := by
      conv_lhs => rw [eq_sum_single (WithLp.toLp 2 x)]
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    rw [hL, gaussianKernel_zero_eq_prod τ x]; push_cast
    rw [Finset.sum_mul, Complex.exp_sum, ← Finset.prod_mul_distrib]
  rw [hfn, show (volume : Measure (Fin d → ℝ)) = Measure.pi (fun _ : Fin d ↦ volume) from volume_pi,
    MeasureTheory.integral_fintype_prod_eq_prod (f := fun (i : Fin d) (t : ℝ) ↦
      Complex.exp (((ξ i * t : ℝ) : ℂ) * Complex.I) * (Real.exp (-t ^ 2 / (2 * τ ^ 2)) : ℂ))]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ fourierIntegral_gaussian_1d_ne_zero hτ (ξ i)

private lemma gaussianKernel_sub_eq_zero_left {E : Type*} [NormedAddCommGroup E]
    (τ : ℝ) (x y : E) : gaussianKernel τ x y = gaussianKernel τ 0 (x - y) := by
  simp only [gaussianKernel_def, zero_sub, norm_neg]

private lemma gaussianKernel_le_one {E : Type*} [NormedAddCommGroup E] (τ : ℝ) (x y : E) :
    gaussianKernel τ x y ≤ 1 := by
  rw [gaussianKernel_def, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

private lemma continuous_gaussianKernel {E : Type*} [NormedAddCommGroup E] (τ : ℝ) :
    Continuous (fun p : E × E ↦ gaussianKernel τ p.1 p.2) :=
  Real.continuous_exp.comp
    (((continuous_fst.sub continuous_snd).norm.pow 2).neg.div_const (2 * τ ^ 2))

private lemma continuous_gaussianKernel_left {E : Type*} [NormedAddCommGroup E] (τ : ℝ) (x : E) :
    Continuous (gaussianKernel τ x) :=
  (continuous_gaussianKernel τ).comp (continuous_const.prodMk continuous_id)

private lemma integrable_prod_mul_gaussianKernel {d : ℕ} {τ : ℝ} (hτ : τ ≠ 0)
    {f : Vec d → ℝ} (hf_cont : Continuous f) (hf_nn : ∀ y, 0 ≤ f y) (hf_int : Integrable f volume) :
    Integrable (fun p : Vec d × Vec d ↦ f p.2 * gaussianKernel τ p.1 p.2)
      (volume.prod volume) := by
  rw [← integrable_swap_iff]; dsimp only [Function.comp_def, Prod.swap]
  have hswap_cont : Continuous (fun p : Vec d × Vec d ↦ f p.1 * gaussianKernel τ p.2 p.1) :=
    (hf_cont.comp continuous_fst).mul ((continuous_gaussianKernel τ).comp continuous_swap)
  rw [integrable_prod_iff hswap_cont.aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun y ↦ ?_, ?_⟩
  · dsimp only; rw [show (fun x : Vec d ↦ f y * gaussianKernel τ x y) =
      fun x ↦ f y * gaussianKernel τ 0 (x - y) from funext fun _ ↦ by
        rw [gaussianKernel_sub_eq_zero_left]]
    exact ((integrable_gaussianKernel_zero hτ).comp_sub_right y).const_mul (f y)
  · rw [show (fun y : Vec d ↦ ∫ x : Vec d, ‖f y * gaussianKernel τ x y‖) =
      fun y ↦ (∫ z : Vec d, gaussianKernel τ 0 z) * f y from funext fun y ↦ by
        rw [show (fun x : Vec d ↦ ‖f y * gaussianKernel τ x y‖) =
          fun x ↦ f y * gaussianKernel τ 0 (x - y) from funext fun x ↦ by
            rw [norm_mul, Real.norm_of_nonneg (hf_nn y),
              Real.norm_of_nonneg (gaussianKernel_pos τ x y).le, gaussianKernel_sub_eq_zero_left],
          integral_const_mul, integral_sub_right_eq_self (fun x ↦ gaussianKernel τ 0 x) y,
          mul_comm]]
    exact hf_int.const_mul _

private lemma not_pos_of_withDensity_pos_eq_neg {d : ℕ}
    {h : Vec d → ℝ} (hh_cont : Continuous h) (hh_int : Integrable h volume)
    (hμ : (volume.withDensity fun y ↦ ENNReal.ofReal (max (h y) 0)) =
      volume.withDensity fun y ↦ ENNReal.ofReal (max (-h y) 0))
    (x₀ : Vec d) : ¬ 0 < h x₀ := by
  intro hpos
  obtain ⟨r, hr_pos, hr_ball⟩ :=
    Metric.continuousAt_iff.mp hh_cont.continuousAt (h x₀ / 2) (half_pos hpos)
  have hball_pos : ∀ y ∈ Metric.ball x₀ r, 0 < h y := fun y hy ↦ by
    have hd := Real.dist_eq (h y) (h x₀) ▸ hr_ball hy; linarith [(abs_lt.mp hd).1]
  let φ : Vec d → ℝ := fun y ↦ max (r - dist y x₀) 0
  have hφ_cont : Continuous φ :=
    (continuous_const.sub (continuous_dist.comp (continuous_id.prodMk continuous_const))).max
      continuous_const
  have hφ_nn : ∀ y, 0 ≤ φ y := fun _ ↦ le_max_right _ _
  have hφ_le : ∀ y, φ y ≤ r :=
    fun y ↦ max_le (by linarith [show 0 ≤ dist y x₀ from dist_nonneg]) hr_pos.le
  have hφ_zero : ∀ y, y ∉ Metric.ball x₀ r → φ y = 0 := fun y hy ↦ by
    rw [Metric.mem_ball, not_lt] at hy
    exact max_eq_right (sub_nonpos.mpr hy)
  have hwith (ρ : Vec d → ℝ) (hρ_cont : Continuous ρ) (hρ_nn : ∀ y, 0 ≤ ρ y) :
      ∫ y, (φ y : ℂ) ∂(volume.withDensity fun y ↦ ENNReal.ofReal (ρ y)) =
        ∫ y, ρ y • (φ y : ℂ) :=
    TauCeti.Probability.integral_withDensity_ofReal hρ_cont.aemeasurable
      (Eventually.of_forall hρ_nn) _
  have hint_eq := congr_arg (fun μ : Measure (Vec d) ↦ ∫ y, (φ y : ℂ) ∂μ) hμ
  rw [hwith (fun y ↦ max (h y) 0) (hh_cont.max continuous_const) (fun _ ↦ le_max_right _ _),
    hwith (fun y ↦ max (-h y) 0) (hh_cont.neg.max continuous_const)
      (fun _ ↦ le_max_right _ _)] at hint_eq
  have hlhs : (∫ y, max (h y) 0 • (φ y : ℂ)) = ↑(∫ y, h y * φ y) := by
    have hre : (∫ y, ((h y * φ y : ℝ) : ℂ)) = ↑(∫ y, h y * φ y) := integral_ofReal (𝕜 := ℂ)
    rw [← hre]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    change max (h y) 0 • (φ y : ℂ) = ↑(h y * φ y)
    rw [Complex.real_smul, ← Complex.ofReal_mul]
    congr 1
    by_cases hy : y ∈ Metric.ball x₀ r
    · rw [max_eq_left (hball_pos y hy).le]
    · rw [hφ_zero y hy, mul_zero, mul_zero]
  have hrhs : (∫ y, max (-h y) 0 • (φ y : ℂ)) = 0 := by
    rw [show (fun y ↦ max (-h y) 0 • (φ y : ℂ)) = fun _ ↦ (0 : ℂ) from funext fun y ↦ ?_,
      integral_zero]
    by_cases hy : y ∈ Metric.ball x₀ r
    · rw [max_eq_right (neg_nonpos.mpr (hball_pos y hy).le), zero_smul]
    · rw [hφ_zero y hy, Complex.ofReal_zero, smul_zero]
  rw [hlhs, hrhs] at hint_eq
  have hg_int_zero : ∫ y, h y * φ y = 0 := by
    have hre := congr_arg Complex.re hint_eq
    rw [Complex.ofReal_re, Complex.zero_re] at hre
    exact hre
  have hg_nn : 0 ≤ fun y ↦ h y * φ y := fun y ↦ by
    change 0 ≤ h y * φ y
    by_cases hy : y ∈ Metric.ball x₀ r
    · exact mul_nonneg (hball_pos y hy).le (hφ_nn y)
    · simp [hφ_zero y hy]
  have hg_int : Integrable (fun y ↦ h y * φ y) volume := by
    refine (hh_int.norm.const_mul r).mono'
      (hh_cont.mul hφ_cont).aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (hφ_nn y), mul_comm r]
    exact mul_le_mul_of_nonneg_left (hφ_le y) (norm_nonneg _)
  have hg_ae : (fun y ↦ h y * φ y) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg hg_nn hg_int).mp hg_int_zero
  have hg_eq : (fun y ↦ h y * φ y) = 0 :=
    (Continuous.ae_eq_iff_eq volume (hh_cont.mul hφ_cont) continuous_const).mp hg_ae
  have h0 : h x₀ * φ x₀ = 0 := congr_fun hg_eq x₀
  have hφ_self : φ x₀ = r := by
    dsimp [φ]; rw [dist_self, sub_zero, max_eq_left hr_pos.le]
  rw [hφ_self] at h0
  exact (mul_pos hpos hr_pos).ne' h0

/-- **Gaussian convolution injectivity**: for `τ ≠ 0` and a continuous integrable function
`g : EuclideanSpace ℝ (Fin d) → ℝ`, if `∀ x, ∫ y, gaussianKernel τ x y * g y = 0`, then `g = 0`. -/
theorem gaussianConvolution_injective {d : ℕ} {τ : ℝ} (hτ : τ ≠ 0)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_cont : Continuous g) (hg_int : Integrable g volume)
    (hconv : ∀ x, ∫ y, gaussianKernel τ x y * g y = 0) : g = 0 := by
  have hk_cont := continuous_gaussianKernel (E := Vec d) τ
  have hchar_zero : ∀ L : StrongDual ℝ (Vec d),
      ∫ y : Vec d, Complex.exp ((L y : ℂ) * Complex.I) * (g y : ℂ) = 0 := fun L ↦ by
    let H : Vec d × Vec d → ℂ := fun p ↦
      Complex.exp ((L p.1 : ℂ) * Complex.I) * (gaussianKernel τ p.1 p.2 : ℂ) * (g p.2 : ℂ)
    have hH_cont : Continuous H :=
      ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (L.continuous.comp continuous_fst)).mul continuous_const)).mul
        (Complex.continuous_ofReal.comp hk_cont)).mul
        (Complex.continuous_ofReal.comp (hg_cont.comp continuous_snd))
    have hH_int : Integrable H (volume.prod volume) := by
      rw [integrable_prod_iff hH_cont.aestronglyMeasurable]
      refine ⟨Eventually.of_forall fun x ↦ ?_, ?_⟩
      · refine (hg_int.norm.bdd_mul (continuous_gaussianKernel_left τ x).aestronglyMeasurable
          (Eventually.of_forall fun y ↦ by
            rw [Real.norm_of_nonneg (gaussianKernel_pos τ x y).le]
            exact gaussianKernel_le_one τ x y)).mono'
          (hH_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
          (Eventually.of_forall fun y ↦ ?_)
        simp only [H, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (gaussianKernel_pos τ x y).le, le_refl]
      · rw [show (fun x : Vec d ↦ ∫ y : Vec d, ‖H (x, y)‖) =
            fun x ↦ ∫ y, ‖g y‖ * gaussianKernel τ x y from funext fun x ↦
          integral_congr_ae (Eventually.of_forall fun y ↦ by
            simp only [H, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
              Real.norm_of_nonneg (gaussianKernel_pos τ x y).le]; rw [mul_comm])]
        exact (integrable_prod_mul_gaussianKernel hτ hg_cont.norm
          (fun _ ↦ norm_nonneg _) hg_int.norm).integral_prod_left
    have hleft : ∫ p : Vec d × Vec d, H p ∂volume.prod volume = 0 := by
      rw [integral_prod _ hH_int]
      have hinner (x : Vec d) : ∫ y : Vec d, H (x, y) = 0 := by
        have hre : (∫ a : Vec d, ((gaussianKernel τ x a * g a : ℝ) : ℂ)) =
            ↑(∫ a : Vec d, gaussianKernel τ x a * g a) := integral_ofReal (𝕜 := ℂ)
        rw [show (fun y : Vec d ↦ H (x, y)) = fun y ↦
          Complex.exp ((L x : ℂ) * Complex.I) * ((gaussianKernel τ x y * g y : ℝ) : ℂ)
          from funext fun _ ↦ by simp only [H, Complex.ofReal_mul, mul_assoc],
          integral_const_mul, hre, hconv x, Complex.ofReal_zero, mul_zero]
      simp_rw [hinner, integral_zero]
    have hright : ∫ p : Vec d × Vec d, H p ∂volume.prod volume =
        (∫ z : Vec d, Complex.exp ((L z : ℂ) * Complex.I) * (gaussianKernel τ 0 z : ℂ)) *
          ∫ y : Vec d, Complex.exp ((L y : ℂ) * Complex.I) * (g y : ℂ) := by
      rw [integral_prod_symm _ hH_int]
      have hinner (y : Vec d) : ∫ x : Vec d, H (x, y) =
          (∫ z : Vec d, Complex.exp ((L z : ℂ) * Complex.I) * (gaussianKernel τ 0 z : ℂ)) *
            (Complex.exp ((L y : ℂ) * Complex.I) * (g y : ℂ)) := by
        change ∫ x : Vec d, (Complex.exp ((L x : ℂ) * Complex.I) * (gaussianKernel τ x y : ℂ)) *
          (g y : ℂ) = _
        rw [integral_mul_const, ← integral_add_right_eq_self
          (fun x : Vec d ↦ Complex.exp ((L x : ℂ) * Complex.I) * (gaussianKernel τ x y : ℂ)) y,
          show (fun x : Vec d ↦ Complex.exp ((L (x + y) : ℂ) * Complex.I) *
            (gaussianKernel τ (x + y) y : ℂ)) =
          fun x ↦ (Complex.exp ((L x : ℂ) * Complex.I) * (gaussianKernel τ 0 x : ℂ)) *
            Complex.exp ((L y : ℂ) * Complex.I) from funext fun x ↦ by
              rw [map_add, Complex.ofReal_add, add_mul, Complex.exp_add,
                gaussianKernel_sub_eq_zero_left, add_sub_cancel_right]; ring,
          integral_mul_const, mul_assoc]
      simp_rw [hinner, integral_const_mul]
    rw [hright] at hleft
    exact (mul_eq_zero.mp hleft).resolve_left (charFunDual_gaussianKernel_zero_ne_zero hτ L)
  let μPos : Measure (Vec d) := volume.withDensity fun y ↦ ENNReal.ofReal (max (g y) 0)
  let μNeg : Measure (Vec d) := volume.withDensity fun y ↦ ENNReal.ofReal (max (-g y) 0)
  have : IsFiniteMeasure μPos :=
    isFiniteMeasure_withDensity_ofReal hg_int.pos_part.hasFiniteIntegral
  have : IsFiniteMeasure μNeg :=
    isFiniteMeasure_withDensity_ofReal hg_int.neg_part.hasFiniteIntegral
  have hμ_eq : μPos = μNeg := by
    refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
    have hexp_cont : Continuous (fun y : Vec d ↦ Complex.exp ((L y : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp L.continuous).mul continuous_const)
    have hsmul_int (h : Vec d → ℝ) (hh : Integrable h volume) :
        Integrable (fun y : Vec d ↦ h y • Complex.exp ((L y : ℂ) * Complex.I)) volume := by
      rw [show (fun y : Vec d ↦ h y • Complex.exp ((L y : ℂ) * Complex.I)) =
        fun y ↦ Complex.exp ((L y : ℂ) * Complex.I) * (h y : ℂ)
        from funext fun _ ↦ by rw [Complex.real_smul, mul_comm]]
      exact (Integrable.ofReal hh).bdd_mul hexp_cont.aestronglyMeasurable
        (Eventually.of_forall fun _ ↦ by rw [Complex.norm_exp_ofReal_mul_I])
    have hchar (h : Vec d → ℝ) (hh_cont : Continuous h) (hh_nn : ∀ y, 0 ≤ h y) :
        charFunDual (volume.withDensity fun y ↦ ENNReal.ofReal (h y)) L =
          ∫ y, h y • Complex.exp ((L y : ℂ) * Complex.I) := by
      rw [charFunDual_apply]
      exact TauCeti.Probability.integral_withDensity_ofReal hh_cont.aemeasurable
        (Eventually.of_forall hh_nn) _
    dsimp only [μPos, μNeg]
    rw [hchar (fun y ↦ max (g y) 0) (hg_cont.max continuous_const) (fun _ ↦ le_max_right _ _),
      hchar (fun y ↦ max (-g y) 0) (hg_cont.neg.max continuous_const) (fun _ ↦ le_max_right _ _),
      ← sub_eq_zero, ← integral_sub (hsmul_int _ hg_int.pos_part) (hsmul_int _ hg_int.neg_part),
      show (fun y : Vec d ↦ max (g y) 0 • Complex.exp ((L y : ℂ) * Complex.I) -
        max (-g y) 0 • Complex.exp ((L y : ℂ) * Complex.I)) =
      fun y ↦ Complex.exp ((L y : ℂ) * Complex.I) * (g y : ℂ) from funext fun y ↦ by
        have hsub : max (g y) 0 - max (-g y) 0 = g y := by
          rcases le_total 0 (g y) with h | h <;> simp [h, neg_nonneg.mpr, neg_nonpos.mpr]
        rw [Complex.real_smul, Complex.real_smul, ← sub_mul, ← Complex.ofReal_sub, hsub, mul_comm]]
    exact hchar_zero L
  ext x₀; rcases lt_trichotomy (g x₀) 0 with hlt | heq | hgt
  · have hμ_neg : (volume.withDensity fun y ↦ ENNReal.ofReal (max (-g y) 0)) =
        volume.withDensity fun y ↦ ENNReal.ofReal (max (-(-g y)) 0) := by
      simpa only [neg_neg] using hμ_eq.symm
    exact absurd (neg_pos.mpr hlt)
      (not_pos_of_withDensity_pos_eq_neg hg_cont.neg hg_int.neg hμ_neg x₀)
  · exact heq
  · exact absurd hgt (not_pos_of_withDensity_pos_eq_neg hg_cont hg_int hμ_eq x₀)

end GaussianConvolutionInjectivity

section EquilibriumAnalysis

/-- **Proposition 4.1(a), evaluation at `q = p_data`** (`prop:equilibrium`): when `q = p_data`,
the force-substituted drifting field reduces to `τ²` times the Boltzmann correction expectation. -/
theorem forceSubstitutedDriftingField_at_data {d : ℕ}
    {p_data U : EuclideanSpace ℝ (Fin d) → ℝ} {kBT Z τ : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hτ : τ ≠ 0) (hU : Differentiable ℝ U) (hZ : 0 < Z) (hp : Differentiable ℝ p_data)
    (hp_nonneg : ∀ y, 0 ≤ p_data y) (hKp : kernelPartition (gaussianKernel τ) p_data x ≠ 0)
    (hbot : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)), Tendsto (fun t : ℝ ↦
      (p_data * gaussianKernel τ x) (WithLp.toLp 2 (Function.update (WithLp.ofLp y) i t)))
      atBot (𝓝 0))
    (htop : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)), Tendsto (fun t : ℝ ↦
      (p_data * gaussianKernel τ x) (WithLp.toLp 2 (Function.update (WithLp.ofLp y) i t)))
      atTop (𝓝 0))
    (hint1 : ∀ i : Fin d,
      Integrable (fun y ↦ p_data y * gradient (fun z ↦ gaussianKernel τ x z) y i))
    (hint2 : ∀ i : Fin d, Integrable (fun y ↦ gaussianKernel τ x y * gradient p_data y i))
    (hIntBoltz : Integrable (fun y ↦
      (p_data y * normalizedKernelWeight (gaussianKernel τ) p_data x y) •
        gradient (fun z ↦ Real.log (boltzmannDensity U kBT Z z)) y)) :
    forceSubstitutedDriftingField (gaussianKernel τ) p_data p_data U kBT τ x =
      (τ ^ 2) • ∫ y, (p_data y * normalizedKernelWeight (gaussianKernel τ) p_data x y) •
        gradient (fun z ↦ Real.log (boltzmannDensity U kBT Z z / p_data z)) y := by
  rw [forceSubstitutedDriftingField_eq_decompose
    hτ hU hZ hp hp_nonneg hKp hbot htop hint1 hint2 hIntBoltz,
    populationDriftingField_self, zero_add]

private lemma integrable_of_integral_eq_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hint : ∫ x, f x ∂μ = 1) : Integrable f μ := by
  by_contra hnot; rw [integral_undef hnot] at hint; exact zero_ne_one hint

private lemma integrable_mul_gaussianKernel {E : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    [OpensMeasurableSpace E] (τ : ℝ) {p : E → ℝ} (hp_int : Integrable p volume) (x : E) :
    Integrable (fun y ↦ p y * gaussianKernel τ x y) volume := by
  simp_rw [mul_comm (p _)]
  refine hp_int.bdd_mul (c := 1) (continuous_gaussianKernel_left τ x).aestronglyMeasurable
    (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (gaussianKernel_pos τ x y).le]; exact gaussianKernel_le_one τ x y

private lemma kernelPartition_gaussian_pos {d : ℕ} (τ : ℝ)
    {p : Vec d → ℝ} (hp_pos : ∀ y, 0 < p y) (hp_int : Integrable p volume) (x : Vec d) :
    0 < kernelPartition (gaussianKernel τ) p x := by
  have hΦ := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
  rw [kernelPartition_def, ← hΦ.integral_comp']; simp only [MeasurableEquiv.symm_symm,
    MeasurableEquiv.coe_toLp]
  have hint_pi : Integrable (fun u : Fin d → ℝ ↦
      p (WithLp.toLp 2 u) * gaussianKernel τ x (WithLp.toLp 2 u)) volume := by
    simpa only [MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp, Function.comp_def] using
      (hΦ.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding).mpr
        (integrable_mul_gaussianKernel τ hp_int x)
  have hprod_pos : ∀ u : Fin d → ℝ,
      0 < p (WithLp.toLp 2 u) * gaussianKernel τ x (WithLp.toLp 2 u) :=
    fun u ↦ mul_pos (hp_pos _) (gaussianKernel_pos τ x _)
  rw [integral_pos_iff_support_of_nonneg (fun u ↦ (hprod_pos u).le) hint_pi,
    Function.support_eq_univ fun u ↦ (hprod_pos u).ne']
  exact Measure.measure_univ_pos.mpr (NeZero.ne _)

private lemma eq_of_gradient_log_div_eq_zero {d : ℕ} {f g : Vec d → ℝ}
    (hf_diff : Differentiable ℝ f) (hg_diff : Differentiable ℝ g)
    (hf_pos : ∀ y, 0 < f y) (hg_pos : ∀ y, 0 < g y)
    (hf_norm : ∫ y, f y = 1) (hg_norm : ∫ y, g y = 1)
    (hgrad : ∀ y, gradient (fun z ↦ Real.log (f z / g z)) y = 0) : f = g := by
  have hratio_diff : Differentiable ℝ (fun z ↦ Real.log (f z / g z)) := fun z ↦ by
    have hdiv : DifferentiableAt ℝ (fun w ↦ f w / g w) z := by
      simp_rw [div_eq_mul_inv]; exact (hf_diff z).mul ((hg_diff z).inv (hg_pos z).ne')
    exact hdiv.log (div_ne_zero (hf_pos z).ne' (hg_pos z).ne')
  have hfderiv_zero : ∀ y, fderiv ℝ (fun z ↦ Real.log (f z / g z)) y = 0 := fun y ↦ by
    have h0 := hgrad y; rwa [gradient, map_eq_zero_iff _ (LinearIsometryEquiv.injective _)] at h0
  let c : ℝ := f 0 / g 0
  have hpoint : ∀ y, f y = c * g y := fun y ↦ by
    have hexp_eq := congr_arg Real.exp (is_const_of_fderiv_eq_zero hratio_diff hfderiv_zero y 0)
    rw [Real.exp_log (div_pos (hf_pos y) (hg_pos y)),
      Real.exp_log (div_pos (hf_pos 0) (hg_pos 0))] at hexp_eq
    exact (div_eq_iff (hg_pos y).ne').mp hexp_eq
  have hc_one : c = 1 := by
    have hint_eq : ∫ y, f y = ∫ y, c * g y := integral_congr_ae (Eventually.of_forall hpoint)
    rw [hf_norm, integral_const_mul, hg_norm, mul_one] at hint_eq; exact hint_eq.symm
  ext y; rw [hpoint y, hc_one, one_mul]

/-- **Proposition 4.1(a), non-vanishing Boltzmann shift** (`prop:equilibrium`): whenever `p_data`
and `p_Boltz` are distinct normalized positive densities (`p_data ≠ boltzmannDensity U kBT Z`),
there exists `x` at which the force-substituted drifting field at `q = p_data` is nonzero. -/
theorem exists_forceSubstitutedDriftingField_at_data_ne_zero {d : ℕ}
    {p_data U : EuclideanSpace ℝ (Fin d) → ℝ} {kBT Z τ : ℝ}
    (hτ : τ ≠ 0) (hU : Differentiable ℝ U) (hZ : 0 < Z)
    (hp : Differentiable ℝ p_data) (hp_pos : ∀ y, 0 < p_data y)
    (hp_norm : ∫ y, p_data y = 1) (hB_norm : ∫ y, boltzmannDensity U kBT Z y = 1)
    (hne : p_data ≠ boltzmannDensity U kBT Z)
    (hbot : ∀ (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) (y : EuclideanSpace ℝ (Fin d)),
      Tendsto (fun t : ℝ ↦
        (p_data * gaussianKernel τ x) (WithLp.toLp 2 (Function.update (WithLp.ofLp y) i t)))
        atBot (𝓝 0))
    (htop : ∀ (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) (y : EuclideanSpace ℝ (Fin d)),
      Tendsto (fun t : ℝ ↦
        (p_data * gaussianKernel τ x) (WithLp.toLp 2 (Function.update (WithLp.ofLp y) i t)))
        atTop (𝓝 0))
    (hint1 : ∀ (x : EuclideanSpace ℝ (Fin d)) (i : Fin d),
      Integrable (fun y ↦ p_data y * gradient (fun z ↦ gaussianKernel τ x z) y i))
    (hint2 : ∀ (x : EuclideanSpace ℝ (Fin d)) (i : Fin d),
      Integrable (fun y ↦ gaussianKernel τ x y * gradient p_data y i))
    (hIntBoltz : ∀ x : EuclideanSpace ℝ (Fin d), Integrable (fun y ↦
      (p_data y * normalizedKernelWeight (gaussianKernel τ) p_data x y) •
        gradient (fun z ↦ Real.log (boltzmannDensity U kBT Z z)) y))
    (hCorr_cont : Continuous (fun y ↦
      p_data y • gradient (fun z ↦ Real.log (boltzmannDensity U kBT Z z / p_data z)) y))
    (hCorr_int : Integrable (fun y ↦
      p_data y • gradient (fun z ↦ Real.log (boltzmannDensity U kBT Z z / p_data z)) y)) :
    ∃ x, forceSubstitutedDriftingField (gaussianKernel τ) p_data p_data U kBT τ x ≠ 0 := by
  by_contra h_all_zero; push Not at h_all_zero
  have hp_nonneg : ∀ y, 0 ≤ p_data y := fun y ↦ (hp_pos y).le
  have hp_int : Integrable p_data volume := integrable_of_integral_eq_one hp_norm
  let corr : Vec d → Vec d :=
    fun y ↦ p_data y • gradient (fun z ↦ Real.log (boltzmannDensity U kBT Z z / p_data z)) y
  have hconv_vec : ∀ x, ∫ y, gaussianKernel τ x y • corr y = 0 := fun x ↦ by
    have hKp_ne : kernelPartition (gaussianKernel τ) p_data x ≠ 0 :=
      (kernelPartition_gaussian_pos τ hp_pos hp_int x).ne'
    have h0 := h_all_zero x
    rw [forceSubstitutedDriftingField_at_data hτ hU hZ hp hp_nonneg hKp_ne
      (hbot x) (htop x) (hint1 x) (hint2 x) (hIntBoltz x)] at h0
    have hint_zero : (∫ y, (p_data y * normalizedKernelWeight (gaussianKernel τ) p_data x y) •
        gradient (fun z ↦ Real.log (boltzmannDensity U kBT Z z / p_data z)) y) = 0 :=
      (smul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 hτ)
    have hscaled := congr_arg (kernelPartition (gaussianKernel τ) p_data x • ·) hint_zero
    rw [smul_zero, ← integral_smul] at hscaled; refine Eq.trans ?_ hscaled
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only [corr]; rw [normalizedKernelWeight_def, smul_smul, smul_smul]; congr 1
    calc gaussianKernel τ x y * p_data y
        = p_data y * (gaussianKernel τ x y / kernelPartition (gaussianKernel τ) p_data x *
            kernelPartition (gaussianKernel τ) p_data x) := by rw [div_mul_cancel₀ _ hKp_ne]; ring
      _ = kernelPartition (gaussianKernel τ) p_data x *
            (p_data y * (gaussianKernel τ x y / kernelPartition (gaussianKernel τ) p_data x)) := by
          ring
  have hcorr_zero : corr = 0 := by
    ext y i
    let φ : Vec d →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single i 1)
    have hφ_apply (z : Vec d) : φ z = z i := by
      simp [φ, innerSL_apply_apply, EuclideanSpace.inner_single_left]
    have hcoord_cont : Continuous (fun z ↦ corr z i) := by
      rw [show (fun z ↦ corr z i) = fun z ↦ φ (corr z) from funext fun z ↦ (hφ_apply (corr z)).symm]
      exact φ.continuous.comp hCorr_cont
    have hcoord_int : Integrable (fun z ↦ corr z i) volume := by
      rw [show (fun z ↦ corr z i) = fun z ↦ φ (corr z) from funext fun z ↦ (hφ_apply (corr z)).symm]
      exact φ.integrable_comp hCorr_int
    have hcoord_conv : ∀ x, ∫ z, gaussianKernel τ x z * corr z i = 0 := fun x ↦ by
      have hcomm : (∫ z, φ (gaussianKernel τ x z • corr z)) =
          φ (∫ z, gaussianKernel τ x z • corr z) :=
        φ.integral_comp_comm
          (hCorr_int.bdd_smul 1 (continuous_gaussianKernel_left τ x).aestronglyMeasurable
            (Eventually.of_forall fun z ↦ by
              rw [Real.norm_of_nonneg (gaussianKernel_pos τ x z).le]
              exact gaussianKernel_le_one τ x z))
      rw [hconv_vec x, map_zero] at hcomm; refine Eq.trans ?_ hcomm
      refine integral_congr_ae (Eventually.of_forall fun _ ↦ ?_)
      dsimp only; rw [map_smul, hφ_apply, smul_eq_mul]
    exact congr_fun (gaussianConvolution_injective hτ hcoord_cont hcoord_int hcoord_conv) y
  have hgrad_zero :
      ∀ y, gradient (fun z ↦ Real.log (boltzmannDensity U kBT Z z / p_data z)) y = 0 :=
    fun y ↦ (smul_eq_zero.mp (congr_fun hcorr_zero y)).resolve_left (hp_pos y).ne'
  exact hne (eq_of_gradient_log_div_eq_zero (differentiable_boltzmannDensity hU kBT Z) hp
    (boltzmannDensity_pos hZ) hp_pos hB_norm hp_norm hgrad_zero).symm

/-- **Proposition 4.1(b), sufficiency** (`prop:equilibrium`): when `p_data = p_Boltz` and
`q = p_Boltz`, the force-substituted drifting field vanishes at every `x`. -/
theorem forceSubstitutedDriftingField_at_boltzmann_eq_zero_of_eq {d : ℕ}
    {U : EuclideanSpace ℝ (Fin d) → ℝ} {kBT Z τ : ℝ}
    (hτ : τ ≠ 0) (hZ : 0 < Z) (hU : Differentiable ℝ U) (x : EuclideanSpace ℝ (Fin d))
    (hKp : kernelPartition (gaussianKernel τ) (boltzmannDensity U kBT Z) x ≠ 0)
    (hbot : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)), Tendsto (fun t : ℝ ↦
      (boltzmannDensity U kBT Z * gaussianKernel τ x)
        (WithLp.toLp 2 (Function.update (WithLp.ofLp y) i t))) atBot (𝓝 0))
    (htop : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)), Tendsto (fun t : ℝ ↦
      (boltzmannDensity U kBT Z * gaussianKernel τ x)
        (WithLp.toLp 2 (Function.update (WithLp.ofLp y) i t))) atTop (𝓝 0))
    (hint1 : ∀ i : Fin d, Integrable (fun y ↦
      boltzmannDensity U kBT Z y * gradient (fun z ↦ gaussianKernel τ x z) y i))
    (hint2 : ∀ i : Fin d, Integrable (fun y ↦
      gaussianKernel τ x y * gradient (boltzmannDensity U kBT Z) y i)) :
    forceSubstitutedDriftingField (gaussianKernel τ)
      (boltzmannDensity U kBT Z) (boltzmannDensity U kBT Z) U kBT τ x = 0 := by
  rw [forceSubstitutedDriftingField_def, populationForceInterpAttraction_def,
    populationRepulsion_def,
    driftingForceIdentity hτ hZ hU x hKp hbot htop hint1 hint2, sub_eq_zero, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun _ ↦ ?_)
  simp only [sub_self, zero_smul, zero_add, smul_smul]; congr 1; ring

/-- **Proposition 4.1(b), kernel force-balance characterization** (`prop:equilibrium`): at
`q = p_Boltz` (`τ ≠ 0`, `kBT ≠ 0`), `forceSubstitutedDriftingField` vanishes at `x` if and only
if the `p_data`-normalized and `p_Boltz`-normalized Gaussian kernel averages of `molecularForce U`
agree at `x`. -/
theorem forceSubstitutedDriftingField_at_boltzmann_eq_zero_iff_kernelForceAvg_eq {d : ℕ}
    {p_data U : EuclideanSpace ℝ (Fin d) → ℝ} {kBT Z τ : ℝ}
    (hτ : τ ≠ 0) (hkBT : kBT ≠ 0) (hZ : 0 < Z) (hU : Differentiable ℝ U)
    (x : EuclideanSpace ℝ (Fin d))
    (hKpB : kernelPartition (gaussianKernel τ) (boltzmannDensity U kBT Z) x ≠ 0)
    (hbot : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)), Tendsto (fun t : ℝ ↦
      (boltzmannDensity U kBT Z * gaussianKernel τ x)
        (WithLp.toLp 2 (Function.update (WithLp.ofLp y) i t))) atBot (𝓝 0))
    (htop : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)), Tendsto (fun t : ℝ ↦
      (boltzmannDensity U kBT Z * gaussianKernel τ x)
        (WithLp.toLp 2 (Function.update (WithLp.ofLp y) i t))) atTop (𝓝 0))
    (hint1 : ∀ i : Fin d, Integrable (fun y ↦
      boltzmannDensity U kBT Z y * gradient (fun z ↦ gaussianKernel τ x z) y i))
    (hint2 : ∀ i : Fin d, Integrable (fun y ↦
      gaussianKernel τ x y * gradient (boltzmannDensity U kBT Z) y i)) :
    forceSubstitutedDriftingField (gaussianKernel τ)
      p_data (boltzmannDensity U kBT Z) U kBT τ x = 0 ↔
      (∫ y, (p_data y * normalizedKernelWeight (gaussianKernel τ) p_data x y) •
        molecularForce U y) =
      ∫ y, (boltzmannDensity U kBT Z y *
        normalizedKernelWeight (gaussianKernel τ) (boltzmannDensity U kBT Z) x y) •
        molecularForce U y := by
  have hLHS : populationForceInterpAttraction (gaussianKernel τ) p_data U kBT τ 1 x =
      (τ ^ 2 * kBT⁻¹) • ∫ y, (p_data y * normalizedKernelWeight (gaussianKernel τ) p_data x y) •
        molecularForce U y := by
    rw [populationForceInterpAttraction_def, ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun _ ↦ ?_)
    simp only [sub_self, zero_smul, zero_add]; module
  have hRHS : populationRepulsion (gaussianKernel τ) (boltzmannDensity U kBT Z) x =
      (τ ^ 2 * kBT⁻¹) • ∫ y, (boltzmannDensity U kBT Z y *
        normalizedKernelWeight (gaussianKernel τ) (boltzmannDensity U kBT Z) x y) •
        molecularForce U y := by
    rw [populationRepulsion_def, driftingForceIdentity hτ hZ hU x hKpB hbot htop hint1 hint2,
      ← integral_smul, ← integral_smul (τ ^ 2 * kBT⁻¹)]
    refine integral_congr_ae (Eventually.of_forall fun _ ↦ ?_); module
  rw [forceSubstitutedDriftingField_def, hLHS, hRHS, sub_eq_zero]
  exact smul_right_inj (mul_ne_zero (pow_ne_zero 2 hτ) (inv_ne_zero hkBT))

/-- Gradient of a symmetric quadratic potential `U(z) = (1 / 2) * ⟪z - μ, A (z - μ)⟫_ℝ + c₀`
(`prop:equilibrium`, Part (b)): when `A` is symmetric, `∇U(y) = A (y - μ)`. -/
theorem hasGradientAt_quadratic {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (hA_symm : ∀ u v, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ)
    (μ : E) (c₀ : ℝ) (y : E) :
    HasGradientAt (fun z : E ↦ (1 / 2 : ℝ) * ⟪z - μ, A (z - μ)⟫_ℝ + c₀) (A (y - μ)) y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsub : HasFDerivAt (fun z : E ↦ z - μ) (ContinuousLinearMap.id ℝ E) y :=
    (hasFDerivAt_id (𝕜 := ℝ) y).sub_const μ
  have hA : HasFDerivAt (fun z : E ↦ A (z - μ)) (A.comp (ContinuousLinearMap.id ℝ E)) y :=
    A.hasFDerivAt.comp y hsub
  refine (((HasFDerivAt.inner ℝ hsub hA).const_mul (1 / 2 : ℝ)).add_const c₀).congr_fderiv ?_
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, fderivInnerCLM_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul]
  rw [← hA_symm (y - μ) v, real_inner_comm v (A (y - μ))]
  ring

/-- Molecular force of a symmetric quadratic potential (`prop:equilibrium`, Part (b)):
`F(y) = -∇U(y) = -(A (y - μ))`. -/
theorem molecularForce_quadratic {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (hA_symm : ∀ u v, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ)
    (μ : E) (c₀ : ℝ) (y : E) :
    molecularForce (fun z : E ↦ (1 / 2 : ℝ) * ⟪z - μ, A (z - μ)⟫_ℝ + c₀) y =
      -(A (y - μ)) := by
  rw [molecularForce_def, (hasGradientAt_quadratic A hA_symm μ c₀ y).gradient]

private lemma norm_mul_gaussianKernel_le {E : Type*} [NormedAddCommGroup E]
    {τ : ℝ} (hτ : τ ≠ 0) (x y : E) : ‖y - x‖ * gaussianKernel τ x y ≤ 1 + 2 * τ ^ 2 := by
  rw [gaussianKernel_def]
  have h1 : ‖y - x‖ ≤ 1 + ‖x - y‖ ^ 2 := by rw [norm_sub_rev]; nlinarith [norm_nonneg (x - y)]
  have hexp_pos : 0 < Real.exp (-‖x - y‖ ^ 2 / (2 * τ ^ 2)) := Real.exp_pos _
  have h2 : ‖x - y‖ ^ 2 / (2 * τ ^ 2) ≤ Real.exp (‖x - y‖ ^ 2 / (2 * τ ^ 2)) :=
    (Real.add_one_le_exp _).trans' (by linarith)
  have h3 : ‖x - y‖ ^ 2 * Real.exp (-‖x - y‖ ^ 2 / (2 * τ ^ 2)) ≤ 2 * τ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right h2 hexp_pos.le
    rw [← Real.exp_add, ← add_div, add_neg_cancel, zero_div, Real.exp_zero,
      div_mul_eq_mul_div] at hmul
    simpa only [one_mul] using (div_le_iff₀ (by positivity : 0 < 2 * τ ^ 2)).mp hmul
  calc ‖y - x‖ * Real.exp (-‖x - y‖ ^ 2 / (2 * τ ^ 2))
      ≤ (1 + ‖x - y‖ ^ 2) * Real.exp (-‖x - y‖ ^ 2 / (2 * τ ^ 2)) :=
        mul_le_mul_of_nonneg_right h1 hexp_pos.le
    _ = Real.exp (-‖x - y‖ ^ 2 / (2 * τ ^ 2)) +
          ‖x - y‖ ^ 2 * Real.exp (-‖x - y‖ ^ 2 / (2 * τ ^ 2)) := by ring
    _ ≤ 1 + 2 * τ ^ 2 := by linarith [gaussianKernel_le_one τ x y, gaussianKernel_def τ x y]

private lemma norm_mul_gaussianKernel_bound {d : ℕ} {τ : ℝ} (hτ : τ ≠ 0)
    {p : Vec d → ℝ} (hp_pos : ∀ y, 0 < p y) (c : ℝ) (x y : Vec d) :
    ‖(p y * c * gaussianKernel τ x y) • InnerProductSpace.toDual ℝ (Vec d) (y - x)‖ ≤
      |c| * (1 + 2 * τ ^ 2) * p y := by
  simp only [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (hp_pos y),
    abs_of_pos (gaussianKernel_pos τ x y), LinearIsometryEquiv.norm_map]
  calc p y * |c| * gaussianKernel τ x y * ‖y - x‖
      = p y * |c| * (‖y - x‖ * gaussianKernel τ x y) := by ring
    _ ≤ p y * |c| * (1 + 2 * τ ^ 2) :=
        mul_le_mul_of_nonneg_left (norm_mul_gaussianKernel_le hτ x y)
          (mul_nonneg (hp_pos y).le (abs_nonneg _))
    _ = |c| * (1 + 2 * τ ^ 2) * p y := by ring

private lemma integrable_normalizedWeight_sub {d : ℕ} {τ : ℝ} (hτ : τ ≠ 0)
    {p : Vec d → ℝ} (hp_pos : ∀ y, 0 < p y) (hp_int : Integrable p volume) (x : Vec d) :
    Integrable (fun y ↦
      (p y * normalizedKernelWeight (gaussianKernel τ) p x y) • (y - x)) volume := by
  let Zx := kernelPartition (gaussianKernel τ) p x
  rw [show (fun y ↦ (p y * normalizedKernelWeight (gaussianKernel τ) p x y) • (y - x)) =
    fun y ↦ (Zx⁻¹ * (p y * gaussianKernel τ x y)) • (y - x) from funext fun y ↦ by
      simp only [normalizedKernelWeight_def, div_eq_inv_mul]; congr 1; dsimp only [Zx]; ring]
  refine (hp_int.const_mul (|Zx⁻¹| * (1 + 2 * τ ^ 2))).mono'
    (((integrable_mul_gaussianKernel τ hp_int x).const_mul Zx⁻¹).aestronglyMeasurable.smul
      (continuous_id.sub continuous_const).aestronglyMeasurable)
    (Eventually.of_forall fun y ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_mul,
    abs_of_pos (mul_pos (hp_pos y) (gaussianKernel_pos τ x y))]
  calc |Zx⁻¹| * (p y * gaussianKernel τ x y) * ‖y - x‖
      = |Zx⁻¹| * p y * (‖y - x‖ * gaussianKernel τ x y) := by ring
    _ ≤ |Zx⁻¹| * p y * (1 + 2 * τ ^ 2) :=
        mul_le_mul_of_nonneg_left (norm_mul_gaussianKernel_le hτ x y)
          (mul_nonneg (abs_nonneg _) (hp_pos y).le)
    _ = |Zx⁻¹| * (1 + 2 * τ ^ 2) * p y := by ring

private lemma integrable_normalizedWeight_sub_center {d : ℕ} {τ : ℝ} (hτ : τ ≠ 0)
    {ρ : Vec d → ℝ} (hp_pos : ∀ y, 0 < ρ y) (hp_int : Integrable ρ volume) (x μ : Vec d) :
    Integrable (fun y ↦
      (ρ y * normalizedKernelWeight (gaussianKernel τ) ρ x y) • (y - μ)) volume := by
  let Zx := kernelPartition (gaussianKernel τ) ρ x
  let w : Vec d → ℝ := fun y ↦ ρ y * normalizedKernelWeight (gaussianKernel τ) ρ x y
  have hw_int : Integrable w volume := by
    rw [show w = fun y ↦ Zx⁻¹ * (ρ y * gaussianKernel τ x y) from funext fun y ↦ by
      simp only [w, normalizedKernelWeight_def, div_eq_inv_mul]; dsimp only [Zx]; ring]
    exact (integrable_mul_gaussianKernel τ hp_int x).const_mul Zx⁻¹
  rw [show (fun y ↦ w y • (y - μ)) = fun y ↦ w y • (y - x) + w y • (x - μ)
      from funext fun y ↦ by rw [show y - μ = (y - x) + (x - μ) by abel, smul_add]]
  exact (integrable_normalizedWeight_sub hτ hp_pos hp_int x).add (hw_int.smul_const (x - μ))

private lemma integral_normalizedWeight_sub_eq_attraction_add {d : ℕ} {τ : ℝ} (hτ : τ ≠ 0)
    {ρ : Vec d → ℝ} (hp_pos : ∀ y, 0 < ρ y) (hp_int : Integrable ρ volume) (x μ : Vec d) :
    (∫ y, (ρ y * normalizedKernelWeight (gaussianKernel τ) ρ x y) • (y - μ)) =
      populationAttraction (gaussianKernel τ) ρ x + (x - μ) := by
  let Zx := kernelPartition (gaussianKernel τ) ρ x
  have hZx_ne : Zx ≠ 0 := (kernelPartition_gaussian_pos τ hp_pos hp_int x).ne'
  let w : Vec d → ℝ := fun y ↦ ρ y * normalizedKernelWeight (gaussianKernel τ) ρ x y
  have hw_eq : w = fun y ↦ Zx⁻¹ * (ρ y * gaussianKernel τ x y) := funext fun y ↦ by
    simp only [w, normalizedKernelWeight_def, div_eq_inv_mul]; dsimp only [Zx]; ring
  have hw_int : Integrable w volume := by
    rw [hw_eq]; exact (integrable_mul_gaussianKernel τ hp_int x).const_mul Zx⁻¹
  have hw_sum : ∫ y, w y = 1 := by
    rw [hw_eq, integral_const_mul]; exact inv_mul_cancel₀ hZx_ne
  change ∫ y, w y • (y - μ) = _
  rw [show (fun y ↦ w y • (y - μ)) = fun y ↦ w y • (y - x) + w y • (x - μ)
      from funext fun y ↦ by rw [show y - μ = (y - x) + (x - μ) by abel, smul_add],
    integral_add (integrable_normalizedWeight_sub hτ hp_pos hp_int x) (hw_int.smul_const (x - μ)),
    integral_smul_const, hw_sum, one_smul, ← populationAttraction_def]

private lemma integrable_kernelGradHelper {d : ℕ} {τ : ℝ} (hτ : τ ≠ 0)
    {p : Vec d → ℝ} (hp_pos : ∀ y, 0 < p y) (hp_int : Integrable p volume) (x₀ : Vec d) :
    Integrable (fun y : Vec d ↦
      (p y * (τ ^ 2)⁻¹ * gaussianKernel τ x₀ y) • InnerProductSpace.toDual ℝ (Vec d) (y - x₀))
      volume := by
  have hmeas : AEStronglyMeasurable (fun y : Vec d ↦
      (p y * (τ ^ 2)⁻¹ * gaussianKernel τ x₀ y) • InnerProductSpace.toDual ℝ (Vec d) (y - x₀))
      volume := by
    rw [show (fun y : Vec d ↦ (p y * (τ ^ 2)⁻¹ * gaussianKernel τ x₀ y) •
      InnerProductSpace.toDual ℝ (Vec d) (y - x₀)) = fun y ↦
      ((τ ^ 2)⁻¹ * (p y * gaussianKernel τ x₀ y)) • InnerProductSpace.toDual ℝ (Vec d) (y - x₀)
      from funext fun _ ↦ by ring_nf]
    exact ((integrable_mul_gaussianKernel τ hp_int x₀).aestronglyMeasurable.const_mul
      _).smul ((InnerProductSpace.toDual ℝ (Vec d)).continuous.comp
        (continuous_id.sub continuous_const)).aestronglyMeasurable
  exact (hp_int.const_mul (|(τ ^ 2)⁻¹| * (1 + 2 * τ ^ 2))).mono' hmeas
    (Eventually.of_forall fun y ↦ norm_mul_gaussianKernel_bound hτ hp_pos _ x₀ y)

private lemma differentiable_kernelPartition_gaussian {d : ℕ} {τ : ℝ} (hτ : τ ≠ 0)
    {p : Vec d → ℝ} (hp_pos : ∀ y, 0 < p y) (hp_int : Integrable p volume) (x₀ : Vec d) :
    HasFDerivAt (kernelPartition (gaussianKernel τ) p)
      (∫ y, (p y * (τ ^ 2)⁻¹ * gaussianKernel τ x₀ y) •
        InnerProductSpace.toDual ℝ (Vec d) (y - x₀)) x₀ := by
  let F' : Vec d → Vec d → Vec d →L[ℝ] ℝ := fun x y ↦
    (p y * (τ ^ 2)⁻¹ * gaussianKernel τ x y) • InnerProductSpace.toDual ℝ (Vec d) (y - x)
  have h_diff : ∀ᵐ y ∂volume, ∀ x ∈ (Set.univ : Set (Vec d)),
      HasFDerivAt (fun z ↦ p y * gaussianKernel τ z y) (F' x y) x :=
    Eventually.of_forall fun y x _ ↦ by
      rw [show (fun z ↦ p y * gaussianKernel τ z y) = fun z ↦ p y * gaussianKernel τ y z
        from funext fun _ ↦ by rw [gaussianKernel_symm]]
      refine ((hasGradientAt_gaussianKernel_right hτ y x).hasFDerivAt.const_mul
        (p y)).congr_fderiv ?_
      ext v; dsimp only [F']; rw [← neg_sub x y]
      simp only [_root_.smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul,
        inner_smul_left, inner_neg_left, RCLike.conj_to_real, gaussianKernel_symm]; ring
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le Filter.univ_mem
    (Eventually.of_forall fun x ↦ (integrable_mul_gaussianKernel τ hp_int x).aestronglyMeasurable)
    (integrable_mul_gaussianKernel τ hp_int x₀)
    (integrable_kernelGradHelper hτ hp_pos hp_int x₀).aestronglyMeasurable
    (Eventually.of_forall fun y x _ ↦ norm_mul_gaussianKernel_bound hτ hp_pos _ x y)
    (hp_int.const_mul (|(τ ^ 2)⁻¹| * (1 + 2 * τ ^ 2))) h_diff

private lemma gradient_log_kernelPartition_gaussian {d : ℕ} {τ : ℝ} (hτ : τ ≠ 0)
    {p : Vec d → ℝ} (hp_pos : ∀ y, 0 < p y) (hp_int : Integrable p volume) (x₀ : Vec d) :
    gradient (fun x ↦ Real.log (kernelPartition (gaussianKernel τ) p x)) x₀ =
      (τ ^ 2)⁻¹ • populationAttraction (gaussianKernel τ) p x₀ := by
  let Z := kernelPartition (gaussianKernel τ) p
  have hfderiv_log : HasFDerivAt (fun x ↦ Real.log (Z x))
      ((Z x₀)⁻¹ • ∫ y, (p y * (τ ^ 2)⁻¹ * gaussianKernel τ x₀ y) •
        InnerProductSpace.toDual ℝ (Vec d) (y - x₀)) x₀ :=
    (differentiable_kernelPartition_gaussian hτ hp_pos hp_int x₀).log
      (kernelPartition_gaussian_pos τ hp_pos hp_int x₀).ne'
  rw [gradient, hfderiv_log.fderiv]; apply (InnerProductSpace.toDual ℝ (Vec d)).injective
  rw [LinearIsometryEquiv.apply_symm_apply, map_smul]; ext v
  have heval_R :
      ⟪∫ y, (p y * normalizedKernelWeight (gaussianKernel τ) p x₀ y) • (y - x₀), v⟫_ℝ =
        ∫ y, ⟪(p y * normalizedKernelWeight (gaussianKernel τ) p x₀ y) • (y - x₀), v⟫_ℝ := by
    rw [real_inner_comm]
    have hc := ((innerSL ℝ v).integral_comp_comm
      (integrable_normalizedWeight_sub hτ hp_pos hp_int x₀)).symm
    simp only [innerSL_apply_apply] at hc
    exact hc.trans (integral_congr_ae (Eventually.of_forall fun _ ↦ real_inner_comm _ _))
  simp only [_root_.smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
    populationAttraction_def]
  rw [ContinuousLinearMap.integral_apply (integrable_kernelGradHelper hτ hp_pos hp_int x₀) v,
    heval_R, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun _ ↦ ?_)
  simp only [_root_.smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
    inner_smul_left, RCLike.conj_to_real, normalizedKernelWeight_def, div_eq_inv_mul]; ring

private lemma integral_kernelPartition_gaussian {d : ℕ} {τ : ℝ} (hτ : τ ≠ 0)
    {p : Vec d → ℝ} (hp_cont : Continuous p) (hp_pos : ∀ y, 0 < p y) (hp_norm : ∫ y, p y = 1) :
    ∫ x, kernelPartition (gaussianKernel τ) p x = ∫ z : Vec d, gaussianKernel τ 0 z := by
  have hp_int : Integrable p volume := integrable_of_integral_eq_one hp_norm
  have hprod_int := integrable_prod_mul_gaussianKernel hτ hp_cont (fun y ↦ (hp_pos y).le) hp_int
  simp only [kernelPartition_def]
  rw [← integral_prod _ hprod_int, integral_prod_symm _ hprod_int]
  have hinner (y : Vec d) :
      ∫ x : Vec d, p y * gaussianKernel τ x y = p y * ∫ z : Vec d, gaussianKernel τ 0 z := by
    rw [show (fun x : Vec d ↦ p y * gaussianKernel τ x y) =
      fun x ↦ p y * gaussianKernel τ 0 (x - y)
      from funext fun _ ↦ by rw [gaussianKernel_sub_eq_zero_left],
      integral_const_mul, integral_sub_right_eq_self (fun x ↦ gaussianKernel τ 0 x) y]
  simp_rw [hinner]; rw [integral_mul_const, hp_norm, one_mul]

/-- **Proposition 4.1(b), non-degenerate quadratic potential equilibrium iff**
(`prop:equilibrium`): for a symmetric injective continuous linear operator `A` (`kBT ≠ 0`,
`τ ≠ 0`) and quadratic potential `U(y) = (1 / 2) * ⟪y - μ, A (y - μ)⟫_ℝ + c₀`, `q = p_Boltz` is an
exact equilibrium (`∀ x, forceSubstitutedDriftingField ... x = 0`) if and only if
`p_data = p_Boltz`. -/
theorem equilibrium_at_boltzmann_iff_of_quadratic {d : ℕ}
    {p_data : EuclideanSpace ℝ (Fin d) → ℝ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (μ : EuclideanSpace ℝ (Fin d)) {c₀ kBT Z τ : ℝ}
    (hA_symm : ∀ u v, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ) (hA_inj : Function.Injective A)
    (hkBT : kBT ≠ 0) (hτ : τ ≠ 0) (hZ : 0 < Z)
    (hp_cont : Continuous p_data) (hp_pos : ∀ y, 0 < p_data y) (hp_norm : ∫ y, p_data y = 1)
    (hB_norm : ∫ y, boltzmannDensity
      (fun z ↦ (1 / 2 : ℝ) * ⟪z - μ, A (z - μ)⟫_ℝ + c₀) kBT Z y = 1)
    (hbot : ∀ (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) (y : EuclideanSpace ℝ (Fin d)),
      Tendsto (fun t : ℝ ↦
        (boltzmannDensity (fun z ↦ (1 / 2 : ℝ) * ⟪z - μ, A (z - μ)⟫_ℝ + c₀) kBT Z *
          gaussianKernel τ x) (WithLp.toLp 2 (Function.update (WithLp.ofLp y) i t)))
        atBot (𝓝 0))
    (htop : ∀ (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) (y : EuclideanSpace ℝ (Fin d)),
      Tendsto (fun t : ℝ ↦
        (boltzmannDensity (fun z ↦ (1 / 2 : ℝ) * ⟪z - μ, A (z - μ)⟫_ℝ + c₀) kBT Z *
          gaussianKernel τ x) (WithLp.toLp 2 (Function.update (WithLp.ofLp y) i t)))
        atTop (𝓝 0))
    (hint1 : ∀ (x : EuclideanSpace ℝ (Fin d)) (i : Fin d),
      Integrable (fun y ↦
        boltzmannDensity (fun z ↦ (1 / 2 : ℝ) * ⟪z - μ, A (z - μ)⟫_ℝ + c₀) kBT Z y *
          gradient (fun z ↦ gaussianKernel τ x z) y i))
    (hint2 : ∀ (x : EuclideanSpace ℝ (Fin d)) (i : Fin d),
      Integrable (fun y ↦
        gaussianKernel τ x y *
          gradient (boltzmannDensity
            (fun z ↦ (1 / 2 : ℝ) * ⟪z - μ, A (z - μ)⟫_ℝ + c₀) kBT Z) y i)) :
    (∀ x, forceSubstitutedDriftingField (gaussianKernel τ) p_data
      (boltzmannDensity (fun z ↦ (1 / 2 : ℝ) * ⟪z - μ, A (z - μ)⟫_ℝ + c₀) kBT Z)
      (fun z ↦ (1 / 2 : ℝ) * ⟪z - μ, A (z - μ)⟫_ℝ + c₀) kBT τ x = 0) ↔
      p_data =
        boltzmannDensity (fun z ↦ (1 / 2 : ℝ) * ⟪z - μ, A (z - μ)⟫_ℝ + c₀) kBT Z := by
  let U : Vec d → ℝ := fun z ↦ (1 / 2 : ℝ) * ⟪z - μ, A (z - μ)⟫_ℝ + c₀
  have hU : Differentiable ℝ U :=
    fun y ↦ (hasGradientAt_quadratic A hA_symm μ c₀ y).differentiableAt
  have hp_int : Integrable p_data volume := integrable_of_integral_eq_one hp_norm
  have hB_int : Integrable (boltzmannDensity U kBT Z) volume :=
    integrable_of_integral_eq_one hB_norm
  have hB_cont : Continuous (boltzmannDensity U kBT Z) :=
    (differentiable_boltzmannDensity hU kBT Z).continuous
  have hB_pos : ∀ y, 0 < boltzmannDensity U kBT Z y := boltzmannDensity_pos hZ
  constructor
  · intro h_all_zero
    have hattr_eq : ∀ x, populationAttraction (gaussianKernel τ) p_data x =
        populationAttraction (gaussianKernel τ) (boltzmannDensity U kBT Z) x := fun x ↦ by
      have hKpB : kernelPartition (gaussianKernel τ) (boltzmannDensity U kBT Z) x ≠ 0 :=
        (kernelPartition_gaussian_pos τ hB_pos hB_int x).ne'
      have hforce_eq := (forceSubstitutedDriftingField_at_boltzmann_eq_zero_iff_kernelForceAvg_eq
        hτ hkBT hZ hU x hKpB (hbot x) (htop x) (hint1 x) (hint2 x)).mp (h_all_zero x)
      have hF_avg (ρ : Vec d → ℝ) (hρ_pos : ∀ y, 0 < ρ y) (hρ_int : Integrable ρ volume) :
          (∫ y, (ρ y * normalizedKernelWeight (gaussianKernel τ) ρ x y) • molecularForce U y) =
            -(A (∫ y, (ρ y * normalizedKernelWeight (gaussianKernel τ) ρ x y) • (y - μ))) := by
        rw [← A.integral_comp_comm (integrable_normalizedWeight_sub_center hτ hρ_pos hρ_int x μ),
          ← integral_neg]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp only [U]
        rw [molecularForce_quadratic A hA_symm μ c₀ y, map_smul, smul_neg]
      rw [hF_avg p_data hp_pos hp_int,
        hF_avg (boltzmannDensity U kBT Z) hB_pos hB_int] at hforce_eq
      have hmom_eq := hA_inj (neg_inj.mp hforce_eq)
      rw [integral_normalizedWeight_sub_eq_attraction_add hτ hp_pos hp_int x μ,
        integral_normalizedWeight_sub_eq_attraction_add hτ hB_pos hB_int x μ] at hmom_eq
      exact add_right_cancel hmom_eq
    let Zp := kernelPartition (gaussianKernel τ) p_data
    let ZB := kernelPartition (gaussianKernel τ) (boltzmannDensity U kBT Z)
    have hZp_diff : Differentiable ℝ Zp := fun x ↦
      (differentiable_kernelPartition_gaussian hτ hp_pos hp_int x).differentiableAt
    have hZB_diff : Differentiable ℝ ZB := fun x ↦
      (differentiable_kernelPartition_gaussian hτ hB_pos hB_int x).differentiableAt
    have hZp_pos : ∀ x, 0 < Zp x := kernelPartition_gaussian_pos τ hp_pos hp_int
    have hZB_pos : ∀ x, 0 < ZB x := kernelPartition_gaussian_pos τ hB_pos hB_int
    have hgrad_zero : ∀ x, gradient (fun z ↦ Real.log (Zp z / ZB z)) x = 0 := fun x ↦ by
      have hev : (fun z ↦ Real.log (Zp z / ZB z)) =ᶠ[nhds x]
          fun z ↦ Real.log (Zp z) - Real.log (ZB z) :=
        Eventually.of_forall fun z ↦ Real.log_div (hZp_pos z).ne' (hZB_pos z).ne'
      have h1 : gradient (fun z ↦ Real.log (Zp z / ZB z)) x =
          gradient (fun z ↦ Real.log (Zp z) - Real.log (ZB z)) x := by
        simp only [gradient, hev.fderiv_eq]
      rw [h1]; exact (TauCeti.gradient_sub ((hZp_diff x).log (hZp_pos x).ne')
        ((hZB_diff x).log (hZB_pos x).ne')).trans (by
          rw [gradient_log_kernelPartition_gaussian hτ hp_pos hp_int x,
            gradient_log_kernelPartition_gaussian hτ hB_pos hB_int x, hattr_eq x, sub_self])
    let G0 : ℝ := ∫ z : Vec d, gaussianKernel τ 0 z
    have hG0_pos : 0 < G0 := integral_gaussianKernel_zero_pos hτ
    have hZ_eq : Zp = ZB := by
      have hscaled_eq := eq_of_gradient_log_div_eq_zero
        (fun x ↦ (hZp_diff x).const_mul G0⁻¹) (fun x ↦ (hZB_diff x).const_mul G0⁻¹)
        (fun x ↦ mul_pos (inv_pos.mpr hG0_pos) (hZp_pos x))
        (fun x ↦ mul_pos (inv_pos.mpr hG0_pos) (hZB_pos x))
        (by rw [integral_const_mul, integral_kernelPartition_gaussian hτ hp_cont hp_pos hp_norm,
          inv_mul_cancel₀ hG0_pos.ne'])
        (by rw [integral_const_mul, integral_kernelPartition_gaussian hτ hB_cont hB_pos hB_norm,
          inv_mul_cancel₀ hG0_pos.ne'])
        (fun x ↦ by
          rw [show (fun z ↦ Real.log ((G0⁻¹ * Zp z) / (G0⁻¹ * ZB z))) =
            fun z ↦ Real.log (Zp z / ZB z) from funext fun _ ↦ by
              rw [mul_div_mul_left _ _ (inv_ne_zero hG0_pos.ne')], hgrad_zero x])
      ext x; exact mul_left_cancel₀ (inv_ne_zero hG0_pos.ne') (congr_fun hscaled_eq x)
    have hconv_zero : ∀ x,
        ∫ y, gaussianKernel τ x y * (p_data y - boltzmannDensity U kBT Z y) = 0 := fun x ↦ by
      have hx := congr_fun hZ_eq x; simp only [Zp, ZB, kernelPartition_def] at hx
      rw [show (fun y ↦ gaussianKernel τ x y * (p_data y - boltzmannDensity U kBT Z y)) =
        fun y ↦ p_data y * gaussianKernel τ x y - boltzmannDensity U kBT Z y * gaussianKernel τ x y
        from funext fun _ ↦ by ring,
        integral_sub (integrable_mul_gaussianKernel τ hp_int x)
          (integrable_mul_gaussianKernel τ hB_int x), hx, sub_self]
    have hdiff_zero := gaussianConvolution_injective hτ (hp_cont.sub hB_cont) (hp_int.sub hB_int)
      hconv_zero
    ext y; exact sub_eq_zero.mp (congr_fun hdiff_zero y)
  · rintro rfl x
    exact forceSubstitutedDriftingField_at_boltzmann_eq_zero_of_eq
      hτ hZ hU x (kernelPartition_gaussian_pos τ hB_pos hB_int x).ne'
      (hbot x) (htop x) (hint1 x) (hint2 x)

/-- **Proposition 4.1(b), harmonic potential equilibrium iff** (`prop:equilibrium`): for a
non-degenerate harmonic potential `U(y) = (1 / 2) * α * ‖y - μ‖² + c₀` (`α ≠ 0`, `kBT ≠ 0`,
`τ ≠ 0`), `q = p_Boltz` is an exact equilibrium (`∀ x, forceSubstitutedDriftingField ... x = 0`)
if and only if `p_data = p_Boltz`. -/
theorem equilibrium_at_boltzmann_iff_of_harmonic {d : ℕ}
    {p_data : EuclideanSpace ℝ (Fin d) → ℝ} {α c₀ kBT Z τ : ℝ}
    (μ : EuclideanSpace ℝ (Fin d))
    (hα : α ≠ 0) (hkBT : kBT ≠ 0) (hτ : τ ≠ 0) (hZ : 0 < Z)
    (hp_cont : Continuous p_data) (hp_pos : ∀ y, 0 < p_data y) (hp_norm : ∫ y, p_data y = 1)
    (hB_norm : ∫ y, boltzmannDensity
      (fun z ↦ (1 / 2 : ℝ) * α * ‖z - μ‖ ^ 2 + c₀) kBT Z y = 1)
    (hbot : ∀ (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) (y : EuclideanSpace ℝ (Fin d)),
      Tendsto (fun t : ℝ ↦
        (boltzmannDensity (fun z ↦ (1 / 2 : ℝ) * α * ‖z - μ‖ ^ 2 + c₀) kBT Z *
          gaussianKernel τ x) (WithLp.toLp 2 (Function.update (WithLp.ofLp y) i t)))
        atBot (𝓝 0))
    (htop : ∀ (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) (y : EuclideanSpace ℝ (Fin d)),
      Tendsto (fun t : ℝ ↦
        (boltzmannDensity (fun z ↦ (1 / 2 : ℝ) * α * ‖z - μ‖ ^ 2 + c₀) kBT Z *
          gaussianKernel τ x) (WithLp.toLp 2 (Function.update (WithLp.ofLp y) i t)))
        atTop (𝓝 0))
    (hint1 : ∀ (x : EuclideanSpace ℝ (Fin d)) (i : Fin d),
      Integrable (fun y ↦
        boltzmannDensity (fun z ↦ (1 / 2 : ℝ) * α * ‖z - μ‖ ^ 2 + c₀) kBT Z y *
          gradient (fun z ↦ gaussianKernel τ x z) y i))
    (hint2 : ∀ (x : EuclideanSpace ℝ (Fin d)) (i : Fin d),
      Integrable (fun y ↦
        gaussianKernel τ x y *
          gradient (boltzmannDensity (fun z ↦ (1 / 2 : ℝ) * α * ‖z - μ‖ ^ 2 + c₀) kBT Z) y i)) :
    (∀ x, forceSubstitutedDriftingField (gaussianKernel τ) p_data
      (boltzmannDensity (fun z ↦ (1 / 2 : ℝ) * α * ‖z - μ‖ ^ 2 + c₀) kBT Z)
      (fun z ↦ (1 / 2 : ℝ) * α * ‖z - μ‖ ^ 2 + c₀) kBT τ x = 0) ↔
      p_data = boltzmannDensity (fun z ↦ (1 / 2 : ℝ) * α * ‖z - μ‖ ^ 2 + c₀) kBT Z := by
  let A : Vec d →L[ℝ] Vec d := α • ContinuousLinearMap.id ℝ (Vec d)
  have hA_symm : ∀ u v : Vec d, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ := fun u v ↦ by
    simp only [A, smul_apply, ContinuousLinearMap.id_apply, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real]
  have hA_inj : Function.Injective A := fun u v huv ↦ by
    simp only [A, smul_apply, ContinuousLinearMap.id_apply] at huv
    exact (smul_right_inj hα).mp huv
  have hU_eq : (fun z : Vec d ↦ (1 / 2 : ℝ) * ⟪z - μ, A (z - μ)⟫_ℝ + c₀) =
      fun z ↦ (1 / 2 : ℝ) * α * ‖z - μ‖ ^ 2 + c₀ := funext fun z ↦ by
    simp only [A, smul_apply, ContinuousLinearMap.id_apply, inner_smul_right,
      real_inner_self_eq_norm_sq]
    ring
  rw [← hU_eq]
  exact equilibrium_at_boltzmann_iff_of_quadratic A μ hA_symm hA_inj hkBT hτ hZ
    hp_cont hp_pos hp_norm (by rw [hU_eq]; exact hB_norm)
    (by rw [hU_eq]; exact hbot) (by rw [hU_eq]; exact htop)
    (by rw [hU_eq]; exact hint1) (by rw [hU_eq]; exact hint2)

/-- **Proposition 4.1(b), 1D strictly convex potential with monotone likelihood ratio**
(`prop:equilibrium`): on `EuclideanSpace ℝ (Fin 1)`, if `U` is differentiable with continuous
strictly decreasing force coordinate `t ↦ molecularForce U (WithLp.toLp 2 ![t]) 0`, and `p_data`
is a continuous positive normalized density whose likelihood ratio
`t ↦ p_data (WithLp.toLp 2 ![t]) / boltzmannDensity U kBT Z (WithLp.toLp 2 ![t])` is monotone
(`Monotone` or `Antitone`), then `q = p_Boltz` is an exact equilibrium if and only if
`p_data = p_Boltz`. -/
theorem equilibrium_at_boltzmann_iff_of_strictAnti_force_monotone_ratio
    {p_data U : EuclideanSpace ℝ (Fin 1) → ℝ} {kBT Z τ : ℝ}
    (hkBT : kBT ≠ 0) (hτ : τ ≠ 0) (hZ : 0 < Z)
    (hU : Differentiable ℝ U) (hF_cont : Continuous (molecularForce U))
    (hF_anti : StrictAnti (fun t : ℝ ↦ molecularForce U (WithLp.toLp 2 ![t]) 0))
    (hp_cont : Continuous p_data) (hp_pos : ∀ y, 0 < p_data y) (hp_norm : ∫ y, p_data y = 1)
    (hB_norm : ∫ y, boltzmannDensity U kBT Z y = 1)
    (hq_mono :
      Monotone (fun t : ℝ ↦
        p_data (WithLp.toLp 2 ![t]) / boltzmannDensity U kBT Z (WithLp.toLp 2 ![t])) ∨
      Antitone (fun t : ℝ ↦
        p_data (WithLp.toLp 2 ![t]) / boltzmannDensity U kBT Z (WithLp.toLp 2 ![t])))
    (hpF_int : Integrable (fun y ↦
      p_data y * gaussianKernel τ 0 y * |molecularForce U y 0|))
    (hBF_int : Integrable (fun y ↦
      boltzmannDensity U kBT Z y * gaussianKernel τ 0 y * |molecularForce U y 0|))
    (hbot : ∀ (x : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) (y : EuclideanSpace ℝ (Fin 1)),
      Tendsto (fun t : ℝ ↦
        (boltzmannDensity U kBT Z * gaussianKernel τ x)
          (WithLp.toLp 2 (Function.update (WithLp.ofLp y) i t))) atBot (𝓝 0))
    (htop : ∀ (x : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) (y : EuclideanSpace ℝ (Fin 1)),
      Tendsto (fun t : ℝ ↦
        (boltzmannDensity U kBT Z * gaussianKernel τ x)
          (WithLp.toLp 2 (Function.update (WithLp.ofLp y) i t))) atTop (𝓝 0))
    (hint1 : ∀ (x : EuclideanSpace ℝ (Fin 1)) (i : Fin 1),
      Integrable (fun y ↦
        boltzmannDensity U kBT Z y * gradient (fun z ↦ gaussianKernel τ x z) y i))
    (hint2 : ∀ (x : EuclideanSpace ℝ (Fin 1)) (i : Fin 1),
      Integrable (fun y ↦
        gaussianKernel τ x y * gradient (boltzmannDensity U kBT Z) y i)) :
    (∀ x, forceSubstitutedDriftingField (gaussianKernel τ) p_data
      (boltzmannDensity U kBT Z) U kBT τ x = 0) ↔
      p_data = boltzmannDensity U kBT Z := by
  let p_B : Vec 1 → ℝ := boltzmannDensity U kBT Z
  have hB_cont : Continuous p_B := (differentiable_boltzmannDensity hU kBT Z).continuous
  have hB_pos : ∀ y, 0 < p_B y := boltzmannDensity_pos hZ
  have hp_int : Integrable p_data volume := integrable_of_integral_eq_one hp_norm
  have hB_int : Integrable p_B volume := integrable_of_integral_eq_one hB_norm
  constructor
  · intro h_all_zero
    let Zp0 : ℝ := kernelPartition (gaussianKernel τ) p_data 0
    let ZB0 : ℝ := kernelPartition (gaussianKernel τ) p_B 0
    have hZp0_pos : 0 < Zp0 := kernelPartition_gaussian_pos τ hp_pos hp_int 0
    have hZB0_pos : 0 < ZB0 := kernelPartition_gaussian_pos τ hB_pos hB_int 0
    have hvec_eq := (forceSubstitutedDriftingField_at_boltzmann_eq_zero_iff_kernelForceAvg_eq
      hτ hkBT hZ hU 0 hZB0_pos.ne' (hbot 0) (htop 0) (hint1 0) (hint2 0)).mp (h_all_zero 0)
    let π₀ : Vec 1 →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single 0 1)
    have hπ₀_apply (z : Vec 1) : π₀ z = z 0 := by
      simp [π₀, innerSL_apply_apply, EuclideanSpace.inner_single_left]
    have hnorm1 (z : Vec 1) : ‖z‖ = |z 0| := by
      rw [← Real.sqrt_sq (norm_nonneg z), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one,
        Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]
    have hint_weighted (ρ : Vec 1 → ℝ) (hρ_cont : Continuous ρ) (hρ_pos : ∀ y, 0 < ρ y)
        (hρF : Integrable (fun y ↦ ρ y * gaussianKernel τ 0 y * |molecularForce U y 0|)) :
        Integrable (fun y : Vec 1 ↦
          (ρ y * normalizedKernelWeight (gaussianKernel τ) ρ 0 y) • molecularForce U y)
          volume := by
      let Zρ0 := kernelPartition (gaussianKernel τ) ρ 0
      have hmeas : AEStronglyMeasurable (fun y : Vec 1 ↦
          (ρ y * normalizedKernelWeight (gaussianKernel τ) ρ 0 y) • molecularForce U y)
          volume :=
        ((hρ_cont.mul ((continuous_gaussianKernel_left τ 0).div_const Zρ0)).smul
          hF_cont).aestronglyMeasurable
      refine (hρF.const_mul |Zρ0⁻¹|).mono' hmeas (Eventually.of_forall fun y ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs, hnorm1, normalizedKernelWeight_def, div_eq_inv_mul,
        abs_mul, abs_mul, abs_of_pos (hρ_pos y), abs_of_pos (gaussianKernel_pos τ 0 y)]
      exact le_of_eq (by dsimp only [Zρ0]; ring)
    have hp_wInt := hint_weighted p_data hp_cont hp_pos hpF_int
    have hB_wInt := hint_weighted p_B hB_cont hB_pos hBF_int
    have hcomm_p :
        π₀ (∫ y, (p_data y * normalizedKernelWeight (gaussianKernel τ) p_data 0 y) •
          molecularForce U y) =
          Zp0⁻¹ * ∫ y : Vec 1, p_data y * gaussianKernel τ 0 y * molecularForce U y 0 := by
      rw [← π₀.integral_comp_comm hp_wInt, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [map_smul, hπ₀_apply, smul_eq_mul, normalizedKernelWeight_def]
      change p_data y * (gaussianKernel τ 0 y / Zp0) * molecularForce U y 0 = _
      ring
    have hcomm_B :
        π₀ (∫ y, (p_B y * normalizedKernelWeight (gaussianKernel τ) p_B 0 y) •
          molecularForce U y) =
          ZB0⁻¹ * ∫ y : Vec 1, p_B y * gaussianKernel τ 0 y * molecularForce U y 0 := by
      rw [← π₀.integral_comp_comm hB_wInt, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [map_smul, hπ₀_apply, smul_eq_mul, normalizedKernelWeight_def]
      change p_B y * (gaussianKernel τ 0 y / ZB0) * molecularForce U y 0 = _
      ring
    have hcoord0 := congr_arg π₀ hvec_eq
    rw [hcomm_p, hcomm_B] at hcoord0
    have hcross_vec :
        (∫ y : Vec 1, p_data y * gaussianKernel τ 0 y * molecularForce U y 0) * ZB0 =
          (∫ y : Vec 1, p_B y * gaussianKernel τ 0 y * molecularForce U y 0) * Zp0 := by
      have hmul := congr_arg (fun r : ℝ ↦ r * (Zp0 * ZB0)) hcoord0
      dsimp only at hmul
      field_simp [hZp0_pos.ne', hZB0_pos.ne'] at hmul
      linarith [hmul]
    let e₁ : ℝ ≃ᵐ Vec 1 :=
      (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))
    let φ₁ : ℝ → Vec 1 := fun t ↦ WithLp.toLp 2 ![t]
    have hφ₁_eq : φ₁ = e₁ := funext fun t ↦
      congr_arg (WithLp.toLp 2) (funext fun i ↦ by fin_cases i; rfl)
    have he₁ : MeasurePreserving e₁ volume volume :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).symm.comp
        (volume_preserving_funUnique (Fin 1) ℝ).symm
    have hφ₁_cont : Continuous φ₁ := by
      rw [show φ₁ = fun t : ℝ ↦ WithLp.toLp 2 (Function.const (Fin 1) t) from funext fun t ↦
        congr_arg (WithLp.toLp 2) (funext fun i ↦ by fin_cases i; rfl)]
      exact (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
        (continuous_pi fun _ ↦ continuous_id)
    let u : ℝ → ℝ := fun t ↦ p_B (φ₁ t) * gaussianKernel τ 0 (φ₁ t)
    let v : ℝ → ℝ := fun t ↦ p_data (φ₁ t) * gaussianKernel τ 0 (φ₁ t)
    let F : ℝ → ℝ := fun t ↦ molecularForce U (φ₁ t) 0
    let q : ℝ → ℝ := fun t ↦ p_data (φ₁ t) / p_B (φ₁ t)
    have hu_cont : Continuous u :=
      (hB_cont.comp hφ₁_cont).mul ((continuous_gaussianKernel_left τ 0).comp hφ₁_cont)
    have hv_cont : Continuous v :=
      (hp_cont.comp hφ₁_cont).mul ((continuous_gaussianKernel_left τ 0).comp hφ₁_cont)
    have hF_cont_1d : Continuous F := by
      rw [show F = fun t ↦ π₀ (molecularForce U (φ₁ t)) from funext fun t ↦ (hπ₀_apply _).symm]
      exact π₀.continuous.comp (hF_cont.comp hφ₁_cont)
    have hq_cont : Continuous q :=
      (hp_cont.comp hφ₁_cont).div (hB_cont.comp hφ₁_cont) (fun t ↦ (hB_pos _).ne')
    have hu_pos : ∀ t, 0 < u t := fun t ↦ mul_pos (hB_pos _) (gaussianKernel_pos τ 0 _)
    have hu_mul_q : ∀ t, u t * q t = v t := fun t ↦ by
      dsimp only [u, q, v]; field_simp [(hB_pos _).ne']
    have hu_int : Integrable u volume := by
      rw [show u = (fun y : Vec 1 ↦ p_B y * gaussianKernel τ 0 y) ∘ e₁
        from funext fun t ↦ by dsimp only [u, Function.comp_def]; rw [hφ₁_eq]]
      exact (he₁.integrable_comp_emb e₁.measurableEmbedding).mpr
        (integrable_mul_gaussianKernel τ hB_int 0)
    have hv_int : Integrable v volume := by
      rw [show v = (fun y : Vec 1 ↦ p_data y * gaussianKernel τ 0 y) ∘ e₁
        from funext fun t ↦ by dsimp only [v, Function.comp_def]; rw [hφ₁_eq]]
      exact (he₁.integrable_comp_emb e₁.measurableEmbedding).mpr
        (integrable_mul_gaussianKernel τ hp_int 0)
    have huF_int : Integrable (fun t ↦ u t * F t) volume := by
      have habs : Integrable (fun t ↦ ‖u t * F t‖) volume := by
        refine ((he₁.integrable_comp_emb e₁.measurableEmbedding).mpr hBF_int).congr
          (Eventually.of_forall fun t ↦ ?_)
        change p_B (e₁ t) * gaussianKernel τ 0 (e₁ t) * |molecularForce U (e₁ t) 0| =
          ‖u t * F t‖
        rw [← hφ₁_eq, Real.norm_eq_abs, abs_mul,
          abs_of_pos (mul_pos (hB_pos (φ₁ t)) (gaussianKernel_pos τ 0 (φ₁ t)))]
      exact (integrable_norm_iff (hu_cont.mul hF_cont_1d).aestronglyMeasurable).mp habs
    have hvF_int : Integrable (fun t ↦ v t * F t) volume := by
      have habs : Integrable (fun t ↦ ‖v t * F t‖) volume := by
        refine ((he₁.integrable_comp_emb e₁.measurableEmbedding).mpr hpF_int).congr
          (Eventually.of_forall fun t ↦ ?_)
        change p_data (e₁ t) * gaussianKernel τ 0 (e₁ t) * |molecularForce U (e₁ t) 0| =
          ‖v t * F t‖
        rw [← hφ₁_eq, Real.norm_eq_abs, abs_mul,
          abs_of_pos (mul_pos (hp_pos (φ₁ t)) (gaussianKernel_pos τ 0 (φ₁ t)))]
      exact (integrable_norm_iff (hv_cont.mul hF_cont_1d).aestronglyMeasurable).mp habs
    have hZB0_1d : ZB0 = ∫ t, u t := by
      rw [show ZB0 = ∫ y : Vec 1, p_B y * gaussianKernel τ 0 y from rfl, ← he₁.integral_comp']
      exact integral_congr_ae (Eventually.of_forall fun t ↦ by dsimp only [u]; rw [hφ₁_eq])
    have hZp0_1d : Zp0 = ∫ t, v t := by
      rw [show Zp0 = ∫ y : Vec 1, p_data y * gaussianKernel τ 0 y from rfl, ← he₁.integral_comp']
      exact integral_congr_ae (Eventually.of_forall fun t ↦ by dsimp only [v]; rw [hφ₁_eq])
    have hBF_1d :
        (∫ y : Vec 1, p_B y * gaussianKernel τ 0 y * molecularForce U y 0) = ∫ t, u t * F t := by
      rw [← he₁.integral_comp']
      exact integral_congr_ae (Eventually.of_forall fun t ↦ by dsimp only [u, F]; rw [hφ₁_eq])
    have hpF_1d :
        (∫ y : Vec 1, p_data y * gaussianKernel τ 0 y * molecularForce U y 0) =
          ∫ t, v t * F t := by
      rw [← he₁.integral_comp']
      exact integral_congr_ae (Eventually.of_forall fun t ↦ by dsimp only [v, F]; rw [hφ₁_eq])
    have hcross_1d : (∫ t, v t * F t) * (∫ t, u t) = (∫ t, u t * F t) * (∫ t, v t) := by
      simpa only [hZB0_1d, hZp0_1d, hBF_1d, hpF_1d] using hcross_vec
    let H : ℝ × ℝ → ℝ := fun p ↦ u p.1 * u p.2 * (q p.1 - q p.2) * (F p.1 - F p.2)
    have hH_cont : Continuous H :=
      (((hu_cont.comp continuous_fst).mul (hu_cont.comp continuous_snd)).mul
        ((hq_cont.comp continuous_fst).sub (hq_cont.comp continuous_snd))).mul
        ((hF_cont_1d.comp continuous_fst).sub (hF_cont_1d.comp continuous_snd))
    have hH_split : H = fun p : ℝ × ℝ ↦
        ((v p.1 * F p.1) * u p.2 - v p.1 * (u p.2 * F p.2) -
          (u p.1 * F p.1) * v p.2) + u p.1 * (v p.2 * F p.2) := funext fun p ↦ by
      dsimp only [H]
      have h1 := hu_mul_q p.1
      have h2 := hu_mul_q p.2
      calc u p.1 * u p.2 * (q p.1 - q p.2) * (F p.1 - F p.2)
          = ((u p.1 * q p.1) * u p.2 - u p.1 * (u p.2 * q p.2)) * (F p.1 - F p.2) := by ring
        _ = (v p.1 * u p.2 - u p.1 * v p.2) * (F p.1 - F p.2) := by rw [h1, h2]
        _ = ((v p.1 * F p.1) * u p.2 - v p.1 * (u p.2 * F p.2) -
              (u p.1 * F p.1) * v p.2) + u p.1 * (v p.2 * F p.2) := by ring
    have hT₁ : Integrable (fun p : ℝ × ℝ ↦ (v p.1 * F p.1) * u p.2) (volume.prod volume) :=
      hvF_int.mul_prod hu_int
    have hT₂ : Integrable (fun p : ℝ × ℝ ↦ v p.1 * (u p.2 * F p.2)) (volume.prod volume) :=
      hv_int.mul_prod huF_int
    have hT₃ : Integrable (fun p : ℝ × ℝ ↦ (u p.1 * F p.1) * v p.2) (volume.prod volume) :=
      huF_int.mul_prod hv_int
    have hT₄ : Integrable (fun p : ℝ × ℝ ↦ u p.1 * (v p.2 * F p.2)) (volume.prod volume) :=
      hu_int.mul_prod hvF_int
    have h12 : Integrable (fun p : ℝ × ℝ ↦ (v p.1 * F p.1) * u p.2 - v p.1 * (u p.2 * F p.2))
        (volume.prod volume) := hT₁.sub hT₂
    have h123 : Integrable (fun p : ℝ × ℝ ↦
        ((v p.1 * F p.1) * u p.2 - v p.1 * (u p.2 * F p.2)) - (u p.1 * F p.1) * v p.2)
        (volume.prod volume) := h12.sub hT₃
    have hH_int : Integrable H (volume.prod volume) := by
      rw [hH_split]; exact h123.add hT₄
    have hH_integral_zero : ∫ p : ℝ × ℝ, H p ∂(volume.prod volume) = 0 := by
      rw [hH_split, integral_add h123 hT₄, integral_sub h12 hT₃, integral_sub hT₁ hT₂,
        integral_prod_mul (fun t ↦ v t * F t) u, integral_prod_mul v (fun t ↦ u t * F t),
        integral_prod_mul (fun t ↦ u t * F t) v, integral_prod_mul u (fun t ↦ v t * F t)]
      linarith [hcross_1d]
    have hH_point_zero : ∀ y z : ℝ, H (y, z) = 0 := by
      rcases hq_mono with hmono | hanti
      · have hneg_nn : 0 ≤ -H := fun p ↦ by
          dsimp only [Pi.neg_apply, H]
          have hprod_nonpos : (q p.1 - q p.2) * (F p.1 - F p.2) ≤ 0 := by
            rcases le_total p.1 p.2 with hle | hle
            · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmono hle))
                (sub_nonneg.mpr (hF_anti.antitone hle))
            · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hmono hle))
                (sub_nonpos.mpr (hF_anti.antitone hle))
          rw [mul_assoc (u p.1 * u p.2)]
          exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg (hu_pos p.1).le (hu_pos p.2).le) hprod_nonpos)
        have hneg_ae : (-H) =ᵐ[volume.prod volume] 0 :=
          (integral_eq_zero_iff_of_nonneg hneg_nn hH_int.neg).mp
            (by change (∫ p, -H p ∂volume.prod volume) = 0
                rw [integral_neg, hH_integral_zero, neg_zero])
        have hneg_eq : (-H) = 0 :=
          (Continuous.ae_eq_iff_eq (volume.prod volume) hH_cont.neg continuous_const).mp hneg_ae
        intro y z; exact neg_eq_zero.mp (congr_fun hneg_eq (y, z))
      · have hH_nn : 0 ≤ H := fun p ↦ by
          dsimp only [H]
          have hprod_nn : 0 ≤ (q p.1 - q p.2) * (F p.1 - F p.2) := by
            rcases le_total p.1 p.2 with hle | hle
            · exact mul_nonneg (sub_nonneg.mpr (hanti hle))
                (sub_nonneg.mpr (hF_anti.antitone hle))
            · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hanti hle))
                (sub_nonpos.mpr (hF_anti.antitone hle))
          rw [mul_assoc (u p.1 * u p.2)]
          exact mul_nonneg (mul_nonneg (hu_pos p.1).le (hu_pos p.2).le) hprod_nn
        have hH_ae : H =ᵐ[volume.prod volume] 0 :=
          (integral_eq_zero_iff_of_nonneg hH_nn hH_int).mp hH_integral_zero
        have hH_eq : H = 0 :=
          (Continuous.ae_eq_iff_eq (volume.prod volume) hH_cont continuous_const).mp hH_ae
        intro y z; exact congr_fun hH_eq (y, z)
    have hq_const : ∀ t : ℝ, q t = q 0 := fun t ↦ by
      by_cases ht : t = 0
      · rw [ht]
      · have h0 := hH_point_zero t 0; dsimp only [H] at h0
        have hF_ne : F t - F 0 ≠ 0 := sub_ne_zero.mpr (hF_anti.injective.ne ht)
        have hu_ne : u t * u 0 ≠ 0 := mul_ne_zero (hu_pos t).ne' (hu_pos 0).ne'
        exact sub_eq_zero.mp
          ((mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hF_ne)).resolve_left hu_ne)
    have hpoint_vec : ∀ y : Vec 1, p_data y = q 0 * p_B y := fun y ↦ by
      have hy_eq : φ₁ (e₁.symm y) = y := by rw [hφ₁_eq, e₁.apply_symm_apply]
      have hqt := hq_const (e₁.symm y); dsimp only [q] at hqt; rw [hy_eq] at hqt
      exact (div_eq_iff (hB_pos y).ne').mp hqt
    have hq0_one : q 0 = 1 := by
      have hint_eq : ∫ y, p_data y = ∫ y, q 0 * p_B y :=
        integral_congr_ae (Eventually.of_forall hpoint_vec)
      rw [hp_norm, integral_const_mul, hB_norm, mul_one] at hint_eq
      exact hint_eq.symm
    ext y; rw [hpoint_vec y, hq0_one, one_mul]
  · rintro rfl x
    exact forceSubstitutedDriftingField_at_boltzmann_eq_zero_of_eq
      hτ hZ hU x (kernelPartition_gaussian_pos τ hB_pos hB_int x).ne'
      (hbot x) (htop x) (hint1 x) (hint2 x)

/-- **Counterexample to unconditional converse of Proposition 4.1(b)** (`prop:equilibrium`):
on `ℝ` with support points `y = ![-2, -1, 1, 2]`, non-monotone forces `F = ![1, 1, -1, -1]`, and
bandwidth `τ = 1`, there exist distinct strictly positive normalized probability weights `b ≠ d`
whose Gaussian kernel force averages agree identically for every `x : ℝ`, even though their
kernel partition normalizers differ. -/
theorem empirical_forceSubstituted_equilibrium_counterexample :
    let y : Fin 4 → ℝ := ![-2, -1, 1, 2]
    let F : Fin 4 → ℝ := ![1, 1, -1, -1]
    ∃ b d : Fin 4 → ℝ,
      (∀ i, 0 < b i) ∧ (∀ i, 0 < d i) ∧
      (∑ i, b i = 1) ∧ (∑ i, d i = 1) ∧ b ≠ d ∧
      ∀ x : ℝ,
        (∑ j, d j * gaussianKernel 1 x (y j) * F j) /
            (∑ j, d j * gaussianKernel 1 x (y j)) =
          (∑ j, b j * gaussianKernel 1 x (y j) * F j) /
            (∑ j, b j * gaussianKernel 1 x (y j)) := by
  intro y F
  let e : ℝ := Real.exp (3 / 2 : ℝ)
  let c : ℝ := (2 * (1 + e))⁻¹
  let b : Fin 4 → ℝ := ![c * e, c, c, c * e]
  let d : Fin 4 → ℝ := ![(1 / 2) * (c * e), (3 / 2) * c, (1 / 2) * c, (3 / 2) * (c * e)]
  have he_pos : 0 < e := Real.exp_pos _
  have hc_pos : 0 < c := inv_pos.mpr (by positivity)
  have h2e_ne : 2 * (1 + e) ≠ 0 := by positivity
  refine ⟨b, d, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> dsimp [b] <;> positivity
  · intro i; fin_cases i <;> dsimp [d] <;> positivity
  · rw [Fin.sum_univ_four]; dsimp [b]
    calc c * e + c + c + c * e = (2 * (1 + e)) * c := by ring
      _ = 1 := mul_inv_cancel₀ h2e_ne
  · rw [Fin.sum_univ_four]; dsimp [d]
    calc (1 / 2) * (c * e) + (3 / 2) * c + (1 / 2) * c + (3 / 2) * (c * e)
        = (2 * (1 + e)) * c := by ring
      _ = 1 := mul_inv_cancel₀ h2e_ne
  · intro hbd
    have h1 : b 1 = d 1 := congr_fun hbd 1
    dsimp [b, d] at h1; linarith
  · intro x
    let E₀ : ℝ := Real.exp (-x ^ 2 / 2 - 1 / 2)
    let t : ℝ := Real.exp x
    let tm : ℝ := Real.exp (-x)
    have hE₀_pos : 0 < E₀ := Real.exp_pos _
    have ht_pos : 0 < t := Real.exp_pos _
    have htm_pos : 0 < tm := Real.exp_pos _
    have htm_mul_t : tm * t = 1 := by
      dsimp only [tm, t]; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hk0 : e * gaussianKernel 1 x (-2) = E₀ * tm ^ 2 := by
      dsimp only [e, E₀, tm]
      rw [gaussianKernel_def, Real.norm_eq_abs, sq_abs, ← Real.exp_add, ← Real.exp_nat_mul,
        ← Real.exp_add]
      congr 1; ring
    have hk1 : gaussianKernel 1 x (-1) = E₀ * tm := by
      dsimp only [E₀, tm]; rw [gaussianKernel_def, Real.norm_eq_abs, sq_abs, ← Real.exp_add]
      congr 1; ring
    have hk2 : gaussianKernel 1 x 1 = E₀ * t := by
      dsimp only [E₀, t]; rw [gaussianKernel_def, Real.norm_eq_abs, sq_abs, ← Real.exp_add]
      congr 1; ring
    have hk3 : e * gaussianKernel 1 x 2 = E₀ * t ^ 2 := by
      dsimp only [e, E₀, t]
      rw [gaussianKernel_def, Real.norm_eq_abs, sq_abs, ← Real.exp_add, ← Real.exp_nat_mul,
        ← Real.exp_add]
      congr 1; ring
    have hquad (a₀ a₁ a₂ a₃ : ℝ) :
        a₀ * (c * e) * gaussianKernel 1 x (-2) + a₁ * c * gaussianKernel 1 x (-1) +
          a₂ * c * gaussianKernel 1 x 1 + a₃ * (c * e) * gaussianKernel 1 x 2 =
          c * E₀ * (a₀ * tm ^ 2 + a₁ * tm + a₂ * (tm * t) * t + a₃ * t ^ 2) := by
      rw [htm_mul_t, mul_one,
        show a₀ * (c * e) * gaussianKernel 1 x (-2) =
          a₀ * c * (e * gaussianKernel 1 x (-2)) by ring,
        show a₃ * (c * e) * gaussianKernel 1 x 2 =
          a₃ * c * (e * gaussianKernel 1 x 2) by ring, hk0, hk1, hk2, hk3]
      ring
    have hd_num : (∑ j, d j * gaussianKernel 1 x (y j) * F j) =
        (c * E₀ * ((1 / 2) * tm + 3 / 2)) * (tm - t ^ 2) := by
      rw [Fin.sum_univ_four]; dsimp [d, y, F]
      calc (1 / 2) * (c * e) * gaussianKernel 1 x (-2) * 1 +
            (3 / 2) * c * gaussianKernel 1 x (-1) * 1 +
            (1 / 2) * c * gaussianKernel 1 x 1 * -1 +
            (3 / 2) * (c * e) * gaussianKernel 1 x 2 * -1
          = (1 / 2) * (c * e) * gaussianKernel 1 x (-2) +
              (3 / 2) * c * gaussianKernel 1 x (-1) +
              (-(1 / 2)) * c * gaussianKernel 1 x 1 +
              (-(3 / 2)) * (c * e) * gaussianKernel 1 x 2 := by ring
        _ = c * E₀ * ((1 / 2) * tm ^ 2 + (3 / 2) * tm +
              (-(1 / 2)) * (tm * t) * t + (-(3 / 2)) * t ^ 2) := hquad _ _ _ _
        _ = (c * E₀ * ((1 / 2) * tm + 3 / 2)) * (tm - t ^ 2) := by ring
    have hd_den : (∑ j, d j * gaussianKernel 1 x (y j)) =
        (c * E₀ * ((1 / 2) * tm + 3 / 2)) * (tm + t ^ 2) := by
      rw [Fin.sum_univ_four]; dsimp [d, y]
      calc (1 / 2) * (c * e) * gaussianKernel 1 x (-2) +
            (3 / 2) * c * gaussianKernel 1 x (-1) +
            (1 / 2) * c * gaussianKernel 1 x 1 +
            (3 / 2) * (c * e) * gaussianKernel 1 x 2
          = c * E₀ * ((1 / 2) * tm ^ 2 + (3 / 2) * tm +
              (1 / 2) * (tm * t) * t + (3 / 2) * t ^ 2) := hquad _ _ _ _
        _ = (c * E₀ * ((1 / 2) * tm + 3 / 2)) * (tm + t ^ 2) := by ring
    have hb_num : (∑ j, b j * gaussianKernel 1 x (y j) * F j) =
        (c * E₀ * (tm + 1)) * (tm - t ^ 2) := by
      rw [Fin.sum_univ_four]; dsimp [b, y, F]
      calc c * e * gaussianKernel 1 x (-2) * 1 + c * gaussianKernel 1 x (-1) * 1 +
            c * gaussianKernel 1 x 1 * -1 + c * e * gaussianKernel 1 x 2 * -1
          = 1 * (c * e) * gaussianKernel 1 x (-2) + 1 * c * gaussianKernel 1 x (-1) +
              (-1) * c * gaussianKernel 1 x 1 + (-1) * (c * e) * gaussianKernel 1 x 2 := by ring
        _ = c * E₀ * (1 * tm ^ 2 + 1 * tm + (-1) * (tm * t) * t + (-1) * t ^ 2) := hquad _ _ _ _
        _ = (c * E₀ * (tm + 1)) * (tm - t ^ 2) := by ring
    have hb_den : (∑ j, b j * gaussianKernel 1 x (y j)) =
        (c * E₀ * (tm + 1)) * (tm + t ^ 2) := by
      rw [Fin.sum_univ_four]; dsimp [b, y]
      calc c * e * gaussianKernel 1 x (-2) + c * gaussianKernel 1 x (-1) +
            c * gaussianKernel 1 x 1 + c * e * gaussianKernel 1 x 2
          = 1 * (c * e) * gaussianKernel 1 x (-2) + 1 * c * gaussianKernel 1 x (-1) +
              1 * c * gaussianKernel 1 x 1 + 1 * (c * e) * gaussianKernel 1 x 2 := by ring
        _ = c * E₀ * (1 * tm ^ 2 + 1 * tm + 1 * (tm * t) * t + 1 * t ^ 2) := hquad _ _ _ _
        _ = (c * E₀ * (tm + 1)) * (tm + t ^ 2) := by ring
    have hfd_ne : c * E₀ * ((1 / 2) * tm + 3 / 2) ≠ 0 := by positivity
    have hfb_ne : c * E₀ * (tm + 1) ≠ 0 := by positivity
    rw [hd_num, hd_den, hb_num, hb_den, mul_div_mul_left _ _ hfd_ne,
      mul_div_mul_left _ _ hfb_ne]

end EquilibriumAnalysis

section TiltedTargetDistribution

/-- Tilted Boltzmann density (`rem:approx-equilibrium`, `sec:approximation`):
`p_γ(y) = Z_γ⁻¹ * (p_data(y) * p_Boltz(y)^γ)`. -/
noncomputable def tiltedBoltzmannDensity {E : Type*} (p_data U : E → ℝ)
    (kBT Z γ Z_γ : ℝ) (y : E) : ℝ :=
  Z_γ⁻¹ * (p_data y * (boltzmannDensity U kBT Z y) ^ γ)

/-- Definitional unfolding lemma for `tiltedBoltzmannDensity`. -/
theorem tiltedBoltzmannDensity_def {E : Type*} (p_data U : E → ℝ)
    (kBT Z γ Z_γ : ℝ) (y : E) :
    tiltedBoltzmannDensity p_data U kBT Z γ Z_γ y =
      Z_γ⁻¹ * (p_data y * (boltzmannDensity U kBT Z y) ^ γ) := rfl

/-- At `γ = 0` and `Z_γ = 1`, `tiltedBoltzmannDensity` reduces to `p_data`. -/
@[simp]
theorem tiltedBoltzmannDensity_zero {E : Type*} (p_data U : E → ℝ)
    (kBT Z : ℝ) (y : E) : tiltedBoltzmannDensity p_data U kBT Z 0 1 y = p_data y := by
  simp [tiltedBoltzmannDensity_def]

/-- At `γ = 1`, `tiltedBoltzmannDensity` equals `Z_1⁻¹ * (p_data(y) * p_Boltz(y))`. -/
@[simp]
theorem tiltedBoltzmannDensity_one {E : Type*} (p_data U : E → ℝ)
    (kBT Z Z_1 : ℝ) (y : E) :
    tiltedBoltzmannDensity p_data U kBT Z 1 Z_1 y =
      Z_1⁻¹ * (p_data y * boltzmannDensity U kBT Z y) := by
  simp [tiltedBoltzmannDensity_def]

/-- **Remark 4.1 (`rem:approx-equilibrium`)**: importance reweighting `p_data` with
`exp (energyReweightedLogits U kBT τ γ x y)` equals `populationAttraction (gaussianKernel τ)`
evaluated at `tiltedBoltzmannDensity p_data U kBT Z γ Z_γ`. -/
theorem energyReweightedPopulationAttraction_eq_tiltedAttraction
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
    (p_data U : E → ℝ) {Z Z_γ : ℝ} (hZ : 0 < Z) (hZγ : Z_γ ≠ 0)
    (kBT τ γ : ℝ) (x : E) :
    (∫ y, ((p_data y * Real.exp (energyReweightedLogits U kBT τ γ x y)) /
        ∫ z, p_data z * Real.exp (energyReweightedLogits U kBT τ γ x z)) • (y - x)) =
      populationAttraction (gaussianKernel τ)
        (tiltedBoltzmannDensity p_data U kBT Z γ Z_γ) x := by
  let c : ℝ := Z_γ⁻¹ * (Z⁻¹) ^ γ
  have hc : c ≠ 0 := mul_ne_zero (inv_ne_zero hZγ)
    (Real.rpow_pos_of_pos (inv_pos.mpr hZ) γ).ne'
  have hpoint (y : E) :
      tiltedBoltzmannDensity p_data U kBT Z γ Z_γ y * gaussianKernel τ x y =
        c * (p_data y * Real.exp (energyReweightedLogits U kBT τ γ x y)) := by
    rw [tiltedBoltzmannDensity_def, gaussianKernel_def, boltzmannDensity_def,
      energyReweightedLogits_def, Real.mul_rpow (inv_nonneg.mpr hZ.le) (Real.exp_nonneg _),
      ← Real.exp_mul,
      show Real.exp (-‖x - y‖ ^ 2 / (2 * τ ^ 2) - γ * U y / kBT) =
        Real.exp (-U y / kBT * γ) * Real.exp (-‖x - y‖ ^ 2 / (2 * τ ^ 2))
        by rw [← Real.exp_add]; congr 1; ring]
    dsimp only [c]; ring
  have hpart :
      kernelPartition (gaussianKernel τ) (tiltedBoltzmannDensity p_data U kBT Z γ Z_γ) x =
        c * ∫ z, p_data z * Real.exp (energyReweightedLogits U kBT τ γ x z) := by
    simp only [kernelPartition_def, hpoint, integral_const_mul]
  rw [populationAttraction_def]
  refine integral_congr_ae (Eventually.of_forall fun _ ↦ ?_)
  dsimp only; congr 1
  rw [normalizedKernelWeight_def, ← mul_div_assoc, hpoint _, hpart, mul_div_mul_left _ _ hc]

end TiltedTargetDistribution

section BrokenAntiSymmetry

/-- **Remark 4.2 (`rem:antisymmetry`)**: force alignment breaks strict anti-symmetry
`V_{p,q}(x) = -V_{q,p}(x)`, witnessed concretely on `ℝ` with `U(y) = -y`, `s = {0, 1}`,
`yPos = ![0, 1]`, `t = {0}`, `yNeg = ![0]`, `kBT = τ = γ = 1`, and `x = 0`. -/
theorem forceAlignedDriftingField_not_antisymm :
    let U : ℝ → ℝ := fun y ↦ -y
    let s : Finset (Fin 2) := Finset.univ
    let yPos : Fin 2 → ℝ := ![0, 1]
    let t : Finset (Fin 1) := Finset.univ
    let yNeg : Fin 1 → ℝ := ![0]
    forceAlignedDriftingField U s yPos t yNeg 1 1 1 (0 : ℝ) ≠
      -forceAlignedDriftingField U t yNeg s yPos 1 1 1 (0 : ℝ) := by
  intro U s yPos t yNeg
  have hF : ∀ y : ℝ, molecularForce U y = 1 := fun y ↦ by
    have hg : HasGradientAt (fun z : ℝ ↦ -z) (-1) y := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine ((hasFDerivAt_id (𝕜 := ℝ) y).neg).congr_fderiv ?_; ext; simp
    rw [molecularForce_def]; exact (congr_arg Neg.neg hg.gradient).trans (neg_neg 1)
  have hL_pq : forceAlignedDriftingField U s yPos t yNeg 1 1 1 (0 : ℝ) =
      Real.exp (1 / 2) / (1 + Real.exp (1 / 2)) := by
    change forceAlignedAttraction s (fun j ↦ forceAlignedLogits U 1 1 1 (0 : ℝ) (yPos j))
      yPos (0 : ℝ) - empiricalRepulsion (gaussianKernel 1) t yNeg (0 : ℝ) = _
    simp only [forceAlignedAttraction_def, forceAlignedWeights_def, Finset.softmax_apply,
      forceAlignedLogits_def, hF, empiricalRepulsion_def, empiricalNormalizedWeight_def,
      Fin.sum_univ_two, Fin.sum_univ_one, s, yPos, t, yNeg, Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_self, Real.norm_eq_abs, RCLike.inner_apply, conj_trivial,
      zero_div, mul_zero, add_zero, sub_zero, smul_eq_mul, mul_one]
    norm_num [Real.exp_zero]
  have hR_qp : forceAlignedDriftingField U t yNeg s yPos 1 1 1 (0 : ℝ) =
      -(Real.exp (-(1 / 2)) / (1 + Real.exp (-(1 / 2)))) := by
    change forceAlignedAttraction t (fun j ↦ forceAlignedLogits U 1 1 1 (0 : ℝ) (yNeg j))
      yNeg (0 : ℝ) - empiricalRepulsion (gaussianKernel 1) s yPos (0 : ℝ) = _
    simp only [forceAlignedAttraction_def, forceAlignedWeights_def, Finset.softmax_apply,
      forceAlignedLogits_def, hF, empiricalRepulsion_def, empiricalNormalizedWeight_def,
      gaussianKernel_def, Fin.sum_univ_two, Fin.sum_univ_one, s, yPos, t, yNeg,
      Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, Real.norm_eq_abs, RCLike.inner_apply,
      conj_trivial, zero_div, mul_zero, add_zero, sub_zero, smul_eq_mul, mul_one]
    norm_num [Real.exp_zero]
  rw [hL_pq, hR_qp, neg_neg, Real.exp_neg (1 / 2)]
  have hexp_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hexp_gt_one : 1 < Real.exp (1 / 2 : ℝ) := Real.one_lt_exp_iff.mpr (by norm_num)
  have hden : 0 < 1 + Real.exp (1 / 2 : ℝ) := by linarith
  intro heq
  have h1 : Real.exp (1 / 2 : ℝ) / (1 + Real.exp (1 / 2 : ℝ)) =
      1 / (Real.exp (1 / 2 : ℝ) + 1) := by
    calc Real.exp (1 / 2 : ℝ) / (1 + Real.exp (1 / 2 : ℝ))
        = (Real.exp (1 / 2 : ℝ))⁻¹ / (1 + (Real.exp (1 / 2 : ℝ))⁻¹) := heq
      _ = ((Real.exp (1 / 2 : ℝ))⁻¹ * Real.exp (1 / 2 : ℝ)) /
            ((1 + (Real.exp (1 / 2 : ℝ))⁻¹) * Real.exp (1 / 2 : ℝ)) :=
          (mul_div_mul_right _ _ hexp_pos.ne').symm
      _ = 1 / (Real.exp (1 / 2 : ℝ) + 1) := by
          rw [inv_mul_cancel₀ hexp_pos.ne', add_mul, one_mul, inv_mul_cancel₀ hexp_pos.ne']
  have hnum : Real.exp (1 / 2 : ℝ) = 1 := by
    have hmul := congr_arg (· * (1 + Real.exp (1 / 2 : ℝ))) h1
    rwa [div_mul_cancel₀ _ hden.ne', add_comm (Real.exp (1 / 2 : ℝ)) 1,
      div_mul_cancel₀ _ hden.ne'] at hmul
  linarith

end BrokenAntiSymmetry

end Papers.arxiv_2603_05527
