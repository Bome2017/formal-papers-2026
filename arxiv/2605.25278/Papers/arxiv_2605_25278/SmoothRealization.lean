module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivang Rawat, Flaviano Morone, David J.
   Heeger, Stefano Martiniani, "Exact Variance and Fano Factor for Arbitrary Level Crossings in
   Stationary Gaussian Processes", arXiv:2605.25278, https://arxiv.org/abs/2605.25278. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
public import Papers.arxiv_2605_25278.Applications

import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Brownian
import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Modification
import PaperLib.Probability.StochasticProcess.Modification
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Smooth `C¹`-Sample-Path Stationary Centered Gaussian Process Realizations

Constructs genuine `C¹`-sample-path stationary centered Gaussian processes realizing smooth
autocorrelation functions `r : ℝ → ℝ`:
1. **Joint position–velocity covariance kernel (`jointJetKernel`)**: positive semidefiniteness from
   nonnegative integrable power spectral densities with `(1 + ω²) S(ω) ∈ L¹`
   (`isCovarianceKernel_jointJetKernel_of_nonneg_psd`), integral mixtures
   (`isCovarianceKernel_jointJetKernel_of_mixture`), and squared-exponential kernels
   (`isCovarianceKernel_jointJetKernel_of_sqExp`).
2. **`C¹` realization via Kolmogorov continuity**: applying
   `exists_locallyHolder_modification_nnreal` to the canonical joint Gaussian process on `ℝ × Bool`
   to obtain a continuous velocity modification `V` and integrating `X(t) = X_raw(0) + ∫₀ᵗ V(s) ds`
   to obtain a `C¹`-path stationary centered Gaussian process
   (`exists_smooth_stationaryCenteredGaussianProcess`,
   `exists_smooth_stationaryCenteredGaussianProcess_of_nonneg_psd`).

## Main declarations

- `Papers.arxiv_2605_25278.jointJetKernel`
- `Papers.arxiv_2605_25278.isCovarianceKernel_integral`
- `Papers.arxiv_2605_25278.spectral_derivs_of_nonneg_psd`
- `Papers.arxiv_2605_25278.isCovarianceKernel_jointJetKernel_of_nonneg_psd`
- `Papers.arxiv_2605_25278.isCovarianceKernel_jointJetKernel_of_mixture`
- `Papers.arxiv_2605_25278.isCovarianceKernel_jointJetKernel_of_sqExp`
- `Papers.arxiv_2605_25278.localLipschitz_deriv2_of_contDiff_three`
- `Papers.arxiv_2605_25278.localLipschitz_deriv2_comp_abs`
- `Papers.arxiv_2605_25278.exists_smooth_stationaryCenteredGaussianProcess`
- `Papers.arxiv_2605_25278.exists_smooth_stationaryCenteredGaussianProcess_of_nonneg_psd`

## Source correspondence

- `arxiv.tex` (`arXiv:2605.25278`):
  `section:description_of_problem`, `section:applications_upcrossing`, `sec:sdho`,
  `sec:rational_quadratic`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology Matrix ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2605_25278

/-! ### 1. Joint Position–Velocity Covariance Kernel and Spectral Positivity -/

/-- Joint position–velocity covariance kernel on `ℝ × Bool` associated with `r : ℝ → ℝ`,
encoding `(X(t), V(t))` covariances via `false ↦ X` and `true ↦ V`. -/
def jointJetKernel (r : ℝ → ℝ) : (ℝ × Bool) → (ℝ × Bool) → ℝ
  | (s, false), (t, false) => r (t - s)
  | (s, false), (t, true)  => deriv r (t - s)
  | (s, true),  (t, false) => -deriv r (t - s)
  | (s, true),  (t, true)  => -deriv^[2] r (t - s)

/-- Unfolding characterization of `jointJetKernel`. -/
theorem jointJetKernel_def (r : ℝ → ℝ) (p q : ℝ × Bool) :
    jointJetKernel r p q = match p, q with
      | (s, false), (t, false) => r (t - s)
      | (s, false), (t, true)  => deriv r (t - s)
      | (s, true),  (t, false) => -deriv r (t - s)
      | (s, true),  (t, true)  => -deriv^[2] r (t - s) := by
  rcases p with ⟨s, b₁⟩; rcases q with ⟨t, b₂⟩; cases b₁ <;> cases b₂ <;> rfl

@[simp, grind =]
theorem jointJetKernel_false_false (r : ℝ → ℝ) (s t : ℝ) :
    jointJetKernel r (s, false) (t, false) = r (t - s) := by rfl

@[simp, grind =]
theorem jointJetKernel_false_true (r : ℝ → ℝ) (s t : ℝ) :
    jointJetKernel r (s, false) (t, true) = deriv r (t - s) := by rfl

@[simp, grind =]
theorem jointJetKernel_true_false (r : ℝ → ℝ) (s t : ℝ) :
    jointJetKernel r (s, true) (t, false) = -deriv r (t - s) := by rfl

@[simp, grind =]
theorem jointJetKernel_true_true (r : ℝ → ℝ) (s t : ℝ) :
    jointJetKernel r (s, true) (t, true) = -deriv^[2] r (t - s) := by rfl

/-- Nonnegatively weighted integral of covariance kernels is a covariance kernel. -/
theorem isCovarianceKernel_integral {T Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
    {w : Θ → ℝ} {K : Θ → T → T → ℝ} {Kbar : T → T → ℝ}
    (hw : ∀ θ, 0 ≤ w θ) (hK : ∀ θ, IsCovarianceKernel (K θ))
    (h_int : ∀ p q, Integrable (fun θ ↦ w θ * K θ p q) μ)
    (h_eq : ∀ p q, Kbar p q = ∫ θ, w θ * K θ p q ∂μ) :
    IsCovarianceKernel Kbar := by
  rw [isCovarianceKernel_iff]; intro I; rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply, h_eq]
    exact integral_congr_ae (.of_forall fun θ ↦ by dsimp only; rw [(hK θ).symm j i])
  · have hsub_int : ∀ i j : I, Integrable (fun θ ↦ w θ * (v i * v j * K θ i j)) μ := fun i j ↦ by
      simpa [mul_assoc, mul_left_comm, mul_comm] using (h_int i j).const_mul (v i * v j)
    have hsum_eq : star v ⬝ᵥ (Matrix.of fun i j : I ↦ Kbar i j) *ᵥ v =
        ∫ θ, w θ * (star v ⬝ᵥ (Matrix.of fun i j : I ↦ K θ i j) *ᵥ v) ∂μ := by
      simp only [dotProduct, star_trivial, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum, h_eq]
      have hterm : ∀ i j : I,
          v i * ((∫ θ, w θ * K θ i j ∂μ) * v j) = ∫ θ, w θ * (v i * v j * K θ i j) ∂μ :=
        fun i j ↦ by
          rw [show (fun θ ↦ w θ * (v i * v j * K θ i j)) =
            fun θ ↦ (v i * v j) * (w θ * K θ i j) from funext fun θ ↦ by ring, integral_const_mul]
          ring
      simp_rw [hterm, ← integral_finsetSum _ fun j _ ↦ hsub_int _ j]
      rw [← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hsub_int i j]
      exact integral_congr_ae (.of_forall fun θ ↦
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring)
    rw [hsum_eq]
    exact integral_nonneg fun θ ↦ mul_nonneg (hw θ) ((hK θ I).dotProduct_mulVec_nonneg v)

/-- Spectral differentiation and `C²` regularity for a function represented by a nonnegative
integrable power spectral density `S` with `(1 + ω²) S(ω) ∈ L¹`. -/
theorem spectral_derivs_of_nonneg_psd {r S : ℝ → ℝ} (hS_nn : ∀ ω, 0 ≤ S ω)
    (hS0_int : Integrable S) (hS2_int : Integrable (fun ω ↦ ω ^ 2 * S ω))
    {c : ℝ} (hr : ∀ t, r t = c * ∫ ω, S ω * Real.cos (ω * t)) :
    ContDiff ℝ 2 r ∧ (∀ t, deriv r t = -c * ∫ ω, ω * S ω * Real.sin (ω * t)) ∧
      (∀ t, deriv^[2] r t = -c * ∫ ω, ω ^ 2 * S ω * Real.cos (ω * t)) := by
  have hS1_int : Integrable (fun ω ↦ (1 + ω ^ 2) * S ω) := by
    convert hS0_int.add hS2_int using 1; ext ω; simp only [Pi.add_apply]; ring
  have hS0_cos_int : ∀ x : ℝ, Integrable (fun ω ↦ S ω * Real.cos (ω * x)) := fun x ↦
    hS0_int.mul_bdd (c := 1) (by fun_prop)
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hS1_bd : ∀ x ω : ℝ, ‖-(ω * S ω * Real.sin (ω * x))‖ ≤ (1 + ω ^ 2) * S ω := fun x ω ↦ by
    rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_of_nonneg (hS_nn ω)]
    calc |ω| * S ω * |Real.sin (ω * x)| ≤ |ω| * S ω * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (mul_nonneg (abs_nonneg ω) (hS_nn ω))
      _ ≤ (1 + ω ^ 2) * S ω := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (|ω| - 1), sq_abs ω]) (hS_nn ω)
  have hS1_sin_int : ∀ x : ℝ, Integrable (fun ω ↦ -(ω * S ω * Real.sin (ω * x))) := fun x ↦
    hS1_int.mono' (by fun_prop) (.of_forall fun ω ↦ hS1_bd x ω)
  have hhas_r : ∀ t : ℝ, HasDerivAt r (-c * ∫ ω, ω * S ω * Real.sin (ω * t)) t := fun t ↦ by
    have hparam := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := t)
      (F := fun x ω ↦ S ω * Real.cos (ω * x)) (F' := fun x ω ↦ -(ω * S ω * Real.sin (ω * x)))
      (s := Set.univ) Filter.univ_mem (.of_forall fun x ↦ (hS0_cos_int x).aestronglyMeasurable)
      (hS0_cos_int t) (by fun_prop) (.of_forall fun ω x _ ↦ hS1_bd x ω) hS1_int
      (.of_forall fun ω x _ ↦ (((by simpa using (hasDerivAt_id x).const_mul ω :
        HasDerivAt (fun y : ℝ ↦ ω * y) ω x).cos).const_mul (S ω)).congr_deriv (by ring))
    have hcm := (hparam.2.const_mul c).congr_deriv (show c * ∫ ω, -(ω * S ω * Real.sin (ω * t)) =
      -c * ∫ ω, ω * S ω * Real.sin (ω * t) by rw [integral_neg]; ring)
    rwa [show (fun x ↦ c * ∫ ω, S ω * Real.cos (ω * x)) = r from funext fun x ↦ (hr x).symm]
      at hcm
  have hdr_eq : ∀ t : ℝ, deriv r t = -c * ∫ ω, ω * S ω * Real.sin (ω * t) :=
    fun t ↦ (hhas_r t).deriv
  have hhas_dr : ∀ t : ℝ, HasDerivAt (deriv r) (-c * ∫ ω, ω ^ 2 * S ω * Real.cos (ω * t)) t :=
    fun t ↦ by
      have hparam := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := t)
        (F := fun x ω ↦ -(ω * S ω * Real.sin (ω * x)))
        (F' := fun x ω ↦ -(ω ^ 2 * S ω * Real.cos (ω * x)))
        (s := Set.univ) Filter.univ_mem (.of_forall fun x ↦ (hS1_sin_int x).aestronglyMeasurable)
        (hS1_sin_int t) (by fun_prop) (.of_forall fun ω x _ ↦ by
          rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ω),
            abs_of_nonneg (hS_nn ω)]
          exact mul_le_of_le_one_right (mul_nonneg (sq_nonneg ω) (hS_nn ω)) (Real.abs_cos_le_one _))
        hS2_int (.of_forall fun ω x _ ↦ (((by simpa using (hasDerivAt_id x).const_mul ω :
          HasDerivAt (fun y : ℝ ↦ ω * y) ω x).sin).const_mul (ω * S ω)).neg.congr_deriv (by ring))
      have hcm := (hparam.2.const_mul c).congr_deriv
        (show c * ∫ ω, -(ω ^ 2 * S ω * Real.cos (ω * t)) =
          -c * ∫ ω, ω ^ 2 * S ω * Real.cos (ω * t) by rw [integral_neg]; ring)
      rwa [show (fun x ↦ c * ∫ ω, -(ω * S ω * Real.sin (ω * x))) = deriv r from
        funext fun x ↦ by rw [hdr_eq x, integral_neg]; ring] at hcm
  have hd2r_eq : ∀ t : ℝ, deriv^[2] r t = -c * ∫ ω, ω ^ 2 * S ω * Real.cos (ω * t) :=
    fun t ↦ (hhas_dr t).deriv
  have hd2r_cont : Continuous (deriv (deriv r)) := by
    rw [show deriv (deriv r) = fun t ↦ -c * ∫ ω, ω ^ 2 * S ω * Real.cos (ω * t) from
      funext hd2r_eq]
    exact continuous_const.mul (continuous_of_dominated (bound := fun ω ↦ ω ^ 2 * S ω)
      (fun t ↦ by fun_prop) (fun t ↦ .of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg ω) (hS_nn ω))]
        exact mul_le_of_le_one_right (mul_nonneg (sq_nonneg ω) (hS_nn ω)) (Real.abs_cos_le_one _))
      hS2_int (.of_forall fun ω ↦ by fun_prop))
  have h1 : ContDiff ℝ 1 (deriv r) :=
    contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hhas_dr t).differentiableAt, hd2r_cont⟩
  exact ⟨contDiff_succ_iff_deriv.mpr ⟨fun t ↦ (hhas_r t).differentiableAt, by simp, h1⟩,
    hdr_eq, hd2r_eq⟩

private noncomputable def jetBasis (p : ℝ × Bool) (ω : ℝ) : ℂ :=
  if p.2 then Complex.I * (ω : ℂ) * Complex.exp (Complex.I * ((ω * p.1 : ℝ) : ℂ))
  else Complex.exp (Complex.I * ((ω * p.1 : ℝ) : ℂ))

private lemma norm_jetBasis_le (p : ℝ × Bool) (ω : ℝ) : ‖jetBasis p ω‖ ≤ 1 + |ω| := by
  have hex : ‖Complex.exp (Complex.I * ((ω * p.1 : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  rcases p with ⟨s, _ | _⟩
  · simp only [jetBasis, Bool.false_eq_true, ↓reduceIte, hex]
    exact le_add_of_nonneg_right (abs_nonneg ω)
  · simp only [jetBasis, ↓reduceIte, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, hex, mul_one]; exact le_add_of_nonneg_left zero_le_one

private lemma inner_jetBasis (p q : ℝ × Bool) (ω : ℝ) :
    inner ℝ (jetBasis p ω) (jetBasis q ω) = match p.2, q.2 with
      | false, false => Real.cos (ω * (q.1 - p.1))
      | false, true  => -(ω * Real.sin (ω * (q.1 - p.1)))
      | true,  false => ω * Real.sin (ω * (q.1 - p.1))
      | true,  true  => ω ^ 2 * Real.cos (ω * (q.1 - p.1)) := by
  have hexp : ∀ a b : ℝ, starRingEnd ℂ (Complex.exp (Complex.I * ((ω * a : ℝ) : ℂ))) *
      Complex.exp (Complex.I * ((ω * b : ℝ) : ℂ)) =
      Complex.exp (((ω * (b - a) : ℝ) : ℂ) * Complex.I) := fun a b ↦ by
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hre : ∀ z : ℂ, ∀ a b : ℝ,
      ((starRingEnd ℂ (Complex.exp (Complex.I * ((ω * a : ℝ) : ℂ)))) *
        (z * Complex.exp (Complex.I * ((ω * b : ℝ) : ℂ)))).re =
      (z * Complex.exp (((ω * (b - a) : ℝ) : ℂ) * Complex.I)).re := fun z a b ↦ by
    rw [mul_left_comm, hexp a b, mul_comm]
  rcases p with ⟨s, bp⟩; rcases q with ⟨t, bq⟩
  rw [show inner ℝ (jetBasis (s, bp) ω) (jetBasis (t, bq) ω) =
    (starRingEnd ℂ (jetBasis (s, bp) ω) * jetBasis (t, bq) ω).re from by
      rw [mul_comm]; exact Complex.inner _ _]
  cases bp <;> cases bq
  · simp only [jetBasis, Bool.false_eq_true, ↓reduceIte]
    have h1 := hre 1 s t
    simp only [one_mul, Complex.exp_ofReal_mul_I_re] at h1
    exact h1
  · simp only [jetBasis, Bool.false_eq_true, ↓reduceIte]
    have h1 := hre (Complex.I * (ω : ℂ)) s t
    rwa [show Complex.I * (ω : ℂ) * Complex.exp (((ω * (t - s) : ℝ) : ℂ) * Complex.I) =
      ((ω : ℂ) * Complex.exp (((ω * (t - s) : ℝ) : ℂ) * Complex.I)) * Complex.I by ring,
      Complex.mul_I_re, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at h1
  · simp only [jetBasis, Bool.false_eq_true, ↓reduceIte, map_mul, Complex.conj_I,
      Complex.conj_ofReal]
    have h1 := hre (-Complex.I * (ω : ℂ)) s t
    rw [show -Complex.I * (ω : ℂ) * Complex.exp (((ω * (t - s) : ℝ) : ℂ) * Complex.I) =
      -((ω : ℂ) * Complex.exp (((ω * (t - s) : ℝ) : ℂ) * Complex.I)) * Complex.I by ring,
      Complex.mul_I_re, Complex.neg_im, Complex.im_ofReal_mul,
      Complex.exp_ofReal_mul_I_im, neg_neg] at h1
    convert h1 using 2; ring
  · simp only [jetBasis, ↓reduceIte]
    have hI : (-Complex.I * (ω : ℂ)) * (Complex.I * (ω : ℂ)) = ((ω ^ 2 : ℝ) : ℂ) := by
      push_cast; rw [show (-Complex.I * (ω : ℂ)) * (Complex.I * (ω : ℂ)) =
        -(Complex.I ^ 2) * (ω : ℂ) ^ 2 by ring, Complex.I_sq]; ring
    have h1 := hre ((ω ^ 2 : ℝ) : ℂ) s t
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at h1
    rw [← h1]; congr 1; simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, ← hI]; ring

/-- Any real function `r` admitting a nonnegative integrable spectral cosine representation
`r t = c * ∫ ω, S ω * cos (ω * t)` with `(1 + ω²) S(ω) ∈ L¹` induces a valid joint
position–velocity covariance kernel `jointJetKernel r`. -/
theorem isCovarianceKernel_jointJetKernel_of_nonneg_psd {r S : ℝ → ℝ}
    (hS_nn : ∀ ω, 0 ≤ S ω) (hS0_int : Integrable S)
    (hS2_int : Integrable (fun ω ↦ ω ^ 2 * S ω)) {c : ℝ} (hc : 0 ≤ c)
    (hr : ∀ t, r t = c * ∫ ω, S ω * Real.cos (ω * t)) :
    IsCovarianceKernel (jointJetKernel r) := by
  obtain ⟨_, hdr_eq, hd2r_eq⟩ := spectral_derivs_of_nonneg_psd hS_nn hS0_int hS2_int hr
  have hS1_int : Integrable (fun ω ↦ (1 + ω ^ 2) * S ω) := by
    convert hS0_int.add hS2_int using 1; ext ω; simp only [Pi.add_apply]; ring
  refine isCovarianceKernel_integral (μ := volume) (w := fun ω ↦ c * S ω)
    (K := fun ω p q ↦ inner ℝ (jetBasis p ω) (jetBasis q ω))
    (fun ω ↦ mul_nonneg hc (hS_nn ω)) (fun ω ↦ isCovarianceKernel_inner (fun p ↦ jetBasis p ω))
    (fun p q ↦ ?_) (fun p q ↦ ?_)
  · refine ((hS1_int.const_mul c).const_mul 2).mono' ?_ (.of_forall fun ω ↦ ?_)
    · have hc_jet : ∀ u : ℝ × Bool, Continuous (fun ω ↦ jetBasis u ω) := fun ⟨_, b⟩ ↦ by
        cases b <;> [dsimp [jetBasis]; dsimp [jetBasis]] <;> fun_prop
      exact (hS0_int.aestronglyMeasurable.const_mul c).mul
        ((hc_jet p).inner (hc_jet q)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hc (hS_nn ω))]
      have hin : |inner ℝ (jetBasis p ω) (jetBasis q ω)| ≤ 2 * (1 + ω ^ 2) := by
        have hcs : ‖inner ℝ (jetBasis p ω) (jetBasis q ω)‖ ≤ ‖jetBasis p ω‖ * ‖jetBasis q ω‖ :=
          norm_inner_le_norm _ _
        rw [Real.norm_eq_abs] at hcs
        have hpq : ‖jetBasis p ω‖ * ‖jetBasis q ω‖ ≤ (1 + |ω|) * (1 + |ω|) :=
          mul_le_mul (norm_jetBasis_le p ω) (norm_jetBasis_le q ω) (norm_nonneg _) (by positivity)
        exact hcs.trans (hpq.trans (by nlinarith [sq_nonneg (|ω| - 1), sq_abs ω]))
      calc c * S ω * |inner ℝ (jetBasis p ω) (jetBasis q ω)| ≤ c * S ω * (2 * (1 + ω ^ 2)) :=
            mul_le_mul_of_nonneg_left hin (mul_nonneg hc (hS_nn ω))
        _ = 2 * (c * ((1 + ω ^ 2) * S ω)) := by ring
  · rcases p with ⟨s, bp⟩; rcases q with ⟨t, bq⟩; simp_rw [inner_jetBasis]
    cases bp <;> cases bq
    · simp only [jointJetKernel_false_false, hr, ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun ω ↦ by ring)
    · simp only [jointJetKernel_false_true, hdr_eq, ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun ω ↦ by ring)
    · simp only [jointJetKernel_true_false, hdr_eq]
      rw [show -(-c * ∫ ω, ω * S ω * Real.sin (ω * (t - s))) =
          c * ∫ ω, ω * S ω * Real.sin (ω * (t - s)) by ring, ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun ω ↦ by ring)
    · simp only [jointJetKernel_true_true, hd2r_eq]
      rw [show -(-c * ∫ ω, ω ^ 2 * S ω * Real.cos (ω * (t - s))) =
          c * ∫ ω, ω ^ 2 * S ω * Real.cos (ω * (t - s)) by ring, ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun ω ↦ by ring)

/-- Nonnegatively weighted mixture of joint position–velocity covariance kernels is a covariance
kernel. -/
theorem isCovarianceKernel_jointJetKernel_of_mixture {Θ : Type*} [MeasurableSpace Θ]
    {μ : Measure Θ} {w : Θ → ℝ} {k : Θ → ℝ → ℝ} {r : ℝ → ℝ}
    (hw : ∀ θ, 0 ≤ w θ) (hK : ∀ θ, IsCovarianceKernel (jointJetKernel (k θ)))
    (h_int : ∀ p q, Integrable (fun θ ↦ w θ * jointJetKernel (k θ) p q) μ)
    (hr : ∀ t, r t = ∫ θ, w θ * k θ t ∂μ) (hdr : ∀ t, deriv r t = ∫ θ, w θ * deriv (k θ) t ∂μ)
    (hd2r : ∀ t, deriv^[2] r t = ∫ θ, w θ * deriv^[2] (k θ) t ∂μ) :
    IsCovarianceKernel (jointJetKernel r) := by
  refine isCovarianceKernel_integral hw hK h_int fun ⟨s, bp⟩ ⟨t, bq⟩ ↦ ?_
  cases bp <;> cases bq <;> simp [hr, hdr, hd2r, integral_neg]

/-- Every squared-exponential kernel `t ↦ exp (-a * t ^ 2)` (`0 < a`) induces a valid joint
position–velocity covariance kernel `jointJetKernel`. -/
theorem isCovarianceKernel_jointJetKernel_of_sqExp {a : ℝ} (ha : 0 < a) :
    IsCovarianceKernel (jointJetKernel (fun t ↦ Real.exp (-a * t ^ 2))) := by
  let b : ℝ := (4 * a)⁻¹; have hb : 0 < b := by positivity
  let S : ℝ → ℝ := fun ω ↦ Real.exp (-b * ω ^ 2)
  have hS_nn : ∀ ω, 0 ≤ S ω := fun ω ↦ (Real.exp_pos _).le
  have hS0_int : Integrable S := integrable_exp_neg_mul_sq hb
  have hS2_int : Integrable (fun ω ↦ ω ^ 2 * S ω) := by
    refine ((integrable_exp_neg_mul_sq (half_pos hb)).const_mul (2 / b)).mono' (by fun_prop)
      (.of_forall fun ω ↦ ?_)
    have hlin : (b / 2) * ω ^ 2 ≤ Real.exp ((b / 2) * ω ^ 2) := by
      linarith [Real.add_one_le_exp ((b / 2) * ω ^ 2)]
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg ω) (hS_nn ω))]
    have h1 : ω ^ 2 ≤ (2 / b) * Real.exp ((b / 2) * ω ^ 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hb]; linarith
    calc ω ^ 2 * Real.exp (-b * ω ^ 2)
        ≤ ((2 / b) * Real.exp ((b / 2) * ω ^ 2)) * Real.exp (-b * ω ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = (2 / b) * Real.exp (-(b / 2) * ω ^ 2) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hr : ∀ t : ℝ, Real.exp (-a * t ^ 2) =
      (√(4 * Real.pi * a))⁻¹ * ∫ ω, S ω * Real.cos (ω * t) := fun t ↦ by
    have hre := congrArg Complex.re
      (_root_.fourierIntegral_gaussian (b := (b : ℂ)) (by simpa using hb) (t : ℂ))
    have hint_g : Integrable (fun ω : ℝ ↦ Complex.exp (-(b : ℂ) * (ω : ℂ) ^ 2)) :=
      (Complex.ofRealCLM.integrable_comp hS0_int).congr (.of_forall fun ω ↦ by
        change (S ω : ℂ) = _; dsimp [S]; rw [Complex.ofReal_exp]; push_cast; ring)
    have hint_c : Integrable (fun ω : ℝ ↦
        Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)) * Complex.exp (-(b : ℂ) * (ω : ℂ) ^ 2)) :=
      hint_g.bdd_mul (c := 1) (by fun_prop) (.of_forall fun ω ↦ by
        rw [show Complex.I * (t : ℂ) * (ω : ℂ) = ((t * ω : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I])
    have hre_lhs : (∫ ω : ℝ, Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)) *
        Complex.exp (-(b : ℂ) * (ω : ℂ) ^ 2)).re = ∫ ω : ℝ, S ω * Real.cos (ω * t) := by
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_c]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      simp only [Complex.reCLM_apply]
      rw [show -(b : ℂ) * (ω : ℂ) ^ 2 = ((-b * ω ^ 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp,
        show Complex.I * (t : ℂ) * (ω : ℂ) = ((ω * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
      change (Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I) * (S ω : ℂ)).re = S ω * Real.cos (ω * t)
      rw [mul_comm, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    have hre_rhs : ((Real.pi / b : ℂ) ^ (1 / 2 : ℂ) *
        Complex.exp (-(t : ℂ) ^ 2 / (4 * (b : ℂ)))).re =
        √(4 * Real.pi * a) * Real.exp (-a * t ^ 2) := by
      rw [show (Real.pi / b : ℂ) = ((4 * Real.pi * a : ℝ) : ℂ) by
          dsimp [b]; push_cast; field_simp [ha.ne'],
        show -(t : ℂ) ^ 2 / (4 * (b : ℂ)) = ((-a * t ^ 2 : ℝ) : ℂ) by
          dsimp [b]; push_cast; field_simp [ha.ne'],
        ← Complex.ofReal_exp, show (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_mul, Complex.ofReal_re,
        ← Real.sqrt_eq_rpow]
    rw [hre_lhs, hre_rhs] at hre
    rw [hre, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', one_mul]
  exact isCovarianceKernel_jointJetKernel_of_nonneg_psd hS_nn hS0_int hS2_int (by positivity) hr

/-! ### 2. Local Lipschitz Curvature Helpers -/

/-- Any `C³` function `r : ℝ → ℝ` satisfies local Lipschitz continuity of `deriv^[2] r` at `0`
on compact intervals `[-2K, 2K]`. -/
theorem localLipschitz_deriv2_of_contDiff_three {r : ℝ → ℝ} (hr3 : ContDiff ℝ 3 r) :
    ∀ K : ℕ, ∃ C : ℝ, ∀ h ∈ Set.Icc (-(2 * (K : ℝ))) (2 * (K : ℝ)),
      |deriv^[2] r h - deriv^[2] r 0| ≤ C * |h| := fun K ↦ by
  have hd2_cd1 : ContDiff ℝ 1 (deriv^[2] r) := hr3.iterate_deriv' 1 2
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := deriv (deriv^[2] r)) (contDiff_one_iff_deriv.mp hd2_cd1).2.continuousOn
    (s := Set.Icc (-(2 * (K : ℝ))) (2 * (K : ℝ)))
  exact ⟨M, fun h hh ↦ by
    simpa [Real.norm_eq_abs, sub_zero] using Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
      (fun x _ ↦ hd2_cd1.differentiable one_ne_zero x) (fun x hx ↦ hM x hx) (convex_Icc _ _)
      ⟨neg_nonpos.mpr (by positivity), by positivity⟩ hh⟩

/-- Any reflected function `t ↦ g |t|` with `g : ℝ → ℝ` `C³` and `deriv g 0 = 0` satisfies local
Lipschitz continuity of `deriv^[2] (g |·|)` at `0` on compact intervals `[-2K, 2K]`. -/
theorem localLipschitz_deriv2_comp_abs {g : ℝ → ℝ} (hg3 : ContDiff ℝ 3 g) (hg0 : deriv g 0 = 0) :
    ∀ K : ℕ, ∃ C : ℝ, ∀ h ∈ Set.Icc (-(2 * (K : ℝ))) (2 * (K : ℝ)),
      |deriv^[2] (fun t : ℝ ↦ g |t|) h - deriv^[2] (fun t : ℝ ↦ g |t|) 0| ≤ C * |h| := by
  obtain ⟨_, _, hd2_eq⟩ := contDiff_two_comp_abs (hg3.of_le (by norm_num)) hg0
  refine fun K ↦ (localLipschitz_deriv2_of_contDiff_three hg3 K).imp fun C hC h hh ↦ ?_
  rw [hd2_eq h, hd2_eq 0, abs_zero]
  simpa [abs_abs] using hC |h| ⟨by linarith [abs_nonneg h], abs_le.mpr ⟨hh.1, hh.2⟩⟩

/-! ### 3. `C¹`-Sample-Path Gaussian Realization via Kolmogorov Continuity -/

private lemma partitionPoint_mem_uIcc (t : ℝ) {n j : ℕ} (hj : j ≤ n + 1) :
    (j : ℝ) * (t / ((n : ℝ) + 1)) ∈ Set.uIcc 0 t := by
  let m : ℝ := (n : ℝ) + 1
  have hu0 : (0 : ℝ) ≤ (j : ℝ) / m := by positivity
  have hu1 : (j : ℝ) / m ≤ 1 := (div_le_one (by positivity)).mpr (by dsimp [m]; exact_mod_cast hj)
  rw [show (j : ℝ) * (t / m) = ((j : ℝ) / m) * t by ring]
  rcases le_total 0 t with ht | ht
  · rw [Set.uIcc_of_le ht]; exact ⟨mul_nonneg hu0 ht, by nlinarith⟩
  · rw [Set.uIcc_of_ge ht]; exact ⟨by nlinarith, mul_nonpos_of_nonneg_of_nonpos hu0 ht⟩

private lemma riemannSum_sub_intervalIntegral_le {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) (n : ℕ)
    {ε : ℝ} (hosc : ∀ x ∈ Set.uIcc 0 t, ∀ y ∈ Set.uIcc 0 t,
      |x - y| ≤ |t| / ((n : ℝ) + 1) → |f x - f y| ≤ ε) :
    |∑ k ∈ Finset.range (n + 1), (t / ((n : ℝ) + 1)) * f ((k : ℝ) * (t / ((n : ℝ) + 1))) -
      ∫ s in (0 : ℝ)..t, f s| ≤ ε * |t| := by
  let m : ℝ := (n : ℝ) + 1; have hm : 0 < m := by positivity
  let pt : ℕ → ℝ := fun k ↦ (k : ℝ) * (t / m)
  have hpt_end : pt (n + 1) = t := by simp only [pt, m, Nat.cast_add, Nat.cast_one]; field_simp
  have hpt_step : ∀ k, pt (k + 1) - pt k = t / m := fun k ↦ by
    simp only [pt, Nat.cast_add, Nat.cast_one]; ring
  have hsum_int : ∫ s in (0 : ℝ)..t, f s =
      ∑ k ∈ Finset.range (n + 1), ∫ s in pt k..pt (k + 1), f s := by
    have hs := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := pt) (n := n + 1)
      (fun k _ ↦ hf.intervalIntegrable _ _)
    simpa [pt, hpt_end] using hs.symm
  rw [show ∑ k ∈ Finset.range (n + 1), (t / m) * f (pt k) - ∫ s in (0 : ℝ)..t, f s =
      ∑ k ∈ Finset.range (n + 1), ∫ s in pt k..pt (k + 1), (f (pt k) - f s) from by
    rw [hsum_int, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (t / m) * f (pt k) = ∫ _ in pt k..pt (k + 1), f (pt k) from by
        rw [intervalIntegral.integral_const, hpt_step k, smul_eq_mul],
      ← intervalIntegral.integral_sub
        (continuous_const.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hbd : ∀ k ∈ Finset.range (n + 1),
      |∫ s in pt k..pt (k + 1), (f (pt k) - f s)| ≤ ε * (|t| / m) := fun k hk ↦ by
    have hk_lt : k < n + 1 := Finset.mem_range.mp hk
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := pt k) (b := pt (k + 1))
      (f := fun s ↦ f (pt k) - f s) (C := ε) fun s hs ↦ by
        have hs_u : s ∈ Set.uIcc (pt k) (pt (k + 1)) := Set.uIoc_subset_uIcc hs
        have hpk := partitionPoint_mem_uIcc t hk_lt.le
        have hpk1 := partitionPoint_mem_uIcc t hk_lt
        have hdist : |pt k - s| ≤ |t| / m := by
          have hsub : |pt k - s| ≤ |pt (k + 1) - pt k| := by
            rcases le_total (pt k) (pt (k + 1)) with hle | hge
            · rw [Set.uIcc_of_le hle] at hs_u
              rw [abs_of_nonpos (sub_nonpos.mpr hs_u.1), abs_of_nonneg (sub_nonneg.mpr hle)]
              linarith [hs_u.2]
            · rw [Set.uIcc_of_ge hge] at hs_u
              rw [abs_of_nonneg (sub_nonneg.mpr hs_u.2), abs_of_nonpos (sub_nonpos.mpr hge)]
              linarith [hs_u.1]
          rwa [hpt_step k, abs_div, abs_of_pos hm] at hsub
        simpa [Real.norm_eq_abs] using
          hosc (pt k) hpk s (Set.uIcc_subset_uIcc hpk hpk1 hs_u) hdist
    rwa [Real.norm_eq_abs, hpt_step k, abs_div, abs_of_pos hm] at hnorm
  exact (Finset.sum_le_sum hbd).trans_eq (by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; dsimp [m]; field_simp; push_cast; ring)

private lemma tendsto_riemannSum_intervalIntegral {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
      (t / ((n : ℝ) + 1)) * f ((k : ℝ) * (t / ((n : ℝ) + 1))))
      atTop (𝓝 (∫ s in (0 : ℝ)..t, f s)) := by
  rw [Metric.tendsto_atTop]; intro δ hδ
  let ε : ℝ := δ / (2 * (|t| + 1))
  obtain ⟨η, hη, hη_uc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_uIcc.uniformContinuousOn_of_continuous hf.continuousOn) ε (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (|t| / η)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hstep : |t| / ((n : ℝ) + 1) < η :=
    (div_lt_iff₀ (by positivity)).mpr ((div_lt_iff₀ hη).mp
      (hN.trans (by exact_mod_cast Nat.lt_succ_of_le hn)) |>.trans_eq (mul_comm _ _))
  have hle := riemannSum_sub_intervalIntegral_le hf t n fun x hx y hy hxy ↦
    (hη_uc x hx y hy (by simpa [Real.dist_eq] using hxy.trans_lt hstep)).le
  rw [Real.dist_eq]
  calc |∑ k ∈ Finset.range (n + 1),
          (t / ((n : ℝ) + 1)) * f ((k : ℝ) * (t / ((n : ℝ) + 1))) - ∫ s in (0 : ℝ)..t, f s|
      ≤ ε * |t| := hle
    _ = (δ / 2) * (|t| / (|t| + 1)) := by dsimp [ε]; field_simp
    _ < (δ / 2) * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (by linarith))
        (half_pos hδ)
    _ < δ := by linarith

private lemma hasDerivAt_comp_sub_const {f : ℝ → ℝ} (hf : Differentiable ℝ f) (a x : ℝ) :
    HasDerivAt (fun s ↦ f (s - a)) (deriv f (x - a)) x :=
  ((hf (x - a)).hasDerivAt.comp x ((hasDerivAt_id x).sub_const a)).congr_deriv (mul_one _)

private lemma hasDerivAt_comp_const_sub {f : ℝ → ℝ} (hf : Differentiable ℝ f) (a x : ℝ) :
    HasDerivAt (fun s ↦ f (a - s)) (-deriv f (a - x)) x :=
  ((hf (a - x)).hasDerivAt.comp x
    (((hasDerivAt_const x a).fun_sub (hasDerivAt_id x)).congr_deriv (zero_sub 1))).congr_deriv
    (by ring)

private lemma intervalIntegral_neg_deriv_sub {r : ℝ → ℝ} (hr_cd2 : ContDiff ℝ 2 r)
    (hr_even : ∀ s, r (-s) = r s) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, (-deriv r (t - s) - (-deriv r (0 - s))) = 2 * (r 0 - r t) := by
  have hr_diff : Differentiable ℝ r := hr_cd2.differentiable (by norm_num)
  have hdr_cont : Continuous (deriv r) := hr_cd2.continuous_deriv (by norm_num)
  have hi : ∀ a : ℝ, IntervalIntegrable (fun s ↦ -deriv r (a - s)) volume 0 t := fun a ↦
    (Continuous.neg (hdr_cont.comp
      (continuous_const.sub continuous_id : Continuous fun s : ℝ ↦ a - s))).intervalIntegrable 0 t
  have h1 : ∫ s in (0 : ℝ)..t, -deriv r (t - s) = r 0 - r t := by
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := t)
      (fun s _ ↦ hasDerivAt_comp_const_sub hr_diff t s) (hi t)
  have h2 : ∫ s in (0 : ℝ)..t, -deriv r (0 - s) = r t - r 0 := by
    simpa [hr_even t] using intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := t)
      (fun s _ ↦ hasDerivAt_comp_const_sub hr_diff 0 s) (hi 0)
  rw [intervalIntegral.integral_sub (hi t) (hi 0), h1, h2]; ring

private lemma tendsto_double_riemannSum_intervalIntegral {r : ℝ → ℝ} (hr_cd2 : ContDiff ℝ 2 r)
    (hr_even : ∀ s, r (-s) = r s) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range (n + 1), (t / ((n : ℝ) + 1)) *
      ∑ k ∈ Finset.range (n + 1), (t / ((n : ℝ) + 1)) *
        (-deriv^[2] r ((k : ℝ) * (t / ((n : ℝ) + 1)) - (j : ℝ) * (t / ((n : ℝ) + 1)))))
      atTop (𝓝 (2 * (r 0 - r t))) := by
  have hdr_cd1 : ContDiff ℝ 1 (deriv r) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) r from hr_cd2)).2.2
  have hdr_diff : Differentiable ℝ (deriv r) := hdr_cd1.differentiable one_ne_zero
  have hd2r_cont : Continuous (deriv^[2] r) := by
    simpa [Function.iterate_succ, Function.comp_def] using (contDiff_one_iff_deriv.mp hdr_cd1).2
  let g : ℝ → ℝ → ℝ := fun u v ↦ -deriv^[2] r (v - u)
  let G : ℝ → ℝ := fun u ↦ ∫ v in (0 : ℝ)..t, g u v
  have hG_eq : ∀ u : ℝ, G u = (-deriv r (t - u)) - (-deriv r (0 - u)) := fun u ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := t)
      (f := fun v ↦ -deriv r (v - u)) (f' := g u)
      (fun v _ ↦ (hasDerivAt_comp_sub_const hdr_diff u v).neg)
      ((hd2r_cont.comp (continuous_id.sub continuous_const)).neg.intervalIntegrable 0 t)
  have hG_cont : Continuous G := by
    rw [show G = fun u ↦ (-deriv r (t - u)) - (-deriv r (0 - u)) from funext hG_eq]
    exact (hdr_diff.continuous.comp (continuous_const.sub continuous_id)).neg.sub
      (hdr_diff.continuous.comp (continuous_const.sub continuous_id)).neg
  have hG_int : ∫ u in (0 : ℝ)..t, G u = 2 * (r 0 - r t) := by
    rw [show G = fun u ↦ (-deriv r (t - u)) - (-deriv r (0 - u)) from funext hG_eq]
    exact intervalIntegral_neg_deriv_sub hr_cd2 hr_even t
  have houter := tendsto_riemannSum_intervalIntegral hG_cont t
  rw [hG_int, Metric.tendsto_atTop] at houter; rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨N₁, hN₁⟩ := houter (δ / 2) (half_pos hδ)
  let ε : ℝ := δ / (4 * (|t| ^ 2 + 1))
  obtain ⟨η, hη, hη_uc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_uIcc.prod isCompact_uIcc).uniformContinuousOn_of_continuous
      (hd2r_cont.comp (continuous_snd.sub continuous_fst)).neg.continuousOn) ε (by positivity)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (|t| / η)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hstep : |t| / ((n : ℝ) + 1) < η := (div_lt_iff₀ (by positivity)).mpr
    ((div_lt_iff₀ hη).mp (hN₂.trans (by
      exact_mod_cast Nat.lt_succ_of_le (le_trans (le_max_right _ _) hn))) |>.trans_eq
      (mul_comm _ _))
  let m : ℝ := (n : ℝ) + 1; let pt : ℕ → ℝ := fun k ↦ (k : ℝ) * (t / m)
  have hdiff_inner : ∀ j ∈ Finset.range (n + 1),
      |∑ k ∈ Finset.range (n + 1), (t / m) * g (pt j) (pt k) - G (pt j)| ≤ ε * |t| := fun j hj ↦
    riemannSum_sub_intervalIntegral_le (hd2r_cont.comp (continuous_id.sub continuous_const)).neg t
      n fun v₁ hv₁ v₂ hv₂ hvv ↦ by
        have hj_mem := partitionPoint_mem_uIcc t (Finset.mem_range.mp hj).le
        exact (hη_uc (pt j, v₁) ⟨hj_mem, hv₁⟩ (pt j, v₂) ⟨hj_mem, hv₂⟩ (by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
          exact hvv.trans_lt hstep)).le
  have hdiff_outer :
      |∑ j ∈ Finset.range (n + 1), (t / m) * ∑ k ∈ Finset.range (n + 1), (t / m) * g (pt j) (pt k) -
        ∑ j ∈ Finset.range (n + 1), (t / m) * G (pt j)| < δ / 2 := by
    rw [← Finset.sum_sub_distrib]
    have hsum_le :
        |∑ j ∈ Finset.range (n + 1), ((t / m) *
          ∑ k ∈ Finset.range (n + 1), (t / m) * g (pt j) (pt k) - (t / m) * G (pt j))| ≤
        ∑ j ∈ Finset.range (n + 1), (|t| / m) * (ε * |t|) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
      rw [← mul_sub, abs_mul, abs_div, abs_of_pos (by positivity : 0 < m)]
      exact mul_le_mul_of_nonneg_left (hdiff_inner j hj) (by positivity)
    have hcard : ∑ _ ∈ Finset.range (n + 1), (|t| / m) * (ε * |t|) = ε * |t| ^ 2 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; dsimp [m]; field_simp; push_cast; ring
    have hlt : ε * |t| ^ 2 < δ / 2 := by
      calc ε * |t| ^ 2 = (δ / 4) * (|t| ^ 2 / (|t| ^ 2 + 1)) := by dsimp [ε]; field_simp
        _ < (δ / 4) * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (by linarith))
            (by positivity)
        _ < δ / 2 := by linarith
    exact (hsum_le.trans_eq hcard).trans_lt hlt
  have h1 := hN₁ n (le_trans (le_max_left _ _) hn)
  rw [Real.dist_eq] at h1 ⊢
  exact (abs_sub_le _ _ _).trans_lt (add_lt_add hdiff_outer h1 |>.trans_eq (add_halves δ))

private lemma prod_edist_pow_four_le (a₁ a₂ b₁ b₂ : ℝ) :
    edist (a₁, a₂) (b₁, b₂) ^ (4 : ℝ) ≤
      ENNReal.ofReal ((a₁ - b₁) ^ 4) + ENNReal.ofReal ((a₂ - b₂) ^ 4) := by
  rw [Prod.edist_eq, edist_dist, edist_dist]; dsimp only; rw [Real.dist_eq, Real.dist_eq]
  have h4 : ∀ x : ℝ, (ENNReal.ofReal |x|) ^ (4 : ℝ) = ENNReal.ofReal (x ^ 4) := fun x ↦ by
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg x) (by norm_num),
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
  rcases le_total (ENNReal.ofReal |a₁ - b₁|) (ENNReal.ofReal |a₂ - b₂|) with h | h
  · rw [max_eq_right h, h4]; exact le_add_self
  · rw [max_eq_left h, h4]; exact le_self_add

private lemma gaussian_diff_pow_four {r : ℝ → ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V_raw : ℝ → Ω → ℝ} (hgp : IsGaussianProcess V_raw P)
    (hmean : ∀ t, ∫ ω, V_raw t ω ∂P = 0)
    (hvar : ∀ u v, Var[fun ω ↦ V_raw u ω - V_raw v ω; P] =
      2 * (deriv^[2] r (v - u) - deriv^[2] r 0)) (u v : ℝ) :
    ∫ ω, (V_raw u ω - V_raw v ω) ^ 4 ∂P = 12 * (deriv^[2] r (v - u) - deriv^[2] r 0) ^ 2 := by
  have hsub := hgp.hasGaussianLaw_fun_sub (s := u) (t := v)
  have hm : P[fun ω ↦ V_raw u ω - V_raw v ω] = 0 := by
    rw [integral_sub (hgp.hasGaussianLaw_eval u).integrable
      (hgp.hasGaussianLaw_eval v).integrable, hmean u, hmean v, sub_zero]
  have hv := hvar u v
  let s : ℝ≥0 := (2 * (deriv^[2] r (v - u) - deriv^[2] r 0)).toNNReal
  have hs_coe : (s : ℝ) = 2 * (deriv^[2] r (v - u) - deriv^[2] r 0) :=
    Real.coe_toNNReal _ (hv ▸ variance_nonneg _ P)
  have hmap : P.map (fun ω ↦ V_raw u ω - V_raw v ω) = gaussianReal 0 s := by
    rw [hsub.map_eq_gaussianReal, hm, hv]
  rw [show ∫ ω, (V_raw u ω - V_raw v ω) ^ 4 ∂P = ∫ z : ℝ, z ^ 4 ∂gaussianReal 0 s from by
    rw [← hmap, integral_map hsub.aemeasurable (by fun_prop)]]
  by_cases hs : s = 0
  · rw [hs, gaussianReal_zero_var, integral_dirac]
    have h0 : deriv^[2] r (v - u) - deriv^[2] r 0 = 0 := by
      have := congrArg NNReal.toReal hs; rw [hs_coe, NNReal.coe_zero] at this; linarith
    rw [h0]; norm_num
  · have hscale : gaussianReal 0 s = (gaussianReal 0 1).map (fun z : ℝ ↦ √(s : ℝ) * z) := by
      rw [gaussianReal_map_const_mul]; congr 1; · ring
      · ext; simp [Real.sq_sqrt s.coe_nonneg]
    rw [hscale, integral_map (by fun_prop) (by fun_prop)]
    have hpull : (fun z : ℝ ↦ (√(s : ℝ) * z) ^ 4) =
        fun z : ℝ ↦ (s : ℝ) ^ 2 * |z| ^ (4 : ℝ) := funext fun z ↦ by
      rw [mul_pow, show (√(s : ℝ)) ^ 4 = ((√(s : ℝ)) ^ 2) ^ 2 by ring,
        Real.sq_sqrt s.coe_nonneg, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
    rw [hpull, integral_const_mul, ← stdGaussianAbsMoment_def, stdGaussianAbsMoment_four, hs_coe]
    ring

private lemma kolmogorov_velocity_bound {r : ℝ → ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V_raw : ℝ → Ω → ℝ} (hgp : IsGaussianProcess V_raw P) (hmean : ∀ t, ∫ ω, V_raw t ω ∂P = 0)
    (hvar : ∀ u v, Var[fun ω ↦ V_raw u ω - V_raw v ω; P] =
      2 * (deriv^[2] r (v - u) - deriv^[2] r 0))
    (hmeas : ∀ t, Measurable (V_raw t))
    (hr_lip : ∀ K : ℕ, ∃ C : ℝ, ∀ h ∈ Set.Icc (-(2 * (K : ℝ))) (2 * (K : ℝ)),
      |deriv^[2] r h - deriv^[2] r 0| ≤ C * |h|) (K : ℕ) :
    ∃ M_K : ℝ≥0, IsAEKolmogorovProcess
      (fun t : Set.Icc (0 : ℝ≥0) K ↦ fun ω ↦ (V_raw t.1 ω, V_raw (-t.1) ω)) P 4 2 M_K := by
  obtain ⟨C, hC⟩ := hr_lip K
  let C₀ : ℝ := max C 0
  let M_K : ℝ≥0 := (24 * C₀ ^ 2).toNNReal
  refine ⟨M_K, (IsKolmogorovProcess.mk_of_secondCountableTopology (T := Set.Icc (0 : ℝ≥0) K)
    (E := ℝ × ℝ) (fun t ↦ (hmeas t.1).prodMk (hmeas (-t.1))) (fun s t ↦ ?_)
    (by norm_num) (by norm_num)).IsAEKolmogorovProcess⟩
  have hcomp : ∀ u v : ℝ, (v - u) ∈ Set.Icc (-(2 * (K : ℝ))) (2 * (K : ℝ)) → |v - u| = dist s t →
      ∫⁻ ω, ENNReal.ofReal ((V_raw u ω - V_raw v ω) ^ 4) ∂P ≤
        ENNReal.ofReal (12 * C₀ ^ 2 * dist s t ^ 2) := fun u v huv hdist ↦ by
    have hint_pow : Integrable (fun ω ↦ (V_raw u ω - V_raw v ω) ^ 4) P := by
      have hmem4 := (hgp.hasGaussianLaw_fun_sub (s := u) (t := v)).memLp (p := 4) (by norm_num)
      refine (hmem4.integrable_norm_pow (by positivity)).congr (.of_forall fun ω ↦ ?_)
      simp only [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_pow
        (.of_forall fun ω ↦ show (0 : ℝ) ≤ (V_raw u ω - V_raw v ω) ^ 4 from by positivity),
      gaussian_diff_pow_four hgp hmean hvar u v]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlip : |deriv^[2] r (v - u) - deriv^[2] r 0| ≤ C₀ * dist s t := by
      have h1 := (hC (v - u) huv).trans
        (mul_le_mul_of_nonneg_right (le_max_left C 0) (abs_nonneg _))
      rwa [hdist] at h1
    have hsq : (deriv^[2] r (v - u) - deriv^[2] r 0) ^ 2 ≤ (C₀ * dist s t) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hlip 2
    nlinarith [le_max_right C 0]
  have hsK : (s.1 : ℝ) ∈ Set.Icc (0 : ℝ) K := ⟨s.1.coe_nonneg, by exact_mod_cast s.2.2⟩
  have htK : (t.1 : ℝ) ∈ Set.Icc (0 : ℝ) K := ⟨t.1.coe_nonneg, by exact_mod_cast t.2.2⟩
  have huv1 : (t.1 : ℝ) - (s.1 : ℝ) ∈ Set.Icc (-(2 * (K : ℝ))) (2 * (K : ℝ)) :=
    ⟨by linarith [hsK.2, htK.1], by linarith [hsK.1, htK.2]⟩
  have huv2 : (-(t.1 : ℝ)) - (-(s.1 : ℝ)) ∈ Set.Icc (-(2 * (K : ℝ))) (2 * (K : ℝ)) :=
    ⟨by linarith [hsK.1, htK.2], by linarith [hsK.2, htK.1]⟩
  have hd1 : |(t.1 : ℝ) - (s.1 : ℝ)| = dist s t := by
    rw [abs_sub_comm, Subtype.dist_eq, NNReal.dist_eq]
  have hd2 : |(-(t.1 : ℝ)) - (-(s.1 : ℝ))| = dist s t := by
    rw [show -(t.1 : ℝ) - -(s.1 : ℝ) = (s.1 : ℝ) - (t.1 : ℝ) by ring,
      Subtype.dist_eq, NNReal.dist_eq]
  have hrhs : ENNReal.ofReal (12 * C₀ ^ 2 * dist s t ^ 2) +
      ENNReal.ofReal (12 * C₀ ^ 2 * dist s t ^ 2) = (M_K : ℝ≥0∞) * edist s t ^ (2 : ℝ) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← two_mul,
      show 2 * (12 * C₀ ^ 2 * dist s t ^ 2) = (24 * C₀ ^ 2) * dist s t ^ 2 by ring,
      ENNReal.ofReal_mul (by positivity), sq (dist s t), ENNReal.ofReal_mul dist_nonneg,
      ← sq, ← edist_dist, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
    congr 1
  calc ∫⁻ ω, edist (V_raw s.1 ω, V_raw (-s.1) ω) (V_raw t.1 ω, V_raw (-t.1) ω) ^ (4 : ℝ) ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal ((V_raw s.1 ω - V_raw t.1 ω) ^ 4) +
          ENNReal.ofReal ((V_raw (-s.1) ω - V_raw (-t.1) ω) ^ 4)) ∂P :=
        lintegral_mono fun ω ↦ prod_edist_pow_four_le _ _ _ _
    _ = (∫⁻ ω, ENNReal.ofReal ((V_raw s.1 ω - V_raw t.1 ω) ^ 4) ∂P) +
          (∫⁻ ω, ENNReal.ofReal ((V_raw (-s.1) ω - V_raw (-t.1) ω) ^ 4) ∂P) :=
        lintegral_add_left (((hmeas s.1).sub (hmeas t.1)).pow_const 4).ennreal_ofReal _
    _ ≤ ENNReal.ofReal (12 * C₀ ^ 2 * dist s t ^ 2) +
          ENNReal.ofReal (12 * C₀ ^ 2 * dist s t ^ 2) :=
        add_le_add (hcomp _ _ huv1 hd1) (hcomp _ _ huv2 hd2)
    _ = (M_K : ℝ≥0∞) * edist s t ^ (2 : ℝ) := hrhs

private lemma exists_continuous_velocity_mod {r : ℝ → ℝ}
    (hK : IsCovarianceKernel (jointJetKernel r))
    (hr_lip : ∀ K : ℕ, ∃ C : ℝ, ∀ h ∈ Set.Icc (-(2 * (K : ℝ))) (2 * (K : ℝ)),
      |deriv^[2] r h - deriv^[2] r 0| ≤ C * |h|) :
    ∃ V : ℝ → ((ℝ × Bool) → ℝ) → ℝ,
      IsModification (gaussianProcessLaw 0 (jointJetKernel r) hK) (fun t ω ↦ ω (t, true)) V ∧
      (∀ ω, Continuous (V · ω)) := by
  let P := gaussianProcessLaw 0 (jointJetKernel r) hK
  have hgp_V : IsGaussianProcess (fun t (ω : (ℝ × Bool) → ℝ) ↦ ω (t, true)) P :=
    (isGaussianProcess_eval_gaussianProcessLaw 0 (jointJetKernel r) hK).comp_right (·, true)
  have hvar_V : ∀ u v : ℝ,
      Var[fun ω : (ℝ × Bool) → ℝ ↦ ω (u, true) - ω (v, true); P] =
        2 * (deriv^[2] r (v - u) - deriv^[2] r 0) := fun u v ↦ by
    have h1 := variance_sub (μ := P)
      (hgp_V.hasGaussianLaw_eval u).memLp_two (hgp_V.hasGaussianLaw_eval v).memLp_two
    change Var[fun ω : (ℝ × Bool) → ℝ ↦ ω (u, true) - ω (v, true); P] =
      Var[fun ω : (ℝ × Bool) → ℝ ↦ ω (u, true); P] -
        2 * cov[fun ω : (ℝ × Bool) → ℝ ↦ ω (u, true),
          fun ω : (ℝ × Bool) → ℝ ↦ ω (v, true); P] +
        Var[fun ω : (ℝ × Bool) → ℝ ↦ ω (v, true); P] at h1
    rw [h1, variance_eval_gaussianProcessLaw, covariance_eval_gaussianProcessLaw,
      variance_eval_gaussianProcessLaw]
    simp only [jointJetKernel_true_true, sub_self]; ring
  let Z : ℝ≥0 → ((ℝ × Bool) → ℝ) → ℝ × ℝ := fun t ω ↦ (ω (t, true), ω (-t, true))
  obtain ⟨W, hW_mod, hW_cont, _, _, _⟩ := exists_locallyHolder_modification_nnreal
    (p := 4) (q := 2) (X := Z) (by norm_num) fun K _ ↦
      kolmogorov_velocity_bound hgp_V (fun t ↦ by simp [P]) hvar_V
        (fun t ↦ measurable_pi_apply (t, true)) hr_lip K
  let V : ℝ → ((ℝ × Bool) → ℝ) → ℝ := fun t ω ↦
    if 0 ≤ t then (W t.toNNReal ω).1 else (W (-t).toNNReal ω).2 + ((W 0 ω).1 - (W 0 ω).2)
  refine ⟨V, fun t ↦ ?_, fun ω ↦ ?_⟩
  · by_cases ht : 0 ≤ t
    · filter_upwards [hW_mod t.toNNReal] with ω hω
      simp only [V, ite_eq_left ht]; simpa [Z, Real.coe_toNNReal t ht] using congrArg Prod.fst hω
    · have hnt : 0 ≤ -t := by linarith
      filter_upwards [hW_mod (-t).toNNReal, hW_mod 0] with ω hωt hω0
      simp only [V, ite_eq_right ht]
      have h2 := congrArg Prod.snd hωt
      have h01 := congrArg Prod.fst hω0; have h02 := congrArg Prod.snd hω0
      simp only [Z, Real.coe_toNNReal (-t) hnt, neg_neg, NNReal.coe_zero, neg_zero] at h2 h01 h02
      linarith
  · refine Continuous.if_le ((continuous_fst.comp (hW_cont ω)).comp continuous_real_toNNReal)
      (((continuous_snd.comp (hW_cont ω)).comp (continuous_real_toNNReal.comp continuous_neg)).add
        continuous_const) continuous_const continuous_id fun x hx ↦ by
      have hx0 : x = 0 := hx.symm; simp [hx0]

private lemma cov_eval_raw {r : ℝ → ℝ} (hK : IsCovarianceKernel (jointJetKernel r))
    (p q : ℝ × Bool) :
    ∫ ω : (ℝ × Bool) → ℝ, ω p * ω q ∂gaussianProcessLaw 0 (jointJetKernel r) hK =
      jointJetKernel r p q := by
  let P := gaussianProcessLaw 0 (jointJetKernel r) hK
  have hgp := isGaussianProcess_eval_gaussianProcessLaw 0 (jointJetKernel r) hK
  have hcov := covariance_eq_sub (hgp.hasGaussianLaw_eval p).memLp_two
    (hgp.hasGaussianLaw_eval q).memLp_two
  have hm1 : ∫ ω : (ℝ × Bool) → ℝ, ω p ∂P = 0 := by simp [P]
  have hm2 : ∫ ω : (ℝ × Bool) → ℝ, ω q ∂P = 0 := by simp [P]
  rw [hm1, hm2, mul_zero, sub_zero] at hcov
  rw [show ∫ ω : (ℝ × Bool) → ℝ, ω p * ω q ∂P =
    cov[fun ω ↦ ω p, fun ω ↦ ω q; P] from hcov.symm]
  simp [P]

private lemma isStationaryCenteredGaussianProcess_raw {r : ℝ → ℝ}
    (hK : IsCovarianceKernel (jointJetKernel r)) :
    IsStationaryCenteredGaussianProcess (fun t (ω : (ℝ × Bool) → ℝ) ↦ ω (t, false))
      (gaussianProcessLaw 0 (jointJetKernel r) hK) r := by
  rw [isStationaryCenteredGaussianProcess_iff]
  refine ⟨(isGaussianProcess_eval_gaussianProcessLaw 0 (jointJetKernel r) hK).comp_right
    (·, false), fun t ↦ by simp, fun s t ↦ ?_⟩
  simpa [jointJetKernel_false_false] using cov_eval_raw hK (s, false) (s + t, false)

private lemma riemannSum_l2_err_tendsto {r : ℝ → ℝ} (hr_cd2 : ContDiff ℝ 2 r)
    (hr_even : ∀ s, r (-s) = r s) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X_raw V_raw : ℝ → Ω → ℝ}
    (hint_XX : ∀ a b, Integrable (fun ω ↦ X_raw a ω * X_raw b ω) P)
    (hint_VX : ∀ a b, Integrable (fun ω ↦ V_raw a ω * X_raw b ω) P)
    (hint_VV : ∀ a b, Integrable (fun ω ↦ V_raw a ω * V_raw b ω) P)
    (hcov_XX : ∀ a b, ∫ ω, X_raw a ω * X_raw b ω ∂P = r (b - a))
    (hcov_VX : ∀ a b, ∫ ω, V_raw a ω * X_raw b ω ∂P = -deriv r (b - a))
    (hcov_VV : ∀ a b, ∫ ω, V_raw a ω * V_raw b ω ∂P = -deriv^[2] r (b - a)) (t : ℝ) :
    (∀ n : ℕ, Integrable (fun ω ↦ (X_raw 0 ω + ∑ k ∈ Finset.range (n + 1),
      (t / ((n : ℝ) + 1)) * V_raw ((k : ℝ) * (t / ((n : ℝ) + 1))) ω - X_raw t ω) ^ 2) P) ∧
      Tendsto (fun n : ℕ ↦ ∫ ω, (X_raw 0 ω + ∑ k ∈ Finset.range (n + 1),
        (t / ((n : ℝ) + 1)) * V_raw ((k : ℝ) * (t / ((n : ℝ) + 1))) ω - X_raw t ω) ^ 2 ∂P)
        atTop (𝓝 0) := by
  let pt : ℕ → ℕ → ℝ := fun n k ↦ (k : ℝ) * (t / ((n : ℝ) + 1))
  let S_raw : ℕ → Ω → ℝ := fun n ω ↦
    ∑ k ∈ Finset.range (n + 1), (t / ((n : ℝ) + 1)) * V_raw (pt n k) ω
  have hS_sq_eq : ∀ n ω, S_raw n ω ^ 2 = ∑ j ∈ Finset.range (n + 1),
      ∑ k ∈ Finset.range (n + 1), ((t / ((n : ℝ) + 1)) * (t / ((n : ℝ) + 1))) *
        (V_raw (pt n j) ω * V_raw (pt n k) ω) := fun n ω ↦ by
    simp only [S_raw, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hS_cr_eq : ∀ n ω, S_raw n ω * (X_raw t ω - X_raw 0 ω) =
      ∑ k ∈ Finset.range (n + 1), (t / ((n : ℝ) + 1)) *
        (V_raw (pt n k) ω * X_raw t ω - V_raw (pt n k) ω * X_raw 0 ω) := fun n ω ↦ by
    simp only [S_raw, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hS_sq_int : ∀ n, Integrable (fun ω ↦ S_raw n ω ^ 2) P := fun n ↦ by
    simp_rw [hS_sq_eq n]
    exact integrable_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun k _ ↦ (hint_VV _ _).const_mul _
  have hS_cr_int : ∀ n, Integrable (fun ω ↦ S_raw n ω * (X_raw t ω - X_raw 0 ω)) P := fun n ↦ by
    simp_rw [hS_cr_eq n]
    exact integrable_finsetSum _ fun k _ ↦ ((hint_VX _ _).sub (hint_VX _ _)).const_mul _
  have hX_sq_int : Integrable (fun ω ↦ (X_raw t ω - X_raw 0 ω) ^ 2) P := by
    rw [show (fun ω ↦ (X_raw t ω - X_raw 0 ω) ^ 2) = fun ω ↦
      (X_raw t ω * X_raw t ω - 2 * (X_raw t ω * X_raw 0 ω)) + X_raw 0 ω * X_raw 0 ω from
      funext fun ω ↦ by ring]
    exact ((hint_XX _ _).sub ((hint_XX _ _).const_mul 2)).add (hint_XX _ _)
  have hX_int_sq : ∫ ω, (X_raw t ω - X_raw 0 ω) ^ 2 ∂P = 2 * (r 0 - r t) := by
    have h12 : Integrable (fun ω ↦ X_raw t ω * X_raw t ω - 2 * (X_raw t ω * X_raw 0 ω)) P :=
      (hint_XX t t).sub ((hint_XX t 0).const_mul 2)
    have h2m : Integrable (fun ω ↦ 2 * (X_raw t ω * X_raw 0 ω)) P := (hint_XX t 0).const_mul 2
    rw [show (fun ω ↦ (X_raw t ω - X_raw 0 ω) ^ 2) = fun ω ↦
      (X_raw t ω * X_raw t ω - 2 * (X_raw t ω * X_raw 0 ω)) + X_raw 0 ω * X_raw 0 ω from
      funext fun ω ↦ by ring, integral_add h12 (hint_XX 0 0),
      integral_sub (hint_XX t t) h2m, integral_const_mul, hcov_XX t t, hcov_XX t 0, hcov_XX 0 0,
      sub_self, zero_sub, hr_even t]; ring
  have hcross_lim : Tendsto (fun n ↦ ∫ ω, S_raw n ω * (X_raw t ω - X_raw 0 ω) ∂P)
      atTop (𝓝 (2 * (r 0 - r t))) := by
    have hcr_val : ∀ n, ∫ ω, S_raw n ω * (X_raw t ω - X_raw 0 ω) ∂P =
        ∑ k ∈ Finset.range (n + 1), (t / ((n : ℝ) + 1)) *
          (-deriv r (t - pt n k) - (-deriv r (0 - pt n k))) := fun n ↦ by
      have hk : ∀ k ∈ Finset.range (n + 1), Integrable (fun ω ↦ (t / ((n : ℝ) + 1)) *
          (V_raw (pt n k) ω * X_raw t ω - V_raw (pt n k) ω * X_raw 0 ω)) P := fun k _ ↦
        ((hint_VX _ _).sub (hint_VX _ _)).const_mul _
      rw [show (fun ω ↦ S_raw n ω * (X_raw t ω - X_raw 0 ω)) = fun ω ↦
          ∑ k ∈ Finset.range (n + 1), (t / ((n : ℝ) + 1)) *
            (V_raw (pt n k) ω * X_raw t ω - V_raw (pt n k) ω * X_raw 0 ω) from
        funext (hS_cr_eq n), integral_finsetSum _ hk]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_const_mul, integral_sub (hint_VX _ _) (hint_VX _ _), hcov_VX, hcov_VX]
    simp_rw [hcr_val]
    have hdr_cont : Continuous (deriv r) := hr_cd2.continuous_deriv (by norm_num)
    have hf_cont : Continuous fun s ↦ -deriv r (t - s) - (-deriv r (0 - s)) :=
      (hdr_cont.comp (continuous_const.sub continuous_id)).neg.sub
        (hdr_cont.comp (continuous_const.sub continuous_id)).neg
    have hlim := tendsto_riemannSum_intervalIntegral hf_cont t
    rw [intervalIntegral_neg_deriv_sub hr_cd2 hr_even t] at hlim
    exact hlim.congr fun _ ↦ rfl
  have hsq_lim : Tendsto (fun n ↦ ∫ ω, S_raw n ω ^ 2 ∂P) atTop (𝓝 (2 * (r 0 - r t))) := by
    have hsq_val : ∀ n, ∫ ω, S_raw n ω ^ 2 ∂P = ∑ j ∈ Finset.range (n + 1), (t / ((n : ℝ) + 1)) *
        ∑ k ∈ Finset.range (n + 1), (t / ((n : ℝ) + 1)) * (-deriv^[2] r (pt n k - pt n j)) :=
      fun n ↦ by
        have hjk : ∀ j k, Integrable (fun ω ↦ ((t / ((n : ℝ) + 1)) * (t / ((n : ℝ) + 1))) *
            (V_raw (pt n j) ω * V_raw (pt n k) ω)) P := fun j k ↦ (hint_VV _ _).const_mul _
        have hj : ∀ j ∈ Finset.range (n + 1), Integrable (fun ω ↦ ∑ k ∈ Finset.range (n + 1),
            ((t / ((n : ℝ) + 1)) * (t / ((n : ℝ) + 1))) *
              (V_raw (pt n j) ω * V_raw (pt n k) ω)) P :=
          fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hjk j k
        rw [show (fun ω ↦ S_raw n ω ^ 2) = fun ω ↦ ∑ j ∈ Finset.range (n + 1),
            ∑ k ∈ Finset.range (n + 1), ((t / ((n : ℝ) + 1)) * (t / ((n : ℝ) + 1))) *
              (V_raw (pt n j) ω * V_raw (pt n k) ω) from funext (hS_sq_eq n),
          integral_finsetSum _ hj]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_finsetSum _ fun k _ ↦ hjk j k, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [integral_const_mul, hcov_VV]; ring
    simp_rw [hsq_val]; exact tendsto_double_riemannSum_intervalIntegral hr_cd2 hr_even t
  have hint_err : ∀ n, ∫ ω, (X_raw 0 ω + S_raw n ω - X_raw t ω) ^ 2 ∂P =
      ∫ ω, S_raw n ω ^ 2 ∂P - 2 * ∫ ω, S_raw n ω * (X_raw t ω - X_raw 0 ω) ∂P +
        ∫ ω, (X_raw t ω - X_raw 0 ω) ^ 2 ∂P := fun n ↦ by
    have hsub_int : Integrable (fun ω ↦ S_raw n ω ^ 2 -
        2 * (S_raw n ω * (X_raw t ω - X_raw 0 ω))) P :=
      (hS_sq_int n).sub ((hS_cr_int n).const_mul 2)
    have h2cr : Integrable (fun ω ↦ 2 * (S_raw n ω * (X_raw t ω - X_raw 0 ω))) P :=
      (hS_cr_int n).const_mul 2
    rw [show (fun ω ↦ (X_raw 0 ω + S_raw n ω - X_raw t ω) ^ 2) = fun ω ↦
        (S_raw n ω ^ 2 - 2 * (S_raw n ω * (X_raw t ω - X_raw 0 ω))) +
          (X_raw t ω - X_raw 0 ω) ^ 2 from funext fun ω ↦ by ring,
      integral_add hsub_int hX_sq_int, integral_sub (hS_sq_int n) h2cr, integral_const_mul]
  refine ⟨fun n ↦ ?_, ?_⟩
  · have hsub_int : Integrable (fun ω ↦ S_raw n ω ^ 2 -
        2 * (S_raw n ω * (X_raw t ω - X_raw 0 ω))) P :=
      (hS_sq_int n).sub ((hS_cr_int n).const_mul 2)
    rw [show (fun ω ↦ (X_raw 0 ω + ∑ k ∈ Finset.range (n + 1),
        (t / ((n : ℝ) + 1)) * V_raw ((k : ℝ) * (t / ((n : ℝ) + 1))) ω - X_raw t ω) ^ 2) =
        fun ω ↦ (S_raw n ω ^ 2 - 2 * (S_raw n ω * (X_raw t ω - X_raw 0 ω))) +
          (X_raw t ω - X_raw 0 ω) ^ 2 from funext fun ω ↦ by dsimp [S_raw, pt]; ring]
    exact hsub_int.add hX_sq_int
  · simpa [S_raw, pt] using (by
      simp_rw [hint_err, hX_int_sq]
      convert (hsq_lim.sub (hcross_lim.const_mul 2)).add tendsto_const_nhds using 1
      ring : Tendsto (fun n ↦ ∫ ω, (X_raw 0 ω + S_raw n ω - X_raw t ω) ^ 2 ∂P) atTop (𝓝 0))

private lemma ae_eq_of_tendsto_riemannSum_l2_err {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X0 Xt : Ω → ℝ} {V V_raw : ℝ → Ω → ℝ} (hV_mod : IsModification P V_raw V)
    (hV_cont : ∀ ω, Continuous (V · ω)) (hX0_m : Measurable X0) (hXt_m : Measurable Xt)
    (hVraw_m : ∀ s, Measurable (V_raw s)) (t : ℝ)
    (hR_int : ∀ n : ℕ, Integrable (fun ω ↦ (X0 ω + ∑ k ∈ Finset.range (n + 1),
      (t / ((n : ℝ) + 1)) * V_raw ((k : ℝ) * (t / ((n : ℝ) + 1))) ω - Xt ω) ^ 2) P)
    (herr : Tendsto (fun n : ℕ ↦ ∫ ω, (X0 ω + ∑ k ∈ Finset.range (n + 1),
      (t / ((n : ℝ) + 1)) * V_raw ((k : ℝ) * (t / ((n : ℝ) + 1))) ω - Xt ω) ^ 2 ∂P)
      atTop (𝓝 0)) :
    Xt =ᵐ[P] fun ω ↦ X0 ω + ∫ s in (0 : ℝ)..t, V s ω := by
  let pt : ℕ → ℕ → ℝ := fun n k ↦ (k : ℝ) * (t / ((n : ℝ) + 1))
  let R : ℕ → Ω → ℝ := fun n ω ↦
    X0 ω + ∑ k ∈ Finset.range (n + 1), (t / ((n : ℝ) + 1)) * V (pt n k) ω
  let R_raw : ℕ → Ω → ℝ := fun n ω ↦
    X0 ω + ∑ k ∈ Finset.range (n + 1), (t / ((n : ℝ) + 1)) * V_raw (pt n k) ω
  have hlint_lim : Tendsto (fun n ↦ ∫⁻ ω, ENNReal.ofReal ((R_raw n ω - Xt ω) ^ 2) ∂P)
      atTop (𝓝 0) := by
    have h1 := ENNReal.continuous_ofReal.continuousAt.tendsto.comp herr
    simp only [Function.comp_def, ENNReal.ofReal_zero] at h1
    exact h1.congr fun n ↦
      ofReal_integral_eq_lintegral_ofReal (hR_int n) (.of_forall fun _ ↦ sq_nonneg _)
  have hm_err : ∀ n, Measurable fun ω ↦ ENNReal.ofReal ((R_raw n ω - Xt ω) ^ 2) := fun n ↦
    (((hX0_m.add (Finset.measurable_sum _ fun k _ ↦
      (hVraw_m (pt n k)).const_mul _)).sub hXt_m).pow_const 2).ennreal_ofReal
  let L : Ω → ℝ≥0∞ := fun ω ↦ liminf (fun n ↦ ENNReal.ofReal ((R_raw n ω - Xt ω) ^ 2)) atTop
  have hL_ae : L =ᵐ[P] 0 := (lintegral_eq_zero_iff (Measurable.liminf hm_err)).mp
    (le_antisymm ((lintegral_liminf_le hm_err).trans_eq hlint_lim.liminf_eq) bot_le)
  have hR_ae : ∀ᵐ ω ∂P, ∀ n : ℕ, R n ω = R_raw n ω := by
    rw [ae_all_iff]; intro n
    have hsum : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range (n + 1), V (pt n k) ω = V_raw (pt n k) ω :=
      (ae_ball_iff (Finset.finite_toSet _).countable).mpr fun k _ ↦ (hV_mod (pt n k)).symm
    filter_upwards [hsum] with ω hω
    simp only [R, R_raw]; congr 1; exact Finset.sum_congr rfl fun k hk ↦ by rw [hω k hk]
  filter_upwards [hL_ae, hR_ae] with ω hω_L hω_R
  have hlim_R : Tendsto (fun n ↦ R n ω) atTop (𝓝 (X0 ω + ∫ s in (0 : ℝ)..t, V s ω)) := by
    simpa [R] using (tendsto_riemannSum_intervalIntegral (hV_cont ω) t).const_add (X0 ω)
  have hlim_enn : Tendsto (fun n ↦ ENNReal.ofReal ((R_raw n ω - Xt ω) ^ 2)) atTop
      (𝓝 (ENNReal.ofReal (((X0 ω + ∫ s in (0 : ℝ)..t, V s ω) - Xt ω) ^ 2))) := by
    rw [show (fun n ↦ ENNReal.ofReal ((R_raw n ω - Xt ω) ^ 2)) =
      fun n ↦ ENNReal.ofReal ((R n ω - Xt ω) ^ 2) from funext fun n ↦ by rw [hω_R n]]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((hlim_R.sub tendsto_const_nhds).pow 2)
  have hzero_enn : ENNReal.ofReal (((X0 ω + ∫ s in (0 : ℝ)..t, V s ω) - Xt ω) ^ 2) = 0 := by
    have : L ω = 0 := hω_L
    rwa [show L ω = ENNReal.ofReal (((X0 ω + ∫ s in (0 : ℝ)..t, V s ω) - Xt ω) ^ 2) from
      hlim_enn.liminf_eq] at this
  exact (sub_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (ENNReal.ofReal_eq_zero.mp hzero_enn) (sq_nonneg _)))).symm

private lemma isModification_integral_velocity {r : ℝ → ℝ}
    (hK : IsCovarianceKernel (jointJetKernel r)) (hr_cd2 : ContDiff ℝ 2 r)
    {V : ℝ → ((ℝ × Bool) → ℝ) → ℝ}
    (hV_mod : IsModification (gaussianProcessLaw 0 (jointJetKernel r) hK)
      (fun t ω ↦ ω (t, true)) V) (hV_cont : ∀ ω, Continuous (V · ω)) :
    IsModification (gaussianProcessLaw 0 (jointJetKernel r) hK)
      (fun t ω ↦ ω (t, false)) (fun t ω ↦ ω (0, false) + ∫ s in (0 : ℝ)..t, V s ω) := by
  let P := gaussianProcessLaw 0 (jointJetKernel r) hK
  have hgp := isGaussianProcess_eval_gaussianProcessLaw 0 (jointJetKernel r) hK
  have hX_raw_stat := isStationaryCenteredGaussianProcess_raw hK
  have hint_prod : ∀ p q : ℝ × Bool, Integrable (fun ω : (ℝ × Bool) → ℝ ↦ ω p * ω q) P :=
    fun p q ↦ (hgp.hasGaussianLaw_eval p).memLp_two.integrable_mul
      (hgp.hasGaussianLaw_eval q).memLp_two
  intro t
  obtain ⟨hR_int, herr⟩ := riemannSum_l2_err_tendsto hr_cd2 (r_even hX_raw_stat)
    (X_raw := fun s (ω : (ℝ × Bool) → ℝ) ↦ ω (s, false))
    (V_raw := fun s (ω : (ℝ × Bool) → ℝ) ↦ ω (s, true))
    (fun a b ↦ hint_prod (a, false) (b, false)) (fun a b ↦ hint_prod (a, true) (b, false))
    (fun a b ↦ hint_prod (a, true) (b, true))
    (fun a b ↦ by simpa [jointJetKernel_false_false] using cov_eval_raw hK (a, false) (b, false))
    (fun a b ↦ by simpa [jointJetKernel_true_false] using cov_eval_raw hK (a, true) (b, false))
    (fun a b ↦ by simpa [jointJetKernel_true_true] using cov_eval_raw hK (a, true) (b, true)) t
  exact ae_eq_of_tendsto_riemannSum_l2_err hV_mod hV_cont
    (measurable_pi_apply (0, false)) (measurable_pi_apply (t, false))
    (fun s ↦ measurable_pi_apply (s, true)) t hR_int herr

/-- **Modular `C¹`-Sample-Path Realization Theorem**: any `C²` autocorrelation function `r`
whose joint position–velocity kernel `jointJetKernel r` is positive semidefinite and whose second
derivative `deriv^[2] r` is locally Lipschitz at `0` on `[-2K, 2K]` is realized by a genuine
`C¹`-sample-path stationary centered Gaussian process `(Ω, P, X)`. -/
theorem exists_smooth_stationaryCenteredGaussianProcess {r : ℝ → ℝ}
    (hK : IsCovarianceKernel (jointJetKernel r)) (hr_cd2 : ContDiff ℝ 2 r)
    (hr_lip : ∀ K : ℕ, ∃ C : ℝ, ∀ h ∈ Set.Icc (-(2 * (K : ℝ))) (2 * (K : ℝ)),
      |deriv^[2] r h - deriv^[2] r 0| ≤ C * |h|) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℝ → Ω → ℝ),
      IsProbabilityMeasure P ∧ IsStationaryCenteredGaussianProcess X P r ∧
      (∀ ω, ContDiff ℝ 1 (fun t ↦ X t ω)) := by
  let P := gaussianProcessLaw 0 (jointJetKernel r) hK
  obtain ⟨V, hV_mod, hV_cont⟩ := exists_continuous_velocity_mod hK hr_lip
  let X_raw : ℝ → ((ℝ × Bool) → ℝ) → ℝ := fun t ω ↦ ω (t, false)
  let X : ℝ → ((ℝ × Bool) → ℝ) → ℝ := fun t ω ↦ X_raw 0 ω + ∫ s in (0 : ℝ)..t, V s ω
  have hX_mod : IsModification P X_raw X :=
    isModification_integral_velocity hK hr_cd2 hV_mod hV_cont
  have hX_raw_stat := isStationaryCenteredGaussianProcess_raw hK
  refine ⟨(ℝ × Bool) → ℝ, inferInstance, P, X, inferInstance, ?_, fun ω ↦ ?_⟩
  · rw [isStationaryCenteredGaussianProcess_iff]
    refine ⟨hX_raw_stat.isGaussianProcess.congr hX_mod, fun t ↦ ?_, fun s t ↦ ?_⟩
    · rw [integral_congr_ae (hX_mod t).symm]; exact hX_raw_stat.integral_eq_zero t
    · have hprod : (fun ω ↦ X s ω * X (s + t) ω) =ᵐ[P] fun ω ↦ X_raw s ω * X_raw (s + t) ω := by
        filter_upwards [hX_mod s, hX_mod (s + t)] with ω h1 h2; rw [← h1, ← h2]
      rw [integral_congr_ae hprod]
      simpa [sub_add_cancel] using hX_raw_stat.cov_sub s (s + t)
  · rw [contDiff_one_iff_deriv]
    have hd : ∀ t : ℝ, HasDerivAt (fun u ↦ X u ω) (V t ω) t := fun t ↦
      ((hV_cont ω).integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (X_raw 0 ω)
    refine ⟨fun t ↦ (hd t).differentiableAt, ?_⟩
    rw [show deriv (fun u ↦ X u ω) = fun t ↦ V t ω from funext fun t ↦ (hd t).deriv]
    exact hV_cont ω

/-- **`C¹`-Sample-Path Realization from Nonnegative Power Spectral Density**: any autocorrelation
function `r` given by `r t = c * ∫ ω, S ω * cos (ω * t)` with `0 ≤ c`, `0 ≤ S`,
`(1 + ω²) S(ω) ∈ L¹`, and locally Lipschitz `deriv^[2] r` at `0` admits a genuine `C¹`-sample-path
stationary centered Gaussian process realization. -/
theorem exists_smooth_stationaryCenteredGaussianProcess_of_nonneg_psd {r S : ℝ → ℝ}
    (hS_nn : ∀ ω, 0 ≤ S ω) (hS0_int : Integrable S)
    (hS2_int : Integrable (fun ω ↦ ω ^ 2 * S ω)) {c : ℝ} (hc : 0 ≤ c)
    (hr : ∀ t, r t = c * ∫ ω, S ω * Real.cos (ω * t))
    (hr_lip : ∀ K : ℕ, ∃ C : ℝ, ∀ h ∈ Set.Icc (-(2 * (K : ℝ))) (2 * (K : ℝ)),
      |deriv^[2] r h - deriv^[2] r 0| ≤ C * |h|) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℝ → Ω → ℝ),
      IsProbabilityMeasure P ∧ IsStationaryCenteredGaussianProcess X P r ∧
      (∀ ω, ContDiff ℝ 1 (fun t ↦ X t ω)) :=
  exists_smooth_stationaryCenteredGaussianProcess
    (isCovarianceKernel_jointJetKernel_of_nonneg_psd hS_nn hS0_int hS2_int hc hr)
    (spectral_derivs_of_nonneg_psd hS_nn hS0_int hS2_int hr).1 hr_lip

end Papers.arxiv_2605_25278
