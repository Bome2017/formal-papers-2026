module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhexiao Lin, Peter J. Bickel, Peng Ding,
   "Introducing the b-value: combining unbiased and biased estimators from a sensitivity
   analysis perspective", arXiv:2602.16310 (v1), https://arxiv.org/abs/2602.16310v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.CDF
public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.Distributions.FoldedNormal.Quantile
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Gaussian.Quantile
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Independence

/-!
# Problem Setup and Core Definitions for Combining Unbiased and Biased Estimators

This module defines the univariate normal model, confidence interval validity and monotonicity
conditions, the b-value, the three canonical combined point estimators (precision-weighted,
pretest, and soft-thresholding), standard normal and folded-normal distribution helpers, and the
orthogonal Gaussian decomposition underlying the exact distribution and coverage formulas.

## Main declarations

- `stdNormalCdf`, `stdNormalPdf`, `stdNormalUpperQuantile`: standard normal CDF $\Phi$, density
  $\phi$, and upper quantile $c_\alpha = \Phi^{-1}(1 - \alpha)$.
- `bivariateLaw`: canonical joint Gaussian law of independent $\hat\tau_0 \sim N(\tau, \sigma_0^2)$
  and $\hat\tau_1 \sim N(\tau + \Delta, \sigma_1^2)$.
- `IsValidCI`, `IsMonotoneCI`, `bValue`: uniform bias-aware confidence interval validity,
  monotonicity in $(b, \zeta)$, and the b-value $b^*(\zeta) \in [0, \infty]$.
- `pwEstimator`, `ptEstimator`, `stEstimator`: precision-weighted, pretest, and soft-thresholding
  point estimators.
- `hasLaw_stdPW_diff_pair`: joint independence and standard normal decomposition of the
  standardized precision-weighted error and standardized estimator difference.

## Source correspondence

Corresponds to Section 2 (`sec:setup`, `ass:normal`, `def:CI`, `eq:coverage`, `asp:monotonicity`,
`def:b`, `eq:b`, `sec:point`) of `arXiv:2602.16310v1`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2602_16310

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

/-! ### Standard Normal CDF, Density, and Upper Quantile -/

/-- Standard normal cumulative distribution function $\Phi(x)$. -/
noncomputable def stdNormalCdf (x : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) x

/-- Standard normal probability density function $\phi(x)$. -/
noncomputable def stdNormalPdf (x : ℝ) : ℝ :=
  gaussianPDFReal 0 1 x

/-- The $(1 - \alpha)$ upper quantile $c_\alpha$ of the standard normal distribution. -/
noncomputable def stdNormalUpperQuantile (α : ℝ) : ℝ :=
  (gaussianReal 0 1).quantile (1 - α)

theorem stdNormalCdf_def (x : ℝ) :
    stdNormalCdf x = cdf (gaussianReal 0 1) x := by rfl

theorem stdNormalPdf_def (x : ℝ) :
    stdNormalPdf x = gaussianPDFReal 0 1 x := by rfl

theorem stdNormalUpperQuantile_def (α : ℝ) :
    stdNormalUpperQuantile α = (gaussianReal 0 1).quantile (1 - α) := by rfl

/-- Standard normal CDF symmetry $\Phi(-x) = 1 - \Phi(x)$. -/
theorem stdNormalCdf_neg (x : ℝ) : stdNormalCdf (-x) = 1 - stdNormalCdf x :=
  TauCeti.Probability.cdf_gaussianReal_zero_one_neg x

/-- Standard normal CDF at zero is $1/2$. -/
@[simp]
theorem stdNormalCdf_zero : stdNormalCdf 0 = 1 / 2 :=
  TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero

/-- Standard normal CDF is strictly increasing. -/
theorem strictMono_stdNormalCdf : StrictMono stdNormalCdf :=
  TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero

/-- Derivative of $\Phi$ is $\phi$. -/
theorem hasDerivAt_stdNormalCdf (x : ℝ) :
    HasDerivAt stdNormalCdf (stdNormalPdf x) x :=
  TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x

/-- Standard normal CDF is continuous. -/
theorem continuous_stdNormalCdf : Continuous stdNormalCdf :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_stdNormalCdf x).continuousAt

/-- Standard normal CDF lies in $(0, 1)$. -/
theorem stdNormalCdf_pos (x : ℝ) : 0 < stdNormalCdf x :=
  TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x

/-- Standard normal CDF is strictly less than $1$. -/
theorem stdNormalCdf_lt_one (x : ℝ) : stdNormalCdf x < 1 :=
  TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero x

/-- Standard normal CDF tends to $0$ at $-\infty$. -/
theorem tendsto_stdNormalCdf_atBot : Tendsto stdNormalCdf atBot (𝓝 0) :=
  tendsto_cdf_atBot (gaussianReal 0 1)

/-- Standard normal CDF tends to $1$ at $+\infty$. -/
theorem tendsto_stdNormalCdf_atTop : Tendsto stdNormalCdf atTop (𝓝 1) :=
  tendsto_cdf_atTop (gaussianReal 0 1)

/-- Standard normal density is even: $\phi(-x) = \phi(x)$. -/
theorem stdNormalPdf_neg (x : ℝ) : stdNormalPdf (-x) = stdNormalPdf x := by
  simp [stdNormalPdf, gaussianPDFReal]

/-- Standard normal density is strictly positive. -/
theorem stdNormalPdf_pos (x : ℝ) : 0 < stdNormalPdf x :=
  gaussianPDFReal_pos 0 1 x one_ne_zero

/-- Standard normal density is continuous. -/
theorem continuous_stdNormalPdf : Continuous stdNormalPdf := by
  unfold stdNormalPdf gaussianPDFReal
  fun_prop

/-- $\Phi(c_\alpha) = 1 - \alpha$ for $\alpha \in (0, 1)$. -/
theorem stdNormalCdf_upperQuantile {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    stdNormalCdf (stdNormalUpperQuantile α) = 1 - α := by
  have hmem : 1 - α ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  simpa [stdNormalCdf, stdNormalUpperQuantile] using
    Measure.cdf_quantile (gaussianReal 0 1) continuous_stdNormalCdf hmem.1 hmem.2

/-- $c_\alpha > 0$ for $\alpha \in (0, 1/2)$. -/
theorem stdNormalUpperQuantile_pos {α : ℝ} (hα0 : 0 < α) (hαhalf : α < 1 / 2) :
    0 < stdNormalUpperQuantile α := by
  have h1 : α < 1 := by linarith
  have hcdf : stdNormalCdf 0 < stdNormalCdf (stdNormalUpperQuantile α) := by
    rw [stdNormalCdf_zero, stdNormalCdf_upperQuantile hα0 h1]
    linarith
  exact strictMono_stdNormalCdf.lt_iff_lt.mp hcdf

/-- $c_{\alpha/2} > 0$ for $\alpha \in (0, 1)$. -/
theorem stdNormalUpperQuantile_half_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < stdNormalUpperQuantile (α / 2) :=
  stdNormalUpperQuantile_pos (by linarith) (by linarith)

/-- Standard normal density satisfies $\phi(a) < \phi(b)$ when $|b| < |a|$. -/
theorem stdNormalPdf_lt_of_abs_lt {a b : ℝ} (h : |b| < |a|) :
    stdNormalPdf a < stdNormalPdf b := by
  have hsq : b ^ 2 < a ^ 2 := sq_lt_sq.mpr h
  simp only [stdNormalPdf, gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  exact Real.exp_lt_exp.mpr (by linarith)

/-! ### Folded Normal Interval Probability API -/

/-- The folded normal interval probability $H(L, \mu) = \Phi(L - \mu) - \Phi(-L - \mu)$. -/
noncomputable def foldedNormalProb (L μ : ℝ) : ℝ :=
  stdNormalCdf (L - μ) - stdNormalCdf (-L - μ)

theorem foldedNormalProb_def (L μ : ℝ) :
    foldedNormalProb L μ = stdNormalCdf (L - μ) - stdNormalCdf (-L - μ) := by rfl

/-- $H(L, \mu)$ equals the CDF of `foldedNormalMeasure μ 1` at $L \ge 0$. -/
theorem foldedNormalProb_eq_cdf {L : ℝ} (hL : 0 ≤ L) (μ : ℝ) :
    foldedNormalProb L μ = cdf (TauCeti.Probability.foldedNormalMeasure μ 1) L := by
  rw [TauCeti.Probability.cdf_foldedNormalMeasure_eq_sub_of_nonneg one_pos hL]
  simp [foldedNormalProb, stdNormalCdf]

/-- $H(L, -\mu) = H(L, \mu)$ (evenness in $\mu$). -/
theorem foldedNormalProb_neg (L μ : ℝ) :
    foldedNormalProb L (-μ) = foldedNormalProb L μ := by
  simp only [foldedNormalProb, sub_neg_eq_add]
  have h1 : stdNormalCdf (L + μ) = 1 - stdNormalCdf (-L - μ) := by
    rw [← stdNormalCdf_neg]; ring_nf
  have h2 : stdNormalCdf (-L + μ) = 1 - stdNormalCdf (L - μ) := by
    rw [← stdNormalCdf_neg]; ring_nf
  linarith

/-- $H(L, |\mu|) = H(L, \mu)$. -/
theorem foldedNormalProb_abs (L μ : ℝ) :
    foldedNormalProb L |μ| = foldedNormalProb L μ := by
  rcases le_total 0 μ with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, foldedNormalProb_neg]

/-- $H(0, \mu) = 0$. -/
@[simp]
theorem foldedNormalProb_zero_left (μ : ℝ) : foldedNormalProb 0 μ = 0 := by
  simp [foldedNormalProb]

/-- Derivative of $\mu \mapsto H(L, \mu)$ is $\phi(L + \mu) - \phi(L - \mu)$. -/
theorem hasDerivAt_foldedNormalProb_right (L μ : ℝ) :
    HasDerivAt (fun m ↦ foldedNormalProb L m)
      (stdNormalPdf (L + μ) - stdNormalPdf (L - μ)) μ := by
  have hg1 : HasDerivAt (fun m ↦ L - m) (-1) μ := (hasDerivAt_id μ).const_sub L
  have hg2 : HasDerivAt (fun m ↦ -L - m) (-1) μ := (hasDerivAt_id μ).const_sub (-L)
  have h1 : HasDerivAt (fun m ↦ stdNormalCdf (L - m)) (stdNormalPdf (L - μ) * (-1)) μ :=
    (hasDerivAt_stdNormalCdf (L - μ)).comp μ hg1
  have h2 : HasDerivAt (fun m ↦ stdNormalCdf (-L - m)) (stdNormalPdf (-L - μ) * (-1)) μ :=
    (hasDerivAt_stdNormalCdf (-L - μ)).comp μ hg2
  have hsub := h1.sub h2
  have hpdf : stdNormalPdf (-L - μ) = stdNormalPdf (L + μ) := by
    rw [← stdNormalPdf_neg]; congr 1; ring
  have hval : stdNormalPdf (L - μ) * (-1) - stdNormalPdf (-L - μ) * (-1) =
      stdNormalPdf (L + μ) - stdNormalPdf (L - μ) := by
    rw [hpdf]; ring
  rw [hval] at hsub
  exact hsub

/-- Derivative of $L \mapsto H(L, \mu)$ is $\phi(L - \mu) + \phi(L + \mu)$. -/
theorem hasDerivAt_foldedNormalProb_left (L μ : ℝ) :
    HasDerivAt (fun x ↦ foldedNormalProb x μ)
      (stdNormalPdf (L - μ) + stdNormalPdf (L + μ)) L := by
  have hg1 : HasDerivAt (fun x ↦ x - μ) 1 L := (hasDerivAt_id L).sub_const μ
  have hg2 : HasDerivAt (fun x ↦ -x - μ) (-1) L := (hasDerivAt_id L).neg.sub_const μ
  have h1 : HasDerivAt (fun x ↦ stdNormalCdf (x - μ)) (stdNormalPdf (L - μ) * 1) L :=
    (hasDerivAt_stdNormalCdf (L - μ)).comp L hg1
  have h2 : HasDerivAt (fun x ↦ stdNormalCdf (-x - μ)) (stdNormalPdf (-L - μ) * (-1)) L :=
    (hasDerivAt_stdNormalCdf (-L - μ)).comp L hg2
  have hsub := h1.sub h2
  have hpdf : stdNormalPdf (-L - μ) = stdNormalPdf (L + μ) := by
    rw [← stdNormalPdf_neg]; congr 1; ring
  have hval : stdNormalPdf (L - μ) * 1 - stdNormalPdf (-L - μ) * (-1) =
      stdNormalPdf (L - μ) + stdNormalPdf (L + μ) := by
    rw [hpdf]; ring
  rw [hval] at hsub
  exact hsub

/-- $\mu \mapsto H(L, \mu)$ is strictly decreasing on $[0, \infty)$ when $L > 0$. -/
theorem strictAntiOn_foldedNormalProb_Ici {L : ℝ} (hL : 0 < L) :
    StrictAntiOn (foldedNormalProb L) (Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) ?_ ?_
  · exact (continuous_iff_continuousAt.mpr fun m ↦
      (hasDerivAt_foldedNormalProb_right L m).continuousAt).continuousOn
  · intro m hm
    rw [interior_Ici, mem_Ioi] at hm
    rw [(hasDerivAt_foldedNormalProb_right L m).deriv]
    have habs : |L - m| < |L + m| := by
      rw [abs_of_pos (show 0 < L + m by linarith), abs_lt]
      constructor <;> linarith
    linarith [stdNormalPdf_lt_of_abs_lt habs]

/-- $H(L, \mu_2) \le H(L, \mu_1)$ whenever $L \ge 0$ and $|\mu_1| \le |\mu_2|$. -/
theorem foldedNormalProb_le_of_abs_le {L μ₁ μ₂ : ℝ} (hL : 0 ≤ L) (h : |μ₁| ≤ |μ₂|) :
    foldedNormalProb L μ₂ ≤ foldedNormalProb L μ₁ := by
  rcases hL.eq_or_lt with rfl | hLpos
  · simp
  · rw [← foldedNormalProb_abs L μ₁, ← foldedNormalProb_abs L μ₂]
    exact (strictAntiOn_foldedNormalProb_Ici hLpos).antitoneOn (abs_nonneg μ₁) (abs_nonneg μ₂) h

/-- $L \mapsto H(L, \mu)$ is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_foldedNormalProb_left (μ : ℝ) :
    StrictMono (fun L ↦ foldedNormalProb L μ) := by
  refine strictMono_of_deriv_pos (fun L ↦ ?_)
  rw [(hasDerivAt_foldedNormalProb_left L μ).deriv]
  exact add_pos (stdNormalPdf_pos _) (stdNormalPdf_pos _)

/-- $H(L, \mu)$ is continuous jointly in $(L, \mu)$. -/
theorem continuous_foldedNormalProb : Continuous (fun p : ℝ × ℝ ↦ foldedNormalProb p.1 p.2) := by
  unfold foldedNormalProb
  exact (continuous_stdNormalCdf.comp (continuous_fst.sub continuous_snd)).sub
    (continuous_stdNormalCdf.comp (continuous_fst.neg.sub continuous_snd))

/-- $H(L, \mu) \in [0, 1]$ for all $L \ge 0$ and $\mu \in \mathbb{R}$. -/
theorem foldedNormalProb_nonneg {L : ℝ} (hL : 0 ≤ L) (μ : ℝ) :
    0 ≤ foldedNormalProb L μ := by
  have := (strictMono_foldedNormalProb_left μ).monotone hL
  simpa using this

/-- $H(L, \mu) < 1$ for all $L, \mu \in \mathbb{R}$. -/
theorem foldedNormalProb_lt_one (L μ : ℝ) : foldedNormalProb L μ < 1 := by
  unfold foldedNormalProb
  linarith [stdNormalCdf_lt_one (L - μ), stdNormalCdf_pos (-L - μ)]

/-- $H(L, \mu) \to 1$ as $L \to +\infty$. -/
theorem tendsto_foldedNormalProb_left_atTop (μ : ℝ) :
    Tendsto (fun L ↦ foldedNormalProb L μ) atTop (𝓝 1) := by
  unfold foldedNormalProb
  have h1 : Tendsto (fun L : ℝ ↦ stdNormalCdf (L - μ)) atTop (𝓝 1) := by
    refine tendsto_stdNormalCdf_atTop.comp ?_
    simpa [sub_eq_add_neg] using
      (tendsto_atTop_add_const_right (α := ℝ) atTop (-μ) tendsto_id)
  have h2 : Tendsto (fun L : ℝ ↦ stdNormalCdf (-L - μ)) atTop (𝓝 0) := by
    refine tendsto_stdNormalCdf_atBot.comp ?_
    simpa [sub_eq_add_neg] using
      (tendsto_atBot_add_const_right (α := ℝ) atTop (-μ) (tendsto_neg_atTop_atBot.comp tendsto_id))
  simpa using h1.sub h2

/-- $H(L, \mu) \to 0$ as $\mu \to +\infty$. -/
theorem tendsto_foldedNormalProb_right_atTop (L : ℝ) :
    Tendsto (fun μ ↦ foldedNormalProb L μ) atTop (𝓝 0) := by
  unfold foldedNormalProb
  have hsub (c : ℝ) : Tendsto (fun μ : ℝ ↦ c - μ) atTop atBot := by
    have heq : (fun μ : ℝ ↦ c - μ) = (fun x : ℝ ↦ c + x) ∘ (fun μ : ℝ ↦ -μ) := by
      funext μ; dsimp only [Function.comp]; ring
    rw [heq]
    exact (tendsto_atBot_add_const_left (α := ℝ) atBot c tendsto_id).comp tendsto_neg_atTop_atBot
  have h1 : Tendsto (fun μ : ℝ ↦ stdNormalCdf (L - μ)) atTop (𝓝 0) :=
    tendsto_stdNormalCdf_atBot.comp (hsub L)
  have h2 : Tendsto (fun μ : ℝ ↦ stdNormalCdf (-L - μ)) atTop (𝓝 0) :=
    tendsto_stdNormalCdf_atBot.comp (hsub (-L))
  simpa using h1.sub h2

/-- For $Z \sim N(\mu, 1)$ and $L \ge 0$, $P(|Z| \le L) = H(L, \mu)$. -/
theorem measureReal_abs_le_gaussianReal_one (μ : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    (gaussianReal μ 1).real {x : ℝ | |x| ≤ L} = foldedNormalProb L μ := by
  have hset : {x : ℝ | |x| ≤ L} = Icc (-L) L := by
    ext x; simp [abs_le]
  rw [hset, TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one μ one_ne_zero
    (by linarith) Ioo_subset_Icc_self Subset.rfl]
  simp [foldedNormalProb, stdNormalCdf]

/-! ### Univariate Setup (Section 2) -/

/-- Variance ratio $\gamma = \sigma_0^2 / \sigma_1^2$. -/
noncomputable def varianceRatio (σ₀ σ₁ : ℝ) : ℝ :=
  σ₀ ^ 2 / σ₁ ^ 2

/-- Standard deviation $\sigma = \sqrt{\sigma_0^2 + \sigma_1^2}$ of $\hat\tau_1 - \hat\tau_0$. -/
noncomputable def diffStd (σ₀ σ₁ : ℝ) : ℝ :=
  √(σ₀ ^ 2 + σ₁ ^ 2)

theorem varianceRatio_def (σ₀ σ₁ : ℝ) : varianceRatio σ₀ σ₁ = σ₀ ^ 2 / σ₁ ^ 2 := by rfl

theorem diffStd_def (σ₀ σ₁ : ℝ) : diffStd σ₀ σ₁ = √(σ₀ ^ 2 + σ₁ ^ 2) := by rfl

/-- $\gamma > 0$ when $\sigma_0 > 0$ and $\sigma_1 > 0$. -/
theorem varianceRatio_pos {σ₀ σ₁ : ℝ} (h₀ : 0 < σ₀) (h₁ : 0 < σ₁) :
    0 < varianceRatio σ₀ σ₁ := by
  unfold varianceRatio; positivity

/-- $\sigma > 0$ when $\sigma_0 > 0$ and $\sigma_1 > 0$. -/
theorem diffStd_pos {σ₀ σ₁ : ℝ} (h₀ : 0 < σ₀) (h₁ : 0 < σ₁) :
    0 < diffStd σ₀ σ₁ := by
  unfold diffStd; positivity

/-- Key algebraic relation $\sigma = \sigma_0 \sqrt{(1 + \gamma) / \gamma}$. -/
theorem diffStd_eq_mul_sqrt {σ₀ σ₁ : ℝ} (h₀ : 0 < σ₀) (h₁ : 0 < σ₁) :
    diffStd σ₀ σ₁ = σ₀ * √((1 + varianceRatio σ₀ σ₁) / varianceRatio σ₀ σ₁) := by
  have hγ : 0 < varianceRatio σ₀ σ₁ := varianceRatio_pos h₀ h₁
  have hinner : (1 + varianceRatio σ₀ σ₁) / varianceRatio σ₀ σ₁ = (σ₀ ^ 2 + σ₁ ^ 2) / σ₀ ^ 2 := by
    unfold varianceRatio; field_simp; ring
  rw [diffStd, hinner, Real.sqrt_div (by positivity), Real.sqrt_sq h₀.le]
  field_simp

/-- Key identity $\frac{\gamma}{1 + \gamma} \sigma = \sqrt{\frac{\gamma}{1 + \gamma}} \sigma_0$. -/
theorem weight_mul_diffStd {σ₀ σ₁ : ℝ} (h₀ : 0 < σ₀) (h₁ : 0 < σ₁) :
    varianceRatio σ₀ σ₁ / (1 + varianceRatio σ₀ σ₁) * diffStd σ₀ σ₁ =
      √(varianceRatio σ₀ σ₁ / (1 + varianceRatio σ₀ σ₁)) * σ₀ := by
  have hγ : 0 < varianceRatio σ₀ σ₁ := varianceRatio_pos h₀ h₁
  set γ := varianceRatio σ₀ σ₁
  rw [diffStd_eq_mul_sqrt h₀ h₁]
  have h1 : √((1 + γ) / γ) = √(1 + γ) / √γ := Real.sqrt_div (by linarith) γ
  have h2 : √(γ / (1 + γ)) = √γ / √(1 + γ) := Real.sqrt_div hγ.le (1 + γ)
  rw [h1, h2]
  have hγs : √γ ^ 2 = γ := Real.sq_sqrt hγ.le
  have h1γs : √(1 + γ) ^ 2 = 1 + γ := Real.sq_sqrt (by linarith)
  have hγne : √γ ≠ 0 := (Real.sqrt_pos.mpr hγ).ne'
  have h1γne : √(1 + γ) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  field_simp
  nlinarith [hγs, h1γs]

/-- Key identity $\Delta / \sigma = \sqrt{\frac{\gamma}{1 + \gamma}} (\Delta / \sigma_0)$. -/
theorem div_diffStd_eq {σ₀ σ₁ : ℝ} (h₀ : 0 < σ₀) (h₁ : 0 < σ₁) (Δ : ℝ) :
    Δ / diffStd σ₀ σ₁ = √(varianceRatio σ₀ σ₁ / (1 + varianceRatio σ₀ σ₁)) * (Δ / σ₀) := by
  have hγ : 0 < varianceRatio σ₀ σ₁ := varianceRatio_pos h₀ h₁
  set γ := varianceRatio σ₀ σ₁
  rw [diffStd_eq_mul_sqrt h₀ h₁]
  have h1 : √((1 + γ) / γ) = √(1 + γ) / √γ := Real.sqrt_div (by linarith) γ
  have h2 : √(γ / (1 + γ)) = √γ / √(1 + γ) := Real.sqrt_div hγ.le (1 + γ)
  rw [h1, h2]
  have hγne : √γ ≠ 0 := (Real.sqrt_pos.mpr hγ).ne'
  have h1γne : √(1 + γ) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  field_simp

/-- Canonical joint law of independent $\hat\tau_0 \sim N(\tau, \sigma_0^2)$ and
$\hat\tau_1 \sim N(\tau + \Delta, \sigma_1^2)$ (Assumption `ass:normal`). -/
noncomputable def bivariateLaw (τ Δ σ₀ σ₁ : ℝ) : Measure (ℝ × ℝ) :=
  (gaussianReal τ ⟨σ₀ ^ 2, sq_nonneg σ₀⟩).prod (gaussianReal (τ + Δ) ⟨σ₁ ^ 2, sq_nonneg σ₁⟩)

theorem bivariateLaw_def (τ Δ σ₀ σ₁ : ℝ) :
    bivariateLaw τ Δ σ₀ σ₁ =
      (gaussianReal τ ⟨σ₀ ^ 2, sq_nonneg σ₀⟩).prod
        (gaussianReal (τ + Δ) ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) := by rfl

/-- `bivariateLaw` is a probability measure. -/
instance isProbabilityMeasure_bivariateLaw (τ Δ σ₀ σ₁ : ℝ) :
    IsProbabilityMeasure (bivariateLaw τ Δ σ₀ σ₁) := by
  unfold bivariateLaw
  have : IsProbabilityMeasure (gaussianReal τ ⟨σ₀ ^ 2, sq_nonneg σ₀⟩) :=
    instIsProbabilityMeasureGaussianReal _ _
  have : IsProbabilityMeasure (gaussianReal (τ + Δ) ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) :=
    instIsProbabilityMeasureGaussianReal _ _
  exact Measure.prod.instIsProbabilityMeasure _ _

/-- Any two independent normal estimators on an arbitrary probability space have joint law
`bivariateLaw`. -/
theorem hasLaw_prodMk_bivariateLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {τ₀ τ₁ : Ω → ℝ} {τ Δ σ₀ σ₁ : ℝ}
    (hind : IndepFun τ₀ τ₁ P)
    (h₀ : HasLaw τ₀ (gaussianReal τ ⟨σ₀ ^ 2, sq_nonneg σ₀⟩) P)
    (h₁ : HasLaw τ₁ (gaussianReal (τ + Δ) ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) P) :
    HasLaw (fun ω ↦ (τ₀ ω, τ₁ ω)) (bivariateLaw τ Δ σ₀ σ₁) P :=
  (indepFun_iff_hasLaw_prodMk_prod h₀ h₁).mp hind

/-- Uniform bias-aware confidence interval coverage condition (Definition `def:CI`,
equation `eq:coverage`): for a combined estimator $\hat\tau(t_0, t_1)$ and interval map
$\mathcal{I}(b, \zeta, t_0, t_1)$, we require
$\inf_{\Delta : |\Delta/\sigma_0| \le b} \mathrm{P}_\Delta(\hat\tau - \tau \in \mathcal{I}) \ge
1 - \zeta$. -/
def IsValidCI (τ σ₀ σ₁ b ζ : ℝ) (est : ℝ → ℝ → ℝ)
    (I : ℝ → ℝ → ℝ → ℝ → Set ℝ) : Prop :=
  1 - ζ ≤ sInf {p : ℝ | ∃ Δ : ℝ, |Δ / σ₀| ≤ b ∧
    p = (bivariateLaw τ Δ σ₀ σ₁).real {x : ℝ × ℝ | est x.1 x.2 - τ ∈ I b ζ x.1 x.2}}

theorem IsValidCI_def (τ σ₀ σ₁ b ζ : ℝ) (est : ℝ → ℝ → ℝ)
    (I : ℝ → ℝ → ℝ → ℝ → Set ℝ) :
    IsValidCI τ σ₀ σ₁ b ζ est I ↔
      1 - ζ ≤ sInf {p : ℝ | ∃ Δ : ℝ, |Δ / σ₀| ≤ b ∧
        p = (bivariateLaw τ Δ σ₀ σ₁).real {x : ℝ × ℝ | est x.1 x.2 - τ ∈ I b ζ x.1 x.2}} := by
  rfl

/-- Pointwise equivalence between $\tau \in \hat\tau - \mathcal{I}$ and
$\hat\tau - \tau \in \mathcal{I}$ (Definition `def:CI`). -/
theorem mem_sub_set_iff (τ t : ℝ) (S : Set ℝ) :
    τ ∈ (fun a ↦ t - a) '' S ↔ t - τ ∈ S := by
  constructor
  · rintro ⟨a, ha, rfl⟩; simpa using ha
  · intro h; exact ⟨t - τ, h, by ring⟩

/-- Monotonicity conditions on $\mathcal{I}(b, \zeta)$ (Assumption `asp:monotonicity`). -/
def IsMonotoneCI (I : ℝ → ℝ → ℝ → ℝ → Set ℝ) : Prop :=
  (∀ t₀ t₁ ζ b b', 0 ≤ b → b ≤ b' → I b ζ t₀ t₁ ⊆ I b' ζ t₀ t₁) ∧
  (∀ t₀ t₁ b ζ ζ', 0 < ζ' → ζ' ≤ ζ → ζ < 1 → I b ζ t₀ t₁ ⊆ I b ζ' t₀ t₁)

/-- The b-value $b^*(\zeta) = \inf \{b \ge 0 : 0 \in \hat\tau - \mathcal{I}(b, \zeta)\}$ valued
in $[0, \infty]$ (`ℝ≥0∞`), corresponding to Definition `def:b` (equation `eq:b`). -/
noncomputable def bValue (ζ : ℝ) (est : ℝ → ℝ → ℝ)
    (I : ℝ → ℝ → ℝ → ℝ → Set ℝ) (t₀ t₁ : ℝ) : ℝ≥0∞ :=
  sInf {b : ℝ≥0∞ | ∃ r : ℝ, 0 ≤ r ∧ b = ENNReal.ofReal r ∧ est t₀ t₁ ∈ I r ζ t₀ t₁}

theorem bValue_def (ζ : ℝ) (est : ℝ → ℝ → ℝ)
    (I : ℝ → ℝ → ℝ → ℝ → Set ℝ) (t₀ t₁ : ℝ) :
    bValue ζ est I t₀ t₁ =
      sInf {b : ℝ≥0∞ | ∃ r : ℝ, 0 ≤ r ∧ b = ENNReal.ofReal r ∧ est t₀ t₁ ∈ I r ζ t₀ t₁} := by
  rfl

/-- For symmetric centered intervals $[-c(b), c(b)]$, $0 \in \hat\tau - [-c(b), c(b)]$ iff
$|\hat\tau| \le c(b)$. -/
theorem bValue_symmetric_eq (ζ : ℝ) (est : ℝ → ℝ → ℝ) (c : ℝ → ℝ → ℝ) (t₀ t₁ : ℝ) :
    bValue ζ est (fun b ζ _ _ ↦ Icc (-c b ζ) (c b ζ)) t₀ t₁ =
      sInf {b : ℝ≥0∞ | ∃ r : ℝ, 0 ≤ r ∧ b = ENNReal.ofReal r ∧ |est t₀ t₁| ≤ c r ζ} := by
  simp [bValue, abs_le]

/-- Under monotonicity in $b$, for $0 \le b < b^*(\zeta)$ the null value $0$ is excluded from the
confidence interval (Section `sec:setup`, after Definition `def:b`). -/
theorem notMem_of_lt_bValue {ζ : ℝ} {est : ℝ → ℝ → ℝ}
    {I : ℝ → ℝ → ℝ → ℝ → Set ℝ} {t₀ t₁ b : ℝ}
    (hb : 0 ≤ b) (hlt : ENNReal.ofReal b < bValue ζ est I t₀ t₁) :
    est t₀ t₁ ∉ I b ζ t₀ t₁ := by
  intro hmem
  have hle : bValue ζ est I t₀ t₁ ≤ ENNReal.ofReal b :=
    sInf_le ⟨b, hb, rfl, hmem⟩
  exact not_lt_of_ge hle hlt

/-- Under monotonicity in $b$, for $b > b^*(\zeta)$ the null value $0$ belongs to the confidence
interval (Section `sec:setup`, after Definition `def:b`). -/
theorem mem_of_bValue_lt {ζ : ℝ} {est : ℝ → ℝ → ℝ}
    {I : ℝ → ℝ → ℝ → ℝ → Set ℝ} {t₀ t₁ b : ℝ}
    (hmono : IsMonotoneCI I) (hlt : bValue ζ est I t₀ t₁ < ENNReal.ofReal b) :
    est t₀ t₁ ∈ I b ζ t₀ t₁ := by
  rcases sInf_lt_iff.mp hlt with ⟨x, ⟨r, hr, rfl, hmem⟩, hrx⟩
  have hrb : r ≤ b := by
    by_contra h
    push Not at h
    exact not_lt_of_ge (ENNReal.ofReal_le_ofReal h.le) hrx
  exact hmono.1 t₀ t₁ ζ r b hr hrb hmem

/-- Boundary case after Definition `def:b`: if $0 \in \hat\tau - \mathcal{I}(0, \zeta)$, then
$b^*(\zeta) = 0$. -/
theorem bValue_eq_zero_of_mem_zero {ζ : ℝ} {est : ℝ → ℝ → ℝ}
    {I : ℝ → ℝ → ℝ → ℝ → Set ℝ} {t₀ t₁ : ℝ} (hmem : est t₀ t₁ ∈ I 0 ζ t₀ t₁) :
    bValue ζ est I t₀ t₁ = 0 :=
  le_antisymm (sInf_le ⟨0, le_rfl, ENNReal.ofReal_zero.symm, hmem⟩) bot_le

/-- Boundary case after Definition `def:b`: if $0 \notin \hat\tau - \mathcal{I}(b, \zeta)$ for all
$b \ge 0$, then $b^*(\zeta) = \infty$. -/
theorem bValue_eq_top_of_forall_notMem {ζ : ℝ} {est : ℝ → ℝ → ℝ}
    {I : ℝ → ℝ → ℝ → ℝ → Set ℝ} {t₀ t₁ : ℝ} (h : ∀ r : ℝ, 0 ≤ r → est t₀ t₁ ∉ I r ζ t₀ t₁) :
    bValue ζ est I t₀ t₁ = ⊤ := by
  have hempty :
      {b : ℝ≥0∞ | ∃ r : ℝ, 0 ≤ r ∧ b = ENNReal.ofReal r ∧ est t₀ t₁ ∈ I r ζ t₀ t₁} = ∅ := by
    ext x
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
    intro r hr _ hmem
    exact h r hr hmem
  rw [bValue, hempty, _root_.sInf_empty]

/-! ### Univariate Point Estimators (Section 2.2) -/

/-- Precision-weighted estimator $\hat\tau_{\rm PW}$. -/
noncomputable def pwEstimator (t₀ t₁ σ₀ σ₁ : ℝ) : ℝ :=
  t₀ + varianceRatio σ₀ σ₁ / (1 + varianceRatio σ₀ σ₁) * (t₁ - t₀)

/-- Pretest estimator $\hat\tau_{\rm PT}$ with pretest level $\alpha \in (0, 1)$. -/
noncomputable def ptEstimator (t₀ t₁ σ₀ σ₁ α : ℝ) : ℝ :=
  t₀ + if |t₁ - t₀| ≤ diffStd σ₀ σ₁ * stdNormalUpperQuantile (α / 2)
    then varianceRatio σ₀ σ₁ / (1 + varianceRatio σ₀ σ₁) * (t₁ - t₀)
    else 0

/-- Soft-thresholding estimator $\hat\tau_{\rm ST}$ with tuning parameter $\alpha \in (0, 1)$. -/
noncomputable def stEstimator (t₀ t₁ σ₀ σ₁ α : ℝ) : ℝ :=
  t₀ + if |t₁ - t₀| ≤ diffStd σ₀ σ₁ * stdNormalUpperQuantile (α / 2)
    then varianceRatio σ₀ σ₁ / (1 + varianceRatio σ₀ σ₁) * (t₁ - t₀)
    else varianceRatio σ₀ σ₁ / (1 + varianceRatio σ₀ σ₁) *
      (diffStd σ₀ σ₁ * stdNormalUpperQuantile (α / 2) * SignType.sign (t₁ - t₀))

theorem pwEstimator_def (t₀ t₁ σ₀ σ₁ : ℝ) :
    pwEstimator t₀ t₁ σ₀ σ₁ =
      t₀ + varianceRatio σ₀ σ₁ / (1 + varianceRatio σ₀ σ₁) * (t₁ - t₀) := by rfl

theorem ptEstimator_def (t₀ t₁ σ₀ σ₁ α : ℝ) :
    ptEstimator t₀ t₁ σ₀ σ₁ α =
      t₀ + if |t₁ - t₀| ≤ diffStd σ₀ σ₁ * stdNormalUpperQuantile (α / 2)
        then varianceRatio σ₀ σ₁ / (1 + varianceRatio σ₀ σ₁) * (t₁ - t₀)
        else 0 := by rfl

theorem stEstimator_def (t₀ t₁ σ₀ σ₁ α : ℝ) :
    stEstimator t₀ t₁ σ₀ σ₁ α =
      t₀ + if |t₁ - t₀| ≤ diffStd σ₀ σ₁ * stdNormalUpperQuantile (α / 2)
        then varianceRatio σ₀ σ₁ / (1 + varianceRatio σ₀ σ₁) * (t₁ - t₀)
        else varianceRatio σ₀ σ₁ / (1 + varianceRatio σ₀ σ₁) *
          (diffStd σ₀ σ₁ * stdNormalUpperQuantile (α / 2) * SignType.sign (t₁ - t₀)) := by rfl

/-- Alternative weighted-average form of $\hat\tau_{\rm PW}$ (`sec:point`). -/
theorem pwEstimator_eq_weighted_avg {σ₀ σ₁ : ℝ} (h₀ : 0 < σ₀) (h₁ : 0 < σ₁) (t₀ t₁ : ℝ) :
    pwEstimator t₀ t₁ σ₀ σ₁ =
      σ₁ ^ 2 / (σ₀ ^ 2 + σ₁ ^ 2) * t₀ + σ₀ ^ 2 / (σ₀ ^ 2 + σ₁ ^ 2) * t₁ := by
  unfold pwEstimator varianceRatio
  have hpos : 0 < σ₀ ^ 2 + σ₁ ^ 2 := by positivity
  field_simp
  ring

/-- Soft-thresholding estimator equals $\hat\tau_{\rm PW}$ minus the excess shrinkage term. -/
theorem stEstimator_eq_pw_sub (t₀ t₁ σ₀ σ₁ α : ℝ) :
    stEstimator t₀ t₁ σ₀ σ₁ α =
      pwEstimator t₀ t₁ σ₀ σ₁ -
        if |t₁ - t₀| ≤ diffStd σ₀ σ₁ * stdNormalUpperQuantile (α / 2) then 0
        else varianceRatio σ₀ σ₁ / (1 + varianceRatio σ₀ σ₁) *
          ((t₁ - t₀) - diffStd σ₀ σ₁ * stdNormalUpperQuantile (α / 2) *
            SignType.sign (t₁ - t₀)) := by
  unfold stEstimator pwEstimator
  split_ifs <;> ring

/-- Pretest estimator equals $\hat\tau_{\rm PW}$ minus the rejected difference term. -/
theorem ptEstimator_eq_pw_sub (t₀ t₁ σ₀ σ₁ α : ℝ) :
    ptEstimator t₀ t₁ σ₀ σ₁ α =
      pwEstimator t₀ t₁ σ₀ σ₁ -
        if |t₁ - t₀| ≤ diffStd σ₀ σ₁ * stdNormalUpperQuantile (α / 2) then 0
        else varianceRatio σ₀ σ₁ / (1 + varianceRatio σ₀ σ₁) * (t₁ - t₀) := by
  unfold ptEstimator pwEstimator
  split_ifs <;> ring

/-- Continuity of the soft-thresholding estimator in $(t_0, t_1)$ for $\alpha \in (0, 1)$. -/
theorem continuous_stEstimator {σ₀ σ₁ α : ℝ} (h₀ : 0 < σ₀) (h₁ : 0 < σ₁)
    (hα0 : 0 < α) (hα1 : α < 1) :
    Continuous (fun p : ℝ × ℝ ↦ stEstimator p.1 p.2 σ₀ σ₁ α) := by
  set T := diffStd σ₀ σ₁ * stdNormalUpperQuantile (α / 2)
  have hT : 0 < T := mul_pos (diffStd_pos h₀ h₁) (stdNormalUpperQuantile_half_pos hα0 hα1)
  have heq : (fun p : ℝ × ℝ ↦ stEstimator p.1 p.2 σ₀ σ₁ α) =
      fun p : ℝ × ℝ ↦ p.1 + varianceRatio σ₀ σ₁ / (1 + varianceRatio σ₀ σ₁) *
        max (-T) (min T (p.2 - p.1)) := by
    funext ⟨t₀, t₁⟩
    unfold stEstimator
    dsimp only
    congr 1
    split_ifs with h
    · have hle := abs_le.mp h
      rw [min_eq_right hle.2, max_eq_right hle.1]
    · push Not at h
      rcases lt_or_gt_of_ne (show t₁ - t₀ ≠ 0 by intro he; rw [he, abs_zero] at h; linarith) with
        hneg | hpos
      · have hlt : t₁ - t₀ < -T := by
          rw [abs_of_neg hneg] at h; linarith
        have hsign : (SignType.sign (t₁ - t₀) : ℝ) = -1 := by
          rw [sign_neg hneg]; norm_num
        rw [hsign, min_eq_right (by linarith), max_eq_left hlt.le]
        ring
      · have hgt : T < t₁ - t₀ := by
          rw [abs_of_pos hpos] at h; linarith
        have hsign : (SignType.sign (t₁ - t₀) : ℝ) = 1 := by
          rw [sign_pos hpos]; norm_num
        rw [hsign, min_eq_left hgt.le, max_eq_right (by linarith)]
        ring
  rw [heq]
  fun_prop

/-! ### Orthogonal Gaussian Decomposition -/

/-- Under `bivariateLaw τ Δ σ₀ σ₁`, the standardized precision-weighted error and standardized
estimator difference are independent unit-variance normals:
$((1+\gamma)^{1/2}\sigma_0^{-1}(\hat\tau_{\rm PW} - \tau), \sigma^{-1}(\hat\tau_1 - \hat\tau_0))
\sim N(\frac{\gamma}{\sqrt{1+\gamma}}\frac{\Delta}{\sigma_0}, 1) \otimes
N(\sqrt{\frac{\gamma}{1+\gamma}}\frac{\Delta}{\sigma_0}, 1)$. -/
theorem hasLaw_stdPW_diff_pair {τ Δ σ₀ σ₁ : ℝ} (h₀ : 0 < σ₀) (h₁ : 0 < σ₁) :
    HasLaw
      (fun p : ℝ × ℝ ↦
        (√(1 + varianceRatio σ₀ σ₁) / σ₀ * (pwEstimator p.1 p.2 σ₀ σ₁ - τ),
          (p.2 - p.1) / diffStd σ₀ σ₁))
      ((gaussianReal (varianceRatio σ₀ σ₁ / √(1 + varianceRatio σ₀ σ₁) * (Δ / σ₀)) 1).prod
        (gaussianReal (√(varianceRatio σ₀ σ₁ / (1 + varianceRatio σ₀ σ₁)) * (Δ / σ₀)) 1))
      (bivariateLaw τ Δ σ₀ σ₁) := by
  classical
  set γ := varianceRatio σ₀ σ₁
  set σ := diffStd σ₀ σ₁
  have hγ : 0 < γ := varianceRatio_pos h₀ h₁
  have hσ : 0 < σ := diffStd_pos h₀ h₁
  let Φ : ℝ × ℝ → ℝ × ℝ := fun z ↦ (τ + σ₀ * z.1, τ + Δ + σ₁ * z.2)
  have hΦ_meas : Measurable Φ := by fun_prop
  have hlaw_prod :
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).map Φ = bivariateLaw τ Δ σ₀ σ₁ := by
    have hmap0 : (gaussianReal 0 1).map (fun x ↦ τ + σ₀ * x) =
        gaussianReal τ ⟨σ₀ ^ 2, sq_nonneg σ₀⟩ := by
      rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul]
      simp only [mul_zero, add_zero, mul_one]
      rfl
    have hmap1 : (gaussianReal 0 1).map (fun x ↦ τ + Δ + σ₁ * x) =
        gaussianReal (τ + Δ) ⟨σ₁ ^ 2, sq_nonneg σ₁⟩ := by
      rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul]
      simp only [mul_zero, add_zero, mul_one]
      rfl
    have hprod_map :
        ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
          (Prod.map (fun x ↦ τ + σ₀ * x) (fun x ↦ τ + Δ + σ₁ * x)) =
        ((gaussianReal 0 1).map (fun x ↦ τ + σ₀ * x)).prod
          ((gaussianReal 0 1).map (fun x ↦ τ + Δ + σ₁ * x)) :=
      (Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)).symm
    change ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
      (Prod.map (fun x ↦ τ + σ₀ * x) (fun x ↦ τ + Δ + σ₁ * x)) = _
    rw [hprod_map, hmap0, hmap1, bivariateLaw]
  let T : ℝ × ℝ → ℝ × ℝ := fun p ↦
    (√(1 + γ) / σ₀ * (pwEstimator p.1 p.2 σ₀ σ₁ - τ), (p.2 - p.1) / σ)
  have hT_meas : Measurable T := by unfold T pwEstimator; fun_prop
  refine ⟨hT_meas.aemeasurable, ?_⟩
  rw [← hlaw_prod, Measure.map_map hT_meas hΦ_meas]
  let a : ℝ := σ₁ / σ
  let b : ℝ := σ₀ / σ
  have hab : a ^ 2 + b ^ 2 = 1 := by
    dsimp only [a, b, σ, diffStd]
    have hpos : 0 < σ₀ ^ 2 + σ₁ ^ 2 := by positivity
    rw [div_pow, div_pow, Real.sq_sqrt hpos.le, ← add_div, add_comm, div_self hpos.ne']
  have hcomp : T ∘ Φ = fun z : ℝ × ℝ ↦
      (γ / √(1 + γ) * (Δ / σ₀) + (a * z.1 + b * z.2),
        √(γ / (1 + γ)) * (Δ / σ₀) + (-b * z.1 + a * z.2)) := by
    funext ⟨z₀, z₁⟩
    have h1γ : √(1 + γ) = σ / σ₁ := by
      have hpos : 0 < σ₀ ^ 2 + σ₁ ^ 2 := by positivity
      have hval : 1 + γ = (σ₀ ^ 2 + σ₁ ^ 2) / σ₁ ^ 2 := by
        dsimp only [γ, varianceRatio]; field_simp; ring
      rw [hval, Real.sqrt_div hpos.le, Real.sqrt_sq h₁.le]
      rfl
    have h1γ_ne : √(1 + γ) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    have hsq : σ ^ 2 = σ₀ ^ 2 + σ₁ ^ 2 := Real.sq_sqrt (by positivity)
    ext
    · dsimp only [Function.comp, T, Φ, a, b]
      rw [pwEstimator_eq_weighted_avg h₀ h₁, h1γ]
      dsimp only [γ, varianceRatio]
      have hpos : σ₀ ^ 2 + σ₁ ^ 2 ≠ 0 := by positivity
      field_simp
      rw [hsq]
      ring
    · dsimp only [Function.comp, T, Φ, a, b]
      rw [← div_diffStd_eq h₀ h₁ Δ]
      change (τ + Δ + σ₁ * z₁ - (τ + σ₀ * z₀)) / σ = Δ / σ + (-(σ₀ / σ) * z₀ + σ₁ / σ * z₁)
      field_simp
      ring
  rw [hcomp]
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![a, b], ![-b, a]]
  let m0 : EuclideanSpace ℝ (Fin 2) := 0
  have hstd : (multivariateGaussian m0 (1 : Matrix (Fin 2) (Fin 2) ℝ)).map
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0, x 1)) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
    rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi]
    rw [Measure.map_map (by fun_prop) (WithLp.measurable_toLp 2 _)]
    have hpi : (Measure.pi fun _ : Fin 2 ↦ (gaussianReal 0 1 : Measure ℝ)).map
        (fun v : Fin 2 → ℝ ↦ (v 0, v 1)) = (gaussianReal 0 1).prod (gaussianReal 0 1) := by
      have hmp := MeasureTheory.measurePreserving_piFinTwo
        (fun _ : Fin 2 ↦ (gaussianReal 0 1 : Measure ℝ))
      exact hmp.map_eq
    have hm0 : (fun i : Fin 2 ↦ (gaussianReal (m0 i) 1 : Measure ℝ)) =
        fun _ : Fin 2 ↦ gaussianReal 0 1 := by
      funext i; simp [m0]
    rw [hm0]
    exact hpi
  let R : ℝ × ℝ → ℝ × ℝ := fun z ↦ (a * z.1 + b * z.2, -b * z.1 + a * z.2)
  have hR_pres : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map R =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
    rw [← hstd, Measure.map_map (by unfold R; fun_prop) (by fun_prop)]
    have hLL : L * (1 : Matrix (Fin 2) (Fin 2) ℝ) * Lᵀ = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [L, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith [hab]
    have haff := TauCeti.Probability.map_affine_multivariateGaussian m0
      (Matrix.PosSemidef.one (n := Fin 2) (R := ℝ)) L 0
    simp only [m0, map_zero, add_zero, hLL] at haff
    have hcomp_R : (R ∘ fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0, x 1)) =
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0, x 1)) ∘ (fun x ↦ L.toEuclideanLin x) := by
      funext x
      ext <;> simp [R, L, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hcomp_R, ← Measure.map_map (by fun_prop) (by fun_prop)]
    change ((multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)).map
      (fun x ↦ L.toEuclideanLin x)).map (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0, x 1)) = _
    rw [haff]
  let S : ℝ × ℝ → ℝ × ℝ := Prod.map
    (fun x ↦ γ / √(1 + γ) * (Δ / σ₀) + x)
    (fun y ↦ √(γ / (1 + γ)) * (Δ / σ₀) + y)
  have hSR : (fun z : ℝ × ℝ ↦
      (γ / √(1 + γ) * (Δ / σ₀) + (a * z.1 + b * z.2),
        √(γ / (1 + γ)) * (Δ / σ₀) + (-b * z.1 + a * z.2))) = S ∘ R := rfl
  rw [hSR, ← Measure.map_map (by unfold S; fun_prop) (by unfold R; fun_prop), hR_pres]
  dsimp only [S]
  rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
  congr 1
  · have := gaussianReal_map_add_const (μ := 0) (v := 1) (γ / √(1 + γ) * (Δ / σ₀))
    simpa [add_comm] using this
  · have := gaussianReal_map_add_const (μ := 0) (v := 1) (√(γ / (1 + γ)) * (Δ / σ₀))
    simpa [add_comm] using this

end Papers.arxiv_2602_16310
