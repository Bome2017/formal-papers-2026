module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrian A. Yasintus, Xiaofeng Wu, "Adaptive
   Node Distribution via Probability Density Functions for Birkhoff Pseudospectral Trajectory
   Optimisation", arXiv:2610.12827, https://arxiv.org/abs/2610.12827. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.Distortion
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Adaptive PDF/CDF Node Placement Transformation and Uniform Affine Limit

This module formalizes the probability-density-based adaptive collocation node placement
transformation, its inverse cumulative distribution function calculus, conditioning floor bounds,
and uniform recovery of the standard affine Legendre-Gauss-Lobatto time mapping as the dispersion
parameter diverges ($\sigma \to \infty$) from Yasintus and Wu (`arXiv:2610.12827`).

## Main declarations

* `Papers.arxiv_2610_12827.affineTime`, `Papers.arxiv_2610_12827.tauNorm`, and
  `Papers.arxiv_2610_12827.physicalTimeOfNorm`: standard affine collocation-to-time mapping on
  $[-1, 1]$ and normalized unit-interval coordinates $\tau_{\mathrm{norm}} \in [0, 1]$, together
  with monotonicity, interval surjectivity, derivatives, and node-spacing proportion preservation.
* `Papers.arxiv_2610_12827.IsClusteringPdf`, `Papers.arxiv_2610_12827.IsPosClusteringPdf`,
  `Papers.arxiv_2610_12827.gaussianPdf`, `Papers.arxiv_2610_12827.truncatedGaussianPdf`, and
  `Papers.arxiv_2610_12827.floorBlendedPdf`: normalized clustering densities on $[0, 1]$,
  multimodal finite convex mixture closure, truncated Gaussian PDF with prefactor cancellation, and
  uniform $\varepsilon$-floor blending preserving unit normalization.
* `Papers.arxiv_2610_12827.clusteringCdf`, `Papers.arxiv_2610_12827.invClusteringCdf`, and
  `Papers.arxiv_2610_12827.adaptiveTimeMap`: cumulative distribution function $F_X$, inverse
  CDF $F_X^{-1}$ bridged to `ProbabilityTheory.distortionQuantile`, quantitative local density
  node-spacing bounds, concrete clustering benchmark at $(\mu, \sigma) = (3/10, 1/20)$, and the
  nonlinear adaptive time transformation $\phi(\tau) = t_f F_X^{-1}((\tau + 1)/2)$.
* `Papers.arxiv_2610_12827.adaptiveTimeJacobian`,
  `Papers.arxiv_2610_12827.hasDerivWithinAt_invClusteringCdf`, and
  `Papers.arxiv_2610_12827.hasDerivWithinAt_adaptiveTimeMap`: inverse-CDF derivative formula,
  adaptive mapping Jacobian $\phi'(\tau) = t_f / (2 f_X(t_{\mathrm{norm}}))$, and numerical
  conditioning upper bound $\phi'(\tau) \le t_f / (2 \varepsilon)$ under $\varepsilon$-floor
  blending.
* `Papers.arxiv_2610_12827.tendstoUniformlyOn_truncatedGaussianPdf_one`,
  `Papers.arxiv_2610_12827.tendstoUniformlyOn_clusteringCdf_truncatedGaussianPdf`,
  `Papers.arxiv_2610_12827.tendstoUniformlyOn_invClusteringCdf_truncatedGaussianPdf`,
  `Papers.arxiv_2610_12827.tendstoUniformlyOn_adaptiveTimeMap_truncatedGaussianPdf`,
  `Papers.arxiv_2610_12827.tendstoUniformlyOn_adaptiveTimeMap_floorBlendedPdf`,
  `Papers.arxiv_2610_12827.tendstoUniformlyOn_adaptiveTimeJacobian_truncatedGaussianPdf`, and
  `Papers.arxiv_2610_12827.tendstoUniformlyOn_adaptiveTimeJacobian_floorBlendedPdf`: uniform
  convergence on $[0, 1]$ and $[-1, 1]$ recovering the standard affine collocation mapping and
  constant Jacobian $t_f / 2$ as $\sigma \to \infty$.

## Source correspondence

* Standard affine collocation-to-physical-time mapping: `main.tex`, `\label{eq:affine}`
  (lines 208--211).
* Normalized clustering PDFs, multimodal mixtures, truncated Gaussian PDF, and uniform floor
  blending: `main.tex`, Section 2.2 and Remark 1 (lines 243--255).
* Normalized coordinates $\tau_{\mathrm{norm}}$, $t_{\mathrm{norm}}$, cumulative distribution
  function $F_X$, inverse CDF $F_X^{-1}$, and adaptive node placement transformation $\phi(\tau)$:
  `main.tex`, `\label{eq:transform}` and Figure 1 (lines 256--286).
* Uniform recovery of the affine collocation mapping as $\sigma \to \infty$: `main.tex`,
  Proposition 1 (lines 288--309).
* Inverse-CDF derivative, adaptive time Jacobian $\phi'(\tau)$, and floor conditioning bound:
  `main.tex`, Remark 1 (lines 250--255) and `\label{eq:deriv}` (lines 312--319).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_12827

open Filter MeasureTheory Set
open scoped Topology

/-! ### Affine collocation-to-time transformation and normalized coordinates -/

/-- Standard affine transformation $t(\tau) = \frac{t_f - t_0}{2}\tau + \frac{t_f + t_0}{2}$
mapping reference collocation coordinates $\tau \in [-1, 1]$ to physical time $[t_0, t_f]$. -/
noncomputable def affineTime (t0 tf τ : ℝ) : ℝ := (tf - t0) / 2 * τ + (tf + t0) / 2

/-- Function-level unfolding of `affineTime`. -/
theorem affineTime_def (t0 tf : ℝ) :
    affineTime t0 tf = fun τ ↦ (tf - t0) / 2 * τ + (tf + t0) / 2 := rfl

/-- Pointwise evaluation of `affineTime`. -/
@[grind =] theorem affineTime_apply (t0 tf τ : ℝ) :
    affineTime t0 tf τ = (tf - t0) / 2 * τ + (tf + t0) / 2 := rfl

/-- Lower boundary condition `affineTime t0 tf (-1) = t0`. -/
@[simp] theorem affineTime_neg_one (t0 tf : ℝ) : affineTime t0 tf (-1) = t0 := by
  simp only [affineTime_apply]; ring

/-- Upper boundary condition `affineTime t0 tf 1 = tf`. -/
@[simp] theorem affineTime_one (t0 tf : ℝ) : affineTime t0 tf 1 = tf := by
  simp only [affineTime_apply]; ring

/-- Midpoint evaluation `affineTime t0 tf 0 = (tf + t0) / 2`. -/
theorem affineTime_zero (t0 tf : ℝ) : affineTime t0 tf 0 = (tf + t0) / 2 := by
  simp only [affineTime_apply, mul_zero, zero_add]

/-- Specialization of `affineTime` at initial time $t_0 = 0$:
`affineTime 0 tf τ = tf * ((τ + 1) / 2)`. -/
theorem affineTime_zero_left (tf τ : ℝ) : affineTime 0 tf τ = tf * ((τ + 1) / 2) := by
  simp only [affineTime_apply]; ring

/-- For $t_0 < t_f$, `affineTime t0 tf` is strictly monotone on $\mathbb{R}$. -/
theorem strictMono_affineTime {t0 tf : ℝ} (h : t0 < tf) : StrictMono (affineTime t0 tf) := by
  intro τ₁ τ₂ hτ
  simp only [affineTime_apply]
  have hpos : 0 < (tf - t0) / 2 := by linarith
  exact add_lt_add_left (mul_lt_mul_of_pos_left hτ hpos) _

/-- For $t_0 \le t_f$, `affineTime t0 tf` maps $[-1, 1]$ into $[t_0, t_f]$. -/
theorem mapsTo_affineTime_Icc {t0 tf : ℝ} (h : t0 ≤ tf) :
    Set.MapsTo (affineTime t0 tf) (Set.Icc (-1) 1) (Set.Icc t0 tf) := by
  rintro τ ⟨hτ₁, hτ₂⟩
  simp only [Set.mem_Icc, affineTime_apply]
  have hnonneg : 0 ≤ (tf - t0) / 2 := by linarith
  constructor <;> nlinarith

/-- Continuity of `affineTime t0 tf`. -/
theorem continuous_affineTime (t0 tf : ℝ) : Continuous (affineTime t0 tf) := by
  rw [affineTime_def]; fun_prop

/-- For $t_0 \le t_f$, `affineTime t0 tf` maps $[-1, 1]$ surjectively onto $[t_0, t_f]$. -/
theorem image_affineTime_Icc {t0 tf : ℝ} (h : t0 ≤ tf) :
    affineTime t0 tf '' Set.Icc (-1) 1 = Set.Icc t0 tf := by
  refine Set.Subset.antisymm (Set.image_subset_iff.mpr (mapsTo_affineTime_Icc h)) ?_
  simpa only [affineTime_neg_one, affineTime_one] using
    intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) (continuous_affineTime t0 tf).continuousOn

/-- Derivative $\frac{\mathrm{d}}{\mathrm{d}\tau}\mathrm{affineTime}(t_0, t_f, \tau)
= \frac{t_f - t_0}{2}$. -/
theorem hasDerivAt_affineTime (t0 tf τ : ℝ) :
    HasDerivAt (affineTime t0 tf) ((tf - t0) / 2) τ := by
  have h := (((hasDerivAt_id' τ).const_mul ((tf - t0) / 2)).add_const ((tf + t0) / 2))
  simpa only [affineTime_def, id_eq, mul_one, add_zero] using h

/-- The affine time mapping preserves relative node spacing proportions:
$\frac{t(\tau_2) - t(\tau_1)}{t_f - t_0} = \frac{\tau_2 - \tau_1}{2}$ whenever $t_0 \ne t_f$. -/
theorem affineTime_sub_div_eq {t0 tf : ℝ} (hne : t0 ≠ tf) (τ₁ τ₂ : ℝ) :
    (affineTime t0 tf τ₂ - affineTime t0 tf τ₁) / (tf - t0) = (τ₂ - τ₁) / 2 := by
  have hsub : tf - t0 ≠ 0 := sub_ne_zero.mpr hne.symm
  simp only [affineTime_apply]
  field_simp [hsub]
  ring

/-- Normalized reference collocation coordinate $\tau_{\mathrm{norm}} = \frac{\tau + 1}{2}$ mapping
$[-1, 1]$ onto $[0, 1]$. -/
noncomputable def tauNorm (τ : ℝ) : ℝ := (τ + 1) / 2

/-- Function-level unfolding of `tauNorm`. -/
theorem tauNorm_def : tauNorm = fun τ ↦ (τ + 1) / 2 := rfl

/-- Pointwise evaluation of `tauNorm`. -/
@[grind =] theorem tauNorm_apply (τ : ℝ) : tauNorm τ = (τ + 1) / 2 := rfl

/-- Lower boundary evaluation `tauNorm (-1) = 0`. -/
@[simp] theorem tauNorm_neg_one : tauNorm (-1) = 0 := by simp [tauNorm_apply]

/-- Upper boundary evaluation `tauNorm 1 = 1`. -/
@[simp] theorem tauNorm_one : tauNorm 1 = 1 := by norm_num [tauNorm_apply]

/-- Strict monotonicity of `tauNorm` on $\mathbb{R}$. -/
theorem strictMono_tauNorm : StrictMono tauNorm := fun _ _ h ↦ by
  simp only [tauNorm_apply]; linarith

/-- `tauNorm` maps $[-1, 1]$ into $[0, 1]$. -/
theorem mapsTo_tauNorm_Icc : Set.MapsTo tauNorm (Set.Icc (-1) 1) (Set.Icc 0 1) := by
  rintro τ ⟨h₁, h₂⟩; exact ⟨by simp only [tauNorm_apply]; linarith,
    by simp only [tauNorm_apply]; linarith⟩

/-- `tauNorm` maps $(-1, 1)$ into $(0, 1)$. -/
theorem mapsTo_tauNorm_Ioo : Set.MapsTo tauNorm (Set.Ioo (-1) 1) (Set.Ioo 0 1) := by
  rintro τ ⟨h₁, h₂⟩; exact ⟨by simp only [tauNorm_apply]; linarith,
    by simp only [tauNorm_apply]; linarith⟩

/-- Continuity of `tauNorm`. -/
theorem continuous_tauNorm : Continuous tauNorm := by rw [tauNorm_def]; fun_prop

/-- `tauNorm` maps $[-1, 1]$ surjectively onto $[0, 1]$. -/
theorem image_tauNorm_Icc : tauNorm '' Set.Icc (-1) 1 = Set.Icc 0 1 := by
  refine Set.Subset.antisymm (Set.image_subset_iff.mpr mapsTo_tauNorm_Icc) ?_
  rintro u ⟨hu₀, hu₁⟩
  exact ⟨2 * u - 1, ⟨by linarith, by linarith⟩, by simp only [tauNorm_apply]; ring⟩

/-- Derivative $\frac{\mathrm{d}}{\mathrm{d}\tau}\tau_{\mathrm{norm}}(\tau) = \frac{1}{2}$. -/
theorem hasDerivAt_tauNorm (τ : ℝ) : HasDerivAt tauNorm (1 / 2) τ := by
  have h := ((hasDerivAt_id' τ).add_const (1 : ℝ)).div_const (2 : ℝ)
  simpa only [tauNorm_def, id_eq, add_zero] using h

/-- Linear scaling $t = t_{\mathrm{norm}} \cdot t_f$ from normalized clustered time
$t_{\mathrm{norm}} \in [0, 1]$ to physical time $[0, t_f]$. -/
def physicalTimeOfNorm (tf tNorm : ℝ) : ℝ := tNorm * tf

/-- Function-level unfolding of `physicalTimeOfNorm`. -/
theorem physicalTimeOfNorm_def (tf : ℝ) : physicalTimeOfNorm tf = fun tNorm ↦ tNorm * tf := rfl

/-- Pointwise evaluation of `physicalTimeOfNorm`. -/
@[simp, grind =] theorem physicalTimeOfNorm_apply (tf tNorm : ℝ) :
    physicalTimeOfNorm tf tNorm = tNorm * tf := rfl

/-- Composing `physicalTimeOfNorm tf` with `tauNorm` recovers `affineTime 0 tf`. -/
theorem physicalTimeOfNorm_tauNorm_eq_affineTime (tf τ : ℝ) :
    physicalTimeOfNorm tf (tauNorm τ) = affineTime 0 tf τ := by
  simp only [physicalTimeOfNorm_apply, tauNorm_apply, affineTime_zero_left]; ring

/-! ### Clustering PDFs, multimodal mixtures, truncated Gaussian, and floor blending -/

/-- Mixin predicate asserting that `f : ℝ → ℝ` is a continuous, nonnegative, unit-normalized
clustering probability density function on $[0, 1]$. -/
class IsClusteringPdf (f : ℝ → ℝ) : Prop where
  /-- Continuity of the density `f` on `Set.Icc 0 1`. -/
  continuousOn : ContinuousOn f (Set.Icc 0 1)
  /-- Nonnegativity of `f` on `Set.Icc 0 1`. -/
  nonneg : ∀ s ∈ Set.Icc 0 1, 0 ≤ f s
  /-- Unit normalization $\int_0^1 f(s)\,\mathrm{d}s = 1$. -/
  integral_eq_one : ∫ s in (0 : ℝ)..1, f s = 1

/-- Characterization of `IsClusteringPdf`. -/
@[simp, grind =] theorem isClusteringPdf_iff {f : ℝ → ℝ} :
    IsClusteringPdf f ↔
      ContinuousOn f (Set.Icc 0 1) ∧ (∀ s ∈ Set.Icc 0 1, 0 ≤ f s) ∧
        ∫ s in (0 : ℝ)..1, f s = 1 :=
  ⟨fun h ↦ ⟨h.continuousOn, h.nonneg, h.integral_eq_one⟩, fun ⟨hc, hn, hi⟩ ↦ ⟨hc, hn, hi⟩⟩

/-- Mixin predicate asserting that `f : ℝ → ℝ` is a continuous, strictly positive, unit-normalized
clustering probability density function on $[0, 1]$, ensuring strict monotonicity and
invertibility of its cumulative distribution function. -/
class IsPosClusteringPdf (f : ℝ → ℝ) : Prop where
  /-- Continuity of the density `f` on `Set.Icc 0 1`. -/
  continuousOn : ContinuousOn f (Set.Icc 0 1)
  /-- Strict positivity of `f` on `Set.Icc 0 1`. -/
  pos : ∀ s ∈ Set.Icc 0 1, 0 < f s
  /-- Unit normalization $\int_0^1 f(s)\,\mathrm{d}s = 1$. -/
  integral_eq_one : ∫ s in (0 : ℝ)..1, f s = 1

/-- Characterization of `IsPosClusteringPdf`. -/
@[simp, grind =] theorem isPosClusteringPdf_iff {f : ℝ → ℝ} :
    IsPosClusteringPdf f ↔
      ContinuousOn f (Set.Icc 0 1) ∧ (∀ s ∈ Set.Icc 0 1, 0 < f s) ∧
        ∫ s in (0 : ℝ)..1, f s = 1 :=
  ⟨fun h ↦ ⟨h.continuousOn, h.pos, h.integral_eq_one⟩, fun ⟨hc, hp, hi⟩ ↦ ⟨hc, hp, hi⟩⟩

/-- Every strictly positive clustering PDF on $[0, 1]$ is a clustering PDF. -/
instance IsPosClusteringPdf.toIsClusteringPdf {f : ℝ → ℝ} [h : IsPosClusteringPdf f] :
    IsClusteringPdf f where
  continuousOn := h.continuousOn
  nonneg s hs := (h.pos s hs).le
  integral_eq_one := h.integral_eq_one

/-- Every clustering PDF is interval-integrable on any subinterval $[a, b] \subseteq [0, 1]$. -/
theorem IsClusteringPdf.intervalIntegrable {f : ℝ → ℝ} (hf : IsClusteringPdf f) {a b : ℝ}
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) : IntervalIntegrable f volume a b :=
  (hf.continuousOn.mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable

/-- Uniform constant density $f(s) = 1$ on $[0, 1]$ is a strictly positive clustering PDF. -/
theorem isPosClusteringPdf_const_one : IsPosClusteringPdf (fun _ : ℝ ↦ (1 : ℝ)) where
  continuousOn := continuousOn_const
  pos _ _ := zero_lt_one
  integral_eq_one := by simp

/-- Instance registering the uniform density `fun _ ↦ 1` as `IsPosClusteringPdf`. -/
instance instIsPosClusteringPdfConstOne : IsPosClusteringPdf (fun _ : ℝ ↦ (1 : ℝ)) :=
  isPosClusteringPdf_const_one

/-- Multimodal finite convex mixture closure for `IsClusteringPdf`: if $\alpha_i \ge 0$ and
$\sum_{i \in s} \alpha_i = 1$, then $\sum_{i \in s} \alpha_i f_i$ is a clustering PDF on
$[0, 1]$. -/
theorem IsClusteringPdf.sum_smul {ι : Type*} (s : Finset ι) {α : ι → ℝ} {f : ι → ℝ → ℝ}
    (hα_nonneg : ∀ i ∈ s, 0 ≤ α i) (hα_sum : ∑ i ∈ s, α i = 1)
    (hf : ∀ i ∈ s, IsClusteringPdf (f i)) :
    IsClusteringPdf (fun x ↦ ∑ i ∈ s, α i * f i x) where
  continuousOn := continuousOn_finsetSum s fun i hi ↦
    continuousOn_const.mul (hf i hi).continuousOn
  nonneg x hx := Finset.sum_nonneg fun i hi ↦
    mul_nonneg (hα_nonneg i hi) ((hf i hi).nonneg x hx)
  integral_eq_one := by
    have hint : ∀ i ∈ s, IntervalIntegrable (fun x ↦ α i * f i x) volume 0 1 := fun i hi ↦
      ((hf i hi).intervalIntegrable ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩).const_mul (α i)
    rw [intervalIntegral.integral_finsetSum hint]
    have hterm : ∀ i ∈ s, ∫ x in (0 : ℝ)..1, α i * f i x = α i := fun i hi ↦ by
      rw [intervalIntegral.integral_const_mul, (hf i hi).integral_eq_one, mul_one]
    rw [Finset.sum_congr rfl hterm, hα_sum]

/-- Multimodal finite convex mixture closure for `IsPosClusteringPdf`: if $\alpha_i \ge 0$,
$\sum_{i \in s} \alpha_i = 1$, and each $f_i$ is a strictly positive clustering PDF on $[0, 1]$,
then $\sum_{i \in s} \alpha_i f_i$ is a strictly positive clustering PDF on $[0, 1]$. -/
theorem IsPosClusteringPdf.sum_smul {ι : Type*} (s : Finset ι) {α : ι → ℝ} {f : ι → ℝ → ℝ}
    (hα_nonneg : ∀ i ∈ s, 0 ≤ α i) (hα_sum : ∑ i ∈ s, α i = 1)
    (hf : ∀ i ∈ s, IsPosClusteringPdf (f i)) :
    IsPosClusteringPdf (fun x ↦ ∑ i ∈ s, α i * f i x) := by
  have hclust : IsClusteringPdf (fun x ↦ ∑ i ∈ s, α i * f i x) :=
    IsClusteringPdf.sum_smul s hα_nonneg hα_sum fun i hi ↦
      @IsPosClusteringPdf.toIsClusteringPdf _ (hf i hi)
  refine ⟨hclust.continuousOn, fun x hx ↦ ?_, hclust.integral_eq_one⟩
  obtain ⟨i₀, hi₀, hαpos⟩ : ∃ i ∈ s, 0 < α i := by
    by_contra! hall
    have hzero : ∑ i ∈ s, α i ≤ 0 := Finset.sum_nonpos fun i hi ↦ hall i hi
    linarith
  exact Finset.sum_pos' (fun i hi ↦ mul_nonneg (hα_nonneg i hi) ((hf i hi).pos x hx).le)
    ⟨i₀, hi₀, mul_pos hαpos ((hf i₀ hi₀).pos x hx)⟩

/-- Unnormalized Gaussian density $f(s; \mu, \sigma) = \frac{1}{\sigma \sqrt{2\pi}}
\exp\!\left(-\frac{(s - \mu)^2}{2\sigma^2}\right)$ on $\mathbb{R}$. -/
noncomputable def gaussianPdf (μ σ s : ℝ) : ℝ :=
  1 / (σ * Real.sqrt (2 * Real.pi)) * Real.exp (-(s - μ) ^ 2 / (2 * σ ^ 2))

/-- Pointwise evaluation of `gaussianPdf`. -/
@[simp, grind =] theorem gaussianPdf_apply (μ σ s : ℝ) :
    gaussianPdf μ σ s =
      1 / (σ * Real.sqrt (2 * Real.pi)) * Real.exp (-(s - μ) ^ 2 / (2 * σ ^ 2)) := rfl

/-- Continuity of `gaussianPdf μ σ` on $\mathbb{R}$. -/
theorem continuous_gaussianPdf (μ σ : ℝ) : Continuous (gaussianPdf μ σ) := by
  unfold gaussianPdf; fun_prop

/-- Strict positivity of `gaussianPdf μ σ s` for $\sigma > 0$. -/
theorem gaussianPdf_pos {μ σ : ℝ} (hσ : 0 < σ) (s : ℝ) : 0 < gaussianPdf μ σ s := by
  rw [gaussianPdf_apply]
  have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  positivity

/-- Strict positivity of the unit-interval normalization integral
$\int_0^1 \mathrm{gaussianPdf}(\mu, \sigma, \zeta)\,\mathrm{d}\zeta$ for $\sigma > 0$. -/
theorem integral_gaussianPdf_pos {μ σ : ℝ} (hσ : 0 < σ) :
    0 < ∫ ζ in (0 : ℝ)..1, gaussianPdf μ σ ζ :=
  intervalIntegral.integral_pos zero_lt_one (continuous_gaussianPdf μ σ).continuousOn
    (fun ζ _ ↦ (gaussianPdf_pos hσ ζ).le) ⟨0, ⟨le_rfl, zero_le_one⟩, gaussianPdf_pos hσ 0⟩

/-- Truncated and re-normalized Gaussian clustering PDF on $[0, 1]$:
$f_X(s) = \frac{\mathrm{gaussianPdf}(\mu, \sigma, s)}
{\int_0^1 \mathrm{gaussianPdf}(\mu, \sigma, \zeta)\,\mathrm{d}\zeta}$. -/
noncomputable def truncatedGaussianPdf (μ σ s : ℝ) : ℝ :=
  gaussianPdf μ σ s / ∫ ζ in (0 : ℝ)..1, gaussianPdf μ σ ζ

/-- Pointwise evaluation of `truncatedGaussianPdf`. -/
@[simp, grind =] theorem truncatedGaussianPdf_apply (μ σ s : ℝ) :
    truncatedGaussianPdf μ σ s = gaussianPdf μ σ s / ∫ ζ in (0 : ℝ)..1, gaussianPdf μ σ ζ := rfl

private lemma integral_exp_gaussian_pos (μ σ : ℝ) :
    0 < ∫ ζ in (0 : ℝ)..1, Real.exp (-((ζ - μ) ^ 2) / (2 * σ ^ 2)) :=
  intervalIntegral.integral_pos zero_lt_one (by fun_prop)
    (fun _ _ ↦ (Real.exp_pos _).le) ⟨0, ⟨le_rfl, zero_le_one⟩, Real.exp_pos _⟩

/-- Prefactor cancellation in `truncatedGaussianPdf`: for $\sigma > 0$, the normalizing factor
$\frac{1}{\sigma\sqrt{2\pi}}$ cancels between numerator and denominator, leaving the pure
exponential ratio. -/
theorem truncatedGaussianPdf_eq_exp_div_integral {μ σ : ℝ} (hσ : 0 < σ) (s : ℝ) :
    truncatedGaussianPdf μ σ s =
      Real.exp (-(s - μ) ^ 2 / (2 * σ ^ 2)) /
        ∫ ζ in (0 : ℝ)..1, Real.exp (-((ζ - μ) ^ 2) / (2 * σ ^ 2)) := by
  rw [truncatedGaussianPdf_apply]
  have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hc : 1 / (σ * Real.sqrt (2 * Real.pi)) ≠ 0 := by positivity
  have hpull : (∫ ζ in (0 : ℝ)..1, gaussianPdf μ σ ζ) =
      (1 / (σ * Real.sqrt (2 * Real.pi))) *
        ∫ ζ in (0 : ℝ)..1, Real.exp (-((ζ - μ) ^ 2) / (2 * σ ^ 2)) := by
    simp only [gaussianPdf_apply]
    exact intervalIntegral.integral_const_mul _ _
  rw [hpull, gaussianPdf_apply]
  exact mul_div_mul_left _ _ hc

/-- For $\sigma > 0$, `truncatedGaussianPdf μ σ` is a strictly positive clustering PDF on
$[0, 1]$. -/
theorem isPosClusteringPdf_truncatedGaussianPdf (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    IsPosClusteringPdf (truncatedGaussianPdf μ σ) where
  continuousOn := ((continuous_gaussianPdf μ σ).div_const _).continuousOn
  pos _ _ := div_pos (gaussianPdf_pos hσ _) (integral_gaussianPdf_pos hσ)
  integral_eq_one := by
    simp only [truncatedGaussianPdf_apply, div_eq_mul_inv]
    rw [intervalIntegral.integral_mul_const,
       mul_inv_cancel₀ (integral_gaussianPdf_pos hσ).ne']

/-- Uniform $\varepsilon$-floor blended clustering density
$f_\varepsilon(s) = (1 - \varepsilon) f(s) + \varepsilon$ preventing near-zero boundary density and
bounding the adaptive Jacobian $\phi'(\tau)$. -/
def floorBlendedPdf (ε : ℝ) (f : ℝ → ℝ) (s : ℝ) : ℝ := (1 - ε) * f s + ε

/-- Function-level unfolding of `floorBlendedPdf`. -/
theorem floorBlendedPdf_def (ε : ℝ) (f : ℝ → ℝ) :
    floorBlendedPdf ε f = fun s ↦ (1 - ε) * f s + ε := rfl

/-- Pointwise evaluation of `floorBlendedPdf`. -/
@[simp, grind =] theorem floorBlendedPdf_apply (ε : ℝ) (f : ℝ → ℝ) (s : ℝ) :
    floorBlendedPdf ε f s = (1 - ε) * f s + ε := rfl

/-- Blending a unit-normalized clustering PDF `f` with a uniform floor $\varepsilon$ preserves unit
normalization $\int_0^1 ((1 - \varepsilon) f(s) + \varepsilon)\,\mathrm{d}s = 1$ without requiring
a second division. -/
theorem integral_floorBlendedPdf_eq_one {f : ℝ → ℝ} (hf : IsClusteringPdf f) (ε : ℝ) :
    ∫ s in (0 : ℝ)..1, floorBlendedPdf ε f s = 1 := by
  simp only [floorBlendedPdf_apply]
  have hint : IntervalIntegrable (fun s ↦ (1 - ε) * f s) volume 0 1 :=
    (hf.intervalIntegrable ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩).const_mul (1 - ε)
  rw [intervalIntegral.integral_add hint intervalIntegrable_const,
    intervalIntegral.integral_const_mul, hf.integral_eq_one, intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul, one_mul, mul_one, sub_add_cancel]

/-- Lower bound $\varepsilon \le \mathrm{floorBlendedPdf}(\varepsilon, f, s)$ on $[0, 1]$ whenever
$f$ is a clustering PDF and $\varepsilon \le 1$. -/
theorem le_floorBlendedPdf {f : ℝ → ℝ} (hf : IsClusteringPdf f) {ε : ℝ} (hε : ε ≤ 1) {s : ℝ}
    (hs : s ∈ Set.Icc 0 1) : ε ≤ floorBlendedPdf ε f s := by
  rw [floorBlendedPdf_apply]
  have hnonneg : 0 ≤ (1 - ε) * f s := mul_nonneg (sub_nonneg.mpr hε) (hf.nonneg s hs)
  linarith

/-- For any clustering PDF `f` and floor parameter $\varepsilon \in (0, 1)$,
`floorBlendedPdf ε f` is a strictly positive clustering PDF on $[0, 1]$. -/
theorem isPosClusteringPdf_floorBlendedPdf {f : ℝ → ℝ} (hf : IsClusteringPdf f) {ε : ℝ}
    (hε : ε ∈ Set.Ioo 0 1) : IsPosClusteringPdf (floorBlendedPdf ε f) where
  continuousOn := (continuousOn_const.mul hf.continuousOn).add continuousOn_const
  pos _ hs := hε.1.trans_le (le_floorBlendedPdf hf hε.2.le hs)
  integral_eq_one := integral_floorBlendedPdf_eq_one hf ε

/-! ### Cumulative distribution `clusteringCdf`, inverse CDF, and adaptive time mapping -/

/-- Cumulative distribution function $F_X(s) = \int_0^s f_X(\zeta)\,\mathrm{d}\zeta$ of a
clustering density $f_X$ on $[0, 1]$. -/
noncomputable def clusteringCdf (f : ℝ → ℝ) (s : ℝ) : ℝ := ∫ ζ in (0 : ℝ)..s, f ζ

/-- Function-level unfolding of `clusteringCdf`. -/
theorem clusteringCdf_def (f : ℝ → ℝ) :
    clusteringCdf f = fun s ↦ ∫ ζ in (0 : ℝ)..s, f ζ := rfl

/-- Pointwise evaluation of `clusteringCdf`. -/
@[grind =] theorem clusteringCdf_apply (f : ℝ → ℝ) (s : ℝ) :
    clusteringCdf f s = ∫ ζ in (0 : ℝ)..s, f ζ := rfl

/-- Lower boundary evaluation $F_X(0) = 0$. -/
@[simp] theorem clusteringCdf_zero (f : ℝ → ℝ) : clusteringCdf f 0 = 0 := by
  simp [clusteringCdf_apply]

/-- Upper boundary evaluation $F_X(1) = 1$ for any clustering PDF `f`. -/
@[simp] theorem clusteringCdf_one {f : ℝ → ℝ} [hf : IsClusteringPdf f] :
    clusteringCdf f 1 = 1 := hf.integral_eq_one

/-- Increment identity $F_X(s_2) - F_X(s_1) = \int_{s_1}^{s_2} f(\zeta)\,\mathrm{d}\zeta$ on
$[0, 1]$. -/
theorem clusteringCdf_sub_eq_integral {f : ℝ → ℝ} (hf : IsClusteringPdf f) {s₁ s₂ : ℝ}
    (hs₁ : s₁ ∈ Set.Icc 0 1) (hs₂ : s₂ ∈ Set.Icc 0 1) :
    clusteringCdf f s₂ - clusteringCdf f s₁ = ∫ ζ in s₁..s₂, f ζ := by
  simp only [clusteringCdf_apply]
  have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  linarith [intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable h0 hs₁) (hf.intervalIntegrable hs₁ hs₂)]

/-- Within-`[0, 1]` Fundamental Theorem of Calculus for `clusteringCdf f`: at every
$s \in [0, 1]$, `clusteringCdf f` has derivative `f s` within `Set.Icc 0 1`. -/
theorem hasDerivWithinAt_clusteringCdf {f : ℝ → ℝ} (hf : IsClusteringPdf f) {s : ℝ}
    (hs : s ∈ Set.Icc 0 1) : HasDerivWithinAt (clusteringCdf f) (f s) (Set.Icc 0 1) s := by
  have hfact : Fact (s ∈ Set.Icc (0 : ℝ) 1) := ⟨hs⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right
    (hf.intervalIntegrable ⟨le_rfl, zero_le_one⟩ hs)
    (hf.continuousOn.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s)
    (hf.continuousOn s hs)

/-- Interior Fundamental Theorem of Calculus for `clusteringCdf f`: at every $s \in (0, 1)$,
`clusteringCdf f` has two-sided derivative `f s`. -/
theorem hasDerivAt_clusteringCdf {f : ℝ → ℝ} (hf : IsClusteringPdf f) {s : ℝ}
    (hs : s ∈ Set.Ioo 0 1) : HasDerivAt (clusteringCdf f) (f s) s :=
  (hasDerivWithinAt_clusteringCdf hf (Set.Ioo_subset_Icc_self hs)).hasDerivAt
    (Icc_mem_nhds hs.1 hs.2)

/-- For every clustering PDF `f`, `clusteringCdf f` is a univariate probability distortion function
on $[0, 1]$ (`ProbabilityTheory.IsDistortionFun`). -/
theorem isDistortionFun_clusteringCdf {f : ℝ → ℝ} (hf : IsClusteringPdf f) :
    ProbabilityTheory.IsDistortionFun (clusteringCdf f) where
  continuousOn := fun s hs ↦ (hasDerivWithinAt_clusteringCdf hf hs).continuousWithinAt
  monotoneOn s₁ hs₁ s₂ hs₂ hs := by
    rw [← sub_nonneg, clusteringCdf_sub_eq_integral hf hs₁ hs₂]
    exact intervalIntegral.integral_nonneg hs fun ζ hζ ↦
      hf.nonneg ζ ⟨hs₁.1.trans hζ.1, hζ.2.trans hs₂.2⟩
  map_zero := clusteringCdf_zero f
  map_one := hf.integral_eq_one

/-- Typeclass bridge registering `clusteringCdf f` as `ProbabilityTheory.IsDistortionFun`. -/
instance instIsDistortionFunClusteringCdf {f : ℝ → ℝ} [hf : IsClusteringPdf f] :
    ProbabilityTheory.IsDistortionFun (clusteringCdf f) :=
  isDistortionFun_clusteringCdf hf

/-- Under a strictly positive clustering PDF `f`, `clusteringCdf f` is strictly monotone on
$[0, 1]$. -/
theorem strictMonoOn_clusteringCdf {f : ℝ → ℝ} (hf : IsPosClusteringPdf f) :
    StrictMonoOn (clusteringCdf f) (Set.Icc 0 1) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  have hsub : Set.Icc s₁ s₂ ⊆ Set.Icc 0 1 := fun ζ hζ ↦ ⟨hs₁.1.trans hζ.1, hζ.2.trans hs₂.2⟩
  rw [← sub_pos, clusteringCdf_sub_eq_integral (@IsPosClusteringPdf.toIsClusteringPdf _ hf) hs₁ hs₂]
  exact intervalIntegral.integral_pos hlt (hf.continuousOn.mono hsub)
    (fun ζ hζ ↦ (hf.pos ζ (hsub ⟨hζ.1.le, hζ.2⟩)).le)
    ⟨s₁, ⟨le_rfl, hlt.le⟩, hf.pos s₁ hs₁⟩

/-- Inverse cumulative distribution function $F_X^{-1} : [0, 1] \to [0, 1]$ of a clustering density
$f$, defined via `ProbabilityTheory.distortionQuantile (clusteringCdf f)`. -/
noncomputable def invClusteringCdf (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  ProbabilityTheory.distortionQuantile (clusteringCdf f) u

/-- Function-level unfolding of `invClusteringCdf`. -/
theorem invClusteringCdf_def (f : ℝ → ℝ) :
    invClusteringCdf f = ProbabilityTheory.distortionQuantile (clusteringCdf f) := rfl

/-- Pointwise evaluation of `invClusteringCdf`. -/
@[grind =] theorem invClusteringCdf_apply (f : ℝ → ℝ) (u : ℝ) :
    invClusteringCdf f u = ProbabilityTheory.distortionQuantile (clusteringCdf f) u := rfl

/-- Under `IsPosClusteringPdf f`, `invClusteringCdf f` is itself a univariate distortion function
on $[0, 1]$. -/
theorem isDistortionFun_invClusteringCdf {f : ℝ → ℝ} (hf : IsPosClusteringPdf f) :
    ProbabilityTheory.IsDistortionFun (invClusteringCdf f) :=
  (isDistortionFun_clusteringCdf (@IsPosClusteringPdf.toIsClusteringPdf _ hf))
    |>.isDistortionFun_unitQuantile (strictMonoOn_clusteringCdf hf)

/-- Lower boundary evaluation $F_X^{-1}(0) = 0$. -/
@[simp] theorem invClusteringCdf_zero {f : ℝ → ℝ} [hf : IsPosClusteringPdf f] :
    invClusteringCdf f 0 = 0 := (isDistortionFun_invClusteringCdf hf).map_zero

/-- Upper boundary evaluation $F_X^{-1}(1) = 1$. -/
@[simp] theorem invClusteringCdf_one {f : ℝ → ℝ} [hf : IsPosClusteringPdf f] :
    invClusteringCdf f 1 = 1 := (isDistortionFun_invClusteringCdf hf).map_one

/-- For $u \in [0, 1]$, `invClusteringCdf f u` lies in $[0, 1]$. -/
theorem invClusteringCdf_mem_Icc {f : ℝ → ℝ} (hf : IsClusteringPdf f) {u : ℝ}
    (hu : u ∈ Set.Icc 0 1) : invClusteringCdf f u ∈ Set.Icc 0 1 :=
  (isDistortionFun_clusteringCdf hf).unitQuantile_mem_Icc hu.2

/-- Right-inverse identity $F_X(F_X^{-1}(u)) = u$ for $u \in [0, 1]$. -/
@[simp] theorem clusteringCdf_invClusteringCdf {f : ℝ → ℝ} (hf : IsClusteringPdf f) {u : ℝ}
    (hu : u ∈ Set.Icc 0 1) : clusteringCdf f (invClusteringCdf f u) = u :=
  (isDistortionFun_clusteringCdf hf).apply_unitQuantile hu

/-- Left-inverse identity $F_X^{-1}(F_X(s)) = s$ for $s \in [0, 1]$ under `IsPosClusteringPdf f`. -/
@[simp] theorem invClusteringCdf_clusteringCdf {f : ℝ → ℝ} (hf : IsPosClusteringPdf f) {s : ℝ}
    (hs : s ∈ Set.Icc 0 1) : invClusteringCdf f (clusteringCdf f s) = s :=
  (isDistortionFun_clusteringCdf (@IsPosClusteringPdf.toIsClusteringPdf _ hf))
    |>.unitQuantile_apply_of_strictMonoOn (strictMonoOn_clusteringCdf hf) hs

/-- Strict monotonicity of `invClusteringCdf f` on $[0, 1]$. -/
theorem strictMonoOn_invClusteringCdf {f : ℝ → ℝ} (hf : IsClusteringPdf f) :
    StrictMonoOn (invClusteringCdf f) (Set.Icc 0 1) :=
  (isDistortionFun_clusteringCdf hf).strictMonoOn_unitQuantile

/-- Continuity of `invClusteringCdf f` on $[0, 1]$ under `IsPosClusteringPdf f`. -/
theorem continuousOn_invClusteringCdf {f : ℝ → ℝ} (hf : IsPosClusteringPdf f) :
    ContinuousOn (invClusteringCdf f) (Set.Icc 0 1) :=
  (isDistortionFun_invClusteringCdf hf).continuousOn

/-- Under a strictly positive clustering PDF `f`, `invClusteringCdf f` maps $(0, 1)$ into
$(0, 1)$. -/
theorem invClusteringCdf_mem_Ioo {f : ℝ → ℝ} (hf : IsPosClusteringPdf f) {u : ℝ}
    (hu : u ∈ Set.Ioo 0 1) : invClusteringCdf f u ∈ Set.Ioo 0 1 := by
  have hclust : IsClusteringPdf f := @IsPosClusteringPdf.toIsClusteringPdf _ hf
  have h0 := strictMonoOn_invClusteringCdf hclust ⟨le_rfl, zero_le_one⟩
    (Set.Ioo_subset_Icc_self hu) hu.1
  have h1 := strictMonoOn_invClusteringCdf hclust (Set.Ioo_subset_Icc_self hu)
    ⟨zero_le_one, le_rfl⟩ hu.2
  rw [@invClusteringCdf_zero _ hf] at h0
  rw [@invClusteringCdf_one _ hf] at h1
  exact ⟨h0, h1⟩

/-- For the uniform density $f \equiv 1$, the CDF on $[0, 1]$ is the identity. -/
theorem clusteringCdf_const_one (s : ℝ) : clusteringCdf (fun _ : ℝ ↦ (1 : ℝ)) s = s := by
  simp [clusteringCdf_apply]

/-- For the uniform density $f \equiv 1$, the inverse CDF on $[0, 1]$ is the identity:
$F_X^{-1}(u) = u$ for $u \in [0, 1]$. -/
theorem invClusteringCdf_const_one {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    invClusteringCdf (fun _ : ℝ ↦ (1 : ℝ)) u = u := by
  have h := invClusteringCdf_clusteringCdf isPosClusteringPdf_const_one hu
  rwa [clusteringCdf_const_one] at h

/-- Quantitative upper node-spacing bound: if $f(s) \ge m > 0$ on
$[F_X^{-1}(u_1), F_X^{-1}(u_2)]$, then $F_X^{-1}(u_2) - F_X^{-1}(u_1) \le \frac{u_2 - u_1}{m}$,
formalizing how larger PDF values compress physical node spacing. -/
theorem invClusteringCdf_sub_le_div_of_le_pdf {f : ℝ → ℝ} (hf : IsPosClusteringPdf f)
    {u₁ u₂ m : ℝ} (hu₁ : u₁ ∈ Set.Icc 0 1) (hu₂ : u₂ ∈ Set.Icc 0 1) (hu : u₁ ≤ u₂)
    (hm : 0 < m) (hlow : ∀ s ∈ Set.Icc (invClusteringCdf f u₁) (invClusteringCdf f u₂), m ≤ f s) :
    invClusteringCdf f u₂ - invClusteringCdf f u₁ ≤ (u₂ - u₁) / m := by
  have hclust : IsClusteringPdf f := @IsPosClusteringPdf.toIsClusteringPdf _ hf
  set s₁ := invClusteringCdf f u₁
  set s₂ := invClusteringCdf f u₂
  have hs₁ : s₁ ∈ Set.Icc 0 1 := invClusteringCdf_mem_Icc hclust hu₁
  have hs₂ : s₂ ∈ Set.Icc 0 1 := invClusteringCdf_mem_Icc hclust hu₂
  have hsle : s₁ ≤ s₂ := (strictMonoOn_invClusteringCdf hclust).monotoneOn hu₁ hu₂ hu
  have hint : m * (s₂ - s₁) ≤ ∫ ζ in s₁..s₂, f ζ := by
    have hconst : ∫ _ in s₁..s₂, m = m * (s₂ - s₁) := by simp [mul_comm]
    rw [← hconst]
    exact intervalIntegral.integral_mono_on hsle intervalIntegrable_const
      (hclust.intervalIntegrable hs₁ hs₂) hlow
  rw [← clusteringCdf_sub_eq_integral hclust hs₁ hs₂,
    clusteringCdf_invClusteringCdf hclust hu₂, clusteringCdf_invClusteringCdf hclust hu₁] at hint
  exact (le_div_iff₀ hm).mpr (by linarith)

/-- Quantitative lower node-spacing bound: if $f(s) \le M$ ($M > 0$) on
$[F_X^{-1}(u_1), F_X^{-1}(u_2)]$, then $\frac{u_2 - u_1}{M} \le F_X^{-1}(u_2) - F_X^{-1}(u_1)$. -/
theorem div_le_invClusteringCdf_sub_of_pdf_le {f : ℝ → ℝ} (hf : IsPosClusteringPdf f)
    {u₁ u₂ M : ℝ} (hu₁ : u₁ ∈ Set.Icc 0 1) (hu₂ : u₂ ∈ Set.Icc 0 1) (hu : u₁ ≤ u₂)
    (hM : 0 < M) (hhigh : ∀ s ∈ Set.Icc (invClusteringCdf f u₁) (invClusteringCdf f u₂), f s ≤ M) :
    (u₂ - u₁) / M ≤ invClusteringCdf f u₂ - invClusteringCdf f u₁ := by
  have hclust : IsClusteringPdf f := @IsPosClusteringPdf.toIsClusteringPdf _ hf
  set s₁ := invClusteringCdf f u₁
  set s₂ := invClusteringCdf f u₂
  have hs₁ : s₁ ∈ Set.Icc 0 1 := invClusteringCdf_mem_Icc hclust hu₁
  have hs₂ : s₂ ∈ Set.Icc 0 1 := invClusteringCdf_mem_Icc hclust hu₂
  have hsle : s₁ ≤ s₂ := (strictMonoOn_invClusteringCdf hclust).monotoneOn hu₁ hu₂ hu
  have hint : ∫ ζ in s₁..s₂, f ζ ≤ M * (s₂ - s₁) := by
    have hconst : ∫ _ in s₁..s₂, M = M * (s₂ - s₁) := by simp [mul_comm]
    rw [← hconst]
    exact intervalIntegral.integral_mono_on hsle (hclust.intervalIntegrable hs₁ hs₂)
      intervalIntegrable_const hhigh
  rw [← clusteringCdf_sub_eq_integral hclust hs₁ hs₂,
    clusteringCdf_invClusteringCdf hclust hu₂, clusteringCdf_invClusteringCdf hclust hu₁] at hint
  exact (div_le_iff₀ hM).mpr (by linarith)

/-- Concrete clustering benchmark on the single-peak Gaussian density with $\mu = 3/10$ and
$\sigma = 1/20$: the density at the target peak $s = 3/10$ strictly exceeds both the uniform
density $1$ and the boundary density at $s = 1$. -/
theorem truncatedGaussianPdf_benchmark_three_tenths :
    1 < truncatedGaussianPdf (3 / 10) (1 / 20) (3 / 10) ∧
      truncatedGaussianPdf (3 / 10) (1 / 20) 1 <
        truncatedGaussianPdf (3 / 10) (1 / 20) (3 / 10) := by
  have hσ : (0 : ℝ) < 1 / 20 := by norm_num
  have hint_pos := integral_exp_gaussian_pos (3 / 10) (1 / 20)
  constructor
  · rw [truncatedGaussianPdf_eq_exp_div_integral hσ (3 / 10), one_lt_div hint_pos]
    have hpeak : Real.exp (-((3 / 10 : ℝ) - 3 / 10) ^ 2 / (2 * (1 / 20 : ℝ) ^ 2)) = 1 := by
      norm_num
    rw [hpeak]
    have hlt : (∫ ζ in (0 : ℝ)..1, Real.exp (-((ζ - 3 / 10) ^ 2) / (2 * (1 / 20) ^ 2))) <
        ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
      refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
        (by fun_prop) continuousOn_const (fun ζ _ ↦ ?_) ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      · exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
          (by positivity))
      · exact Real.exp_lt_one_iff.mpr (by norm_num)
    simpa using hlt
  · rw [truncatedGaussianPdf_eq_exp_div_integral hσ 1,
      truncatedGaussianPdf_eq_exp_div_integral hσ (3 / 10)]
    refine div_lt_div_of_pos_right ?_ hint_pos
    exact Real.exp_lt_exp.mpr (by norm_num)

/-- Nonlinear adaptive node placement transformation $\phi(\tau) = t_f F_X^{-1}\!\left(\frac{\tau +
1}{2}\right)$ mapping collocation nodes $\tau \in [-1, 1]$ to clustered physical times in
$[0, t_f]$. -/
noncomputable def adaptiveTimeMap (f : ℝ → ℝ) (tf τ : ℝ) : ℝ :=
  tf * invClusteringCdf f (tauNorm τ)

/-- Function-level unfolding of `adaptiveTimeMap`. -/
theorem adaptiveTimeMap_def (f : ℝ → ℝ) (tf : ℝ) :
    adaptiveTimeMap f tf = fun τ ↦ tf * invClusteringCdf f (tauNorm τ) := rfl

/-- Pointwise evaluation of `adaptiveTimeMap`. -/
@[grind =] theorem adaptiveTimeMap_apply (f : ℝ → ℝ) (tf τ : ℝ) :
    adaptiveTimeMap f tf τ = tf * invClusteringCdf f (tauNorm τ) := rfl

/-- Lower boundary condition $\phi(-1) = 0$ under `IsPosClusteringPdf f`. -/
@[simp] theorem adaptiveTimeMap_neg_one {f : ℝ → ℝ} [hf : IsPosClusteringPdf f] (tf : ℝ) :
    adaptiveTimeMap f tf (-1) = 0 := by
  rw [adaptiveTimeMap_apply, tauNorm_neg_one, invClusteringCdf_zero, mul_zero]

/-- Upper boundary condition $\phi(1) = t_f$ under `IsPosClusteringPdf f`. -/
@[simp] theorem adaptiveTimeMap_one {f : ℝ → ℝ} [hf : IsPosClusteringPdf f] (tf : ℝ) :
    adaptiveTimeMap f tf 1 = tf := by
  rw [adaptiveTimeMap_apply, tauNorm_one, invClusteringCdf_one, mul_one]

/-- Strict monotonicity of `adaptiveTimeMap f tf` on $[-1, 1]$ whenever `IsPosClusteringPdf f`
and $t_f > 0$. -/
theorem strictMonoOn_adaptiveTimeMap {f : ℝ → ℝ} (hf : IsPosClusteringPdf f) {tf : ℝ}
    (htf : 0 < tf) : StrictMonoOn (adaptiveTimeMap f tf) (Set.Icc (-1) 1) := by
  intro τ₁ hτ₁ τ₂ hτ₂ hlt
  simp only [adaptiveTimeMap_apply]
  exact mul_lt_mul_of_pos_left
    (strictMonoOn_invClusteringCdf (@IsPosClusteringPdf.toIsClusteringPdf _ hf)
      (mapsTo_tauNorm_Icc hτ₁) (mapsTo_tauNorm_Icc hτ₂) (strictMono_tauNorm hlt)) htf

/-- Continuity of `adaptiveTimeMap f tf` on $[-1, 1]$ under `IsPosClusteringPdf f`. -/
theorem continuousOn_adaptiveTimeMap {f : ℝ → ℝ} (hf : IsPosClusteringPdf f) (tf : ℝ) :
    ContinuousOn (adaptiveTimeMap f tf) (Set.Icc (-1) 1) :=
  continuousOn_const.mul ((continuousOn_invClusteringCdf hf).comp continuous_tauNorm.continuousOn
    mapsTo_tauNorm_Icc)

/-- For $t_f \ge 0$, `adaptiveTimeMap f tf` maps $[-1, 1]$ into $[0, t_f]$. -/
theorem mapsTo_adaptiveTimeMap_Icc {f : ℝ → ℝ} (hf : IsPosClusteringPdf f) {tf : ℝ}
    (htf : 0 ≤ tf) : Set.MapsTo (adaptiveTimeMap f tf) (Set.Icc (-1) 1) (Set.Icc 0 tf) := by
  intro τ hτ
  have hmem := invClusteringCdf_mem_Icc (@IsPosClusteringPdf.toIsClusteringPdf _ hf)
    (mapsTo_tauNorm_Icc hτ)
  exact ⟨mul_nonneg htf hmem.1, (mul_le_mul_of_nonneg_left hmem.2 htf).trans_eq (mul_one tf)⟩

/-- For $t_f \ge 0$, `adaptiveTimeMap f tf` maps $[-1, 1]$ surjectively onto $[0, t_f]$. -/
theorem image_adaptiveTimeMap_Icc {f : ℝ → ℝ} (hf : IsPosClusteringPdf f) {tf : ℝ}
    (htf : 0 ≤ tf) : adaptiveTimeMap f tf '' Set.Icc (-1) 1 = Set.Icc 0 tf := by
  have : IsPosClusteringPdf f := hf
  refine Set.Subset.antisymm (Set.image_subset_iff.mpr (mapsTo_adaptiveTimeMap_Icc hf htf)) ?_
  simpa only [adaptiveTimeMap_neg_one, adaptiveTimeMap_one] using
    intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) (continuousOn_adaptiveTimeMap hf tf)

/-- For the uniform density $f \equiv 1$, `adaptiveTimeMap` agrees with `affineTime 0 tf` on
$[-1, 1]$. -/
theorem adaptiveTimeMap_const_one (tf : ℝ) {τ : ℝ} (hτ : τ ∈ Set.Icc (-1) 1) :
    adaptiveTimeMap (fun _ : ℝ ↦ (1 : ℝ)) tf τ = affineTime 0 tf τ := by
  rw [adaptiveTimeMap_apply, invClusteringCdf_const_one (mapsTo_tauNorm_Icc hτ), tauNorm_apply,
    affineTime_zero_left]

/-! ### Inverse-CDF calculus, adaptive time Jacobian, and floor conditioning bound -/

/-- Jacobian scaling factor $\phi'(\tau) = \frac{t_f}{2 f_X(F_X^{-1}(\tau_{\mathrm{norm}}))}$ of
the adaptive collocation-to-physical-time mapping. -/
noncomputable def adaptiveTimeJacobian (f : ℝ → ℝ) (tf τ : ℝ) : ℝ :=
  tf / (2 * f (invClusteringCdf f (tauNorm τ)))

/-- Function-level unfolding of `adaptiveTimeJacobian`. -/
theorem adaptiveTimeJacobian_def (f : ℝ → ℝ) (tf : ℝ) :
    adaptiveTimeJacobian f tf = fun τ ↦ tf / (2 * f (invClusteringCdf f (tauNorm τ))) := rfl

/-- Pointwise evaluation of `adaptiveTimeJacobian`. -/
@[simp, grind =] theorem adaptiveTimeJacobian_apply (f : ℝ → ℝ) (tf τ : ℝ) :
    adaptiveTimeJacobian f tf τ = tf / (2 * f (invClusteringCdf f (tauNorm τ))) := rfl

/-- Inverse-function derivative formula within $[0, 1]$: for every $u \in [0, 1]$ and strictly
positive clustering PDF `f`, `invClusteringCdf f` has derivative
$\frac{1}{f(F_X^{-1}(u))}$ within `Set.Icc 0 1`. -/
theorem hasDerivWithinAt_invClusteringCdf {f : ℝ → ℝ} (hf : IsPosClusteringPdf f) {u : ℝ}
    (hu : u ∈ Set.Icc 0 1) :
    HasDerivWithinAt (invClusteringCdf f) (1 / f (invClusteringCdf f u)) (Set.Icc 0 1) u := by
  have hclust : IsClusteringPdf f := @IsPosClusteringPdf.toIsClusteringPdf _ hf
  set g := invClusteringCdf f
  have hgu : g u ∈ Set.Icc 0 1 := invClusteringCdf_mem_Icc hclust hu
  have hfpos : f (g u) ≠ 0 := (hf.pos (g u) hgu).ne'
  have hF_deriv : HasDerivWithinAt (clusteringCdf f) (f (g u)) (Set.Icc 0 1) (g u) :=
    hasDerivWithinAt_clusteringCdf hclust hgu
  have hg_tendsto : Tendsto g (𝓝[Set.Icc 0 1] u) (𝓝[Set.Icc 0 1] (g u)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within g
      (continuousOn_invClusteringCdf hf u hu)
      (eventually_nhdsWithin_of_forall fun y hy ↦ invClusteringCdf_mem_Icc hclust hy)
  have hcomp : clusteringCdf f ∘ g =ᶠ[𝓝[Set.Icc 0 1] u] id :=
    eventually_nhdsWithin_of_forall fun y hy ↦ clusteringCdf_invClusteringCdf hclust hy
  have hf_fderiv := hF_deriv.hasFDerivWithinAt
  have hid_fderiv := (hasDerivWithinAt_id u (Set.Icc 0 1)).hasFDerivWithinAt
  have hleft : Function.LeftInverse (ContinuousLinearMap.toSpanSingleton ℝ (f (g u))⁻¹)
      (ContinuousLinearMap.toSpanSingleton ℝ (f (g u))) := by
    intro x
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    field_simp [hfpos]
  have hres := (HasFDerivWithinAt.of_comp_of_leftInverse hg_tendsto hf_fderiv hid_fderiv hcomp
    hleft hu).hasDerivWithinAt
  simpa [one_div] using hres

/-- Interior two-sided derivative of `invClusteringCdf f` on $(0, 1)$. -/
theorem hasDerivAt_invClusteringCdf {f : ℝ → ℝ} (hf : IsPosClusteringPdf f) {u : ℝ}
    (hu : u ∈ Set.Ioo 0 1) :
    HasDerivAt (invClusteringCdf f) (1 / f (invClusteringCdf f u)) u :=
  (hasDerivWithinAt_invClusteringCdf hf (Set.Ioo_subset_Icc_self hu)).hasDerivAt
    (Icc_mem_nhds hu.1 hu.2)

/-- Within-`[-1, 1]` derivative of the adaptive node placement transformation:
$\phi'(\tau) = \frac{t_f}{2 f_X(F_X^{-1}(\tau_{\mathrm{norm}}))}$ for all $\tau \in [-1, 1]$. -/
theorem hasDerivWithinAt_adaptiveTimeMap {f : ℝ → ℝ} (hf : IsPosClusteringPdf f) (tf : ℝ) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (-1) 1) :
    HasDerivWithinAt (adaptiveTimeMap f tf) (adaptiveTimeJacobian f tf τ) (Set.Icc (-1) 1) τ := by
  have htau_mem : tauNorm τ ∈ Set.Icc 0 1 := mapsTo_tauNorm_Icc hτ
  have hinv := hasDerivWithinAt_invClusteringCdf hf htau_mem
  have hcomp := hinv.comp τ (hasDerivAt_tauNorm τ).hasDerivWithinAt mapsTo_tauNorm_Icc
  have hmul := hcomp.const_mul tf
  rw [adaptiveTimeMap_def, adaptiveTimeJacobian_apply]
  refine hmul.congr_deriv ?_
  have hfne : f (invClusteringCdf f (tauNorm τ)) ≠ 0 :=
    (hf.pos _ (invClusteringCdf_mem_Icc (@IsPosClusteringPdf.toIsClusteringPdf _ hf) htau_mem)).ne'
  field_simp [hfne]

/-- Interior two-sided derivative of `adaptiveTimeMap f tf` on $(-1, 1)$. -/
theorem hasDerivAt_adaptiveTimeMap {f : ℝ → ℝ} (hf : IsPosClusteringPdf f) (tf : ℝ) {τ : ℝ}
    (hτ : τ ∈ Set.Ioo (-1) 1) :
    HasDerivAt (adaptiveTimeMap f tf) (adaptiveTimeJacobian f tf τ) τ :=
  (hasDerivWithinAt_adaptiveTimeMap hf tf (Set.Ioo_subset_Icc_self hτ)).hasDerivAt
    (Icc_mem_nhds hτ.1 hτ.2)

/-- Continuity of `adaptiveTimeJacobian f tf` on $[-1, 1]$ under `IsPosClusteringPdf f`. -/
theorem continuousOn_adaptiveTimeJacobian {f : ℝ → ℝ} (hf : IsPosClusteringPdf f) (tf : ℝ) :
    ContinuousOn (adaptiveTimeJacobian f tf) (Set.Icc (-1) 1) := by
  have hclust : IsClusteringPdf f := @IsPosClusteringPdf.toIsClusteringPdf _ hf
  have hinner : ContinuousOn (fun τ ↦ invClusteringCdf f (tauNorm τ)) (Set.Icc (-1) 1) :=
    (continuousOn_invClusteringCdf hf).comp continuous_tauNorm.continuousOn mapsTo_tauNorm_Icc
  have hmaps : Set.MapsTo (fun τ ↦ invClusteringCdf f (tauNorm τ)) (Set.Icc (-1) 1)
      (Set.Icc 0 1) := fun τ hτ ↦ invClusteringCdf_mem_Icc hclust (mapsTo_tauNorm_Icc hτ)
  have hdenom : ContinuousOn (fun τ ↦ 2 * f (invClusteringCdf f (tauNorm τ))) (Set.Icc (-1) 1) :=
    continuousOn_const.mul (hf.continuousOn.comp hinner hmaps)
  exact continuousOn_const.div hdenom fun τ hτ ↦
    mul_ne_zero two_ne_zero (hf.pos _ (hmaps hτ)).ne'

/-- Strict positivity of `adaptiveTimeJacobian f tf τ` on $[-1, 1]$ for $t_f > 0$. -/
theorem adaptiveTimeJacobian_pos {f : ℝ → ℝ} (hf : IsPosClusteringPdf f) {tf : ℝ} (htf : 0 < tf)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (-1) 1) : 0 < adaptiveTimeJacobian f tf τ := by
  rw [adaptiveTimeJacobian_apply]
  have hmem := invClusteringCdf_mem_Icc (@IsPosClusteringPdf.toIsClusteringPdf _ hf)
    (mapsTo_tauNorm_Icc hτ)
  exact div_pos htf (mul_pos zero_lt_two (hf.pos _ hmem))

/-- Uniform $\varepsilon$-floor conditioning bound: blending any clustering PDF `f` with a floor
$\varepsilon \in (0, 1)$ guarantees $0 < \phi'(\tau) \le \frac{t_f}{2 \varepsilon}$ across the
entire collocation domain $[-1, 1]$, preventing numerical ill-conditioning near the boundaries. -/
theorem adaptiveTimeJacobian_floorBlendedPdf_bounds {f : ℝ → ℝ} (hf : IsClusteringPdf f)
    {ε tf : ℝ} (hε : ε ∈ Set.Ioo 0 1) (htf : 0 < tf) {τ : ℝ} (hτ : τ ∈ Set.Icc (-1) 1) :
    0 < adaptiveTimeJacobian (floorBlendedPdf ε f) tf τ ∧
      adaptiveTimeJacobian (floorBlendedPdf ε f) tf τ ≤ tf / (2 * ε) := by
  have hpos_pdf := isPosClusteringPdf_floorBlendedPdf hf hε
  refine ⟨adaptiveTimeJacobian_pos hpos_pdf htf hτ, ?_⟩
  rw [adaptiveTimeJacobian_apply]
  have hmem := invClusteringCdf_mem_Icc (@IsPosClusteringPdf.toIsClusteringPdf _ hpos_pdf)
    (mapsTo_tauNorm_Icc hτ)
  have hfloor : ε ≤ floorBlendedPdf ε f (invClusteringCdf (floorBlendedPdf ε f) (tauNorm τ)) :=
    le_floorBlendedPdf hf hε.2.le hmem
  exact div_le_div_of_nonneg_left htf.le (mul_pos zero_lt_two hε.1)
    (mul_le_mul_of_nonneg_left hfloor zero_le_two)

/-! ### Uniform recovery of the affine collocation mapping as $\sigma \to \infty$ -/

private lemma sq_sub_le_max_sq_on_Icc (μ : ℝ) {s : ℝ} (hs : s ∈ Set.Icc 0 1) :
    (s - μ) ^ 2 ≤ (|μ| + 1) ^ 2 := by
  have h1 : |s - μ| ≤ |s| + |μ| := abs_sub s μ
  have h2 : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
  nlinarith [abs_nonneg (s - μ), sq_abs (s - μ)]

private lemma tendstoUniformlyOn_exp_gaussian_one (μ : ℝ) :
    TendstoUniformlyOn (fun σ s ↦ Real.exp (-(s - μ) ^ 2 / (2 * σ ^ 2)))
      (fun _ ↦ (1 : ℝ)) Filter.atTop (Set.Icc 0 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h_lim : Tendsto (fun σ : ℝ ↦ 1 - Real.exp (-((|μ| + 1) ^ 2) / (2 * σ ^ 2)))
      Filter.atTop (𝓝 0) := by
    have h_inner : Tendsto (fun σ : ℝ ↦ -((|μ| + 1) ^ 2) / (2 * σ ^ 2)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Filter.Tendsto.const_mul_atTop zero_lt_two
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_id))
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((Real.continuous_exp.tendsto 0).comp h_inner)
  filter_upwards [(tendsto_order.mp h_lim).2 ε hε, Filter.eventually_gt_atTop (0 : ℝ)]
    with σ hσ hσ0 s hs
  have hdenom : 0 < 2 * σ ^ 2 := by positivity
  have hexp_le_one : Real.exp (-(s - μ) ^ 2 / (2 * σ ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      hdenom.le)
  have hexp_ge : Real.exp (-((|μ| + 1) ^ 2) / (2 * σ ^ 2)) ≤
      Real.exp (-(s - μ) ^ 2 / (2 * σ ^ 2)) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (by linarith [sq_sub_le_max_sq_on_Icc μ hs]) hdenom.le)
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hexp_le_one)]
  linarith

/-- Uniform convergence $f_X(s; \mu, \sigma) \to 1$ on $[0, 1]$ as $\sigma \to \infty$ for the
truncated and re-normalized Gaussian PDF. -/
theorem tendstoUniformlyOn_truncatedGaussianPdf_one (μ : ℝ) :
    TendstoUniformlyOn (fun σ ↦ truncatedGaussianPdf μ σ) (fun _ ↦ (1 : ℝ))
      Filter.atTop (Set.Icc 0 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set δ := min (1 / 2 : ℝ) (ε / 4)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_exp_gaussian_one μ) δ hδ,
    Filter.eventually_gt_atTop (0 : ℝ)] with σ hσ hσ0 s hs
  rw [truncatedGaussianPdf_eq_exp_div_integral hσ0 s]
  set g : ℝ → ℝ := fun ζ ↦ Real.exp (-((ζ - μ) ^ 2) / (2 * σ ^ 2))
  set I := ∫ ζ in (0 : ℝ)..1, g ζ
  have hg_int : IntervalIntegrable g volume 0 1 :=
    (by fun_prop : Continuous g).intervalIntegrable _ _
  have h_pt : ∀ ζ ∈ Set.Icc (0 : ℝ) 1, |g ζ - 1| < δ := fun ζ hζ ↦ by
    have h := hσ ζ hζ; rwa [Real.dist_eq, abs_sub_comm] at h
  have hI_low : 1 - δ ≤ I := by
    simpa using intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_const (c := 1 - δ)) hg_int fun ζ hζ ↦ by
        linarith [(abs_lt.mp (h_pt ζ hζ)).1]
  have hI_high : I ≤ 1 + δ := by
    simpa using intervalIntegral.integral_mono_on zero_le_one hg_int
      (intervalIntegrable_const (c := 1 + δ)) fun ζ hζ ↦ by linarith [(abs_lt.mp (h_pt ζ hζ)).2]
  have hI_half : 1 / 2 ≤ I := by linarith [min_le_left (1 / 2 : ℝ) (ε / 4)]
  have hI_pos : 0 < I := by linarith
  have hdiff : g s / I - 1 = ((g s - 1) - (I - 1)) / I := by field_simp [hI_pos.ne']; ring
  rw [Real.dist_eq, abs_sub_comm]
  change |g s / I - 1| < ε
  rw [hdiff, abs_div, abs_of_pos hI_pos]
  have hnum : |(g s - 1) - (I - 1)| < 2 * δ := by
    have hI_abs : |I - 1| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith [abs_sub (g s - 1) (I - 1), h_pt s hs]
  have hdiv : |(g s - 1) - (I - 1)| / I < (2 * δ) / (1 / 2) :=
    (div_lt_div_of_pos_right hnum hI_pos).trans_le
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) hI_half)
  exact hdiv.trans_le (by linarith [min_le_right (1 / 2 : ℝ) (ε / 4)])

private lemma tendstoUniformlyOn_clusteringCdf_of_pdf_one {ι : Type*} {p : Filter ι}
    {F : ι → ℝ → ℝ} (hF_pdf : ∀ᶠ i in p, IsClusteringPdf (F i))
    (hF_unif : TendstoUniformlyOn F (fun _ ↦ (1 : ℝ)) p (Set.Icc 0 1)) :
    TendstoUniformlyOn (fun i ↦ clusteringCdf (F i)) id p (Set.Icc 0 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  filter_upwards [hF_pdf, Metric.tendstoUniformlyOn_iff.mp hF_unif (ε / 2) hε2]
    with i hi_pdf hi s hs
  rw [Real.dist_eq, abs_sub_comm, id_eq]
  have hdiff : clusteringCdf (F i) s - s = ∫ ζ in (0 : ℝ)..s, (F i ζ - 1) := by
    rw [clusteringCdf_apply, intervalIntegral.integral_sub
      (hi_pdf.intervalIntegrable ⟨le_rfl, zero_le_one⟩ hs) intervalIntegrable_const,
      intervalIntegral.integral_const]
    simp
  rw [hdiff]
  have hsub : Set.Icc 0 s ⊆ Set.Icc 0 1 := fun x hx ↦ ⟨hx.1, hx.2.trans hs.2⟩
  have habs_int : IntervalIntegrable (fun ζ ↦ |F i ζ - 1|) volume 0 s :=
    (((hi_pdf.continuousOn.sub continuousOn_const).abs).mono hsub).intervalIntegrable_of_Icc hs.1
  have hle : |∫ ζ in (0 : ℝ)..s, (F i ζ - 1)| ≤ s * (ε / 2) := by
    calc |∫ ζ in (0 : ℝ)..s, (F i ζ - 1)|
        ≤ ∫ ζ in (0 : ℝ)..s, |F i ζ - 1| := intervalIntegral.abs_integral_le_integral_abs hs.1
      _ ≤ ∫ _ in (0 : ℝ)..s, (ε / 2) :=
          intervalIntegral.integral_mono_on hs.1 habs_int intervalIntegrable_const fun ζ hζ ↦ by
            have h := hi ζ (hsub hζ); rw [Real.dist_eq, abs_sub_comm] at h; exact h.le
      _ = s * (ε / 2) := by simp [mul_div_assoc]
  linarith [mul_le_mul_of_nonneg_right hs.2 hε2.le]

private lemma tendstoUniformlyOn_invClusteringCdf_of_cdf_id {ι : Type*} {p : Filter ι}
    {F : ι → ℝ → ℝ} (hF_pdf : ∀ᶠ i in p, IsClusteringPdf (F i))
    (hF_cdf : TendstoUniformlyOn (fun i ↦ clusteringCdf (F i)) id p (Set.Icc 0 1)) :
    TendstoUniformlyOn (fun i ↦ invClusteringCdf (F i)) id p (Set.Icc 0 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hF_pdf, Metric.tendstoUniformlyOn_iff.mp hF_cdf ε hε] with i hi_pdf hi u hu
  have hbound := hi (invClusteringCdf (F i) u) (invClusteringCdf_mem_Icc hi_pdf hu)
  rw [clusteringCdf_invClusteringCdf hi_pdf hu, id_eq, dist_comm] at hbound
  simpa only [id_eq] using hbound

private lemma tendstoUniformlyOn_adaptiveTimeMap_of_invCdf_id {ι : Type*} {p : Filter ι}
    {F : ι → ℝ → ℝ} (tf : ℝ)
    (h_inv : TendstoUniformlyOn (fun i ↦ invClusteringCdf (F i)) id p (Set.Icc 0 1)) :
    TendstoUniformlyOn (fun i ↦ adaptiveTimeMap (F i) tf) (affineTime 0 tf) p
      (Set.Icc (-1) 1) := by
  have hmul := Real.uniformContinuous_const_mul (x := tf).comp_tendstoUniformlyOn
    ((h_inv.comp tauNorm).mono mapsTo_tauNorm_Icc)
  exact hmul.congr_right fun τ _ ↦ by
    simp only [Function.comp_apply, id_eq, tauNorm_apply, affineTime_zero_left]

private lemma tendstoUniformlyOn_adaptiveTimeJacobian_of_pdf_one {ι : Type*} {p : Filter ι}
    {F : ι → ℝ → ℝ} (tf : ℝ) (hF_pdf : ∀ᶠ i in p, IsClusteringPdf (F i))
    (hF_unif : TendstoUniformlyOn F (fun _ ↦ (1 : ℝ)) p (Set.Icc 0 1)) :
    TendstoUniformlyOn (fun i ↦ adaptiveTimeJacobian (F i) tf) (fun _ ↦ tf / 2) p
      (Set.Icc (-1) 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set δ := min (1 / 2 : ℝ) (ε / (|tf| + 1))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  filter_upwards [hF_pdf, Metric.tendstoUniformlyOn_iff.mp hF_unif δ hδ] with i hi_pdf hi τ hτ
  set s := invClusteringCdf (F i) (tauNorm τ)
  have hfs_dist := hi s (invClusteringCdf_mem_Icc hi_pdf (mapsTo_tauNorm_Icc hτ))
  rw [Real.dist_eq, abs_sub_comm] at hfs_dist
  have hfs_low : 1 / 2 ≤ F i s := by
    linarith [(abs_lt.mp hfs_dist).1, min_le_left (1 / 2 : ℝ) (ε / (|tf| + 1))]
  have hfs_pos : 0 < F i s := by linarith
  rw [Real.dist_eq, abs_sub_comm, adaptiveTimeJacobian_apply]
  change |tf / (2 * F i s) - tf / 2| < ε
  have hdiff : tf / (2 * F i s) - tf / 2 = tf * (1 - F i s) / (2 * F i s) := by
    field_simp [hfs_pos.ne']
  rw [hdiff, abs_div, abs_mul, abs_of_pos (mul_pos zero_lt_two hfs_pos), abs_sub_comm]
  have hle1 : |tf| * |F i s - 1| / (2 * F i s) ≤ |tf| * |F i s - 1| :=
    div_le_self (by positivity) (by linarith)
  have hlt3 : (|tf| + 1) * δ ≤ ε :=
    (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
  rcases eq_or_ne tf 0 with rfl | htf_ne
  · simpa using hε
  · have hstrict : |tf| * |F i s - 1| < (|tf| + 1) * δ :=
      (mul_lt_mul_of_pos_left hfs_dist (abs_pos.mpr htf_ne)).trans
        (mul_lt_mul_of_pos_right (by linarith) hδ)
    exact (hle1.trans_lt hstrict).trans_le hlt3

private lemma eventually_isClusteringPdf_truncatedGaussianPdf (μ : ℝ) :
    ∀ᶠ σ in Filter.atTop, IsClusteringPdf (truncatedGaussianPdf μ σ) :=
  (Filter.eventually_gt_atTop (0 : ℝ)).mono fun _ hσ ↦
    @IsPosClusteringPdf.toIsClusteringPdf _ (isPosClusteringPdf_truncatedGaussianPdf μ hσ)

private lemma eventually_isClusteringPdf_floorBlendedPdf (μ : ℝ) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    ∀ᶠ σ in Filter.atTop, IsClusteringPdf (floorBlendedPdf ε (truncatedGaussianPdf μ σ)) :=
  (eventually_isClusteringPdf_truncatedGaussianPdf μ).mono fun _ hclust ↦
    @IsPosClusteringPdf.toIsClusteringPdf _ (isPosClusteringPdf_floorBlendedPdf hclust hε)

/-- Uniform convergence $F_X(s; \mu, \sigma) \to s$ on $[0, 1]$ as $\sigma \to \infty$ for the
truncated Gaussian CDF. -/
theorem tendstoUniformlyOn_clusteringCdf_truncatedGaussianPdf (μ : ℝ) :
    TendstoUniformlyOn (fun σ ↦ clusteringCdf (truncatedGaussianPdf μ σ)) id
      Filter.atTop (Set.Icc 0 1) :=
  tendstoUniformlyOn_clusteringCdf_of_pdf_one (eventually_isClusteringPdf_truncatedGaussianPdf μ)
    (tendstoUniformlyOn_truncatedGaussianPdf_one μ)

/-- Uniform convergence $F_X^{-1}(u; \mu, \sigma) \to u$ on $[0, 1]$ as $\sigma \to \infty$ for
the inverse truncated Gaussian CDF. -/
theorem tendstoUniformlyOn_invClusteringCdf_truncatedGaussianPdf (μ : ℝ) :
    TendstoUniformlyOn (fun σ ↦ invClusteringCdf (truncatedGaussianPdf μ σ)) id
      Filter.atTop (Set.Icc 0 1) :=
  tendstoUniformlyOn_invClusteringCdf_of_cdf_id (eventually_isClusteringPdf_truncatedGaussianPdf μ)
    (tendstoUniformlyOn_clusteringCdf_truncatedGaussianPdf μ)

/-- Uniform recovery of the standard affine collocation mapping (`affineTime 0 tf`) on $[-1, 1]$
as $\sigma \to \infty$ for the adaptive node placement transformation driven by
`truncatedGaussianPdf μ σ`. -/
theorem tendstoUniformlyOn_adaptiveTimeMap_truncatedGaussianPdf (μ tf : ℝ) :
    TendstoUniformlyOn (fun σ ↦ adaptiveTimeMap (truncatedGaussianPdf μ σ) tf)
      (affineTime 0 tf) Filter.atTop (Set.Icc (-1) 1) :=
  tendstoUniformlyOn_adaptiveTimeMap_of_invCdf_id tf
    (tendstoUniformlyOn_invClusteringCdf_truncatedGaussianPdf μ)

/-- Uniform convergence of `floorBlendedPdf ε (truncatedGaussianPdf μ σ)` to `1` on $[0, 1]$ as
$\sigma \to \infty$. -/
theorem tendstoUniformlyOn_floorBlendedPdf_truncatedGaussianPdf_one (μ ε : ℝ) :
    TendstoUniformlyOn (fun σ ↦ floorBlendedPdf ε (truncatedGaussianPdf μ σ))
      (fun _ ↦ (1 : ℝ)) Filter.atTop (Set.Icc 0 1) := by
  have huc : UniformContinuous (fun x : ℝ ↦ (1 - ε) * x + ε) :=
    Real.uniformContinuous_const_mul.add uniformContinuous_const
  exact (huc.comp_tendstoUniformlyOn (tendstoUniformlyOn_truncatedGaussianPdf_one μ)).congr_right
    fun _ _ ↦ by simp

/-- Uniform recovery of the standard affine collocation mapping (`affineTime 0 tf`) on $[-1, 1]$
as $\sigma \to \infty$ for the $\varepsilon$-floor blended adaptive transformation
`adaptiveTimeMap (floorBlendedPdf ε (truncatedGaussianPdf μ σ)) tf` ($\varepsilon \in (0, 1)$). -/
theorem tendstoUniformlyOn_adaptiveTimeMap_floorBlendedPdf (μ tf : ℝ) {ε : ℝ}
    (hε : ε ∈ Set.Ioo 0 1) :
    TendstoUniformlyOn
      (fun σ ↦ adaptiveTimeMap (floorBlendedPdf ε (truncatedGaussianPdf μ σ)) tf)
      (affineTime 0 tf) Filter.atTop (Set.Icc (-1) 1) := by
  have hpdf := eventually_isClusteringPdf_floorBlendedPdf μ hε
  have hcdf := tendstoUniformlyOn_clusteringCdf_of_pdf_one hpdf
    (tendstoUniformlyOn_floorBlendedPdf_truncatedGaussianPdf_one μ ε)
  exact tendstoUniformlyOn_adaptiveTimeMap_of_invCdf_id tf
    (tendstoUniformlyOn_invClusteringCdf_of_cdf_id hpdf hcdf)

/-- Uniform convergence of the adaptive Jacobian
`adaptiveTimeJacobian (truncatedGaussianPdf μ σ) tf` to the constant affine Jacobian $t_f / 2$ on
$[-1, 1]$ as $\sigma \to \infty$. -/
theorem tendstoUniformlyOn_adaptiveTimeJacobian_truncatedGaussianPdf (μ tf : ℝ) :
    TendstoUniformlyOn (fun σ ↦ adaptiveTimeJacobian (truncatedGaussianPdf μ σ) tf)
      (fun _ ↦ tf / 2) Filter.atTop (Set.Icc (-1) 1) :=
  tendstoUniformlyOn_adaptiveTimeJacobian_of_pdf_one tf
    (eventually_isClusteringPdf_truncatedGaussianPdf μ)
    (tendstoUniformlyOn_truncatedGaussianPdf_one μ)

/-- Uniform convergence of the $\varepsilon$-floor blended adaptive Jacobian
`adaptiveTimeJacobian (floorBlendedPdf ε (truncatedGaussianPdf μ σ)) tf` to the constant affine
Jacobian $t_f / 2$ on $[-1, 1]$ as $\sigma \to \infty$ for $\varepsilon \in (0, 1)$. -/
theorem tendstoUniformlyOn_adaptiveTimeJacobian_floorBlendedPdf (μ tf : ℝ) {ε : ℝ}
    (hε : ε ∈ Set.Ioo 0 1) :
    TendstoUniformlyOn
      (fun σ ↦ adaptiveTimeJacobian (floorBlendedPdf ε (truncatedGaussianPdf μ σ)) tf)
      (fun _ ↦ tf / 2) Filter.atTop (Set.Icc (-1) 1) :=
  tendstoUniformlyOn_adaptiveTimeJacobian_of_pdf_one tf
    (eventually_isClusteringPdf_floorBlendedPdf μ hε)
    (tendstoUniformlyOn_floorBlendedPdf_truncatedGaussianPdf_one μ ε)

end Papers.arxiv_2610_12827
