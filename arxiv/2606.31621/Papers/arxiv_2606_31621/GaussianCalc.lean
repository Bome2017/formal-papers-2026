module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Wilkinson, Christopher Ferro,
   "Calibrated Probability Forecast Sequences and Measure-Valued Martingales", arXiv:2606.31621,
   https://arxiv.org/abs/2606.31621. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Gaussian Convolution and Example Calculations

This module formalizes the analytic, probabilistic, and algebraic identities used in
Section 6 (*Examples*) of Wilkinson and Ferro, *Calibrated Probability Forecast Sequences and
Measure-Valued Martingales* (`arXiv:2606.31621v1`), using standard Lean axioms:

- **Standard normal CDF and Gaussian convolution identity**: strict monotonicity, continuity,
  symmetry, affine scaling, quantile inverse on $(0, 1)$, and the normal CDF convolution identity
  $$\int_{\mathbb{R}} \Phi(z) \, d\Phi\!\left(\frac{z - \mu}{\sigma}\right)
    = \Phi\!\left(\frac{\mu}{\sqrt{1 + \sigma^2}}\right).$$
- **Smoothed and overdispersed Gaussian forecast identities**: recurrence and difference formulas
  for smoothed forecast means, variance ratios $(4n - 4i + 1) / (4n - 4i + 4)$, and expected
  forecast revisions.
- **Cubic bijection and piecewise polynomial integrals**: strict monotonicity and inverse of
  $p(t) = \frac{5}{3} t - t^2 + \frac{1}{3} t^3$ on $[0, 1]$, together with the piecewise
  conditional cumulative distribution functions and Lebesgue integral evaluations on $[0, 1]$.
-/

public section

namespace Papers.arxiv_2606_31621

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-! ## Section 1: Standard Normal CDF and Gaussian Convolution Identity -/

/-- The standard normal cumulative distribution function $\Phi(x) = \mathbb{P}(Z \le x)$ for
$Z \sim N(0, 1)$. -/
noncomputable def stdNormalCdf (x : ℝ) : ℝ :=
  ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x

/-- Application lemma for `stdNormalCdf`. -/
@[simp]
theorem stdNormalCdf_apply (x : ℝ) :
    stdNormalCdf x = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x := by
  rw [stdNormalCdf]

/-- Nonnegativity of `stdNormalCdf`. -/
theorem stdNormalCdf_nonneg (x : ℝ) : 0 ≤ stdNormalCdf x := ProbabilityTheory.cdf_nonneg _ x

/-- Upper bound `stdNormalCdf x ≤ 1`. -/
theorem stdNormalCdf_le_one (x : ℝ) : stdNormalCdf x ≤ 1 := ProbabilityTheory.cdf_le_one _ x

/-- Monotonicity of `stdNormalCdf`. -/
theorem monotone_stdNormalCdf : Monotone stdNormalCdf := ProbabilityTheory.monotone_cdf _

/-- Lower limit of `stdNormalCdf` at $-\infty$. -/
theorem tendsto_stdNormalCdf_atBot : Tendsto stdNormalCdf atBot (𝓝 0) :=
  ProbabilityTheory.tendsto_cdf_atBot _

/-- Upper limit of `stdNormalCdf` at $+\infty$. -/
theorem tendsto_stdNormalCdf_atTop : Tendsto stdNormalCdf atTop (𝓝 1) :=
  ProbabilityTheory.tendsto_cdf_atTop _

/-- Integral representation of `stdNormalCdf` via the standard normal density. -/
theorem stdNormalCdf_eq_integral (x : ℝ) :
    stdNormalCdf x = ∫ t in Set.Iic x, ProbabilityTheory.gaussianPDFReal 0 1 t := by
  rw [stdNormalCdf_apply, ProbabilityTheory.cdf_eq_real, Measure.real,
    ProbabilityTheory.gaussianReal_apply_eq_integral 0 one_ne_zero, ENNReal.toReal_ofReal]
  exact integral_nonneg fun t ↦ ProbabilityTheory.gaussianPDFReal_nonneg 0 1 t

/-- Strict monotonicity of the standard normal CDF $\Phi$. -/
theorem strictMono_stdNormalCdf : StrictMono stdNormalCdf := by
  intro a b hab
  have hdiff :
      ENNReal.ofReal (stdNormalCdf b - stdNormalCdf a) =
        ProbabilityTheory.gaussianReal 0 1 (Set.Ioc a b) := by
    have hsdiff : Set.Iic b \ Set.Iic a = Set.Ioc a b := by ext z; simp
    rw [ENNReal.ofReal_sub _ (stdNormalCdf_nonneg a), stdNormalCdf_apply, stdNormalCdf_apply,
      ProbabilityTheory.ofReal_cdf, ProbabilityTheory.ofReal_cdf,
      ← measure_sdiff (Set.Iic_subset_Iic.mpr hab.le) measurableSet_Iic.nullMeasurableSet
        (measure_ne_top _ _), hsdiff]
  have hpos : 0 < ProbabilityTheory.gaussianReal 0 1 (Set.Ioc a b) := by
    by_contra hzero
    rw [not_lt, nonpos_iff_eq_zero] at hzero
    have hvol : volume (Set.Ioc a b) = 0 :=
      ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 one_ne_zero hzero
    rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero, sub_nonpos] at hvol
    exact hab.not_ge hvol
  rw [← hdiff, ENNReal.ofReal_pos, sub_pos] at hpos
  exact hpos

/-- Injectivity of the standard normal CDF $\Phi$. -/
theorem stdNormalCdf_injective : Function.Injective stdNormalCdf :=
  strictMono_stdNormalCdf.injective

/-- Continuity of the standard normal CDF $\Phi$. -/
theorem continuous_stdNormalCdf : Continuous stdNormalCdf := by
  have hint : Integrable (ProbabilityTheory.gaussianPDFReal 0 1) volume :=
    ProbabilityTheory.integrable_gaussianPDFReal 0 1
  have hprim : Continuous (fun x ↦ ∫ t in (0 : ℝ)..x, ProbabilityTheory.gaussianPDFReal 0 1 t) :=
    intervalIntegral.continuous_primitive (fun _ _ ↦ hint.intervalIntegrable) 0
  have heq :
      stdNormalCdf =
        fun x ↦ (∫ t in Set.Iic (0 : ℝ), ProbabilityTheory.gaussianPDFReal 0 1 t) +
          ∫ t in (0 : ℝ)..x, ProbabilityTheory.gaussianPDFReal 0 1 t := by
    ext x
    rw [stdNormalCdf_eq_integral]
    rcases le_total 0 x with hx | hx
    · rw [intervalIntegral.integral_of_le hx, ← setIntegral_union (Set.Iic_disjoint_Ioc le_rfl)
        measurableSet_Ioc hint.integrableOn hint.integrableOn, Set.Iic_union_Ioc_eq_Iic hx]
    · have hsdiff : Set.Iic (0 : ℝ) \ Set.Iic x = Set.Ioc x 0 := by ext z; simp
      rw [intervalIntegral.integral_of_ge hx, ← sub_eq_add_neg, ← hsdiff,
        setIntegral_sdiff measurableSet_Iic hint.integrableOn (Set.Iic_subset_Iic.mpr hx)]
      ring
  rw [heq]
  exact continuous_const.add hprim

/-- Symmetry of the standard normal CDF: $\Phi(-x) = 1 - \Phi(x)$. -/
theorem stdNormalCdf_neg (x : ℝ) : stdNormalCdf (-x) = 1 - stdNormalCdf x := by
  have hneg :
      (ProbabilityTheory.gaussianReal 0 1).map (fun t : ℝ ↦ -t) =
        ProbabilityTheory.gaussianReal 0 1 := by
    simpa using (ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := 1))
  have hpre : (fun t : ℝ ↦ -t) ⁻¹' Set.Iic (-x) = Set.Ici x := by ext t; simp
  have h1 :
      ENNReal.ofReal (stdNormalCdf (-x)) = ProbabilityTheory.gaussianReal 0 1 (Set.Ici x) := by
    rw [stdNormalCdf_apply, ProbabilityTheory.ofReal_cdf, ← hneg,
      Measure.map_apply measurable_neg measurableSet_Iic, hpre, hneg]
  have hsing : ProbabilityTheory.gaussianReal 0 1 {x} = 0 := by
    rw [ProbabilityTheory.gaussianReal_apply_eq_integral 0 one_ne_zero,
      MeasureTheory.integral_singleton, Measure.real, measure_singleton,
      ENNReal.toReal_zero, zero_smul, ENNReal.ofReal_zero]
  have h2 :
      ENNReal.ofReal (stdNormalCdf x) = ProbabilityTheory.gaussianReal 0 1 (Set.Iio x) := by
    rw [stdNormalCdf_apply, ProbabilityTheory.ofReal_cdf, ← Set.Iio_union_right,
      measure_union (by simp) (measurableSet_singleton x), hsing, add_zero]
  have hdisj : Disjoint (Set.Iio x) (Set.Ici x) := by
    rw [Set.disjoint_left]
    intro z hz1 hz2
    simp only [Set.mem_Iio, Set.mem_Ici] at hz1 hz2
    linarith
  have huniv :
      ProbabilityTheory.gaussianReal 0 1 (Set.Iio x) +
        ProbabilityTheory.gaussianReal 0 1 (Set.Ici x) = 1 := by
    rw [← measure_union hdisj measurableSet_Ici, Set.Iio_union_Ici, measure_univ]
  have hsum : ENNReal.ofReal (stdNormalCdf x + stdNormalCdf (-x)) = ENNReal.ofReal 1 := by
    rw [ENNReal.ofReal_add (stdNormalCdf_nonneg x) (stdNormalCdf_nonneg (-x)),
      h2, h1, huniv, ENNReal.ofReal_one]
  have heq := (ENNReal.ofReal_eq_ofReal_iff
    (add_nonneg (stdNormalCdf_nonneg x) (stdNormalCdf_nonneg (-x))) zero_le_one).mp hsum
  linarith

/-- Value of the standard normal CDF at zero: $\Phi(0) = 1/2$. -/
theorem stdNormalCdf_zero : stdNormalCdf 0 = 1 / 2 := by
  have h := stdNormalCdf_neg 0; rw [neg_zero] at h; linarith

/-- Characterization $\Phi(x) = 1/2 \iff x = 0$. -/
theorem stdNormalCdf_eq_half_iff {x : ℝ} : stdNormalCdf x = 1 / 2 ↔ x = 0 := by
  rw [← stdNormalCdf_zero, stdNormalCdf_injective.eq_iff]

/-- Affine scaling of a nondegenerate Gaussian CDF in terms of $\Phi$:
for $v \neq 0$, $\mathbb{P}_{X \sim N(\mu, v)}(X \le y) = \Phi((y - \mu) / \sqrt{v})$. -/
theorem cdf_gaussianReal_eq_stdNormalCdf (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (y : ℝ) :
    ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal μ v) y =
      stdNormalCdf ((y - μ) / Real.sqrt (v : ℝ)) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hsqrt_pos : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.mpr hv_pos
  have hmap1 :
      (ProbabilityTheory.gaussianReal μ v).map (fun x : ℝ ↦ x - μ) =
        ProbabilityTheory.gaussianReal 0 v := by
    simpa using (ProbabilityTheory.gaussianReal_map_sub_const (μ := μ) (v := v) μ)
  have hmap2 :
      (ProbabilityTheory.gaussianReal 0 v).map (fun x : ℝ ↦ x / Real.sqrt (v : ℝ)) =
        ProbabilityTheory.gaussianReal 0 1 := by
    rw [ProbabilityTheory.gaussianReal_map_div_const, zero_div]
    congr 1; ext; simp [Real.sq_sqrt hv_pos.le, div_self hv_pos.ne']
  have hpre :
      (fun x : ℝ ↦ (x - μ) / Real.sqrt (v : ℝ)) ⁻¹' Set.Iic ((y - μ) / Real.sqrt (v : ℝ)) =
        Set.Iic y := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic]
    refine ⟨fun h ↦ ?_, fun h ↦ div_le_div_of_nonneg_right (by linarith) hsqrt_pos.le⟩
    have hmul := mul_le_mul_of_nonneg_right h hsqrt_pos.le
    rw [div_mul_cancel₀ _ hsqrt_pos.ne', div_mul_cancel₀ _ hsqrt_pos.ne'] at hmul
    linarith
  have hm1 : Measurable (fun x : ℝ ↦ x - μ) := measurable_id.sub_const _
  have hm2 : Measurable (fun x : ℝ ↦ x / Real.sqrt (v : ℝ)) := measurable_id.div_const _
  calc
    ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal μ v) y
    _ = ((ProbabilityTheory.gaussianReal μ v) (Set.Iic y)).toReal := by
      rw [ProbabilityTheory.cdf_eq_real, Measure.real]
    _ = (((ProbabilityTheory.gaussianReal μ v).map (fun x : ℝ ↦ x - μ)).map
          (fun x : ℝ ↦ x / Real.sqrt (v : ℝ)) (Set.Iic ((y - μ) / Real.sqrt (v : ℝ)))).toReal := by
      rw [Measure.map_apply hm2 measurableSet_Iic, Measure.map_apply hm1 (hm2 measurableSet_Iic),
        Set.preimage_preimage, hpre]
    _ = stdNormalCdf ((y - μ) / Real.sqrt (v : ℝ)) := by
      rw [hmap1, hmap2, stdNormalCdf_apply, ProbabilityTheory.cdf_eq_real, Measure.real]

/-- Variance-parametrized Gaussian CDF scaling: for $\sigma > 0$,
$\mathbb{P}_{X \sim N(\mu, \sigma^2)}(X \le y) = \Phi((y - \mu) / \sigma)$. -/
theorem cdf_gaussianReal_sq_eq_stdNormalCdf (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) y =
      stdNormalCdf ((y - μ) / σ) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := fun h ↦ by
    have h0 : σ ^ 2 = 0 := congrArg ((↑) : ℝ≥0 → ℝ) h
    linarith [sq_pos_of_pos hσ]
  change ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal μ v) y = _
  rw [cdf_gaussianReal_eq_stdNormalCdf μ hv y, show (v : ℝ) = σ ^ 2 from rfl,
    Real.sqrt_sq hσ.le]

/-- The standard normal quantile function $\Phi^{-1}$ on $\mathbb{R}$, defined via `Function.invFun`
and inverting $\Phi$ on $(0, 1)$. -/
noncomputable def stdNormalQuantile (u : ℝ) : ℝ :=
  Function.invFun stdNormalCdf u

/-- Application lemma for `stdNormalQuantile`. -/
@[simp]
theorem stdNormalQuantile_apply (u : ℝ) : stdNormalQuantile u = Function.invFun stdNormalCdf u := by
  rw [stdNormalQuantile]

/-- Left inverse property $\Phi^{-1}(\Phi(x)) = x$ for all $x \in \mathbb{R}$. -/
theorem stdNormalQuantile_stdNormalCdf (x : ℝ) : stdNormalQuantile (stdNormalCdf x) = x :=
  Function.leftInverse_invFun stdNormalCdf_injective x

/-- Surjectivity of $\Phi$ onto $(0, 1)$: for every $u \in (0, 1)$, $\Phi(\Phi^{-1}(u)) = u$. -/
theorem stdNormalCdf_stdNormalQuantile {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    stdNormalCdf (stdNormalQuantile u) = u := by
  have hex : ∃ x : ℝ, stdNormalCdf x = u := by
    obtain ⟨a, ha⟩ := (tendsto_stdNormalCdf_atBot.eventually (eventually_lt_nhds hu.1)).exists
    obtain ⟨b, hb⟩ := (tendsto_stdNormalCdf_atTop.eventually (eventually_gt_nhds hu.2)).exists
    have hab : a ≤ b := by
      by_contra hba
      have hmono := monotone_stdNormalCdf (le_of_not_ge hba)
      linarith
    obtain ⟨x, _, hx⟩ :=
      intermediate_value_Icc hab continuous_stdNormalCdf.continuousOn ⟨ha.le, hb.le⟩
    exact ⟨x, hx⟩
  exact Function.invFun_eq hex

/-- Strict monotonicity of $\Phi^{-1}$ on $(0, 1)$. -/
theorem strictMonoOn_stdNormalQuantile : StrictMonoOn stdNormalQuantile (Set.Ioo (0 : ℝ) 1) := by
  intro u hu v hv huv
  by_contra hle
  have hmono := monotone_stdNormalCdf (le_of_not_gt hle)
  rw [stdNormalCdf_stdNormalQuantile hu, stdNormalCdf_stdNormalQuantile hv] at hmono
  exact huv.not_ge hmono

/-- Value of the standard normal quantile at $1/2$: $\Phi^{-1}(1/2) = 0$. -/
theorem stdNormalQuantile_half : stdNormalQuantile (1 / 2) = 0 := by
  rw [← stdNormalCdf_zero, stdNormalQuantile_stdNormalCdf]

/-- Equivalence $\Phi^{-1}(u) = 0 \iff u = 1/2$ for $u \in (0, 1)$. -/
theorem stdNormalQuantile_eq_zero_iff {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    stdNormalQuantile u = 0 ↔ u = 1 / 2 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact stdNormalQuantile_half⟩
  rw [← stdNormalCdf_stdNormalQuantile hu, h, stdNormalCdf_zero]

/-- **Normal CDF Convolution Identity** (`\label{normal_identity}`, Eq. 633):
for any mean $\mu \in \mathbb{R}$ and variance $v \in \mathbb{R}_{\ge 0}$,
$$\int_{\mathbb{R}} \Phi(z) \, dN(\mu, v)(z) = \Phi\!\left(\frac{\mu}{\sqrt{1 + v}}\right).$$ -/
theorem integral_stdNormalCdf_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    ∫ z, stdNormalCdf z ∂(ProbabilityTheory.gaussianReal μ v) =
      stdNormalCdf (μ / Real.sqrt (1 + (v : ℝ))) := by
  let P : Measure (ℝ × ℝ) :=
    (ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal μ v)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ p.2}
  have hS : MeasurableSet S := measurableSet_le measurable_fst measurable_snd
  have hfubini :
      P S = ENNReal.ofReal (∫ y, stdNormalCdf y ∂(ProbabilityTheory.gaussianReal μ v)) := by
    rw [Measure.prod_apply_symm hS]
    have hsec : ∀ y : ℝ,
        (ProbabilityTheory.gaussianReal 0 1) ((fun x : ℝ ↦ (x, y)) ⁻¹' S) =
          ENNReal.ofReal (stdNormalCdf y) := fun y ↦ by
      rw [show ((fun x : ℝ ↦ (x, y)) ⁻¹' S) = Set.Iic y from rfl,
        stdNormalCdf_apply, ProbabilityTheory.ofReal_cdf]
    simp_rw [hsec]
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · exact Integrable.mono' (integrable_const (1 : ℝ))
        continuous_stdNormalCdf.aestronglyMeasurable
        (Filter.Eventually.of_forall fun y ↦ by
          rw [Real.norm_of_nonneg (stdNormalCdf_nonneg y)]
          exact stdNormalCdf_le_one y)
    · exact Filter.Eventually.of_forall stdNormalCdf_nonneg
  have hindep : IndepFun Prod.fst Prod.snd P :=
    ProbabilityTheory.indepFun_prod measurable_id measurable_id
  have hfst : HasLaw Prod.fst (ProbabilityTheory.gaussianReal 0 1) P :=
    ⟨measurable_fst.aemeasurable, by simp [P, Measure.map_fst_prod]⟩
  have hsnd : HasLaw Prod.snd (ProbabilityTheory.gaussianReal μ v) P :=
    ⟨measurable_snd.aemeasurable, by simp [P, Measure.map_snd_prod]⟩
  have hdiff_law :
      P.map (fun p : ℝ × ℝ ↦ p.1 - p.2) = ProbabilityTheory.gaussianReal (-μ) (1 + v) := by
    have hadd := ProbabilityTheory.gaussianReal_add_gaussianReal_of_indepFun
      hindep.neg_right hfst (ProbabilityTheory.gaussianReal_neg hsnd)
    convert hadd using 1; ext p; simp
  have h1v_pos : 0 < (1 : ℝ) + (v : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt (1 + (v : ℝ)) := Real.sqrt_pos.mpr h1v_pos
  have hmap_div :
      (ProbabilityTheory.gaussianReal (-μ) (1 + v)).map (fun x : ℝ ↦ x / Real.sqrt (1 + (v : ℝ))) =
        ProbabilityTheory.gaussianReal (-μ / Real.sqrt (1 + (v : ℝ))) 1 := by
    rw [ProbabilityTheory.gaussianReal_map_div_const]
    congr 1; ext; simp [Real.sq_sqrt h1v_pos.le, div_self h1v_pos.ne']
  have hmap_add :
      (ProbabilityTheory.gaussianReal (-μ / Real.sqrt (1 + (v : ℝ))) 1).map
          (fun x : ℝ ↦ x + μ / Real.sqrt (1 + (v : ℝ))) = ProbabilityTheory.gaussianReal 0 1 := by
    rw [ProbabilityTheory.gaussianReal_map_add_const]; congr 1; ring
  have hm1 : Measurable (fun x : ℝ ↦ x / Real.sqrt (1 + (v : ℝ))) := measurable_id.div_const _
  have hm2 : Measurable (fun x : ℝ ↦ x + μ / Real.sqrt (1 + (v : ℝ))) := measurable_id.add_const _
  have hm3 : Measurable (fun p : ℝ × ℝ ↦ p.1 - p.2) := measurable_fst.sub measurable_snd
  have hpre_S :
      (fun p : ℝ × ℝ ↦ (p.1 - p.2) / Real.sqrt (1 + (v : ℝ)) + μ / Real.sqrt (1 + (v : ℝ))) ⁻¹'
        Set.Iic (μ / Real.sqrt (1 + (v : ℝ))) = S := by
    ext p
    simp only [Set.mem_preimage, Set.mem_Iic, S, Set.mem_ofPred_eq, add_le_iff_nonpos_left,
      div_nonpos_iff]
    exact ⟨by rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> linarith,
      fun hp ↦ Or.inr ⟨sub_nonpos.mpr hp, hsqrt_pos.le⟩⟩
  have hprob : P S = ENNReal.ofReal (stdNormalCdf (μ / Real.sqrt (1 + (v : ℝ)))) := by
    rw [stdNormalCdf_apply, ProbabilityTheory.ofReal_cdf, ← hmap_add, ← hmap_div, ← hdiff_law,
      Measure.map_apply hm2 measurableSet_Iic, Measure.map_apply hm1 (hm2 measurableSet_Iic),
      Measure.map_apply hm3 (hm1 (hm2 measurableSet_Iic)),
      Set.preimage_preimage, Set.preimage_preimage, hpre_S]
  rw [hfubini, ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun y ↦ stdNormalCdf_nonneg y) (stdNormalCdf_nonneg _)] at hprob
  exact hprob

/-- Explicit Lebesgue-integral form of the normal CDF convolution identity against the Gaussian
density `gaussianPDFReal`. -/
theorem integral_stdNormalCdf_mul_gaussianPDFReal (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ z, stdNormalCdf z * ProbabilityTheory.gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ z =
      stdNormalCdf (μ / Real.sqrt (1 + σ ^ 2)) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := fun h ↦ by
    have h0 : σ ^ 2 = 0 := congrArg ((↑) : ℝ≥0 → ℝ) h
    linarith [sq_pos_of_pos hσ]
  change ∫ z, stdNormalCdf z * ProbabilityTheory.gaussianPDFReal μ v z = _
  simp_rw [mul_comm (stdNormalCdf _), ← smul_eq_mul]
  rw [← ProbabilityTheory.integral_gaussianReal_eq_integral_smul hv,
    integral_stdNormalCdf_gaussianReal, show (v : ℝ) = σ ^ 2 from rfl]

/-- **Normal CDF Convolution Identity** (`\label{normal_identity}`, Eq. 633) in standard-deviation
parametrization for $\sigma > 0$. -/
theorem integral_cdf_gaussianReal (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ z, ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) z
        ∂(ProbabilityTheory.gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) =
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (μ / Real.sqrt (1 + σ ^ 2)) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := fun h ↦ by
    have h0 : σ ^ 2 = 0 := congrArg ((↑) : ℝ≥0 → ℝ) h
    linarith [sq_pos_of_pos hσ]
  change ∫ z, ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) z
      ∂(ProbabilityTheory.gaussianReal μ v) = _
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul hv]
  have h := integral_stdNormalCdf_mul_gaussianPDFReal μ hσ
  simp only [stdNormalCdf_apply, smul_eq_mul] at h ⊢
  simpa only [mul_comm] using h

/-! ## Section 2: Algebraic and Expectation Identities for Examples 6.1 and 6.2 -/

/-- Smoothed forecast mean $Q_i = \sum_{j=2}^i \left(1 - \frac{1}{2^{i+1-j}}\right) A_j$
from Example 6.1 (Eq. 604). -/
noncomputable def smoothedMean (A : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 2 i, (1 - 1 / (2 : ℝ) ^ (i + 1 - j)) * A j

/-- Application lemma for `smoothedMean`. -/
@[simp]
theorem smoothedMean_apply (A : ℕ → ℝ) (i : ℕ) :
    smoothedMean A i = ∑ j ∈ Finset.Icc 2 i, (1 - 1 / (2 : ℝ) ^ (i + 1 - j)) * A j := by
  rw [smoothedMean]

/-- Base case $Q_1 = 0$ for smoothed forecast means (Eq. 606). -/
theorem smoothedMean_one (A : ℕ → ℝ) : smoothedMean A 1 = 0 := by
  simp [smoothedMean_apply]

/-- Recurrence $Q_{i+1} = \frac{1}{2} Q_i + \frac{1}{2} \sum_{j=2}^{i+1} A_j$ for smoothed
forecast means (Eq. 614–615). -/
theorem smoothedMean_succ (A : ℕ → ℝ) {i : ℕ} (hi : 1 ≤ i) :
    smoothedMean A (i + 1) =
      (1 / 2 : ℝ) * smoothedMean A i + (1 / 2 : ℝ) * ∑ j ∈ Finset.Icc 2 (i + 1), A j := by
  have hIcc : Finset.Icc 2 (i + 1) = insert (i + 1) (Finset.Icc 2 i) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : i + 1 ∉ Finset.Icc 2 i := by simp
  have htop :
      (1 - 1 / (2 : ℝ) ^ (i + 1 + 1 - (i + 1))) * A (i + 1) = (1 / 2 : ℝ) * A (i + 1) := by
    rw [show i + 1 + 1 - (i + 1) = 1 by omega]; norm_num
  rw [smoothedMean_apply, smoothedMean_apply, hIcc, Finset.sum_insert hnotmem,
    Finset.sum_insert hnotmem, mul_add, Finset.mul_sum, Finset.mul_sum, htop]
  have hsum :
      ∑ j ∈ Finset.Icc 2 i, (1 - 1 / (2 : ℝ) ^ (i + 1 + 1 - j)) * A j =
        (∑ j ∈ Finset.Icc 2 i, (1 / 2 : ℝ) * ((1 - 1 / (2 : ℝ) ^ (i + 1 - j)) * A j)) +
          ∑ j ∈ Finset.Icc 2 i, (1 / 2 : ℝ) * A j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ i := (Finset.mem_Icc.mp hj).2
    rw [show i + 1 + 1 - j = (i + 1 - j) + 1 by omega, pow_succ]; field_simp; ring
  rw [hsum]; ring

/-- Difference identity $Q_{i+1} - Q_i = \sum_{j=2}^i \frac{1}{2^{i+2-j}} A_j + \frac{1}{2} A_{i+1}$
(Eq. 623). -/
theorem smoothedMean_sub (A : ℕ → ℝ) {i : ℕ} (hi : 1 ≤ i) :
    smoothedMean A (i + 1) - smoothedMean A i =
      (∑ j ∈ Finset.Icc 2 i, (1 / (2 : ℝ) ^ (i + 2 - j)) * A j) + (1 / 2 : ℝ) * A (i + 1) := by
  have hIcc : Finset.Icc 2 (i + 1) = insert (i + 1) (Finset.Icc 2 i) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : i + 1 ∉ Finset.Icc 2 i := by simp
  rw [smoothedMean_succ A hi, hIcc, Finset.sum_insert hnotmem, smoothedMean_apply,
    mul_add, Finset.mul_sum, Finset.mul_sum]
  have hsum :
      ((∑ j ∈ Finset.Icc 2 i, (1 / 2 : ℝ) * ((1 - 1 / (2 : ℝ) ^ (i + 1 - j)) * A j)) +
        ∑ j ∈ Finset.Icc 2 i, (1 / 2 : ℝ) * A j) -
        ∑ j ∈ Finset.Icc 2 i, (1 - 1 / (2 : ℝ) ^ (i + 1 - j)) * A j =
      ∑ j ∈ Finset.Icc 2 i, (1 / (2 : ℝ) ^ (i + 2 - j)) * A j := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ i := (Finset.mem_Icc.mp hj).2
    rw [show i + 2 - j = (i + 1 - j) + 1 by omega, pow_succ]; field_simp; ring
  calc
    (∑ j ∈ Finset.Icc 2 i, (1 / 2 : ℝ) * ((1 - 1 / (2 : ℝ) ^ (i + 1 - j)) * A j)) +
        ((1 / 2 : ℝ) * A (i + 1) + ∑ j ∈ Finset.Icc 2 i, (1 / 2 : ℝ) * A j) -
        ∑ j ∈ Finset.Icc 2 i, (1 - 1 / (2 : ℝ) ^ (i + 1 - j)) * A j
    _ = (((∑ j ∈ Finset.Icc 2 i, (1 / 2 : ℝ) * ((1 - 1 / (2 : ℝ) ^ (i + 1 - j)) * A j)) +
          ∑ j ∈ Finset.Icc 2 i, (1 / 2 : ℝ) * A j) -
          ∑ j ∈ Finset.Icc 2 i, (1 - 1 / (2 : ℝ) ^ (i + 1 - j)) * A j) +
        (1 / 2 : ℝ) * A (i + 1) := by ring
    _ = (∑ j ∈ Finset.Icc 2 i, (1 / (2 : ℝ) ^ (i + 2 - j)) * A j) + (1 / 2 : ℝ) * A (i + 1) := by
      rw [hsum]

/-- Synthetic PIT argument identity for smoothed Gaussian forecasts (Eq. 621–623). -/
theorem smoothed_pit_arg_eq (A : ℕ → ℝ) {i : ℕ} (hi : 1 ≤ i) (n : ℕ) (z : ℝ) :
    ((smoothedMean A (i + 1) + Real.sqrt (n - i) * z) - smoothedMean A i) /
        Real.sqrt (n + 1 - i) =
      ((∑ j ∈ Finset.Icc 2 i, (1 / (2 : ℝ) ^ (i + 2 - j)) * A j) +
        (1 / 2 : ℝ) * A (i + 1) + Real.sqrt (n - i) * z) / Real.sqrt (n + 1 - i) := by
  have hsub := smoothedMean_sub A hi
  congr 1
  linarith

/-- Variance ratio identity for Examples 6.1 and 6.2 (Eq. 628, 663):
$$\frac{(1/2)^2 + (\sqrt{n - i})^2}{(\sqrt{n + 1 - i})^2}
  = \frac{4n - 4i + 1}{4n - 4i + 4}.$$ -/
theorem smoothed_variance_identity {n i : ℕ} (hi : i < n) :
    ((1 / 2 : ℝ) ^ 2 + (Real.sqrt (n - i)) ^ 2) / (Real.sqrt (n + 1 - i)) ^ 2 =
      (4 * (n : ℝ) - 4 * i + 1) / (4 * (n : ℝ) - 4 * i + 4) := by
  have hni : (0 : ℝ) ≤ (n : ℝ) - i := by
    have : (i : ℝ) ≤ n := Nat.cast_le.mpr hi.le
    linarith
  have hn1i : (0 : ℝ) < (n : ℝ) + 1 - i := by linarith
  rw [Real.sq_sqrt hni, Real.sq_sqrt hn1i.le]
  have hden : 4 * (n : ℝ) - 4 * i + 4 ≠ 0 := by linarith
  field_simp [hn1i.ne', hden]; ring

/-- Overdispersed variance ratio identity for Example 6.2 (Eq. 663):
$$\frac{1^2 + (2\sqrt{n - i})^2}{(2\sqrt{n + 1 - i})^2}
  = \frac{4n - 4i + 1}{4n - 4i + 4}.$$ -/
theorem overdispersed_variance_identity {n i : ℕ} (hi : i < n) :
    ((1 : ℝ) ^ 2 + (2 * Real.sqrt (n - i)) ^ 2) / (2 * Real.sqrt (n + 1 - i)) ^ 2 =
      (4 * (n : ℝ) - 4 * i + 1) / (4 * (n : ℝ) - 4 * i + 4) := by
  have hni : (0 : ℝ) ≤ (n : ℝ) - i := by
    have : (i : ℝ) ≤ n := Nat.cast_le.mpr hi.le
    linarith
  have hn1i : (0 : ℝ) < (n : ℝ) + 1 - i := by linarith
  rw [mul_pow, mul_pow, Real.sq_sqrt hni, Real.sq_sqrt hn1i.le]
  have hden : 4 * (n : ℝ) - 4 * i + 4 ≠ 0 := by linarith
  field_simp [hn1i.ne', hden]; ring

/-- Conditional expectation criterion for Example 6.1 (Eq. 637):
the normal convolution expectation equals $1/2$ if and only if
$\sum_{j=2}^i \frac{1}{2^{i+2-j}} A_j = 0$. -/
theorem smoothed_condExp_eq_half_iff (A : ℕ → ℝ) {n i : ℕ} (hi : i < n) :
    (∫ z, stdNormalCdf z
        ∂(ProbabilityTheory.gaussianReal
          ((∑ j ∈ Finset.Icc 2 i, (1 / (2 : ℝ) ^ (i + 2 - j)) * A j) / Real.sqrt (n + 1 - i))
          ⟨(4 * (n : ℝ) - 4 * i + 1) / (4 * (n : ℝ) - 4 * i + 4), by
            have : (i : ℝ) ≤ n := Nat.cast_le.mpr hi.le
            exact div_nonneg (by linarith) (by linarith)⟩) = 1 / 2) ↔
      (∑ j ∈ Finset.Icc 2 i, (1 / (2 : ℝ) ^ (i + 2 - j)) * A j) = 0 := by
  set v : ℝ≥0 := ⟨(4 * (n : ℝ) - 4 * i + 1) / (4 * (n : ℝ) - 4 * i + 4), by
    have : (i : ℝ) ≤ n := Nat.cast_le.mpr hi.le
    exact div_nonneg (by linarith) (by linarith)⟩
  rw [integral_stdNormalCdf_gaussianReal, stdNormalCdf_eq_half_iff,
    show (v : ℝ) = (4 * (n : ℝ) - 4 * i + 1) / (4 * (n : ℝ) - 4 * i + 4) from rfl]
  have hn1i : (0 : ℝ) < (n : ℝ) + 1 - i := by
    have : (i : ℝ) ≤ n := Nat.cast_le.mpr hi.le; linarith
  have hsqrt1 : 0 < Real.sqrt (n + 1 - i) := Real.sqrt_pos.mpr hn1i
  have hsqrt2 : 0 < Real.sqrt (1 + (4 * (n : ℝ) - 4 * i + 1) / (4 * (n : ℝ) - 4 * i + 4)) := by
    refine Real.sqrt_pos.mpr ?_
    have : (i : ℝ) ≤ n := Nat.cast_le.mpr hi.le
    have : 0 ≤ (4 * (n : ℝ) - 4 * i + 1) / (4 * (n : ℝ) - 4 * i + 4) :=
      div_nonneg (by linarith) (by linarith)
    linarith
  rw [div_eq_zero_iff, div_eq_zero_iff]
  simp [hsqrt1.ne', hsqrt2.ne']

/-- Expected revision formula for Example 6.2 (Eq. 675):
for $i < n$ and $t \in (0, 1)$, integrating $\Phi(z)$ against
$N\!\left(\frac{2\sqrt{n+1-i}\,\Phi^{-1}(t)}{2\sqrt{n-i}}, \frac{1}{4(n-i)}\right)$ yields
$\Phi\!\left(\frac{2\sqrt{n+1-i}}{\sqrt{4n - 4i + 1}}\,\Phi^{-1}(t)\right)$. -/
theorem overdispersed_expected_revision_eq {n i : ℕ} (hi : i < n) (t : ℝ) :
    ∫ z, stdNormalCdf z
        ∂(ProbabilityTheory.gaussianReal
          ((2 * Real.sqrt (n + 1 - i) * stdNormalQuantile t) / (2 * Real.sqrt (n - i)))
          ⟨1 / (4 * ((n : ℝ) - i)), by
            have : (i : ℝ) < n := Nat.cast_lt.mpr hi; positivity⟩) =
      stdNormalCdf ((2 * Real.sqrt (n + 1 - i) / Real.sqrt (4 * (n : ℝ) - 4 * i + 1)) *
        stdNormalQuantile t) := by
  set v : ℝ≥0 := ⟨1 / (4 * ((n : ℝ) - i)), by
    have : (i : ℝ) < n := Nat.cast_lt.mpr hi; positivity⟩
  rw [integral_stdNormalCdf_gaussianReal, show (v : ℝ) = 1 / (4 * ((n : ℝ) - i)) from rfl]
  congr 1
  have hni : (0 : ℝ) < (n : ℝ) - i := by have : (i : ℝ) < n := Nat.cast_lt.mpr hi; linarith
  have h4ni : (0 : ℝ) < 4 * (n : ℝ) - 4 * i + 1 := by linarith
  have hsum :
      (1 : ℝ) + 1 / (4 * ((n : ℝ) - i)) = (4 * (n : ℝ) - 4 * i + 1) / (4 * ((n : ℝ) - i)) := by
    field_simp [hni.ne']
  rw [hsum, Real.sqrt_div h4ni.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]]
  field_simp [hni.ne', (Real.sqrt_pos.mpr hni).ne', (Real.sqrt_pos.mpr h4ni).ne']

/-- Non-identity of expected revision in Example 6.2 (Eq. 677):
for $i < n$ and $t \in (0, 1) \setminus \{1/2\}$,
$$\Phi\!\left(\frac{2\sqrt{n+1-i}}{\sqrt{4n - 4i + 1}}\,\Phi^{-1}(t)\right) \neq t.$$ -/
theorem overdispersed_expected_revision_ne_self {n i : ℕ} (hi : i < n)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (ht_half : t ≠ 1 / 2) :
    stdNormalCdf ((2 * Real.sqrt (n + 1 - i) / Real.sqrt (4 * (n : ℝ) - 4 * i + 1)) *
      stdNormalQuantile t) ≠ t := by
  intro heq
  nth_rw 2 [← stdNormalCdf_stdNormalQuantile ht] at heq
  have harg := stdNormalCdf_injective heq
  have hq_ne : stdNormalQuantile t ≠ 0 := by rwa [ne_eq, stdNormalQuantile_eq_zero_iff ht]
  have hni : (0 : ℝ) < (n : ℝ) - i := by have : (i : ℝ) < n := Nat.cast_lt.mpr hi; linarith
  have h4ni : (0 : ℝ) < 4 * (n : ℝ) - 4 * i + 1 := by linarith
  have hratio : 2 * Real.sqrt (n + 1 - i) / Real.sqrt (4 * (n : ℝ) - 4 * i + 1) ≠ 1 := by
    intro h1
    rw [div_eq_one_iff_eq (Real.sqrt_pos.mpr h4ni).ne'] at h1
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) h1
    rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt h4ni.le] at hsq
    linarith
  have hfac :
      (2 * Real.sqrt (n + 1 - i) / Real.sqrt (4 * (n : ℝ) - 4 * i + 1) - 1) *
        stdNormalQuantile t = 0 := by
    linarith
  rcases mul_eq_zero.mp hfac with h0 | h0
  · exact hratio (sub_eq_zero.mp h0)
  · exact hq_ne h0

/-! ## Section 3: Cubic Bijection and Piecewise Polynomial Integrals (Example 6.3) -/

/-- The cubic polynomial $p(t) = \frac{5}{3} t - t^2 + \frac{1}{3} t^3$ on $\mathbb{R}$
used in Example 6.3 (line 693). -/
noncomputable def ex3Cubic (t : ℝ) : ℝ :=
  (5 / 3 : ℝ) * t - t ^ 2 + (1 / 3 : ℝ) * t ^ 3

/-- Application lemma for `ex3Cubic`. -/
@[simp]
theorem ex3Cubic_apply (t : ℝ) :
    ex3Cubic t = (5 / 3 : ℝ) * t - t ^ 2 + (1 / 3 : ℝ) * t ^ 3 := by rw [ex3Cubic]

/-- Derivative of `ex3Cubic`: $p'(t) = (t - 1)^2 + \frac{2}{3} > 0$. -/
theorem hasDerivAt_ex3Cubic (t : ℝ) : HasDerivAt ex3Cubic ((t - 1) ^ 2 + 2 / 3) t := by
  have hd :
      HasDerivAt (fun s : ℝ ↦ (5 / 3 : ℝ) * s - s ^ 2 + (1 / 3 : ℝ) * s ^ 3)
        ((5 / 3 : ℝ) * 1 - 2 * t ^ 1 + (1 / 3 : ℝ) * (3 * t ^ 2)) t :=
    (((hasDerivAt_id t).const_mul (5 / 3 : ℝ)).sub (hasDerivAt_pow 2 t)).add
      ((hasDerivAt_pow 3 t).const_mul (1 / 3 : ℝ))
  have heq :
      (fun s : ℝ ↦ (5 / 3 : ℝ) * s - s ^ 2 + (1 / 3 : ℝ) * s ^ 3) = ex3Cubic :=
    (funext ex3Cubic_apply).symm
  rw [heq] at hd
  convert hd using 1; ring

/-- Strict monotonicity of `ex3Cubic` on all of $\mathbb{R}$. -/
theorem strictMono_ex3Cubic : StrictMono ex3Cubic := by
  refine strictMono_of_deriv_pos (fun t ↦ ?_)
  rw [(hasDerivAt_ex3Cubic t).deriv]; positivity

/-- Continuity of `ex3Cubic`. -/
theorem continuous_ex3Cubic : Continuous ex3Cubic := by
  rw [show ex3Cubic = fun t : ℝ ↦ (5 / 3 : ℝ) * t - t ^ 2 + (1 / 3 : ℝ) * t ^ 3 from
    funext ex3Cubic_apply]
  exact ((continuous_const.mul continuous_id).sub (continuous_id.pow 2)).add
    (continuous_const.mul (continuous_id.pow 3))

/-- Boundary value $p(0) = 0$. -/
theorem ex3Cubic_zero : ex3Cubic 0 = 0 := by simp only [ex3Cubic_apply]; norm_num

/-- Boundary value $p(1) = 1$. -/
theorem ex3Cubic_one : ex3Cubic 1 = 1 := by simp only [ex3Cubic_apply]; norm_num

/-- `ex3Cubic` maps $[0, 1]$ into $[0, 1]$. -/
theorem ex3Cubic_mapsTo_Icc : Set.MapsTo ex3Cubic (Set.Icc (0 : ℝ) 1) (Set.Icc 0 1) :=
  fun _ ht ↦ ⟨ex3Cubic_zero ▸ strictMono_ex3Cubic.monotone ht.1,
    ex3Cubic_one ▸ strictMono_ex3Cubic.monotone ht.2⟩

/-- `ex3Cubic` maps $[0, 1]$ surjectively onto $[0, 1]$. -/
theorem ex3Cubic_surjOn_Icc : Set.SurjOn ex3Cubic (Set.Icc (0 : ℝ) 1) (Set.Icc 0 1) := by
  intro y hy
  exact intermediate_value_Icc zero_le_one continuous_ex3Cubic.continuousOn
    (by simpa only [ex3Cubic_zero, ex3Cubic_one] using hy)

/-- The inverse function $G = p^{-1}$ of `ex3Cubic` on $[0, 1]$ (line 693). -/
noncomputable def ex3Inv : ℝ → ℝ := Function.invFun ex3Cubic

/-- Application lemma for `ex3Inv`. -/
@[simp]
theorem ex3Inv_apply (y : ℝ) : ex3Inv y = Function.invFun ex3Cubic y := by rw [ex3Inv]

/-- Left inverse property $G(p(t)) = t$ for all $t \in \mathbb{R}$. -/
theorem ex3Inv_ex3Cubic (t : ℝ) : ex3Inv (ex3Cubic t) = t :=
  Function.leftInverse_invFun strictMono_ex3Cubic.injective t

/-- Right inverse property $p(G(y)) = y$ for $y \in [0, 1]$. -/
theorem ex3Cubic_ex3Inv {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) : ex3Cubic (ex3Inv y) = y := by
  obtain ⟨x, _, hx⟩ := ex3Cubic_surjOn_Icc hy
  exact Function.invFun_eq ⟨x, hx⟩

/-- Boundary value $G(0) = 0$. -/
theorem ex3Inv_zero : ex3Inv 0 = 0 := by conv_lhs => rw [← ex3Cubic_zero]; exact ex3Inv_ex3Cubic 0

/-- Boundary value $G(1) = 1$. -/
theorem ex3Inv_one : ex3Inv 1 = 1 := by conv_lhs => rw [← ex3Cubic_one]; exact ex3Inv_ex3Cubic 1

/-- `ex3Inv` maps $[0, 1]$ into $[0, 1]$. -/
theorem ex3Inv_mem_Icc {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) : ex3Inv y ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · by_contra hlt
    have hmono := strictMono_ex3Cubic (lt_of_not_ge hlt)
    rw [ex3Cubic_ex3Inv hy, ex3Cubic_zero] at hmono; linarith [hy.1]
  · by_contra hgt
    have hmono := strictMono_ex3Cubic (lt_of_not_ge hgt)
    rw [ex3Cubic_ex3Inv hy, ex3Cubic_one] at hmono; linarith [hy.2]

/-- Strict monotonicity of `ex3Inv` on $[0, 1]$. -/
theorem strictMonoOn_ex3Inv : StrictMonoOn ex3Inv (Set.Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  by_contra hle
  have hmono := strictMono_ex3Cubic.monotone (le_of_not_gt hle)
  rw [ex3Cubic_ex3Inv hx, ex3Cubic_ex3Inv hy] at hmono; exact hxy.not_ge hmono

/-- Continuity of `ex3Inv` on $[0, 1]$. -/
theorem continuousOn_ex3Inv : ContinuousOn ex3Inv (Set.Icc (0 : ℝ) 1) := by
  have : CompactSpace (Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  let e : Set.Icc (0 : ℝ) 1 ≃ Set.Icc (0 : ℝ) 1 :=
    { toFun := fun x ↦ ⟨ex3Cubic x.1, ex3Cubic_mapsTo_Icc x.2⟩
      invFun := fun y ↦ ⟨ex3Inv y.1, ex3Inv_mem_Icc y.2⟩
      left_inv := fun x ↦ Subtype.ext (ex3Inv_ex3Cubic x.1)
      right_inv := fun y ↦ Subtype.ext (ex3Cubic_ex3Inv y.2) }
  have he_cont : Continuous e := (continuous_ex3Cubic.comp continuous_subtype_val).subtype_mk _
  let hhomeo : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1 :=
    e.toHomeomorphOfContinuousClosed he_cont he_cont.isClosedMap
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtype_val.comp hhomeo.symm.continuous

/-- Conditional CDF $\mathbb{P}(F_2(F_3^{-1}(U_3)) \le t \mid B, X)$ in the branch
$B = 1$ and $X = x \in (0, 1)$ (Eq. 715–720). -/
noncomputable def ex3CondCdf23Branch1 (x t : ℝ) : ℝ :=
  if t < 0 then 0 else if t < x then (2 * x / 3) * t else if t < 1 then t else 1

/-- Application lemma for `ex3CondCdf23Branch1`. -/
@[simp]
theorem ex3CondCdf23Branch1_apply (x t : ℝ) :
    ex3CondCdf23Branch1 x t =
      if t < 0 then 0 else if t < x then (2 * x / 3) * t else if t < 1 then t else 1 := by
  rw [ex3CondCdf23Branch1]

/-- Conditional CDF $\mathbb{P}(F_2(F_3^{-1}(U_3)) \le t \mid B, X)$ in the complementary branch
(Eq. 725–730). -/
noncomputable def ex3CondCdf23Branch0 (t : ℝ) : ℝ :=
  if t < 0 then 0 else if t < 1 then ex3Cubic t else 1

/-- Application lemma for `ex3CondCdf23Branch0`. -/
@[simp]
theorem ex3CondCdf23Branch0_apply (t : ℝ) :
    ex3CondCdf23Branch0 t = if t < 0 then 0 else if t < 1 then ex3Cubic t else 1 := by
  rw [ex3CondCdf23Branch0]

private lemma integral_Ioo_unit_split {f g G : ℝ → ℝ} {t c : ℝ}
    (h0t : 0 ≤ t) (ht1 : t ≤ 1)
    (hc : Set.EqOn f (fun _ ↦ c) (Set.uIoc 0 t))
    (hg : Set.EqOn f g (Set.uIoc t 1))
    (hg_cont : Continuous g)
    (hG : ∀ x ∈ Set.uIcc t 1, HasDerivAt G (g x) x) :
    ∫ x in Set.Ioo (0 : ℝ) 1, f x = c * t + (G 1 - G t) := by
  have h1 : ∫ x in (0 : ℝ)..t, f x = c * t := by
    rw [intervalIntegral.integral_of_le h0t,
      setIntegral_congr_fun measurableSet_Ioc ((Set.uIoc_of_le h0t) ▸ hc),
      ← intervalIntegral.integral_of_le h0t, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have h2 : ∫ x in t..1, f x = G 1 - G t := by
    rw [intervalIntegral.integral_of_le ht1,
      setIntegral_congr_fun measurableSet_Ioc ((Set.uIoc_of_le ht1) ▸ hg),
      ← intervalIntegral.integral_of_le ht1,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hg_cont.intervalIntegrable t 1)]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals
      (IntervalIntegrable.congr hc.symm (continuous_const.intervalIntegrable 0 t))
      (IntervalIntegrable.congr hg.symm (hg_cont.intervalIntegrable t 1)), h1, h2]

/-- Exact marginal expectation of $\mathbb{P}(F_2(F_3^{-1}(U_3)) \le t \mid B, X)$ over
$B \sim \mathrm{Bernoulli}(1/2)$ and $X \sim \mathcal{U}(0, 1)$ (Eq. 733–740). -/
theorem ex3CondCdf23_integral_eq (t : ℝ) :
    (1 / 2 : ℝ) * (∫ x in Set.Ioo (0 : ℝ) 1, ex3CondCdf23Branch1 x t) +
        (1 / 2 : ℝ) * ex3CondCdf23Branch0 t =
      if t < 0 then 0 else if t < 1 then t else 1 := by
  by_cases ht0 : t < 0
  · simp [ht0]
  push Not at ht0
  by_cases ht1 : t < 1
  · simp only [ht0, ht1, not_lt_of_ge, ↓reduceIte, ex3CondCdf23Branch0_apply]
    have htot := integral_Ioo_unit_split (f := fun x ↦ ex3CondCdf23Branch1 x t)
      (g := fun x ↦ (2 * x / 3) * t) (G := fun s ↦ (t / 3) * s ^ 2) (c := t) ht0 ht1.le
      (fun x hx ↦ by
        rw [Set.uIoc_of_le ht0] at hx
        simp only [ex3CondCdf23Branch1_apply, not_lt_of_ge ht0, not_lt_of_ge hx.2, ht1, ↓reduceIte])
      (fun x hx ↦ by
        rw [Set.uIoc_of_le ht1.le] at hx
        simp only [ex3CondCdf23Branch1_apply, not_lt_of_ge ht0, hx.1, ↓reduceIte])
      (((continuous_const.mul continuous_id).div_const 3).mul continuous_const)
      (fun x _ ↦ by convert (hasDerivAt_pow 2 x).const_mul (t / 3) using 1; ring)
    rw [htot, ex3Cubic_apply]
    ring
  · simp only [ht0, ht1, not_lt_of_ge, ↓reduceIte, ex3CondCdf23Branch0_apply]
    have hcongr : Set.EqOn (fun x ↦ ex3CondCdf23Branch1 x t) (fun _ ↦ (1 : ℝ)) (Set.Ioo 0 1) := by
      intro x hx
      have htx : ¬ t < x := not_lt_of_ge (hx.2.le.trans (le_of_not_gt ht1))
      simp only [ex3CondCdf23Branch1_apply, not_lt_of_ge ht0, htx, ht1, ↓reduceIte]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_const]
    simp; norm_num

/-- Conditional CDF $\mathbb{P}(F_1(F_3^{-1}(U_3)) \le t \mid A, B, X)$ in the branch
$A = 0, B = 1, X = x \in (0, 1)$ (Eq. 817–823). -/
noncomputable def ex3CondCdf13Branch01 (x t : ℝ) : ℝ :=
  if t < 0 then 0 else if t < 2 * x / 3 then x * t
  else if t < x then 3 * t - 2 * x * t - 2 * x + 2 * x ^ 2 else if t < 1 then t else 1

/-- Application lemma for `ex3CondCdf13Branch01`. -/
@[simp]
theorem ex3CondCdf13Branch01_apply (x t : ℝ) :
    ex3CondCdf13Branch01 x t =
      if t < 0 then 0 else if t < 2 * x / 3 then x * t
      else if t < x then 3 * t - 2 * x * t - 2 * x + 2 * x ^ 2 else if t < 1 then t else 1 := by
  rw [ex3CondCdf13Branch01]

/-- Conditional CDF $\mathbb{P}(F_1(F_3^{-1}(U_3)) \le t \mid A, B, X)$ in the branch
$A = 1, B = 1, X = x \in (0, 1)$ (Eq. 827–833). -/
noncomputable def ex3CondCdf13Branch11 (x t : ℝ) : ℝ :=
  if t < 0 then 0 else if t < 2 * x / 3 then (x / 3) * t
  else if t < x then (4 * x / 3) * t - (2 * x ^ 2 / 3) else if t < 1 then t else 1

/-- Application lemma for `ex3CondCdf13Branch11`. -/
@[simp]
theorem ex3CondCdf13Branch11_apply (x t : ℝ) :
    ex3CondCdf13Branch11 x t =
      if t < 0 then 0 else if t < 2 * x / 3 then (x / 3) * t
      else if t < x then (4 * x / 3) * t - (2 * x ^ 2 / 3) else if t < 1 then t else 1 := by
  rw [ex3CondCdf13Branch11]

/-- Exact marginal expectation of $\mathbb{P}(F_1(F_3^{-1}(U_3)) \le t \mid A, B, X)$ for
$t \in (2/3, 1)$ (Eq. 846–847). -/
theorem ex3CondCdf13_integral_eq {t : ℝ} (ht : t ∈ Set.Ioo (2 / 3 : ℝ) 1) :
    (1 / 4 : ℝ) * (∫ x in Set.Ioo (0 : ℝ) 1, ex3CondCdf13Branch01 x t) +
        (1 / 4 : ℝ) * (∫ x in Set.Ioo (0 : ℝ) 1, ex3CondCdf13Branch11 x t) +
        (1 / 2 : ℝ) * ex3CondCdf23Branch0 t =
      -5 / 36 + (3 / 2 : ℝ) * t - (1 / 2 : ℝ) * t ^ 2 + (5 / 36 : ℝ) * t ^ 3 := by
  have ht0 : ¬ t < 0 := by linarith [ht.1]
  have h0t : 0 ≤ t := by linarith [ht.1]
  have ht1 : t < 1 := ht.2
  let p : ℝ → ℝ := fun x ↦ 3 * t - 2 * x * t - 2 * x + 2 * x ^ 2
  have hb01 := integral_Ioo_unit_split (f := fun x ↦ ex3CondCdf13Branch01 x t) (g := p)
    (G := fun s ↦ 3 * t * s - (t + 1) * s ^ 2 + (2 / 3 : ℝ) * s ^ 3) (c := t) h0t ht1.le
    (fun x hx ↦ by
      rw [Set.uIoc_of_le h0t] at hx
      simp only [ex3CondCdf13Branch01_apply, ht0, show ¬ t < 2 * x / 3 by linarith [hx.2],
        not_lt_of_ge hx.2, ht1, ↓reduceIte])
    (fun x hx ↦ by
      rw [Set.uIoc_of_le ht1.le] at hx
      simp only [ex3CondCdf13Branch01_apply, ht0, show ¬ t < 2 * x / 3 by linarith [ht.1, hx.2],
        hx.1, ↓reduceIte, p])
    (((continuous_const.sub ((continuous_const.mul continuous_id).mul continuous_const)).sub
      (continuous_const.mul continuous_id)).add (continuous_const.mul (continuous_id.pow 2)))
    (fun x _ ↦ by
      dsimp only [p]
      convert ((((hasDerivAt_id' x).const_mul (3 * t)).sub
        ((hasDerivAt_pow 2 x).const_mul (t + 1))).add
        ((hasDerivAt_pow 3 x).const_mul (2 / 3 : ℝ))) using 1
      ring)
  let q : ℝ → ℝ := fun x ↦ (4 * x / 3) * t - (2 * x ^ 2 / 3)
  have hb11 := integral_Ioo_unit_split (f := fun x ↦ ex3CondCdf13Branch11 x t) (g := q)
    (G := fun s ↦ (2 / 3 : ℝ) * t * s ^ 2 - (2 / 9 : ℝ) * s ^ 3) (c := t) h0t ht1.le
    (fun x hx ↦ by
      rw [Set.uIoc_of_le h0t] at hx
      simp only [ex3CondCdf13Branch11_apply, ht0, show ¬ t < 2 * x / 3 by linarith [hx.2],
        not_lt_of_ge hx.2, ht1, ↓reduceIte])
    (fun x hx ↦ by
      rw [Set.uIoc_of_le ht1.le] at hx
      simp only [ex3CondCdf13Branch11_apply, ht0, show ¬ t < 2 * x / 3 by linarith [ht.1, hx.2],
        hx.1, ↓reduceIte, q])
    ((((continuous_const.mul continuous_id).div_const 3).mul continuous_const).sub
      ((continuous_const.mul (continuous_id.pow 2)).div_const 3))
    (fun x _ ↦ by
      dsimp only [q]
      convert ((hasDerivAt_pow 2 x).const_mul ((2 / 3 : ℝ) * t)).sub
        ((hasDerivAt_pow 3 x).const_mul (2 / 9 : ℝ)) using 1
      ring)
  rw [hb01, hb11]
  simp only [ex3CondCdf23Branch0_apply, ht0, ht1, ↓reduceIte, ex3Cubic_apply]
  ring

/-- Non-uniformity of the synthetic PIT between $F_1$ and $F_3$ in Example 6.3 (Eq. 848):
for $t \in (2/3, 1)$, $\mathbb{P}(F_1(F_3^{-1}(U_3)) \le t) \neq t$. -/
theorem ex3CondCdf13_integral_ne_self {t : ℝ} (ht : t ∈ Set.Ioo (2 / 3 : ℝ) 1) :
    (1 / 4 : ℝ) * (∫ x in Set.Ioo (0 : ℝ) 1, ex3CondCdf13Branch01 x t) +
        (1 / 4 : ℝ) * (∫ x in Set.Ioo (0 : ℝ) 1, ex3CondCdf13Branch11 x t) +
        (1 / 2 : ℝ) * ex3CondCdf23Branch0 t ≠
      t := by
  rw [ex3CondCdf13_integral_eq ht]
  intro heq
  have hpoly : (t - 1) * ((8 - 5 * t) * (1 - t) - 3) = 0 := by linarith
  have h1 : t - 1 ≠ 0 := by linarith [ht.2]
  have h2 : (8 - 5 * t) * (1 - t) - 3 ≠ 0 := by
    have ha : 0 < 8 - 5 * t := by linarith [ht.2]
    have ha' : 8 - 5 * t < 14 / 3 := by linarith [ht.1]
    have hb : 0 < 1 - t := by linarith [ht.2]
    have hb' : 1 - t < 1 / 3 := by linarith [ht.1]
    nlinarith
  exact mul_ne_zero h1 h2 hpoly

end Papers.arxiv_2606_31621
