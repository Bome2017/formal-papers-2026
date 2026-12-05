module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Milanian, Alex Dytso, Martina
   Cardone, "$\alpha$-Mutual Information for the Gaussian Noise Channel", arXiv:2604.10922 (v3),
   https://arxiv.org/abs/2604.10922. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Cauchy
public import Papers.arxiv_2604_10922.ContinuityOptimizer

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Semicontinuity.Basic
import Papers.arxiv_2604_10922.ZeroSNRContinuity
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# Shannon-Case ($\alpha = 1$) Optimizer Theory (`arXiv:2604.10922v3`)

Complementary Shannon-case ($\alpha = 1$) extension of Lemma 6 (`\label{eq:alpha_mul_optimization}`,
`ArXiv_Revision_v2.tex:580-607`) of Milanian, Dytso, and Cardone, *"$\alpha$-Mutual Information for
the Gaussian Noise Channel"* (`arXiv:2604.10922v3`), proved under standard Lean axioms. While
Lemma 6 in `arXiv:2604.10922v3` treats $\alpha \in (0, 1) \cup (1, \infty)$ (with uniform moment
bounds for $\alpha > 1$), this module establishes existence and uniqueness of the Shannon
mutual-information maximizer $P_0 \in S$ at $\alpha = 1$ under any $k$-th absolute moment control
($k > 0$) on a nonempty weakly compact convex set $S$ of Borel probability measures on
$\mathbb{R}$, together with automatic uniformization of pointwise finite $k$-th moments on weakly
compact convex sets. The complementary sharpness construction in
`OptimizerAlphaOneCounterexample.lean` shows why $\alpha = 1$ without moment control does not
attain the supremum even when $\sup_{P \in S} I_1(P; \mathrm{snr}) < \infty$.

## Main declarations

- `Papers.arxiv_2604_10922.awgnAlphaMI_one_add_klDiv_cauchyMeasure`,
  `Papers.arxiv_2604_10922.awgnKernel_cauchyKL_props`: KL-divergence decomposition helpers at
  $\alpha = 1$ with respect to the canonical standard Cauchy measure `cauchyMeasure 0 1`.
- `Papers.arxiv_2604_10922.existsUnique_maximizer_awgnAlphaMI_one_of_moment`: complementary
  Shannon-case ($\alpha = 1$) extension of Lemma 6 under a uniform $k$-th absolute moment bound
  ($k > 0$).
- `Papers.arxiv_2604_10922.existsUnique_maximizer_awgnAlphaMI_one_of_forall_moment_lt_top`: sharp
  pointwise-moment form at $\alpha = 1$ ($\forall P \in S,\, \mathbb{E}_P[|X|^k] < \infty$ implies
  uniform boundedness on weakly compact convex $S$, hence unique maximizer existence).

## Source correspondence

- Complementary $\alpha = 1$ extension of Lemma 6 `\label{eq:alpha_mul_optimization}`
  (`ArXiv_Revision_v2.tex:580-607`): `existsUnique_maximizer_awgnAlphaMI_one_of_moment`,
  `existsUnique_maximizer_awgnAlphaMI_one_of_forall_moment_lt_top`.

## Source notes

In `arXiv:2604.10922v3`, Lemma 6 (`\label{eq:alpha_mul_optimization}`,
`ArXiv_Revision_v2.tex:580-607`) restricts to $\alpha \in (0, 1) \cup (1, \infty)$ (with uniform
$k$-th moment bounds for $k > \alpha$ when $\alpha > 1$). At $\alpha = 1$, assuming only
$\sup_{P \in S} I_1(P; \mathrm{snr}) < \infty$ on a nonempty weakly compact convex set $S$ does
not ensure attainment of the supremum (`OptimizerAlphaOneCounterexample.lean`); imposing finiteness
of any $k$-th absolute moment ($k > 0$) on $S$ yields weak upper semicontinuity and unique
attainment (`existsUnique_maximizer_awgnAlphaMI_one_of_moment`,
`existsUnique_maximizer_awgnAlphaMI_one_of_forall_moment_lt_top`).
-/

public section

namespace Papers.arxiv_2604_10922

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators BoundedContinuousFunction ENNReal NNReal Topology

noncomputable section

/-! ### Cauchy Reference Measure and Shannon-Case ($\alpha = 1$) Optimizer Extension -/

/-- KL-divergence formula for two continuous densities where the reference density is strictly
positive everywhere. -/
theorem klDiv_withDensity_of_pos_pdf {f q : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_nn : ∀ y, 0 ≤ f y) (hq_cont : Continuous q) (hq_pos : ∀ y, 0 < q y)
    [IsFiniteMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (f y))]
    [IsFiniteMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (q y))] :
    klDiv (volume.withDensity fun y ↦ ENNReal.ofReal (f y))
        (volume.withDensity fun y ↦ ENNReal.ofReal (q y)) =
      ∫⁻ y, ENNReal.ofReal (q y * klFun (f y / q y)) ∂volume := by
  let qE : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (q y)
  let rE : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (f y / q y)
  have hq_meas : Measurable qE := ENNReal.measurable_ofReal.comp hq_cont.measurable
  have hr_cont : Continuous (fun y ↦ f y / q y) := hf_cont.div hq_cont fun y ↦ (hq_pos y).ne'
  have hr_meas : Measurable rE := ENNReal.measurable_ofReal.comp hr_cont.measurable
  let ν : Measure ℝ := volume.withDensity qE
  have hμ_eq : volume.withDensity (fun y ↦ ENNReal.ofReal (f y)) = ν.withDensity rE := by
    rw [show (fun y ↦ ENNReal.ofReal (f y)) = qE * rE by
        ext y; dsimp [qE, rE]
        rw [← ENNReal.ofReal_mul (hq_pos y).le, mul_div_cancel₀ _ (hq_pos y).ne'],
      MeasureTheory.withDensity_mul _ hq_meas hr_meas]
  have _ : IsFiniteMeasure (ν.withDensity rE) := hμ_eq ▸ inferInstance
  change klDiv (volume.withDensity fun y ↦ ENNReal.ofReal (f y)) ν = _
  rw [hμ_eq, klDiv_eq_lintegral_klFun_of_ac (withDensity_absolutelyContinuous ν rE)]
  have hcongr : ∫⁻ y, ENNReal.ofReal (klFun (ν.withDensity rE |>.rnDeriv ν y).toReal) ∂ν =
      ∫⁻ y, ENNReal.ofReal (klFun (f y / q y)) ∂ν :=
    lintegral_congr_ae ((Measure.rnDeriv_withDensity ν hr_meas).mono fun y hy ↦ by
      dsimp only; rw [hy]; dsimp only [rE]
      rw [ENNReal.toReal_ofReal (div_nonneg (hf_nn y) (hq_pos y).le)])
  rw [hcongr, lintegral_withDensity_eq_lintegral_mul volume hq_meas
      (g := fun y ↦ ENNReal.ofReal (klFun (f y / q y)))
      (ENNReal.measurable_ofReal.comp (continuous_klFun.comp hr_cont).measurable)]
  exact lintegral_congr fun y ↦ by dsimp [qE]; rw [← ENNReal.ofReal_mul (hq_pos y).le]

/-- Chain-rule decomposition $I_1(P; \mathrm{snr}) + D_{\mathrm{KL}}(P_{\mathsf{Y}} \,\|\,
\mathrm{Cauchy}) = \int D_{\mathrm{KL}}(\mathcal{N}(x, \mathrm{snr}^{-1}) \,\|\,
\mathrm{Cauchy})\,dP(x)$. -/
theorem awgnAlphaMI_one_add_klDiv_cauchyMeasure (P : Measure ℝ) [IsProbabilityMeasure P]
    (snr : ℝ) :
    awgnAlphaMI 1 P snr + klDiv ((awgnKernel snr) ∘ₘ P) (cauchyMeasure 0 1) =
      ∫⁻ x, klDiv (awgnKernel snr x) (cauchyMeasure 0 1) ∂P := by
  rw [awgnAlphaMI_def, ENNReal.ofReal_one, sibsonMutualInfo_one_eq_klDiv, add_comm,
    ← klDiv_compProd_prod_eq_add P (awgnKernel snr) (cauchyMeasure 0 1), ← Measure.compProd_const,
    TauCeti.klDiv_compProd_right]; rfl

/-- Joint continuity of `(x, y) ↦ gaussianPDFReal x (Real.toNNReal τ) y` for `τ > 0`. -/
theorem continuous_gaussianPDFReal_uncurry {τ : ℝ} (hτ : 0 < τ) :
    Continuous fun p : ℝ × ℝ ↦ gaussianPDFReal p.1 (Real.toNNReal τ) p.2 := by
  rw [show (fun p : ℝ × ℝ ↦ gaussianPDFReal p.1 (Real.toNNReal τ) p.2) =
      fun p ↦ (Real.sqrt (2 * Real.pi * τ))⁻¹ * Real.exp (-(p.2 - p.1) ^ 2 / (2 * τ)) from
    funext fun p ↦ gaussianPDFReal_toNNReal_of_pos hτ p.1 p.2]; fun_prop

/-- Uniform upper bound `gaussianPDFReal x (Real.toNNReal τ) y ≤ (Real.sqrt (2 * π * τ))⁻¹`. -/
theorem gaussianPDFReal_le_cap {τ : ℝ} (hτ : 0 < τ) (x y : ℝ) :
    gaussianPDFReal x (Real.toNNReal τ) y ≤ (Real.sqrt (2 * Real.pi * τ))⁻¹ := by
  rw [gaussianPDFReal_toNNReal_of_pos hτ x y]; exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity)))

/-- Second-moment integrability `z ↦ gaussianPDFReal 0 (Real.toNNReal τ) z * z^2` for `τ > 0`. -/
theorem integrable_gaussianPDFReal_mul_sq {τ : ℝ} (hτ : 0 < τ) :
    Integrable (fun z : ℝ ↦ gaussianPDFReal 0 (Real.toNNReal τ) z * z ^ 2) volume := by
  let C : ℝ := (Real.sqrt (2 * Real.pi * τ))⁻¹
  refine ((integrable_exp_neg_mul_sq (by positivity : 0 < (4 * τ)⁻¹)).const_mul
    (4 * τ * C)).mono' (((continuous_gaussianPDFReal_uncurry hτ).comp
      (continuous_const.prodMk continuous_id)).mul (continuous_pow 2)).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (sq_nonneg _)),
    gaussianPDFReal_toNNReal_of_pos hτ 0 z, sub_zero]
  let t : ℝ := z ^ 2 / (4 * τ)
  rw [show -z ^ 2 / (2 * τ) = -(2 * t) by dsimp [t]; field_simp [hτ.ne']; ring,
    show -(4 * τ)⁻¹ * z ^ 2 = -t by dsimp [t]; field_simp [hτ.ne'],
    show z ^ 2 = 4 * τ * t by dsimp [t]; field_simp [hτ.ne']]
  have ht := (by linarith : t ≤ t + 1).trans (Real.add_one_le_exp t)
  have hnn : 0 ≤ (4 * τ * C) * Real.exp (-(2 * t)) := by dsimp [C]; positivity
  calc C * Real.exp (-(2 * t)) * (4 * τ * t) ≤ (4 * τ * C) * Real.exp (-(2 * t)) * Real.exp t := by
        linarith [mul_le_mul_of_nonneg_left ht hnn]
    _ = (4 * τ * C) * Real.exp (-t) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma log_one_add_add_sq_le (x z : ℝ) :
    Real.log (1 + (z + x) ^ 2) ≤ Real.log 2 + Real.log (1 + x ^ 2) + z ^ 2 := by
  have h1 := Real.log_le_log (by positivity)
    (by nlinarith [sq_nonneg (z - x), mul_nonneg (sq_nonneg x) (sq_nonneg z)] :
      1 + (z + x) ^ 2 ≤ 2 * (1 + x ^ 2) * (1 + z ^ 2))
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    at h1
  linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + z ^ 2)]

/-- Existence of a continuous nonnegative logarithmic-growth potential representing
$D_{\mathrm{KL}}(\mathcal{N}(x, \mathrm{snr}^{-1}) \,\|\, \mathrm{Cauchy})$. -/
theorem awgnKernel_cauchyKL_props {snr : ℝ} (hsnr : 0 < snr) :
    ∃ (g : ℝ → ℝ) (K₁ : ℝ), 0 ≤ K₁ ∧ Continuous g ∧ (∀ x, 0 ≤ g x) ∧
      (∀ x, g x ≤ K₁ + Real.log (1 + x ^ 2)) ∧
      (∀ x, klDiv (awgnKernel snr x) (cauchyMeasure 0 1) = ENNReal.ofReal (g x)) := by
  have hτ : 0 < snr⁻¹ := inv_pos.mpr hsnr; let v : ℝ≥0 := Real.toNNReal snr⁻¹
  have hv : v ≠ 0 := (Real.toNNReal_pos.mpr hτ).ne'
  let C : ℝ := (Real.sqrt (2 * Real.pi * snr⁻¹))⁻¹; let φ₀ : ℝ → ℝ := gaussianPDFReal 0 v
  have hφ₀_c : Continuous φ₀ :=
    (continuous_gaussianPDFReal_uncurry hτ).comp (continuous_const.prodMk continuous_id)
  have hφ₀_i := integrable_gaussianPDFReal 0 v
  have hφ₀_z2 := integrable_gaussianPDFReal_mul_sq hτ
  have hc_cont : Continuous (cauchyPDFReal 0 1) :=
    (TauCeti.Probability.contDiff_cauchyPDFReal 0 1 (n := 0)).continuous
  have hc_pos : ∀ y, 0 < cauchyPDFReal 0 1 y := fun y ↦ cauchyPDF_pos 0 one_ne_zero y
  have hc_int : Integrable (cauchyPDFReal 0 1) volume := integrable_cauchyPDFReal 0
  let K₀ : ℝ := ∫ z, φ₀ z * (Real.log (C * Real.pi) - z ^ 2 / (2 * snr⁻¹))
  let g : ℝ → ℝ := fun x ↦ K₀ + ∫ z, φ₀ z * Real.log (1 + (z + x) ^ 2)
  have hlog_c : ∀ x : ℝ, Continuous (fun z ↦ Real.log (1 + (z + x) ^ 2)) := fun x ↦
    (by fun_prop : Continuous fun z ↦ 1 + (z + x) ^ 2).log fun _ ↦ by positivity
  have hlog_i : ∀ x : ℝ, Integrable (fun z ↦ φ₀ z * Real.log (1 + (z + x) ^ 2)) volume := fun x ↦
    ((hφ₀_i.mul_const (Real.log 2 + Real.log (1 + x ^ 2))).add hφ₀_z2).mono'
      (hφ₀_c.mul (hlog_c x)).aestronglyMeasurable (ae_of_all _ fun z ↦ by
        have hnn := gaussianPDFReal_nonneg 0 v z
        rw [Real.norm_of_nonneg (mul_nonneg hnn (Real.log_nonneg (by nlinarith)))]
        exact (mul_le_mul_of_nonneg_left (log_one_add_add_sq_le x z) hnn).trans_eq (mul_add _ _ _))
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]; intro x₀; refine tendsto_const_nhds.add ?_
    let B : ℝ := Real.log 2 + Real.log (1 + (|x₀| + 1) ^ 2)
    refine continuousAt_of_dominated (bound := fun z ↦ φ₀ z * B + φ₀ z * z ^ 2)
      (Eventually.of_forall fun x ↦ (hφ₀_c.mul (hlog_c x)).aestronglyMeasurable)
      ?_ ((hφ₀_i.mul_const B).add hφ₀_z2)
      (ae_of_all _ fun z ↦ (((by fun_prop : Continuous fun x ↦ 1 + (z + x) ^ 2).log
        fun _ ↦ by positivity).const_mul (φ₀ z)).continuousAt)
    filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
    refine ae_of_all _ fun z ↦ ?_
    have hx_abs : |x| ≤ |x₀| + 1 := by
      have hd : |x - x₀| < 1 := by simpa [Real.dist_eq] using hx
      linarith [abs_sub_abs_le_abs_sub x x₀]
    have hx2 : x ^ 2 ≤ (|x₀| + 1) ^ 2 := by rw [← sq_abs x]; gcongr
    have hlog_x := Real.log_le_log (by positivity) (by linarith : 1 + x ^ 2 ≤ 1 + (|x₀| + 1) ^ 2)
    have hφ_nn := gaussianPDFReal_nonneg 0 v z
    rw [Real.norm_of_nonneg (mul_nonneg hφ_nn (Real.log_nonneg (by nlinarith)))]
    exact (mul_le_mul_of_nonneg_left (by dsimp [B]; linarith [log_one_add_add_sq_le x z])
      hφ_nn).trans_eq (mul_add _ _ _)
  have hkl_eq : ∀ x : ℝ, klDiv (awgnKernel snr x) (cauchyMeasure 0 1) = ENNReal.ofReal (g x) ∧
      0 ≤ g x := fun x ↦ by
    let fx : ℝ → ℝ := gaussianPDFReal x v
    have hfx_c : Continuous fx :=
      (continuous_gaussianPDFReal_uncurry hτ).comp (continuous_const.prodMk continuous_id)
    have hker : awgnKernel snr x = volume.withDensity (fun y ↦ ENNReal.ofReal (fx y)) := by
      rw [awgnKernel_of_pos hsnr, gaussianReal_of_var_ne_zero x hv, gaussianPDF_def]
    have _ : IsProbabilityMeasure (volume.withDensity (fun y ↦ ENNReal.ofReal (fx y))) :=
      hker ▸ inferInstance
    let H : ℝ → ℝ := fun y ↦ cauchyPDFReal 0 1 y * klFun (fx y / cauchyPDFReal 0 1 y)
    have hH_nn : ∀ y, 0 ≤ H y := fun y ↦ mul_nonneg (hc_pos y).le
      (klFun_nonneg (div_nonneg (gaussianPDFReal_nonneg _ _ _) (hc_pos y).le))
    let mainT : ℝ → ℝ := fun y ↦ fx y *
      (Real.log (C * Real.pi) - (y - x) ^ 2 / (2 * snr⁻¹) + Real.log (1 + y ^ 2))
    have hH_eq : ∀ y, H y = (mainT y + cauchyPDFReal 0 1 y) - fx y := fun y ↦ by
      dsimp [H, mainT]; rw [klFun_apply]
      have h1 : 1 + y ^ 2 ≠ 0 := by positivity
      have hlog : Real.log (fx y / cauchyPDFReal 0 1 y) =
          Real.log (C * Real.pi) - (y - x) ^ 2 / (2 * snr⁻¹) + Real.log (1 + y ^ 2) := by
        rw [show fx y / cauchyPDFReal 0 1 y =
            (C * Real.pi) * Real.exp (-(y - x) ^ 2 / (2 * snr⁻¹)) * (1 + y ^ 2) by
              dsimp [fx, C]
              rw [gaussianPDFReal_toNNReal_of_pos hτ x y, cauchyPDFReal_def]
              simp only [NNReal.coe_one, sub_zero, one_pow, mul_one]
              rw [add_comm (y ^ 2) 1]
              field_simp [Real.pi_ne_zero, h1],
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity), Real.log_exp]; ring
      have hm := mul_div_cancel₀ (fx y) (hc_pos y).ne'
      calc cauchyPDFReal 0 1 y * (fx y / cauchyPDFReal 0 1 y *
              Real.log (fx y / cauchyPDFReal 0 1 y) + 1 - fx y / cauchyPDFReal 0 1 y)
          = (cauchyPDFReal 0 1 y * (fx y / cauchyPDFReal 0 1 y)) *
              Real.log (fx y / cauchyPDFReal 0 1 y) + cauchyPDFReal 0 1 y -
              cauchyPDFReal 0 1 y * (fx y / cauchyPDFReal 0 1 y) := by ring
        _ = (mainT y + cauchyPDFReal 0 1 y) - fx y := by rw [hm, hlog]
    have hshift : ∀ z, mainT (z + x) =
        φ₀ z * (Real.log (C * Real.pi) - z ^ 2 / (2 * snr⁻¹)) +
          φ₀ z * Real.log (1 + (z + x) ^ 2) := fun z ↦ by
      dsimp [mainT, fx, φ₀]; rw [gaussianPDFReal_toNNReal_of_pos hτ x (z + x),
        gaussianPDFReal_toNNReal_of_pos hτ 0 z, add_sub_cancel_right, sub_zero]; ring
    have hK₀_i : Integrable (fun z ↦ φ₀ z * (Real.log (C * Real.pi) - z ^ 2 / (2 * snr⁻¹)))
        volume := (show (fun z ↦ φ₀ z * (Real.log (C * Real.pi) - z ^ 2 / (2 * snr⁻¹))) =
        fun z ↦ φ₀ z * Real.log (C * Real.pi) - (2 * snr⁻¹)⁻¹ * (φ₀ z * z ^ 2) by ext z; ring) ▸
        ((hφ₀_i.mul_const _).sub (hφ₀_z2.const_mul _))
    have hmain_i : Integrable mainT volume := by
      have hc : Integrable (fun z ↦ mainT (z + x)) volume :=
        (funext hshift) ▸ (hK₀_i.add (hlog_i x))
      simpa using hc.comp_add_right (-x)
    have hH_i : Integrable H volume :=
      (funext hH_eq) ▸ ((hmain_i.add hc_int).sub (integrable_gaussianPDFReal x v))
    have hH_val : (∫ y, H y) = g x := by
      rw [integral_congr_ae (ae_of_all _ hH_eq)]
      change (∫ y, (mainT y + cauchyPDFReal 0 1 y) - fx y) = g x
      have hadd_i : Integrable (fun y ↦ mainT y + cauchyPDFReal 0 1 y) volume := hmain_i.add hc_int
      rw [integral_sub hadd_i (integrable_gaussianPDFReal x v),
        show (∫ y, mainT y + cauchyPDFReal 0 1 y) = (∫ y, mainT y) + ∫ y, cauchyPDFReal 0 1 y from
          integral_add hmain_i hc_int,
        integral_cauchyPDFReal_eq_one 0 one_ne_zero, integral_gaussianPDFReal_eq_one x hv,
        add_sub_cancel_right, ← integral_add_right_eq_self mainT x]
      simp_rw [hshift]; exact integral_add hK₀_i (hlog_i x)
    have hc_meas : cauchyMeasure 0 1 =
        volume.withDensity fun y ↦ ENNReal.ofReal (cauchyPDFReal 0 1 y) := by
      rw [cauchyMeasure_of_scale_ne_zero 0 one_ne_zero]; rfl
    have _ : IsFiniteMeasure
        (volume.withDensity (fun y ↦ ENNReal.ofReal (cauchyPDFReal 0 1 y))) :=
      hc_meas ▸ inferInstance
    exact ⟨by rw [hker, hc_meas, klDiv_withDensity_of_pos_pdf hfx_c
      (fun _ ↦ gaussianPDFReal_nonneg _ _ _) hc_cont hc_pos,
      ← ofReal_integral_eq_lintegral_ofReal hH_i (ae_of_all _ hH_nn), hH_val],
      hH_val ▸ integral_nonneg hH_nn⟩
  let K₁ : ℝ := |K₀| + Real.log 2 + ∫ z, φ₀ z * z ^ 2
  have hz2_nn : 0 ≤ ∫ z, φ₀ z * z ^ 2 :=
    integral_nonneg fun z ↦ mul_nonneg (gaussianPDFReal_nonneg _ _ _) (sq_nonneg _)
  refine ⟨g, K₁, by
      dsimp [K₁]
      positivity [abs_nonneg K₀, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)],
    hg_cont, fun x ↦ (hkl_eq x).2, fun x ↦ ?_, fun x ↦ (hkl_eq x).1⟩
  have hint_le : ∫ z, φ₀ z * Real.log (1 + (z + x) ^ 2) ≤
      (Real.log 2 + Real.log (1 + x ^ 2)) + ∫ z, φ₀ z * z ^ 2 :=
    (integral_mono (hlog_i x) ((hφ₀_i.mul_const _).add hφ₀_z2) fun z ↦
      (mul_le_mul_of_nonneg_left (log_one_add_add_sq_le x z)
        (gaussianPDFReal_nonneg _ _ _)).trans_eq (mul_add _ _ _)).trans_eq
      (by change ∫ z, (φ₀ z * (Real.log 2 + Real.log (1 + x ^ 2)) + φ₀ z * z ^ 2) = _
          rw [integral_add (hφ₀_i.mul_const _) hφ₀_z2, integral_mul_const,
            integral_gaussianPDFReal_eq_one 0 hv, one_mul])
  dsimp [g, K₁]; linarith [le_abs_self K₀]

private lemma klDiv_awgnComp_cauchy_eq (Q : Measure ℝ) [IsProbabilityMeasure Q] {snr : ℝ}
    (hsnr : 0 < snr) :
    klDiv ((awgnKernel snr) ∘ₘ Q) (cauchyMeasure 0 1) =
      ∫⁻ y, ENNReal.ofReal
        (cauchyPDFReal 0 1 y * klFun (awgnOutputPDF Q snr y / cauchyPDFReal 0 1 y)) ∂volume := by
  have hc_meas : cauchyMeasure 0 1 =
      volume.withDensity fun y ↦ ENNReal.ofReal (cauchyPDFReal 0 1 y) := by
    rw [cauchyMeasure_of_scale_ne_zero 0 one_ne_zero]; rfl
  have _ : IsFiniteMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (awgnOutputPDF Q snr y)) :=
    (awgnKernel_comp_eq_withDensity Q hsnr) ▸ inferInstance
  have _ : IsFiniteMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (cauchyPDFReal 0 1 y)) :=
    hc_meas ▸ inferInstance
  rw [awgnKernel_comp_eq_withDensity Q hsnr, hc_meas]
  exact klDiv_withDensity_of_pos_pdf (continuous_awgnOutputPDF_of_pos Q hsnr)
    (fun y ↦ (awgnOutputPDF_pos_of_pos Q hsnr y).le)
    (TauCeti.Probability.contDiff_cauchyPDFReal 0 1 (n := 0)).continuous
    (fun y ↦ cauchyPDF_pos 0 one_ne_zero y)

private lemma lsc_klDiv_awgnOutput_cauchy {snr : ℝ} (hsnr : 0 < snr) :
    LowerSemicontinuous (fun P : ProbabilityMeasure ℝ ↦
      klDiv ((awgnKernel snr) ∘ₘ (P : Measure ℝ)) (cauchyMeasure 0 1)) := by
  rw [lowerSemicontinuous_iff_le_liminf]; intro P; simp_rw [klDiv_awgnComp_cauchy_eq _ hsnr]
  have hc_cont : Continuous (cauchyPDFReal 0 1) :=
    (TauCeti.Probability.contDiff_cauchyPDFReal 0 1 (n := 0)).continuous
  have hc_pos : ∀ y, 0 < cauchyPDFReal 0 1 y := fun y ↦ cauchyPDF_pos 0 one_ne_zero y
  have hm : ∀ Q : ProbabilityMeasure ℝ, Measurable (fun y ↦ ENNReal.ofReal (cauchyPDFReal 0 1 y *
      klFun (awgnOutputPDF (Q : Measure ℝ) snr y / cauchyPDFReal 0 1 y))) := fun Q ↦
    ENNReal.measurable_ofReal.comp (hc_cont.mul (continuous_klFun.comp
      ((continuous_awgnOutputPDF_of_pos (Q : Measure ℝ) hsnr).div hc_cont
        fun y ↦ (hc_pos y).ne'))).measurable
  have hpt : ∀ y, Tendsto (fun Q : ProbabilityMeasure ℝ ↦ ENNReal.ofReal (cauchyPDFReal 0 1 y *
      klFun (awgnOutputPDF (Q : Measure ℝ) snr y / cauchyPDFReal 0 1 y))) (𝓝 P)
      (𝓝 (ENNReal.ofReal (cauchyPDFReal 0 1 y *
        klFun (awgnOutputPDF (P : Measure ℝ) snr y / cauchyPDFReal 0 1 y)))) := fun y ↦
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((continuous_klFun.continuousAt.tendsto.comp
        ((tendsto_awgnOutputPDF tendsto_id hsnr y).div_const (cauchyPDFReal 0 1 y))).const_mul _)
  simpa only [(hpt _).liminf_eq] using lintegral_liminf_le (u := 𝓝 P) hm (μ := volume)

/-- Complementary Shannon-case ($\alpha = 1$) extension of Lemma 6
(`\label{eq:alpha_mul_optimization}`, `ArXiv_Revision_v2.tex:580-607`): on any nonempty, weakly
compact, convex set $S$ of Borel probability measures on $\mathbb{R}$ with a uniform $k$-th
absolute moment bound ($k > 0$), there exists a unique input distribution $P_0 \in S$ maximizing
Shannon mutual information $I_1(\cdot; \mathrm{snr})$. -/
theorem existsUnique_maximizer_awgnAlphaMI_one_of_moment {snr k : ℝ} (hsnr : 0 < snr) (hk : 0 < k)
    {S : Set (ProbabilityMeasure ℝ)} (hne : S.Nonempty) (hcomp : IsCompact S)
    (hconv : ∀ P₁ ∈ S, ∀ P₂ ∈ S, ∀ (a b : ℝ≥0∞) (hab : a + b = 1),
      ProbabilityMeasure.convexComb hab P₁ P₂ ∈ S)
    (hmom : ∃ C : ℝ, ∀ P ∈ S, ∫⁻ x, ENNReal.ofReal (|x| ^ k) ∂(P : Measure ℝ) ≤
      ENNReal.ofReal C) :
    ∃! P₀, P₀ ∈ S ∧ ∀ P ∈ S, awgnAlphaMI 1 (P : Measure ℝ) snr ≤
      awgnAlphaMI 1 (P₀ : Measure ℝ) snr := by
  obtain ⟨C₀, hC₀⟩ := hmom; let C : ℝ := max C₀ 0; have hC : 0 ≤ C := le_max_right _ _
  have hmom' : ∀ P ∈ S, ∫⁻ x, ENNReal.ofReal (|x| ^ k) ∂(P : Measure ℝ) ≤ ENNReal.ofReal C :=
    fun P hP ↦ (hC₀ P hP).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  obtain ⟨g, K₁, hK₁, hg_cont, hg_nn, hg_le, hg_kl⟩ := awgnKernel_cauchyKL_props hsnr
  let δ : ℝ := min (k / 4) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have h2δ_le : 2 * δ ≤ k / 2 := by linarith [min_le_left (k / 4) (1 / 2)]
  have htail : ∀ {R x : ℝ}, 1 ≤ R → R < |x| →
      g x ≤ (K₁ + δ⁻¹ * (2 : ℝ) ^ δ) * R ^ (-(k / 2)) * |x| ^ k := fun {R x} hR1 hRx ↦ by
    have hx_pos : 0 < |x| := by linarith
    have hR_pos : 0 < R := by positivity
    have h1x2 : 1 + x ^ 2 ≤ 2 * |x| ^ (2 : ℝ) := by
      have : 1 ≤ x ^ 2 := by rw [← sq_abs]; nlinarith
      rw [Real.rpow_two, sq_abs]; linarith
    have hrpow_le : (1 + x ^ 2) ^ δ ≤ (2 : ℝ) ^ δ * |x| ^ (2 * δ) :=
      (Real.rpow_le_rpow (by positivity) h1x2 hδ_pos.le).trans_eq
        (by rw [Real.mul_rpow zero_le_two (by positivity), ← Real.rpow_mul hx_pos.le])
    have hRk_one : 1 ≤ R ^ (-(k / 2)) * |x| ^ k :=
      (by rw [← Real.rpow_add hR_pos, neg_add_cancel, Real.rpow_zero] :
          (1 : ℝ) = R ^ (-(k / 2)) * R ^ (k / 2)).trans_le
        (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)).trans
          (Real.rpow_le_rpow hR_pos.le hRx.le hk.le)) (by positivity))
    have hRk_2δ : |x| ^ (2 * δ) ≤ R ^ (-(k / 2)) * |x| ^ k := by
      have hle := (Real.rpow_le_rpow_of_exponent_le hR1 (by linarith : k / 2 ≤ k - 2 * δ)).trans
        (Real.rpow_le_rpow hR_pos.le hRx.le (by linarith))
      calc |x| ^ (2 * δ) = (R ^ (-(k / 2)) * R ^ (k / 2)) * |x| ^ (2 * δ) := by
            rw [← Real.rpow_add hR_pos, neg_add_cancel, Real.rpow_zero, one_mul]
        _ ≤ (R ^ (-(k / 2)) * |x| ^ (k - 2 * δ)) * |x| ^ (2 * δ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hle (by positivity)) (by positivity)
        _ = R ^ (-(k / 2)) * |x| ^ k := by rw [mul_assoc, ← Real.rpow_add hx_pos]; congr 2; ring
    have hlog_rpow : Real.log (1 + x ^ 2) ≤ δ⁻¹ * (1 + x ^ 2) ^ δ := by
      have hpos : 0 < 1 + x ^ 2 := by positivity
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos δ)
      rw [Real.log_rpow hpos] at h1
      calc Real.log (1 + x ^ 2) = δ⁻¹ * (δ * Real.log (1 + x ^ 2)) := by field_simp [hδ_pos.ne']
        _ ≤ δ⁻¹ * (1 + x ^ 2) ^ δ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h_mid : g x ≤ K₁ + δ⁻¹ * ((2 : ℝ) ^ δ * |x| ^ (2 * δ)) :=
      (hg_le x).trans (add_le_add_right (hlog_rpow.trans
        (mul_le_mul_of_nonneg_left hrpow_le (by positivity))) K₁)
    calc g x ≤ K₁ + δ⁻¹ * ((2 : ℝ) ^ δ * |x| ^ (2 * δ)) := h_mid
      _ ≤ K₁ * (R ^ (-(k / 2)) * |x| ^ k) +
            δ⁻¹ * ((2 : ℝ) ^ δ * (R ^ (-(k / 2)) * |x| ^ k)) :=
          add_le_add (le_mul_of_one_le_right hK₁ hRk_one)
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRk_2δ (by positivity))
              (by positivity))
      _ = (K₁ + δ⁻¹ * (2 : ℝ) ^ δ) * R ^ (-(k / 2)) * |x| ^ k := by ring
  have hxk_int : ∀ P ∈ S, Integrable (fun x : ℝ ↦ |x| ^ k) (P : Measure ℝ) := fun P hP ↦
    ⟨(continuous_abs.rpow_const fun _ ↦ Or.inr hk.le).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ by positivity)).mpr
        ((hmom' P hP).trans_lt ENNReal.ofReal_lt_top)⟩
  have hg_int : ∀ P ∈ S, Integrable g (P : Measure ℝ) := fun P hP ↦ by
    let B : ℝ := (K₁ + δ⁻¹ * (2 : ℝ) ^ δ) * (1 : ℝ) ^ (-(k / 2))
    refine ((integrable_const (K₁ + Real.log 2)).add ((hxk_int P hP).const_mul B)).mono'
      hg_cont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (hg_nn x)]; change g x ≤ (K₁ + Real.log 2) + B * |x| ^ k
    rcases le_or_gt |x| 1 with hx1 | hx1
    · have hx2 : x ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
      have hl := Real.log_le_log (by positivity) (by linarith : 1 + x ^ 2 ≤ 2)
      have hb_nn : 0 ≤ B * |x| ^ k := by dsimp [B]; positivity
      linarith [hg_le x]
    · have ht := htail le_rfl hx1
      have h0 : 0 ≤ K₁ + Real.log 2 := add_nonneg hK₁ (Real.log_nonneg (by norm_num))
      dsimp [B] at ht ⊢; linarith
  let G : ProbabilityMeasure ℝ → ℝ := fun P ↦ ∫ x, g x ∂(P : Measure ℝ)
  have hG_cont : ContinuousOn G S := fun P₀ hP₀ ↦ by
    rw [ContinuousWithinAt, Metric.tendsto_nhds]; intro ε hε
    let L : ℝ := (K₁ + δ⁻¹ * (2 : ℝ) ^ δ) * C + 1
    have htend : Tendsto (fun n : ℕ ↦ L * ((n : ℝ) + 1) ^ (-(k / 2))) atTop (𝓝 0) := by
      simpa [mul_zero] using ((tendsto_rpow_neg_atTop (by positivity : 0 < k / 2)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul L
    obtain ⟨n, hn⟩ := (htend.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / 3))).exists
    let R : ℝ := (n : ℝ) + 1
    have hR1 : 1 ≤ R := by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hR_small : (K₁ + δ⁻¹ * (2 : ℝ) ^ δ) * R ^ (-(k / 2)) * C < ε / 3 := by
      have hn' : L * R ^ (-(k / 2)) < ε / 3 :=
        (le_abs_self _).trans_lt (by simpa [R, Real.dist_eq] using hn)
      have hL : (K₁ + δ⁻¹ * (2 : ℝ) ^ δ) * C ≤ L := by dsimp [L]; linarith
      nlinarith [Real.rpow_nonneg (by linarith : 0 ≤ R) (-(k / 2))]
    let M_R : ℝ := K₁ + Real.log (1 + R ^ 2)
    have hMR_nn : 0 ≤ M_R := add_nonneg hK₁ (Real.log_nonneg (by nlinarith))
    let gR_bcf : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x ↦ min (g x) M_R) (hg_cont.min continuous_const) M_R fun x ↦ by
        rw [Real.norm_of_nonneg (le_min (hg_nn x) hMR_nn)]; exact min_le_right _ _
    have hgR_cont : Continuous (fun Q : ProbabilityMeasure ℝ ↦ ∫ x, gR_bcf x ∂(Q : Measure ℝ)) :=
      continuous_iff_continuousAt.mpr fun _ ↦
        (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp tendsto_id) gR_bcf
    have happrox : ∀ Q ∈ S, |G Q - ∫ x, gR_bcf x ∂(Q : Measure ℝ)| < ε / 3 := fun Q hQ ↦ by
      have hdiff_le : ∀ x, g x - gR_bcf x ≤
          (K₁ + δ⁻¹ * (2 : ℝ) ^ δ) * R ^ (-(k / 2)) * |x| ^ k := fun x ↦ by
        rcases le_or_gt |x| R with hxR | hxR
        · have hx2 : x ^ 2 ≤ R ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) hxR 2
          have hle_M : g x ≤ M_R := (hg_le x).trans
            (add_le_add_right (Real.log_le_log (by positivity) (by linarith)) K₁)
          rw [show gR_bcf x = g x from min_eq_left hle_M, sub_self]; positivity
        · exact (sub_le_self _ (le_min (hg_nn x) hMR_nn)).trans (htail hR1 hxR)
      have hm_le : ∫ x, |x| ^ k ∂(Q : Measure ℝ) ≤ C := by
        rw [← ENNReal.ofReal_le_ofReal_iff hC,
          ofReal_integral_eq_lintegral_ofReal (hxk_int Q hQ) (ae_of_all _ fun _ ↦ by positivity)]
        exact hmom' Q hQ
      rw [← integral_sub (hg_int Q hQ) (gR_bcf.integrable _),
        abs_of_nonneg (integral_nonneg fun x ↦ sub_nonneg.mpr (min_le_left _ _))]
      exact ((integral_mono ((hg_int Q hQ).sub (gR_bcf.integrable _))
        ((hxk_int Q hQ).const_mul _) hdiff_le).trans_eq (integral_const_mul _ _)).trans_lt
        ((mul_le_mul_of_nonneg_left hm_le
          (mul_nonneg (add_nonneg hK₁ (by positivity)) (Real.rpow_nonneg (by linarith) _))).trans_lt
          hR_small)
    filter_upwards [hgR_cont.continuousWithinAt
      (Metric.ball_mem_nhds (∫ x, gR_bcf x ∂(P₀ : Measure ℝ)) (by positivity : 0 < ε / 3)),
      self_mem_nhdsWithin] with Q hQ_ball hQ_S
    have h1 := abs_lt.mp (happrox Q hQ_S); have h2 := abs_lt.mp (happrox P₀ hP₀)
    have h3 := abs_lt.mp (by simpa [Real.dist_eq] using hQ_ball :
      |(∫ x, gR_bcf x ∂(Q : Measure ℝ)) - ∫ x, gR_bcf x ∂(P₀ : Measure ℝ)| < ε / 3)
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  let D_ENN : ProbabilityMeasure ℝ → ℝ≥0∞ := fun P ↦
    klDiv ((awgnKernel snr) ∘ₘ (P : Measure ℝ)) (cauchyMeasure 0 1)
  have hsum_eq : ∀ P ∈ S,
      awgnAlphaMI 1 (P : Measure ℝ) snr + D_ENN P = ENNReal.ofReal (G P) := fun P hP ↦ by
    rw [awgnAlphaMI_one_add_klDiv_cauchyMeasure (P : Measure ℝ) snr]; simp_rw [hg_kl]
    exact (ofReal_integral_eq_lintegral_ofReal (hg_int P hP) (ae_of_all _ hg_nn)).symm
  have hI_lt : ∀ P ∈ S, awgnAlphaMI 1 (P : Measure ℝ) snr < ∞ := fun P hP ↦
    (le_self_add.trans_eq (hsum_eq P hP)).trans_lt ENNReal.ofReal_lt_top
  have hD_lt : ∀ P ∈ S, D_ENN P < ∞ := fun P hP ↦
    (le_add_self.trans_eq (hsum_eq P hP)).trans_lt ENNReal.ofReal_lt_top
  have hI_real : ∀ P ∈ S, (awgnAlphaMI 1 (P : Measure ℝ) snr).toReal =
      G P - (D_ENN P).toReal := fun P hP ↦ by
    have htr := congrArg ENNReal.toReal (hsum_eq P hP)
    rw [ENNReal.toReal_add (hI_lt P hP).ne (hD_lt P hP).ne,
      ENNReal.toReal_ofReal (integral_nonneg hg_nn)] at htr
    linarith
  have husc : UpperSemicontinuousOn
      (fun P : ProbabilityMeasure ℝ ↦ (awgnAlphaMI 1 (P : Measure ℝ) snr).toReal) S := by
    intro P hP b hb; let ε : ℝ := (b - (awgnAlphaMI 1 (P : Measure ℝ) snr).toReal) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hD_ev : ∀ᶠ Q in 𝓝[S] P, (D_ENN P).toReal - ε < (D_ENN Q).toReal := by
      rcases lt_or_ge ((D_ENN P).toReal - ε) 0 with hneg | hnn_sub
      · filter_upwards [self_mem_nhdsWithin] with Q _; exact hneg.trans_le ENNReal.toReal_nonneg
      · have hlt_enn : ENNReal.ofReal ((D_ENN P).toReal - ε) < D_ENN P := by
          conv_rhs => rw [← ENNReal.ofReal_toReal (hD_lt P hP).ne]
          exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hnn_sub).mpr (by linarith)
        filter_upwards [nhdsWithin_le_nhds (((lsc_klDiv_awgnOutput_cauchy hsnr) P) _ hlt_enn),
          self_mem_nhdsWithin] with Q hQ_gt hQ_S
        have hQ_gt' : ENNReal.ofReal ((D_ENN P).toReal - ε) < D_ENN Q := hQ_gt
        conv_rhs at hQ_gt' => rw [← ENNReal.ofReal_toReal (hD_lt Q hQ_S).ne]
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hnn_sub).mp hQ_gt'
    filter_upwards [(hG_cont P hP).eventually (Iio_mem_nhds (by linarith : G P < G P + ε)),
      hD_ev, self_mem_nhdsWithin] with Q hGQ hDQ hQS
    rw [hI_real Q hQS]; have hIP := hI_real P hP; dsimp [ε] at hGQ hDQ; linarith
  obtain ⟨P₀, hP₀_mem, hP₀_max⟩ := husc.exists_isMaxOn hne hcomp
  have hmax_enn : ∀ P ∈ S, awgnAlphaMI 1 (P : Measure ℝ) snr ≤
      awgnAlphaMI 1 (P₀ : Measure ℝ) snr := fun P hP ↦ by
    rw [← ENNReal.ofReal_toReal (hI_lt P hP).ne, ← ENNReal.ofReal_toReal (hI_lt P₀ hP₀_mem).ne]
    exact ENNReal.ofReal_le_ofReal (hP₀_max hP)
  refine ⟨P₀, ⟨hP₀_mem, hmax_enn⟩, fun P₁ ⟨hP₁_mem, hP₁_max⟩ ↦ ?_⟩
  by_contra hne_P
  have hne_meas : (P₁ : Measure ℝ) ≠ (P₀ : Measure ℝ) := fun h ↦ hne_P (Subtype.ext h)
  have h2_eq : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (2⁻¹ : ℝ) := by
    rw [ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  let M : ProbabilityMeasure ℝ := ProbabilityMeasure.convexComb ENNReal.inv_two_add_inv_two P₁ P₀
  have hM_mem : M ∈ S := hconv P₁ hP₁_mem P₀ hP₀_mem _ _ ENNReal.inv_two_add_inv_two
  have hM_eq : (M : Measure ℝ) = ENNReal.ofReal (2⁻¹ : ℝ) • (P₁ : Measure ℝ) +
      ENNReal.ofReal (1 - (2⁻¹ : ℝ)) • (P₀ : Measure ℝ) := by
    rw [ProbabilityMeasure.toMeasure_convexComb, ← h2_eq,
      show (1 - (2⁻¹ : ℝ)) = 2⁻¹ by ring, ← h2_eq]
  have hG_lin : G M = (2⁻¹ : ℝ) * G P₁ + (2⁻¹ : ℝ) * G P₀ := by
    dsimp [G]
    rw [hM_eq, integral_add_measure ((hg_int P₁ hP₁_mem).smul_measure ENNReal.ofReal_ne_top)
      ((hg_int P₀ hP₀_mem).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by norm_num), smul_eq_mul, smul_eq_mul]; ring
  let klDens : ProbabilityMeasure ℝ → ℝ → ℝ := fun Q y ↦
    cauchyPDFReal 0 1 y * klFun (awgnOutputPDF (Q : Measure ℝ) snr y / cauchyPDFReal 0 1 y)
  have hc_cont : Continuous (cauchyPDFReal 0 1) :=
    (TauCeti.Probability.contDiff_cauchyPDFReal 0 1 (n := 0)).continuous
  have hc_pos : ∀ y, 0 < cauchyPDFReal 0 1 y := fun y ↦ cauchyPDF_pos 0 one_ne_zero y
  have hkl_nn : ∀ Q y, 0 ≤ klDens Q y := fun Q y ↦ mul_nonneg (hc_pos y).le (klFun_nonneg
    (div_nonneg (awgnOutputPDF_pos_of_pos (Q : Measure ℝ) hsnr y).le (hc_pos y).le))
  have hkl_cont : ∀ Q, Continuous (klDens Q) := fun Q ↦ hc_cont.mul
    (continuous_klFun.comp ((continuous_awgnOutputPDF_of_pos (Q : Measure ℝ) hsnr).div
      hc_cont fun y ↦ (hc_pos y).ne'))
  have hD_int : ∀ Q ∈ S, Integrable (klDens Q) volume := fun Q hQ ↦
    ⟨(hkl_cont Q).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ (hkl_nn Q))).mpr
      ((klDiv_awgnComp_cauchy_eq (Q : Measure ℝ) hsnr) ▸ hD_lt Q hQ)⟩
  have hD_val : ∀ Q ∈ S, (D_ENN Q).toReal = ∫ y, klDens Q y := fun Q hQ ↦ by
    have heq_D : D_ENN Q = ENNReal.ofReal (∫ y, klDens Q y) := by
      dsimp [D_ENN, klDens]; rw [klDiv_awgnComp_cauchy_eq (Q : Measure ℝ) hsnr,
        ← ofReal_integral_eq_lintegral_ofReal (hD_int Q hQ) (ae_of_all _ (hkl_nn Q))]
    rw [heq_D, ENNReal.toReal_ofReal (integral_nonneg (hkl_nn Q))]
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : ℝ, awgnOutputPDF (P₁ : Measure ℝ) snr y₀ ≠
      awgnOutputPDF (P₀ : Measure ℝ) snr y₀ := by
    by_contra hall; push Not at hall; exact hne_meas (awgnOutputPDF_injective hsnr (funext hall))
  have hD_strict : (D_ENN M).toReal < (2⁻¹ : ℝ) * (D_ENN P₁).toReal +
      (2⁻¹ : ℝ) * (D_ENN P₀).toReal := by
    let mixDens : ℝ → ℝ := fun y ↦ (2⁻¹ : ℝ) * klDens P₁ y + (2⁻¹ : ℝ) * klDens P₀ y
    let diff : ℝ → ℝ := fun y ↦ mixDens y - klDens M y
    have hM_pdf : ∀ y, awgnOutputPDF (M : Measure ℝ) snr y / cauchyPDFReal 0 1 y =
        (2⁻¹ : ℝ) * (awgnOutputPDF (P₁ : Measure ℝ) snr y / cauchyPDFReal 0 1 y) +
          (2⁻¹ : ℝ) * (awgnOutputPDF (P₀ : Measure ℝ) snr y / cauchyPDFReal 0 1 y) := fun y ↦ by
      rw [hM_eq, awgnOutputPDF_smul_add_smul (by norm_num) (by norm_num) hsnr y]; ring
    have hdiff_nn : ∀ y, 0 ≤ diff y := fun y ↦ by
      dsimp [diff, mixDens, klDens]; rw [hM_pdf y]
      have hcv := strictConvexOn_klFun.convexOn.2
        (div_nonneg (awgnOutputPDF_pos_of_pos (P₁ : Measure ℝ) hsnr y).le (hc_pos y).le)
        (div_nonneg (awgnOutputPDF_pos_of_pos (P₀ : Measure ℝ) hsnr y).le (hc_pos y).le)
        (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
      simp only [smul_eq_mul] at hcv; linarith [mul_le_mul_of_nonneg_left hcv (hc_pos y).le]
    have hdiff_y₀ : 0 < diff y₀ := by
      dsimp [diff, mixDens, klDens]; rw [hM_pdf y₀]
      have hne_div : awgnOutputPDF (P₁ : Measure ℝ) snr y₀ / cauchyPDFReal 0 1 y₀ ≠
          awgnOutputPDF (P₀ : Measure ℝ) snr y₀ / cauchyPDFReal 0 1 y₀ := fun h ↦
        hy₀ (by have := congrArg (· * cauchyPDFReal 0 1 y₀) h
                simpa [div_mul_cancel₀ _ (hc_pos y₀).ne'] using this)
      have hsc := strictConvexOn_klFun.2
        (div_nonneg (awgnOutputPDF_pos_of_pos (P₁ : Measure ℝ) hsnr y₀).le (hc_pos y₀).le)
        (div_nonneg (awgnOutputPDF_pos_of_pos (P₀ : Measure ℝ) hsnr y₀).le (hc_pos y₀).le)
        hne_div (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num)
      simp only [smul_eq_mul] at hsc; linarith [mul_lt_mul_of_pos_left hsc (hc_pos y₀)]
    have hmix_int : Integrable mixDens volume :=
      ((hD_int P₁ hP₁_mem).const_mul _).add ((hD_int P₀ hP₀_mem).const_mul _)
    have hpos_int : 0 < ∫ y, diff y := by
      refine (integral_pos_iff_support_of_nonneg hdiff_nn (hmix_int.sub (hD_int M hM_mem))).mpr ?_
      have hopen : IsOpen {y : ℝ | 0 < diff y} := isOpen_lt continuous_const
        (((continuous_const.mul (hkl_cont P₁)).add (continuous_const.mul (hkl_cont P₀))).sub
          (hkl_cont M))
      exact (hopen.measure_pos volume ⟨y₀, hdiff_y₀⟩).trans_le
        (measure_mono fun y (hy : 0 < diff y) ↦ hy.ne')
    have hint_eq : (∫ y, diff y) =
        ((2⁻¹ : ℝ) * (D_ENN P₁).toReal + (2⁻¹ : ℝ) * (D_ENN P₀).toReal) - (D_ENN M).toReal := by
      change (∫ y, mixDens y - klDens M y) = _
      rw [integral_sub hmix_int (hD_int M hM_mem), ← hD_val M hM_mem]
      congr 1; change (∫ y, (2⁻¹ : ℝ) * klDens P₁ y + (2⁻¹ : ℝ) * klDens P₀ y) = _
      rw [integral_add ((hD_int P₁ hP₁_mem).const_mul _) ((hD_int P₀ hP₀_mem).const_mul _),
        integral_const_mul, integral_const_mul, ← hD_val P₁ hP₁_mem, ← hD_val P₀ hP₀_mem]
    linarith
  have heq_I := le_antisymm (ENNReal.toReal_mono (hI_lt P₀ hP₀_mem).ne (hmax_enn P₁ hP₁_mem))
    (ENNReal.toReal_mono (hI_lt P₁ hP₁_mem).ne (hP₁_max P₀ hP₀_mem))
  have hM_le_I := ENNReal.toReal_mono (hI_lt P₀ hP₀_mem).ne (hmax_enn M hM_mem)
  linarith [hI_real M hM_mem, hI_real P₁ hP₁_mem, hI_real P₀ hP₀_mem]

private def dyadMix : ℕ → (ℕ → ProbabilityMeasure ℝ) → ProbabilityMeasure ℝ
  | 0, P => P 0
  | n + 1, P =>
    ProbabilityMeasure.convexComb ENNReal.inv_two_add_inv_two (P 0) (dyadMix n fun j ↦ P (j + 1))

private lemma dyadMix_mem {S : Set (ProbabilityMeasure ℝ)}
    (hconv : ∀ P₁ ∈ S, ∀ P₂ ∈ S, ∀ (a b : ℝ≥0∞) (hab : a + b = 1),
      ProbabilityMeasure.convexComb hab P₁ P₂ ∈ S) :
    ∀ (n : ℕ) {P : ℕ → ProbabilityMeasure ℝ}, (∀ j, P j ∈ S) → dyadMix n P ∈ S
  | 0, _, hP => hP 0
  | n + 1, P, hP =>
    hconv (P 0) (hP 0) _ (dyadMix_mem hconv n fun j ↦ hP (j + 1)) _ _ ENNReal.inv_two_add_inv_two

private lemma smul_le_dyadMix :
    ∀ (j n : ℕ) (P : ℕ → ProbabilityMeasure ℝ), j < n →
      ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (j + 1)) • (P j : Measure ℝ) ≤ (dyadMix n P : Measure ℝ)
  | 0, n + 1, P, _ => fun s ↦ by
    rw [dyadMix, ProbabilityMeasure.toMeasure_convexComb]
    simp only [add_apply, smul_apply, smul_eq_mul, zero_add, pow_one]
    rw [show ENNReal.ofReal (2 : ℝ)⁻¹ = 2⁻¹ by
      rw [ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]]; exact le_self_add
  | j + 1, n + 1, P, hjn => fun s ↦ by
    rw [dyadMix, ProbabilityMeasure.toMeasure_convexComb]
    simp only [add_apply, smul_apply, smul_eq_mul]
    refine le_trans ?_ le_add_self
    have ih := smul_le_dyadMix j n (fun m ↦ P (m + 1)) (Nat.lt_of_succ_lt_succ hjn) s
    simp only [smul_apply, smul_eq_mul] at ih
    rw [pow_succ', ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_inv_of_pos zero_lt_two,
      ENNReal.ofReal_ofNat, mul_assoc]
    exact mul_le_mul_of_nonneg_left ih zero_le

/-- Pointwise-moment version of the complementary Shannon-case ($\alpha = 1$) optimizer extension
of Lemma 6: on any nonempty, weakly compact, convex set $S$ of Borel probability measures on
$\mathbb{R}$, if every $P \in S$ has finite $k$-th absolute moment ($k > 0$), then the $k$-th
moments are automatically uniformly bounded on $S$ and there exists a unique input distribution
$P_0 \in S$ maximizing $I_1(\cdot; \mathrm{snr})$. -/
theorem existsUnique_maximizer_awgnAlphaMI_one_of_forall_moment_lt_top {snr k : ℝ}
    (hsnr : 0 < snr) (hk : 0 < k) {S : Set (ProbabilityMeasure ℝ)} (hne : S.Nonempty)
    (hcomp : IsCompact S)
    (hconv : ∀ P₁ ∈ S, ∀ P₂ ∈ S, ∀ (a b : ℝ≥0∞) (hab : a + b = 1),
      ProbabilityMeasure.convexComb hab P₁ P₂ ∈ S)
    (hmom : ∀ P ∈ S, ∫⁻ x, ENNReal.ofReal (|x| ^ k) ∂(P : Measure ℝ) < ∞) :
    ∃! P₀, P₀ ∈ S ∧ ∀ P ∈ S, awgnAlphaMI 1 (P : Measure ℝ) snr ≤
      awgnAlphaMI 1 (P₀ : Measure ℝ) snr := by
  refine existsUnique_maximizer_awgnAlphaMI_one_of_moment hsnr hk hne hcomp hconv ?_
  by_contra hnot; push Not at hnot
  have hex : ∀ j : ℕ, ∃ P : {Q : ProbabilityMeasure ℝ // Q ∈ S},
      ENNReal.ofReal ((4 : ℝ) ^ j) <
        ∫⁻ x, ENNReal.ofReal (|x| ^ k) ∂((P : ProbabilityMeasure ℝ) : Measure ℝ) := fun j ↦ by
    obtain ⟨P, hP, hgt⟩ := hnot ((4 : ℝ) ^ j); exact ⟨⟨P, hP⟩, hgt⟩
  let Pseq : ℕ → ProbabilityMeasure ℝ := fun j ↦ (Classical.choose (hex j)).1
  have hP_mem : ∀ j, Pseq j ∈ S := fun j ↦ (Classical.choose (hex j)).2
  have hP_gt : ∀ j, ENNReal.ofReal ((4 : ℝ) ^ j) <
      ∫⁻ x, ENNReal.ofReal (|x| ^ k) ∂(Pseq j : Measure ℝ) := fun j ↦ Classical.choose_spec (hex j)
  obtain ⟨Q, hQ_mem, φ, hφ_mono, hφ_tend⟩ := hcomp.isSeqCompact fun n ↦ dyadMix_mem hconv n hP_mem
  have hQ_lt : ∫⁻ x, ENNReal.ofReal (|x| ^ k) ∂(Q : Measure ℝ) < ∞ := hmom Q hQ_mem
  have hQ_int : Integrable (fun x : ℝ ↦ |x| ^ k) (Q : Measure ℝ) :=
    ⟨(continuous_abs.rpow_const fun _ ↦ Or.inr hk.le).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ by positivity)).mpr hQ_lt⟩
  have hbound_j : ∀ j : ℕ, (2 : ℝ)⁻¹ * (2 : ℝ) ^ j ≤
      (∫⁻ x, ENNReal.ofReal (|x| ^ k) ∂(Q : Measure ℝ)).toReal := fun j ↦ by
    have hM_step : ∀ M : ℕ, (2 : ℝ)⁻¹ ^ (j + 1) *
        (∫ x, min (|x| ^ k) (M : ℝ) ∂(Pseq j : Measure ℝ)) ≤
        (∫⁻ x, ENNReal.ofReal (|x| ^ k) ∂(Q : Measure ℝ)).toReal := fun M ↦ by
      let fM : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
        (fun x ↦ min (|x| ^ k) (M : ℝ))
        ((continuous_abs.rpow_const fun _ ↦ Or.inr hk.le).min continuous_const) (M : ℝ) fun x ↦ by
          rw [Real.norm_of_nonneg (le_min (by positivity) (Nat.cast_nonneg M))]
          exact min_le_right _ _
      have hev : ∀ᶠ m in atTop, (2 : ℝ)⁻¹ ^ (j + 1) * ∫ x, fM x ∂(Pseq j : Measure ℝ) ≤
          ∫ x, fM x ∂(dyadMix (φ m) Pseq : Measure ℝ) := by
        filter_upwards [Filter.Ici_mem_atTop (j + 1)] with m hm
        have hm_int := integral_mono_measure (smul_le_dyadMix j (φ m) Pseq
            (Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (le_trans hm (hφ_mono.id_le m))))
          (ae_of_all _ fun _ ↦ le_min (by positivity) (Nat.cast_nonneg M)) (fM.integrable _)
        rwa [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at hm_int
      refine (ge_of_tendsto ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hφ_tend) fM)
        hev).trans ?_
      rw [← ofReal_integral_eq_lintegral_ofReal hQ_int (ae_of_all _ fun _ ↦ by positivity),
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity)]
      exact integral_mono (fM.integrable _) hQ_int fun x ↦ min_le_left _ _
    have hPj_int : Integrable (fun x : ℝ ↦ |x| ^ k) (Pseq j : Measure ℝ) :=
      ⟨(continuous_abs.rpow_const fun _ ↦ Or.inr hk.le).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ by positivity)).mpr
          (hmom (Pseq j) (hP_mem j))⟩
    have htend_Pj : Tendsto (fun M : ℕ ↦ ∫ x, min (|x| ^ k) (M : ℝ) ∂(Pseq j : Measure ℝ)) atTop
        (𝓝 (∫ x, |x| ^ k ∂(Pseq j : Measure ℝ))) :=
      tendsto_integral_of_dominated_convergence (fun x ↦ |x| ^ k)
        (fun _ ↦ ((continuous_abs.rpow_const fun _ ↦ Or.inr hk.le).min
          continuous_const).aestronglyMeasurable) hPj_int
        (fun M ↦ ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (le_min (by positivity) (Nat.cast_nonneg M))]
          exact min_le_left _ _)
        (ae_of_all _ fun x ↦ by
          obtain ⟨M₀, hM₀⟩ := exists_nat_gt (|x| ^ k)
          exact tendsto_atTop_of_eventually_const (i₀ := M₀) fun M hM ↦
            min_eq_left (hM₀.le.trans (Nat.cast_le.mpr hM)))
    have h4j : (4 : ℝ) ^ j ≤ ∫ x, |x| ^ k ∂(Pseq j : Measure ℝ) := by
      have hlt := hP_gt j
      rw [← ofReal_integral_eq_lintegral_ofReal hPj_int (ae_of_all _ fun _ ↦ by positivity)] at hlt
      exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp hlt).le
    have hcalc : (2 : ℝ)⁻¹ * (2 : ℝ) ^ j = (2 : ℝ)⁻¹ ^ (j + 1) * (4 : ℝ) ^ j := by
      rw [pow_succ', mul_assoc, ← mul_pow]; norm_num
    exact (hcalc ▸ mul_le_mul_of_nonneg_left h4j (by positivity)).trans
      (le_of_tendsto (htend_Pj.const_mul _) (Eventually.of_forall hM_step))
  obtain ⟨j, hj⟩ := ((Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2⁻¹)
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).eventually_gt_atTop
    (∫⁻ x, ENNReal.ofReal (|x| ^ k) ∂(Q : Measure ℝ)).toReal).exists
  linarith [hbound_j j]

end

end Papers.arxiv_2604_10922
