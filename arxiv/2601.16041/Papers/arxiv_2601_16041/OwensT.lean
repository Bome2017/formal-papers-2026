module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Al-Ghattas, "Risk reversal for least
   squares estimators under nested convex constraints", arXiv:2601.16041,
   https://arxiv.org/abs/2601.16041. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.SpecialFunctions.OwensT
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.OwensT

/-!
# Appendix A: Background on Owen's T-Function and Gaussian Integrals

Formalization of Appendix A (`sec:auxresults`) of Omar Al-Ghattas, *Risk reversal for least squares
estimators under nested convex constraints* (`arXiv:2601.16041v2`), together with the Gaussian
second-moment and tail-integral corollaries used in the exact risk analyses.

## Main declarations

- `Papers.arxiv_2601_16041.owensT_eq_pdf_integral`: bridge between `Real.owensT` and the
  Gaussian-density representation `φ(h) ∫_0^a φ(h z) / (1 + z^2) dz`.
- `Papers.arxiv_2601_16041.tendsto_owensT_atTop_right` and
  `Papers.arxiv_2601_16041.tendsto_owensT_atTop_right_of_nonneg`: limit
  `T(h, a) → (1 / 2) Φ(-|h|)` as `a → +∞` (equals `(1 / 2) Φ(-h)` for `h ≥ 0`).
- `Papers.arxiv_2601_16041.not_tendsto_owensT_atTop_right_of_neg`: sharpness showing that the
  `h ≥ 0` restriction in `T(h, ∞) = (1 / 2) Φ(-h)` is sharp (fails for every `h < 0`).
- `Papers.arxiv_2601_16041.integral_sq_mul_gaussianPDFReal`: exact Gaussian second-moment
  interval integral `∫_a^b z^2 φ(z) dz = Φ(b) - Φ(a) - b φ(b) + a φ(a)`.
- `Papers.arxiv_2601_16041.integral_gaussianPDFReal_mul_cdf_mul`: Proposition `prop:OwensTProp`
  (ii), `∫_0^m φ(z) Φ(b z) dz = (1/2) Φ(m) - 1/4 - T(m, b) + arctan(b) / (2π)`.
- `Papers.arxiv_2601_16041.integral_mul_gaussianPDFReal_mul_gaussianPDFReal_affine`:
  Proposition `prop:OwensTProp` (iii) for `∫_0^m z φ(z) φ(a + b z) dz`.
- `Papers.arxiv_2601_16041.integral_gaussianPDFReal_mul_cdf_affine`: Proposition
  `prop:OwensTProp` (i) for `∫_0^m φ(z) Φ(a + b z) dz` (`a ≠ 0`, `m > 0`).
- `Papers.arxiv_2601_16041.tendsto_owensTProp_rhs_zero`: verification that the `a → 0` (`a ≠ 0`)
  limit of Proposition `prop:OwensTProp` (i) recovers Proposition `prop:OwensTProp` (ii).
- `Papers.arxiv_2601_16041.integral_Ioi_zero_gaussianPDFReal_mul_cdf_affine` and
  `Papers.arxiv_2601_16041.integral_Ioi_gaussianPDFReal_mul_cdf_affine`: upper-tail integrals
  `∫_{Ioi 0} φ(z) Φ(a + b z) dz` and `∫_{Ioi m} φ(z) Φ(a + b z) dz`.

## Source correspondence

- `risk-reversal-combined.tex` Appendix A (`sec:auxresults`):
  - Definition of `T(h, a)`: `owensT_eq_pdf_integral` (bridging to `Real.owensT`).
  - Basic identities `T(∞, a) = 0`, `T(h, 0) = 0`, `T(0, a) = arctan(a) / (2π)`,
    `T(h, -a) = -T(h, a)`: provided upstream by `Real.tendsto_owensT_atTop`,
    `Real.owensT_zero_right`, `Real.owensT_zero_left`, and `Real.owensT_neg_right`.
  - Infinite-argument identity `T(h, ∞) = (1 / 2) Φ(-h)` for `h ≥ 0`:
    `tendsto_owensT_atTop_right_of_nonneg` (plus general `tendsto_owensT_atTop_right` and
    sharpness `not_tendsto_owensT_atTop_right_of_neg`).
  - Proposition `\label{prop:OwensTProp}` (i)–(iii): `integral_gaussianPDFReal_mul_cdf_affine`,
    `integral_gaussianPDFReal_mul_cdf_mul`, `tendsto_owensTProp_rhs_zero`, and
    `integral_mul_gaussianPDFReal_mul_gaussianPDFReal_affine`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped Topology

namespace Papers.arxiv_2601_16041

/-! ### 1. Definition bridge, basic bounds, and infinite-argument limits -/

private theorem continuous_gaussianPDFReal_zero_one : Continuous (gaussianPDFReal 0 1) := by
  have h : gaussianPDFReal 0 1 = fun x ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) :=
    funext gaussianPDFReal_zero_one
  rw [h]
  fun_prop

private theorem continuous_cdf_gaussianReal_zero_one : Continuous (cdf (gaussianReal 0 1)) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt

/-- Bridge between `Real.owensT` and the Gaussian-density integral representation
`T(h, a) = φ(h) * ∫ z in 0..a, φ(h * z) / (1 + z^2)` from Appendix A. -/
theorem owensT_eq_pdf_integral (h a : ℝ) :
    Real.owensT h a =
      gaussianPDFReal 0 1 h *
        ∫ z in (0 : ℝ)..a, gaussianPDFReal 0 1 (h * z) / (1 + z ^ 2) := by
  rw [Real.owensT_def, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun z _ ↦ ?_
  rw [gaussianPDFReal_zero_one, gaussianPDFReal_zero_one]
  have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
    Real.mul_self_sqrt (by positivity)
  have hexp : Real.exp (-h ^ 2 * (1 + z ^ 2) / 2) =
      Real.exp (-(h ^ 2 / 2)) * Real.exp (-((h * z) ^ 2 / 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  have hinv : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ := by
    rw [← mul_inv, hsq]
  calc (2 * Real.pi)⁻¹ * (Real.exp (-(h ^ 2 / 2)) * Real.exp (-((h * z) ^ 2 / 2)) / (1 + z ^ 2))
      = ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
          (Real.exp (-(h ^ 2 / 2)) * Real.exp (-((h * z) ^ 2 / 2)) / (1 + z ^ 2)) := by
        rw [hinv]
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(h ^ 2 / 2)) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((h * z) ^ 2 / 2)) / (1 + z ^ 2)) := by
        ring

private theorem abs_owensT_sub_le (h u v : ℝ) :
    |Real.owensT h u - Real.owensT h v| ≤ |Real.arctan u - Real.arctan v| / (2 * Real.pi) := by
  let f : ℝ → ℝ := fun t ↦ Real.exp (-h ^ 2 * (1 + t ^ 2) / 2) / (1 + t ^ 2)
  have hf_cont : Continuous f :=
    Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ by positivity
  have hsub : Real.owensT h u - Real.owensT h v = (2 * Real.pi)⁻¹ * ∫ t in v..u, f t := by
    rw [Real.owensT_def, Real.owensT_def, ← mul_sub,
      intervalIntegral.integral_interval_sub_left (hf_cont.intervalIntegrable _ _)
        (hf_cont.intervalIntegrable _ _)]
  have hbound : ∀ t : ℝ, ‖f t‖ ≤ (1 + t ^ 2)⁻¹ := by
    intro t
    have hpos : 0 ≤ f t := by dsimp [f]; positivity
    rw [Real.norm_of_nonneg hpos]
    dsimp [f]
    rw [div_eq_mul_inv]
    refine mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.mpr ?_)
    have : 0 ≤ h ^ 2 * (1 + t ^ 2) := by positivity
    linarith
  have hg_int : IntervalIntegrable (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) volume v u :=
    (Continuous.inv₀ (by fun_prop) fun _ ↦ by positivity).intervalIntegrable _ _
  have hint := intervalIntegral.norm_integral_le_abs_of_norm_le (a := v) (b := u)
    (ae_of_all _ hbound) hg_int
  rw [integral_inv_one_add_sq, Real.norm_eq_abs] at hint
  rw [hsub, abs_mul, abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi)),
    inv_mul_eq_div]
  have hpi : 0 < 2 * Real.pi := by positivity
  exact div_le_div_of_nonneg_right hint hpi.le

private theorem tendsto_owensT_comp_atTop (g : ℝ → ℝ) :
    Tendsto (fun M : ℝ ↦ Real.owensT M (g M)) atTop (𝓝 0) := by
  have hsq : Tendsto (fun M : ℝ ↦ M ^ 2 / 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).atTop_div_const two_pos
  have hexp : Tendsto (fun M : ℝ ↦ Real.exp (-M ^ 2 / 2)) atTop (𝓝 0) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp hsq).congr fun M ↦ by simp [neg_div]
  have hbound : Tendsto (fun M : ℝ ↦ (1 / 4 : ℝ) * Real.exp (-M ^ 2 / 2)) atTop (𝓝 0) := by
    simpa using hexp.const_mul (1 / 4 : ℝ)
  refine squeeze_zero_norm (fun M ↦ ?_) hbound
  rw [Real.norm_eq_abs]
  refine (Real.abs_owensT_le M (g M)).trans ?_
  have harctan : |Real.arctan (g M)| ≤ Real.pi / 2 :=
    abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan (g M)).le, (Real.arctan_lt_pi_div_two (g M)).le⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  calc |Real.arctan (g M)| * Real.exp (-M ^ 2 / 2) / (2 * Real.pi)
      ≤ (Real.pi / 2) * Real.exp (-M ^ 2 / 2) / (2 * Real.pi) := by gcongr
    _ = (1 / 4 : ℝ) * Real.exp (-M ^ 2 / 2) := by field_simp; ring

/-- For `h ≥ 0`, Owen's T function satisfies `lim_{a → +∞} T(h, a) = (1 / 2) * Φ(-h)`. -/
theorem tendsto_owensT_atTop_right_of_nonneg {h : ℝ} (hh : 0 ≤ h) :
    Tendsto (Real.owensT h) atTop (𝓝 ((1 / 2) * cdf (gaussianReal 0 1) (-h))) := by
  let F : ℝ → ℝ → ℝ := fun α t ↦ 2 * gaussianPDFReal 0 1 t * cdf (gaussianReal 0 1) (α * t)
  let f : ℝ → ℝ := (Ioi (0 : ℝ)).indicator (fun t ↦ 2 * gaussianPDFReal 0 1 t)
  let bound : ℝ → ℝ := fun t ↦ 2 * gaussianPDFReal 0 1 t
  have hF_meas : ∀ᶠ α : ℝ in atTop, AEStronglyMeasurable (F α) (volume.restrict (Iic h)) :=
    Eventually.of_forall fun α ↦
      ((continuous_const.mul continuous_gaussianPDFReal_zero_one).mul
        (continuous_cdf_gaussianReal_zero_one.comp (continuous_const.mul continuous_id)))
        |>.aestronglyMeasurable
  have hbound_int : Integrable bound (volume.restrict (Iic h)) :=
    ((integrable_gaussianPDFReal 0 1).const_mul 2).integrableOn
  have hF_le : ∀ᶠ α : ℝ in atTop,
      ∀ᵐ t ∂(volume.restrict (Iic h)), ‖F α t‖ ≤ bound t := by
    refine Eventually.of_forall fun α ↦ ae_of_all _ fun t ↦ ?_
    have hpdf : 0 ≤ gaussianPDFReal 0 1 t := gaussianPDFReal_nonneg 0 1 t
    have hcdf0 : 0 ≤ cdf (gaussianReal 0 1) (α * t) := cdf_nonneg (gaussianReal 0 1) (α * t)
    have hcdf1 : cdf (gaussianReal 0 1) (α * t) ≤ 1 := cdf_le_one (gaussianReal 0 1) (α * t)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) hcdf1
  have hae_ne : ∀ᵐ t ∂(volume.restrict (Iic h)), t ≠ 0 := by
    refine ae_restrict_of_ae ?_
    rw [ae_iff]
    simp [Set.ofPred_eq_eq_singleton]
  have hF_lim : ∀ᵐ t ∂(volume.restrict (Iic h)), Tendsto (fun α ↦ F α t) atTop (𝓝 (f t)) := by
    filter_upwards [hae_ne] with t ht
    rcases lt_or_gt_of_ne ht with ht_neg | ht_pos
    · have hmul : Tendsto (fun α : ℝ ↦ α * t) atTop atBot :=
        Tendsto.atTop_mul_const_of_neg ht_neg tendsto_id
      have hcdf : Tendsto (fun α : ℝ ↦ cdf (gaussianReal 0 1) (α * t)) atTop (𝓝 0) :=
        (tendsto_cdf_atBot (gaussianReal 0 1)).comp hmul
      have hft : f t = 0 := Set.indicator_of_notMem (by simp [ht_neg.le]) _
      rw [hft]
      simpa [F] using hcdf.const_mul (2 * gaussianPDFReal 0 1 t)
    · have hmul : Tendsto (fun α : ℝ ↦ α * t) atTop atTop :=
        Tendsto.atTop_mul_const ht_pos tendsto_id
      have hcdf : Tendsto (fun α : ℝ ↦ cdf (gaussianReal 0 1) (α * t)) atTop (𝓝 1) :=
        (tendsto_cdf_atTop (gaussianReal 0 1)).comp hmul
      have hft : f t = 2 * gaussianPDFReal 0 1 t := Set.indicator_of_mem ht_pos _
      rw [hft]
      simpa [F] using hcdf.const_mul (2 * gaussianPDFReal 0 1 t)
  have hdct : Tendsto (fun α : ℝ ↦ ∫ t in Iic h, F α t) atTop (𝓝 (∫ t in Iic h, f t)) :=
    tendsto_integral_filter_of_dominated_convergence bound hF_meas hF_le hbound_int hF_lim
  have hf_int : ∫ t in Iic h, f t = 2 * cdf (gaussianReal 0 1) h - 1 := by
    rw [setIntegral_indicator measurableSet_Ioi, inter_comm, Ioi_inter_Iic,
      ← intervalIntegral.integral_of_le hh, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ hasDerivAt_cdf_gaussianReal 0 one_ne_zero x)
        (integrable_gaussianPDFReal 0 1).intervalIntegrable,
      cdf_gaussianReal_self 0 one_ne_zero]
    ring
  rw [hf_int] at hdct
  have hT : ∀ α : ℝ, Real.owensT h α =
      (1 / 2) * (cdf (gaussianReal 0 1) h - ∫ t in Iic h, F α t) := by
    intro α
    have := integral_Iic_two_mul_gaussianPDFReal_mul_cdf_gaussianReal α h
    dsimp [F]
    linarith
  have hlim : Tendsto (fun α : ℝ ↦ (1 / 2) * (cdf (gaussianReal 0 1) h - ∫ t in Iic h, F α t))
      atTop (𝓝 ((1 / 2) * (cdf (gaussianReal 0 1) h - (2 * cdf (gaussianReal 0 1) h - 1)))) :=
    (tendsto_const_nhds.sub hdct).const_mul (1 / 2)
  have hval : (1 / 2) * (cdf (gaussianReal 0 1) h - (2 * cdf (gaussianReal 0 1) h - 1)) =
      (1 / 2) * cdf (gaussianReal 0 1) (-h) := by
    rw [cdf_gaussianReal_zero_one_neg]
    ring
  rw [hval] at hlim
  exact hlim.congr fun α ↦ (hT α).symm

/-- For every `h ∈ ℝ`, Owen's T function satisfies `lim_{a → +∞} T(h, a) = (1 / 2) * Φ(-|h|)`. -/
theorem tendsto_owensT_atTop_right (h : ℝ) :
    Tendsto (Real.owensT h) atTop (𝓝 ((1 / 2) * cdf (gaussianReal 0 1) (-|h|))) := by
  rcases le_or_gt 0 h with hh | hh
  · simpa [abs_of_nonneg hh] using tendsto_owensT_atTop_right_of_nonneg hh
  · have hlim := tendsto_owensT_atTop_right_of_nonneg (show 0 ≤ -h by linarith)
    simpa [abs_of_neg hh, Real.owensT_neg_left] using hlim.congr fun a ↦ Real.owensT_neg_left h a

/-- For every `h ∈ ℝ`, Owen's T function satisfies `lim_{a → -∞} T(h, a) = -(1 / 2) * Φ(-|h|)`. -/
theorem tendsto_owensT_atBot_right (h : ℝ) :
    Tendsto (Real.owensT h) atBot (𝓝 (-((1 / 2) * cdf (gaussianReal 0 1) (-|h|)))) := by
  refine ((tendsto_owensT_atTop_right h).neg.comp tendsto_neg_atBot_atTop).congr fun a ↦ ?_
  simp [Real.owensT_neg_right]

/-- Sharpness of the `h ≥ 0` restriction in Appendix A (`T(h, ∞) = (1/2) Φ(-h)` for `h ≥ 0`):
for every `h < 0`, `Real.owensT h` does not converge to `(1 / 2) * Φ(-h)` as `a → +∞`, since its
true limit is `(1 / 2) * Φ(h) < (1 / 2) * Φ(-h)`. -/
theorem not_tendsto_owensT_atTop_right_of_neg {h : ℝ} (hh : h < 0) :
    ¬ Tendsto (Real.owensT h) atTop (𝓝 ((1 / 2) * cdf (gaussianReal 0 1) (-h))) := by
  intro ht
  have huniq := tendsto_nhds_unique (tendsto_owensT_atTop_right h) ht
  rw [abs_of_neg hh, neg_neg] at huniq
  have hlt : cdf (gaussianReal 0 1) h < cdf (gaussianReal 0 1) (-h) :=
    strictMono_cdf_gaussianReal 0 one_ne_zero (by linarith)
  linarith

/-! ### 2. Gaussian second-moment interval integral -/

/-- Exact Gaussian second-moment integral over any interval `[a, b]`:
`∫ z in a..b, z^2 * φ(z) = Φ(b) - Φ(a) - b * φ(b) + a * φ(a)`. -/
theorem integral_sq_mul_gaussianPDFReal (a b : ℝ) :
    ∫ z in a..b, z ^ 2 * gaussianPDFReal 0 1 z =
      cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a -
        b * gaussianPDFReal 0 1 b + a * gaussianPDFReal 0 1 a := by
  let G : ℝ → ℝ := fun z ↦ cdf (gaussianReal 0 1) z - z * gaussianPDFReal 0 1 z
  have hderiv : ∀ z : ℝ, HasDerivAt G (z ^ 2 * gaussianPDFReal 0 1 z) z := by
    intro z
    have h1 := hasDerivAt_cdf_gaussianReal 0 one_ne_zero z
    have h2 := (hasDerivAt_id' z).mul (hasDerivAt_gaussianPDFReal 0 1 z)
    convert h1.sub h2 using 1
    simp only [sub_zero, NNReal.coe_one, div_one]
    ring
  have hint : IntervalIntegrable (fun z : ℝ ↦ z ^ 2 * gaussianPDFReal 0 1 z) volume a b :=
    ((continuous_pow 2).mul continuous_gaussianPDFReal_zero_one).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ hderiv z) hint]
  dsimp [G]
  ring

/-! ### 3. Proposition `prop:OwensTProp` (ii) -/

/-- Proposition `prop:OwensTProp` (ii) (`risk-reversal-combined.tex` Appendix A):
`∫ z in 0..m, φ(z) * Φ(b * z) = (1 / 2) * Φ(m) - 1 / 4 - T(m, b) + arctan(b) / (2π)`
for all `b, m ∈ ℝ`. -/
theorem integral_gaussianPDFReal_mul_cdf_mul (b m : ℝ) :
    ∫ z in (0 : ℝ)..m, gaussianPDFReal 0 1 z * cdf (gaussianReal 0 1) (b * z) =
      (1 / 2) * cdf (gaussianReal 0 1) m - 1 / 4 -
        Real.owensT m b + Real.arctan b / (2 * Real.pi) := by
  let H : ℝ → ℝ := fun z ↦ (1 / 2) * (cdf (gaussianReal 0 1) z - 2 * Real.owensT z b)
  have hderiv : ∀ z : ℝ,
      HasDerivAt H (gaussianPDFReal 0 1 z * cdf (gaussianReal 0 1) (b * z)) z := by
    intro z
    convert (hasDerivAt_cdf_gaussianReal_sub_two_mul_owensT b z).const_mul (1 / 2 : ℝ) using 1
    ring
  have hcont : Continuous fun z : ℝ ↦
      gaussianPDFReal 0 1 z * cdf (gaussianReal 0 1) (b * z) :=
    continuous_gaussianPDFReal_zero_one.mul
      (continuous_cdf_gaussianReal_zero_one.comp (continuous_const.mul continuous_id))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ hderiv z)
    (hcont.intervalIntegrable 0 m)]
  dsimp [H]
  rw [cdf_gaussianReal_self 0 one_ne_zero, Real.owensT_zero_left]
  ring

/-! ### 4. Proposition `prop:OwensTProp` (iii) -/

/-- Proposition `prop:OwensTProp` (iii) (`risk-reversal-combined.tex` Appendix A):
exact closed form for `∫ z in 0..m, z * φ(z) * φ(a + b * z)` for all `a, b, m ∈ ℝ`. -/
theorem integral_mul_gaussianPDFReal_mul_gaussianPDFReal_affine (a b m : ℝ) :
    ∫ z in (0 : ℝ)..m, z * gaussianPDFReal 0 1 z * gaussianPDFReal 0 1 (a + b * z) =
      (1 / (1 + b ^ 2)) * gaussianPDFReal 0 1 (a / Real.sqrt (1 + b ^ 2)) *
        (gaussianPDFReal 0 1 (b * (a / Real.sqrt (1 + b ^ 2))) -
          gaussianPDFReal 0 1
            (m * Real.sqrt (1 + b ^ 2) + b * (a / Real.sqrt (1 + b ^ 2)))) +
      (a * b / (1 + b ^ 2) ^ ((3 : ℝ) / 2)) * gaussianPDFReal 0 1 (a / Real.sqrt (1 + b ^ 2)) *
        (cdf (gaussianReal 0 1) (b * (a / Real.sqrt (1 + b ^ 2))) -
          cdf (gaussianReal 0 1)
            (m * Real.sqrt (1 + b ^ 2) + b * (a / Real.sqrt (1 + b ^ 2)))) := by
  set s : ℝ := Real.sqrt (1 + b ^ 2)
  set r : ℝ := a / s
  have h1b : (0 : ℝ) < 1 + b ^ 2 := by positivity
  have hs : 0 < s := Real.sqrt_pos.mpr h1b
  have hs_sq : s ^ 2 = 1 + b ^ 2 := Real.sq_sqrt h1b.le
  have hrpow : (1 + b ^ 2) ^ ((3 : ℝ) / 2) = (1 + b ^ 2) * s := by
    have hsplit : (3 : ℝ) / 2 = 1 + 1 / 2 := by norm_num
    rw [hsplit, Real.rpow_add h1b, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hprod : ∀ t : ℝ,
      gaussianPDFReal 0 1 r * gaussianPDFReal 0 1 (t * s + b * r) =
        gaussianPDFReal 0 1 t * gaussianPDFReal 0 1 (a + b * t) := by
    intro t
    rw [gaussianPDFReal_zero_one, gaussianPDFReal_zero_one,
      gaussianPDFReal_zero_one, gaussianPDFReal_zero_one]
    have hexp : -(r ^ 2 / 2) + -((t * s + b * r) ^ 2 / 2) =
        -(t ^ 2 / 2) + -((a + b * t) ^ 2 / 2) := by
      have hsq : r ^ 2 + (t * s + b * r) ^ 2 = t ^ 2 + (a + b * t) ^ 2 := by
        have hne : s ≠ 0 := hs.ne'
        dsimp [r]
        field_simp [hne]
        rw [hs_sq]
        ring
      linarith
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(r ^ 2 / 2)) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((t * s + b * r) ^ 2 / 2)))
        = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ *
            (Real.exp (-(r ^ 2 / 2)) * Real.exp (-((t * s + b * r) ^ 2 / 2))) := by ring
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ *
            Real.exp (-(r ^ 2 / 2) + -((t * s + b * r) ^ 2 / 2)) := by rw [← Real.exp_add]
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ *
            Real.exp (-(t ^ 2 / 2) + -((a + b * t) ^ 2 / 2)) := by rw [hexp]
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ *
            (Real.exp (-(t ^ 2 / 2)) * Real.exp (-((a + b * t) ^ 2 / 2))) := by rw [Real.exp_add]
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2 / 2)) *
            ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((a + b * t) ^ 2 / 2))) := by ring
  let K : ℝ → ℝ := fun t ↦
    (1 / (1 + b ^ 2)) * gaussianPDFReal 0 1 r *
      (gaussianPDFReal 0 1 (b * r) - gaussianPDFReal 0 1 (t * s + b * r)) +
    (a * b / ((1 + b ^ 2) * s)) * gaussianPDFReal 0 1 r *
      (cdf (gaussianReal 0 1) (b * r) - cdf (gaussianReal 0 1) (t * s + b * r))
  have hderiv : ∀ t : ℝ,
      HasDerivAt K (t * gaussianPDFReal 0 1 t * gaussianPDFReal 0 1 (a + b * t)) t := by
    intro t
    have hu : HasDerivAt (fun x : ℝ ↦ x * s + b * r) s t := by
      simpa using ((hasDerivAt_id' t).mul_const s).add_const (b * r)
    have hpdf_u : HasDerivAt (fun x : ℝ ↦ gaussianPDFReal 0 1 (x * s + b * r))
        (-(t * s + b * r) * gaussianPDFReal 0 1 (t * s + b * r) * s) t := by
      have hd := (hasDerivAt_gaussianPDFReal 0 1 (t * s + b * r)).comp t hu
      refine hd.congr_deriv ?_
      simp only [sub_zero, NNReal.coe_one, div_one]
    have hcdf_u : HasDerivAt (fun x : ℝ ↦ cdf (gaussianReal 0 1) (x * s + b * r))
        (gaussianPDFReal 0 1 (t * s + b * r) * s) t :=
      (hasDerivAt_cdf_gaussianReal 0 one_ne_zero (t * s + b * r)).comp t hu
    have hK1 : HasDerivAt
        (fun x : ℝ ↦ (1 / (1 + b ^ 2)) * gaussianPDFReal 0 1 r *
          (gaussianPDFReal 0 1 (b * r) - gaussianPDFReal 0 1 (x * s + b * r)))
        ((1 / (1 + b ^ 2)) * gaussianPDFReal 0 1 r *
          -(-(t * s + b * r) * gaussianPDFReal 0 1 (t * s + b * r) * s)) t :=
      (hpdf_u.const_sub _).const_mul _
    have hK2 : HasDerivAt
        (fun x : ℝ ↦ (a * b / ((1 + b ^ 2) * s)) * gaussianPDFReal 0 1 r *
          (cdf (gaussianReal 0 1) (b * r) - cdf (gaussianReal 0 1) (x * s + b * r)))
        ((a * b / ((1 + b ^ 2) * s)) * gaussianPDFReal 0 1 r *
          -(gaussianPDFReal 0 1 (t * s + b * r) * s)) t :=
      (hcdf_u.const_sub _).const_mul _
    convert hK1.add hK2 using 1
    have hne : s ≠ 0 := hs.ne'
    have h1bne : (1 + b ^ 2) ≠ 0 := h1b.ne'
    have hcoef :
        (1 / (1 + b ^ 2)) * ((t * s + b * r) * s) - (a * b / ((1 + b ^ 2) * s)) * s = t := by
      dsimp [r]
      field_simp [hne, h1bne]
      rw [hs_sq]
      ring
    symm
    calc (1 / (1 + b ^ 2)) * gaussianPDFReal 0 1 r *
          -(-(t * s + b * r) * gaussianPDFReal 0 1 (t * s + b * r) * s) +
          (a * b / ((1 + b ^ 2) * s)) * gaussianPDFReal 0 1 r *
          -(gaussianPDFReal 0 1 (t * s + b * r) * s)
        = ((1 / (1 + b ^ 2)) * ((t * s + b * r) * s) - (a * b / ((1 + b ^ 2) * s)) * s) *
            (gaussianPDFReal 0 1 r * gaussianPDFReal 0 1 (t * s + b * r)) := by ring
      _ = t * (gaussianPDFReal 0 1 t * gaussianPDFReal 0 1 (a + b * t)) := by
          rw [hcoef, hprod t]
      _ = t * gaussianPDFReal 0 1 t * gaussianPDFReal 0 1 (a + b * t) := by ring
  have hcont : Continuous fun z : ℝ ↦
      z * gaussianPDFReal 0 1 z * gaussianPDFReal 0 1 (a + b * z) :=
    (continuous_id.mul continuous_gaussianPDFReal_zero_one).mul
      (continuous_gaussianPDFReal_zero_one.comp
        (continuous_const.add (continuous_const.mul continuous_id)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
    (hcont.intervalIntegrable 0 m)]
  rw [hrpow]
  dsimp [K]
  simp

/-! ### 5. Proposition `prop:OwensTProp` (i), `a → 0` limit, and tail integrals -/

private theorem hasDerivAt_owensT_comp {g : ℝ → ℝ} {t₀ g' : ℝ} (hg : HasDerivAt g g' t₀) :
    HasDerivAt (fun t ↦ Real.owensT t (g t))
      (-(gaussianPDFReal 0 1 t₀ * (cdf (gaussianReal 0 1) (g t₀ * t₀) - 1 / 2)) +
        Real.exp (-t₀ ^ 2 * (1 + g t₀ ^ 2) / 2) / (2 * Real.pi * (1 + g t₀ ^ 2)) * g')
      t₀ := by
  let K : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-p.1 ^ 2 * (1 + p.2 ^ 2) / 2) / (1 + p.2 ^ 2)
  have hK_cont : Continuous K :=
    Continuous.div (by fun_prop) (by fun_prop) fun p ↦ by positivity
  let D₂ : ℝ := Real.exp (-t₀ ^ 2 * (1 + g t₀ ^ 2) / 2) / (2 * Real.pi * (1 + g t₀ ^ 2))
  let E : ℝ → ℝ := fun t ↦
    (2 * Real.pi)⁻¹ * ∫ u in (g t₀)..(g t), (K (t, u) - K (t₀, g t₀))
  have hsplit : ∀ t : ℝ,
      Real.owensT t (g t) = Real.owensT t (g t₀) + D₂ * (g t - g t₀) + E t := by
    intro t
    have hKt : Continuous fun u : ℝ ↦ K (t, u) :=
      hK_cont.comp (continuous_const.prodMk continuous_id)
    have hsub : Real.owensT t (g t) - Real.owensT t (g t₀) =
        (2 * Real.pi)⁻¹ * ∫ u in (g t₀)..(g t), K (t, u) := by
      rw [Real.owensT_def, Real.owensT_def, ← mul_sub,
        intervalIntegral.integral_interval_sub_left (hKt.intervalIntegrable _ _)
          (hKt.intervalIntegrable _ _)]
    have hE : E t = (2 * Real.pi)⁻¹ *
        ((∫ u in (g t₀)..(g t), K (t, u)) - (g t - g t₀) * K (t₀, g t₀)) := by
      dsimp [E]
      rw [intervalIntegral.integral_sub (hKt.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
    have hD₂ : (2 * Real.pi)⁻¹ * K (t₀, g t₀) = D₂ := by
      dsimp [K, D₂]
      field_simp
    have hD₂' : (2 * Real.pi)⁻¹ * ((g t - g t₀) * K (t₀, g t₀)) = D₂ * (g t - g t₀) := by
      rw [← hD₂]
      ring
    rw [mul_sub, hD₂'] at hE
    linarith
  have hE_o : E =o[𝓝 t₀] (fun t ↦ g t - g t₀) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hc' : 0 < 2 * Real.pi * c := by positivity
    have hcont_at : ContinuousAt K (t₀, g t₀) := hK_cont.continuousAt
    rw [Metric.continuousAt_iff] at hcont_at
    obtain ⟨δ, hδ, hball⟩ := hcont_at (2 * Real.pi * c) hc'
    have hg_cont : ContinuousAt g t₀ := hg.continuousAt
    rw [Metric.continuousAt_iff] at hg_cont
    obtain ⟨δ₁, hδ₁, hg_ball⟩ := hg_cont δ hδ
    filter_upwards [Metric.ball_mem_nhds t₀ (lt_min hδ hδ₁)] with t ht
    have ht_lt : dist t t₀ < δ := (Metric.mem_ball.mp ht).trans_le (min_le_left _ _)
    have ht_lt₁ : dist t t₀ < δ₁ := (Metric.mem_ball.mp ht).trans_le (min_le_right _ _)
    have hgt_lt : dist (g t) (g t₀) < δ := hg_ball ht_lt₁
    have hbound : ∀ u ∈ uIoc (g t₀) (g t), ‖K (t, u) - K (t₀, g t₀)‖ ≤ 2 * Real.pi * c := by
      intro u hu
      have hu_Icc : u ∈ uIcc (g t₀) (g t) := uIoc_subset_uIcc hu
      have hu_dist : dist u (g t₀) ≤ dist (g t) (g t₀) := by
        rw [Real.dist_eq, Real.dist_eq]
        rcases le_total (g t₀) (g t) with hle | hle
        · rw [uIcc_of_le hle] at hu_Icc
          rw [abs_of_nonneg (sub_nonneg.mpr hu_Icc.1), abs_of_nonneg (sub_nonneg.mpr hle)]
          linarith [hu_Icc.2]
        · rw [uIcc_of_ge hle] at hu_Icc
          rw [abs_of_nonpos (sub_nonpos.mpr hu_Icc.2), abs_of_nonpos (sub_nonpos.mpr hle)]
          linarith [hu_Icc.1]
      have hp : dist (t, u) (t₀, g t₀) < δ :=
        max_lt ht_lt (hu_dist.trans_lt hgt_lt)
      have hK_lt := hball hp
      rw [Real.dist_eq] at hK_lt
      exact (Real.norm_eq_abs _).trans_le hK_lt.le
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [Real.norm_eq_abs] at hint
    dsimp [E]
    rw [abs_mul, abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi))]
    calc (2 * Real.pi)⁻¹ * |∫ u in (g t₀)..(g t), (K (t, u) - K (t₀, g t₀))|
        ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * c * |g t - g t₀|) := by gcongr
      _ = c * |g t - g t₀| := by
          have hpi : (2 * Real.pi) ≠ 0 := by positivity
          field_simp [hpi]
  have hE_deriv : HasDerivAt E 0 t₀ := by
    rw [hasDerivAt_iff_isLittleO]
    have hE0 : E t₀ = 0 := by simp [E]
    simpa [hE0] using hE_o.trans_isBigO hg.isBigO_sub
  have h1 : HasDerivAt (fun t ↦ Real.owensT t (g t₀))
      (-(gaussianPDFReal 0 1 t₀ * (cdf (gaussianReal 0 1) (g t₀ * t₀) - 1 / 2))) t₀ :=
    Real.hasDerivAt_owensT_left t₀ (g t₀)
  have h2 : HasDerivAt (fun t ↦ D₂ * (g t - g t₀)) (D₂ * g') t₀ := by
    simpa using (hg.sub_const (g t₀)).const_mul D₂
  have htot := (h1.add h2).add hE_deriv
  rw [add_zero] at htot
  exact htot.congr_of_eventuallyEq (Eventually.of_forall hsplit)

/-- Proposition `prop:OwensTProp` (i) (`risk-reversal-combined.tex` Appendix A):
for `a ≠ 0`, `m > 0`, and `b ∈ ℝ`, with `r = a / √(1 + b^2)`,
`∫ z in 0..m, φ(z) * Φ(a + b * z)` equals
`T(m, r/m) + T(r, m/r) - T(m, a/m + b) - T(r, b + m/a * (1 + b^2))`
`+ Φ(m) Φ(r) - (1 / 2) Φ(r) + T(r, b)`. -/
theorem integral_gaussianPDFReal_mul_cdf_affine {a m : ℝ} (ha : a ≠ 0) (hm : 0 < m) (b : ℝ) :
    ∫ z in (0 : ℝ)..m, gaussianPDFReal 0 1 z * cdf (gaussianReal 0 1) (a + b * z) =
      Real.owensT m (a / Real.sqrt (1 + b ^ 2) / m) +
      Real.owensT (a / Real.sqrt (1 + b ^ 2)) (m / (a / Real.sqrt (1 + b ^ 2))) -
      Real.owensT m (a / m + b) -
      Real.owensT (a / Real.sqrt (1 + b ^ 2)) (b + m / a * (1 + b ^ 2)) +
      cdf (gaussianReal 0 1) m * cdf (gaussianReal 0 1) (a / Real.sqrt (1 + b ^ 2)) -
      (1 / 2) * cdf (gaussianReal 0 1) (a / Real.sqrt (1 + b ^ 2)) +
      Real.owensT (a / Real.sqrt (1 + b ^ 2)) b := by
  set s : ℝ := Real.sqrt (1 + b ^ 2)
  set r : ℝ := a / s
  have h1b : (0 : ℝ) < 1 + b ^ 2 := by positivity
  have hs : 0 < s := Real.sqrt_pos.mpr h1b
  have hs_sq : s ^ 2 = 1 + b ^ 2 := Real.sq_sqrt h1b.le
  have hr : r ≠ 0 := div_ne_zero ha hs.ne'
  have hr_sq : r ^ 2 = a ^ 2 / (1 + b ^ 2) := by
    dsimp [r]
    rw [div_pow, hs_sq]
  let F : ℝ → ℝ := fun t ↦
    Real.owensT t (r / t) + Real.owensT r (t / r) - Real.owensT t (a / t + b) -
      Real.owensT r (b + t / a * (1 + b ^ 2)) +
      cdf (gaussianReal 0 1) t * cdf (gaussianReal 0 1) r -
      (1 / 2) * cdf (gaussianReal 0 1) r + Real.owensT r b
  have hderiv : ∀ t : ℝ, t ≠ 0 →
      HasDerivAt F (gaussianPDFReal 0 1 t * cdf (gaussianReal 0 1) (a + b * t)) t := by
    intro t ht
    have hg1 : HasDerivAt (fun x : ℝ ↦ r / x) (-(r / t ^ 2)) t := by
      have h := (hasDerivAt_inv ht).const_mul r
      convert h using 1
      · funext x; rw [div_eq_mul_inv]
      · ring
    have hd1 := hasDerivAt_owensT_comp hg1
    have hg2 : HasDerivAt (fun x : ℝ ↦ x / r) (1 / r) t := (hasDerivAt_id' t).div_const r
    have hd2 := (Real.hasDerivAt_owensT_right r (t / r)).comp t hg2
    have hg3 : HasDerivAt (fun x : ℝ ↦ a / x + b) (-(a / t ^ 2)) t := by
      have h := ((hasDerivAt_inv ht).const_mul a).add_const b
      convert h using 1
      · funext x; rw [div_eq_mul_inv]
      · ring
    have hd3 := hasDerivAt_owensT_comp hg3
    have hg4 : HasDerivAt (fun x : ℝ ↦ b + x / a * (1 + b ^ 2)) ((1 + b ^ 2) / a) t := by
      have h := (((hasDerivAt_id' t).div_const a).mul_const (1 + b ^ 2)).const_add b
      convert h using 1
      ring
    have hd4 := (Real.hasDerivAt_owensT_right r (b + t / a * (1 + b ^ 2))).comp t hg4
    have hd5 : HasDerivAt (fun x : ℝ ↦ cdf (gaussianReal 0 1) x * cdf (gaussianReal 0 1) r)
        (gaussianPDFReal 0 1 t * cdf (gaussianReal 0 1) r) t :=
      (hasDerivAt_cdf_gaussianReal 0 one_ne_zero t).mul_const _
    have hd_all := ((((hd1.add hd2).sub hd3).sub hd4).add hd5).sub
      (hasDerivAt_const t ((1 / 2) * cdf (gaussianReal 0 1) r)) |>.add
      (hasDerivAt_const t (Real.owensT r b))
    convert hd_all using 1
    · funext x
      simp only [F, Pi.add_apply, Pi.sub_apply, Function.comp_def]
    · have hexp12 : -t ^ 2 * (1 + (r / t) ^ 2) / 2 = -r ^ 2 * (1 + (t / r) ^ 2) / 2 := by
        field_simp [ht, hr]
        ring
      have hcancel12 :
          Real.exp (-t ^ 2 * (1 + (r / t) ^ 2) / 2) / (2 * Real.pi * (1 + (r / t) ^ 2)) *
            -(r / t ^ 2) +
          Real.exp (-r ^ 2 * (1 + (t / r) ^ 2) / 2) / (2 * Real.pi * (1 + (t / r) ^ 2)) *
            (1 / r) = 0 := by
        rw [← hexp12]
        have hden1 : (0 : ℝ) < 1 + (r / t) ^ 2 := by positivity
        have hden2 : (0 : ℝ) < 1 + (t / r) ^ 2 := by positivity
        have hpi : (2 * Real.pi) ≠ 0 := by positivity
        field_simp [ht, hr, hden1.ne', hden2.ne', hpi]
        ring
      have hexp34 :
          -t ^ 2 * (1 + (a / t + b) ^ 2) / 2 =
            -r ^ 2 * (1 + (b + t / a * (1 + b ^ 2)) ^ 2) / 2 := by
        rw [hr_sq]
        field_simp [ht, ha, h1b.ne']
        ring
      have hcancel34 :
          Real.exp (-t ^ 2 * (1 + (a / t + b) ^ 2) / 2) / (2 * Real.pi * (1 + (a / t + b) ^ 2)) *
            -(a / t ^ 2) +
          Real.exp (-r ^ 2 * (1 + (b + t / a * (1 + b ^ 2)) ^ 2) / 2) /
            (2 * Real.pi * (1 + (b + t / a * (1 + b ^ 2)) ^ 2)) * ((1 + b ^ 2) / a) = 0 := by
        rw [← hexp34]
        have hden3 : (0 : ℝ) < 1 + (a / t + b) ^ 2 := by positivity
        have hden4 : (0 : ℝ) < 1 + (b + t / a * (1 + b ^ 2)) ^ 2 := by positivity
        have hpi : (2 * Real.pi) ≠ 0 := by positivity
        field_simp [ht, ha, hden3.ne', hden4.ne', hpi]
        ring
      have hmul1 : r / t * t = r := div_mul_cancel₀ r ht
      have hmul3 : (a / t + b) * t = a + b * t := by
        rw [add_mul, div_mul_cancel₀ a ht]
      rw [hmul1, hmul3]
      linarith [hcancel12, hcancel34]
  have hint_cont : Continuous fun z : ℝ ↦
      gaussianPDFReal 0 1 z * cdf (gaussianReal 0 1) (a + b * z) :=
    continuous_gaussianPDFReal_zero_one.mul
      (continuous_cdf_gaussianReal_zero_one.comp
        (continuous_const.add (continuous_const.mul continuous_id)))
  have hftc : ∀ ε : ℝ, 0 < ε → ε ≤ m →
      ∫ z in ε..m, gaussianPDFReal 0 1 z * cdf (gaussianReal 0 1) (a + b * z) = F m - F ε := by
    intro ε hε hεm
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ hderiv t ?_)
      (hint_cont.intervalIntegrable ε m)
    rw [uIcc_of_le hεm] at ht
    linarith [ht.1]
  have hF_zero : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have hdiff : Tendsto (fun ε : ℝ ↦ Real.owensT ε (r / ε) - Real.owensT ε (a / ε + b))
        (𝓝[>] 0) (𝓝 0) := by
      have harctan : Tendsto
          (fun ε : ℝ ↦ |Real.arctan (r / ε) - Real.arctan (a / ε + b)| / (2 * Real.pi))
          (𝓝[>] 0) (𝓝 0) := by
        have hinv : Tendsto (fun ε : ℝ ↦ ε⁻¹) (𝓝[>] (0 : ℝ)) atTop := tendsto_inv_nhdsGT_zero
        rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
        · have hr_neg : r < 0 := div_neg_of_neg_of_pos ha_neg hs
          have h1 : Tendsto (fun ε : ℝ ↦ r / ε) (𝓝[>] 0) atBot := by
            simpa [div_eq_mul_inv] using Tendsto.const_mul_atTop_of_neg hr_neg hinv
          have h2 : Tendsto (fun ε : ℝ ↦ a / ε + b) (𝓝[>] 0) atBot := by
            have h2a : Tendsto (fun ε : ℝ ↦ a / ε) (𝓝[>] 0) atBot := by
              simpa [div_eq_mul_inv] using Tendsto.const_mul_atTop_of_neg ha_neg hinv
            exact tendsto_atBot_add_const_right _ b h2a
          have hd : Tendsto (fun ε : ℝ ↦ Real.arctan (r / ε) - Real.arctan (a / ε + b))
              (𝓝[>] 0) (𝓝 (-(Real.pi / 2) - -(Real.pi / 2))) :=
            ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp h1).sub
              ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp h2)
          rw [sub_self] at hd
          simpa using (hd.abs).div_const (2 * Real.pi)
        · have hr_pos : 0 < r := div_pos ha_pos hs
          have h1 : Tendsto (fun ε : ℝ ↦ r / ε) (𝓝[>] 0) atTop := by
            simpa [div_eq_mul_inv] using Tendsto.const_mul_atTop hr_pos hinv
          have h2 : Tendsto (fun ε : ℝ ↦ a / ε + b) (𝓝[>] 0) atTop := by
            have h2a : Tendsto (fun ε : ℝ ↦ a / ε) (𝓝[>] 0) atTop := by
              simpa [div_eq_mul_inv] using Tendsto.const_mul_atTop ha_pos hinv
            exact tendsto_atTop_add_const_right _ b h2a
          have hd : Tendsto (fun ε : ℝ ↦ Real.arctan (r / ε) - Real.arctan (a / ε + b))
              (𝓝[>] 0) (𝓝 (Real.pi / 2 - Real.pi / 2)) :=
            ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h1).sub
              ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h2)
          rw [sub_self] at hd
          simpa using (hd.abs).div_const (2 * Real.pi)
      exact squeeze_zero_norm (fun ε ↦ (Real.norm_eq_abs _).trans_le (abs_owensT_sub_le ε _ _))
        harctan
    have hT2 : Tendsto (fun ε : ℝ ↦ Real.owensT r (ε / r)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous fun ε : ℝ ↦ Real.owensT r (ε / r) :=
        continuous_const.owensT (continuous_id.div_const r)
      simpa [zero_div, Real.owensT_zero_right] using
        (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hT4 : Tendsto
        (fun ε : ℝ ↦ Real.owensT r b - Real.owensT r (b + ε / a * (1 + b ^ 2)))
        (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous fun ε : ℝ ↦
          Real.owensT r b - Real.owensT r (b + ε / a * (1 + b ^ 2)) :=
        continuous_const.sub
          (continuous_const.owensT
            (continuous_const.add ((continuous_id.div_const a).mul continuous_const)))
      simpa [zero_div, zero_mul, add_zero, sub_self] using
        (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hPhi : Tendsto
        (fun ε : ℝ ↦ cdf (gaussianReal 0 1) ε * cdf (gaussianReal 0 1) r -
          (1 / 2) * cdf (gaussianReal 0 1) r) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous fun ε : ℝ ↦
          cdf (gaussianReal 0 1) ε * cdf (gaussianReal 0 1) r -
            (1 / 2) * cdf (gaussianReal 0 1) r :=
        (continuous_cdf_gaussianReal_zero_one.mul continuous_const).sub continuous_const
      simpa [cdf_gaussianReal_self 0 one_ne_zero] using
        (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hsum := ((hdiff.add hT2).add hT4).add hPhi
    simp only [add_zero] at hsum
    exact hsum.congr fun ε ↦ by dsimp [F]; ring
  have hI_lim : Tendsto
      (fun ε : ℝ ↦ ∫ z in ε..m, gaussianPDFReal 0 1 z * cdf (gaussianReal 0 1) (a + b * z))
      (𝓝[>] 0)
      (𝓝 (∫ z in (0 : ℝ)..m, gaussianPDFReal 0 1 z * cdf (gaussianReal 0 1) (a + b * z))) := by
    have hc : Continuous fun ε : ℝ ↦
        ∫ z in ε..m, gaussianPDFReal 0 1 z * cdf (gaussianReal 0 1) (a + b * z) := by
      have h1 : Continuous fun ε : ℝ ↦
          ∫ z in (0 : ℝ)..ε, gaussianPDFReal 0 1 z * cdf (gaussianReal 0 1) (a + b * z) :=
        intervalIntegral.continuous_primitive (fun x y ↦ hint_cont.intervalIntegrable x y) 0
      have heq : (fun ε : ℝ ↦
          ∫ z in ε..m, gaussianPDFReal 0 1 z * cdf (gaussianReal 0 1) (a + b * z)) =
          fun ε : ℝ ↦
            (∫ z in (0 : ℝ)..m, gaussianPDFReal 0 1 z * cdf (gaussianReal 0 1) (a + b * z)) -
            (∫ z in (0 : ℝ)..ε, gaussianPDFReal 0 1 z * cdf (gaussianReal 0 1) (a + b * z)) := by
        funext ε
        exact (intervalIntegral.integral_interval_sub_left
          (hint_cont.intervalIntegrable 0 m) (hint_cont.intervalIntegrable 0 ε)).symm
      rw [heq]
      exact continuous_const.sub h1
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hF_lim : Tendsto (fun ε : ℝ ↦ F m - F ε) (𝓝[>] 0) (𝓝 (F m)) := by
    simpa [sub_zero] using tendsto_const_nhds.sub hF_zero
  have hev : (fun ε : ℝ ↦
      ∫ z in ε..m, gaussianPDFReal 0 1 z * cdf (gaussianReal 0 1) (a + b * z))
      =ᶠ[𝓝[>] 0] (fun ε : ℝ ↦ F m - F ε) := by
    have hmem : Ioo (0 : ℝ) m ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hm
    filter_upwards [hmem] with ε hε
    exact hftc ε hε.1 hε.2.le
  exact tendsto_nhds_unique hI_lim (hF_lim.congr' hev.symm)

/-- The `a → 0` (`a ≠ 0`) limit of the right-hand side of Proposition `prop:OwensTProp` (i)
recovers the right-hand side of Proposition `prop:OwensTProp` (ii)
(`risk-reversal-combined.tex` Appendix A). -/
theorem tendsto_owensTProp_rhs_zero (b : ℝ) {m : ℝ} (hm : 0 < m) :
    Tendsto (fun a : ℝ ↦
      Real.owensT m (a / Real.sqrt (1 + b ^ 2) / m) +
      Real.owensT (a / Real.sqrt (1 + b ^ 2)) (m / (a / Real.sqrt (1 + b ^ 2))) -
      Real.owensT m (a / m + b) -
      Real.owensT (a / Real.sqrt (1 + b ^ 2)) (b + m / a * (1 + b ^ 2)) +
      cdf (gaussianReal 0 1) m * cdf (gaussianReal 0 1) (a / Real.sqrt (1 + b ^ 2)) -
      (1 / 2) * cdf (gaussianReal 0 1) (a / Real.sqrt (1 + b ^ 2)) +
      Real.owensT (a / Real.sqrt (1 + b ^ 2)) b)
      (𝓝[≠] 0)
      (𝓝 ((1 / 2) * cdf (gaussianReal 0 1) m - 1 / 4 -
        Real.owensT m b + Real.arctan b / (2 * Real.pi))) := by
  let I : ℝ → ℝ := fun a ↦
    ∫ z in (0 : ℝ)..m, gaussianPDFReal 0 1 z * cdf (gaussianReal 0 1) (a + b * z)
  have hI_cont : Continuous I :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (a : ℝ) (z : ℝ) ↦ gaussianPDFReal 0 1 z * cdf (gaussianReal 0 1) (a + b * z))
      ((continuous_gaussianPDFReal_zero_one.comp continuous_snd).mul
        (continuous_cdf_gaussianReal_zero_one.comp
          (continuous_fst.add (continuous_const.mul continuous_snd))))
      continuous_const
  have hI_lim : Tendsto I (𝓝[≠] 0) (𝓝 (I 0)) :=
    hI_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hI0 : I 0 = (1 / 2) * cdf (gaussianReal 0 1) m - 1 / 4 -
      Real.owensT m b + Real.arctan b / (2 * Real.pi) := by
    simpa [I] using integral_gaussianPDFReal_mul_cdf_mul b m
  rw [hI0] at hI_lim
  refine hI_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact integral_gaussianPDFReal_mul_cdf_affine ha hm b

/-- The function `z ↦ φ(z) * Φ(a + b * z)` is Lebesgue integrable on `ℝ`. -/
theorem integrable_gaussianPDFReal_mul_cdf_affine (a b : ℝ) :
    Integrable fun z : ℝ ↦ gaussianPDFReal 0 1 z * cdf (gaussianReal 0 1) (a + b * z) := by
  refine (integrable_gaussianPDFReal 0 1).mono' ?_ (ae_of_all _ fun z ↦ ?_)
  · exact (continuous_gaussianPDFReal_zero_one.mul
      (continuous_cdf_gaussianReal_zero_one.comp
        (continuous_const.add (continuous_const.mul continuous_id)))).aestronglyMeasurable
  · have hpdf : 0 ≤ gaussianPDFReal 0 1 z := gaussianPDFReal_nonneg 0 1 z
    have hcdf0 : 0 ≤ cdf (gaussianReal 0 1) (a + b * z) := cdf_nonneg _ _
    have hcdf1 : cdf (gaussianReal 0 1) (a + b * z) ≤ 1 := cdf_le_one _ _
    rw [Real.norm_of_nonneg (mul_nonneg hpdf hcdf0)]
    exact mul_le_of_le_one_right hpdf hcdf1

/-- Half-line Gaussian-CDF integral obtained by letting `m → +∞` in Proposition
`prop:OwensTProp` (i)–(ii): for all `a, b ∈ ℝ` with `r = a / √(1 + b^2)`,
`∫ z in Set.Ioi 0, φ(z) * Φ(a + b * z) = (1 / 2) * Φ(r) + T(r, b)`. -/
theorem integral_Ioi_zero_gaussianPDFReal_mul_cdf_affine (a b : ℝ) :
    ∫ z in Set.Ioi (0 : ℝ), gaussianPDFReal 0 1 z * cdf (gaussianReal 0 1) (a + b * z) =
      (1 / 2) * cdf (gaussianReal 0 1) (a / Real.sqrt (1 + b ^ 2)) +
        Real.owensT (a / Real.sqrt (1 + b ^ 2)) b := by
  have hlim_int : Tendsto
      (fun M : ℝ ↦ ∫ z in (0 : ℝ)..M, gaussianPDFReal 0 1 z * cdf (gaussianReal 0 1) (a + b * z))
      atTop
      (𝓝 (∫ z in Set.Ioi (0 : ℝ), gaussianPDFReal 0 1 z * cdf (gaussianReal 0 1) (a + b * z))) :=
    intervalIntegral_tendsto_integral_Ioi (0 : ℝ)
      (integrable_gaussianPDFReal_mul_cdf_affine a b).integrableOn tendsto_id
  by_cases ha : a = 0
  · subst ha
    have hlim_rhs : Tendsto
        (fun M : ℝ ↦ (1 / 2) * cdf (gaussianReal 0 1) M - 1 / 4 -
          Real.owensT M b + Real.arctan b / (2 * Real.pi))
        atTop (𝓝 ((1 / 2) * cdf (gaussianReal 0 1) 0 + Real.owensT 0 b)) := by
      have h := (((tendsto_cdf_atTop (gaussianReal 0 1)).const_mul (1 / 2 : ℝ)).sub
        (tendsto_const_nhds (x := (1 / 4 : ℝ)))).sub (Real.tendsto_owensT_atTop b) |>.add
        (tendsto_const_nhds (x := Real.arctan b / (2 * Real.pi)))
      convert h using 2
      rw [cdf_gaussianReal_self 0 one_ne_zero, Real.owensT_zero_left]
      ring
    have heq : ∀ M : ℝ,
        ∫ z in (0 : ℝ)..M, gaussianPDFReal 0 1 z * cdf (gaussianReal 0 1) (0 + b * z) =
          (1 / 2) * cdf (gaussianReal 0 1) M - 1 / 4 -
            Real.owensT M b + Real.arctan b / (2 * Real.pi) := fun M ↦ by
      simpa [zero_add] using integral_gaussianPDFReal_mul_cdf_mul b M
    simpa [zero_div] using tendsto_nhds_unique hlim_int (hlim_rhs.congr fun M ↦ (heq M).symm)
  · set s : ℝ := Real.sqrt (1 + b ^ 2)
    set r : ℝ := a / s
    have h1b : (0 : ℝ) < 1 + b ^ 2 := by positivity
    have hs : 0 < s := Real.sqrt_pos.mpr h1b
    have hT1 : Tendsto (fun M : ℝ ↦ Real.owensT M (r / M)) atTop (𝓝 0) :=
      tendsto_owensT_comp_atTop (fun M ↦ r / M)
    have hT3 : Tendsto (fun M : ℝ ↦ Real.owensT M (a / M + b)) atTop (𝓝 0) :=
      tendsto_owensT_comp_atTop (fun M ↦ a / M + b)
    have hT24 : Tendsto
        (fun M : ℝ ↦ Real.owensT r (M / r) - Real.owensT r (b + M / a * (1 + b ^ 2)))
        atTop (𝓝 0) := by
      rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
      · have hr_neg : r < 0 := div_neg_of_neg_of_pos ha_neg hs
        have h2 : Tendsto (fun M : ℝ ↦ M / r) atTop atBot :=
          Tendsto.atTop_div_const_of_neg hr_neg tendsto_id
        have h4 : Tendsto (fun M : ℝ ↦ b + M / a * (1 + b ^ 2)) atTop atBot := by
          have h4a : Tendsto (fun M : ℝ ↦ M / a) atTop atBot :=
            Tendsto.atTop_div_const_of_neg ha_neg tendsto_id
          have h4b : Tendsto (fun M : ℝ ↦ M / a * (1 + b ^ 2)) atTop atBot :=
            Tendsto.atBot_mul_const h1b h4a
          exact tendsto_atBot_add_const_left _ b h4b
        have hd := ((tendsto_owensT_atBot_right r).comp h2).sub
          ((tendsto_owensT_atBot_right r).comp h4)
        simpa using hd
      · have hr_pos : 0 < r := div_pos ha_pos hs
        have h2 : Tendsto (fun M : ℝ ↦ M / r) atTop atTop :=
          Tendsto.atTop_div_const hr_pos tendsto_id
        have h4 : Tendsto (fun M : ℝ ↦ b + M / a * (1 + b ^ 2)) atTop atTop := by
          have h4a : Tendsto (fun M : ℝ ↦ M / a) atTop atTop :=
            Tendsto.atTop_div_const ha_pos tendsto_id
          have h4b : Tendsto (fun M : ℝ ↦ M / a * (1 + b ^ 2)) atTop atTop :=
            Tendsto.atTop_mul_const h1b h4a
          exact tendsto_atTop_add_const_left _ b h4b
        have hd := ((tendsto_owensT_atTop_right r).comp h2).sub
          ((tendsto_owensT_atTop_right r).comp h4)
        simpa using hd
    have hPhi : Tendsto
        (fun M : ℝ ↦ cdf (gaussianReal 0 1) M * cdf (gaussianReal 0 1) r -
          (1 / 2) * cdf (gaussianReal 0 1) r + Real.owensT r b)
        atTop (𝓝 ((1 / 2) * cdf (gaussianReal 0 1) r + Real.owensT r b)) := by
      have h := (((tendsto_cdf_atTop (gaussianReal 0 1)).mul_const
        (cdf (gaussianReal 0 1) r)).sub
        (tendsto_const_nhds (x := (1 / 2) * cdf (gaussianReal 0 1) r))).add
        (tendsto_const_nhds (x := Real.owensT r b))
      convert h using 2
      ring
    have hF_lim : Tendsto
        (fun M : ℝ ↦
          Real.owensT M (r / M) + Real.owensT r (M / r) - Real.owensT M (a / M + b) -
          Real.owensT r (b + M / a * (1 + b ^ 2)) +
          cdf (gaussianReal 0 1) M * cdf (gaussianReal 0 1) r -
          (1 / 2) * cdf (gaussianReal 0 1) r + Real.owensT r b)
        atTop (𝓝 ((1 / 2) * cdf (gaussianReal 0 1) r + Real.owensT r b)) := by
      have h := ((hT1.sub hT3).add hT24).add hPhi
      simp only [sub_zero, zero_add] at h
      exact h.congr fun M ↦ by ring
    have hev : (fun M : ℝ ↦
        ∫ z in (0 : ℝ)..M, gaussianPDFReal 0 1 z * cdf (gaussianReal 0 1) (a + b * z))
        =ᶠ[atTop]
        (fun M : ℝ ↦
          Real.owensT M (r / M) + Real.owensT r (M / r) - Real.owensT M (a / M + b) -
          Real.owensT r (b + M / a * (1 + b ^ 2)) +
          cdf (gaussianReal 0 1) M * cdf (gaussianReal 0 1) r -
          (1 / 2) * cdf (gaussianReal 0 1) r + Real.owensT r b) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
      exact integral_gaussianPDFReal_mul_cdf_affine ha hM b
    exact tendsto_nhds_unique hlim_int (hF_lim.congr' hev.symm)

/-- Upper-tail Gaussian-CDF integral corollary of Proposition `prop:OwensTProp` (i):
for `a > 0`, `m > 0`, and `b ∈ ℝ`, with `r = a / √(1 + b^2)`,
`∫ z in Set.Ioi m, φ(z) * Φ(a + b * z)` equals
`Φ(-m) * Φ(r) - T(m, r/m) - T(r, m/r) + T(m, a/m + b) + T(r, b + m/a * (1 + b^2))`. -/
theorem integral_Ioi_gaussianPDFReal_mul_cdf_affine {a m : ℝ} (ha : 0 < a) (hm : 0 < m) (b : ℝ) :
    ∫ z in Set.Ioi m, gaussianPDFReal 0 1 z * cdf (gaussianReal 0 1) (a + b * z) =
      cdf (gaussianReal 0 1) (-m) * cdf (gaussianReal 0 1) (a / Real.sqrt (1 + b ^ 2)) -
      Real.owensT m (a / Real.sqrt (1 + b ^ 2) / m) -
      Real.owensT (a / Real.sqrt (1 + b ^ 2)) (m / (a / Real.sqrt (1 + b ^ 2))) +
      Real.owensT m (a / m + b) +
      Real.owensT (a / Real.sqrt (1 + b ^ 2)) (b + m / a * (1 + b ^ 2)) := by
  have hint := integrable_gaussianPDFReal_mul_cdf_affine a b
  have hunion : Ioc (0 : ℝ) m ∪ Ioi m = Ioi (0 : ℝ) := Ioc_union_Ioi_eq_Ioi hm.le
  have hsplit :
      (∫ z in Ioc (0 : ℝ) m, gaussianPDFReal 0 1 z * cdf (gaussianReal 0 1) (a + b * z)) +
      (∫ z in Ioi m, gaussianPDFReal 0 1 z * cdf (gaussianReal 0 1) (a + b * z)) =
      ∫ z in Ioi (0 : ℝ), gaussianPDFReal 0 1 z * cdf (gaussianReal 0 1) (a + b * z) := by
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      hint.integrableOn hint.integrableOn, hunion]
  have h0m : ∫ z in Ioc (0 : ℝ) m, gaussianPDFReal 0 1 z * cdf (gaussianReal 0 1) (a + b * z) =
      ∫ z in (0 : ℝ)..m, gaussianPDFReal 0 1 z * cdf (gaussianReal 0 1) (a + b * z) :=
    (intervalIntegral.integral_of_le hm.le).symm
  rw [h0m, integral_gaussianPDFReal_mul_cdf_affine ha.ne' hm b,
    integral_Ioi_zero_gaussianPDFReal_mul_cdf_affine a b] at hsplit
  rw [cdf_gaussianReal_zero_one_neg]
  linarith

end Papers.arxiv_2601_16041
