module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanuka Eshima, Amedeo Roberto Esposito,
   Andrea Paudice, "A One-Sided McDiarmid-Type Inequality for Heavy Tails via Reverse KL
   Tensorization", arXiv:2610.21103, https://arxiv.org/abs/2610.21103. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.LogSobolev.Entropy
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2610_21103.HeavyTailMcDiarmid
public import Papers.arxiv_2610_21103.VariationalEntropy

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Forward KL Tensorization, the Herbst Argument, and Sharp-Constant Impossibility

This module formalizes the forward Kullback–Leibler comparison and sharp-constant impossibility
analysis from `arXiv:2610.21103`, proved in Lean under standard Lean axioms:

1. **Forward tilted KL formula and Herbst integral identity**: for an integrable measurable
   function `f` almost surely bounded above on a probability space `(Ω, μ)`, we compute
   `klDiv (μ.tilted (γ • f)) μ` in closed form, prove differentiability of `γ ↦ ψ(γ) / γ` on
   `(0, ∞)` and right-continuity at `0` for `ψ(γ) = log ∫ exp (γ * (f - ∫ f)) dμ`, establish the
   Herbst identity `log ∫ exp (β * (f - ∫ f)) dμ = β * ∫ γ in 0..β, klDiv(μ_{γ f} ‖ μ) / γ²`, and
   deduce the Herbst–Chernoff upper-tail inequality.
2. **Forward KL tensorization via entropy subadditivity**: on a product probability space
   `Measure.pi P`, for any measurable `h` almost surely bounded above, we deduce from
   `MeasureTheory.Measure.entropy_pi_le` that `(klDiv (μ.tilted h) μ).toReal` is bounded above by
   the `μ.tilted h`-expectation of the sum of single-coordinate tilted KL divergences.
3. **Weaker forward-KL heavy-tailed concentration bound**: using the scalar bound
   `x - log (1 + x) ≤ x ^ p / p` (`x ≥ 0`, `1 < p ≤ 2`), we bound the conditional forward KL
   divergence by `(γ ^ p / p) * condGapMoment P f p i`, integrate via Herbst to obtain
   `β * ∫_0^β ... ≤ V * β ^ p / (p * (p - 1))`, derive the optimized forward-KL tail bound
   `exp (-(p - 1) / p * (((p - 1) / V) ^ (1 / (p - 1)) * t ^ (p / (p - 1))))`, and prove that for
   `1 < p < 2`, `V > 0`, `t > 0` the reverse-KL exponential bound is strictly smaller.
4. **Impossibility of the constant `C_p = (p - 1) / p`**: we show that matching the reverse-KL
   exponent through Herbst integration requires `C_p = (p - 1) / p`, and construct an explicit
   two-point probability distribution (`P(X = 0) = e⁻¹⁰`, `P(X = 10) = 1 - e⁻¹⁰`, `p = 6 / 5`,
   `f(x) = -x_0`) satisfying finite `mcdiarmidVarianceENN` on which
   `klDiv(P_{-X} ‖ P) > 5 - log 2 > 4` while `((p - 1) / p) * E[X ^ p] < 10 / 3`, refuting uniform
   validity of `C_p = (p - 1) / p` over `p ∈ (1, 2]`.

## Main declarations

* `Papers.arxiv_2610_21103.klDiv_tilted_mul_lt_top`,
  `Papers.arxiv_2610_21103.toReal_klDiv_tilted_mul`
* `Papers.arxiv_2610_21103.hasDerivAt_centeredCGF_div`,
  `Papers.arxiv_2610_21103.tendsto_centeredCGF_div_nhdsGT_zero`,
  `Papers.arxiv_2610_21103.log_integral_exp_sub_integral_eq_herbst`,
  `Papers.arxiv_2610_21103.probReal_sub_integral_ge_le_exp_herbst`,
  `Papers.arxiv_2610_21103.probReal_sub_integral_ge_le_iInf_exp_herbst`
* `Papers.arxiv_2610_21103.toReal_klDiv_tilted_pi_le`
* `Papers.arxiv_2610_21103.sub_log_one_add_le_rpow_div`,
  `Papers.arxiv_2610_21103.toReal_klDiv_condTilted_ae_le_condGapMoment`,
  `Papers.arxiv_2610_21103.toReal_klDiv_tilted_pi_le_mcdiarmidVariance`,
  `Papers.arxiv_2610_21103.herbst_integral_klDiv_le_mcdiarmidVariance`,
  `Papers.arxiv_2610_21103.probReal_sub_integral_ge_le_exp_forwardKL`,
  `Papers.arxiv_2610_21103.reverseKL_exp_bound_lt_forwardKL_exp_bound`
* `Papers.arxiv_2610_21103.herbst_constant_iff_eq_sub_one_div`,
  `Papers.arxiv_2610_21103.twoPointCounterexampleMeasure`,
  `Papers.arxiv_2610_21103.twoPointCounterexampleMeasure_ae_nonneg`,
  `Papers.arxiv_2610_21103.toReal_klDiv_twoPointCounterexample_gt_four`,
  `Papers.arxiv_2610_21103.scaled_moment_twoPointCounterexample_lt_ten_thirds`,
  `Papers.arxiv_2610_21103.twoPointCounterexample_refutes_sharp_forwardKL`,
  `Papers.arxiv_2610_21103.not_forall_condTilted_klDiv_le_sub_one_div_mul_condGapMoment`

## Source correspondence

* `main_arxiv.tex` (`arXiv:2610.21103`): `\label{eq:Herbst}`, and
  `\label{eq:ent_chernoff}`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Real InformationTheory Set Filter Function
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_21103

/-! ### Forward Tilted KL Formula and the Herbst Identity -/

section Herbst

private lemma integrable_exp_and_tilted_of_ae_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {h : Ω → ℝ} (hh : Measurable h)
    {C : ℝ} (hle : ∀ᵐ ω ∂μ, h ω ≤ C) :
    Integrable (fun ω ↦ Real.exp (h ω)) μ ∧
      Integrable h (μ.tilted h) ∧
      Integrable (llr (μ.tilted h) μ) (μ.tilted h) := by
  have heh : Integrable (fun ω ↦ Real.exp (h ω)) μ :=
    Integrable.of_bound hh.exp.aestronglyMeasurable (Real.exp C) (hle.mono fun ω hω ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 hω)
  have hh_tilt : Integrable h (μ.tilted h) := by
    rw [integrable_tilted_iff heh h]
    refine Integrable.of_bound (hh.exp.smul hh).aestronglyMeasurable
      (Real.exp C * ((Real.exp 1)⁻¹ + |C|)) (hle.mono fun ω hω ↦ ?_)
    have hu : h ω - C ≤ 0 := sub_nonpos.2 hω
    have hexp_mul_le : Real.exp (h ω - C) * |h ω - C| ≤ (Real.exp 1)⁻¹ := by
      rw [abs_of_nonpos hu, mul_neg]
      have hlog := neg_inv_exp_one_le_mul_log (Real.exp_pos (h ω - C)).le
      rw [Real.log_exp] at hlog
      linarith
    have hhω_eq : h ω = C + (h ω - C) := by ring
    rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    conv_lhs => rw [hhω_eq, Real.exp_add, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos C).le
    calc Real.exp (h ω - C) * |C + (h ω - C)|
        ≤ Real.exp (h ω - C) * (|C| + |h ω - C|) :=
          mul_le_mul_of_nonneg_left (abs_add_le C (h ω - C)) (Real.exp_pos _).le
      _ = Real.exp (h ω - C) * |h ω - C| + Real.exp (h ω - C) * |C| := by ring
      _ ≤ (Real.exp 1)⁻¹ + 1 * |C| := add_le_add hexp_mul_le
          (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.2 hu) (abs_nonneg C))
      _ = (Real.exp 1)⁻¹ + |C| := by ring
  have hνμ : μ.tilted h ≪ μ := tilted_absolutelyContinuous μ h
  have h_llr_ae : llr (μ.tilted h) μ =ᵐ[μ.tilted h]
      fun ω ↦ h ω - Real.log (∫ y, Real.exp (h y) ∂μ) :=
    hνμ.ae_eq (log_rnDeriv_tilted_left_self heh)
  have h_llr_int : Integrable (llr (μ.tilted h) μ) (μ.tilted h) :=
    (hh_tilt.sub (integrable_const _)).congr h_llr_ae.symm
  exact ⟨heh, hh_tilt, h_llr_int⟩

private lemma tilted_add_const_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {g : Ω → ℝ} (c : ℝ) :
    μ.tilted (fun ω ↦ g ω + c) = μ.tilted g := by
  by_cases hg : Integrable (fun ω ↦ Real.exp (g ω)) μ
  · have hfun : (fun ω ↦ Real.exp (g ω + c)) = fun ω ↦ Real.exp c * Real.exp (g ω) := by
      ext ω; rw [Real.exp_add, mul_comm]
    have hint_eq : ∫ ω, Real.exp (g ω + c) ∂μ = Real.exp c * ∫ ω, Real.exp (g ω) ∂μ := by
      rw [hfun, integral_const_mul]
    rw [Measure.tilted, Measure.tilted]
    refine withDensity_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [Real.exp_add, mul_comm (Real.exp (g ω)) (Real.exp c), hint_eq,
      mul_div_mul_left _ _ (Real.exp_pos c).ne']
  · have hg' : ¬ Integrable (fun ω ↦ Real.exp (g ω + c)) μ := by
      intro h
      apply hg
      have hsub : (fun ω ↦ Real.exp (g ω)) =
          fun ω ↦ Real.exp (-c) * Real.exp (g ω + c) := by
        ext ω; rw [← Real.exp_add]; congr 1; ring
      rw [hsub]
      exact h.const_mul _
    rw [tilted_of_not_integrable hg, tilted_of_not_integrable hg']

/-- Finiteness of the forward tilted Kullback–Leibler divergence `klDiv (μ.tilted (γ * f)) μ`
when `f` is measurable and almost surely bounded above and `γ ≥ 0`. -/
theorem klDiv_tilted_mul_lt_top {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    (hb : ∃ b, ∀ᵐ ω ∂μ, f ω ≤ b) {γ : ℝ} (hγ : 0 ≤ γ) :
    InformationTheory.klDiv (μ.tilted (fun ω ↦ γ * f ω)) μ < ⊤ := by
  obtain ⟨b, hb⟩ := hb
  have hle : ∀ᵐ ω ∂μ, γ * f ω ≤ γ * b :=
    hb.mono fun ω hω ↦ mul_le_mul_of_nonneg_left hω hγ
  obtain ⟨heh, _, hllr⟩ := integrable_exp_and_tilted_of_ae_le (hf.const_mul γ) hle
  have hprob : IsProbabilityMeasure (μ.tilted (fun ω ↦ γ * f ω)) :=
    isProbabilityMeasure_tilted heh
  rw [klDiv_of_ac_of_integrable (tilted_absolutelyContinuous μ _) hllr]
  exact ENNReal.ofReal_lt_top

/-- Exact real formula for the forward tilted Kullback–Leibler divergence: for measurable `f`
almost surely bounded above and `γ ≥ 0`,
`(klDiv (μ.tilted (γ * f)) μ).toReal = γ * ∫ f d(μ.tilted (γ * f)) - log ∫ exp (γ * f) dμ`. -/
theorem toReal_klDiv_tilted_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    (hb : ∃ b, ∀ᵐ ω ∂μ, f ω ≤ b) {γ : ℝ} (hγ : 0 ≤ γ) :
    (InformationTheory.klDiv (μ.tilted (fun ω ↦ γ * f ω)) μ).toReal =
      γ * (∫ ω, f ω ∂(μ.tilted (fun ω ↦ γ * f ω))) -
        Real.log (∫ ω, Real.exp (γ * f ω) ∂μ) := by
  obtain ⟨b, hb⟩ := hb
  have hle : ∀ᵐ ω ∂μ, γ * f ω ≤ γ * b :=
    hb.mono fun ω hω ↦ mul_le_mul_of_nonneg_left hω hγ
  have hdv := donskerVaradhan_tilted_attainment_of_ae_le (hf.const_mul γ) hle
  rw [integral_const_mul] at hdv
  linarith

private lemma hasDerivAt_mgf_of_ae_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : Ω → ℝ} (hg : Measurable g)
    {B : ℝ} (hle : ∀ᵐ ω ∂μ, g ω ≤ B) {γ : ℝ} (hγ : 0 < γ) :
    HasDerivAt (fun s ↦ ∫ ω, Real.exp (s * g ω) ∂μ)
      (∫ ω, g ω * Real.exp (γ * g ω) ∂μ) γ := by
  let M : ℝ := max (|B| * Real.exp (2 * γ * |B|)) ((2 / γ) * (Real.exp 1)⁻¹)
  have hs_nhds : Ioo (γ / 2) (2 * γ) ∈ 𝓝 γ :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have hF_meas : ∀ᶠ s in 𝓝 γ, AEStronglyMeasurable (fun ω ↦ Real.exp (s * g ω)) μ :=
    Eventually.of_forall fun s ↦ ((hg.const_mul s).exp).aestronglyMeasurable
  have hF_int : Integrable (fun ω ↦ Real.exp (γ * g ω)) μ :=
    (integrable_exp_and_tilted_of_ae_le (hg.const_mul γ)
      (hle.mono fun ω hω ↦ mul_le_mul_of_nonneg_left hω hγ.le)).1
  have hF'_meas : AEStronglyMeasurable (fun ω ↦ g ω * Real.exp (γ * g ω)) μ :=
    (hg.mul ((hg.const_mul γ).exp)).aestronglyMeasurable
  have h_bound : ∀ᵐ ω ∂μ, ∀ s ∈ Ioo (γ / 2) (2 * γ),
      ‖g ω * Real.exp (s * g ω)‖ ≤ M := by
    filter_upwards [hle] with ω hω s hs
    have hs_pos : 0 < s := lt_trans (half_pos hγ) hs.1
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    rcases le_or_gt 0 (g ω) with hg0 | hg_neg
    · have h1 : |g ω| ≤ |B| := by
        rw [abs_of_nonneg hg0]
        exact hω.trans (le_abs_self B)
      have h2 : s * g ω ≤ 2 * γ * |B| := by
        calc s * g ω ≤ (2 * γ) * g ω := mul_le_mul_of_nonneg_right hs.2.le hg0
          _ ≤ (2 * γ) * |B| :=
            mul_le_mul_of_nonneg_left (hω.trans (le_abs_self B)) (by positivity)
      exact (mul_le_mul h1 (Real.exp_le_exp.2 h2) (Real.exp_pos _).le (abs_nonneg B)).trans
        (le_max_left _ _)
    · have hu_pos : 0 < -(γ / 2) * g ω := mul_pos_of_neg_of_neg (by linarith) hg_neg
      have hlog := neg_inv_exp_one_le_mul_log (Real.exp_pos ((γ / 2) * g ω)).le
      rw [Real.log_exp] at hlog
      have hu_bound : (-(γ / 2) * g ω) * Real.exp ((γ / 2) * g ω) ≤ (Real.exp 1)⁻¹ := by
        linarith
      have hexp_le : Real.exp (s * g ω) ≤ Real.exp ((γ / 2) * g ω) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonpos_right hs.1.le hg_neg.le)
      have hprod : |g ω| * Real.exp (s * g ω) ≤ (2 / γ) * (Real.exp 1)⁻¹ := by
        rw [abs_of_neg hg_neg]
        calc (-g ω) * Real.exp (s * g ω)
            ≤ (-g ω) * Real.exp ((γ / 2) * g ω) :=
              mul_le_mul_of_nonneg_left hexp_le (neg_nonneg.2 hg_neg.le)
          _ = (2 / γ) * ((-(γ / 2) * g ω) * Real.exp ((γ / 2) * g ω)) := by
              field_simp
          _ ≤ (2 / γ) * (Real.exp 1)⁻¹ :=
              mul_le_mul_of_nonneg_left hu_bound (by positivity)
      exact hprod.trans (le_max_right _ _)
  have h_diff : ∀ᵐ ω ∂μ, ∀ s ∈ Ioo (γ / 2) (2 * γ),
      HasDerivAt (fun t ↦ Real.exp (t * g ω)) (g ω * Real.exp (s * g ω)) s := by
    refine ae_of_all _ fun ω s _ ↦ ?_
    simpa [mul_comm] using ((hasDerivAt_id s).mul_const (g ω)).exp
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds hF_meas hF_int hF'_meas
    h_bound (integrable_const M) h_diff).2

/-- **Derivative of the scaled centered cumulant generating function**: for a measurable function
`f` almost surely bounded above on `(Ω, μ)` and every `γ > 0`, the function
`s ↦ (log ∫ exp (s * (f - ∫ f)) dμ) / s` has derivative
`(klDiv (μ.tilted (γ * f)) μ).toReal / γ ^ 2` at `γ`. -/
theorem hasDerivAt_centeredCGF_div {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    (hb : ∃ b, ∀ᵐ ω ∂μ, f ω ≤ b) {γ : ℝ} (hγ : 0 < γ) :
    HasDerivAt
      (fun s ↦ Real.log (∫ ω, Real.exp (s * (f ω - ∫ ω', f ω' ∂μ)) ∂μ) / s)
      ((InformationTheory.klDiv (μ.tilted (fun ω ↦ γ * f ω)) μ).toReal / γ ^ 2) γ := by
  obtain ⟨b, hb_ae⟩ := hb
  let m : ℝ := ∫ ω', f ω' ∂μ
  let g : Ω → ℝ := fun ω ↦ f ω - m
  have hg_meas : Measurable g := hf.sub measurable_const
  have hg_le : ∀ᵐ ω ∂μ, g ω ≤ b - m := hb_ae.mono fun ω hω ↦ sub_le_sub_right hω m
  have hZ_deriv := hasDerivAt_mgf_of_ae_le hg_meas hg_le hγ
  have hZ_int : Integrable (fun ω ↦ Real.exp (γ * g ω)) μ :=
    (integrable_exp_and_tilted_of_ae_le (hg_meas.const_mul γ)
      (hg_le.mono fun ω hω ↦ mul_le_mul_of_nonneg_left hω hγ.le)).1
  have hZ_pos : 0 < ∫ ω, Real.exp (γ * g ω) ∂μ := integral_exp_pos hZ_int
  have hlog_deriv : HasDerivAt (fun s ↦ Real.log (∫ ω, Real.exp (s * g ω) ∂μ))
      ((∫ ω, g ω * Real.exp (γ * g ω) ∂μ) / ∫ ω, Real.exp (γ * g ω) ∂μ) γ :=
    hZ_deriv.log hZ_pos.ne'
  have hquot := hlog_deriv.div (hasDerivAt_id γ) hγ.ne'
  refine hquot.congr_deriv ?_
  congr 1
  have htilt_eq : μ.tilted (fun ω ↦ γ * g ω) = μ.tilted (fun ω ↦ γ * f ω) := by
    have hfun : (fun ω ↦ γ * g ω) = fun ω ↦ γ * f ω + (-γ * m) := by
      ext ω; dsimp only [g]; ring
    rw [hfun, tilted_add_const_eq]
  have hint_tilt : ∫ ω, g ω ∂(μ.tilted (fun ω ↦ γ * g ω)) =
      (∫ ω, g ω * Real.exp (γ * g ω) ∂μ) / ∫ ω, Real.exp (γ * g ω) ∂μ := by
    rw [integral_tilted]
    simp_rw [smul_eq_mul, div_mul_eq_mul_div, mul_comm (Real.exp _)]
    rw [integral_div]
  have hkl := toReal_klDiv_tilted_mul hg_meas ⟨b - m, hg_le⟩ hγ.le
  rw [← hint_tilt]
  rw [htilt_eq] at hkl ⊢
  simp only [id_eq, mul_one]
  linarith

/-- **Right-hand limit at `0` of the scaled centered cumulant generating function**: for an
integrable measurable function `f` almost surely bounded above on `(Ω, μ)`,
`(log ∫ exp (γ * (f - ∫ f)) dμ) / γ → 0` as `γ → 0⁺`. -/
theorem tendsto_centeredCGF_div_nhdsGT_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    (hb : ∃ b, ∀ᵐ ω ∂μ, f ω ≤ b) (hf_int : Integrable f μ) :
    Tendsto (fun γ ↦ Real.log (∫ ω, Real.exp (γ * (f ω - ∫ ω', f ω' ∂μ)) ∂μ) / γ)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨b, hb_ae⟩ := hb
  let m : ℝ := ∫ ω', f ω' ∂μ
  let g : Ω → ℝ := fun ω ↦ f ω - m
  let B : ℝ := |b - m|
  have hg_meas : Measurable g := hf.sub measurable_const
  have hg_int : Integrable g μ := hf_int.sub (integrable_const m)
  have hg_mean : ∫ ω, g ω ∂μ = 0 := by
    dsimp only [g, m]
    rw [integral_sub hf_int (integrable_const m), integral_const, probReal_univ,
      smul_eq_mul, one_mul, sub_self]
  have hg_le : ∀ᵐ ω ∂μ, g ω ≤ B :=
    hb_ae.mono fun ω hω ↦ (sub_le_sub_right hω m).trans (le_abs_self _)
  let Z : ℝ → ℝ := fun γ ↦ ∫ ω, Real.exp (γ * g ω) ∂μ
  have hslope_tend : Tendsto (fun γ ↦ (Z γ - 1) / γ) (𝓝[>] 0) (𝓝 0) := by
    have hcongr : (fun γ ↦ ∫ ω, (Real.exp (γ * g ω) - 1) / γ ∂μ) =ᶠ[𝓝[>] 0]
        fun γ ↦ (Z γ - 1) / γ := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with γ hγ
      have hZ_int : Integrable (fun ω ↦ Real.exp (γ * g ω)) μ :=
        (integrable_exp_and_tilted_of_ae_le (hg_meas.const_mul γ)
          (hg_le.mono fun ω hω ↦ mul_le_mul_of_nonneg_left hω hγ.1.le)).1
      rw [integral_div, integral_sub hZ_int (integrable_const 1), integral_const,
        probReal_univ, smul_eq_mul, one_mul]
    conv_rhs => rw [← hg_mean]
    refine (tendsto_integral_filter_of_dominated_convergence
      (fun ω ↦ Real.exp B * ‖g ω‖) ?_ ?_ (hg_int.norm.const_mul (Real.exp B)) ?_).congr' hcongr
    · filter_upwards [self_mem_nhdsWithin] with γ _
      exact ((((hg_meas.const_mul γ).exp).sub measurable_const).div_const γ).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with γ hγ
      filter_upwards [hg_le] with ω hω
      have hγ_pos : 0 < γ := hγ.1
      have hγ_lt1 : γ < 1 := hγ.2
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hγ_pos, Real.norm_eq_abs]
      rcases le_or_gt (g ω) 0 with hg_nonpos | hg_pos
      · have hexp_le1 : Real.exp (γ * g ω) ≤ 1 :=
          Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hγ_pos.le hg_nonpos)
        have h1_le_exp : 1 + γ * g ω ≤ Real.exp (γ * g ω) := by
          linarith [add_one_le_exp (γ * g ω)]
        have habs_num : |Real.exp (γ * g ω) - 1| ≤ γ * (-g ω) := by
          rw [abs_of_nonpos (by linarith)]
          linarith
        rw [div_le_iff₀ hγ_pos, abs_of_nonpos hg_nonpos]
        have h1_le_expB : 1 ≤ Real.exp B := Real.one_le_exp (abs_nonneg _)
        calc |Real.exp (γ * g ω) - 1|
            ≤ 1 * (-g ω) * γ := by linarith
          _ ≤ Real.exp B * (-g ω) * γ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right h1_le_expB (neg_nonneg.2 hg_nonpos)) hγ_pos.le
      · have hγg_pos : 0 < γ * g ω := mul_pos hγ_pos hg_pos
        have hγg_le_B : γ * g ω ≤ B := by
          calc γ * g ω ≤ 1 * g ω := mul_le_mul_of_nonneg_right hγ_lt1.le hg_pos.le
            _ = g ω := one_mul _
            _ ≤ B := hω
        have hexp_sub_le : Real.exp (γ * g ω) - 1 ≤ (γ * g ω) * Real.exp B := by
          have hinv := add_one_le_exp (-(γ * g ω))
          rw [Real.exp_neg] at hinv
          have hmul := mul_le_mul_of_nonneg_right hinv (Real.exp_pos (γ * g ω)).le
          rw [add_mul, one_mul, inv_mul_cancel₀ (Real.exp_pos _).ne'] at hmul
          have h1 : Real.exp (γ * g ω) - 1 ≤ (γ * g ω) * Real.exp (γ * g ω) := by linarith
          exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hγg_le_B) hγg_pos.le)
        have hexp_ge1 : 0 ≤ Real.exp (γ * g ω) - 1 :=
          sub_nonneg.2 (Real.one_le_exp hγg_pos.le)
        rw [abs_of_nonneg hexp_ge1, abs_of_pos hg_pos, div_le_iff₀ hγ_pos]
        linarith
    · refine ae_of_all _ fun ω ↦ ?_
      have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (t * g ω)) (g ω) 0 := by
        simpa [mul_comm] using ((hasDerivAt_id (0 : ℝ)).mul_const (g ω)).exp
      simpa [smul_eq_mul, inv_mul_eq_div] using hd.tendsto_slope_zero_right
  have hZ_tend1 : Tendsto Z (𝓝[>] 0) (𝓝 1) := by
    have heq : Z =ᶠ[𝓝[>] 0] fun γ ↦ 1 + γ * ((Z γ - 1) / γ) := by
      filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
      field_simp
      ring
    have hlim : Tendsto (fun γ ↦ 1 + γ * ((Z γ - 1) / γ)) (𝓝[>] 0) (𝓝 (1 + 0 * 0)) :=
      tendsto_const_nhds.add ((tendsto_id.mono_left nhdsWithin_le_nhds).mul hslope_tend)
    simp only [mul_zero, add_zero] at hlim
    exact hlim.congr' heq.symm
  have hlow_tend : Tendsto (fun γ ↦ ((Z γ - 1) / γ) / Z γ) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun γ ↦ ((Z γ - 1) / γ) / Z γ) (𝓝[>] 0) (𝓝 (0 / 1)) :=
      hslope_tend.div hZ_tend1 one_ne_zero
    rwa [zero_div] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tend hslope_tend ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with γ hγ
    have hZ_int : Integrable (fun ω ↦ Real.exp (γ * g ω)) μ :=
      (integrable_exp_and_tilted_of_ae_le (hg_meas.const_mul γ)
        (hg_le.mono fun ω hω ↦ mul_le_mul_of_nonneg_left hω hγ.1.le)).1
    have hZ_pos : 0 < Z γ := integral_exp_pos hZ_int
    have hlog_inv := Real.log_le_sub_one_of_pos (inv_pos.2 hZ_pos)
    rw [Real.log_inv] at hlog_inv
    have hlow : (Z γ - 1) / Z γ ≤ Real.log (Z γ) := by
      have : 1 - 1 / Z γ = (Z γ - 1) / Z γ := by field_simp
      rw [← one_div] at hlog_inv
      linarith
    rw [div_right_comm]
    exact div_le_div_of_nonneg_right hlow hγ.1.le
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with γ hγ
    have hZ_int : Integrable (fun ω ↦ Real.exp (γ * g ω)) μ :=
      (integrable_exp_and_tilted_of_ae_le (hg_meas.const_mul γ)
        (hg_le.mono fun ω hω ↦ mul_le_mul_of_nonneg_left hω hγ.1.le)).1
    have hZ_pos : 0 < Z γ := integral_exp_pos hZ_int
    exact div_le_div_of_nonneg_right (Real.log_le_sub_one_of_pos hZ_pos) hγ.1.le

private lemma continuousOn_centeredCGF_div_ext {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    (hb : ∃ b, ∀ᵐ ω ∂μ, f ω ≤ b) (hf_int : Integrable f μ) (β : ℝ) :
    ContinuousOn
      (fun s ↦ if s = 0 then 0
        else Real.log (∫ ω, Real.exp (s * (f ω - ∫ ω', f ω' ∂μ)) ∂μ) / s)
      (Icc 0 β) := by
  let ψ : ℝ → ℝ := fun s ↦ Real.log (∫ ω, Real.exp (s * (f ω - ∫ ω', f ω' ∂μ)) ∂μ)
  let F : ℝ → ℝ := fun s ↦ if s = 0 then 0 else ψ s / s
  change ContinuousOn F (Icc 0 β)
  intro s hs
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hF0 : F 0 = 0 := by simp [F]
    rw [hF0]
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.1
      (tendsto_centeredCGF_div_nhdsGT_zero hf hb hf_int) ε hε
    refine ⟨δ, hδ_pos, fun t ht hdist ↦ ?_⟩
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [F, hε]
    · have hFt : F t = ψ t / t := ite_eq_right_iff.mpr fun h0 ↦ absurd h0 ht_pos.ne'
      rw [hFt]
      exact hδ ht_pos hdist
  · have heq : F =ᶠ[𝓝 s] fun t ↦ ψ t / t := by
      filter_upwards [Ioi_mem_nhds hs_pos] with t (ht : 0 < t)
      exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 ht.ne'
    exact ((hasDerivAt_centeredCGF_div hf hb hs_pos).continuousAt.congr
      heq.symm).continuousWithinAt

/-- **Herbst integral identity**: for an integrable measurable function `f` almost surely bounded
above on a probability space `(Ω, μ)` and every `β > 0`,
`log ∫ exp (β * (f - ∫ f)) dμ = β * ∫ γ in 0..β, (klDiv (μ.tilted (γ * f)) μ).toReal / γ ^ 2`. -/
theorem log_integral_exp_sub_integral_eq_herbst {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    (hb : ∃ b, ∀ᵐ ω ∂μ, f ω ≤ b) (hf_int : Integrable f μ) {β : ℝ} (hβ : 0 < β) :
    Real.log (∫ ω, Real.exp (β * (f ω - ∫ ω', f ω' ∂μ)) ∂μ) =
      β * ∫ γ in (0 : ℝ)..β,
        (InformationTheory.klDiv (μ.tilted (fun ω ↦ γ * f ω)) μ).toReal / γ ^ 2 := by
  let ψ : ℝ → ℝ := fun s ↦ Real.log (∫ ω, Real.exp (s * (f ω - ∫ ω', f ω' ∂μ)) ∂μ)
  let F : ℝ → ℝ := fun s ↦ if s = 0 then 0 else ψ s / s
  let f' : ℝ → ℝ := fun s ↦
    (InformationTheory.klDiv (μ.tilted (fun ω ↦ s * f ω)) μ).toReal / s ^ 2
  have hderiv : ∀ s ∈ Ioo 0 β, HasDerivAt F (f' s) s := by
    intro s hs
    have heq : F =ᶠ[𝓝 s] fun t ↦ ψ t / t := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
      exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 ht.1.ne'
    exact (hasDerivAt_centeredCGF_div hf hb hs.1).congr_of_eventuallyEq heq
  have hcont : ContinuousOn F (Icc 0 β) := continuousOn_centeredCGF_div_ext hf hb hf_int β
  have hnonneg : ∀ s ∈ Ioo 0 β, 0 ≤ f' s := fun s _ ↦
    div_nonneg ENNReal.toReal_nonneg (sq_nonneg s)
  have hftc := TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg
    hβ.le hcont hderiv hnonneg
  have hF0 : F 0 = 0 := by simp [F]
  have hFβ : F β = ψ β / β := ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hβ.ne'
  rw [hF0, hFβ, sub_zero] at hftc
  rw [hftc, mul_div_cancel₀ _ hβ.ne']

/-- **Herbst–Chernoff upper-tail bound**: for an integrable measurable function `f` almost surely
bounded above on `(Ω, μ)`, every threshold `t : ℝ`, and every `β > 0`,
`(μ {ω | t ≤ f ω - ∫ f}).toReal ≤ exp (β * ∫_0^β klDiv(μ_{γ f} ‖ μ) / γ² dγ - β * t)`. -/
theorem probReal_sub_integral_ge_le_exp_herbst {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    (hb : ∃ b, ∀ᵐ ω ∂μ, f ω ≤ b) (hf_int : Integrable f μ) (t : ℝ) {β : ℝ} (hβ : 0 < β) :
    (μ {ω | t ≤ f ω - ∫ ω', f ω' ∂μ}).toReal ≤
      Real.exp (β * (∫ γ in (0 : ℝ)..β,
        (InformationTheory.klDiv (μ.tilted (fun ω ↦ γ * f ω)) μ).toReal / γ ^ 2) - β * t) := by
  obtain ⟨b, hb_ae⟩ := hb
  let m : ℝ := ∫ ω', f ω' ∂μ
  let E : Set Ω := {ω | t ≤ f ω - m}
  have hE_meas : MeasurableSet E := measurableSet_le measurable_const (hf.sub measurable_const)
  have hexp_int : Integrable (fun ω ↦ Real.exp (β * (f ω - m))) μ :=
    (integrable_exp_and_tilted_of_ae_le ((hf.sub measurable_const).const_mul β)
      (hb_ae.mono fun ω hω ↦ mul_le_mul_of_nonneg_left (sub_le_sub_right hω m) hβ.le)).1
  have hexp_pos : 0 < ∫ ω, Real.exp (β * (f ω - m)) ∂μ := integral_exp_pos hexp_int
  have hmarkov : Real.exp (β * t) * (μ E).toReal ≤ ∫ ω, Real.exp (β * (f ω - m)) ∂μ := by
    have hind : ∀ ω, E.indicator (fun _ ↦ Real.exp (β * t)) ω ≤ Real.exp (β * (f ω - m)) := by
      intro ω
      by_cases hω : ω ∈ E
      · simp only [hω, indicator_of_mem]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hω hβ.le)
      · simp only [hω, not_false_eq_true, indicator_of_notMem, (Real.exp_pos _).le]
    calc Real.exp (β * t) * (μ E).toReal
        = ∫ ω, E.indicator (fun _ ↦ Real.exp (β * t)) ω ∂μ := by
          rw [integral_indicator_const _ hE_meas, Measure.real, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω, Real.exp (β * (f ω - m)) ∂μ :=
          integral_mono ((integrable_const _).indicator hE_meas) hexp_int hind
  have hherbst := log_integral_exp_sub_integral_eq_herbst hf ⟨b, hb_ae⟩ hf_int hβ
  have hmgf : ∫ ω, Real.exp (β * (f ω - m)) ∂μ =
      Real.exp (β * ∫ γ in (0 : ℝ)..β,
        (InformationTheory.klDiv (μ.tilted (fun ω ↦ γ * f ω)) μ).toReal / γ ^ 2) := by
    rw [← Real.exp_log hexp_pos, hherbst]
  rw [hmgf] at hmarkov
  rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, mul_comm _ (Real.exp (β * t))⁻¹]
  exact (le_inv_mul_iff₀ (Real.exp_pos (β * t))).2 hmarkov

/-- **Infimum form of the Herbst–Chernoff upper-tail bound**: taking the infimum over all
`β ∈ Ioi (0 : ℝ)` bounds `(μ {ω | t ≤ f ω - ∫ f}).toReal`. -/
theorem probReal_sub_integral_ge_le_iInf_exp_herbst {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    (hb : ∃ b, ∀ᵐ ω ∂μ, f ω ≤ b) (hf_int : Integrable f μ) (t : ℝ) :
    (μ {ω | t ≤ f ω - ∫ ω', f ω' ∂μ}).toReal ≤
      ⨅ β : Ioi (0 : ℝ),
        Real.exp (β.1 * (∫ γ in (0 : ℝ)..β.1,
          (InformationTheory.klDiv (μ.tilted (fun ω ↦ γ * f ω)) μ).toReal / γ ^ 2) -
          β.1 * t) := by
  have : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, zero_lt_one⟩⟩
  exact le_ciInf fun β ↦ probReal_sub_integral_ge_le_exp_herbst hf hb hf_int t β.2

end Herbst

/-! ### Forward KL Tensorization via Subadditivity of Entropy -/

section ForwardKLTensorization

private lemma measurable_update_coord {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (x : Fin n → 𝒳) (k : Fin n) : Measurable (fun z ↦ Function.update x k z) := by
  refine Measurable.of_eval fun i ↦ ?_
  by_cases hik : i = k
  · subst hik; simp only [Function.update_self]; exact measurable_id
  · simpa only [Function.update_of_ne hik] using measurable_const

private lemma abs_mul_log_le_of_nonneg_of_le {u M : ℝ} (hu : 0 ≤ u) (hM1 : 1 ≤ M) (huM : u ≤ M) :
    |u * Real.log u| ≤ max (Real.exp 1)⁻¹ (M * Real.log M) := by
  have hlow := neg_inv_exp_one_le_mul_log hu
  have hup : u * Real.log u ≤ M * Real.log M := by
    rcases le_or_gt u 1 with hu1 | hu1
    · exact (mul_nonpos_of_nonneg_of_nonpos hu (Real.log_nonpos hu hu1)).trans
        (mul_nonneg (by linarith) (Real.log_nonneg hM1))
    · exact mul_le_mul huM (Real.log_le_log (lt_trans zero_lt_one hu1) huM)
        (Real.log_nonneg hu1.le) (by linarith)
  exact abs_le.2 ⟨by linarith [le_max_left (Real.exp 1)⁻¹ (M * Real.log M)],
    hup.trans (le_max_right _ _)⟩

private lemma integrable_and_integral_entropy_update_tilted_eq {n : ℕ} {𝒳 : Type*}
    [MeasurableSpace 𝒳] (P : Fin n → Measure 𝒳) [∀ i, IsProbabilityMeasure (P i)]
    {h' : (Fin n → 𝒳) → ℝ} (hh'_meas : Measurable h') {B : ℝ} (hh'_le : ∀ x, h' x ≤ B)
    (i : Fin n) :
    let μ := Measure.pi P
    let g := fun x ↦ Real.exp (h' x) / ∫ y, Real.exp (h' y) ∂μ
    let K' := fun x ↦ (InformationTheory.klDiv
      ((P i).tilted fun z ↦ h' (Function.update x i z)) (P i)).toReal
    Integrable K' (μ.tilted h') ∧
      ∫ x, (P i).entropy (fun z ↦ g (Function.update x i z)) ∂μ =
        ∫ x, K' x ∂(μ.tilted h') := by
  intro μ g K'
  have heh' : Integrable (fun x ↦ Real.exp (h' x)) μ :=
    Integrable.of_bound hh'_meas.exp.aestronglyMeasurable (Real.exp B) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.2 (hh'_le x))
  let Z : ℝ := ∫ y, Real.exp (h' y) ∂μ
  have hZ_pos : 0 < Z := integral_exp_pos heh'
  have hg_meas : Measurable g := hh'_meas.exp.div_const Z
  have hg_pos : ∀ x, 0 < g x := fun _ ↦ div_pos (Real.exp_pos _) hZ_pos
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ (hg_pos x).le
  have hg_le : ∀ x, g x ≤ Real.exp B / Z :=
    fun x ↦ div_le_div_of_nonneg_right (Real.exp_le_exp.2 (hh'_le x)) hZ_pos.le
  have hg_int : Integrable g μ := heh'.div_const Z
  let M : ℝ := max 1 (Real.exp B / Z)
  have hglog_bd : ∀ x, |g x * Real.log (g x)| ≤ max (Real.exp 1)⁻¹ (M * Real.log M) := fun x ↦
    abs_mul_log_le_of_nonneg_of_le (hg_nn x) (le_max_left _ _) ((hg_le x).trans (le_max_right _ _))
  have hglog_int : Integrable (fun x ↦ g x * Real.log (g x)) μ :=
    Integrable.of_bound (hg_meas.mul hg_meas.log).aestronglyMeasurable _
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hglog_bd x)
  have hgi_int : ∀ x, Integrable (fun z ↦ g (Function.update x i z)) (P i) := fun x ↦
    Integrable.of_bound (hg_meas.comp (measurable_update_coord x i)).aestronglyMeasurable
      (Real.exp B / Z) (ae_of_all _ fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (hg_pos _)]; exact hg_le _)
  have hZi_pos : ∀ x, 0 < ∫ z, g (Function.update x i z) ∂(P i) := fun x ↦
    (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ ↦ hg_nn _) (hgi_int x)).2
      (by rw [Function.support_eq_univ (fun _ ↦ (hg_pos _).ne'), measure_univ]; exact one_pos)
  have hslice_ent : ∀ x, (P i).entropy (fun z ↦ g (Function.update x i z)) =
      (∫ z, g (Function.update x i z) ∂(P i)) * K' x := fun x ↦ by
    have hgilog_int : Integrable
        (fun z ↦ g (Function.update x i z) * Real.log (g (Function.update x i z))) (P i) :=
      Integrable.of_bound
        ((hg_meas.mul hg_meas.log).comp (measurable_update_coord x i)).aestronglyMeasurable _
        (ae_of_all _ fun _ ↦ by rw [Real.norm_eq_abs]; exact hglog_bd _)
    have hbridge := Measure.ofReal_entropy_eq_mul_klDiv_withDensity
      (ae_of_all _ fun _ ↦ hg_nn _) (hgi_int x) hgilog_int (hZi_pos x)
    have hwd : ((P i).withDensity fun z ↦
        ENNReal.ofReal (g (Function.update x i z) / ∫ w, g (Function.update x i w) ∂(P i))) =
        (P i).tilted (fun z ↦ h' (Function.update x i z)) := by
      rw [Measure.tilted]; refine withDensity_congr_ae (ae_of_all _ fun z ↦ ?_)
      dsimp only [g, Z]; rw [integral_div, div_div_div_cancel_right₀ hZ_pos.ne']
    rw [hwd] at hbridge
    have htoReal := congrArg ENNReal.toReal hbridge
    rwa [ENNReal.toReal_ofReal (Measure.entropy_nonneg (ae_of_all _ fun _ ↦ hg_nn _)
      (hgi_int x) hgilog_int), ENNReal.toReal_mul, ENNReal.toReal_ofReal (hZi_pos x).le] at htoReal
  have hK'_upd : ∀ x z, K' (Function.update x i z) = K' x := fun x z ↦ by
    dsimp only [K']; simp only [Function.update_idem]
  have hK'_meas : Measurable K' := by
    have hm1 := (hg_meas.mul hg_meas.log).comp (measurable_update' (a := i))
    have hm2 := hg_meas.comp (measurable_update' (a := i))
    have hent_m : Measurable (fun x ↦ (P i).entropy (fun z ↦ g (Function.update x i z))) := by
      simp_rw [Measure.entropy_def]
      exact hm1.stronglyMeasurable.integral_prod_right'.measurable.sub
        (continuous_mul_log.measurable.comp hm2.stronglyMeasurable.integral_prod_right'.measurable)
    have hK'_eq : K' = fun x ↦ ((P i).entropy (fun z ↦ g (Function.update x i z))) /
        ∫ z, g (Function.update x i z) ∂(P i) := by
      ext x; rw [hslice_ent x, mul_div_cancel_left₀ _ (hZi_pos x).ne']
    rw [hK'_eq]; exact hent_m.div hm2.stronglyMeasurable.integral_prod_right'.measurable
  have hent_int := Measure.integrable_entropy_update_pi P hg_nn hg_int hglog_int i
  have hmp := TauCeti.measurePreserving_update_prod_pi P i
  have hlin_eq : ∫⁻ x, ENNReal.ofReal (g x * K' x) ∂μ =
      ∫⁻ x, ENNReal.ofReal ((P i).entropy (fun z ↦ g (Function.update x i z))) ∂μ := by
    rw [← hmp.lintegral_comp (f := fun x ↦ ENNReal.ofReal (g x * K' x))
        ((hg_meas.mul hK'_meas).ennreal_ofReal),
      lintegral_prod
        (fun q : (Fin n → 𝒳) × 𝒳 ↦
          ENNReal.ofReal (g (Function.update q.1 i q.2) * K' (Function.update q.1 i q.2)))
        (((hg_meas.mul hK'_meas).ennreal_ofReal).comp hmp.measurable).aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    simp only [hK'_upd x, hslice_ent x]
    rw [ENNReal.ofReal_mul' ENNReal.toReal_nonneg,
      ofReal_integral_eq_lintegral_ofReal (hgi_int x) (ae_of_all _ fun _ ↦ hg_nn _),
      lintegral_congr fun y ↦ ENNReal.ofReal_mul' (p := g (Function.update x i y))
        ENNReal.toReal_nonneg,
      lintegral_mul_const (f := fun y ↦ ENNReal.ofReal (g (Function.update x i y)))
        _ ((hg_meas.comp (measurable_update_coord x i)).ennreal_ofReal)]
  have hgK'_int : Integrable (fun x ↦ g x * K' x) μ := by
    refine (lintegral_ofReal_ne_top_iff_integrable (hg_meas.mul hK'_meas).aestronglyMeasurable
      (ae_of_all _ fun x ↦ mul_nonneg (hg_nn x) ENNReal.toReal_nonneg)).1 ?_
    have hent_nn_ae : 0 ≤ᵐ[μ] fun x ↦ (P i).entropy (fun z ↦ g (Function.update x i z)) :=
      ae_of_all _ fun x ↦ by
        dsimp only [Pi.zero_apply]; rw [hslice_ent x]
        exact mul_nonneg (integral_nonneg fun _ ↦ hg_nn _) ENNReal.toReal_nonneg
    change ∫⁻ x, ENNReal.ofReal (g x * K' x) ∂μ ≠ ⊤
    rw [hlin_eq, ← ofReal_integral_eq_lintegral_ofReal hent_int hent_nn_ae]
    exact ENNReal.ofReal_ne_top
  have hK'_tilt_int : Integrable K' (μ.tilted h') := by
    rw [integrable_tilted_iff heh']
    exact (hgK'_int.const_mul Z).congr (ae_of_all _ fun x ↦ by
      change Z * (Real.exp (h' x) / Z * K' x) = Real.exp (h' x) • K' x
      rw [smul_eq_mul]; field_simp)
  refine ⟨hK'_tilt_int, ?_⟩
  have hint_gK' : ∫ x, (P i).entropy (fun z ↦ g (Function.update x i z)) ∂μ =
      ∫ x, g x * K' x ∂μ := by
    rw [← TauCeti.integral_integral_update_pi P i hgK'_int]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [hK'_upd x, integral_mul_const, hslice_ent x]
  rw [hint_gK', integral_tilted]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only [g]; rw [smul_eq_mul])

/-- **Forward KL tensorization on product probability spaces**: for `μ = Measure.pi P` and any
measurable `h : (Fin n → 𝒳) → ℝ` almost surely bounded above, the forward tilted KL divergence
`(klDiv (μ.tilted h) μ).toReal` is bounded above by the `μ.tilted h`-expectation of the sum of
single-coordinate tilted KL divergences. -/
theorem toReal_klDiv_tilted_pi_le {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) [∀ i, IsProbabilityMeasure (P i)]
    {h : (Fin n → 𝒳) → ℝ} (hh : Measurable h)
    (hb : ∃ B, ∀ᵐ x ∂(Measure.pi P), h x ≤ B) :
    (InformationTheory.klDiv ((Measure.pi P).tilted h) (Measure.pi P)).toReal ≤
      ∫ x, (∑ i : Fin n,
        (InformationTheory.klDiv
          ((P i).tilted fun z ↦ h (Function.update x i z)) (P i)).toReal)
        ∂((Measure.pi P).tilted h) := by
  let μ := Measure.pi P
  obtain ⟨B, hB⟩ := hb
  let h' : (Fin n → 𝒳) → ℝ := fun x ↦ min (h x) B
  have hh'_meas : Measurable h' := hh.min measurable_const
  have hh'_ae : h' =ᵐ[μ] h := hB.mono fun x hx ↦ min_eq_left hx
  have hh'_le : ∀ x, h' x ≤ B := fun _ ↦ min_le_right _ _
  have heh' : Integrable (fun x ↦ Real.exp (h' x)) μ :=
    Integrable.of_bound hh'_meas.exp.aestronglyMeasurable (Real.exp B) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.2 (hh'_le x))
  let Z : ℝ := ∫ x, Real.exp (h' x) ∂μ
  have hZ_pos : 0 < Z := integral_exp_pos heh'
  let g : (Fin n → 𝒳) → ℝ := fun x ↦ Real.exp (h' x) / Z
  have hg_meas : Measurable g := hh'_meas.exp.div_const Z
  have hg_nn : ∀ x, 0 ≤ g x := fun _ ↦ div_nonneg (Real.exp_pos _).le hZ_pos.le
  have hg_le : ∀ x, g x ≤ Real.exp B / Z :=
    fun x ↦ div_le_div_of_nonneg_right (Real.exp_le_exp.2 (hh'_le x)) hZ_pos.le
  have hg_int : Integrable g μ := heh'.div_const Z
  have hg_int1 : ∫ x, g x ∂μ = 1 := by dsimp only [g]; rw [integral_div, div_self hZ_pos.ne']
  let M : ℝ := max 1 (Real.exp B / Z)
  have hglog_int : Integrable (fun x ↦ g x * Real.log (g x)) μ :=
    Integrable.of_bound (hg_meas.mul hg_meas.log).aestronglyMeasurable
      (max (Real.exp 1)⁻¹ (M * Real.log M)) (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]
        exact abs_mul_log_le_of_nonneg_of_le (hg_nn x) (le_max_left _ _)
          ((hg_le x).trans (le_max_right _ _)))
  have htilt_eq : μ.tilted h = μ.withDensity (fun x ↦ ENNReal.ofReal (g x)) := by
    rw [← tilted_congr hh'_ae, Measure.tilted]
  have hlhs : (InformationTheory.klDiv (μ.tilted h) μ).toReal = μ.entropy g := by
    rw [htilt_eq,
      Measure.klDiv_withDensity_eq_ofReal_entropy (ae_of_all _ hg_nn) hg_int hglog_int hg_int1,
      ENNReal.toReal_ofReal (Measure.entropy_nonneg (ae_of_all _ hg_nn) hg_int hglog_int)]
  let K : Fin n → (Fin n → 𝒳) → ℝ := fun i x ↦
    (InformationTheory.klDiv ((P i).tilted fun z ↦ h (Function.update x i z)) (P i)).toReal
  have hterm_eq : ∀ i : Fin n, Integrable (K i) (μ.tilted h) ∧
      ∫ x, (P i).entropy (fun z ↦ g (Function.update x i z)) ∂μ = ∫ x, K i x ∂(μ.tilted h) := by
    intro i
    obtain ⟨hK'_int, hint_eq⟩ :=
      integrable_and_integral_entropy_update_tilted_eq P hh'_meas hh'_le i
    have hmp := TauCeti.measurePreserving_update_prod_pi P i
    have hS : MeasurableSet
        {q : (Fin n → 𝒳) × 𝒳 | h' (Function.update q.1 i q.2) = h (Function.update q.1 i q.2)} :=
      measurableSet_eq_fun (hh'_meas.comp measurable_update') (hh.comp measurable_update')
    have hK'_ae_K : (fun x ↦ (InformationTheory.klDiv
        ((P i).tilted fun z ↦ h' (Function.update x i z)) (P i)).toReal) =ᵐ[μ] K i := by
      filter_upwards [(Measure.ae_prod_iff_ae_ae hS).1
        (hmp.quasiMeasurePreserving.tendsto_ae.eventually hh'_ae)] with x hx
      dsimp only [K]; rw [tilted_congr hx]
    have htilt_h'_h : μ.tilted h' = μ.tilted h := tilted_congr hh'_ae
    have hK'_ae_tilt := (tilted_absolutelyContinuous μ h).ae_eq hK'_ae_K
    rw [htilt_h'_h] at hK'_int hint_eq
    exact ⟨hK'_int.congr hK'_ae_tilt, hint_eq.trans (integral_congr_ae hK'_ae_tilt)⟩
  rw [hlhs]
  refine (Measure.entropy_pi_le P hg_nn hg_int hglog_int).trans_eq ?_
  calc ∑ i : Fin n, ∫ x, (P i).entropy (fun z ↦ g (Function.update x i z)) ∂μ
      = ∑ i : Fin n, ∫ x, K i x ∂(μ.tilted h) := Finset.sum_congr rfl fun i _ ↦ (hterm_eq i).2
    _ = ∫ x, (∑ i : Fin n, K i x) ∂(μ.tilted h) :=
        (integral_finsetSum _ fun i _ ↦ (hterm_eq i).1).symm

end ForwardKLTensorization

/-! ### Forward Conditional KL Bound and Weaker Herbst Tail Bound -/

section ForwardKLHeavyTail

/-- **Scalar power bound for `x - log (1 + x)`**: for `x ≥ 0` and `1 < p ≤ 2`,
`x - log (1 + x) ≤ x ^ p / p`. -/
theorem sub_log_one_add_le_rpow_div {x p : ℝ} (hx : 0 ≤ x) (hp1 : 1 < p) (hp2 : p ≤ 2) :
    x - Real.log (1 + x) ≤ x ^ p / p := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp1
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [Real.zero_rpow hp0.ne']
  · let φ : ℝ → ℝ := fun u ↦ u ^ p / p - u + Real.log (1 + u)
    let φ' : ℝ → ℝ := fun u ↦ u ^ (p - 1) - 1 + (1 + u)⁻¹
    have hφ0 : φ 0 = 0 := by simp [φ, Real.zero_rpow hp0.ne']
    have hcont : ContinuousOn φ (Icc 0 x) := by
      refine (((Real.continuous_rpow_const hp0.le).div_const p).sub continuous_id).continuousOn.add
        ?_
      exact ContinuousOn.log (continuous_const.add continuous_id).continuousOn
        fun u hu ↦ by dsimp; linarith [hu.1]
    have hderiv : ∀ u ∈ Ioo 0 x, HasDerivAt φ (φ' u) u := fun u hu ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ t ^ p / p) (u ^ (p - 1)) u := by
        simpa [mul_div_cancel_left₀ _ hp0.ne'] using
          (Real.hasDerivAt_rpow_const (p := p) (Or.inl hu.1.ne')).div_const p
      have h2 := h1.sub (hasDerivAt_id u)
      have h3 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 + u)⁻¹ u := by
        simpa using ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)).log
          (by dsimp; linarith [hu.1])
      exact (h2.add h3).congr_of_eventuallyEq (EventuallyEq.of_eq (by ext t; simp [φ]))
    obtain ⟨c, ⟨hc0, _⟩, hc_slope⟩ := exists_hasDerivAt_eq_slope φ φ' hx_pos hcont hderiv
    have hφ'_nn : 0 ≤ φ' c := by
      have hc1_pos : 0 < 1 + c := by linarith
      have hrew : φ' c = c ^ (p - 1) - c / (1 + c) := by
        dsimp only [φ']; field_simp; ring
      rw [hrew, sub_nonneg]
      rcases le_or_gt c 1 with hc_le1 | hc_gt1
      · have hpow : c ≤ c ^ (p - 1) := by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_ge hc0 hc_le1 (by linarith : p - 1 ≤ 1)
        exact (div_le_self hc0.le (by linarith)).trans hpow
      · have hpow : 1 ≤ c ^ (p - 1) := Real.one_le_rpow hc_gt1.le (by linarith)
        exact (div_lt_one hc1_pos |>.2 (by linarith)).le.trans hpow
    rw [hφ0, sub_zero, sub_zero, eq_div_iff hx_pos.ne'] at hc_slope
    have hφx_nn : 0 ≤ φ x := by nlinarith
    dsimp only [φ] at hφx_nn
    linarith

/-- **Coordinatewise forward tilted KL bound**: under `1 < p ≤ 2` and
`mcdiarmidVarianceENN P f p < ⊤`, for every `γ ≥ 0` and coordinate `i`, almost everywhere under
`Measure.pi P` we have
`(klDiv ((P i).tilted (fun z ↦ γ * f (update x i z))) (P i)).toReal ≤
(γ ^ p / p) * condGapMoment P f p i x`. -/
theorem toReal_klDiv_condTilted_ae_le_condGapMoment
    {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Fin n → Measure 𝒳}
    [∀ j, IsProbabilityMeasure (P j)] {f : (Fin n → 𝒳) → ℝ} (hf : Measurable f)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hV : mcdiarmidVarianceENN P f p < ⊤)
    {γ : ℝ} (hγ : 0 ≤ γ) (i : Fin n) :
    ∀ᵐ x ∂(Measure.pi P),
      (InformationTheory.klDiv
        ((P i).tilted fun z ↦ γ * f (Function.update x i z)) (P i)).toReal ≤
        γ ^ p / p * condGapMoment P f p i x := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp1
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · refine ae_of_all _ fun x ↦ ?_
    simp [Real.zero_rpow hp0.ne']
  · have hf_int := integrable_of_mcdiarmidVarianceENN_lt_top hf hp1 hV
    have hslice_f_int : ∀ᵐ x ∂(Measure.pi P),
        Integrable (fun z ↦ f (Function.update x i z)) (P i) :=
      (TauCeti.measurePreserving_update_prod_pi P i).integrable_comp_of_integrable
        hf_int |>.prod_right_ae
    have htop := coordEssSup_lt_top_ae hp1 hV i
    have hmom_lt := condGapMomentENN_lt_top_ae hV i
    have hmom_eq := condGapMoment_ae_eq_condCoordExpectation hf hp1 hV i
    filter_upwards [hslice_f_int, htop, hmom_lt, hmom_eq] with x _ hx_top hx_mom_lt hx_mom_eq
    let s : ℝ := coordEssSupReal P f i x
    let g : 𝒳 → ℝ := fun z ↦ coordGap P f i (Function.update x i z)
    have hg_eq : ∀ z, g z = s - f (Function.update x i z) := fun z ↦ by
      simp only [g, s, coordGap_def, coordEssSupReal_update_self]
    have hg_meas : Measurable g := (measurable_coordGap P hf i).comp (measurable_update_coord x i)
    have hg_nn : ∀ᵐ z ∂(P i), 0 ≤ g z := by
      filter_upwards [ae_le_coordEssSupReal hx_top] with z hz
      rw [hg_eq]; exact sub_nonneg.2 hz
    have hgp_int : Integrable (fun z ↦ g z ^ p) (P i) := by
      refine ⟨(hg_meas.pow_const p).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      have hbot : coordEssSup P f i x ≠ ⊥ := (bot_lt_coordEssSup f i x).ne'
      have hcoe : ((s : ℝ) : EReal) = coordEssSup P f i x := EReal.coe_toReal hx_top.ne hbot
      have hae_enorm : (fun z ↦ ‖g z ^ p‖ₑ) =ᵐ[P i]
          fun z ↦ (coordGapENN P f i (Function.update x i z)) ^ p := by
        filter_upwards [hg_nn] with z hz
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg hz p),
          ← ENNReal.ofReal_rpow_of_nonneg hz hp0.le]
        congr 1
        rw [coordGapENN_def, coordEssSup_update_self, hg_eq, ← hcoe, ← EReal.coe_sub,
          EReal.real_coe_toENNReal]
      rw [lintegral_congr_ae hae_enorm]
      exact hx_mom_lt
    let u : 𝒳 → ℝ := fun z ↦ γ * g z
    have hu_meas : Measurable u := hg_meas.const_mul γ
    have hu_nn : ∀ᵐ z ∂(P i), 0 ≤ u z := hg_nn.mono fun z hz ↦ mul_nonneg hγ_pos.le hz
    have htilt_shift : (P i).tilted (fun z ↦ γ * f (Function.update x i z)) =
        (P i).tilted (fun z ↦ -u z) := by
      have hfun : (fun z ↦ γ * f (Function.update x i z)) = fun z ↦ -u z + γ * s := by
        ext z; dsimp only [u]; rw [hg_eq z]; ring
      rw [hfun, tilted_add_const_eq]
    rw [htilt_shift]
    have hneg_le : ∀ᵐ z ∂(P i), -u z ≤ (0 : ℝ) := hu_nn.mono fun z hz ↦ neg_nonpos.2 hz
    have hdv := donskerVaradhan_tilted_attainment_of_ae_le (f := fun z ↦ -u z) hu_meas.neg hneg_le
    obtain ⟨hZu_int, hut_int, _⟩ :=
      integrable_exp_and_tilted_of_ae_le (h := fun z ↦ -u z) hu_meas.neg hneg_le
    let Zu : ℝ := ∫ z, Real.exp (-u z) ∂(P i)
    have hZu_pos : 0 < Zu := integral_exp_pos hZu_int
    have hu_exp_int : Integrable (fun z ↦ u z * Real.exp (-u z)) (P i) := by
      rw [integrable_tilted_iff hZu_int] at hut_int
      exact hut_int.neg.congr (ae_of_all _ fun z ↦ by simp [smul_eq_mul, mul_comm])
    have hint_neg_u : ∫ z, (-u z) ∂((P i).tilted (fun z ↦ -u z)) =
        -(∫ z, u z * Real.exp (-u z) ∂(P i)) / Zu := by
      rw [integral_tilted]
      simp_rw [smul_eq_mul, mul_neg, div_mul_eq_mul_div, mul_comm (Real.exp _) (u _), neg_div]
      rw [integral_neg, integral_div]
    let A : ℝ := (∫ z, u z * Real.exp (-u z) ∂(P i)) / Zu
    have hA_nn : 0 ≤ A := div_nonneg
      (integral_nonneg_of_ae (hu_nn.mono fun z hz ↦ mul_nonneg hz (Real.exp_pos _).le)) hZu_pos.le
    have hkl_eq : (InformationTheory.klDiv ((P i).tilted (fun z ↦ -u z)) (P i)).toReal =
        -A - Real.log Zu := by
      have hdv' : ∫ z, (-u z) ∂((P i).tilted (fun z ↦ -u z)) -
          (InformationTheory.klDiv ((P i).tilted (fun z ↦ -u z)) (P i)).toReal =
          Real.log Zu := hdv
      rw [hint_neg_u, neg_div] at hdv'
      change _ = -((∫ z, u z * Real.exp (-u z) ∂(P i)) / Zu) - Real.log Zu
      linarith
    let W : ℝ := ∫ z, (1 + u z) * Real.exp (-u z) ∂(P i)
    have hy_int : Integrable (fun z ↦ (1 + u z) * Real.exp (-u z)) (P i) := by
      have : (fun z ↦ (1 + u z) * Real.exp (-u z)) =
          fun z ↦ Real.exp (-u z) + u z * Real.exp (-u z) := by ext z; ring
      rw [this]
      exact hZu_int.add hu_exp_int
    have hW_eq : (1 + A) * Zu = W := by
      dsimp only [A, W]
      have h1A : (1 + (∫ z, u z * Real.exp (-u z) ∂(P i)) / Zu) * Zu =
          Zu + ∫ z, u z * Real.exp (-u z) ∂(P i) := by field_simp
      rw [h1A, ← integral_add hZu_int hu_exp_int]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; ring)
    have hW_pos : 0 < W := by
      rw [← hW_eq]
      exact mul_pos (by linarith) hZu_pos
    have hstep1 : -A - Real.log Zu ≤ -Real.log W := by
      have hlog1A : Real.log (1 + A) ≤ A := by
        simpa using Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + A)
      have hlog_mul : Real.log W = Real.log (1 + A) + Real.log Zu := by
        rw [← hW_eq, Real.log_mul (by linarith) hZu_pos.ne']
      linarith
    have hup_int : Integrable (fun z ↦ γ ^ p / p * g z ^ p) (P i) :=
      hgp_int.const_mul (γ ^ p / p)
    have h_tangent : ∀ᵐ z ∂(P i),
        -Real.log W ≤ γ ^ p / p * g z ^ p + ((1 + u z) * Real.exp (-u z) / W - 1) := by
      filter_upwards [hu_nn, hg_nn] with z huz hgz
      have hyz_pos : 0 < (1 + u z) * Real.exp (-u z) :=
        mul_pos (by linarith) (Real.exp_pos _)
      have hlog_div := Real.log_le_sub_one_of_pos (div_pos hyz_pos hW_pos)
      rw [Real.log_div hyz_pos.ne' hW_pos.ne',
        Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp] at hlog_div
      have hsc := sub_log_one_add_le_rpow_div huz hp1 hp2
      have hupow : u z ^ p / p = γ ^ p / p * g z ^ p := by
        dsimp only [u]
        rw [Real.mul_rpow hγ_pos.le hgz, mul_div_right_comm]
      linarith
    have hrhs_int : Integrable
        (fun z ↦ γ ^ p / p * g z ^ p + ((1 + u z) * Real.exp (-u z) / W - 1)) (P i) :=
      hup_int.add ((hy_int.div_const W).sub (integrable_const 1))
    have hint_le := integral_mono_ae (integrable_const (-Real.log W)) hrhs_int h_tangent
    have hadd := integral_add hup_int ((hy_int.div_const W).sub (integrable_const (1 : ℝ)))
    have hsub := integral_sub (hy_int.div_const W) (integrable_const (1 : ℝ))
    dsimp only [Pi.add_apply, Pi.sub_apply] at hadd hsub
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul, hadd, hsub,
      integral_div, div_self hW_pos.ne', integral_const, probReal_univ, smul_eq_mul, one_mul,
      sub_self, add_zero, integral_const_mul] at hint_le
    have hgp_eq_mom : ∫ z, g z ^ p ∂(P i) = condGapMoment P f p i x := by
      rw [hx_mom_eq, condCoordExpectation_apply]
    rw [hgp_eq_mom] at hint_le
    exact hkl_eq.trans_le (hstep1.trans hint_le)

/-- **Global forward tilted KL bound on product spaces**: under `1 < p ≤ 2` and
`mcdiarmidVarianceENN P f p < ⊤`, for every `γ ≥ 0`,
`(klDiv ((Measure.pi P).tilted (γ * f)) (Measure.pi P)).toReal ≤
(γ ^ p / p) * mcdiarmidVariance P f p`. -/
theorem toReal_klDiv_tilted_pi_le_mcdiarmidVariance
    {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Fin n → Measure 𝒳}
    [∀ j, IsProbabilityMeasure (P j)] {f : (Fin n → 𝒳) → ℝ} (hf : Measurable f)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hV : mcdiarmidVarianceENN P f p < ⊤)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    (InformationTheory.klDiv
      ((Measure.pi P).tilted (fun x ↦ γ * f x)) (Measure.pi P)).toReal ≤
      γ ^ p / p * mcdiarmidVariance P f p := by
  let μ := Measure.pi P
  obtain ⟨b, hb⟩ := ae_le_const_of_mcdiarmidVarianceENN_lt_top hf hp1 hV
  have hle : ∀ᵐ x ∂μ, γ * f x ≤ γ * b :=
    hb.mono fun x hx ↦ mul_le_mul_of_nonneg_left hx hγ
  have hten := toReal_klDiv_tilted_pi_le P (hf.const_mul γ) ⟨γ * b, hle⟩
  have heh : Integrable (fun x ↦ Real.exp (γ * f x)) μ :=
    (integrable_exp_and_tilted_of_ae_le (hf.const_mul γ) hle).1
  have hprob : IsProbabilityMeasure (μ.tilted (fun x ↦ γ * f x)) :=
    isProbabilityMeasure_tilted heh
  have hae_μ : ∀ᵐ x ∂μ,
      (∑ i : Fin n,
        (InformationTheory.klDiv
          ((P i).tilted fun z ↦ γ * f (Function.update x i z)) (P i)).toReal) ≤
      γ ^ p / p * mcdiarmidVariance P f p := by
    filter_upwards [ae_all_iff.2 fun i ↦
        toReal_klDiv_condTilted_ae_le_condGapMoment hf hp1 hp2 hV hγ i,
      sum_condGapMoment_ae_le_mcdiarmidVariance hV] with x hx_i hx_sum
    calc ∑ i : Fin n,
          (InformationTheory.klDiv
            ((P i).tilted fun z ↦ γ * f (Function.update x i z)) (P i)).toReal
        ≤ ∑ i : Fin n, (γ ^ p / p * condGapMoment P f p i x) :=
          Finset.sum_le_sum fun i _ ↦ hx_i i
      _ = γ ^ p / p * ∑ i : Fin n, condGapMoment P f p i x := (Finset.mul_sum _ _ _).symm
      _ ≤ γ ^ p / p * mcdiarmidVariance P f p :=
          mul_le_mul_of_nonneg_left hx_sum
            (div_nonneg (Real.rpow_nonneg hγ p) (lt_trans zero_lt_one hp1).le)
  have hae_tilt := (tilted_absolutelyContinuous μ (fun x ↦ γ * f x)).ae_le hae_μ
  refine hten.trans ?_
  by_cases hint : Integrable
      (fun x ↦ ∑ i : Fin n,
        (InformationTheory.klDiv
          ((P i).tilted fun z ↦ γ * f (Function.update x i z)) (P i)).toReal)
      (μ.tilted (fun x ↦ γ * f x))
  · calc ∫ x, (∑ i : Fin n,
          (InformationTheory.klDiv
            ((P i).tilted fun z ↦ γ * f (Function.update x i z)) (P i)).toReal)
          ∂(μ.tilted (fun x ↦ γ * f x))
        ≤ ∫ _, (γ ^ p / p * mcdiarmidVariance P f p) ∂(μ.tilted (fun x ↦ γ * f x)) :=
          integral_mono_ae hint (integrable_const _) hae_tilt
      _ = γ ^ p / p * mcdiarmidVariance P f p := by
          rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  · rw [integral_undef hint]
    exact mul_nonneg (div_nonneg (Real.rpow_nonneg hγ p) (lt_trans zero_lt_one hp1).le)
      (mcdiarmidVariance_nonneg P f p)

/-- **Herbst integral bound under forward KL tensorization**: under `1 < p ≤ 2` and
`mcdiarmidVarianceENN P f p < ⊤`, for every `β > 0`,
`β * ∫ γ in 0..β, (klDiv ((Measure.pi P).tilted (γ * f)) (Measure.pi P)).toReal / γ ^ 2 ≤
mcdiarmidVariance P f p * β ^ p / (p * (p - 1))`. -/
theorem herbst_integral_klDiv_le_mcdiarmidVariance
    {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Fin n → Measure 𝒳}
    [∀ j, IsProbabilityMeasure (P j)] {f : (Fin n → 𝒳) → ℝ} (hf : Measurable f)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hV : mcdiarmidVarianceENN P f p < ⊤)
    {β : ℝ} (hβ : 0 < β) :
    β * (∫ γ in (0 : ℝ)..β,
      (InformationTheory.klDiv
        ((Measure.pi P).tilted (fun x ↦ γ * f x)) (Measure.pi P)).toReal / γ ^ 2) ≤
      mcdiarmidVariance P f p * β ^ p / (p * (p - 1)) := by
  let μ := Measure.pi P
  let V : ℝ := mcdiarmidVariance P f p
  have hp0 : 0 < p := lt_trans zero_lt_one hp1
  have hp_sub : 0 < p - 1 := sub_pos.2 hp1
  have hV_nn : 0 ≤ V := mcdiarmidVariance_nonneg P f p
  obtain ⟨b, hb⟩ := ae_le_const_of_mcdiarmidVarianceENN_lt_top hf hp1 hV
  have hf_int := integrable_of_mcdiarmidVarianceENN_lt_top hf hp1 hV
  let ψ : ℝ → ℝ := fun s ↦ Real.log (∫ x, Real.exp (s * (f x - ∫ y, f y ∂μ)) ∂μ)
  let F : ℝ → ℝ := fun s ↦ if s = 0 then 0 else ψ s / s
  let lhs : ℝ → ℝ := fun γ ↦
    (InformationTheory.klDiv (μ.tilted (fun x ↦ γ * f x)) μ).toReal / γ ^ 2
  let G : ℝ → ℝ := fun γ ↦ V / (p * (p - 1)) * γ ^ (p - 1)
  let rhs : ℝ → ℝ := fun γ ↦ V / p * γ ^ (p - 2)
  have hF_deriv : ∀ s ∈ Ioo 0 β, HasDerivAt F (lhs s) s := by
    intro s hs
    have heq : F =ᶠ[𝓝 s] fun t ↦ ψ t / t := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
      exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 ht.1.ne'
    exact (hasDerivAt_centeredCGF_div hf ⟨b, hb⟩ hs.1).congr_of_eventuallyEq heq
  have hF_cont : ContinuousOn F (Icc 0 β) :=
    continuousOn_centeredCGF_div_ext hf ⟨b, hb⟩ hf_int β
  have hlhs_ii : IntervalIntegrable lhs volume 0 β :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hβ.le).2
      (_root_.intervalIntegral.integrableOn_deriv_of_nonneg hF_cont hF_deriv
        (fun s _ ↦ div_nonneg ENNReal.toReal_nonneg (sq_nonneg s)))
  have hG_cont : ContinuousOn G (Icc 0 β) :=
    ((Real.continuous_rpow_const hp_sub.le).const_mul (V / (p * (p - 1)))).continuousOn
  have hG_deriv : ∀ γ ∈ Ioo 0 β, HasDerivAt G (rhs γ) γ := by
    intro γ hγ
    have hpow := (Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hγ.1.ne')).const_mul
      (V / (p * (p - 1)))
    refine hpow.congr_deriv ?_
    dsimp only [rhs]
    have hexp : p - 1 - 1 = p - 2 := by ring
    rw [hexp]
    field_simp
  have hrhs_nn : ∀ γ ∈ Ioo 0 β, 0 ≤ rhs γ := fun γ hγ ↦
    mul_nonneg (div_nonneg hV_nn hp0.le) (Real.rpow_nonneg hγ.1.le _)
  have hrhs_ii : IntervalIntegrable rhs volume 0 β :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hβ.le).2
      (_root_.intervalIntegral.integrableOn_deriv_of_nonneg hG_cont hG_deriv hrhs_nn)
  have hmono : ∫ γ in (0 : ℝ)..β, lhs γ ≤ ∫ γ in (0 : ℝ)..β, rhs γ := by
    refine intervalIntegral.integral_mono_ae_restrict hβ.le hlhs_ii hrhs_ii ?_
    change ∀ᵐ γ ∂(volume.restrict (Icc 0 β)), lhs γ ≤ rhs γ
    have hae_ne0 : ∀ᵐ γ ∂volume, γ ≠ (0 : ℝ) := by rw [ae_iff]; simp
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hae_ne0] with γ hγ_ne hγ_mem
    have hγ_pos : 0 < γ := lt_of_le_of_ne hγ_mem.1 (Ne.symm hγ_ne)
    dsimp only [lhs, rhs]
    have hkl := toReal_klDiv_tilted_pi_le_mcdiarmidVariance hf hp1 hp2 hV hγ_pos.le
    calc (InformationTheory.klDiv (μ.tilted (fun x ↦ γ * f x)) μ).toReal / γ ^ 2
        ≤ (γ ^ p / p * V) / γ ^ 2 := div_le_div_of_nonneg_right hkl (sq_nonneg γ)
      _ = V / p * (γ ^ p / γ ^ (2 : ℝ)) := by rw [Real.rpow_two]; ring
      _ = V / p * γ ^ (p - 2) := by rw [← Real.rpow_sub hγ_pos]
  have hrhs_val : ∫ γ in (0 : ℝ)..β, rhs γ = V / (p * (p - 1)) * β ^ (p - 1) := by
    rw [TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg
      hβ.le hG_cont hG_deriv hrhs_nn]
    simp [G, Real.zero_rpow hp_sub.ne']
  calc β * ∫ γ in (0 : ℝ)..β, lhs γ
      ≤ β * (V / (p * (p - 1)) * β ^ (p - 1)) := mul_le_mul_of_nonneg_left
          (hmono.trans_eq hrhs_val) hβ.le
    _ = V * (β * β ^ (p - 1)) / (p * (p - 1)) := by ring
    _ = V * β ^ p / (p * (p - 1)) := by
        rw [mul_comm β (β ^ (p - 1)), ← Real.rpow_add_one hβ.ne']
        ring_nf

/-- **Forward-KL heavy-tailed upper-tail bound**: optimizing the Herbst–Chernoff inequality under
forward KL tensorization yields
`((Measure.pi P) {x | t ≤ f x - ∫ f}).toReal ≤
exp (-(p - 1) / p * (((p - 1) / V) ^ (1 / (p - 1)) * t ^ (p / (p - 1))))`. -/
theorem probReal_sub_integral_ge_le_exp_forwardKL
    {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Fin n → Measure 𝒳}
    [∀ j, IsProbabilityMeasure (P j)] {f : (Fin n → 𝒳) → ℝ} (hf : Measurable f)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hV_pos : 0 < mcdiarmidVarianceENN P f p) (hV : mcdiarmidVarianceENN P f p < ⊤)
    {t : ℝ} (ht : 0 < t) :
    ((Measure.pi P) {x | t ≤ f x - ∫ y, f y ∂(Measure.pi P)}).toReal ≤
      Real.exp (-(p - 1) / p *
        (((p - 1) / mcdiarmidVariance P f p) ^ (1 / (p - 1)) * t ^ (p / (p - 1)))) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp1
  have hp_sub : 0 < p - 1 := sub_pos.2 hp1
  let V : ℝ := mcdiarmidVariance P f p
  have hV_real_pos : 0 < V := ENNReal.toReal_pos hV_pos.ne' hV.ne
  obtain ⟨b, hb⟩ := ae_le_const_of_mcdiarmidVarianceENN_lt_top hf hp1 hV
  have hf_int := integrable_of_mcdiarmidVarianceENN_lt_top hf hp1 hV
  let V' : ℝ := V / (p - 1)
  have hV'_pos : 0 < V' := div_pos hV_real_pos hp_sub
  let β : ℝ := (t / V') ^ (1 / (p - 1))
  have hβ_pos : 0 < β := Real.rpow_pos_of_pos (div_pos ht hV'_pos) _
  have hherbst_ch := probReal_sub_integral_ge_le_exp_herbst hf ⟨b, hb⟩ hf_int t hβ_pos
  have hint_le := herbst_integral_klDiv_le_mcdiarmidVariance hf hp1 hp2 hV hβ_pos
  refine (hherbst_ch.trans (Real.exp_le_exp.2 (sub_le_sub_right hint_le (β * t)))).trans_eq ?_
  congr 1
  have hr_pos : 0 < t / V' := div_pos ht hV'_pos
  have hexp_add : 1 / (p - 1) + 1 = p / (p - 1) := by field_simp; ring
  have hβt : β * t = V' * (t / V') ^ (p / (p - 1)) := by
    calc β * t = V' * ((t / V') ^ (1 / (p - 1)) * (t / V')) := by
          dsimp only [β]; field_simp
      _ = V' * (t / V') ^ (1 / (p - 1) + 1) := by rw [Real.rpow_add_one hr_pos.ne']
      _ = V' * (t / V') ^ (p / (p - 1)) := by rw [hexp_add]
  have hβp : β ^ p = (t / V') ^ (p / (p - 1)) := by
    dsimp only [β]; rw [← Real.rpow_mul hr_pos.le]; congr 1; ring
  have hV'_ratio : V' * (t / V') ^ (p / (p - 1)) =
      ((p - 1) / V) ^ (1 / (p - 1)) * t ^ (p / (p - 1)) := by
    rw [Real.div_rpow ht.le hV'_pos.le, ← hexp_add, Real.rpow_add_one hV'_pos.ne']
    have hinv : ((p - 1) / V) ^ (1 / (p - 1)) = (V' ^ (1 / (p - 1)))⁻¹ := by
      dsimp only [V']
      rw [← inv_div V (p - 1), Real.inv_rpow hV'_pos.le]
    rw [hinv]
    have hV'pow_ne : V' ^ (1 / (p - 1)) ≠ 0 := (Real.rpow_pos_of_pos hV'_pos _).ne'
    field_simp
  have hrew : V * β ^ p / (p * (p - 1)) = V' * β ^ p / p := by
    dsimp only [V']; field_simp
  rw [hrew, hβp, hβt, hV'_ratio]
  field_simp
  ring

/-- **Strict superiority of reverse-KL over forward-KL concentration for `1 < p < 2`**: for every
`1 < p < 2`, `V > 0`, and `t > 0`, the reverse-KL exponential bound is strictly smaller than the
forward-KL Herbst exponential bound. -/
theorem reverseKL_exp_bound_lt_forwardKL_exp_bound
    {p V t : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (hV : 0 < V) (ht : 0 < t) :
    Real.exp (-(p - 1) / p * (t ^ (p / (p - 1)) / V ^ (1 / (p - 1)))) <
      Real.exp (-(p - 1) / p * (((p - 1) / V) ^ (1 / (p - 1)) * t ^ (p / (p - 1)))) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp1
  have hp_sub : 0 < p - 1 := sub_pos.2 hp1
  have hp_sub_lt1 : p - 1 < 1 := by linarith
  have hpow_lt1 : (p - 1) ^ (1 / (p - 1)) < 1 :=
    Real.rpow_lt_one hp_sub.le hp_sub_lt1 (one_div_pos.2 hp_sub)
  have hVpow_pos : 0 < V ^ (1 / (p - 1)) := Real.rpow_pos_of_pos hV _
  have htpow_pos : 0 < t ^ (p / (p - 1)) := Real.rpow_pos_of_pos ht _
  have hdiv_rpow : ((p - 1) / V) ^ (1 / (p - 1)) =
      (p - 1) ^ (1 / (p - 1)) / V ^ (1 / (p - 1)) :=
    Real.div_rpow hp_sub.le hV.le _
  rw [Real.exp_lt_exp, hdiv_rpow]
  have h1 : (p - 1) ^ (1 / (p - 1)) / V ^ (1 / (p - 1)) * t ^ (p / (p - 1)) <
      t ^ (p / (p - 1)) / V ^ (1 / (p - 1)) := by
    calc (p - 1) ^ (1 / (p - 1)) / V ^ (1 / (p - 1)) * t ^ (p / (p - 1))
        = (p - 1) ^ (1 / (p - 1)) * (t ^ (p / (p - 1)) / V ^ (1 / (p - 1))) := by ring
      _ < 1 * (t ^ (p / (p - 1)) / V ^ (1 / (p - 1))) :=
          mul_lt_mul_of_pos_right hpow_lt1 (div_pos htpow_pos hVpow_pos)
      _ = t ^ (p / (p - 1)) / V ^ (1 / (p - 1)) := one_mul _
  have hcoef_neg : -(p - 1) / p < 0 := by
    rw [neg_div, neg_lt_zero]
    exact div_pos hp_sub hp0
  exact mul_lt_mul_of_neg_left h1 hcoef_neg

end ForwardKLHeavyTail

/-! ### Impossibility of the Constant `C_p = (p - 1) / p` -/

section Impossibility

/-- **Herbst constant-matching criterion**: for `1 < p`, `V ≠ 0`, and `β > 0`, integrating a
global KL bound `C * γ ^ p * V` against `1 / γ ^ 2` in the Herbst formula yields
`C / (p - 1) * V * β ^ p`, which matches `(1 / p) * V * β ^ p` if and only if
`C = (p - 1) / p`. -/
theorem herbst_constant_iff_eq_sub_one_div {p C V β : ℝ} (hp1 : 1 < p) (hV : V ≠ 0)
    (hβ : 0 < β) :
    β * (∫ γ in (0 : ℝ)..β, (C * γ ^ p * V) / γ ^ 2) =
        C / (p - 1) * V * β ^ p ∧
      (β * (∫ γ in (0 : ℝ)..β, (C * γ ^ p * V) / γ ^ 2) = 1 / p * V * β ^ p ↔
        C = (p - 1) / p) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp1
  have hp_sub : 0 < p - 1 := sub_pos.2 hp1
  have hβp_ne : β ^ p ≠ 0 := (Real.rpow_pos_of_pos hβ p).ne'
  let G : ℝ → ℝ := fun γ ↦ C * V / (p - 1) * γ ^ (p - 1)
  let g : ℝ → ℝ := fun γ ↦ C * V * γ ^ (p - 2)
  have hG_cont : ContinuousOn G (Icc 0 β) :=
    ((Real.continuous_rpow_const hp_sub.le).const_mul (C * V / (p - 1))).continuousOn
  have hG_deriv : ∀ γ ∈ Ioo 0 β, HasDerivAt G (g γ) γ := by
    intro γ hγ
    have hd := (Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hγ.1.ne')).const_mul
      (C * V / (p - 1))
    refine hd.congr_deriv ?_
    dsimp only [g]
    have hexp : p - 1 - 1 = p - 2 := by ring
    rw [hexp]
    field_simp
  have hg_ii : IntervalIntegrable g volume 0 β := by
    let G0 : ℝ → ℝ := fun γ ↦ γ ^ (p - 1) / (p - 1)
    let g0 : ℝ → ℝ := fun γ ↦ γ ^ (p - 2)
    have hG0_cont : ContinuousOn G0 (Icc 0 β) :=
      ((Real.continuous_rpow_const hp_sub.le).div_const (p - 1)).continuousOn
    have hG0_deriv : ∀ γ ∈ Ioo 0 β, HasDerivAt G0 (g0 γ) γ := fun γ hγ ↦ by
      have hd := (Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hγ.1.ne')).div_const (p - 1)
      refine hd.congr_deriv ?_
      dsimp only [g0]
      have hexp : p - 1 - 1 = p - 2 := by ring
      rw [hexp]; field_simp
    have hg0_ii : IntervalIntegrable g0 volume 0 β :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hβ.le).2
        (_root_.intervalIntegral.integrableOn_deriv_of_nonneg hG0_cont hG0_deriv
          (fun γ hγ ↦ Real.rpow_nonneg hγ.1.le _))
    exact hg0_ii.const_mul (C * V)
  have hint_congr : ∫ γ in (0 : ℝ)..β, (C * γ ^ p * V) / γ ^ 2 = ∫ γ in (0 : ℝ)..β, g γ := by
    refine intervalIntegral.integral_congr_ae ?_
    have h0_null : ∀ᵐ γ ∂volume, γ ≠ (0 : ℝ) := by
      rw [ae_iff]; simp
    filter_upwards [h0_null] with γ hγ_ne hγ_mem
    rw [uIoc_of_le hβ.le] at hγ_mem
    have hγ_pos : 0 < γ := hγ_mem.1
    dsimp only [g]
    calc (C * γ ^ p * V) / γ ^ 2
        = C * V * (γ ^ p / γ ^ (2 : ℝ)) := by rw [Real.rpow_two]; ring
      _ = C * V * γ ^ (p - 2) := by rw [← Real.rpow_sub hγ_pos]
  have hint_val : β * (∫ γ in (0 : ℝ)..β, (C * γ ^ p * V) / γ ^ 2) =
      C / (p - 1) * V * β ^ p := by
    rw [hint_congr,
      _root_.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hβ.le hG_cont hG_deriv hg_ii]
    simp only [G, Real.zero_rpow hp_sub.ne', mul_zero, sub_zero]
    calc β * (C * V / (p - 1) * β ^ (p - 1))
        = C / (p - 1) * V * (β ^ (p - 1) * β) := by ring
      _ = C / (p - 1) * V * β ^ p := by
          rw [← Real.rpow_add_one hβ.ne']
          ring_nf
  refine ⟨hint_val, ?_⟩
  rw [hint_val]
  constructor
  · intro heq
    have h1 : C / (p - 1) = 1 / p := by
      apply mul_right_cancel₀ hV
      apply mul_right_cancel₀ hβp_ne
      exact heq
    rw [div_eq_div_iff hp_sub.ne' hp0.ne'] at h1
    rw [eq_div_iff hp0.ne']
    linarith
  · rintro rfl
    field_simp

/-- The explicit two-point probability measure `e⁻¹⁰ δ_0 + (1 - e⁻¹⁰) δ_{10}` on `ℝ` witnessing
the failure of `C_p = (p - 1) / p` at `p = 6 / 5`. -/
noncomputable def twoPointCounterexampleMeasure : Measure ℝ :=
  ENNReal.ofReal (Real.exp (-10)) • Measure.dirac (0 : ℝ) +
    ENNReal.ofReal (1 - Real.exp (-10)) • Measure.dirac (10 : ℝ)

/-- Unfolding lemma for `twoPointCounterexampleMeasure`. -/
theorem twoPointCounterexampleMeasure_def :
    twoPointCounterexampleMeasure =
      ENNReal.ofReal (Real.exp (-10)) • Measure.dirac (0 : ℝ) +
        ENNReal.ofReal (1 - Real.exp (-10)) • Measure.dirac (10 : ℝ) := by
  rfl

/-- Pointwise evaluation of `twoPointCounterexampleMeasure` on a set `s`. -/
@[simp]
theorem twoPointCounterexampleMeasure_apply (s : Set ℝ) :
    twoPointCounterexampleMeasure s =
      ENNReal.ofReal (Real.exp (-10)) * Measure.dirac (0 : ℝ) s +
        ENNReal.ofReal (1 - Real.exp (-10)) * Measure.dirac (10 : ℝ) s := by
  simp [twoPointCounterexampleMeasure_def]

/-- `twoPointCounterexampleMeasure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureTwoPointCounterexample :
    IsProbabilityMeasure twoPointCounterexampleMeasure := ⟨by
  have hexp_lt1 : Real.exp (-10) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  simp only [twoPointCounterexampleMeasure_apply, MeasurableSet.univ, Measure.dirac_apply',
    mem_univ, indicator_of_mem, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add (Real.exp_pos (-10)).le (by linarith)]
  norm_num⟩

/-- `twoPointCounterexampleMeasure` is almost surely nonnegative (supported on `{0, 10}`). -/
theorem twoPointCounterexampleMeasure_ae_nonneg :
    ∀ᵐ z ∂twoPointCounterexampleMeasure, 0 ≤ z := by
  rw [ae_iff]
  have hsub : {z : ℝ | ¬ (0 ≤ z)} = Iio (0 : ℝ) := by ext z; simp
  rw [hsub, twoPointCounterexampleMeasure_apply,
    Measure.dirac_apply' _ measurableSet_Iio,
    Measure.dirac_apply' _ measurableSet_Iio]
  norm_num

private lemma integrable_twoPointCounterexampleMeasure (g : ℝ → ℝ) :
    Integrable g twoPointCounterexampleMeasure := by
  rw [twoPointCounterexampleMeasure_def]
  exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

/-- Closed-form expectation under `twoPointCounterexampleMeasure`. -/
theorem integral_twoPointCounterexampleMeasure (g : ℝ → ℝ) :
    ∫ z, g z ∂twoPointCounterexampleMeasure =
      Real.exp (-10) * g 0 + (1 - Real.exp (-10)) * g 10 := by
  have hexp_lt1 : Real.exp (-10) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have h1 : Integrable g (ENNReal.ofReal (Real.exp (-10)) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable g (ENNReal.ofReal (1 - Real.exp (-10)) • Measure.dirac (10 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [twoPointCounterexampleMeasure_def, integral_add_measure h1 h2,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal (Real.exp_pos (-10)).le,
    ENNReal.toReal_ofReal (by linarith)]

/-- Exact forward tilted KL evaluation and strict lower bound `> 5 - log 2 > 4` for
`twoPointCounterexampleMeasure` tilted by `z ↦ -z`. -/
theorem toReal_klDiv_twoPointCounterexample_gt_four :
    (InformationTheory.klDiv
        (twoPointCounterexampleMeasure.tilted (fun z ↦ -z))
        twoPointCounterexampleMeasure).toReal =
      10 / (2 - Real.exp (-10)) - Real.log (2 - Real.exp (-10)) ∧
    5 - Real.log 2 <
      (InformationTheory.klDiv
        (twoPointCounterexampleMeasure.tilted (fun z ↦ -z))
        twoPointCounterexampleMeasure).toReal ∧
    4 <
      (InformationTheory.klDiv
        (twoPointCounterexampleMeasure.tilted (fun z ↦ -z))
        twoPointCounterexampleMeasure).toReal := by
  let μ₀ := twoPointCounterexampleMeasure
  have hexp_pos : 0 < Real.exp (-10) := Real.exp_pos (-10)
  have hexp_lt1 : Real.exp (-10) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have hden_pos : 0 < 2 - Real.exp (-10) := by linarith
  have hneg_le : ∀ᵐ z ∂μ₀, -z ≤ (0 : ℝ) := by
    rw [ae_iff]
    have hsub : {z : ℝ | ¬ (-z ≤ 0)} = Iio (0 : ℝ) := by ext z; simp
    rw [hsub, twoPointCounterexampleMeasure_apply,
      Measure.dirac_apply' _ measurableSet_Iio,
      Measure.dirac_apply' _ measurableSet_Iio]
    norm_num
  have hkl_form := toReal_klDiv_tilted_mul (μ := μ₀) (f := fun z ↦ -z) (γ := 1)
    measurable_id.neg ⟨0, hneg_le⟩ zero_le_one
  simp only [one_mul] at hkl_form
  have hZ : ∫ z, Real.exp (-z) ∂μ₀ = Real.exp (-10) * (2 - Real.exp (-10)) := by
    rw [integral_twoPointCounterexampleMeasure]
    simp only [neg_zero, Real.exp_zero]
    ring
  have hmean : ∫ z, (-z) ∂(μ₀.tilted (fun z ↦ -z)) =
      -10 * (1 - Real.exp (-10)) / (2 - Real.exp (-10)) := by
    rw [integral_tilted]
    simp_rw [smul_eq_mul]
    rw [integral_twoPointCounterexampleMeasure, hZ]
    simp only [neg_zero, Real.exp_zero, mul_zero, zero_add]
    field_simp
  have hval : (InformationTheory.klDiv (μ₀.tilted (fun z ↦ -z)) μ₀).toReal =
      10 / (2 - Real.exp (-10)) - Real.log (2 - Real.exp (-10)) := by
    rw [hkl_form, hmean, hZ, Real.log_mul hexp_pos.ne' hden_pos.ne', Real.log_exp]
    field_simp
    ring
  have hgt_5log2 : 5 - Real.log 2 < 10 / (2 - Real.exp (-10)) - Real.log (2 - Real.exp (-10)) := by
    have hdiv_gt5 : 5 < 10 / (2 - Real.exp (-10)) := by
      rw [lt_div_iff₀ hden_pos]
      linarith
    have hlog_lt : Real.log (2 - Real.exp (-10)) < Real.log 2 :=
      Real.log_lt_log hden_pos (by linarith)
    linarith
  have hlog2_lt1 : Real.log 2 < 1 := by
    have h2_lt_e : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    simpa only [Real.log_exp] using Real.log_lt_log zero_lt_two h2_lt_e
  exact ⟨hval, hval ▸ hgt_5log2, hval ▸ by linarith⟩

/-- Exact evaluation and strict upper bound `< 10 / 3` for `((p - 1) / p) * ∫ z ^ p dμ₀` at
`p = 6 / 5`. -/
theorem scaled_moment_twoPointCounterexample_lt_ten_thirds :
    ((6 / 5 : ℝ) - 1) / (6 / 5) *
        (∫ z, z ^ ((6 : ℝ) / 5) ∂twoPointCounterexampleMeasure) =
      (1 / 6) * (1 - Real.exp (-10)) * (10 : ℝ) ^ ((6 : ℝ) / 5) ∧
    ((6 / 5 : ℝ) - 1) / (6 / 5) *
        (∫ z, z ^ ((6 : ℝ) / 5) ∂twoPointCounterexampleMeasure) < 10 / 3 := by
  have hexp_pos : 0 < Real.exp (-10) := Real.exp_pos (-10)
  have hexp_lt1 : Real.exp (-10) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have hval : ((6 / 5 : ℝ) - 1) / (6 / 5) *
      (∫ z, z ^ ((6 : ℝ) / 5) ∂twoPointCounterexampleMeasure) =
      (1 / 6) * (1 - Real.exp (-10)) * (10 : ℝ) ^ ((6 : ℝ) / 5) := by
    rw [integral_twoPointCounterexampleMeasure, Real.zero_rpow (by norm_num)]
    ring
  have h10_lt_20 : (10 : ℝ) ^ ((6 : ℝ) / 5) < 20 := by
    by_contra! hge
    have hpow5 : (20 : ℝ) ^ 5 ≤ ((10 : ℝ) ^ ((6 : ℝ) / 5)) ^ 5 :=
      pow_le_pow_left₀ (by norm_num) hge 5
    have hrpow5 : ((10 : ℝ) ^ ((6 : ℝ) / 5)) ^ 5 = (10 : ℝ) ^ 6 := by
      rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hrpow5] at hpow5
    norm_num at hpow5
  have hpos_pow : 0 < (10 : ℝ) ^ ((6 : ℝ) / 5) := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨hval, hval ▸ ?_⟩
  have h1 : (1 - Real.exp (-10)) * (10 : ℝ) ^ ((6 : ℝ) / 5) < 1 * 20 :=
    mul_lt_mul'' (by linarith) h10_lt_20 (by linarith) hpos_pow.le
  linarith

/-- On `Fin 1 → ℝ` with nonnegative marginal law `twoPointCounterexampleMeasure`, observable
`f x = -x 0`, and exponent `p = 6 / 5`, `P 0` is almost surely nonnegative, `mcdiarmidVarianceENN`
is finite, `coordGap` equals `x 0`, `mcdiarmidVariance` equals `(1 - e⁻¹⁰) * 10 ^ (6 / 5)`, and at
`γ = 1` the forward conditional KL divergence strictly exceeds
`((p - 1) / p) * condGapMoment`. -/
theorem twoPointCounterexample_refutes_sharp_forwardKL :
    let P : Fin 1 → Measure ℝ := fun _ ↦ twoPointCounterexampleMeasure
    let f : (Fin 1 → ℝ) → ℝ := fun x ↦ -x 0
    let p : ℝ := 6 / 5
    (∀ i, ∀ᵐ z ∂(P i), 0 ≤ z) ∧
      mcdiarmidVarianceENN P f p < ⊤ ∧
      (∀ x : Fin 1 → ℝ, coordGap P f 0 x = x 0) ∧
      mcdiarmidVariance P f p = (1 - Real.exp (-10)) * (10 : ℝ) ^ ((6 : ℝ) / 5) ∧
      ∀ x : Fin 1 → ℝ,
        (p - 1) / p * condGapMoment P f p 0 x <
          (InformationTheory.klDiv
            ((P 0).tilted (fun z ↦ f (Function.update x 0 z))) (P 0)).toReal := by
  intro P f p
  have hexp_pos : 0 < Real.exp (-10) := Real.exp_pos (-10)
  have hexp_lt1 : Real.exp (-10) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have hess : ∀ x : Fin 1 → ℝ, coordEssSup P f 0 x = (0 : EReal) := by
    intro x
    have hupd : (fun z : ℝ ↦ (f (Function.update x 0 z) : EReal)) =
        fun z : ℝ ↦ ((-z : ℝ) : EReal) := by
      ext z; simp [f]
    rw [coordEssSup_def, hupd]
    refine le_antisymm ?_ ?_
    · refine essSup_le_of_ae_le (0 : EReal) ?_
      change ∀ᵐ z ∂twoPointCounterexampleMeasure, ((-z : ℝ) : EReal) ≤ ((0 : ℝ) : EReal)
      rw [ae_iff]
      have hset : {z : ℝ | ¬ (((-z : ℝ) : EReal) ≤ ((0 : ℝ) : EReal))} = Iio (0 : ℝ) := by
        ext z; simp
      rw [hset, twoPointCounterexampleMeasure_apply,
        Measure.dirac_apply' _ measurableSet_Iio,
        Measure.dirac_apply' _ measurableSet_Iio]
      norm_num
    · by_contra! hlt
      have hae_lt : ∀ᵐ z ∂twoPointCounterexampleMeasure,
          ((-z : ℝ) : EReal) < ((0 : ℝ) : EReal) := ae_lt_of_essSup_lt hlt
      have hnull := ae_iff.1 hae_lt
      have hset : {z : ℝ | ¬ (((-z : ℝ) : EReal) < ((0 : ℝ) : EReal))} = Iic (0 : ℝ) := by
        ext z; simp
      rw [hset, twoPointCounterexampleMeasure_apply,
        Measure.dirac_apply' _ measurableSet_Iic,
        indicator_of_mem (le_rfl : (0 : ℝ) ∈ Iic 0), Pi.one_apply, mul_one] at hnull
      exact (ENNReal.ofReal_pos.2 hexp_pos).ne' (add_eq_zero.1 hnull).1
  have hgap : ∀ x : Fin 1 → ℝ, coordGap P f 0 x = x 0 := by
    intro x
    rw [coordGap_def, coordEssSupReal_def, hess x]
    simp [f]
  have hgapENN : ∀ (x : Fin 1 → ℝ) (z : ℝ), 0 ≤ z →
      coordGapENN P f 0 (Function.update x 0 z) = ENNReal.ofReal z := by
    intro x z _
    rw [coordGapENN_def, coordEssSup_update_self, hess x]
    have hfz : f (Function.update x 0 z) = -z := by simp [f]
    rw [hfz, ← EReal.coe_zero, ← EReal.coe_sub, sub_neg_eq_add, zero_add,
      EReal.real_coe_toENNReal]
  let c : ℝ := (1 - Real.exp (-10)) * (10 : ℝ) ^ ((6 : ℝ) / 5)
  have hc_nn : 0 ≤ c :=
    mul_nonneg (by linarith) (Real.rpow_nonneg (by norm_num) _)
  have hmomENN : ∀ x : Fin 1 → ℝ, condGapMomentENN P f p 0 x = ENNReal.ofReal c := by
    intro x
    rw [condGapMomentENN_def]
    change ∫⁻ z, (coordGapENN P f 0 (Function.update x 0 z)) ^ p ∂twoPointCounterexampleMeasure =
      ENNReal.ofReal c
    rw [twoPointCounterexampleMeasure_def, lintegral_add_measure, lintegral_smul_measure,
      lintegral_smul_measure, lintegral_dirac, lintegral_dirac,
      hgapENN x 0 le_rfl, hgapENN x 10 (by norm_num),
      ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos (by norm_num [p]),
      smul_zero, zero_add, smul_eq_mul,
      ENNReal.ofReal_rpow_of_nonneg (show (0 : ℝ) ≤ 10 by norm_num)
        (by norm_num : (0 : ℝ) ≤ p),
      ← ENNReal.ofReal_mul (by linarith)]
  have hV_enn : mcdiarmidVarianceENN P f p = ENNReal.ofReal c := by
    rw [mcdiarmidVarianceENN_def]
    have hsum : (fun x : Fin 1 → ℝ ↦ ∑ k : Fin 1, condGapMomentENN P f p k x) =
        fun _ ↦ ENNReal.ofReal c := by
      ext x; rw [Fin.sum_univ_one, hmomENN x]
    rw [hsum, essSup_const _ (IsProbabilityMeasure.ne_zero (Measure.pi P))]
  have hV_real : mcdiarmidVariance P f p = c := by
    rw [mcdiarmidVariance_def, hV_enn, ENNReal.toReal_ofReal hc_nn]
  refine ⟨fun _ ↦ twoPointCounterexampleMeasure_ae_nonneg,
    hV_enn ▸ ENNReal.ofReal_lt_top, hgap, hV_real, fun x ↦ ?_⟩
  have hmom_real : condGapMoment P f p 0 x = c := by
    rw [condGapMoment_def, hmomENN x, ENNReal.toReal_ofReal hc_nn]
  have hupd_f : (fun z : ℝ ↦ f (Function.update x 0 z)) = fun z ↦ -z := by
    ext z; simp [f]
  rw [hmom_real, hupd_f]
  have hkl_gt := toReal_klDiv_twoPointCounterexample_gt_four.2.2
  obtain ⟨hmom_eq, hmom_lt⟩ := scaled_moment_twoPointCounterexample_lt_ten_thirds
  have hlhs_eq : (p - 1) / p * c = (1 / 6) * (1 - Real.exp (-10)) * (10 : ℝ) ^ ((6 : ℝ) / 5) := by
    dsimp only [p, c]; ring
  rw [hmom_eq] at hmom_lt
  rw [hlhs_eq]
  exact hmom_lt.trans (lt_trans (by norm_num : (10 : ℝ) / 3 < 4) hkl_gt)

/-- **Uniform impossibility of `C_p = (p - 1) / p` in forward conditional KL bounds**: there does
not exist a uniform conditional forward KL bound with constant `(p - 1) / p` across all
`p ∈ (1, 2]` and nonnegative product-space random variables with `mcdiarmidVarianceENN P f p < ⊤`.
-/
theorem not_forall_condTilted_klDiv_le_sub_one_div_mul_condGapMoment :
    ¬ (∀ (p : ℝ), 1 < p → p ≤ 2 →
      ∀ (n : ℕ) (P : Fin n → Measure ℝ),
        (∀ i, IsProbabilityMeasure (P i)) →
        (∀ i, ∀ᵐ z ∂(P i), 0 ≤ z) →
        ∀ (f : (Fin n → ℝ) → ℝ),
          Measurable f → mcdiarmidVarianceENN P f p < ⊤ →
          ∀ (γ : ℝ), 0 ≤ γ → ∀ (i : Fin n),
            ∀ᵐ x ∂(Measure.pi P),
              (InformationTheory.klDiv
                ((P i).tilted fun z ↦ γ * f (Function.update x i z)) (P i)).toReal ≤
                (p - 1) / p * γ ^ p * condGapMoment P f p i x) := by
  intro hall
  obtain ⟨hP_nn, hV_lt, _, _, hrefute⟩ := twoPointCounterexample_refutes_sharp_forwardKL
  let P : Fin 1 → Measure ℝ := fun _ ↦ twoPointCounterexampleMeasure
  let f : (Fin 1 → ℝ) → ℝ := fun x ↦ -x 0
  have hf_meas : Measurable f := (measurable_pi_apply 0).neg
  have hae := hall (6 / 5) (by norm_num) (by norm_num) 1 P
    (fun _ ↦ instIsProbabilityMeasureTwoPointCounterexample) hP_nn f hf_meas hV_lt
    1 zero_le_one 0
  obtain ⟨x, hx⟩ := hae.exists
  simp only [one_mul, mul_one, Real.one_rpow, P, f] at hx
  exact not_le_of_gt (hrefute x) hx

end Impossibility

end Papers.arxiv_2610_21103
