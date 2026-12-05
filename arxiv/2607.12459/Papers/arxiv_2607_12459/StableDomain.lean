module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Luca Avena, Diego Garlaschelli, Rajat Subhra Hazra, Frank den Hollander, "Renormalisation of
   Inhomogeneous Random Graphs", arXiv:2607.12459 (v1, 2026-07-14),
   https://arxiv.org/abs/2607.12459. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.CDF
public import Papers.arxiv_2607_12459.StableAttraction

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf

/-!
# One-Sided Stable Domain of Attraction and Uniform Block-Weight Estimates

This module formalizes the one-sided stable domain-of-attraction limit for rescaled heavy-tailed
block sums and block-power weights, together with uniform polynomial upper-tail lower bounds and
uniform negative moments under a polynomial lower-tail condition near zero, for `arXiv:2607.12459v1`
(`RIHRG-final-14072026.tex`, Section 3.4 and Appendix A), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_12459.tendsto_charFun_rescaledBlockSumLaw`,
  `Papers.arxiv_2607_12459.tendsto_rescaledBlockSumLaw`,
  `Papers.arxiv_2607_12459.tendsto_cdf_rescaledBlockSumLaw`: characteristic-function, weak, and
  cumulative-distribution-function convergence of `rescaledBlockSumLaw ν γ k` to
  `scaledPosStableMeasure A γ` for positive probability laws `ν` with `HasPowerLawTail ν A γ`
  (`0 < A`, `0 < γ < 1`).
* `Papers.arxiv_2607_12459.tendsto_rescaledBlockPowerLaw`,
  `Papers.arxiv_2607_12459.tendsto_cdf_rescaledBlockPowerLaw`: weak and pointwise CDF convergence
  of `rescaledBlockPowerLaw μ β (α / β) m ℓ` to `scaledPosStableMeasure A (α / β)` (`0 < α < β`,
  `2 ≤ m`).
* `Papers.arxiv_2607_12459.exists_lower_bound_tail_rescaledBlockSumLaw`,
  `Papers.arxiv_2607_12459.exists_lower_bound_tail_rescaledBlockPowerLaw`: uniform polynomial
  lower bound on the upper tails of `rescaledBlockSumLaw` and `rescaledBlockPowerLaw`.
* `Papers.arxiv_2607_12459.eventually_integrable_and_integral_rpow_neg_rescaledBlockSumLaw`,
  `Papers.arxiv_2607_12459.eventually_integrable_and_integral_rpow_neg_rescaledBlockPowerLaw`:
  atomlessness at `0`, integrability of `x ↦ x ^ (-r)` (`r > 0`), and uniform `O(1)` bound on
  negative moments of `rescaledBlockSumLaw` and `rescaledBlockPowerLaw` under `HasPolyLowerTail`.

## Source correspondence

* `RIHRG-final-14072026.tex` Section 3.4 (L1025–1036) and Appendix A (L1399–1412, L1446–1448).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2607_12459

/-! ### One-sided stable domain of attraction -/

section StableDomainOfAttraction

private lemma ae_nonneg_of_Iio_zero' {ρ : Measure ℝ} (hρ0 : ρ (Set.Iio 0) = 0) :
    ∀ᵐ x ∂ρ, 0 ≤ x := by
  rw [ae_iff, show {a : ℝ | ¬ 0 ≤ a} = Set.Iio 0 by ext a; simp]
  exact hρ0

private lemma norm_cexp_mul_I (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * (b : ℂ) * Complex.I)‖ = 1 := by
  simpa [mul_assoc] using Complex.norm_exp_ofReal_mul_I (a * b)

private lemma norm_pow_sub_pow_le {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (k : ℕ) :
    ‖z ^ k - w ^ k‖ ≤ (k : ℝ) * ‖z - w‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show z ^ (k + 1) - w ^ (k + 1) = z ^ k * (z - w) + (z ^ k - w ^ k) * w by ring]
    calc ‖z ^ k * (z - w) + (z ^ k - w ^ k) * w‖
        ≤ ‖z‖ ^ k * ‖z - w‖ + ‖z ^ k - w ^ k‖ * ‖w‖ := by
          simpa only [norm_mul, norm_pow] using norm_add_le (z ^ k * (z - w)) ((z ^ k - w ^ k) * w)
      _ ≤ 1 * ‖z - w‖ + ((k : ℝ) * ‖z - w‖) * 1 := by gcongr; exact pow_le_one₀ (norm_nonneg z) hz
      _ = ((k + 1 : ℕ) : ℝ) * ‖z - w‖ := by push_cast; ring

private lemma charFun_rescaledBlockSumLaw {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (γ : ℝ) (k : ℕ) (t : ℝ) :
    charFun (rescaledBlockSumLaw ρ γ k) t = (charFun ρ ((k : ℝ) ^ (-(1 / γ)) * t)) ^ k := by
  let u : ℝ := (k : ℝ) ^ (-(1 / γ)) * t
  rw [rescaledBlockSumLaw_def, charFun_apply_real, integral_map (by fun_prop) (by fun_prop)]
  have hcongr : (fun w : Fin k → ℝ ↦
        Complex.exp ((t : ℂ) * ↑((k : ℝ) ^ (-(1 / γ)) * ∑ i, w i) * Complex.I)) =
      fun w : Fin k → ℝ ↦ ∏ i : Fin k, Complex.exp ((u : ℂ) * (w i : ℂ) * Complex.I) := by
    funext w; rw [← Complex.exp_sum]; congr 1
    rw [Complex.ofReal_mul, Complex.ofReal_sum Finset.univ, Finset.mul_sum, Finset.mul_sum,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [u, Complex.ofReal_mul]; ring
  rw [hcongr, MeasureTheory.integral_fintype_prod_eq_pow
    (fun x : ℝ ↦ Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I)), Fintype.card_fin,
    ← charFun_apply_real]

private lemma norm_charFun_sub_one_sub_trunc_le {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (u R : ℝ) :
    ‖charFun ρ u - 1 - ∫ w, (Complex.exp ((u : ℂ) * ↑(min w R) * Complex.I) - 1) ∂ρ‖ ≤
      2 * ρ.real (Set.Ioi R) := by
  have hint_exp : Integrable (fun w : ℝ ↦ Complex.exp ((u : ℂ) * (w : ℂ) * Complex.I)) ρ :=
    Integrable.of_bound (by fun_prop) 1
      (Filter.Eventually.of_forall fun w ↦ (norm_cexp_mul_I u w).le)
  have hint1 : Integrable (fun w : ℝ ↦ Complex.exp ((u : ℂ) * (w : ℂ) * Complex.I) - 1) ρ :=
    hint_exp.sub (integrable_const 1)
  have hint2 : Integrable (fun w : ℝ ↦ Complex.exp ((u : ℂ) * ↑(min w R) * Complex.I) - 1) ρ :=
    (Integrable.of_bound (by fun_prop) 1
      (Filter.Eventually.of_forall fun w ↦ (norm_cexp_mul_I u (min w R)).le)).sub
      (integrable_const 1)
  have h1 : charFun ρ u - 1 = ∫ w, (Complex.exp ((u : ℂ) * (w : ℂ) * Complex.I) - 1) ∂ρ := by
    rw [charFun_apply_real, integral_sub hint_exp (integrable_const 1), integral_const,
      probReal_univ, one_smul]
  have hdiff : charFun ρ u - 1 - ∫ w, (Complex.exp ((u : ℂ) * ↑(min w R) * Complex.I) - 1) ∂ρ =
      ∫ w, (Complex.exp ((u : ℂ) * (w : ℂ) * Complex.I) -
        Complex.exp ((u : ℂ) * ↑(min w R) * Complex.I)) ∂ρ := by
    rw [h1, ← integral_sub hint1 hint2]; congr 1; funext w; ring
  rw [hdiff]
  calc ‖∫ w, (Complex.exp ((u : ℂ) * (w : ℂ) * Complex.I) -
          Complex.exp ((u : ℂ) * ↑(min w R) * Complex.I)) ∂ρ‖
      ≤ ∫ w, (Set.Ioi R).indicator (fun _ : ℝ ↦ (2 : ℝ)) w ∂ρ := by
        refine norm_integral_le_of_norm_le ((integrable_const 2).indicator measurableSet_Ioi)
          (Filter.Eventually.of_forall fun w ↦ ?_)
        by_cases hw : R < w
        · rw [Set.indicator_of_mem hw]
          linarith [norm_sub_le (Complex.exp ((u : ℂ) * (w : ℂ) * Complex.I))
            (Complex.exp ((u : ℂ) * ↑(min w R) * Complex.I)),
            norm_cexp_mul_I u w, norm_cexp_mul_I u (min w R)]
        · rw [Set.indicator_of_notMem hw, min_eq_left (not_lt.mp hw), sub_self, norm_zero]
    _ = 2 * ρ.real (Set.Ioi R) := by
        rw [integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_comm]

private lemma integral_exp_min_sub_one_eq {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ0 : ρ (Set.Iio 0) = 0) {u R : ℝ} (hu : 0 < u) (hR : 0 < R) :
    ∫ w, (Complex.exp ((u : ℂ) * ↑(min w R) * Complex.I) - 1) ∂ρ =
      (u : ℂ) * Complex.I * ∫ x in Set.Ioc 0 R,
        Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I) * (ρ.real (Set.Ioi x) : ℂ) := by
  let νR : Measure ℝ := volume.restrict (Set.Ioc 0 R)
  have hνR_fin : IsFiniteMeasure νR :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let g : ℝ → ℂ := fun x ↦ (u : ℂ) * Complex.I * Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I)
  let K : ℝ × ℝ → ℂ := Set.indicator {p : ℝ × ℝ | p.2 < p.1} (fun p ↦ g p.2)
  have hK_meas : Measurable K :=
    Measurable.indicator (by fun_prop) (measurableSet_lt measurable_snd measurable_fst)
  have hK_int : Integrable K (ρ.prod νR) := by
    refine Integrable.of_bound hK_meas.aestronglyMeasurable u
      (Filter.Eventually.of_forall fun p ↦ ?_)
    unfold K; by_cases hp : p.2 < p.1
    · rw [Set.indicator_of_mem hp]; simp [g, norm_cexp_mul_I u p.2, abs_of_pos hu]
    · rw [Set.indicator_of_notMem hp, norm_zero]; exact hu.le
  have hlhs : ∫ w, (∫ x, K (w, x) ∂νR) ∂ρ =
      ∫ w, (Complex.exp ((u : ℂ) * ↑(min w R) * Complex.I) - 1) ∂ρ := by
    refine integral_congr_ae ((ae_nonneg_of_Iio_zero' hρ0).mono fun w hw ↦ ?_)
    dsimp only
    have hset : ∫ x, K (w, x) ∂νR = ∫ x in Set.Ioc 0 (min w R), g x := by
      unfold νR; by_cases hwR : w ≤ R
      · rw [min_eq_left hwR]
        have hind : Set.EqOn (fun x ↦ K (w, x)) ((Set.Ioo 0 w).indicator g) (Set.Ioc 0 R) := by
          intro x hx; dsimp only [K]; by_cases hxw : x < w
          · rw [Set.indicator_of_mem (show (w, x) ∈ {p : ℝ × ℝ | p.2 < p.1} from hxw),
              Set.indicator_of_mem (show x ∈ Set.Ioo 0 w from ⟨hx.1, hxw⟩)]
          · simp [hxw]
        have hinter : Set.Ioc 0 R ∩ Set.Ioo 0 w = Set.Ioo 0 w :=
          Set.inter_eq_right.mpr fun x hx ↦ ⟨hx.1, hx.2.le.trans hwR⟩
        rw [setIntegral_congr_fun measurableSet_Ioc hind, setIntegral_indicator measurableSet_Ioo,
          hinter, integral_Ioc_eq_integral_Ioo]
      · push Not at hwR; rw [min_eq_right hwR.le]
        exact setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by simp [K, hx.2.trans_lt hwR]
    rw [hset, ← intervalIntegral.integral_of_le (le_min hw hR.le)]
    have hderiv : ∀ x ∈ Set.uIcc 0 (min w R),
        HasDerivAt (fun y : ℝ ↦ Complex.exp ((u : ℂ) * (y : ℂ) * Complex.I)) (g x) x := by
      intro x _
      have hd1 : HasDerivAt (fun y : ℝ ↦ (u * y : ℝ)) u x := by
        simpa using (hasDerivAt_id x).const_mul u
      have hd2 : HasDerivAt (fun y : ℝ ↦ ((u * y : ℝ) : ℂ) * Complex.I)
          ((u : ℂ) * Complex.I) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt.scomp x hd1).mul_const Complex.I
      simpa [g, mul_assoc, mul_comm, mul_left_comm] using hd2.cexp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 (min w R))]
    simp
  have hrhs : ∫ x, (∫ w, K (w, x) ∂ρ) ∂νR = (u : ℂ) * Complex.I * ∫ x in Set.Ioc 0 R,
      Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I) * (ρ.real (Set.Ioi x) : ℂ) := by
    have hinner : ∀ x : ℝ, ∫ w, K (w, x) ∂ρ = (u : ℂ) * Complex.I *
        (Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I) * (ρ.real (Set.Ioi x) : ℂ)) := fun x ↦ by
      rw [show (fun w ↦ K (w, x)) = (Set.Ioi x).indicator (fun _ ↦ g x) from rfl,
        integral_indicator measurableSet_Ioi, setIntegral_const, Complex.real_smul]
      simp only [g]; ring
    simp_rw [hinner, integral_const_mul, νR]
  rw [← hlhs, ← hrhs, ← MeasureTheory.integral_prod _ hK_int,
    MeasureTheory.integral_prod_symm _ hK_int]

private lemma integrableOn_cexp_mul_tail {ρ : Measure ℝ} [IsProbabilityMeasure ρ] (u R : ℝ) :
    IntegrableOn (fun x : ℝ ↦
      Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I) * (ρ.real (Set.Ioi x) : ℂ))
      (Set.Ioc 0 R) volume := by
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc 0 R)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hm : Antitone (fun y : ℝ ↦ ρ.real (Set.Ioi y)) :=
    fun _ _ h ↦ measureReal_mono (Set.Ioi_subset_Ioi h)
  refine Integrable.of_bound (((by fun_prop : Measurable _).mul
    (Complex.measurable_ofReal.comp hm.measurable)).aestronglyMeasurable) 1
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, norm_cexp_mul_I u x, one_mul, Complex.norm_real,
    Real.norm_of_nonneg measureReal_nonneg]
  simp

private lemma tendsto_rpow_neg_mul_charFun_sub {ν₁ ν₂ : Measure ℝ}
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hν₁ : ν₁ (Set.Iio 0) = 0) (hν₂ : ν₂ (Set.Iio 0) = 0)
    {A γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (ht₁ : HasPowerLawTail ν₁ A γ) (ht₂ : HasPowerLawTail ν₂ A γ) :
    Tendsto (fun u : ℝ ↦ u ^ (-γ) * ‖charFun ν₁ u - charFun ν₂ u‖) (𝓝[>] 0) (𝓝 0) := by
  rw [hasPowerLawTail_def] at ht₁ ht₂
  have hm₁ : Antitone (fun y : ℝ ↦ ν₁.real (Set.Ioi y)) :=
    fun _ _ h ↦ measureReal_mono (Set.Ioi_subset_Ioi h)
  have hm₂ : Antitone (fun y : ℝ ↦ ν₂.real (Set.Ioi y)) :=
    fun _ _ h ↦ measureReal_mono (Set.Ioi_subset_Ioi h)
  let δtail : ℝ → ℝ := fun y ↦ |ν₁.real (Set.Ioi y) - ν₂.real (Set.Ioi y)|
  have hδ_meas : Measurable δtail :=
    continuous_abs.measurable.comp (hm₁.measurable.sub hm₂.measurable)
  have hδ_le_two : ∀ y : ℝ, δtail y ≤ 2 := fun y ↦ by
    have h1 : ν₁.real (Set.Ioi y) ≤ 1 := by simp
    have h2 : ν₂.real (Set.Ioi y) ≤ 1 := by simp
    exact abs_le.mpr ⟨by linarith [measureReal_nonneg (μ := ν₁) (s := Set.Ioi y)],
      by linarith [measureReal_nonneg (μ := ν₂) (s := Set.Ioi y)]⟩
  have hδ_tend : Tendsto (fun y : ℝ ↦ y ^ γ * δtail y) atTop (𝓝 0) := by
    have hsub := (ht₁.sub ht₂).abs; rw [sub_self, abs_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    simp only [δtail, ← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hy γ)]
  obtain ⟨B, _hB_pos, hB⟩ : ∃ B > 0, ∀ y > 0, y ^ γ * δtail y ≤ B := by
    rcases Filter.eventually_atTop.mp (hδ_tend.eventually (eventually_lt_nhds zero_lt_one))
      with ⟨Y₀, hY₀⟩
    let Y := max Y₀ 1
    have hY_pos : 0 < Y := lt_of_lt_of_le one_pos (le_max_right Y₀ 1)
    refine ⟨max 1 (2 * Y ^ γ), lt_of_lt_of_le one_pos (le_max_left _ _), fun y hy ↦ ?_⟩
    by_cases hyY : Y ≤ y
    · exact (hY₀ y ((le_max_left Y₀ 1).trans hyY)).le.trans (le_max_left _ _)
    · push Not at hyY
      exact (mul_le_mul (Real.rpow_le_rpow hy.le hyY.le hγ0.le) (hδ_le_two y) (abs_nonneg _)
        (Real.rpow_nonneg hY_pos.le γ)).trans (by rw [mul_comm]; exact le_max_right _ _)
  have hid_us : ∀ {u s : ℝ}, 0 < u → 0 < s →
      u ^ (-γ) * δtail (u⁻¹ * s) = s ^ (-γ) * ((u⁻¹ * s) ^ γ * δtail (u⁻¹ * s)) := by
    intro u s hu hs
    rw [Real.mul_rpow (inv_nonneg.mpr hu.le) hs.le, Real.inv_rpow hu.le, ← Real.rpow_neg hu.le,
      ← mul_assoc, mul_left_comm (s ^ (-γ)), ← Real.rpow_add hs, neg_add_cancel, Real.rpow_zero,
      mul_one]
  have hstep_le : ∀ M > 0, ∀ u > 0,
      u ^ (-γ) * ‖charFun ν₁ u - charFun ν₂ u‖ ≤
        (∫ s in Set.Ioc 0 M, u ^ (-γ) * δtail (u⁻¹ * s)) +
          2 * u ^ (-γ) * (ν₁.real (Set.Ioi (M / u)) + ν₂.real (Set.Ioi (M / u))) := by
    intro M hM u hu
    let R := M / u
    have hR : 0 < R := div_pos hM hu
    have hνR_fin : IsFiniteMeasure (volume.restrict (Set.Ioc 0 R)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    let I₁ := ∫ w, (Complex.exp ((u : ℂ) * ↑(min w R) * Complex.I) - 1) ∂ν₁
    let I₂ := ∫ w, (Complex.exp ((u : ℂ) * ↑(min w R) * Complex.I) - 1) ∂ν₂
    have hnorm_I : ‖I₁ - I₂‖ ≤ ∫ s in Set.Ioc 0 M, δtail (u⁻¹ * s) := by
      have hint_δ : IntegrableOn δtail (Set.Ioc 0 R) volume :=
        Integrable.of_bound hδ_meas.aestronglyMeasurable 2
          (Filter.Eventually.of_forall fun x ↦ by
            rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hδ_le_two x)
      have hdiff_I : I₁ - I₂ = (u : ℂ) * Complex.I * ∫ x in Set.Ioc 0 R,
          Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I) *
            ((ν₁.real (Set.Ioi x) - ν₂.real (Set.Ioi x) : ℝ) : ℂ) := by
        dsimp only [I₁, I₂]
        rw [integral_exp_min_sub_one_eq hν₁ hu hR, integral_exp_min_sub_one_eq hν₂ hu hR,
          ← mul_sub, ← integral_sub (integrableOn_cexp_mul_tail u R)
            (integrableOn_cexp_mul_tail u R)]
        congr 1; exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by push_cast; ring
      have hchg : u * ∫ x in Set.Ioc 0 R, δtail x = ∫ s in Set.Ioc 0 M, δtail (u⁻¹ * s) := by
        rw [← intervalIntegral.integral_of_le hM.le,
          intervalIntegral.integral_comp_mul_left δtail (inv_ne_zero hu.ne'),
          inv_inv, mul_zero, inv_mul_eq_div, smul_eq_mul, intervalIntegral.integral_of_le hR.le]
      rw [← hchg, hdiff_I, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.le,
        Complex.norm_I, mul_one]
      refine mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hint_δ
        (Filter.Eventually.of_forall fun x ↦ ?_)) hu.le
      rw [norm_mul, norm_cexp_mul_I u x, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have htri : ‖charFun ν₁ u - charFun ν₂ u‖ ≤ 2 * ν₁.real (Set.Ioi R) +
        2 * ν₂.real (Set.Ioi R) + ∫ s in Set.Ioc 0 M, δtail (u⁻¹ * s) := by
      rw [show charFun ν₁ u - charFun ν₂ u =
        (charFun ν₁ u - 1 - I₁) - (charFun ν₂ u - 1 - I₂) + (I₁ - I₂) by ring]
      linarith [norm_add_le ((charFun ν₁ u - 1 - I₁) - (charFun ν₂ u - 1 - I₂)) (I₁ - I₂),
        norm_sub_le (charFun ν₁ u - 1 - I₁) (charFun ν₂ u - 1 - I₂),
        norm_charFun_sub_one_sub_trunc_le (ρ := ν₁) u R,
        norm_charFun_sub_one_sub_trunc_le (ρ := ν₂) u R, hnorm_I]
    have hpull : u ^ (-γ) * ∫ s in Set.Ioc 0 M, δtail (u⁻¹ * s) =
        ∫ s in Set.Ioc 0 M, u ^ (-γ) * δtail (u⁻¹ * s) := (integral_const_mul _ _).symm
    linarith [mul_le_mul_of_nonneg_left htri (Real.rpow_nonneg hu.le (-γ))]
  have hpieceA : ∀ M > 0,
      Tendsto (fun u : ℝ ↦ ∫ s in Set.Ioc 0 M, u ^ (-γ) * δtail (u⁻¹ * s)) (𝓝[>] 0) (𝓝 0) := by
    intro M _hM
    simpa using MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (F := fun u s ↦ u ^ (-γ) * δtail (u⁻¹ * s)) (f := fun _ ↦ (0 : ℝ)) (fun s ↦ B * s ^ (-γ))
      (Filter.Eventually.of_forall fun u ↦
        ((hδ_meas.comp (measurable_id.const_mul u⁻¹)).const_mul _).aestronglyMeasurable)
      (by
        filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
        refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hu.le _) (abs_nonneg _)),
          hid_us hu hs.1, mul_comm B]
        exact mul_le_mul_of_nonneg_left (hB _ (mul_pos (inv_pos.mpr hu) hs.1))
          (Real.rpow_nonneg hs.1.le _))
      (((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := M) (by linarith)).1).const_mul B)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ by
        have hlim := (hδ_tend.comp (tendsto_inv_nhdsGT_zero.atTop_mul_const hs.1)).const_mul
          (s ^ (-γ))
        rw [mul_zero] at hlim
        refine hlim.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
        exact (hid_us hu hs.1).symm)
  have hpieceB : ∀ M > 0,
      Tendsto (fun u : ℝ ↦ 2 * u ^ (-γ) * (ν₁.real (Set.Ioi (M / u)) + ν₂.real (Set.Ioi (M / u))))
        (𝓝[>] 0) (𝓝 (4 * A * M ^ (-γ))) := by
    intro M hM
    have hdiv_top : Tendsto (fun u : ℝ ↦ M / u) (𝓝[>] 0) atTop := by
      simpa [div_eq_inv_mul, mul_comm] using tendsto_inv_nhdsGT_zero.atTop_mul_const hM
    have hsum := ((ht₁.add ht₂).comp hdiv_top).const_mul (2 * M ^ (-γ))
    rw [show 2 * M ^ (-γ) * (A + A) = 4 * A * M ^ (-γ) by ring] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    dsimp only [Function.comp_apply]
    have hMu : (M / u) ^ γ = M ^ γ * u ^ (-γ) := by
      rw [div_eq_mul_inv, Real.mul_rpow hM.le (inv_nonneg.mpr hu.le),
        Real.inv_rpow hu.le, ← Real.rpow_neg hu.le]
    have hMM : M ^ (-γ) * M ^ γ = 1 := by rw [← Real.rpow_add hM, neg_add_cancel, Real.rpow_zero]
    calc 2 * M ^ (-γ) * ((M / u) ^ γ * ν₁.real (Set.Ioi (M / u)) +
            (M / u) ^ γ * ν₂.real (Set.Ioi (M / u)))
        = 2 * (M ^ (-γ) * M ^ γ) * u ^ (-γ) *
            (ν₁.real (Set.Ioi (M / u)) + ν₂.real (Set.Ioi (M / u))) := by rw [hMu]; ring
      _ = 2 * u ^ (-γ) * (ν₁.real (Set.Ioi (M / u)) + ν₂.real (Set.Ioi (M / u))) := by
          rw [hMM, mul_one]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hM_tend : Tendsto (fun M : ℝ ↦ 4 * A * M ^ (-γ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hγ0).const_mul (4 * A)
  rcases ((hM_tend.eventually (eventually_lt_nhds (half_pos hε))).and
    (eventually_gt_atTop (0 : ℝ))).exists with ⟨M, hM_lt, hM_pos⟩
  have hsum_tend := (hpieceA M hM_pos).add (hpieceB M hM_pos)
  rw [zero_add] at hsum_tend
  refine ((hsum_tend.eventually (eventually_lt_nhds (by linarith : 4 * A * M ^ (-γ) < ε))).and
    self_mem_nhdsWithin).mono fun u ⟨hlt, (hu : 0 < u)⟩ ↦ ?_
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hu.le _) (norm_nonneg _))]
  exact (hstep_le M hM_pos u hu).trans_lt hlt

/-- Pointwise convergence of the characteristic function of `rescaledBlockSumLaw ν γ k` to that of
`scaledPosStableMeasure A γ` for a probability law `ν` on `[0, ∞)` with `HasPowerLawTail ν A γ`
(`0 < A`, `0 < γ < 1`). -/
theorem tendsto_charFun_rescaledBlockSumLaw {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν0 : ν (Set.Iio 0) = 0) {A γ : ℝ} (hA : 0 < A) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (htail : HasPowerLawTail ν A γ) (t : ℝ) :
    Tendsto (fun k : ℕ ↦ charFun (rescaledBlockSumLaw ν γ k) t) atTop
      (𝓝 (charFun (scaledPosStableMeasure A γ) t)) := by
  let ν' := scaledPosStableMeasure A γ
  let _ : IsProbabilityMeasure ν' := isProbabilityMeasure_scaledPosStableMeasure hγ0 hγ1
  have hν'0 : ν' (Set.Iio 0) = 0 := scaledPosStableMeasure_Iio_zero hA hγ0 hγ1
  have htail' : HasPowerLawTail ν' A γ := hasPowerLawTail_scaledPosStableMeasure hA hγ0 hγ1
  have hpos : ∀ s : ℝ, 0 < s →
      Tendsto (fun k : ℕ ↦ charFun (rescaledBlockSumLaw ν γ k) s) atTop (𝓝 (charFun ν' s)) := by
    intro s hs
    have hu_nhds : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (-(1 / γ)) * s) atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · simpa using ((tendsto_rpow_neg_atTop (one_div_pos.mpr hγ0)).comp
          tendsto_natCast_atTop_atTop).mul_const s
      · filter_upwards [eventually_gt_atTop 0] with k hk
        exact mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) _) hs
    have hcore := ((tendsto_rpow_neg_mul_charFun_sub hν0 hν'0 hγ0 hγ1 htail htail').comp
      hu_nhds).const_mul (s ^ γ)
    rw [mul_zero] at hcore
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' ?_ hcore
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hinv : rescaledBlockSumLaw ν' γ k = ν' := by
      rw [rescaledBlockSumLaw_def]; exact scaledPosStableMeasure_map_sum_rescale hγ0 hγ1 hk
    rw [Real.norm_of_nonneg (norm_nonneg _), charFun_rescaledBlockSumLaw,
      ← hinv, charFun_rescaledBlockSumLaw, hinv]
    let u := (k : ℝ) ^ (-(1 / γ)) * s
    have hk_eq : (k : ℝ) = s ^ γ * u ^ (-γ) := by
      dsimp only [u]
      rw [Real.mul_rpow (Real.rpow_nonneg hk_pos.le _) hs.le, ← Real.rpow_mul hk_pos.le,
        neg_mul_neg, one_div_mul_cancel hγ0.ne', Real.rpow_one, mul_left_comm,
        ← Real.rpow_add hs, add_neg_cancel, Real.rpow_zero, mul_one]
    calc ‖charFun ν u ^ k - charFun ν' u ^ k‖
        ≤ (k : ℝ) * ‖charFun ν u - charFun ν' u‖ :=
          norm_pow_sub_pow_le (norm_charFun_le_one (μ := ν) u) (norm_charFun_le_one (μ := ν') u) k
      _ = s ^ γ * (u ^ (-γ) * ‖charFun ν u - charFun ν' u‖) := by rw [hk_eq, mul_assoc]
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h := (continuous_star.tendsto (charFun ν' (-t))).comp (hpos (-t) (neg_pos.mpr ht))
    have hstar : ∀ (ρ : Measure ℝ), star (charFun ρ (-t)) = charFun ρ t := fun ρ ↦ by
      rw [charFun_neg, RCLike.star_def, starRingEnd_self_apply]
    rw [hstar ν'] at h
    exact h.congr fun k ↦ hstar _
  · simp [charFun_zero]
  · exact hpos t ht

/-- Weak convergence in `ProbabilityMeasure ℝ` of `rescaledBlockSumLaw ν γ k` to
`scaledPosStableMeasure A γ` for a positive probability law `ν` with `HasPowerLawTail ν A γ`
(`0 < A`, `0 < γ < 1`). -/
theorem tendsto_rescaledBlockSumLaw {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν0 : ν (Set.Iio 0) = 0) {A γ : ℝ} (hA : 0 < A) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (htail : HasPowerLawTail ν A γ) :
    Tendsto (fun k : ℕ ↦ (rescaledBlockSumLaw ν γ k).toProbabilityMeasure) atTop
      (𝓝 (@Measure.toProbabilityMeasure ℝ _ (scaledPosStableMeasure A γ)
        (isProbabilityMeasure_scaledPosStableMeasure hγ0 hγ1))) :=
  ProbabilityMeasure.tendsto_of_tendsto_charFun fun t ↦
    tendsto_charFun_rescaledBlockSumLaw hν0 hA hγ0 hγ1 htail t

/-- Pointwise convergence of the cumulative distribution functions of `rescaledBlockSumLaw ν γ k`
to `cdf (scaledPosStableMeasure A γ)`. -/
theorem tendsto_cdf_rescaledBlockSumLaw {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν0 : ν (Set.Iio 0) = 0) {A γ : ℝ} (hA : 0 < A) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (htail : HasPowerLawTail ν A γ) (x : ℝ) :
    Tendsto (fun k : ℕ ↦ cdf (rescaledBlockSumLaw ν γ k) x) atTop
      (𝓝 (cdf (scaledPosStableMeasure A γ) x)) := by
  let μ₀ : ProbabilityMeasure ℝ :=
    @Measure.toProbabilityMeasure ℝ _ (scaledPosStableMeasure A γ)
      (isProbabilityMeasure_scaledPosStableMeasure hγ0 hγ1)
  let _ : NullSingletonClass (μ₀ : Measure ℝ) :=
    nullSingletonClass_scaledPosStableMeasure hA hγ0 hγ1
  exact (ProbabilityMeasure.tendsto_iff_tendsto_cdf.mp
    (tendsto_rescaledBlockSumLaw hν0 hA hγ0 hγ1 htail)) x

private lemma tendsto_pow_atTop_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    Tendsto (fun ℓ : ℕ ↦ m ^ ℓ) atTop atTop :=
  tendsto_atTop_mono (fun ℓ ↦ Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hm ℓ)) tendsto_id

/-- Weak convergence in `ProbabilityMeasure ℝ` of `rescaledBlockPowerLaw μ β (α / β) m ℓ` to
`scaledPosStableMeasure A (α / β)` (`0 < A`, `0 < α < β`, `2 ≤ m`). -/
theorem tendsto_rescaledBlockPowerLaw {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ0 : μ (Set.Iio 0) = 0) {A α β : ℝ} (hA : 0 < A) (hα : 0 < α) (hαβ : α < β)
    (htail : HasPowerLawTail μ A α) {m : ℕ} (hm : 2 ≤ m) :
    Tendsto (fun ℓ : ℕ ↦ (rescaledBlockPowerLaw μ β (α / β) m ℓ).toProbabilityMeasure) atTop
      (𝓝 (@Measure.toProbabilityMeasure ℝ _ (scaledPosStableMeasure A (α / β))
        (isProbabilityMeasure_scaledPosStableMeasure (div_pos hα (hα.trans hαβ))
          ((div_lt_one (hα.trans hαβ)).mpr hαβ)))) := by
  have hβ : 0 < β := hα.trans hαβ
  let _ : IsProbabilityMeasure (μ.map (fun x : ℝ ↦ x ^ β)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hconv := (tendsto_rescaledBlockSumLaw (measure_map_rpow_Iio_zero hμ0 β) hA
    (div_pos hα hβ) ((div_lt_one hβ).mpr hαβ) (htail.map_rpow hμ0 hβ)).comp
    (tendsto_pow_atTop_of_two_le hm)
  exact hconv.congr fun ℓ ↦ Subtype.ext (rescaledBlockPowerLaw_def μ β (α / β) m ℓ).symm

/-- Pointwise convergence of the cumulative distribution functions of
`rescaledBlockPowerLaw μ β (α / β) m ℓ` to `cdf (scaledPosStableMeasure A (α / β))` at every
`x : ℝ` (`0 < A`, `0 < α < β`, `2 ≤ m`). -/
theorem tendsto_cdf_rescaledBlockPowerLaw {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ0 : μ (Set.Iio 0) = 0) {A α β : ℝ} (hA : 0 < A) (hα : 0 < α) (hαβ : α < β)
    (htail : HasPowerLawTail μ A α) {m : ℕ} (hm : 2 ≤ m) (x : ℝ) :
    Tendsto (fun ℓ : ℕ ↦ cdf (rescaledBlockPowerLaw μ β (α / β) m ℓ) x) atTop
      (𝓝 (cdf (scaledPosStableMeasure A (α / β)) x)) := by
  have hβ : 0 < β := hα.trans hαβ
  let μ₀ : ProbabilityMeasure ℝ :=
    @Measure.toProbabilityMeasure ℝ _ (scaledPosStableMeasure A (α / β))
      (isProbabilityMeasure_scaledPosStableMeasure (div_pos hα hβ) ((div_lt_one hβ).mpr hαβ))
  let _ : NullSingletonClass (μ₀ : Measure ℝ) :=
    nullSingletonClass_scaledPosStableMeasure hA (div_pos hα hβ) ((div_lt_one hβ).mpr hαβ)
  exact (ProbabilityMeasure.tendsto_iff_tendsto_cdf.mp
    (tendsto_rescaledBlockPowerLaw hμ0 hA hα hαβ htail hm)) x

end StableDomainOfAttraction

/-! ### Uniform polynomial lower bound on upper tails -/

section UniformUpperTailLowerBound

private lemma half_mul_le_one_sub_exp_neg {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    z / 2 ≤ 1 - Real.exp (-z) := by
  have h1 : Real.exp (-z) ≤ (z + 1)⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ (by linarith) (Real.add_one_le_exp z)
  have h2 : z / 2 ≤ 1 - (z + 1)⁻¹ := by
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', show 1 - z / 2 = (2 - z) / 2 by ring,
      inv_eq_one_div, div_le_div_iff₀ (by linarith : 0 < z + 1) two_pos]
    nlinarith
  linarith

/-- Uniform polynomial lower bound on the upper tail of `rescaledBlockSumLaw ν γ k` across all
`k ≥ 1` for a probability measure `ν` on `[0, ∞)` satisfying `HasPowerLawTail ν A γ` (`A > 0`,
`γ > 0`). -/
theorem exists_lower_bound_tail_rescaledBlockSumLaw {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν0 : ν (Set.Iio 0) = 0) {A γ : ℝ}
    (hA : 0 < A) (hγ0 : 0 < γ) (htail : HasPowerLawTail ν A γ) :
    ∃ x₁ > 0, ∃ c₁ > 0, ∀ k : ℕ, 0 < k → ∀ x ≥ x₁,
      c₁ * x ^ (-γ) ≤ (rescaledBlockSumLaw ν γ k).real (Set.Ioi x) := by
  rw [hasPowerLawTail_def] at htail
  rcases Filter.eventually_atTop.mp (htail.eventually (eventually_gt_nhds (half_lt_self hA)))
    with ⟨x₀, hx₀⟩
  let x₁ : ℝ := max (max x₀ 1) ((A / 2) ^ (1 / γ))
  have hx₁_pos : 0 < x₁ := zero_lt_one.trans_le ((le_max_right x₀ 1).trans (le_max_left _ _))
  refine ⟨x₁, hx₁_pos, A / 4, by positivity, fun k hk x hx ↦ ?_⟩
  have hx_pos : 0 < x := hx₁_pos.trans_le hx
  have hk_one : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := zero_lt_one.trans_le hk_one
  let y : ℝ := (k : ℝ) ^ (1 / γ) * x
  have hxy : x ≤ y := le_mul_of_one_le_left hx_pos.le (Real.one_le_rpow hk_one (by positivity))
  have htail_y : (A / 2) * x ^ (-γ) / (k : ℝ) ≤ ν.real (Set.Ioi y) := by
    have h1 : A / 2 ≤ y ^ γ * ν.real (Set.Ioi y) :=
      (hx₀ y (((le_max_left x₀ 1).trans (le_max_left _ _)).trans (hx.trans hxy))).le
    rw [show y ^ γ = (k : ℝ) * x ^ γ by
      dsimp only [y]; rw [Real.mul_rpow (by positivity) hx_pos.le, ← Real.rpow_mul hk_pos.le,
        one_div_mul_cancel hγ0.ne', Real.rpow_one]] at h1
    rw [div_le_iff₀ hk_pos]
    calc A / 2 * x ^ (-γ) ≤ ((k : ℝ) * x ^ γ * ν.real (Set.Ioi y)) * x ^ (-γ) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hx_pos.le _)
      _ = ν.real (Set.Ioi y) * (k : ℝ) := by
          rw [mul_right_comm, mul_assoc ((k : ℝ)), ← Real.rpow_add hx_pos, add_neg_cancel,
            Real.rpow_zero, mul_one, mul_comm]
  let P : Measure (Fin k → ℝ) := Measure.pi fun _ ↦ ν
  have hae_nn : ∀ᵐ w ∂P, ∀ i : Fin k, 0 ≤ w i :=
    ae_all_iff.mpr fun i ↦ (measurePreserving_eval (fun _ : Fin k ↦ ν) i).quasiMeasurePreserving.ae
      (ae_nonneg_of_Iio_zero' hν0)
  let Ele : Set (Fin k → ℝ) := Set.univ.pi fun _ ↦ Set.Iic y
  have hcompl_le : P.real Eleᶜ ≤ (rescaledBlockSumLaw ν γ k).real (Set.Ioi x) := by
    rw [rescaledBlockSumLaw_def, map_measureReal_apply (by fun_prop) measurableSet_Ioi]
    refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)
    filter_upwards [hae_nn] with w hw hmem
    simp only [Ele, Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, true_implies,
      Set.mem_Iic, not_forall, not_le] at hmem
    rcases hmem with ⟨i, hi⟩
    simp only [Set.mem_preimage, Set.mem_Ioi]
    have hsum : y < ∑ j : Fin k, w j :=
      hi.trans_le (Finset.single_le_sum (fun j _ ↦ hw j) (Finset.mem_univ i))
    calc x = (k : ℝ) ^ (-(1 / γ)) * y := by
          dsimp only [y]; rw [← mul_assoc, ← Real.rpow_add hk_pos, neg_add_cancel, Real.rpow_zero,
            one_mul]
      _ < (k : ℝ) ^ (-(1 / γ)) * ∑ j : Fin k, w j :=
          mul_lt_mul_of_pos_left hsum (Real.rpow_pos_of_pos hk_pos _)
  have hP_compl : P.real Eleᶜ = 1 - (1 - ν.real (Set.Ioi y)) ^ k := by
    have hpi : P Ele = (ν (Set.Iic y)) ^ k := by dsimp only [P, Ele]; rw [Measure.pi_pi]; simp
    have hIic : ν.real (Set.Iic y) = 1 - ν.real (Set.Ioi y) := by
      rw [← Set.compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ]
    rw [measureReal_compl (MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic), probReal_univ,
      measureReal_def, hpi, ENNReal.toReal_pow, ← measureReal_def, hIic]
  let z : ℝ := (A / 2) * x ^ (-γ)
  have hz1 : z ≤ 1 := by
    have hA_le : A / 2 ≤ x₁ ^ γ := by
      calc A / 2 = ((A / 2) ^ (1 / γ)) ^ γ := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ0.ne', Real.rpow_one]
        _ ≤ x₁ ^ γ := Real.rpow_le_rpow (by positivity) (le_max_right _ _) hγ0.le
    calc z ≤ x₁ ^ γ * x₁ ^ (-γ) := mul_le_mul hA_le
          (Real.rpow_le_rpow_of_nonpos hx₁_pos hx (neg_nonpos.mpr hγ0.le))
          (by positivity) (by positivity)
      _ = 1 := by rw [← Real.rpow_add hx₁_pos, add_neg_cancel, Real.rpow_zero]
  have hpow_le : (1 - ν.real (Set.Ioi y)) ^ k ≤ Real.exp (-z) := by
    have hnn : 0 ≤ 1 - ν.real (Set.Ioi y) := by
      have : ν.real (Set.Ioi y) ≤ 1 := by simp
      linarith
    have hbase : 1 - ν.real (Set.Ioi y) ≤ Real.exp (-(z / (k : ℝ))) := by
      linarith [htail_y, Real.add_one_le_exp (-(z / (k : ℝ)))]
    calc (1 - ν.real (Set.Ioi y)) ^ k
        ≤ (Real.exp (-(z / (k : ℝ)))) ^ k := pow_le_pow_left₀ hnn hbase k
      _ = Real.exp (-z) := by rw [← Real.exp_nat_mul]; congr 1; field_simp [hk_pos.ne']
  have hz_half := half_mul_le_one_sub_exp_neg (by positivity : 0 ≤ z) hz1
  linarith [show (A / 4) * x ^ (-γ) = z / 2 by dsimp only [z]; ring]

/-- Uniform polynomial lower bound on the upper tail of `rescaledBlockPowerLaw μ β (α / β) m ℓ`
across all scales `ℓ : ℕ` (`0 < A`, `0 < α < β`, `1 ≤ m`). -/
theorem exists_lower_bound_tail_rescaledBlockPowerLaw {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ0 : μ (Set.Iio 0) = 0) {A α β : ℝ}
    (hA : 0 < A) (hα : 0 < α) (hαβ : α < β) (htail : HasPowerLawTail μ A α)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ x₁ > 0, ∃ c₁ > 0, ∀ ℓ : ℕ, ∀ x ≥ x₁,
      c₁ * x ^ (-(α / β)) ≤ (rescaledBlockPowerLaw μ β (α / β) m ℓ).real (Set.Ioi x) := by
  have hβ : 0 < β := hα.trans hαβ
  let _ : IsProbabilityMeasure (μ.map (fun x : ℝ ↦ x ^ β)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  rcases exists_lower_bound_tail_rescaledBlockSumLaw (measure_map_rpow_Iio_zero hμ0 β)
    hA (div_pos hα hβ) (htail.map_rpow hμ0 hβ) with ⟨x₁, hx₁, c₁, hc₁, hbd⟩
  refine ⟨x₁, hx₁, c₁, hc₁, fun ℓ x hx ↦ ?_⟩
  rw [rescaledBlockPowerLaw_def]
  exact hbd (m ^ ℓ) (pow_pos (by omega) ℓ) x hx

end UniformUpperTailLowerBound

/-! ### Uniform negative moments under polynomial lower tail -/

section UniformNegativeMoments

private lemma ae_pos_rescaledBlockSumLaw {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν0 : ν (Set.Iio 0) = 0) {κ' : ℝ} (hκ' : 0 < κ') (hlow : HasPolyLowerTail ν κ')
    (γ : ℝ) {k : ℕ} (hk : 0 < k) :
    ∀ᵐ x ∂rescaledBlockSumLaw ν γ k, 0 < x := by
  have hae_ν : ∀ᵐ w ∂ν, 0 < w := by
    rw [ae_iff, show {w : ℝ | ¬ 0 < w} = Set.Iio 0 ∪ {0} by ext w; simp [le_iff_lt_or_eq]]
    exact measure_union_null hν0 (hlow.measure_singleton_zero hκ')
  have hae_pi : ∀ᵐ w ∂(Measure.pi fun _ : Fin k ↦ ν), ∀ i : Fin k, 0 < w i :=
    ae_all_iff.mpr fun i ↦ (measurePreserving_eval (fun _ : Fin k ↦ ν) i).quasiMeasurePreserving.ae
      hae_ν
  rw [rescaledBlockSumLaw_def, ae_map_iff (by fun_prop) measurableSet_Ioi]
  refine hae_pi.mono fun w hw ↦ ?_
  let i₀ : Fin k := ⟨0, hk⟩
  exact mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) _)
    ((hw i₀).trans_le (Finset.single_le_sum (fun i _ ↦ (hw i).le) (Finset.mem_univ i₀)))

private lemma lintegral_rpow_neg_rescaledBlockSumLaw {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν0 : ν (Set.Iio 0) = 0) {κ' r : ℝ} (hκ' : 0 < κ') (hr : 0 < r)
    (hlow : HasPolyLowerTail ν κ') (γ : ℝ) {k : ℕ} (hk : 0 < k) :
    ENNReal.ofReal (Real.Gamma r) *
        ∫⁻ y, ENNReal.ofReal (y ^ (-r)) ∂rescaledBlockSumLaw ν γ k =
      ∫⁻ lam in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (lam ^ (r - 1) *
          (∫ w, Real.exp (-(lam * (k : ℝ) ^ (-(1 / γ)) * w)) ∂ν) ^ k) := by
  let ρ := rescaledBlockSumLaw ν γ k
  have hae_pos : ∀ᵐ y ∂ρ, 0 < y := ae_pos_rescaledBlockSumLaw hν0 hκ' hlow γ hk
  have hlhs : ENNReal.ofReal (Real.Gamma r) * ∫⁻ y, ENNReal.ofReal (y ^ (-r)) ∂ρ =
      ∫⁻ y, (∫⁻ lam in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (lam ^ (r - 1) * Real.exp (-(lam * y)))) ∂ρ := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr_ae (hae_pos.mono fun y hy ↦ ?_)
    dsimp only
    have hint : IntegrableOn (fun lam : ℝ ↦ lam ^ (r - 1) * Real.exp (-(y * lam)))
        (Set.Ioi 0) volume :=
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := r - 1) (b := y)
        (by linarith) zero_lt_one hy).congr_fun
        (fun lam _ ↦ by dsimp only; rw [Real.rpow_one, neg_mul]) measurableSet_Ioi
    have hval := Real.integral_rpow_mul_exp_neg_mul_Ioi hr hy
    rw [one_div, Real.inv_rpow hy.le, ← Real.rpow_neg hy.le] at hval
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)]
        fun lam : ℝ ↦ lam ^ (r - 1) * Real.exp (-(y * lam)) :=
      ae_restrict_of_forall_mem measurableSet_Ioi fun lam hlam ↦
        mul_nonneg (Real.rpow_nonneg hlam.out.le _) (Real.exp_nonneg _)
    have hlint := (ofReal_integral_eq_lintegral_ofReal hint hnn).symm
    rw [hval, ENNReal.ofReal_mul (Real.rpow_nonneg hy.le _), mul_comm] at hlint
    rw [← hlint]
    exact setLIntegral_congr_fun measurableSet_Ioi fun lam _ ↦ by rw [mul_comm y lam]
  rw [hlhs]
  have hmeas_prod : AEMeasurable
      (Function.uncurry fun (y : ℝ) (lam : ℝ) ↦
        ENNReal.ofReal (lam ^ (r - 1) * Real.exp (-(lam * y))))
      (ρ.prod (volume.restrict (Set.Ioi 0))) :=
    (ENNReal.measurable_ofReal.comp ((measurable_snd.pow_const (r - 1)).mul
      (Real.measurable_exp.comp (measurable_snd.mul measurable_fst).neg))).aemeasurable
  rw [MeasureTheory.lintegral_lintegral_swap hmeas_prod]
  refine setLIntegral_congr_fun measurableSet_Ioi fun lam (hlam : 0 < lam) ↦ ?_
  let u : ℝ := lam * (k : ℝ) ^ (-(1 / γ))
  have hint_ρ : Integrable (fun y : ℝ ↦ Real.exp (-(lam * y))) ρ :=
    Integrable.of_bound (by fun_prop) 1 (hae_pos.mono fun y hy ↦ by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact Real.exp_le_one_iff.mpr (by nlinarith))
  have hlap_ρ : ∫ y, Real.exp (-(lam * y)) ∂ρ = (∫ w, Real.exp (-(u * w)) ∂ν) ^ k := by
    rw [show ρ = rescaledBlockSumLaw ν γ k from rfl, rescaledBlockSumLaw_def,
      integral_map (by fun_prop) (by fun_prop)]
    have hcongr : (fun w : Fin k → ℝ ↦ Real.exp (-(lam * ((k : ℝ) ^ (-(1 / γ)) * ∑ i, w i)))) =
        fun w : Fin k → ℝ ↦ ∏ i : Fin k, Real.exp (-(u * w i)) := by
      funext w; rw [← Real.exp_sum]; congr 1
      simp only [u, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hcongr, MeasureTheory.integral_fintype_prod_eq_pow (fun x : ℝ ↦ Real.exp (-(u * x))),
      Fintype.card_fin]
  have hsplit_c : (fun y : ℝ ↦ ENNReal.ofReal (lam ^ (r - 1) * Real.exp (-(lam * y)))) =
      fun y : ℝ ↦ ENNReal.ofReal (lam ^ (r - 1)) * ENNReal.ofReal (Real.exp (-(lam * y))) :=
    funext fun _ ↦ ENNReal.ofReal_mul (Real.rpow_nonneg hlam.le _)
  rw [hsplit_c, lintegral_const_mul _ (by fun_prop),
    ← ofReal_integral_eq_lintegral_ofReal hint_ρ (Filter.Eventually.of_forall fun _ ↦
      Real.exp_nonneg _),
    hlap_ρ, ← ENNReal.ofReal_mul (Real.rpow_nonneg hlam.le _)]

/-- Under `HasPowerLawTail ν A γ` (`A > 0`, `γ > 0`) and `HasPolyLowerTail ν κ'` (`κ' > 0`), for
every `r > 0` there exists `C > 0` such that eventually for all `k : ℕ`, `rescaledBlockSumLaw ν γ k`
has no atom at `0`, `x ↦ x ^ (-r)` is integrable, and its integral is bounded by `C`. -/
theorem eventually_integrable_and_integral_rpow_neg_rescaledBlockSumLaw
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν0 : ν (Set.Iio 0) = 0)
    {A γ κ' r : ℝ} (hA : 0 < A) (hγ0 : 0 < γ) (hκ' : 0 < κ') (hr : 0 < r)
    (htail : HasPowerLawTail ν A γ) (hlow : HasPolyLowerTail ν κ') :
    ∃ C > 0, ∀ᶠ k : ℕ in atTop,
      rescaledBlockSumLaw ν γ k {0} = 0 ∧
      Integrable (fun x : ℝ ↦ x ^ (-r)) (rescaledBlockSumLaw ν γ k) ∧
      (∫ x, x ^ (-r) ∂rescaledBlockSumLaw ν γ k) ≤ C := by
  let φ : ℝ → ℝ := fun u ↦ ∫ w, Real.exp (-(u * w)) ∂ν
  have hae_nn : ∀ᵐ w ∂ν, 0 ≤ w := ae_nonneg_of_Iio_zero' hν0
  have hφ_int : ∀ {u : ℝ}, 0 ≤ u → Integrable (fun w : ℝ ↦ Real.exp (-(u * w))) ν := fun hu ↦
    Integrable.of_bound (by fun_prop) 1 (hae_nn.mono fun w hw ↦ by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact Real.exp_le_one_iff.mpr (by nlinarith))
  have hφ_nonneg : ∀ {u : ℝ}, 0 ≤ u → 0 ≤ φ u := fun _ ↦
    integral_nonneg fun _ ↦ Real.exp_nonneg _
  have hφ_anti : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → φ b ≤ φ a := fun ha hab ↦
    integral_mono_ae (hφ_int (ha.trans hab)) (hφ_int ha)
      (hae_nn.mono fun _ _ ↦ Real.exp_le_exp.mpr (by nlinarith))
  -- Regime 1: small u ∈ (0, u₁]
  rw [hasPowerLawTail_def] at htail
  rcases Filter.eventually_atTop.mp (htail.eventually (eventually_gt_nhds (half_lt_self hA)))
    with ⟨X₀, hX₀⟩
  let u₁ : ℝ := (max X₀ 1)⁻¹
  have hu₁_pos : 0 < u₁ := inv_pos.mpr (zero_lt_one.trans_le (le_max_right X₀ 1))
  let c₁ : ℝ := A / 4
  have hc₁_pos : 0 < c₁ := by positivity
  have hφ_small : ∀ u ∈ Set.Ioc 0 u₁, φ u ≤ Real.exp (-(c₁ * u ^ γ)) := by
    intro u ⟨hu0, hu_le⟩
    have hux : max X₀ 1 ≤ u⁻¹ := by rw [← inv_inv (max X₀ 1)]; exact inv_anti₀ hu0 hu_le
    have htail_u : (A / 2) * u ^ γ ≤ ν.real (Set.Ioi u⁻¹) := by
      have h1 := (hX₀ u⁻¹ ((le_max_left X₀ 1).trans hux)).le
      calc (A / 2) * u ^ γ ≤ ((u⁻¹) ^ γ * ν.real (Set.Ioi u⁻¹)) * u ^ γ :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hu0.le _)
        _ = ν.real (Set.Ioi u⁻¹) := by
            rw [mul_right_comm, ← Real.mul_rpow (inv_nonneg.mpr hu0.le) hu0.le,
              inv_mul_cancel₀ hu0.ne', Real.one_rpow, one_mul]
    have hsub_eq : 1 - φ u = ∫ w, (1 - Real.exp (-(u * w))) ∂ν := by
      dsimp only [φ]
      rw [integral_sub (integrable_const 1) (hφ_int hu0.le), integral_const,
        probReal_univ, one_smul]
    have hset_le : ν.real (Set.Ioi u⁻¹) * (1 / 2) ≤ ∫ w, (1 - Real.exp (-(u * w))) ∂ν := by
      calc ν.real (Set.Ioi u⁻¹) * (1 / 2) = ∫ _ in Set.Ioi u⁻¹, (1 / 2 : ℝ) ∂ν := by
            rw [setIntegral_const, smul_eq_mul]
        _ ≤ ∫ w in Set.Ioi u⁻¹, (1 - Real.exp (-(u * w))) ∂ν := by
            refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
              ((integrable_const 1).sub (hφ_int hu0.le)).integrableOn
              measurableSet_Ioi fun w hw ↦ ?_
            have huw : 1 ≤ u * w := by
              have hlt := mul_lt_mul_of_pos_left hw hu0
              rw [mul_inv_cancel₀ hu0.ne'] at hlt
              exact hlt.le
            have hexp1 : Real.exp (-(u * w)) ≤ 1 / 2 := by
              have hle1 : Real.exp (-(u * w)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
              have hle2 : Real.exp (-1) ≤ 1 / 2 := by
                rw [Real.exp_neg, one_div]
                exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp 1])
              exact hle1.trans hle2
            linarith
        _ ≤ ∫ w, (1 - Real.exp (-(u * w))) ∂ν :=
            setIntegral_le_integral ((integrable_const 1).sub (hφ_int hu0.le))
              (hae_nn.mono fun _ _ ↦ sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))
    have hone_sub : c₁ * u ^ γ ≤ 1 - φ u := by
      rw [hsub_eq]; dsimp only [c₁] at *
      linarith [mul_le_mul_of_nonneg_right htail_u (by positivity : (0 : ℝ) ≤ 1 / 2)]
    linarith [Real.add_one_le_exp (-(c₁ * u ^ γ))]
  -- Regime 3: large u ≥ u₂ via polynomial lower tail
  rcases (hasPolyLowerTail_def ν κ').mp hlow with ⟨x₀, hx₀_pos, C₀, hC₀_pos, hlow_bd⟩
  let δ : ℝ := κ' / 2
  have hδ_pos : 0 < δ := half_pos hκ'
  let C₂ : ℝ := C₀ + 1
  have hC₂_pos : 0 < C₂ := by positivity
  have hev_large : ∀ᶠ u : ℝ in atTop, φ u ≤ C₂ * u ^ (-δ) ∧ C₂ * u ^ (-δ) ≤ Real.exp (-1) := by
    have ht2 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero κ' 1 zero_lt_one).comp
      (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / 2))
    have ht3 : Tendsto (fun u : ℝ ↦ C₂ * u ^ (-δ)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hδ_pos).const_mul C₂
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      (tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 1 / 2)).eventually
        (eventually_lt_nhds hx₀_pos),
      ht2.eventually (eventually_lt_nhds zero_lt_one),
      ht3.eventually (eventually_lt_nhds (Real.exp_pos (-1)))] with u hu1 hux₀ hexp_lt hexp1
    refine ⟨?_, hexp1.le⟩
    have hu0 : 0 < u := zero_lt_one.trans_le hu1
    let y : ℝ := u ^ (-(1 / 2 : ℝ))
    have hexp_bd : Real.exp (-u ^ (1 / 2 : ℝ)) ≤ u ^ (-δ) := by
      have h1 : u ^ δ * Real.exp (-u ^ (1 / 2 : ℝ)) ≤ 1 := by
        have heq : (u ^ (1 / 2 : ℝ)) ^ κ' = u ^ δ := by
          rw [← Real.rpow_mul hu0.le]; congr 1; dsimp only [δ]; ring
        have hlt : (u ^ (1 / 2 : ℝ)) ^ κ' * Real.exp (-1 * u ^ (1 / 2 : ℝ)) ≤ 1 := hexp_lt.le
        rwa [heq, neg_one_mul] at hlt
      calc Real.exp (-u ^ (1 / 2 : ℝ))
          = (u ^ δ * Real.exp (-u ^ (1 / 2 : ℝ))) * u ^ (-δ) := by
            rw [mul_right_comm, ← Real.rpow_add hu0, add_neg_cancel, Real.rpow_zero, one_mul]
        _ ≤ u ^ (-δ) := by simpa using mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hu0.le _)
    have hpt : ∀ᵐ w ∂ν, Real.exp (-(u * w)) ≤
        (Set.Iic y).indicator (fun _ ↦ (1 : ℝ)) w + Real.exp (-u ^ (1 / 2 : ℝ)) := by
      filter_upwards [hae_nn] with w hw
      by_cases hwy : w ≤ y
      · rw [Set.indicator_of_mem hwy]
        linarith [Real.exp_le_one_iff.mpr (by nlinarith : -(u * w) ≤ 0),
          Real.exp_pos (-u ^ (1 / 2 : ℝ))]
      · rw [Set.indicator_of_notMem hwy, zero_add]; push Not at hwy
        have hy_eq : u * y = u ^ (1 / 2 : ℝ) := by
          dsimp only [y]; rw [← Real.rpow_one_add' hu0.le (by norm_num)]; norm_num
        exact Real.exp_le_exp.mpr (by linarith [mul_lt_mul_of_pos_left hwy hu0])
    have hint_rhs : Integrable (fun w : ℝ ↦
        (Set.Iic y).indicator (fun _ ↦ (1 : ℝ)) w + Real.exp (-u ^ (1 / 2 : ℝ))) ν :=
      ((integrable_const (1 : ℝ)).indicator measurableSet_Iic).add (integrable_const _)
    have hint_le := integral_mono_ae (hφ_int hu0.le) hint_rhs hpt
    rw [integral_add ((integrable_const (1 : ℝ)).indicator measurableSet_Iic) (integrable_const _),
      integral_indicator measurableSet_Iic, setIntegral_const, integral_const, probReal_univ,
      smul_eq_mul, mul_one, one_smul] at hint_le
    have hν_y : ν.real (Set.Iic y) ≤ C₀ * u ^ (-δ) := by
      have hy_rpow : y ^ κ' = u ^ (-δ) := by
        dsimp only [y, δ]; rw [← Real.rpow_mul hu0.le]; congr 1; ring
      simpa [hy_rpow] using hlow_bd y ⟨Real.rpow_pos_of_pos hu0 _, hux₀.le⟩
    dsimp only [C₂]; linarith
  rcases Filter.eventually_atTop.mp hev_large with ⟨U₀, hU₀⟩
  let u₂ : ℝ := max (max U₀ 1) u₁
  have hu₂_ge_one : 1 ≤ u₂ := (le_max_right U₀ 1).trans (le_max_left _ _)
  have hu₂_pos : 0 < u₂ := zero_lt_one.trans_le hu₂_ge_one
  have hu₁_le_u₂ : u₁ ≤ u₂ := le_max_right _ _
  have hφ_large : ∀ u ≥ u₂, φ u ≤ C₂ * u ^ (-δ) ∧ C₂ * u ^ (-δ) ≤ Real.exp (-1) :=
    fun u hu ↦ hU₀ u (((le_max_left U₀ 1).trans (le_max_left _ _)).trans hu)
  let k₀ : ℕ := Nat.ceil ((r + 1) / δ) + 1
  have hk₀_pos : 0 < k₀ := Nat.succ_pos _
  have hk₀_δ : r + 1 ≤ (k₀ : ℝ) * δ := by
    have h1 := (div_le_iff₀ hδ_pos).mp (Nat.le_ceil ((r + 1) / δ))
    dsimp only [k₀]; push_cast; linarith
  let I₁_val : ℝ := c₁ ^ (-r / γ) * (1 / γ) * Real.Gamma (r / γ)
  have hI₁_pos : 0 < I₁_val := mul_pos (mul_pos (Real.rpow_pos_of_pos hc₁_pos _)
    (one_div_pos.mpr hγ0)) (Real.Gamma_pos_of_pos (div_pos hr hγ0))
  have hI₁_eq : ∫⁻ lam in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (lam ^ (r - 1) * Real.exp (-c₁ * lam ^ γ)) = ENNReal.ofReal I₁_val := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith) hγ0 hc₁_pos)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun lam hlam ↦
        mul_nonneg (Real.rpow_nonneg hlam.out.le _) (Real.exp_nonneg _)),
      integral_rpow_mul_exp_neg_mul_rpow hγ0 (by linarith) hc₁_pos]
    simp [I₁_val]
  let I₃_val : ℝ := ∫ lam in Set.Ioi (1 : ℝ), lam ^ (r - 1 - (k₀ : ℝ) * δ)
  have hI₃_eq : ∫⁻ lam in Set.Ioi (1 : ℝ),
      ENNReal.ofReal (lam ^ (r - 1 - (k₀ : ℝ) * δ)) = ENNReal.ofReal I₃_val :=
    (ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun lam hlam ↦
        Real.rpow_nonneg (zero_lt_one.trans hlam).le _)).symm
  let a_mid : ℝ := c₁ * u₁ ^ γ
  have htend_mid : Tendsto (fun k : ℕ ↦
      (Real.exp (-a_mid)) ^ k * ((u₂ ^ r / r) * (k : ℝ) ^ (r / γ))) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (r / γ) a_mid
      (mul_pos hc₁_pos (Real.rpow_pos_of_pos hu₁_pos _))).comp
      tendsto_natCast_atTop_atTop).const_mul (u₂ ^ r / r)
    rw [mul_zero] at h
    exact h.congr fun k ↦ by dsimp only [Function.comp_apply]; rw [← Real.exp_nat_mul]; ring_nf
  have htend_tail : Tendsto (fun k : ℕ ↦
      C₂ ^ k₀ * (k : ℝ) ^ ((k₀ : ℝ) * δ / γ) * (Real.exp (-1)) ^ (k - k₀) * I₃_val)
      atTop (𝓝 0) := by
    have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((k₀ : ℝ) * δ / γ) 1 zero_lt_one).comp
      tendsto_natCast_atTop_atTop).const_mul (C₂ ^ k₀ * Real.exp k₀ * I₃_val)
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop k₀] with k hk
    dsimp only [Function.comp_apply]
    have hexp_split : Real.exp k₀ * Real.exp (-1 * (k : ℝ)) = (Real.exp (-1)) ^ (k - k₀) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; rw [Nat.cast_sub hk]; ring
    calc C₂ ^ k₀ * Real.exp k₀ * I₃_val * ((k : ℝ) ^ ((k₀ : ℝ) * δ / γ) * Real.exp (-1 * (k : ℝ)))
        = C₂ ^ k₀ * (k : ℝ) ^ ((k₀ : ℝ) * δ / γ) *
            (Real.exp k₀ * Real.exp (-1 * (k : ℝ))) * I₃_val := by ring
      _ = C₂ ^ k₀ * (k : ℝ) ^ ((k₀ : ℝ) * δ / γ) * (Real.exp (-1)) ^ (k - k₀) * I₃_val := by
          rw [hexp_split]
  let C : ℝ := (I₁_val + 2) / Real.Gamma r
  have hGamma_pos : 0 < Real.Gamma r := Real.Gamma_pos_of_pos hr
  refine ⟨C, div_pos (by linarith) hGamma_pos, ?_⟩
  filter_upwards [eventually_ge_atTop k₀,
    htend_mid.eventually (eventually_lt_nhds zero_lt_one),
    htend_tail.eventually (eventually_lt_nhds zero_lt_one)] with k hk_ge hmid_lt htail_lt
  have hk_pos : 0 < k := hk₀_pos.trans_le hk_ge
  have hk_cast_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  let ρk := rescaledBlockSumLaw ν γ k
  have hae_pos : ∀ᵐ x ∂ρk, 0 < x := ae_pos_rescaledBlockSumLaw hν0 hκ' hlow γ hk_pos
  have hzero_atom : ρk {0} = 0 :=
    measure_eq_zero_iff_ae_notMem.mpr (hae_pos.mono fun _ hx hmem ↦ hx.ne' hmem)
  let S : ℝ := (k : ℝ) ^ (1 / γ)
  have hS_ge_one : 1 ≤ S := Real.one_le_rpow (Nat.one_le_cast.mpr hk_pos) (by positivity)
  have hS_pos : 0 < S := zero_lt_one.trans_le hS_ge_one
  have hS_inv : (k : ℝ) ^ (-(1 / γ)) = S⁻¹ := Real.rpow_neg hk_cast_pos.le (1 / γ)
  let L₁ : ℝ := u₁ * S
  let L₂ : ℝ := u₂ * S
  have hL₁_pos : 0 < L₁ := mul_pos hu₁_pos hS_pos
  have hL₁_le_L₂ : L₁ ≤ L₂ := mul_le_mul_of_nonneg_right hu₁_le_u₂ hS_pos.le
  have hL₂_ge_one : 1 ≤ L₂ := one_le_mul_of_one_le_of_one_le hu₂_ge_one hS_ge_one
  let F : ℝ → ℝ≥0∞ := fun lam ↦
    ENNReal.ofReal (lam ^ (r - 1) * (φ (lam * (k : ℝ) ^ (-(1 / γ)))) ^ k)
  have hbd1 : ∫⁻ lam in Set.Ioc 0 L₁, F lam ≤ ENNReal.ofReal I₁_val := by
    refine (setLIntegral_mono' measurableSet_Ioc fun lam hlam ↦ ?_).trans
      ((lintegral_mono_set Set.Ioc_subset_Ioi_self).trans_eq hI₁_eq)
    let u := lam * (k : ℝ) ^ (-(1 / γ))
    have hu_pos : 0 < u := mul_pos hlam.1 (Real.rpow_pos_of_pos hk_cast_pos _)
    have hu_le : u ≤ u₁ := by
      dsimp only [u]; rw [hS_inv]
      exact (mul_le_mul_of_nonneg_right hlam.2 (inv_nonneg.mpr hS_pos.le)).trans_eq
        (mul_inv_cancel_right₀ hS_pos.ne' u₁)
    have hpow : (φ u) ^ k ≤ Real.exp (-c₁ * lam ^ γ) := by
      calc (φ u) ^ k ≤ (Real.exp (-(c₁ * u ^ γ))) ^ k :=
            pow_le_pow_left₀ (hφ_nonneg hu_pos.le) (hφ_small u ⟨hu_pos, hu_le⟩) k
        _ = Real.exp (-c₁ * lam ^ γ) := by
            rw [← Real.exp_nat_mul]; congr 1
            have hu_rpow : u ^ γ = lam ^ γ * (k : ℝ) ^ (-1 : ℝ) := by
              dsimp only [u]
              rw [Real.mul_rpow hlam.1.le (by positivity), ← Real.rpow_mul hk_cast_pos.le,
                neg_mul, one_div_mul_cancel hγ0.ne']
            rw [hu_rpow, Real.rpow_neg_one]; field_simp [hk_cast_pos.ne']
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hlam.1.le _))
  have hbd2 : ∫⁻ lam in Set.Ioc L₁ L₂, F lam ≤ ENNReal.ofReal 1 := by
    have hL₂_pos : 0 < L₂ := hL₁_pos.trans_le hL₁_le_L₂
    have hint_rpow : IntegrableOn (fun lam : ℝ ↦ (Real.exp (-a_mid)) ^ k * lam ^ (r - 1))
        (Set.Ioc 0 L₂) volume :=
      ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := L₂) (by linarith)).1).const_mul _
    have hint_val : ∫ lam in Set.Ioc 0 L₂, (Real.exp (-a_mid)) ^ k * lam ^ (r - 1) =
        (Real.exp (-a_mid)) ^ k * ((u₂ ^ r / r) * (k : ℝ) ^ (r / γ)) := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le hL₂_pos.le,
        integral_rpow (Or.inl (by linarith : -1 < r - 1)), sub_add_cancel,
        Real.zero_rpow hr.ne', sub_zero]
      congr 1; dsimp only [L₂, S]
      rw [Real.mul_rpow hu₂_pos.le (by positivity), ← Real.rpow_mul hk_cast_pos.le,
        one_div_mul_eq_div, div_mul_eq_mul_div]
    calc ∫⁻ lam in Set.Ioc L₁ L₂, F lam
        ≤ ∫⁻ lam in Set.Ioc L₁ L₂,
            ENNReal.ofReal ((Real.exp (-a_mid)) ^ k * lam ^ (r - 1)) := by
          refine setLIntegral_mono' measurableSet_Ioc fun lam hlam ↦ ?_
          have hlam0 : 0 < lam := hL₁_pos.trans hlam.1
          let u := lam * (k : ℝ) ^ (-(1 / γ))
          have hu_ge : u₁ ≤ u := by
            dsimp only [u]; rw [hS_inv]
            exact (mul_inv_cancel_right₀ hS_pos.ne' u₁).symm.trans_le
              (mul_le_mul_of_nonneg_right hlam.1.le (inv_nonneg.mpr hS_pos.le))
          have hpow : (φ u) ^ k ≤ (Real.exp (-a_mid)) ^ k :=
            pow_le_pow_left₀ (hφ_nonneg (hu₁_pos.le.trans hu_ge))
              ((hφ_anti hu₁_pos.le hu_ge).trans (hφ_small u₁ ⟨hu₁_pos, le_rfl⟩)) k
          rw [mul_comm ((Real.exp (-a_mid)) ^ k)]
          exact ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hlam0.le _))
      _ ≤ ∫⁻ lam in Set.Ioc 0 L₂,
            ENNReal.ofReal ((Real.exp (-a_mid)) ^ k * lam ^ (r - 1)) :=
          lintegral_mono_set (Set.Ioc_subset_Ioc_left hL₁_pos.le)
      _ = ENNReal.ofReal (∫ lam in Set.Ioc 0 L₂, (Real.exp (-a_mid)) ^ k * lam ^ (r - 1)) :=
          (ofReal_integral_eq_lintegral_ofReal hint_rpow
            (ae_restrict_of_forall_mem measurableSet_Ioc fun lam hlam ↦
              mul_nonneg (pow_nonneg (Real.exp_nonneg _) k) (Real.rpow_nonneg hlam.1.le _))).symm
      _ ≤ ENNReal.ofReal 1 := by rw [hint_val]; exact ENNReal.ofReal_le_ofReal hmid_lt.le
  have hbd3 : ∫⁻ lam in Set.Ioi L₂, F lam ≤ ENNReal.ofReal 1 := by
    let pref : ℝ := C₂ ^ k₀ * (k : ℝ) ^ ((k₀ : ℝ) * δ / γ) * (Real.exp (-1)) ^ (k - k₀)
    have hpref_nn : 0 ≤ pref := by positivity
    calc ∫⁻ lam in Set.Ioi L₂, F lam
        ≤ ∫⁻ lam in Set.Ioi L₂,
            ENNReal.ofReal (pref * lam ^ (r - 1 - (k₀ : ℝ) * δ)) := by
          refine setLIntegral_mono' measurableSet_Ioi fun lam hlam ↦ ?_
          have hlam0 : 0 < lam := (zero_lt_one.trans_le hL₂_ge_one).trans hlam
          let u := lam * (k : ℝ) ^ (-(1 / γ))
          have hu_ge : u₂ ≤ u := by
            dsimp only [u]; rw [hS_inv]
            exact (mul_inv_cancel_right₀ hS_pos.ne' u₂).symm.trans_le
              (mul_le_mul_of_nonneg_right hlam.out.le (inv_nonneg.mpr hS_pos.le))
          rcases hφ_large u hu_ge with ⟨hφ1, hφ2⟩
          have hφ_nn : 0 ≤ φ u := hφ_nonneg (hu₂_pos.le.trans hu_ge)
          have hpow1 : (φ u) ^ k₀ ≤
              C₂ ^ k₀ * (k : ℝ) ^ ((k₀ : ℝ) * δ / γ) * lam ^ (-(k₀ : ℝ) * δ) := by
            calc (φ u) ^ k₀ ≤ (C₂ * u ^ (-δ)) ^ k₀ := pow_le_pow_left₀ hφ_nn hφ1 k₀
              _ = C₂ ^ k₀ * (u ^ (-δ)) ^ (k₀ : ℝ) := by rw [mul_pow, Real.rpow_natCast]
              _ = C₂ ^ k₀ * (k : ℝ) ^ ((k₀ : ℝ) * δ / γ) * lam ^ (-(k₀ : ℝ) * δ) := by
                  dsimp only [u]
                  rw [Real.mul_rpow hlam0.le (by positivity), Real.mul_rpow (by positivity)
                    (by positivity), ← Real.rpow_mul hlam0.le, ← Real.rpow_mul hk_cast_pos.le,
                    ← Real.rpow_mul hk_cast_pos.le, show -δ * (k₀ : ℝ) = -(k₀ : ℝ) * δ by ring,
                    show -(1 / γ) * -δ * (k₀ : ℝ) = (k₀ : ℝ) * δ / γ by ring]
                  ring
          have hpow2 : (φ u) ^ (k - k₀) ≤ (Real.exp (-1)) ^ (k - k₀) :=
            pow_le_pow_left₀ hφ_nn (hφ1.trans hφ2) (k - k₀)
          refine ENNReal.ofReal_le_ofReal ?_
          calc lam ^ (r - 1) * (φ u) ^ k
              = lam ^ (r - 1) * ((φ u) ^ k₀ * (φ u) ^ (k - k₀)) := by
                rw [← pow_add, Nat.add_sub_of_le hk_ge]
            _ ≤ lam ^ (r - 1) *
                  ((C₂ ^ k₀ * (k : ℝ) ^ ((k₀ : ℝ) * δ / γ) * lam ^ (-(k₀ : ℝ) * δ)) *
                  (Real.exp (-1)) ^ (k - k₀)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul hpow1 hpow2 (pow_nonneg hφ_nn _) (by positivity))
                  (Real.rpow_nonneg hlam0.le _)
            _ = pref * lam ^ (r - 1 - (k₀ : ℝ) * δ) := by
                rw [show lam ^ (r - 1) * ((C₂ ^ k₀ * (k : ℝ) ^ ((k₀ : ℝ) * δ / γ) *
                    lam ^ (-(k₀ : ℝ) * δ)) * (Real.exp (-1)) ^ (k - k₀)) =
                  pref * (lam ^ (r - 1) * lam ^ (-(k₀ : ℝ) * δ)) by dsimp only [pref]; ring,
                  ← Real.rpow_add hlam0, sub_eq_add_neg (_ - 1), neg_mul]
      _ ≤ ∫⁻ lam in Set.Ioi (1 : ℝ),
            ENNReal.ofReal (pref * lam ^ (r - 1 - (k₀ : ℝ) * δ)) :=
          lintegral_mono_set (Set.Ioi_subset_Ioi hL₂_ge_one)
      _ = ENNReal.ofReal (pref * I₃_val) := by
          have hsplit_p :
              (fun lam : ℝ ↦ ENNReal.ofReal (pref * lam ^ (r - 1 - (k₀ : ℝ) * δ))) =
              fun lam : ℝ ↦
                ENNReal.ofReal pref * ENNReal.ofReal (lam ^ (r - 1 - (k₀ : ℝ) * δ)) :=
            funext fun _ ↦ ENNReal.ofReal_mul hpref_nn
          rw [hsplit_p, lintegral_const_mul _ (by fun_prop), hI₃_eq,
            ← ENNReal.ofReal_mul hpref_nn]
      _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal htail_lt.le
  have htot_F : ∫⁻ lam in Set.Ioi (0 : ℝ), F lam ≤ ENNReal.ofReal (I₁_val + 2) := by
    rw [show Set.Ioi (0 : ℝ) = Set.Ioc 0 L₁ ∪ Set.Ioc L₁ L₂ ∪ Set.Ioi L₂ by
      rw [Set.Ioc_union_Ioc_eq_Ioc hL₁_pos.le hL₁_le_L₂,
        Set.Ioc_union_Ioi_eq_Ioi (hL₁_pos.le.trans hL₁_le_L₂)]]
    calc ∫⁻ lam in Set.Ioc 0 L₁ ∪ Set.Ioc L₁ L₂ ∪ Set.Ioi L₂, F lam
        ≤ (∫⁻ lam in Set.Ioc 0 L₁ ∪ Set.Ioc L₁ L₂, F lam) + ∫⁻ lam in Set.Ioi L₂, F lam :=
          lintegral_union_le F (Set.Ioc 0 L₁ ∪ Set.Ioc L₁ L₂) (Set.Ioi L₂)
      _ ≤ ((∫⁻ lam in Set.Ioc 0 L₁, F lam) + ∫⁻ lam in Set.Ioc L₁ L₂, F lam) +
            ∫⁻ lam in Set.Ioi L₂, F lam := by
          gcongr; exact lintegral_union_le F (Set.Ioc 0 L₁) (Set.Ioc L₁ L₂)
      _ ≤ ENNReal.ofReal I₁_val + ENNReal.ofReal 1 + ENNReal.ofReal 1 :=
          add_le_add (add_le_add hbd1 hbd2) hbd3
      _ = ENNReal.ofReal (I₁_val + 2) := by
          rw [← ENNReal.ofReal_add hI₁_pos.le zero_le_one,
            ← ENNReal.ofReal_add (by linarith) zero_le_one]
          ring_nf
  have hlint_y : ∫⁻ y, ENNReal.ofReal (y ^ (-r)) ∂ρk ≤ ENNReal.ofReal C := by
    refine (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hGamma_pos).ne'
      ENNReal.ofReal_ne_top).mp ?_
    rw [lintegral_rpow_neg_rescaledBlockSumLaw hν0 hκ' hr hlow γ hk_pos,
      ← ENNReal.ofReal_mul hGamma_pos.le,
      show Real.Gamma r * C = I₁_val + 2 from mul_div_cancel₀ _ hGamma_pos.ne']
    exact htot_F
  have hint_y : Integrable (fun x : ℝ ↦ x ^ (-r)) ρk := by
    refine ⟨(measurable_id.pow_const (-r)).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_congr_ae (hae_pos.mono fun x hx ↦
      Real.eNorm_eq_ofReal (Real.rpow_nonneg hx.le _))]
    exact lt_of_le_of_lt hlint_y ENNReal.ofReal_lt_top
  refine ⟨hzero_atom, hint_y, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (hae_pos.mono fun x hx ↦ Real.rpow_nonneg hx.le _)
    (measurable_id.pow_const (-r)).aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_y).trans_eq
    (ENNReal.toReal_ofReal (div_pos (by linarith) hGamma_pos).le)

/-- Under `HasPowerLawTail μ A α` (`0 < A`, `0 < α < β`), `HasPolyLowerTail μ κ` (`0 < κ`), and
`2 ≤ m`, for every `r > 0` there exists `C > 0` such that eventually for all renormalisation scales
`ℓ : ℕ`, `rescaledBlockPowerLaw μ β (α / β) m ℓ` puts zero mass at `0`, `x ↦ x ^ (-r)` is
integrable, and its negative `r`-th moment is uniformly bounded by `C`. -/
theorem eventually_integrable_and_integral_rpow_neg_rescaledBlockPowerLaw
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ0 : μ (Set.Iio 0) = 0)
    {A α β κ r : ℝ} (hA : 0 < A) (hα : 0 < α) (hαβ : α < β) (hκ : 0 < κ) (hr : 0 < r)
    (htail : HasPowerLawTail μ A α) (hlow : HasPolyLowerTail μ κ)
    {m : ℕ} (hm : 2 ≤ m) :
    ∃ C > 0, ∀ᶠ ℓ : ℕ in atTop,
      (rescaledBlockPowerLaw μ β (α / β) m ℓ) {0} = 0 ∧
      Integrable (fun x : ℝ ↦ x ^ (-r)) (rescaledBlockPowerLaw μ β (α / β) m ℓ) ∧
      (∫ x, x ^ (-r) ∂rescaledBlockPowerLaw μ β (α / β) m ℓ) ≤ C := by
  have hβ : 0 < β := hα.trans hαβ
  let _ : IsProbabilityMeasure (μ.map (fun x : ℝ ↦ x ^ β)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  rcases eventually_integrable_and_integral_rpow_neg_rescaledBlockSumLaw
    (measure_map_rpow_Iio_zero hμ0 β) hA (div_pos hα hβ) (div_pos hκ hβ) hr
    (htail.map_rpow hμ0 hβ) (hlow.map_rpow hμ0 hβ) with ⟨C, hC, hev⟩
  refine ⟨C, hC, ((tendsto_pow_atTop_of_two_le hm).eventually hev).mono fun ℓ hℓ ↦ ?_⟩
  rwa [rescaledBlockPowerLaw_def]

end UniformNegativeMoments

end Papers.arxiv_2607_12459
