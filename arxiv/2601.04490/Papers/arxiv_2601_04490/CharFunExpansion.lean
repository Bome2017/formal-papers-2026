module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armen Petrosyan, "A Weighted Kolmogorov
   Metric under Sub-Cubic Moments: Admissible Parameters and an Obstruction", arXiv:2601.04490
   (v2), https://arxiv.org/abs/2601.04490. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_04490.Defs
public import TauCeti.Probability.Distributions.StudentT.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

import Papers.arxiv_2601_04490.TruncationAndMoments
import TauCeti.Probability.Distributions.StudentT.Moments
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Symmetric Regularly Varying Tails and Characteristic Function Expansions

This module formalizes Assumption 3.2 (`ass:RV`), the exact moment dichotomy, the Student-$t$
witness, Lemma 3.3 (`lem:cf`), and Lemma 3.4 (`lem:cfZn`) of
`esson_born.tex` (`arXiv:2601.04490v2`) inside
`namespace Papers.arxiv_2601_04490` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_04490.HasSymmetricRegVarTail`,
  `Papers.arxiv_2601_04490.hasSymmetricRegVarTail_iff`,
  `Papers.arxiv_2601_04490.hasSymmetricRegVarTail_iff_exists_eps`,
  `Papers.arxiv_2601_04490.hasSymmetricRegVarTail_iff_eventually_exists_eps`.
* `Papers.arxiv_2601_04490.integrable_rpow_of_hasSymmetricRegVarTail`,
  `Papers.arxiv_2601_04490.not_integrable_rpow_of_hasSymmetricRegVarTail`,
  `Papers.arxiv_2601_04490.integral_eq_zero_of_hasSymmetricRegVarTail`,
  `Papers.arxiv_2601_04490.hasSubCubicMoment_of_hasSymmetricRegVarTail`,
  `Papers.arxiv_2601_04490.not_integrable_cube_of_hasSymmetricRegVarTail`,
  `Papers.arxiv_2601_04490.hasSymmetricRegVarTail_studentTMeasure`.
* `Papers.arxiv_2601_04490.kappaAlpha`,
  `Papers.arxiv_2601_04490.kappaAlpha_def`,
  `Papers.arxiv_2601_04490.integrableOn_kappaAlpha`,
  `Papers.arxiv_2601_04490.kappaAlpha_pos`,
  `Papers.arxiv_2601_04490.charFun_eq_integral_cos_of_symm`,
  `Papers.arxiv_2601_04490.charFun_im_eq_zero_of_symm`,
  `Papers.arxiv_2601_04490.lem_cf_tendsto`,
  `Papers.arxiv_2601_04490.lem_cf_isLittleO`.
* `Papers.arxiv_2601_04490.kappaStar`,
  `Papers.arxiv_2601_04490.kappaStar_def`,
  `Papers.arxiv_2601_04490.kappaStar_pos`,
  `Papers.arxiv_2601_04490.charFun_stdPartialSum_eq_pow`,
  `Papers.arxiv_2601_04490.charFun_stdPartialSum_im_eq_zero`,
  `Papers.arxiv_2601_04490.lem_cfZn_uniform`,
  `Papers.arxiv_2601_04490.lem_cfZn_uniform_abs`.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_04490

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped Topology ENNReal Real

/-! ### 1. Assumption 3.2 (`ass:RV`), Moment Dichotomy, and Student-$t$ Witness -/

/-- Assumption 3.2: $X$ is symmetric, $\mathrm{Var}(X) \in (0, \infty)$,
$\alpha \in (2, 3)$, $c_0 > 0$, and $x^\alpha P(|X| > x) \to c_0$ as $x \to \infty$. -/
def HasSymmetricRegVarTail {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω)
    (α c₀ : ℝ) : Prop :=
  AEMeasurable X P ∧ P.map (fun ω ↦ -X ω) = P.map X ∧ 0 < Var[X; P] ∧
    2 < α ∧ α < 3 ∧ 0 < c₀ ∧
    Tendsto (fun x : ℝ ↦ x ^ α * P.real {ω | x < |X ω|}) atTop (𝓝 c₀)

/-- Characterization of `HasSymmetricRegVarTail`. -/
@[simp]
lemma hasSymmetricRegVarTail_iff {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {P : Measure Ω}
    {α c₀ : ℝ} :
    HasSymmetricRegVarTail X P α c₀ ↔
      AEMeasurable X P ∧ P.map (fun ω ↦ -X ω) = P.map X ∧ 0 < Var[X; P] ∧
        2 < α ∧ α < 3 ∧ 0 < c₀ ∧
        Tendsto (fun x : ℝ ↦ x ^ α * P.real {ω | x < |X ω|}) atTop (𝓝 c₀) :=
  Iff.rfl

private lemma tail_eq_of_eps_def {α c₀ x y : ℝ} (hc₀ : c₀ ≠ 0) (hx : 0 < x) :
    y = c₀ * x ^ (-α) * (1 + (x ^ α * y / c₀ - 1)) := by
  have hpow : x ^ (-α) * x ^ α = 1 := by
    rw [← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero]
  calc y = (x ^ (-α) * x ^ α) * y := by rw [hpow, one_mul]
    _ = c₀ * x ^ (-α) * (1 + (x ^ α * y / c₀ - 1)) := by field_simp [hc₀]; ring

private lemma mul_rpow_eq_of_tail_rep {α c₀ x e : ℝ} (hx : 0 < x) :
    x ^ α * (c₀ * x ^ (-α) * (1 + e)) = c₀ * (1 + e) := by
  have hpow : x ^ α * x ^ (-α) = 1 := by
    rw [← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero]
  calc x ^ α * (c₀ * x ^ (-α) * (1 + e)) = c₀ * (x ^ α * x ^ (-α)) * (1 + e) := by ring
    _ = c₀ * (1 + e) := by rw [hpow, mul_one]

/-- Equivalence of `HasSymmetricRegVarTail` with the multiplicative remainder representation
$P(|X| > x) = c_0 x^{-\alpha}(1 + \varepsilon(x))$ for all $x > 0$ with $\varepsilon(x) \to 0$. -/
theorem hasSymmetricRegVarTail_iff_exists_eps {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {P : Measure Ω} {α c₀ : ℝ} :
    HasSymmetricRegVarTail X P α c₀ ↔
      AEMeasurable X P ∧ P.map (fun ω ↦ -X ω) = P.map X ∧ 0 < Var[X; P] ∧
        2 < α ∧ α < 3 ∧ 0 < c₀ ∧
        ∃ ε : ℝ → ℝ, Tendsto ε atTop (𝓝 0) ∧
          ∀ x : ℝ, 0 < x → P.real {ω | x < |X ω|} = c₀ * x ^ (-α) * (1 + ε x) := by
  constructor
  · rintro ⟨hXm, hsymm, hvar, hα2, hα3, hc₀, htend⟩
    refine ⟨hXm, hsymm, hvar, hα2, hα3, hc₀,
      fun x ↦ x ^ α * P.real {ω | x < |X ω|} / c₀ - 1, ?_,
      fun x hx ↦ tail_eq_of_eps_def hc₀.ne' hx⟩
    simpa [div_self hc₀.ne'] using (htend.div_const c₀).sub_const 1
  · rintro ⟨hXm, hsymm, hvar, hα2, hα3, hc₀, ε, hε, hrep⟩
    refine ⟨hXm, hsymm, hvar, hα2, hα3, hc₀, ?_⟩
    have hcongr : (fun x : ℝ ↦ x ^ α * P.real {ω | x < |X ω|}) =ᶠ[atTop]
        fun x : ℝ ↦ c₀ * (1 + ε x) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [hrep x hx, mul_rpow_eq_of_tail_rep hx]
    have hlim : Tendsto (fun x : ℝ ↦ c₀ * (1 + ε x)) atTop (𝓝 c₀) := by
      have h1 : Tendsto (fun x : ℝ ↦ (1 : ℝ) + ε x) atTop (𝓝 (1 + 0)) := tendsto_const_nhds.add hε
      simpa using h1.const_mul c₀
    exact hlim.congr' hcongr.symm

/-- Eventual version of `hasSymmetricRegVarTail_iff_exists_eps`. -/
theorem hasSymmetricRegVarTail_iff_eventually_exists_eps {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {P : Measure Ω} {α c₀ : ℝ} :
    HasSymmetricRegVarTail X P α c₀ ↔
      AEMeasurable X P ∧ P.map (fun ω ↦ -X ω) = P.map X ∧ 0 < Var[X; P] ∧
        2 < α ∧ α < 3 ∧ 0 < c₀ ∧
        ∃ ε : ℝ → ℝ, Tendsto ε atTop (𝓝 0) ∧
          ∀ᶠ x in atTop, P.real {ω | x < |X ω|} = c₀ * x ^ (-α) * (1 + ε x) := by
  rw [hasSymmetricRegVarTail_iff_exists_eps]
  constructor
  · rintro ⟨hXm, hsymm, hvar, hα2, hα3, hc₀, ε, hε, hrep⟩
    exact ⟨hXm, hsymm, hvar, hα2, hα3, hc₀, ε, hε,
      (eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ hrep x hx⟩
  · rintro ⟨hXm, hsymm, hvar, hα2, hα3, hc₀, ε, hε, hrep⟩
    refine ⟨hXm, hsymm, hvar, hα2, hα3, hc₀,
      fun x ↦ x ^ α * P.real {ω | x < |X ω|} / c₀ - 1, ?_,
      fun x hx ↦ tail_eq_of_eps_def hc₀.ne' hx⟩
    have hcongr : (fun x : ℝ ↦ x ^ α * P.real {ω | x < |X ω|} / c₀ - 1) =ᶠ[atTop] ε := by
      filter_upwards [eventually_gt_atTop (0 : ℝ), hrep] with x hx hrx
      rw [hrx, mul_rpow_eq_of_tail_rep hx, mul_div_cancel_left₀ _ hc₀.ne', add_sub_cancel_left]
    exact hε.congr' hcongr.symm

private lemma ofReal_measureReal_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (s : Set Ω) :
    ENNReal.ofReal (P.real s) = P s := by
  rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top P s)]

/-- Under `HasSymmetricRegVarTail`, every absolute moment of order `p ∈ [0, α)` is finite. -/
theorem integrable_rpow_of_hasSymmetricRegVarTail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {α c₀ p : ℝ}
    (hX : HasSymmetricRegVarTail X P α c₀) (hp0 : 0 ≤ p) (hpα : p < α) :
    Integrable (fun ω ↦ |X ω| ^ p) P := by
  obtain ⟨hXm, _, _, _, _, hc₀, htend⟩ := hasSymmetricRegVarTail_iff.mp hX
  rcases eq_or_lt_of_le hp0 with rfl | hp
  · simp
  · have hXabs : AEMeasurable (fun ω ↦ |X ω|) P := continuous_abs.measurable.comp_aemeasurable hXm
    refine ⟨(hXabs.pow_const p).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all P fun ω ↦ Real.rpow_nonneg (abs_nonneg _) p),
      lintegral_rpow_eq_lintegral_meas_lt_mul P (ae_of_all P fun ω ↦ abs_nonneg (X ω)) hXabs hp]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
      (htend.eventually (gt_mem_nhds (show c₀ < 2 * c₀ by linarith)))
    let M : ℝ := max 1 M₀
    have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    rw [← Ioc_union_Ioi_eq_Ioi hMpos.le, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
    refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
    · have hint1 : IntegrableOn (fun t : ℝ ↦ t ^ (p - 1)) (Ioc 0 M) volume :=
        (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := M) (by linarith)).1
      have hle1 : ∫⁻ t in Ioc 0 M, P {ω | t < |X ω|} * ENNReal.ofReal (t ^ (p - 1)) ≤
          ∫⁻ t in Ioc 0 M, ENNReal.ofReal (t ^ (p - 1)) := by
        refine setLIntegral_mono' measurableSet_Ioc fun t _ ↦ ?_
        calc P {ω | t < |X ω|} * ENNReal.ofReal (t ^ (p - 1))
            ≤ 1 * ENNReal.ofReal (t ^ (p - 1)) :=
              mul_le_mul_of_nonneg_right prob_le_one zero_le
          _ = ENNReal.ofReal (t ^ (p - 1)) := one_mul _
      have hfin1 : ∫⁻ t in Ioc 0 M, ENNReal.ofReal (t ^ (p - 1)) < ⊤ :=
        (hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
          Real.rpow_nonneg ht.1.le _)).mp hint1.hasFiniteIntegral
      exact lt_of_le_of_lt hle1 hfin1
    · have hint2 : IntegrableOn (fun t : ℝ ↦ 2 * c₀ * t ^ (p - 1 - α)) (Ioi M) volume :=
        (integrableOn_Ioi_rpow_of_lt (by linarith) hMpos).const_mul (2 * c₀)
      have hle2 : ∫⁻ t in Ioi M, P {ω | t < |X ω|} * ENNReal.ofReal (t ^ (p - 1)) ≤
          ∫⁻ t in Ioi M, ENNReal.ofReal (2 * c₀ * t ^ (p - 1 - α)) := by
        refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
        have htpos : 0 < t := lt_trans hMpos ht
        have hbound : t ^ α * P.real {ω | t < |X ω|} ≤ 2 * c₀ :=
          (hM₀ t (le_trans (le_max_right _ _) ht.le)).le
        have hpow : t ^ α * t ^ (-α) = 1 := by
          rw [← Real.rpow_add htpos, add_neg_cancel, Real.rpow_zero]
        have htail : P.real {ω | t < |X ω|} ≤ 2 * c₀ * t ^ (-α) := by
          have h1 := mul_le_mul_of_nonneg_right hbound (Real.rpow_nonneg htpos.le (-α))
          calc P.real {ω | t < |X ω|}
              = (t ^ α * t ^ (-α)) * P.real {ω | t < |X ω|} := by rw [hpow, one_mul]
            _ = t ^ α * P.real {ω | t < |X ω|} * t ^ (-α) := by ring
            _ ≤ 2 * c₀ * t ^ (-α) := h1
        rw [← ofReal_measureReal_eq P, ← ENNReal.ofReal_mul measureReal_nonneg]
        refine ENNReal.ofReal_le_ofReal ?_
        calc P.real {ω | t < |X ω|} * t ^ (p - 1)
            ≤ 2 * c₀ * t ^ (-α) * t ^ (p - 1) :=
              mul_le_mul_of_nonneg_right htail (Real.rpow_nonneg htpos.le _)
          _ = 2 * c₀ * (t ^ (-α) * t ^ (p - 1)) := by ring
          _ = 2 * c₀ * t ^ (p - 1 - α) := by rw [← Real.rpow_add htpos]; ring_nf
      have hfin2 : ∫⁻ t in Ioi M, ENNReal.ofReal (2 * c₀ * t ^ (p - 1 - α)) < ⊤ :=
        (hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
          mul_nonneg (by linarith) (Real.rpow_nonneg (lt_trans hMpos ht).le _))).mp
          hint2.hasFiniteIntegral
      exact lt_of_le_of_lt hle2 hfin2

/-- Under `HasSymmetricRegVarTail`, no absolute moment of order `p ≥ α` is finite. -/
theorem not_integrable_rpow_of_hasSymmetricRegVarTail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {α c₀ p : ℝ}
    (hX : HasSymmetricRegVarTail X P α c₀) (hpα : α ≤ p) :
    ¬ Integrable (fun ω ↦ |X ω| ^ p) P := by
  intro hint
  obtain ⟨hXm, _, _, hα2, _, hc₀, htend⟩ := hasSymmetricRegVarTail_iff.mp hX
  have hp : 0 < p := by linarith
  have hXabs : AEMeasurable (fun ω ↦ |X ω|) P := continuous_abs.measurable.comp_aemeasurable hXm
  have hfin : ∫⁻ ω, ENNReal.ofReal (|X ω| ^ p) ∂P < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (ae_of_all P fun ω ↦ Real.rpow_nonneg (abs_nonneg _) p)).mp
      hint.hasFiniteIntegral
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul P (ae_of_all P fun ω ↦ abs_nonneg (X ω))
    hXabs hp] at hfin
  have hfin_int : ∫⁻ t in Ioi (0 : ℝ), P {ω | t < |X ω|} * ENNReal.ofReal (t ^ (p - 1)) < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hp).ne'] at hfin
    exact lt_irrefl _ hfin
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    (htend.eventually (lt_mem_nhds (show c₀ / 2 < c₀ by linarith)))
  let M : ℝ := max 1 M₀
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hle : ∫⁻ t in Ioi M, ENNReal.ofReal (c₀ / 2 * t ^ (-1 : ℝ)) ≤
      ∫⁻ t in Ioi (0 : ℝ), P {ω | t < |X ω|} * ENNReal.ofReal (t ^ (p - 1)) := by
    refine le_trans ?_ (lintegral_mono_set (Ioi_subset_Ioi hMpos.le))
    refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
    have ht1 : 1 ≤ t := le_trans hM1 ht.le
    have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    have hlow : c₀ / 2 ≤ t ^ α * P.real {ω | t < |X ω|} :=
      (hM₀ t (le_trans (le_max_right _ _) ht.le)).le
    have hpow : t ^ α * t ^ (-α) = 1 := by
      rw [← Real.rpow_add htpos, add_neg_cancel, Real.rpow_zero]
    have htail : c₀ / 2 * t ^ (-α) ≤ P.real {ω | t < |X ω|} := by
      have h1 := mul_le_mul_of_nonneg_right hlow (Real.rpow_nonneg htpos.le (-α))
      calc c₀ / 2 * t ^ (-α) ≤ t ^ α * P.real {ω | t < |X ω|} * t ^ (-α) := h1
        _ = (t ^ α * t ^ (-α)) * P.real {ω | t < |X ω|} := by ring
        _ = P.real {ω | t < |X ω|} := by rw [hpow, one_mul]
    rw [← ofReal_measureReal_eq P, ← ENNReal.ofReal_mul measureReal_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    calc c₀ / 2 * t ^ (-1 : ℝ)
        ≤ c₀ / 2 * t ^ (p - 1 - α) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)) (by linarith)
      _ = c₀ / 2 * (t ^ (-α) * t ^ (p - 1)) := by rw [← Real.rpow_add htpos]; ring_nf
      _ = c₀ / 2 * t ^ (-α) * t ^ (p - 1) := by ring
      _ ≤ P.real {ω | t < |X ω|} * t ^ (p - 1) :=
          mul_le_mul_of_nonneg_right htail (Real.rpow_nonneg htpos.le _)
  have hfin_inv : IntegrableOn (fun t : ℝ ↦ t ^ (-1 : ℝ)) (Ioi M) volume := by
    have hfin_c : HasFiniteIntegral (fun t : ℝ ↦ c₀ / 2 * t ^ (-1 : ℝ)) (volume.restrict (Ioi M)) :=
      (hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
        mul_nonneg (by linarith) (Real.rpow_nonneg (lt_trans hMpos ht).le _))).mpr
        (lt_of_le_of_lt hle hfin_int)
    have hdiv : IntegrableOn (fun t : ℝ ↦ (c₀ / 2)⁻¹ * (c₀ / 2 * t ^ (-1 : ℝ))) (Ioi M) volume :=
      Integrable.const_mul
        ⟨((measurable_id.pow_const (-1 : ℝ)).const_mul _).aestronglyMeasurable, hfin_c⟩ _
    exact hdiv.congr (ae_of_all _ fun t ↦ by field_simp [hc₀.ne'])
  have hnot := (integrableOn_Ioi_rpow_iff hMpos).mp hfin_inv
  linarith

/-- A symmetric regularly varying random variable has expectation zero. -/
theorem integral_eq_zero_of_hasSymmetricRegVarTail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {α c₀ : ℝ}
    (hX : HasSymmetricRegVarTail X P α c₀) :
    ∫ ω, X ω ∂P = 0 := by
  obtain ⟨hXm, hsymm, _, hα2, _, _, _⟩ := hasSymmetricRegVarTail_iff.mp hX
  have h1 : ∫ x : ℝ, x ∂(P.map X) = ∫ ω, X ω ∂P :=
    integral_map hXm measurable_id.aestronglyMeasurable
  have h2 : ∫ x : ℝ, x ∂(P.map (fun ω ↦ -X ω)) = ∫ ω, (-X ω) ∂P :=
    integral_map hXm.neg measurable_id.aestronglyMeasurable
  rw [hsymm, integral_neg] at h2
  linarith

/-- Under `HasSymmetricRegVarTail`, `X` satisfies `HasSubCubicMoment X P δ` for every
`0 < δ < α - 2`. -/
theorem hasSubCubicMoment_of_hasSymmetricRegVarTail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {α c₀ δ : ℝ}
    (hX : HasSymmetricRegVarTail X P α c₀) (hδ0 : 0 < δ) (hδα : δ < α - 2) :
    HasSubCubicMoment X P δ := by
  obtain ⟨hXm, _, hvar, _, hα3, _, _⟩ := hasSymmetricRegVarTail_iff.mp hX
  have hmean : P[X] = 0 := integral_eq_zero_of_hasSymmetricRegVarTail hX
  refine hasSubCubicMoment_iff.mpr ⟨hδ0, by linarith, hXm, ?_, hvar⟩
  simpa [hmean] using
    integrable_rpow_of_hasSymmetricRegVarTail hX (by linarith : 0 ≤ 2 + δ) (by linarith)

/-- Under `HasSymmetricRegVarTail`, the centered third absolute moment is infinite. -/
theorem not_integrable_cube_of_hasSymmetricRegVarTail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {α c₀ : ℝ}
    (hX : HasSymmetricRegVarTail X P α c₀) :
    ¬ Integrable (fun ω ↦ |X ω - P[X]| ^ 3) P := by
  obtain ⟨_, _, _, _, hα3, _, _⟩ := hasSymmetricRegVarTail_iff.mp hX
  have hmean : P[X] = 0 := integral_eq_zero_of_hasSymmetricRegVarTail hX
  have hnot := not_integrable_rpow_of_hasSymmetricRegVarTail hX (p := 3) hα3.le
  have hfun : (fun ω ↦ |X ω - P[X]| ^ (3 : ℕ)) = fun ω ↦ |X ω| ^ (3 : ℝ) := by
    ext ω
    rw [hmean, sub_zero, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rwa [hfun]

private lemma studentTPDFReal_factor {ν u : ℝ} (hν0 : 0 < ν) (hu0 : 0 < u) :
    studentTPDFReal ν u =
      (Real.Gamma ((ν + 1) / 2) / (√(ν * π) * Real.Gamma (ν / 2)) * ν ^ ((ν + 1) / 2)) *
        u ^ (-(ν + 1)) * (1 + ν / u ^ 2) ^ (-((ν + 1) / 2)) := by
  rw [studentTPDFReal_of_pos hν0 u]
  have hfac : 1 + u ^ 2 / ν = (u ^ 2 / ν) * (1 + ν / u ^ 2) := by
    field_simp [hν0.ne', hu0.ne']; ring
  rw [hfac, Real.mul_rpow (by positivity) (by positivity),
    Real.div_rpow (sq_nonneg u) hν0.le, ← Real.rpow_natCast u 2, ← Real.rpow_mul hu0.le,
    Real.rpow_neg hν0.le, div_inv_eq_mul]
  have hexp : (2 : ℕ) * -((ν + 1) / 2) = -(ν + 1) := by push_cast; ring
  rw [hexp]
  ring

/-- Student-$t$ with `ν ∈ (2, 3)` satisfies `HasSymmetricRegVarTail` with index `α = ν`. -/
theorem hasSymmetricRegVarTail_studentTMeasure {ν : ℝ} (hν2 : 2 < ν) (hν3 : ν < 3) :
    ∃ c₀ > 0, HasSymmetricRegVarTail id (studentTMeasure ν) ν c₀ := by
  have hν0 : 0 < ν := by linarith
  let c : ℝ := Real.Gamma ((ν + 1) / 2) / (√(ν * π) * Real.Gamma (ν / 2))
  have hc : 0 < c := studentT_const_pos hν0
  let c₀ : ℝ := 2 * c * ν ^ ((ν + 1) / 2) / ν
  have hc₀ : 0 < c₀ := by positivity
  refine ⟨c₀, hc₀, hasSymmetricRegVarTail_iff.mpr
    ⟨measurable_id.aemeasurable, ?_, ?_, hν2, hν3, hc₀, ?_⟩⟩
  · simp
  · rw [variance_id_studentTMeasure hν2]
    exact div_pos hν0 (by linarith)
  · have htail_eq : ∀ x : ℝ, 0 < x →
        (studentTMeasure ν).real {y : ℝ | x < |y|} =
          2 * ∫ u in Ioi x, studentTPDFReal ν u := by
      intro x hx
      rw [measureReal_studentTMeasure]
      have hset : {y : ℝ | x < |y|} = Iio (-x) ∪ Ioi x := by
        ext y
        simp only [mem_ofPred_eq, mem_union, mem_Iio, mem_Ioi, lt_abs]
        constructor <;> rintro (h | h) <;> [right; left; right; left] <;> linarith
      have hdisj : Disjoint (Iio (-x)) (Ioi x) :=
        Set.disjoint_left.mpr fun y hy1 hy2 ↦ by linarith [mem_Iio.mp hy1, mem_Ioi.mp hy2]
      rw [hset, setIntegral_union hdisj measurableSet_Ioi
        (integrable_studentTPDFReal ν).integrableOn
        (integrable_studentTPDFReal ν).integrableOn]
      have hneg : ∫ y in Iio (-x), studentTPDFReal ν y = ∫ u in Ioi x, studentTPDFReal ν u := by
        rw [setIntegral_congr_set Iio_ae_eq_Iic, ← integral_comp_neg_Ioi x (studentTPDFReal ν)]
        exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ studentTPDFReal_neg ν u
      rw [hneg, two_mul]
    have hint_val : ∀ x : ℝ, 0 < x → ∫ u in Ioi x, u ^ (-(ν + 1)) = x ^ (-ν) / ν := fun x hx ↦ by
      rw [integral_Ioi_rpow_of_lt (by linarith) hx]
      have h1 : -(ν + 1) + 1 = -ν := by ring
      rw [h1]; ring
    have hlow : ∀ᶠ x in atTop,
        c₀ * (1 + ν / x ^ 2) ^ (-((ν + 1) / 2)) ≤
          x ^ ν * (studentTMeasure ν).real {y : ℝ | x < |y|} := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [htail_eq x hx]
      have hint_rpow : IntegrableOn (fun u : ℝ ↦ u ^ (-(ν + 1))) (Ioi x) volume :=
        integrableOn_Ioi_rpow_of_lt (by linarith) hx
      have hconst_int : ∫ u in Ioi x,
          (c * ν ^ ((ν + 1) / 2) * (1 + ν / x ^ 2) ^ (-((ν + 1) / 2))) * u ^ (-(ν + 1)) ≤
          ∫ u in Ioi x, studentTPDFReal ν u := by
        refine setIntegral_mono_on (hint_rpow.const_mul _)
          (integrable_studentTPDFReal ν).integrableOn measurableSet_Ioi fun u hu ↦ ?_
        have hu0 : 0 < u := lt_trans hx hu
        rw [studentTPDFReal_factor hν0 hu0]
        have hle_pow : (1 + ν / x ^ 2) ^ (-((ν + 1) / 2)) ≤
            (1 + ν / u ^ 2) ^ (-((ν + 1) / 2)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr; exact hu.le) (by linarith)
        have hpref : 0 ≤ c * ν ^ ((ν + 1) / 2) * u ^ (-(ν + 1)) := by positivity
        calc (c * ν ^ ((ν + 1) / 2) * (1 + ν / x ^ 2) ^ (-((ν + 1) / 2))) * u ^ (-(ν + 1))
            = (c * ν ^ ((ν + 1) / 2) * u ^ (-(ν + 1))) *
                (1 + ν / x ^ 2) ^ (-((ν + 1) / 2)) := by ring
          _ ≤ (c * ν ^ ((ν + 1) / 2) * u ^ (-(ν + 1))) *
                (1 + ν / u ^ 2) ^ (-((ν + 1) / 2)) :=
              mul_le_mul_of_nonneg_left hle_pow hpref
      rw [integral_const_mul, hint_val x hx] at hconst_int
      have hpowx : x ^ ν * x ^ (-ν) = 1 := by
        rw [← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero]
      have hmul := mul_le_mul_of_nonneg_left hconst_int
        (mul_nonneg (Real.rpow_nonneg hx.le ν) (by norm_num : (0 : ℝ) ≤ 2))
      calc c₀ * (1 + ν / x ^ 2) ^ (-((ν + 1) / 2))
          = (x ^ ν * x ^ (-ν)) * (2 * c * ν ^ ((ν + 1) / 2) / ν *
              (1 + ν / x ^ 2) ^ (-((ν + 1) / 2))) := by rw [hpowx, one_mul]
        _ = (x ^ ν * 2) * ((c * ν ^ ((ν + 1) / 2) *
              (1 + ν / x ^ 2) ^ (-((ν + 1) / 2))) * (x ^ (-ν) / ν)) := by ring
        _ ≤ (x ^ ν * 2) * ∫ u in Ioi x, studentTPDFReal ν u := hmul
        _ = x ^ ν * (2 * ∫ u in Ioi x, studentTPDFReal ν u) := by ring
    have hup : ∀ᶠ x in atTop,
        x ^ ν * (studentTMeasure ν).real {y : ℝ | x < |y|} ≤ c₀ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [htail_eq x hx]
      have hint_rpow : IntegrableOn (fun u : ℝ ↦ u ^ (-(ν + 1))) (Ioi x) volume :=
        integrableOn_Ioi_rpow_of_lt (by linarith) hx
      have hconst_int : ∫ u in Ioi x, studentTPDFReal ν u ≤
          ∫ u in Ioi x, (c * ν ^ ((ν + 1) / 2)) * u ^ (-(ν + 1)) := by
        refine setIntegral_mono_on (integrable_studentTPDFReal ν).integrableOn
          (hint_rpow.const_mul _) measurableSet_Ioi fun u hu ↦ ?_
        have hu0 : 0 < u := lt_trans hx hu
        rw [studentTPDFReal_factor hν0 hu0]
        have hle_one : (1 + ν / u ^ 2) ^ (-((ν + 1) / 2)) ≤ 1 := by
          calc (1 + ν / u ^ 2) ^ (-((ν + 1) / 2))
              ≤ (1 : ℝ) ^ (-((ν + 1) / 2)) :=
                Real.rpow_le_rpow_of_nonpos zero_lt_one
                  (by linarith [div_pos hν0 (sq_pos_of_pos hu0)]) (by linarith)
            _ = 1 := Real.one_rpow _
        calc (c * ν ^ ((ν + 1) / 2)) * u ^ (-(ν + 1)) * (1 + ν / u ^ 2) ^ (-((ν + 1) / 2))
            ≤ (c * ν ^ ((ν + 1) / 2)) * u ^ (-(ν + 1)) * 1 := by gcongr
          _ = (c * ν ^ ((ν + 1) / 2)) * u ^ (-(ν + 1)) := mul_one _
      rw [integral_const_mul, hint_val x hx] at hconst_int
      have hpowx : x ^ ν * x ^ (-ν) = 1 := by
        rw [← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero]
      have hmul := mul_le_mul_of_nonneg_left hconst_int
        (mul_nonneg (Real.rpow_nonneg hx.le ν) (by norm_num : (0 : ℝ) ≤ 2))
      calc x ^ ν * (2 * ∫ u in Ioi x, studentTPDFReal ν u)
          = (x ^ ν * 2) * ∫ u in Ioi x, studentTPDFReal ν u := by ring
        _ ≤ (x ^ ν * 2) * ((c * ν ^ ((ν + 1) / 2)) * (x ^ (-ν) / ν)) := hmul
        _ = (x ^ ν * x ^ (-ν)) * c₀ := by dsimp only [c₀]; ring
        _ = c₀ := by rw [hpowx, one_mul]
    have htend_low : Tendsto (fun x : ℝ ↦ c₀ * (1 + ν / x ^ 2) ^ (-((ν + 1) / 2)))
        atTop (𝓝 c₀) := by
      have hdiv : Tendsto (fun x : ℝ ↦ ν / x ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_id)
      have h1 : Tendsto (fun x : ℝ ↦ 1 + ν / x ^ 2) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add hdiv
      have h2 : Tendsto (fun x : ℝ ↦ (1 + ν / x ^ 2) ^ (-((ν + 1) / 2))) atTop (𝓝 1) := by
        simpa [Real.one_rpow] using h1.rpow_const (Or.inl one_ne_zero)
      simpa using h2.const_mul c₀
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_low tendsto_const_nhds hlow hup

/-! ### 2. Trigonometric Helpers and Lemma 3.3 (`lem:cf`) -/

private lemma sin_sub_le_zero_of_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ u - Real.sin u :=
  sub_nonneg.mpr (Real.sin_le hu)

private lemma cos_sub_one_add_sq_div_two_nonneg {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ Real.cos u - 1 + u ^ 2 / 2 := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ Real.cos t - 1 + t ^ 2 / 2)
      (x - Real.sin x) x := fun x ↦ by
    have h1 := ((Real.hasDerivAt_cos x).sub_const 1).add ((hasDerivAt_pow 2 x).div_const 2)
    convert h1 using 1
    ring
  have hmono : MonotoneOn (fun t : ℝ ↦ Real.cos t - 1 + t ^ 2 / 2) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by rw [(hderiv x).deriv]; exact sin_sub_le_zero_of_nonneg (interior_subset hx))
  have hle := hmono (mem_Ici.mpr le_rfl) hu hu
  simpa using hle

private lemma sub_sin_le_cube_div_six {u : ℝ} (hu : 0 ≤ u) :
    u - Real.sin u ≤ u ^ 3 / 6 := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ 3 / 6 - (t - Real.sin t))
      (Real.cos x - 1 + x ^ 2 / 2) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 6) (3 * x ^ (3 - 1) / 6) x :=
      (hasDerivAt_pow 3 x).div_const 6
    have h2 : HasDerivAt (fun t : ℝ ↦ t - Real.sin t) (1 - Real.cos x) x :=
      (hasDerivAt_id x).sub (Real.hasDerivAt_sin x)
    convert h1.sub h2 using 1
    ring
  have hmono : MonotoneOn (fun t : ℝ ↦ t ^ 3 / 6 - (t - Real.sin t)) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hderiv x).deriv]
        exact cos_sub_one_add_sq_div_two_nonneg (interior_subset hx))
  have hle : 0 ≤ u ^ 3 / 6 - (u - Real.sin u) := by
    simpa using hmono (mem_Ici.mpr le_rfl) hu hu
  linarith

private lemma integral_mul_sub_sin_eq {a : ℝ} (u : ℝ) :
    ∫ s in (0 : ℝ)..u, a * (a * s - Real.sin (a * s)) =
      Real.cos (a * u) - 1 + (a * u) ^ 2 / 2 := by
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) u,
      HasDerivAt (fun t : ℝ ↦ Real.cos (a * t) - 1 + (a * t) ^ 2 / 2)
        (a * (a * x - Real.sin (a * x))) x := fun x _ ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ a * t) a x := by
      simpa using (hasDerivAt_id x).const_mul a
    have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (a * t)) (-Real.sin (a * x) * a) x :=
      (Real.hasDerivAt_cos (a * x)).comp x hlin
    have hsq : HasDerivAt (fun t : ℝ ↦ (a * t) ^ 2 / 2)
        ((2 * (a * x) ^ (2 - 1) * a) / 2) x :=
      (hlin.pow 2).div_const 2
    convert (hcos.sub_const 1).add hsq using 1
    ring
  have hint : IntervalIntegrable (fun s : ℝ ↦ a * (a * s - Real.sin (a * s))) volume 0 u :=
    (continuous_const.mul
      ((continuous_const.mul continuous_id).sub
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 u
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-- The positive constant $\kappa_\alpha := \int_0^\infty (u - \sin u) u^{-\alpha}\,du$
appearing in Lemma 3.3. -/
def kappaAlpha (α : ℝ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), (u - Real.sin u) / u ^ α

/-- Unfolding identity for `kappaAlpha`. -/
lemma kappaAlpha_def (α : ℝ) :
    kappaAlpha α = ∫ u in Set.Ioi (0 : ℝ), (u - Real.sin u) / u ^ α := by rfl

/-- Integrability of `(u - Real.sin u) / u ^ α` on `(0, ∞)` for `2 < α < 4`. -/
theorem integrableOn_kappaAlpha {α : ℝ} (h2 : 2 < α) (h4 : α < 4) :
    IntegrableOn (fun u : ℝ ↦ (u - Real.sin u) / u ^ α) (Set.Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
  have hmeas : Measurable (fun u : ℝ ↦ (u - Real.sin u) / u ^ α) :=
    (measurable_id.sub Real.measurable_sin).div (measurable_id.pow_const α)
  constructor
  · have hdom : IntegrableOn (fun u : ℝ ↦ (1 / 6 : ℝ) * u ^ (3 - α)) (Ioc 0 1) volume :=
      ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by linarith)).1).const_mul _
    refine hdom.mono' hmeas.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ ?_)
    have hu0 : 0 < u := hu.1
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sin_sub_le_zero_of_nonneg hu0.le)
      (Real.rpow_nonneg hu0.le α))]
    calc (u - Real.sin u) / u ^ α
        ≤ (u ^ 3 / 6) / u ^ α :=
          div_le_div_of_nonneg_right (sub_sin_le_cube_div_six hu0.le) (Real.rpow_nonneg hu0.le α)
      _ = (1 / 6 : ℝ) * (u ^ (3 : ℝ) / u ^ α) := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      _ = (1 / 6 : ℝ) * u ^ (3 - α) := by rw [← Real.rpow_sub hu0]
  · have hdom : IntegrableOn (fun u : ℝ ↦ 2 * u ^ (1 - α)) (Ioi 1) volume :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul 2
    refine hdom.mono' hmeas.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_)
    have hu0 : 0 < u := lt_trans zero_lt_one hu
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sin_sub_le_zero_of_nonneg hu0.le)
      (Real.rpow_nonneg hu0.le α))]
    have hnum : u - Real.sin u ≤ 2 * u := by linarith [Real.neg_one_le_sin u, mem_Ioi.mp hu]
    calc (u - Real.sin u) / u ^ α
        ≤ (2 * u) / u ^ α := div_le_div_of_nonneg_right hnum (Real.rpow_nonneg hu0.le α)
      _ = 2 * (u ^ (1 : ℝ) / u ^ α) := by rw [Real.rpow_one]; ring
      _ = 2 * u ^ (1 - α) := by rw [← Real.rpow_sub hu0]

/-- Strict positivity `0 < kappaAlpha α` for `2 < α < 4`. -/
theorem kappaAlpha_pos {α : ℝ} (h2 : 2 < α) (h4 : α < 4) : 0 < kappaAlpha α := by
  rw [kappaAlpha_def]
  have hint := integrableOn_kappaAlpha h2 h4
  have hsub : Ioc (2 : ℝ) 3 ⊆ Ioi (0 : ℝ) := fun u hu ↦ lt_trans (by norm_num) hu.1
  have hpos_c : (0 : ℝ) < 3 ^ (-α) := Real.rpow_pos_of_pos (by norm_num) (-α)
  have hlow : ∫ _u in Ioc (2 : ℝ) 3, (3 : ℝ) ^ (-α) ≤
      ∫ u in Ioc (2 : ℝ) 3, (u - Real.sin u) / u ^ α := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (hint.mono_set hsub) measurableSet_Ioc fun u hu ↦ ?_
    have hu0 : 0 < u := lt_trans (by norm_num) hu.1
    have hnum : 1 ≤ u - Real.sin u := by linarith [Real.sin_le_one u, hu.1]
    have hden : u ^ α ≤ 3 ^ α := Real.rpow_le_rpow hu0.le hu.2 (by linarith)
    calc (3 : ℝ) ^ (-α)
        = 1 / (3 : ℝ) ^ α := by rw [Real.rpow_neg (by norm_num), one_div]
      _ ≤ 1 / u ^ α := one_div_le_one_div_of_le (Real.rpow_pos_of_pos hu0 α) hden
      _ ≤ (u - Real.sin u) / u ^ α :=
          div_le_div_of_nonneg_right hnum (Real.rpow_nonneg hu0.le α)
  have hmono : ∫ u in Ioc (2 : ℝ) 3, (u - Real.sin u) / u ^ α ≤
      ∫ u in Ioi (0 : ℝ), (u - Real.sin u) / u ^ α :=
    setIntegral_mono_set hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
        div_nonneg (sin_sub_le_zero_of_nonneg hu.le) (Real.rpow_nonneg hu.le α))
      (Eventually.of_forall hsub)
  have hval : ∫ _u in Ioc (2 : ℝ) 3, (3 : ℝ) ^ (-α) = 3 ^ (-α) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc]
    norm_num
  linarith

/-- For a symmetric random variable `X`, the imaginary part of `charFun (P.map X) t` vanishes. -/
theorem charFun_im_eq_zero_of_symm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hXm : AEMeasurable X P) (hsymm : P.map (fun ω ↦ -X ω) = P.map X) (t : ℝ) :
    (charFun (P.map X) t).im = 0 := by
  have hneg_map : charFun (P.map X) (-t) = charFun (P.map X) t := by
    have h1 : charFun (P.map (fun ω ↦ (-1 : ℝ) * X ω)) t = charFun (P.map X) ((-1 : ℝ) * t) :=
      charFun_map_mul_comp hXm (-1) t
    have h2 : (fun ω ↦ (-1 : ℝ) * X ω) = fun ω ↦ -X ω := by ext ω; ring
    rw [h2, hsymm, neg_one_mul] at h1
    exact h1.symm
  rw [charFun_neg] at hneg_map
  have him := congr_arg Complex.im hneg_map
  simp only [Complex.conj_im] at him
  linarith

/-- For a symmetric random variable `X`, `charFun (P.map X) t` equals the real cosine integral. -/
theorem charFun_eq_integral_cos_of_symm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hXm : AEMeasurable X P)
    (hsymm : P.map (fun ω ↦ -X ω) = P.map X) (t : ℝ) :
    charFun (P.map X) t = ((∫ ω, Real.cos (t * X ω) ∂P : ℝ) : ℂ) := by
  have him : (charFun (P.map X) t).im = 0 := charFun_im_eq_zero_of_symm hXm hsymm t
  have hre : (charFun (P.map X) t).re = ∫ ω, Real.cos (t * X ω) ∂P := by
    rw [charFun_apply_real]
    have hcont : Continuous (fun x : ℝ ↦ Complex.exp (↑t * ↑x * Complex.I)) :=
      Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
    rw [integral_map hXm hcont.aestronglyMeasurable]
    have hint : Integrable (fun ω ↦ Complex.exp (↑t * ↑(X ω) * Complex.I)) P := by
      refine Integrable.of_bound (hcont.measurable.comp_aemeasurable hXm).aestronglyMeasurable 1
        (ae_of_all P fun ω ↦ ?_)
      rw [show (↑t : ℂ) * ↑(X ω) * Complex.I = ↑(t * X ω) * Complex.I by push_cast; rfl,
        Complex.norm_exp_ofReal_mul_I]
    have hcomp := Complex.reCLM.integral_comp_comm hint
    simp only [Complex.reCLM_apply] at hcomp
    rw [← hcomp]
    refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
    dsimp only
    rw [show (↑t : ℂ) * ↑(X ω) * Complex.I = ↑(t * X ω) * Complex.I by push_cast; rfl,
      Complex.exp_ofReal_mul_I_re]
  apply Complex.ext
  · simpa using hre
  · simpa using him

private lemma integral_cos_excess_eq_layercake {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {α c₀ : ℝ}
    (hX : HasSymmetricRegVarTail X P α c₀) (t : ℝ) :
    ∫ ω, (Real.cos (t * X ω) - 1 + (t * X ω) ^ 2 / 2) ∂P =
      ∫ s in Ioi (0 : ℝ), P.real {ω | s < |X ω|} * (|t| * (|t| * s - Real.sin (|t| * s))) := by
  obtain ⟨hXm, _, _, hα2, _, _, _⟩ := hasSymmetricRegVarTail_iff.mp hX
  have hXabs : AEMeasurable (fun ω ↦ |X ω|) P := continuous_abs.measurable.comp_aemeasurable hXm
  have hsq : Integrable (fun ω ↦ |X ω| ^ (2 : ℕ)) P := by
    have h := integrable_rpow_of_hasSymmetricRegVarTail hX (by norm_num : (0 : ℝ) ≤ 2) hα2
    have heq : (fun ω ↦ |X ω| ^ (2 : ℕ)) = fun ω ↦ |X ω| ^ (2 : ℝ) := by
      ext ω; rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rwa [heq]
  have hg_eq : ∀ ω, Real.cos (t * X ω) - 1 + (t * X ω) ^ 2 / 2 =
      Real.cos (|t| * |X ω|) - 1 + (|t| * |X ω|) ^ 2 / 2 := fun ω ↦ by
    rw [← abs_mul, Real.cos_abs, sq_abs]
  have hcont_g : Continuous (fun x : ℝ ↦ Real.cos (t * x) - 1 + (t * x) ^ 2 / 2) :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).sub continuous_const).add
      (((continuous_const.mul continuous_id).pow 2).div_const 2)
  have hg_int : Integrable (fun ω ↦ Real.cos (t * X ω) - 1 + (t * X ω) ^ 2 / 2) P := by
    refine (hsq.const_mul (t ^ 2 / 2)).mono'
      (hcont_g.measurable.comp_aemeasurable hXm).aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
    rw [hg_eq ω, Real.norm_eq_abs, abs_of_nonneg
      (cos_sub_one_add_sq_div_two_nonneg (mul_nonneg (abs_nonneg t) (abs_nonneg (X ω))))]
    have hcos : Real.cos (|t| * |X ω|) ≤ 1 := Real.cos_le_one _
    have hsqeq : (|t| * |X ω|) ^ 2 / 2 = t ^ 2 / 2 * |X ω| ^ 2 := by rw [mul_pow, sq_abs]; ring
    linarith
  have hlint : ∫⁻ ω, ENNReal.ofReal (Real.cos (t * X ω) - 1 + (t * X ω) ^ 2 / 2) ∂P =
      ∫⁻ s in Ioi (0 : ℝ),
        P {ω | s < |X ω|} * ENNReal.ofReal (|t| * (|t| * s - Real.sin (|t| * s))) := by
    have h1 : (fun ω ↦ ENNReal.ofReal (Real.cos (t * X ω) - 1 + (t * X ω) ^ 2 / 2)) =
        fun ω ↦ ENNReal.ofReal (∫ s in (0 : ℝ)..|X ω|, |t| * (|t| * s - Real.sin (|t| * s))) := by
      ext ω; rw [hg_eq ω, integral_mul_sub_sin_eq]
    rw [h1]
    exact lintegral_comp_eq_lintegral_meas_lt_mul P (ae_of_all P fun ω ↦ abs_nonneg (X ω)) hXabs
      (fun u _ ↦ (continuous_const.mul
        ((continuous_const.mul continuous_id).sub
          (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 u)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦
        mul_nonneg (abs_nonneg t) (sin_sub_le_zero_of_nonneg (mul_nonneg (abs_nonneg t) hs.le)))
  have hnn_lhs : 0 ≤ᵐ[P] fun ω ↦ Real.cos (t * X ω) - 1 + (t * X ω) ^ 2 / 2 :=
    ae_of_all P fun ω ↦ by
      dsimp only; rw [hg_eq ω]
      exact cos_sub_one_add_sq_div_two_nonneg (mul_nonneg (abs_nonneg t) (abs_nonneg (X ω)))
  have hnn_rhs : ∀ s ∈ Ioi (0 : ℝ),
      0 ≤ P.real {ω | s < |X ω|} * (|t| * (|t| * s - Real.sin (|t| * s))) := fun s hs ↦
    mul_nonneg measureReal_nonneg
      (mul_nonneg (abs_nonneg t) (sin_sub_le_zero_of_nonneg (mul_nonneg (abs_nonneg t) hs.le)))
  have hanti : Antitone (fun s : ℝ ↦ P.real {ω | s < |X ω|}) := fun _ _ hle ↦
    measureReal_mono fun _ hω ↦ lt_of_le_of_lt hle hω
  have hrhs_meas : AEStronglyMeasurable
      (fun s : ℝ ↦ P.real {ω | s < |X ω|} * (|t| * (|t| * s - Real.sin (|t| * s))))
      (volume.restrict (Ioi 0)) :=
    (hanti.measurable.mul (measurable_const.mul
      ((measurable_const.mul measurable_id).sub
        (Real.measurable_sin.comp (measurable_const.mul measurable_id))))).aestronglyMeasurable
  have hrhs_lint_eq : ∫⁻ s in Ioi (0 : ℝ),
      ENNReal.ofReal (P.real {ω | s < |X ω|} * (|t| * (|t| * s - Real.sin (|t| * s)))) =
      ∫⁻ s in Ioi (0 : ℝ),
        P {ω | s < |X ω|} * ENNReal.ofReal (|t| * (|t| * s - Real.sin (|t| * s))) :=
    setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
      rw [ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal_eq]
  have hrhs_int : IntegrableOn
      (fun s : ℝ ↦ P.real {ω | s < |X ω|} * (|t| * (|t| * s - Real.sin (|t| * s))))
      (Ioi 0) volume := by
    refine ⟨hrhs_meas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioi hnn_rhs),
      hrhs_lint_eq, ← hlint]
    exact (hasFiniteIntegral_iff_ofReal hnn_lhs).mp hg_int.hasFiniteIntegral
  have heq := ofReal_integral_eq_lintegral_ofReal hg_int hnn_lhs
  have heq2 := ofReal_integral_eq_lintegral_ofReal hrhs_int
    (ae_restrict_of_forall_mem measurableSet_Ioi hnn_rhs)
  rw [hrhs_lint_eq, ← hlint, ← heq] at heq2
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn_lhs)
    (setIntegral_nonneg measurableSet_Ioi hnn_rhs)).mp heq2.symm

/-- Lemma 3.3, limit form: under `HasSymmetricRegVarTail`,
$(1 - \mathrm{Re}\,\varphi(t) - \sigma^2 t^2 / 2) / |t|^\alpha \to -c_0 \kappa_\alpha$
as $t \to 0$, $t \ne 0$. -/
theorem lem_cf_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {α c₀ : ℝ}
    (hX : HasSymmetricRegVarTail X P α c₀) :
    Tendsto
      (fun t : ℝ ↦ (1 - (charFun (P.map X) t).re - Var[X; P] * t ^ 2 / 2) / |t| ^ α)
      (𝓝[≠] 0) (𝓝 (-(c₀ * kappaAlpha α))) := by
  obtain ⟨hXm, hsymm, _, hα2, hα3, hc₀, htend⟩ := hasSymmetricRegVarTail_iff.mp hX
  have hmean : P[X] = 0 := integral_eq_zero_of_hasSymmetricRegVarTail hX
  have hsq : Integrable (fun ω ↦ X ω ^ 2) P := by
    have h := integrable_rpow_of_hasSymmetricRegVarTail hX (by norm_num : (0 : ℝ) ≤ 2) hα2
    have heq : (fun ω ↦ X ω ^ (2 : ℕ)) = fun ω ↦ |X ω| ^ (2 : ℝ) := by
      ext ω; rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    rwa [heq]
  have hvar_eq : Var[X; P] = ∫ ω, X ω ^ 2 ∂P := by rw [variance_eq_integral hXm]; simp [hmean]
  have hJ_rel : ∀ t : ℝ,
      1 - (charFun (P.map X) t).re - Var[X; P] * t ^ 2 / 2 =
        -(∫ s in Ioi (0 : ℝ),
          P.real {ω | s < |X ω|} * (|t| * (|t| * s - Real.sin (|t| * s)))) := by
    intro t
    rw [← integral_cos_excess_eq_layercake hX t]
    have hcos_int : Integrable (fun ω ↦ Real.cos (t * X ω)) P := by
      have hcont : Continuous (fun x : ℝ ↦ Real.cos (t * x)) :=
        Real.continuous_cos.comp (continuous_const.mul continuous_id)
      exact Integrable.of_bound (hcont.measurable.comp_aemeasurable hXm).aestronglyMeasurable
        1 (ae_of_all P fun ω ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    have hsq_int : Integrable (fun ω ↦ (t * X ω) ^ 2 / 2) P := by
      have h : (fun ω ↦ (t * X ω) ^ 2 / 2) = fun ω ↦ (t ^ 2 / 2) * X ω ^ 2 := by ext ω; ring
      rw [h]; exact hsq.const_mul _
    have hsub_int : Integrable (fun ω ↦ Real.cos (t * X ω) - 1) P :=
      hcos_int.sub (integrable_const (1 : ℝ))
    have hadd_eq : ∫ ω, (Real.cos (t * X ω) - 1 + (t * X ω) ^ 2 / 2) ∂P =
        (∫ ω, (Real.cos (t * X ω) - 1) ∂P) + ∫ ω, ((t * X ω) ^ 2 / 2) ∂P :=
      integral_add hsub_int hsq_int
    have hsub_eq : ∫ ω, (Real.cos (t * X ω) - 1) ∂P =
        (∫ ω, Real.cos (t * X ω) ∂P) - ∫ _ω, (1 : ℝ) ∂P :=
      integral_sub hcos_int (integrable_const (1 : ℝ))
    have hre : (charFun (P.map X) t).re = ∫ ω, Real.cos (t * X ω) ∂P := by
      rw [charFun_eq_integral_cos_of_symm hXm hsymm t, Complex.ofReal_re]
    have hsq_val : ∫ ω, (t * X ω) ^ 2 / 2 ∂P = Var[X; P] * t ^ 2 / 2 := by
      have h : (fun ω ↦ (t * X ω) ^ 2 / 2) = fun ω ↦ (t ^ 2 / 2) * X ω ^ 2 := by ext ω; ring
      rw [h, integral_const_mul, ← hvar_eq]; ring
    rw [hadd_eq, hsub_eq, integral_const, hre, hsq_val]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    ring
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    (htend.eventually (gt_mem_nhds (show c₀ < 2 * c₀ by linarith)))
  let x₁ : ℝ := max 1 M₀
  have hx₁_pos : 0 < x₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hx₁_bound : ∀ x : ℝ, x₁ ≤ x → x ^ α * P.real {ω | x < |X ω|} ≤ 2 * c₀ := fun x hx ↦
    (hM₀ x (le_trans (le_max_right _ _) hx)).le
  suffices hJ : Tendsto
      (fun t : ℝ ↦
        (∫ s in Ioi (0 : ℝ),
          P.real {ω | s < |X ω|} * (|t| * (|t| * s - Real.sin (|t| * s)))) / |t| ^ α)
      (𝓝[≠] 0) (𝓝 (c₀ * kappaAlpha α)) by
    exact hJ.neg.congr fun t ↦ by rw [hJ_rel t, neg_div]
  let f : ℝ → ℝ → ℝ := fun t s ↦
    P.real {ω | s < |X ω|} * (|t| * (|t| * s - Real.sin (|t| * s)))
  have hf_int : ∀ t : ℝ, IntegrableOn (f t) (Ioi 0) volume := by
    intro t
    have hanti : Antitone (fun s : ℝ ↦ P.real {ω | s < |X ω|}) := fun _ _ hle ↦
      measureReal_mono fun _ hω ↦ lt_of_le_of_lt hle hω
    have hmeas : AEStronglyMeasurable (f t) (volume.restrict (Ioi 0)) :=
      (hanti.measurable.mul (measurable_const.mul
        ((measurable_const.mul measurable_id).sub
          (Real.measurable_sin.comp (measurable_const.mul measurable_id))))).aestronglyMeasurable
    have hnn : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ f t s := fun s hs ↦
      mul_nonneg measureReal_nonneg
        (mul_nonneg (abs_nonneg t) (sin_sub_le_zero_of_nonneg (mul_nonneg (abs_nonneg t) hs.le)))
    rw [← Ioc_union_Ioi_eq_Ioi hx₁_pos.le, integrableOn_union]
    constructor
    · refine (integrableOn_const (C := |t| ^ 4 * x₁ ^ 3 / 6) (hs := measure_Ioc_lt_top.ne)).mono'
        (hmeas.mono_set Ioc_subset_Ioi_self)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hnn s hs.1)]
      have hts : 0 ≤ |t| * s := mul_nonneg (abs_nonneg t) hs.1.le
      calc f t s ≤ 1 * (|t| * ((|t| * s) ^ 3 / 6)) :=
            mul_le_mul measureReal_le_one
              (mul_le_mul_of_nonneg_left (sub_sin_le_cube_div_six hts) (abs_nonneg t))
              (mul_nonneg (abs_nonneg t) (sin_sub_le_zero_of_nonneg hts)) zero_le_one
        _ = |t| ^ 4 * s ^ 3 / 6 := by ring
        _ ≤ |t| ^ 4 * x₁ ^ 3 / 6 := by
            have hs3 : s ^ 3 ≤ x₁ ^ 3 := pow_le_pow_left₀ hs.1.le hs.2 3
            gcongr
    · have hdom : IntegrableOn (fun s : ℝ ↦ (2 * c₀ * (|t| ^ 2 + |t|)) * s ^ (1 - α))
          (Ioi x₁) volume := (integrableOn_Ioi_rpow_of_lt (by linarith) hx₁_pos).const_mul _
      refine hdom.mono' (hmeas.mono_set (Ioi_subset_Ioi hx₁_pos.le))
        (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ ?_)
      have hs0 : 0 < s := lt_trans hx₁_pos hs
      have hs1 : 1 ≤ s := le_trans (le_max_left _ _) hs.le
      rw [Real.norm_eq_abs, abs_of_nonneg (hnn s hs0)]
      have hpow : s ^ α * s ^ (-α) = 1 := by
        rw [← Real.rpow_add hs0, add_neg_cancel, Real.rpow_zero]
      have htail : P.real {ω | s < |X ω|} ≤ 2 * c₀ * s ^ (-α) := by
        have hmul := mul_le_mul_of_nonneg_right (hx₁_bound s hs.le) (Real.rpow_nonneg hs0.le (-α))
        calc P.real {ω | s < |X ω|} = (s ^ α * s ^ (-α)) * P.real {ω | s < |X ω|} := by
              rw [hpow, one_mul]
          _ = s ^ α * P.real {ω | s < |X ω|} * s ^ (-α) := by ring
          _ ≤ 2 * c₀ * s ^ (-α) := hmul
      have hsin : |t| * s - Real.sin (|t| * s) ≤ (|t| + 1) * s := by
        linarith [Real.neg_one_le_sin (|t| * s)]
      calc f t s ≤ (2 * c₀ * s ^ (-α)) * (|t| * ((|t| + 1) * s)) :=
            mul_le_mul htail (mul_le_mul_of_nonneg_left hsin (abs_nonneg t))
              (mul_nonneg (abs_nonneg t)
                (sin_sub_le_zero_of_nonneg (mul_nonneg (abs_nonneg t) hs0.le))) (by positivity)
        _ = (2 * c₀ * (|t| ^ 2 + |t|)) * (s ^ (-α) * s ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = (2 * c₀ * (|t| ^ 2 + |t|)) * s ^ (1 - α) := by rw [← Real.rpow_add hs0]; ring_nf
  have hpart1 : Tendsto (fun t : ℝ ↦ (∫ s in Ioc 0 x₁, f t s) / |t| ^ α) (𝓝[≠] 0) (𝓝 0) := by
    have hlow : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (0 : ℝ) ≤ (∫ s in Ioc 0 x₁, f t s) / |t| ^ α :=
      eventually_nhdsWithin_of_forall fun t _ ↦
        div_nonneg (setIntegral_nonneg measurableSet_Ioc fun s hs ↦
          mul_nonneg measureReal_nonneg (mul_nonneg (abs_nonneg t)
            (sin_sub_le_zero_of_nonneg (mul_nonneg (abs_nonneg t) hs.1.le))))
          (Real.rpow_nonneg (abs_nonneg t) α)
    have hup : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
        (∫ s in Ioc 0 x₁, f t s) / |t| ^ α ≤ (x₁ ^ 4 / 6) * |t| ^ (4 - α) :=
      eventually_nhdsWithin_of_forall fun t ht ↦ by
        have htpos : 0 < |t| := abs_pos.mpr ht
        have hle : ∫ s in Ioc 0 x₁, f t s ≤ ∫ _s in Ioc 0 x₁, |t| ^ 4 * x₁ ^ 3 / 6 := by
          refine setIntegral_mono_on ((hf_int t).mono_set Ioc_subset_Ioi_self)
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun s hs ↦ ?_
          have hts : 0 ≤ |t| * s := mul_nonneg (abs_nonneg t) hs.1.le
          calc f t s ≤ 1 * (|t| * ((|t| * s) ^ 3 / 6)) :=
                mul_le_mul measureReal_le_one
                  (mul_le_mul_of_nonneg_left (sub_sin_le_cube_div_six hts) (abs_nonneg t))
                  (mul_nonneg (abs_nonneg t) (sin_sub_le_zero_of_nonneg hts)) zero_le_one
            _ = |t| ^ 4 * s ^ 3 / 6 := by ring
            _ ≤ |t| ^ 4 * x₁ ^ 3 / 6 := by
                have hs3 : s ^ 3 ≤ x₁ ^ 3 := pow_le_pow_left₀ hs.1.le hs.2 3
                gcongr
        have hconst : ∫ _s in Ioc 0 x₁, |t| ^ 4 * x₁ ^ 3 / 6 = (x₁ ^ 4 / 6) * |t| ^ 4 := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal hx₁_pos.le]; ring
        rw [hconst] at hle
        calc (∫ s in Ioc 0 x₁, f t s) / |t| ^ α
            ≤ ((x₁ ^ 4 / 6) * |t| ^ 4) / |t| ^ α :=
              div_le_div_of_nonneg_right hle (Real.rpow_nonneg htpos.le α)
          _ = (x₁ ^ 4 / 6) * (|t| ^ (4 : ℝ) / |t| ^ α) := by
              rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
          _ = (x₁ ^ 4 / 6) * |t| ^ (4 - α) := by rw [← Real.rpow_sub htpos]
    have htend_up : Tendsto (fun t : ℝ ↦ (x₁ ^ 4 / 6) * |t| ^ (4 - α)) (𝓝[≠] 0) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ |t|) (𝓝[≠] 0) (𝓝 0) :=
        (continuous_abs.tendsto 0 |>.mono_left nhdsWithin_le_nhds).trans (by simp)
      have h2 : Tendsto (fun t : ℝ ↦ |t| ^ (4 - α)) (𝓝[≠] 0) (𝓝 0) := by
        simpa [Real.zero_rpow (by linarith : (4 - α) ≠ 0)] using
          h1.rpow_const (Or.inr (by linarith : (0 : ℝ) ≤ 4 - α))
      simpa using h2.const_mul (x₁ ^ 4 / 6)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_up hlow hup
  let F : ℝ → ℝ → ℝ := fun t u ↦
    (Ioi (|t| * x₁)).indicator
      (fun u ↦ ((u - Real.sin u) / u ^ α) * ((u / |t|) ^ α * P.real {ω | u / |t| < |X ω|})) u
  have hpart2_eq : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      (∫ s in Ioi x₁, f t s) / |t| ^ α = ∫ u in Ioi (0 : ℝ), F t u :=
    eventually_nhdsWithin_of_forall fun t ht ↦ by
      have htpos : 0 < |t| := abs_pos.mpr ht
      have hsub := integral_comp_mul_left_Ioi
        (fun u : ℝ ↦ P.real {ω | u / |t| < |X ω|} * (u - Real.sin u)) x₁ htpos
      have hcongr : ∫ s in Ioi x₁, f t s =
          |t| * ∫ s in Ioi x₁,
            P.real {ω | |t| * s / |t| < |X ω|} * (|t| * s - Real.sin (|t| * s)) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
        dsimp only [f]; rw [mul_div_cancel_left₀ s htpos.ne']; ring
      rw [hcongr, hsub, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ htpos.ne', one_mul,
        ← integral_div, ← integral_indicator measurableSet_Ioi,
        ← integral_indicator measurableSet_Ioi]
      congr 1; ext u
      by_cases hu : u ∈ Ioi (|t| * x₁)
      · have hu0 : u ∈ Ioi (0 : ℝ) := Ioi_subset_Ioi (mul_nonneg htpos.le hx₁_pos.le) hu
        simp only [F, indicator_of_mem hu0, indicator_of_mem hu]
        rw [Real.div_rpow (mem_Ioi.mp hu0).le htpos.le]
        have hu_pow_ne : u ^ α ≠ 0 := (Real.rpow_pos_of_pos hu0 α).ne'
        field_simp [hu_pow_ne]
      · simp only [F, indicator_of_notMem hu]
        by_cases hu0 : u ∈ Ioi (0 : ℝ)
        · rw [indicator_of_mem hu0, indicator_of_notMem hu]
        · rw [indicator_of_notMem hu0]
  have hpart2 : Tendsto (fun t : ℝ ↦ (∫ s in Ioi x₁, f t s) / |t| ^ α)
      (𝓝[≠] 0) (𝓝 (c₀ * kappaAlpha α)) := by
    refine Tendsto.congr' (hpart2_eq.mono fun _ ht ↦ ht.symm) ?_
    have hbound_int : IntegrableOn (fun u : ℝ ↦ (2 * c₀) * ((u - Real.sin u) / u ^ α))
        (Ioi 0) volume := (integrableOn_kappaAlpha hα2 (by linarith)).const_mul (2 * c₀)
    have hlim_eq : ∫ u in Ioi (0 : ℝ), ((u - Real.sin u) / u ^ α) * c₀ = c₀ * kappaAlpha α := by
      rw [integral_mul_const, mul_comm, kappaAlpha_def]
    rw [← hlim_eq]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u ↦ (2 * c₀) * ((u - Real.sin u) / u ^ α)) ?_ ?_ hbound_int ?_
    · exact eventually_nhdsWithin_of_forall fun t _ ↦ by
        have hanti : Antitone (fun u : ℝ ↦ P.real {ω | u / |t| < |X ω|}) := fun _ _ hle ↦
          measureReal_mono fun _ hω ↦
            lt_of_le_of_lt (div_le_div_of_nonneg_right hle (abs_nonneg t)) hω
        have hmeas_inner : Measurable
            (fun u : ℝ ↦ ((u - Real.sin u) / u ^ α) *
              ((u / |t|) ^ α * P.real {ω | u / |t| < |X ω|})) :=
          ((measurable_id.sub Real.measurable_sin).div (measurable_id.pow_const α)).mul
            (((measurable_id.div_const |t|).pow_const α).mul hanti.measurable)
        exact (hmeas_inner.indicator measurableSet_Ioi).aestronglyMeasurable
    · exact eventually_nhdsWithin_of_forall fun t ht ↦ by
        have htpos : 0 < |t| := abs_pos.mpr ht
        refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_
        have hratio_nn : 0 ≤ (u - Real.sin u) / u ^ α :=
          div_nonneg (sin_sub_le_zero_of_nonneg hu.le) (Real.rpow_nonneg hu.le α)
        by_cases hmem : u ∈ Ioi (|t| * x₁)
        · simp only [F, indicator_of_mem hmem]
          have hx : x₁ ≤ u / |t| := (le_div_iff₀ htpos).mpr (by linarith [mem_Ioi.mp hmem])
          have hnn : 0 ≤ ((u - Real.sin u) / u ^ α) *
              ((u / |t|) ^ α * P.real {ω | u / |t| < |X ω|}) :=
            mul_nonneg hratio_nn
              (mul_nonneg (Real.rpow_nonneg (div_nonneg hu.le htpos.le) α) measureReal_nonneg)
          rw [Real.norm_eq_abs, abs_of_nonneg hnn, mul_comm (2 * c₀)]
          exact mul_le_mul_of_nonneg_left (hx₁_bound (u / |t|) hx) hratio_nn
        · simp only [F, indicator_of_notMem hmem, norm_zero]
          exact mul_nonneg (by linarith) hratio_nn
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_
      have habs_t : Tendsto (fun t : ℝ ↦ |t|) (𝓝[≠] 0) (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((continuous_abs.tendsto 0 |>.mono_left nhdsWithin_le_nhds).trans (by simp))
          (eventually_nhdsWithin_of_forall fun t ht ↦ abs_pos.mpr ht)
      have hdiv_atTop : Tendsto (fun t : ℝ ↦ u / |t|) (𝓝[≠] 0) atTop := by
        have hfun : (fun t : ℝ ↦ u / |t|) = fun t ↦ u * |t|⁻¹ := by ext t; rw [div_eq_mul_inv]
        rw [hfun]
        exact (tendsto_inv_nhdsGT_zero.comp habs_t).const_mul_atTop hu
      have hmul_lim : Tendsto
          (fun t : ℝ ↦ ((u - Real.sin u) / u ^ α) *
            ((u / |t|) ^ α * P.real {ω | u / |t| < |X ω|}))
          (𝓝[≠] 0) (𝓝 (((u - Real.sin u) / u ^ α) * c₀)) :=
        (htend.comp hdiv_atTop).const_mul _
      have hev_mem : ∀ᶠ t in 𝓝[≠] (0 : ℝ), u ∈ Ioi (|t| * x₁) := by
        have htx : Tendsto (fun t : ℝ ↦ |t| * x₁) (𝓝[≠] 0) (𝓝 0) := by
          simpa using (habs_t.mono_right nhdsWithin_le_nhds).mul_const x₁
        exact htx.eventually (gt_mem_nhds hu)
      exact hmul_lim.congr' (hev_mem.mono fun _ ht ↦ by simp [F, indicator_of_mem ht])
  have hsum := hpart1.add hpart2
  rw [zero_add] at hsum
  refine hsum.congr fun t ↦ ?_
  rw [← Ioc_union_Ioi_eq_Ioi hx₁_pos.le,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      ((hf_int t).mono_set Ioc_subset_Ioi_self)
      ((hf_int t).mono_set (Ioi_subset_Ioi hx₁_pos.le)), add_div]

/-- Lemma 3.3, complex `Asymptotics.IsLittleO` form:
$1 - \varphi(t) = \sigma^2 t^2 / 2 - c_0 \kappa_\alpha |t|^\alpha + o(|t|^\alpha)$ as $t \to 0$. -/
theorem lem_cf_isLittleO {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {α c₀ : ℝ}
    (hX : HasSymmetricRegVarTail X P α c₀) :
    (fun t : ℝ ↦
      (1 : ℂ) - charFun (P.map X) t -
        ((Var[X; P] * t ^ 2 / 2 - c₀ * kappaAlpha α * |t| ^ α : ℝ) : ℂ))
      =o[𝓝 0] (fun t : ℝ ↦ |t| ^ α) := by
  obtain ⟨hXm, hsymm, _, hα2, _, _, _⟩ := hasSymmetricRegVarTail_iff.mp hX
  have htend := lem_cf_tendsto hX
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hev_ne : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      |(1 - (charFun (P.map X) t).re - Var[X; P] * t ^ 2 / 2) / |t| ^ α +
        c₀ * kappaAlpha α| < ε := by
    have hsub := (htend.sub_const (-(c₀ * kappaAlpha α))).abs
    rw [sub_self, abs_zero] at hsub
    have hnorm : Tendsto
        (fun t : ℝ ↦ |(1 - (charFun (P.map X) t).re - Var[X; P] * t ^ 2 / 2) / |t| ^ α +
          c₀ * kappaAlpha α|) (𝓝[≠] 0) (𝓝 0) := by
      simpa [sub_neg_eq_add] using hsub
    exact hnorm.eventually (gt_mem_nhds hε)
  rw [eventually_nhdsWithin_iff] at hev_ne
  filter_upwards [hev_ne] with t ht
  by_cases ht0 : t = 0
  · subst ht0
    have hcf0 : charFun (P.map X) 0 = 1 := by
      rw [charFun_zero, Measure.real, Measure.map_apply_of_aemeasurable hXm MeasurableSet.univ,
        preimage_univ, measure_univ, ENNReal.toReal_one, Complex.ofReal_one]
    simp [hcf0, Real.zero_rpow (by linarith : α ≠ 0)]
  · have htpos : 0 < |t| := abs_pos.mpr ht0
    have hpow_pos : 0 < |t| ^ α := Real.rpow_pos_of_pos htpos α
    set r : ℝ := (charFun (P.map X) t).re
    have hcf_eq : charFun (P.map X) t = (r : ℂ) := by
      apply Complex.ext
      · rfl
      · exact charFun_im_eq_zero_of_symm hXm hsymm t
    have hlhs : (1 : ℂ) - charFun (P.map X) t -
        ((Var[X; P] * t ^ 2 / 2 - c₀ * kappaAlpha α * |t| ^ α : ℝ) : ℂ) =
        ((1 - r - Var[X; P] * t ^ 2 / 2 + c₀ * kappaAlpha α * |t| ^ α : ℝ) : ℂ) := by
      rw [hcf_eq]; push_cast; ring
    rw [hlhs, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpow_pos]
    calc |1 - r - Var[X; P] * t ^ 2 / 2 + c₀ * kappaAlpha α * |t| ^ α|
        = |((1 - r - Var[X; P] * t ^ 2 / 2) / |t| ^ α + c₀ * kappaAlpha α) * |t| ^ α| := by
          congr 1; field_simp [hpow_pos.ne']
      _ = |(1 - r - Var[X; P] * t ^ 2 / 2) / |t| ^ α + c₀ * kappaAlpha α| * |t| ^ α := by
          rw [abs_mul, abs_of_pos hpow_pos]
      _ ≤ ε * |t| ^ α := mul_le_mul_of_nonneg_right (ht ht0).le hpow_pos.le

/-! ### 3. Lemma 3.4 (`lem:cfZn`): Characteristic Function of $Z_n$ on the Annulus -/

/-- The scaled tail constant $\kappa^\ast := c_0 \kappa_\alpha / \sigma^\alpha$ appearing in
Lemma 3.4. -/
def kappaStar (α c₀ σ : ℝ) : ℝ :=
  c₀ * kappaAlpha α / σ ^ α

/-- Unfolding identity for `kappaStar`. -/
lemma kappaStar_def (α c₀ σ : ℝ) :
    kappaStar α c₀ σ = c₀ * kappaAlpha α / σ ^ α := by rfl

/-- Strict positivity `0 < kappaStar α c₀ σ` for `2 < α < 4`, `0 < c₀`, and `0 < σ`. -/
theorem kappaStar_pos {α c₀ σ : ℝ} (h2 : 2 < α) (h4 : α < 4) (hc₀ : 0 < c₀) (hσ : 0 < σ) :
    0 < kappaStar α c₀ σ := by
  rw [kappaStar_def]
  exact div_pos (mul_pos hc₀ (kappaAlpha_pos h2 h4)) (Real.rpow_pos_of_pos hσ α)

/-- For i.i.d. variables with `HasSymmetricRegVarTail (X 0) P α c₀`, the characteristic function of
`stdPartialSum X P n` is the `n`-th power of the rescaled characteristic function of `X 0`. -/
theorem charFun_stdPartialSum_eq_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {α c₀ : ℝ}
    (hind : iIndepFun X P) (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    (hX : HasSymmetricRegVarTail (X 0) P α c₀) (n : ℕ) (t : ℝ) :
    charFun (P.map (stdPartialSum X P n)) t =
      charFun (P.map (X 0)) (t / (√Var[X 0; P] * √(n : ℝ))) ^ n := by
  have hmean : P[X 0] = 0 := integral_eq_zero_of_hasSymmetricRegVarTail hX
  have hXm : ∀ j, AEMeasurable (X j) P := fun j ↦ (hident j).aemeasurable_fst
  have hstd : stdPartialSum X P n =
      fun ω ↦ (√Var[X 0; P] * √(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, X j ω := by
    ext ω; simp [stdPartialSum_apply, hmean]
  rw [hstd, charFun_map_mul_comp (Finset.aemeasurable_fun_sum _ fun j _ ↦ hXm j)]
  have hprod := (hind.precomp Subtype.val_injective).charFun_map_fun_finsetSum_eq_prod
    (s := Finset.range n) (fun j _ ↦ hXm j)
  have hprod_t := congr_fun hprod ((√Var[X 0; P] * √(n : ℝ))⁻¹ * t)
  simp only [Finset.prod_apply] at hprod_t
  rw [hprod_t, show (√Var[X 0; P] * √(n : ℝ))⁻¹ * t = t / (√Var[X 0; P] * √(n : ℝ)) by ring]
  calc ∏ j ∈ Finset.range n, charFun (P.map (X j)) (t / (√Var[X 0; P] * √(n : ℝ)))
      = ∏ _j ∈ Finset.range n, charFun (P.map (X 0)) (t / (√Var[X 0; P] * √(n : ℝ))) :=
        Finset.prod_congr rfl fun j _ ↦ by rw [(hident j).map_eq]
    _ = charFun (P.map (X 0)) (t / (√Var[X 0; P] * √(n : ℝ))) ^ n := by
        rw [Finset.prod_const, Finset.card_range]

/-- The characteristic function of `stdPartialSum X P n` is real-valued under
`HasSymmetricRegVarTail`. -/
theorem charFun_stdPartialSum_im_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {α c₀ : ℝ}
    (hind : iIndepFun X P) (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    (hX : HasSymmetricRegVarTail (X 0) P α c₀) (n : ℕ) (t : ℝ) :
    (charFun (P.map (stdPartialSum X P n)) t).im = 0 := by
  obtain ⟨hXm, hsymm, _, _, _, _, _⟩ := hasSymmetricRegVarTail_iff.mp hX
  rw [charFun_stdPartialSum_eq_pow hind hident hX n t]
  set z := charFun (P.map (X 0)) (t / (√Var[X 0; P] * √(n : ℝ)))
  have hzim : z.im = 0 := charFun_im_eq_zero_of_symm hXm hsymm _
  have hz : z = (z.re : ℂ) := Complex.ext rfl hzim
  rw [hz, ← Complex.ofReal_pow, Complex.ofReal_im]

private lemma abs_log_one_sub_add_le_sq {z : ℝ} (hz : |z| ≤ 1 / 2) :
    |Real.log (1 - z) + z| ≤ z ^ 2 := by
  have hz_low : -(1 / 2 : ℝ) ≤ z := (abs_le.mp hz).1
  have hz_hi : z ≤ 1 / 2 := (abs_le.mp hz).2
  have h1z : 0 < 1 - z := by linarith
  have hup : Real.log (1 - z) + z ≤ 0 := by linarith [Real.log_le_sub_one_of_pos h1z]
  have hderiv : ∀ x ∈ Icc (-(1 / 2 : ℝ)) (1 / 2),
      HasDerivAt (fun t : ℝ ↦ Real.log (1 - t) + t + t ^ 2)
        (x * (1 - 2 * x) / (1 - x)) x := fun x hx ↦ by
    have h1x : 1 - x ≠ 0 := by linarith [hx.2]
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := (hasDerivAt_id x).const_sub (1 : ℝ)
    have hall : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t) + t + t ^ 2)
        (-1 / (1 - x) + 1 + 2 * x ^ (2 - 1)) x :=
      ((hsub.log h1x).add (hasDerivAt_id x)).add (hasDerivAt_pow 2 x)
    convert hall using 1
    field_simp [h1x]; ring
  have hlow : 0 ≤ Real.log (1 - z) + z + z ^ 2 := by
    rcases le_total 0 z with h0z | hz0
    · have hmono : MonotoneOn (fun t : ℝ ↦ Real.log (1 - t) + t + t ^ 2) (Icc 0 (1 / 2)) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
          (fun x hx ↦ (hderiv x ⟨by linarith [hx.1], hx.2⟩).continuousAt.continuousWithinAt)
          (fun x hx ↦ by
            have hx' := interior_subset hx
            exact (hderiv x ⟨by linarith [hx'.1], hx'.2⟩).differentiableAt.differentiableWithinAt)
          (fun x hx ↦ by
            have hx' := interior_subset hx
            rw [(hderiv x ⟨by linarith [hx'.1], hx'.2⟩).deriv]
            exact div_nonneg (mul_nonneg hx'.1 (by linarith [hx'.2])) (by linarith [hx'.2]))
      simpa using hmono ⟨le_rfl, by norm_num⟩ ⟨h0z, hz_hi⟩ h0z
    · have hanti : AntitoneOn (fun t : ℝ ↦ Real.log (1 - t) + t + t ^ 2)
          (Icc (-(1 / 2 : ℝ)) 0) :=
        antitoneOn_of_deriv_nonpos (convex_Icc (-(1 / 2 : ℝ)) 0)
          (fun x hx ↦ (hderiv x ⟨hx.1, by linarith [hx.2]⟩).continuousAt.continuousWithinAt)
          (fun x hx ↦ by
            have hx' := interior_subset hx
            exact (hderiv x ⟨hx'.1, by linarith [hx'.2]⟩).differentiableAt.differentiableWithinAt)
          (fun x hx ↦ by
            have hx' := interior_subset hx
            rw [(hderiv x ⟨hx'.1, by linarith [hx'.2]⟩).deriv]
            exact div_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonpos_of_nonneg hx'.2 (by linarith [hx'.2]))
              (by linarith [hx'.2]))
      simpa using hanti ⟨hz_low, hz0⟩ ⟨by norm_num, le_rfl⟩ hz0
  exact abs_le.mpr ⟨by linarith, by linarith [sq_nonneg z]⟩

/-- Lemma 3.4: uniform asymptotic expansion of the characteristic function
of $Z_n$ on the annulus $1 \le |t| \le 2$. -/
theorem lem_cfZn_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {α c₀ : ℝ}
    (hind : iIndepFun X P) (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    (hX : HasSymmetricRegVarTail (X 0) P α c₀) :
    ∀ ε > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n ≥ N₀, ∀ t : ℝ, 1 ≤ |t| → |t| ≤ 2 →
      |((charFun (P.map (stdPartialSum X P n)) t).re * Real.exp (t ^ 2 / 2) - 1) /
          (kappaStar α c₀ (√Var[X 0; P]) * |t| ^ α * (n : ℝ) ^ (1 - α / 2)) - 1| < ε := by
  obtain ⟨hXm, hsymm, hvar, hα2, hα3, hc₀, _⟩ := hasSymmetricRegVarTail_iff.mp hX
  set σ : ℝ := √Var[X 0; P]
  have hσ : 0 < σ := Real.sqrt_pos.mpr hvar
  have hσ2 : σ ^ 2 = Var[X 0; P] := Real.sq_sqrt hvar.le
  set κ : ℝ := kappaAlpha α
  have hκ : 0 < κ := kappaAlpha_pos hα2 (by linarith)
  set κs : ℝ := kappaStar α c₀ σ
  have hκs : 0 < κs := kappaStar_pos hα2 (by linarith) hc₀ hσ
  intro ε hε
  let ε₁ : ℝ := min (ε / 3) (1 / 2)
  have hε₁ : 0 < ε₁ := lt_min (by linarith) (by norm_num)
  have hlim_eta : ∀ᶠ u in 𝓝[≠] (0 : ℝ),
      |(1 - (charFun (P.map (X 0)) u).re - Var[X 0; P] * u ^ 2 / 2) / |u| ^ α + c₀ * κ| <
        (c₀ * κ) * ε₁ := by
    have hsub := ((lem_cf_tendsto hX).sub_const (-(c₀ * κ))).abs
    rw [sub_self, abs_zero] at hsub
    have hsub' : Tendsto
        (fun u : ℝ ↦ |(1 - (charFun (P.map (X 0)) u).re - Var[X 0; P] * u ^ 2 / 2) / |u| ^ α +
          c₀ * κ|) (𝓝[≠] 0) (𝓝 0) := by simpa [sub_neg_eq_add] using hsub
    exact hsub'.eventually (gt_mem_nhds (mul_pos (mul_pos hc₀ hκ) hε₁))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hlim_eta
  obtain ⟨δ, hδ, hδ_prop⟩ := hlim_eta
  have h1_tend : Tendsto (fun n : ℕ ↦ 2 / (σ * √(n : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hσ)
  have h2_tend : Tendsto (fun n : ℕ ↦ (16 / κs) * (n : ℝ) ^ (α / 2 - 2)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (α / 2 - 2)) atTop (𝓝 0) := by
      have h := (tendsto_rpow_neg_atTop (by linarith : 0 < 2 - α / 2)).comp
        tendsto_natCast_atTop_atTop
      refine h.congr fun n ↦ ?_
      dsimp only [Function.comp_apply]
      congr 1; ring
    simpa using hpow.const_mul (16 / κs)
  have h3_tend : Tendsto (fun n : ℕ ↦ 4 * κs * (2 : ℝ) ^ α * (n : ℝ) ^ (1 - α / 2))
      atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - α / 2)) atTop (𝓝 0) := by
      have h := (tendsto_rpow_neg_atTop (by linarith : 0 < α / 2 - 1)).comp
        tendsto_natCast_atTop_atTop
      refine h.congr fun n ↦ ?_
      dsimp only [Function.comp_apply]
      congr 1; ring
    simpa using hpow.const_mul (4 * κs * (2 : ℝ) ^ α)
  have hev_N : ∀ᶠ n : ℕ in atTop,
      1 ≤ n ∧ 2 / (σ * √(n : ℝ)) < δ ∧ (4 : ℝ) / (n : ℝ) ≤ 1 / 2 ∧
      (16 / κs) * (n : ℝ) ^ (α / 2 - 2) < min (ε / 3) (1 / 4) ∧
      4 * κs * (2 : ℝ) ^ α * (n : ℝ) ^ (1 - α / 2) < min (ε / 3) 1 := by
    refine (eventually_ge_atTop 1).and ((h1_tend.eventually (gt_mem_nhds hδ)).and ?_)
    have h4n : ∀ᶠ n : ℕ in atTop, (4 : ℝ) / (n : ℝ) ≤ 1 / 2 :=
      (eventually_ge_atTop 8).mono fun n hn ↦ by
        have hn8 : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        rw [div_le_iff₀ (by linarith)]; linarith
    exact h4n.and ((h2_tend.eventually (gt_mem_nhds (lt_min (by linarith) (by norm_num)))).and
      (h3_tend.eventually (gt_mem_nhds (lt_min (by linarith) zero_lt_one))))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev_N
  refine ⟨N₀, (hN₀ N₀ le_rfl).1, fun n hn t ht1 ht2 ↦ ?_⟩
  obtain ⟨hn1, hδn, h4n, hlog_err, hexp_err⟩ := hN₀ n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le zero_lt_one hn1
  have hsqn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hden_pos : 0 < σ * √(n : ℝ) := mul_pos hσ hsqn_pos
  set u : ℝ := t / (σ * √(n : ℝ))
  have hu_abs : |u| = |t| / (σ * √(n : ℝ)) := by rw [abs_div, abs_of_pos hden_pos]
  have hu_pos : 0 < |u| := by rw [hu_abs]; exact div_pos (by linarith) hden_pos
  have hu_ne : u ≠ 0 := abs_pos.mp hu_pos
  have hu_lt_δ : |u| < δ := lt_of_le_of_lt
    (by rw [hu_abs]; exact div_le_div_of_nonneg_right ht2 hden_pos.le) hδn
  have heta : |(1 - (charFun (P.map (X 0)) u).re - Var[X 0; P] * u ^ 2 / 2) / |u| ^ α +
      c₀ * κ| < (c₀ * κ) * ε₁ :=
    hδ_prop (by simpa [Real.dist_eq] using hu_lt_δ) hu_ne
  set z : ℝ := 1 - (charFun (P.map (X 0)) u).re
  set A : ℝ := κs * |t| ^ α * (n : ℝ) ^ (1 - α / 2)
  have hA_pos : 0 < A := mul_pos (mul_pos hκs (Real.rpow_pos_of_pos (by linarith) α))
    (Real.rpow_pos_of_pos hn_pos _)
  have h4A : 4 * A < min (ε / 3) 1 := by
    have h2a : |t| ^ α ≤ (2 : ℝ) ^ α := Real.rpow_le_rpow (by linarith) ht2 (by linarith)
    have hle : 4 * A ≤ 4 * κs * (2 : ℝ) ^ α * (n : ℝ) ^ (1 - α / 2) := by
      dsimp only [A]
      have : κs * |t| ^ α * (n : ℝ) ^ (1 - α / 2) ≤ κs * (2 : ℝ) ^ α * (n : ℝ) ^ (1 - α / 2) := by
        gcongr
      linarith
    exact lt_of_le_of_lt hle hexp_err
  have hu_pow : |u| ^ α = |t| ^ α / (σ ^ α * (n : ℝ) ^ (α / 2)) := by
    rw [hu_abs, Real.div_rpow (by linarith) hden_pos.le, Real.mul_rpow hσ.le hsqn_pos.le,
      Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]; ring_nf
  have hσu2 : Var[X 0; P] * u ^ 2 / 2 = t ^ 2 / (2 * (n : ℝ)) := by
    have hsqn : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
    dsimp only [u]; rw [← hσ2]; field_simp [hσ.ne', hsqn_pos.ne']; rw [hsqn]
  have hA_eq : (n : ℝ) * (c₀ * κ * |u| ^ α) = A := by
    dsimp only [A, κs]; rw [kappaStar_def, hu_pow]
    have hpow_n : (n : ℝ) * ((n : ℝ) ^ (α / 2))⁻¹ = (n : ℝ) ^ (1 - α / 2) := by
      rw [← Real.rpow_neg hn_pos.le,
        ← Real.rpow_one_add' hn_pos.le (by linarith : 1 + -(α / 2) ≠ 0)]; ring_nf
    calc (n : ℝ) * (c₀ * κ * (|t| ^ α / (σ ^ α * (n : ℝ) ^ (α / 2))))
        = (c₀ * κ / σ ^ α) * |t| ^ α * ((n : ℝ) * ((n : ℝ) ^ (α / 2))⁻¹) := by ring
      _ = (c₀ * κ / σ ^ α) * |t| ^ α * (n : ℝ) ^ (1 - α / 2) := by rw [hpow_n]
  have hmain_err : |(t ^ 2 / 2 - (n : ℝ) * z) - A| < A * ε₁ := by
    have hupow : 0 < |u| ^ α := Real.rpow_pos_of_pos hu_pos α
    have h1 : (t ^ 2 / 2 - (n : ℝ) * z) - A =
        -((n : ℝ) * |u| ^ α * ((z - Var[X 0; P] * u ^ 2 / 2) / |u| ^ α + c₀ * κ)) := by
      rw [← hA_eq]
      have hnt : (n : ℝ) * (Var[X 0; P] * u ^ 2 / 2) = t ^ 2 / 2 := by
        rw [hσu2]; field_simp [hn_pos.ne']
      calc t ^ 2 / 2 - (n : ℝ) * z - (n : ℝ) * (c₀ * κ * |u| ^ α)
          = (n : ℝ) * (Var[X 0; P] * u ^ 2 / 2) - (n : ℝ) * z - (n : ℝ) * (c₀ * κ * |u| ^ α) := by
            rw [hnt]
        _ = -((n : ℝ) * |u| ^ α * ((z - Var[X 0; P] * u ^ 2 / 2) / |u| ^ α + c₀ * κ)) := by
            field_simp [hupow.ne']; ring
    rw [h1, abs_neg, abs_mul, abs_of_pos (mul_pos hn_pos hupow)]
    calc (n : ℝ) * |u| ^ α * |(z - Var[X 0; P] * u ^ 2 / 2) / |u| ^ α + c₀ * κ|
        < (n : ℝ) * |u| ^ α * (c₀ * κ * ε₁) := mul_lt_mul_of_pos_left heta (mul_pos hn_pos hupow)
      _ = ((n : ℝ) * (c₀ * κ * |u| ^ α)) * ε₁ := by ring
      _ = A * ε₁ := by rw [hA_eq]
  have hz_bound : |z| ≤ 4 / (n : ℝ) := by
    have hA_le : A ≤ 1 / 4 := by linarith [lt_of_lt_of_le h4A (min_le_right _ _)]
    have ht2_le : t ^ 2 / 2 ≤ 2 := by nlinarith [abs_le.mp ht2]
    have hdiff : |(t ^ 2 / 2 - (n : ℝ) * z) - A| ≤ A / 2 := by
      have hε₁_le : ε₁ ≤ 1 / 2 := min_le_right _ _
      nlinarith [hmain_err, hA_pos]
    have hnz : |(n : ℝ) * z| ≤ 4 :=
      abs_le.mpr ⟨by linarith [(abs_le.mp hdiff).2, sq_nonneg t],
        by linarith [(abs_le.mp hdiff).1]⟩
    rw [abs_mul, abs_of_pos hn_pos] at hnz
    exact (le_div_iff₀ hn_pos).mpr (by linarith)
  have hz_half : |z| ≤ 1 / 2 := le_trans hz_bound h4n
  set w : ℝ := (n : ℝ) * Real.log (1 - z) + t ^ 2 / 2
  have h1z_pos : 0 < 1 - z := by linarith [(abs_le.mp hz_half).2]
  have hcfZn_eq : (charFun (P.map (stdPartialSum X P n)) t).re * Real.exp (t ^ 2 / 2) =
      Real.exp w := by
    rw [charFun_stdPartialSum_eq_pow hind hident hX n t]
    have hcf_re : charFun (P.map (X 0)) u = ((1 - z : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [z]
      · exact charFun_im_eq_zero_of_symm hXm hsymm u
    change ((charFun (P.map (X 0)) u) ^ n).re * Real.exp (t ^ 2 / 2) = Real.exp w
    rw [hcf_re, ← Complex.ofReal_pow, Complex.ofReal_re]
    have hpow_exp : (1 - z) ^ n = Real.exp ((n : ℝ) * Real.log (1 - z)) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log h1z_pos, Real.rpow_natCast]
    rw [hpow_exp, ← Real.exp_add]
  have hlog_part : (n : ℝ) * z ^ 2 / A < min (ε / 3) (1 / 4) := by
    have hA_low : κs * (n : ℝ) ^ (1 - α / 2) ≤ A := by
      dsimp only [A]
      have h1t : (1 : ℝ) ≤ |t| ^ α := Real.one_le_rpow ht1 (by linarith)
      calc κs * (n : ℝ) ^ (1 - α / 2) = κs * 1 * (n : ℝ) ^ (1 - α / 2) := by ring
        _ ≤ κs * |t| ^ α * (n : ℝ) ^ (1 - α / 2) := by gcongr
    have hz2 : z ^ 2 ≤ 16 / (n : ℝ) ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg z) hz_bound 2
      rw [sq_abs, div_pow] at h
      norm_num at h
      exact h
    have hnum : (n : ℝ) * z ^ 2 ≤ 16 / (n : ℝ) := by
      calc (n : ℝ) * z ^ 2 ≤ (n : ℝ) * (16 / (n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hz2 hn_pos.le
        _ = 16 / (n : ℝ) := by field_simp [hn_pos.ne']
    have hdiv_eq : (16 / (n : ℝ)) / (κs * (n : ℝ) ^ (1 - α / 2)) =
        (16 / κs) * (n : ℝ) ^ (α / 2 - 2) := by
      have hpow : ((n : ℝ) * (n : ℝ) ^ (1 - α / 2))⁻¹ = (n : ℝ) ^ (α / 2 - 2) := by
        rw [← Real.rpow_one_add' hn_pos.le (by linarith : 1 + (1 - α / 2) ≠ 0),
          ← Real.rpow_neg hn_pos.le]; ring_nf
      calc (16 / (n : ℝ)) / (κs * (n : ℝ) ^ (1 - α / 2))
          = (16 / κs) * ((n : ℝ) * (n : ℝ) ^ (1 - α / 2))⁻¹ := by ring
        _ = (16 / κs) * (n : ℝ) ^ (α / 2 - 2) := by rw [hpow]
    calc (n : ℝ) * z ^ 2 / A
        ≤ (16 / (n : ℝ)) / (κs * (n : ℝ) ^ (1 - α / 2)) :=
          div_le_div₀ (by positivity) hnum (mul_pos hκs (Real.rpow_pos_of_pos hn_pos _)) hA_low
      _ = (16 / κs) * (n : ℝ) ^ (α / 2 - 2) := hdiv_eq
      _ < min (ε / 3) (1 / 4) := hlog_err
  have hwA_tri : |w / A - 1| ≤ (n : ℝ) * z ^ 2 / A + |(t ^ 2 / 2 - (n : ℝ) * z) - A| / A := by
    have hw_sub : w - A = (n : ℝ) * (Real.log (1 - z) + z) + ((t ^ 2 / 2 - (n : ℝ) * z) - A) := by
      dsimp only [w]; ring
    have htri : |w - A| ≤ (n : ℝ) * z ^ 2 + |(t ^ 2 / 2 - (n : ℝ) * z) - A| := by
      rw [hw_sub]
      calc |(n : ℝ) * (Real.log (1 - z) + z) + ((t ^ 2 / 2 - (n : ℝ) * z) - A)|
          ≤ |(n : ℝ) * (Real.log (1 - z) + z)| + |(t ^ 2 / 2 - (n : ℝ) * z) - A| := abs_add_le _ _
        _ = (n : ℝ) * |Real.log (1 - z) + z| + |(t ^ 2 / 2 - (n : ℝ) * z) - A| := by
            rw [abs_mul, abs_of_pos hn_pos]
        _ ≤ (n : ℝ) * z ^ 2 + |(t ^ 2 / 2 - (n : ℝ) * z) - A| := by
            gcongr; exact abs_log_one_sub_add_le_sq hz_half
    rw [show w / A - 1 = (w - A) / A by field_simp [hA_pos.ne'], abs_div, abs_of_pos hA_pos,
      ← add_div]
    exact div_le_div_of_nonneg_right htri hA_pos.le
  have hmain_div : |(t ^ 2 / 2 - (n : ℝ) * z) - A| / A < ε₁ :=
    (div_lt_iff₀ hA_pos).mpr (by rw [mul_comm ε₁ A]; exact hmain_err)
  have hwA_err : |w / A - 1| < 2 * ε / 3 := by
    linarith [lt_of_lt_of_le hlog_part (min_le_left _ _),
      lt_of_lt_of_le hmain_div (min_le_left _ _)]
  have hwA_le_two : |w / A| ≤ 2 := by
    have h3 : |w / A - 1| ≤ 3 / 4 := by
      linarith [lt_of_lt_of_le hlog_part (min_le_right _ _),
        lt_of_lt_of_le hmain_div (min_le_right _ _)]
    have := abs_sub_abs_le_abs_sub (w / A) 1
    rw [abs_one] at this; linarith
  have hw_le_one : |w| ≤ 1 := by
    have hwA : |w| = |w / A| * A := by
      rw [abs_div, abs_of_pos hA_pos, div_mul_cancel₀ _ hA_pos.ne']
    rw [hwA]
    have h1 : |w / A| * A ≤ 2 * A := mul_le_mul_of_nonneg_right hwA_le_two hA_pos.le
    linarith [lt_of_lt_of_le h4A (min_le_right _ _)]
  rw [hcfZn_eq,
    show (Real.exp w - 1) / A - 1 = (Real.exp w - 1 - w) / A + (w / A - 1) by
      field_simp [hA_pos.ne']; ring]
  have hexp_bound : |(Real.exp w - 1 - w) / A| ≤ 4 * A := by
    rw [abs_div, abs_of_pos hA_pos]
    have h2 : w ^ 2 / A = |w / A| ^ 2 * A := by rw [sq_abs, div_pow]; field_simp [hA_pos.ne']
    have h3 : |w / A| ^ 2 ≤ 4 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) hwA_le_two 2
      norm_num at h
      rw [sq_abs]
      exact h
    calc |Real.exp w - 1 - w| / A
        ≤ w ^ 2 / A :=
          div_le_div_of_nonneg_right (Real.abs_exp_sub_one_sub_id_le hw_le_one) hA_pos.le
      _ = |w / A| ^ 2 * A := h2
      _ ≤ 4 * A := mul_le_mul_of_nonneg_right h3 hA_pos.le
  calc |(Real.exp w - 1 - w) / A + (w / A - 1)|
      ≤ |(Real.exp w - 1 - w) / A| + |w / A - 1| := abs_add_le _ _
    _ < ε / 3 + 2 * ε / 3 :=
        add_lt_add (lt_of_le_of_lt hexp_bound (lt_of_lt_of_le h4A (min_le_left _ _))) hwA_err
    _ = ε := by ring

/-- Additive form of Lemma 3.4: uniformly for $1 \le |t| \le 2$,
$|\mathrm{Re}\,\varphi_{Z_n}(t) - e^{-t^2/2}(1 + \kappa^\ast |t|^\alpha n^{1-\alpha/2})|
\le \varepsilon e^{-t^2/2} \kappa^\ast |t|^\alpha n^{1-\alpha/2}$. -/
theorem lem_cfZn_uniform_abs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {α c₀ : ℝ}
    (hind : iIndepFun X P) (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    (hX : HasSymmetricRegVarTail (X 0) P α c₀) :
    ∀ ε > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n ≥ N₀, ∀ t : ℝ, 1 ≤ |t| → |t| ≤ 2 →
      |(charFun (P.map (stdPartialSum X P n)) t).re -
          Real.exp (-(t ^ 2 / 2)) *
            (1 + kappaStar α c₀ (√Var[X 0; P]) * |t| ^ α * (n : ℝ) ^ (1 - α / 2))| ≤
        ε * Real.exp (-(t ^ 2 / 2)) *
          (kappaStar α c₀ (√Var[X 0; P]) * |t| ^ α * (n : ℝ) ^ (1 - α / 2)) := by
  obtain ⟨_, _, hvar, hα2, hα3, hc₀, _⟩ := hasSymmetricRegVarTail_iff.mp hX
  intro ε hε
  obtain ⟨N₀, hN₀1, hN₀⟩ := lem_cfZn_uniform hind hident hX ε hε
  refine ⟨N₀, hN₀1, fun n hn t ht1 ht2 ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (le_trans hN₀1 hn)
  set A : ℝ := kappaStar α c₀ (√Var[X 0; P]) * |t| ^ α * (n : ℝ) ^ (1 - α / 2)
  have hA_pos : 0 < A := mul_pos
    (mul_pos (kappaStar_pos hα2 (by linarith) hc₀ (Real.sqrt_pos.mpr hvar))
      (Real.rpow_pos_of_pos (by linarith) α))
    (Real.rpow_pos_of_pos hn_pos _)
  have hexp_pos : 0 < Real.exp (-(t ^ 2 / 2)) := Real.exp_pos _
  have hfac : (charFun (P.map (stdPartialSum X P n)) t).re - Real.exp (-(t ^ 2 / 2)) * (1 + A) =
      Real.exp (-(t ^ 2 / 2)) * A *
        (((charFun (P.map (stdPartialSum X P n)) t).re * Real.exp (t ^ 2 / 2) - 1) / A - 1) := by
    have hexp_inv : Real.exp (-(t ^ 2 / 2)) * Real.exp (t ^ 2 / 2) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    field_simp [hA_pos.ne']
    calc (charFun (P.map (stdPartialSum X P n)) t).re - Real.exp (-(t ^ 2 / 2)) * (1 + A)
        = (charFun (P.map (stdPartialSum X P n)) t).re *
            (Real.exp (-(t ^ 2 / 2)) * Real.exp (t ^ 2 / 2)) -
            Real.exp (-(t ^ 2 / 2)) * (1 + A) := by rw [hexp_inv, mul_one]
      _ = Real.exp (-(t ^ 2 / 2)) *
            ((charFun (P.map (stdPartialSum X P n)) t).re * Real.exp (t ^ 2 / 2) - 1 - A) := by
          ring
  rw [hfac, abs_mul, abs_of_pos (mul_pos hexp_pos hA_pos)]
  calc Real.exp (-(t ^ 2 / 2)) * A *
        |((charFun (P.map (stdPartialSum X P n)) t).re * Real.exp (t ^ 2 / 2) - 1) / A - 1|
      ≤ Real.exp (-(t ^ 2 / 2)) * A * ε :=
        mul_le_mul_of_nonneg_left (hN₀ n hn t ht1 ht2).le (mul_pos hexp_pos hA_pos).le
    _ = ε * Real.exp (-(t ^ 2 / 2)) * A := by ring

end Papers.arxiv_2601_04490
