module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taha El Bakkali, El Mahdi Chayti, Qiuyi
   Zhang, Imane Rahali, Omar Saadi, "Stochastic Zeroth-Order Optimization Under Heavy-Tailed
   Noise", arXiv:2605.17394, https://arxiv.org/abs/2605.17394. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_17394.Defs

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Density

/-!
# Weak-$L_2$ Gradient Noise with Infinite Variance

This module formalizes the symmetric heavy-tailed distribution with density
$\rho(z) = |z|^{-3}\mathbf{1}_{\{|z| \ge 1\}}$ and proves that the weak-$L_2$ gradient-noise
assumption (`HasWeakLpGradNoise ℙ F 2 1`) strictly generalizes the classical bounded-variance
regime: adding a linear first-coordinate perturbation $Z(\xi) x_1$ to any $L$-smooth objective
$f_0$ preserves $L$-smoothness and the population objective while satisfying the weak-$L_2$ tail
bound with $\sigma = 1$ yet having infinite gradient-noise variance. Verified strictly under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Weak-$L_2$ density and measure**: `Papers.«arxiv-2605.17394».weakL2Density`,
  `weakL2Density_def`, `measurable_weakL2Density`, `weakL2Measure`, `weakL2Measure_def`,
  `integrable_weakL2Density`, `integral_weakL2Density`,
  `instIsProbabilityMeasureWeakL2Measure`, `integrable_abs_weakL2Measure`,
  `integral_abs_weakL2Measure`, `integrable_id_weakL2Measure`, `integral_id_weakL2Measure`,
  `weakL2Measure_real_abs_gt_eq`, `weakL2Measure_real_abs_gt_le`,
  `not_integrable_sq_weakL2Measure`, `lintegral_ofReal_sq_weakL2Measure`.
* **Infinite-variance weak-$L_2$ counterexample**:
  `Papers.«arxiv-2605.17394».prop_p2_infinite_variance`,
  `Papers.«arxiv-2605.17394».weakL2Counterexample_witness`.

## Source correspondence

`main.tex` (`arXiv:2605.17394v1`):
* `\label{prop:p2-infinite-variance}`: `prop_p2_infinite_variance`, together with the supporting
  density/moment computations on `weakL2Density` and `weakL2Measure`, and the non-vacuity witness
  `weakL2Counterexample_witness`.
-/

public section
noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set PaperLib
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2605_17394

/-! ### 1. Weak-`L₂` Density and Probability Measure on `ℝ` -/

/-- Symmetric heavy-tailed probability density `ρ(z) = |z| ^ (-3)` on `{|z| ≥ 1}` and `0` on
`{|z| < 1}`. -/
def weakL2Density (z : ℝ) : ℝ := if 1 ≤ |z| then |z| ^ (-3 : ℝ) else 0

/-- Definitional formula for `weakL2Density`. -/
theorem weakL2Density_def (z : ℝ) :
    weakL2Density z = if 1 ≤ |z| then |z| ^ (-3 : ℝ) else 0 := by rfl

/-- Even symmetry of `weakL2Density`. -/
@[simp, grind =]
theorem weakL2Density_neg (z : ℝ) : weakL2Density (-z) = weakL2Density z := by
  simp only [weakL2Density_def, abs_neg]

/-- Evaluation of `weakL2Density` on `{z | 1 ≤ |z|}`. -/
@[simp]
theorem weakL2Density_of_one_le {z : ℝ} (hz : 1 ≤ |z|) :
    weakL2Density z = |z| ^ (-3 : ℝ) := by
  rw [weakL2Density_def]; split_ifs; rfl

/-- Evaluation of `weakL2Density` on `{z | |z| < 1}`. -/
@[simp]
theorem weakL2Density_of_abs_lt_one {z : ℝ} (hz : |z| < 1) : weakL2Density z = 0 := by
  rw [weakL2Density_def]; split_ifs with h
  · exact absurd (hz.trans_le h) (lt_irrefl _)
  · rfl

/-- Nonnegativity of `weakL2Density`. -/
theorem weakL2Density_nonneg (z : ℝ) : 0 ≤ weakL2Density z := by
  rw [weakL2Density_def]
  split_ifs
  · exact Real.rpow_nonneg (abs_nonneg z) _
  · exact le_rfl

/-- Borel measurability of `weakL2Density`. -/
theorem measurable_weakL2Density : Measurable weakL2Density := by
  rw [show weakL2Density = fun z ↦ if 1 ≤ |z| then |z| ^ (-3 : ℝ) else 0 from
    funext weakL2Density_def]
  exact Measurable.ite (measurableSet_le measurable_const continuous_abs.measurable)
    (continuous_abs.measurable.pow_const _) measurable_const

/-- Probability measure on `ℝ` with Lebesgue density `weakL2Density`. -/
def weakL2Measure : Measure ℝ :=
  volume.withDensity (fun z ↦ ENNReal.ofReal (weakL2Density z))

/-- Definitional formula for `weakL2Measure`. -/
theorem weakL2Measure_def :
    weakL2Measure = volume.withDensity (fun z ↦ ENNReal.ofReal (weakL2Density z)) := by rfl

private lemma weakL2Density_mul_ae_zero_Ioc (φ : ℝ → ℝ) :
    (fun z ↦ weakL2Density z * φ z) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] 0 := by
  have hne : ∀ᵐ z ∂(volume.restrict (Ioc (0 : ℝ) 1)), z ≠ 1 :=
    ae_restrict_of_ae (ae_iff.mpr (by simp))
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with z ⟨hz0, hz1⟩ hzne
  have hlt : |z| < 1 := by
    rw [abs_of_pos hz0]
    exact lt_of_le_of_ne hz1 hzne
  simp [weakL2Density_of_abs_lt_one hlt]

private lemma integrableOn_Ioc_zero_one_weakL2Density_mul (φ : ℝ → ℝ) :
    IntegrableOn (fun z ↦ weakL2Density z * φ z) (Ioc (0 : ℝ) 1) volume :=
  (integrable_zero _ _ _).congr (weakL2Density_mul_ae_zero_Ioc φ).symm

private lemma setIntegral_Ioc_zero_one_weakL2Density_mul (φ : ℝ → ℝ) :
    ∫ z in Ioc (0 : ℝ) 1, weakL2Density z * φ z = 0 := by
  rw [integral_congr_ae (weakL2Density_mul_ae_zero_Ioc φ)]
  simp

private lemma weakL2Density_mul_eqOn_Ioi_one (φ : ℝ → ℝ) :
    EqOn (fun z ↦ weakL2Density z * φ z) (fun z ↦ z ^ (-3 : ℝ) * φ z) (Ioi (1 : ℝ)) := by
  intro z hz
  have hz1 : 1 < z := hz
  have hzpos : 0 < z := zero_lt_one.trans hz1
  dsimp only
  rw [weakL2Density_of_one_le (by rw [abs_of_pos hzpos]; exact hz1.le), abs_of_pos hzpos]

private lemma integrableOn_Ioi_zero_weakL2Density_mul_iff (φ : ℝ → ℝ) :
    IntegrableOn (fun z ↦ weakL2Density z * φ z) (Ioi (0 : ℝ)) volume ↔
      IntegrableOn (fun z ↦ z ^ (-3 : ℝ) * φ z) (Ioi (1 : ℝ)) volume := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1), integrableOn_union,
    and_iff_right (integrableOn_Ioc_zero_one_weakL2Density_mul φ)]
  exact integrableOn_congr_fun (weakL2Density_mul_eqOn_Ioi_one φ) measurableSet_Ioi

private lemma integrable_weakL2Density_mul_of_even {φ : ℝ → ℝ} (heven : ∀ z, φ (-z) = φ z) :
    Integrable (fun z ↦ weakL2Density z * φ z) volume ↔
      IntegrableOn (fun z ↦ z ^ (-3 : ℝ) * φ z) (Ioi (1 : ℝ)) volume := by
  let f : ℝ → ℝ := fun z ↦ weakL2Density z * φ z
  have hfeven : ∀ z, f (-z) = f z := fun z ↦ by
    simp only [f, weakL2Density_neg, heven]
  have hIic : IntegrableOn f (Iic (0 : ℝ)) volume ↔ IntegrableOn f (Ioi (0 : ℝ)) volume := by
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (f := f) (s := Ici (0 : ℝ))
    have hcomp : f ∘ Neg.neg = f := funext hfeven
    have hpre : Neg.neg ⁻¹' Ici (0 : ℝ) = Iic (0 : ℝ) := by ext z; simp
    rw [hcomp, hpre, integrableOn_Ici_iff_integrableOn_Ioi] at hmp
    exact hmp
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union, hIic,
    and_self, integrableOn_Ioi_zero_weakL2Density_mul_iff]

private lemma integral_weakL2Density_mul_of_even {φ : ℝ → ℝ} (heven : ∀ z, φ (-z) = φ z)
    (hint : IntegrableOn (fun z ↦ z ^ (-3 : ℝ) * φ z) (Ioi (1 : ℝ)) volume) :
    ∫ z, weakL2Density z * φ z ∂volume = 2 * ∫ z in Ioi (1 : ℝ), z ^ (-3 : ℝ) * φ z := by
  let f : ℝ → ℝ := fun z ↦ weakL2Density z * φ z
  have hIoi_int : IntegrableOn f (Ioi (0 : ℝ)) volume :=
    (integrableOn_Ioi_zero_weakL2Density_mul_iff φ).mpr hint
  have hIic_int : IntegrableOn f (Iic (0 : ℝ)) volume := by
    have hcomp := (integrable_weakL2Density_mul_of_even heven).mpr hint
    exact hcomp.integrableOn
  have hIic_eq : ∫ z in Iic (0 : ℝ), f z = ∫ z in Ioi (0 : ℝ), f z := by
    have h := integral_comp_neg_Iic (0 : ℝ) f
    simp only [neg_zero] at h
    rw [← h]
    refine setIntegral_congr_fun measurableSet_Iic fun z _ ↦ ?_
    simp [f, weakL2Density_neg, heven]
  have hIoi_eq : ∫ z in Ioi (0 : ℝ), f z = ∫ z in Ioi (1 : ℝ), z ^ (-3 : ℝ) * φ z := by
    have hunion : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) :=
      (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [hunion, setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi
      (integrableOn_Ioc_zero_one_weakL2Density_mul φ)
      ((integrableOn_congr_fun (weakL2Density_mul_eqOn_Ioi_one φ) measurableSet_Ioi).mpr hint),
      setIntegral_Ioc_zero_one_weakL2Density_mul φ, zero_add]
    exact setIntegral_congr_fun measurableSet_Ioi (weakL2Density_mul_eqOn_Ioi_one φ)
  rw [← intervalIntegral.integral_Iic_add_Ioi hIic_int hIoi_int, hIic_eq, hIoi_eq, two_mul]

/-- `weakL2Density` is Lebesgue-integrable on `ℝ`. -/
theorem integrable_weakL2Density : Integrable weakL2Density volume := by
  have heq : weakL2Density = fun z ↦ weakL2Density z * 1 := funext fun z ↦ (mul_one _).symm
  rw [heq, integrable_weakL2Density_mul_of_even (fun _ ↦ rfl)]
  simpa only [mul_one] using
    integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) zero_lt_one

/-- The total Lebesgue integral of `weakL2Density` over `ℝ` equals `1`. -/
theorem integral_weakL2Density : ∫ z, weakL2Density z ∂volume = 1 := by
  have hint : IntegrableOn (fun z : ℝ ↦ z ^ (-3 : ℝ) * 1) (Ioi (1 : ℝ)) volume := by
    simpa only [mul_one] using
      integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) zero_lt_one
  have heq : weakL2Density = fun z ↦ weakL2Density z * 1 := funext fun z ↦ (mul_one _).symm
  rw [heq, integral_weakL2Density_mul_of_even (fun _ ↦ rfl) hint]
  simp only [mul_one, integral_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) zero_lt_one]
  norm_num

/-- Total measure `weakL2Measure Set.univ = 1`. -/
theorem weakL2Measure_univ : weakL2Measure Set.univ = 1 := by
  rw [weakL2Measure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal integrable_weakL2Density
      (ae_of_all _ weakL2Density_nonneg), integral_weakL2Density, ENNReal.ofReal_one]

/-- `weakL2Measure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureWeakL2Measure : IsProbabilityMeasure weakL2Measure :=
  isProbabilityMeasure_iff.mpr weakL2Measure_univ

/-- Characterization of integrability against `weakL2Measure` via `weakL2Density`-weighting. -/
theorem integrable_weakL2Measure_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → F} :
    Integrable g weakL2Measure ↔ Integrable (fun z ↦ weakL2Density z • g z) volume := by
  rw [weakL2Measure_def]
  exact TauCeti.Probability.integrable_withDensity_ofReal_iff
    measurable_weakL2Density.aemeasurable (ae_of_all _ weakL2Density_nonneg)

/-- Reduction of integrals against `weakL2Measure` to Lebesgue integrals weighted by
`weakL2Density`. -/
theorem integral_weakL2Measure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ℝ → F) :
    ∫ z, g z ∂weakL2Measure = ∫ z, weakL2Density z • g z ∂volume := by
  rw [weakL2Measure_def]
  exact TauCeti.Probability.integral_withDensity_ofReal
    measurable_weakL2Density.aemeasurable (ae_of_all _ weakL2Density_nonneg) g

/-- The absolute value `z ↦ |z|` is integrable under `weakL2Measure`. -/
theorem integrable_abs_weakL2Measure : Integrable (fun z : ℝ ↦ |z|) weakL2Measure := by
  rw [integrable_weakL2Measure_iff]
  simp_rw [smul_eq_mul]
  rw [integrable_weakL2Density_mul_of_even abs_neg]
  have heq : EqOn (fun z : ℝ ↦ z ^ (-3 : ℝ) * |z|) (fun z : ℝ ↦ z ^ (-2 : ℝ)) (Ioi (1 : ℝ)) := by
    intro z hz
    have hzpos : 0 < z := zero_lt_one.trans hz
    dsimp only
    rw [abs_of_pos hzpos]
    calc z ^ (-3 : ℝ) * z = z ^ (-3 : ℝ) * z ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = z ^ ((-3 : ℝ) + 1) := (Real.rpow_add hzpos (-3) 1).symm
      _ = z ^ (-2 : ℝ) := by norm_num
  exact (integrableOn_congr_fun heq measurableSet_Ioi).mpr
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one)

/-- First absolute moment `∫ z, |z| ∂weakL2Measure = 2`. -/
theorem integral_abs_weakL2Measure : ∫ z : ℝ, |z| ∂weakL2Measure = 2 := by
  rw [integral_weakL2Measure]
  simp_rw [smul_eq_mul]
  have heq : EqOn (fun z : ℝ ↦ z ^ (-3 : ℝ) * |z|) (fun z : ℝ ↦ z ^ (-2 : ℝ)) (Ioi (1 : ℝ)) := by
    intro z hz
    have hzpos : 0 < z := zero_lt_one.trans hz
    dsimp only
    rw [abs_of_pos hzpos]
    calc z ^ (-3 : ℝ) * z = z ^ (-3 : ℝ) * z ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = z ^ ((-3 : ℝ) + 1) := (Real.rpow_add hzpos (-3) 1).symm
      _ = z ^ (-2 : ℝ) := by norm_num
  have hint : IntegrableOn (fun z : ℝ ↦ z ^ (-3 : ℝ) * |z|) (Ioi (1 : ℝ)) volume :=
    (integrableOn_congr_fun heq measurableSet_Ioi).mpr
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one)
  rw [integral_weakL2Density_mul_of_even abs_neg hint,
    setIntegral_congr_fun measurableSet_Ioi heq,
    integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one]
  norm_num

/-- The coordinate function `z ↦ z` is integrable under `weakL2Measure`. -/
theorem integrable_id_weakL2Measure : Integrable (fun z : ℝ ↦ z) weakL2Measure := by
  refine integrable_abs_weakL2Measure.mono' continuous_id.aestronglyMeasurable ?_
  filter_upwards with z
  simp [Real.norm_eq_abs]

/-- Symmetry yields zero mean `∫ z, z ∂weakL2Measure = 0`. -/
theorem integral_id_weakL2Measure : ∫ z : ℝ, z ∂weakL2Measure = 0 := by
  rw [integral_weakL2Measure]
  simp_rw [smul_eq_mul]
  have hneg := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    (MeasurableEquiv.neg ℝ).measurableEmbedding (fun z : ℝ ↦ weakL2Density z * z)
  have hsym : (fun z : ℝ ↦ weakL2Density (-z) * -z) = fun z ↦ -(weakL2Density z * z) :=
    funext fun z ↦ by rw [weakL2Density_neg, mul_neg]
  change ∫ z : ℝ, weakL2Density (-z) * -z ∂volume = ∫ z : ℝ, weakL2Density z * z ∂volume at hneg
  rw [hsym, integral_neg] at hneg
  linarith

/-- Exact tail probability `weakL2Measure.real {z | t < |z|} = t ^ (-2)` for every `1 ≤ t`. -/
theorem weakL2Measure_real_abs_gt_eq {t : ℝ} (ht : 1 ≤ t) :
    weakL2Measure.real {z : ℝ | t < |z|} = t ^ (-2 : ℝ) := by
  let S : Set ℝ := {z : ℝ | t < |z|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const continuous_abs.measurable
  let φ : ℝ → ℝ := S.indicator (fun _ ↦ 1)
  have hφ_even : ∀ z, φ (-z) = φ z := fun z ↦ by
    simp only [φ, Set.indicator_apply, Set.mem_ofPred_eq, S, abs_neg]
  have heq : EqOn (fun z : ℝ ↦ z ^ (-3 : ℝ) * φ z)
      ((Ioi t).indicator (fun z : ℝ ↦ z ^ (-3 : ℝ))) (Ioi (1 : ℝ)) := by
    intro z hz
    have hzpos : 0 < z := zero_lt_one.trans hz
    simp only [φ, Set.indicator_apply, Set.mem_ofPred_eq, S, Set.mem_Ioi, abs_of_pos hzpos]
    split_ifs <;> ring
  have htpos : 0 < t := zero_lt_one.trans_le ht
  have hint_t : IntegrableOn (fun z : ℝ ↦ z ^ (-3 : ℝ)) (Ioi t) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) htpos
  have hint : IntegrableOn (fun z : ℝ ↦ z ^ (-3 : ℝ) * φ z) (Ioi (1 : ℝ)) volume := by
    refine (integrableOn_congr_fun heq measurableSet_Ioi).mpr ?_
    exact (integrable_indicator_iff measurableSet_Ioi).mpr
      (hint_t.mono_measure Measure.restrict_le_self)
  have hmass : weakL2Measure.real S = ∫ z, weakL2Density z * φ z ∂volume := by
    have hm : weakL2Measure.real S = ∫ z in S, weakL2Density z ∂volume := by
      rw [measureReal_def, weakL2Measure_def, withDensity_apply _ hS,
        ← ofReal_integral_eq_lintegral_ofReal
          (integrable_weakL2Density.integrableOn : IntegrableOn weakL2Density S volume)
          (ae_of_all (volume.restrict S) weakL2Density_nonneg),
        ENNReal.toReal_ofReal
          (integral_nonneg_of_ae (ae_of_all (volume.restrict S) weakL2Density_nonneg))]
    rw [hm, ← integral_indicator hS]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp only [φ, Set.indicator_apply]
    split_ifs <;> simp
  rw [hmass, integral_weakL2Density_mul_of_even hφ_even hint,
    setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ioi,
    Set.Ioi_inter_Ioi, max_eq_right ht,
    integral_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) htpos]
  have hpow : t ^ ((-3 : ℝ) + 1) = t ^ (-2 : ℝ) := by norm_num
  rw [hpow]
  ring

/-- Universal weak-$L_2$ tail bound `weakL2Measure.real {z | t < |z|} ≤ t ^ (-2)` for all
`0 < t`. -/
theorem weakL2Measure_real_abs_gt_le {t : ℝ} (ht : 0 < t) :
    weakL2Measure.real {z : ℝ | t < |z|} ≤ t ^ (-2 : ℝ) := by
  rcases le_or_gt 1 t with ht1 | ht1
  · exact (weakL2Measure_real_abs_gt_eq ht1).le
  · have hle1 : weakL2Measure.real {z : ℝ | t < |z|} ≤ 1 := by
      calc weakL2Measure.real {z : ℝ | t < |z|}
          ≤ weakL2Measure.real Set.univ := measureReal_mono (Set.subset_univ _)
        _ = 1 := probReal_univ
    have h1le : (1 : ℝ) ≤ t ^ (-2 : ℝ) := by
      rw [Real.rpow_neg ht.le]
      have hsq_le : t ^ (2 : ℝ) ≤ 1 := Real.rpow_le_one ht.le ht1.le (by norm_num)
      exact one_le_inv_iff₀.mpr ⟨Real.rpow_pos_of_pos ht 2, hsq_le⟩
    exact hle1.trans h1le

/-- The second moment of `weakL2Measure` is not integrable (`¬ Integrable (z ↦ z ^ 2)`). -/
theorem not_integrable_sq_weakL2Measure : ¬ Integrable (fun z : ℝ ↦ z ^ 2) weakL2Measure := by
  intro hint
  rw [integrable_weakL2Measure_iff] at hint
  simp_rw [smul_eq_mul] at hint
  have hint_Ioi : IntegrableOn (fun z : ℝ ↦ z ^ (-1 : ℝ)) (Ioi (1 : ℝ)) volume := by
    have heq : EqOn (fun z : ℝ ↦ weakL2Density z * z ^ 2) (fun z : ℝ ↦ z ^ (-1 : ℝ))
        (Ioi (1 : ℝ)) := by
      intro z hz
      have hzpos : 0 < z := zero_lt_one.trans hz
      have h1 := weakL2Density_mul_eqOn_Ioi_one (fun w ↦ w ^ 2) hz
      dsimp only at h1 ⊢
      rw [h1]
      calc z ^ (-3 : ℝ) * z ^ 2 = z ^ (-3 : ℝ) * z ^ (2 : ℝ) := by norm_cast
        _ = z ^ ((-3 : ℝ) + 2) := (Real.rpow_add hzpos (-3) 2).symm
        _ = z ^ (-1 : ℝ) := by norm_num
    exact (integrableOn_congr_fun heq measurableSet_Ioi).mp hint.integrableOn
  exact not_integrableOn_Ioi_rpow_of_neg_one_le (a := (1 : ℝ)) (s := (-1 : ℝ)) le_rfl hint_Ioi

/-- Infinite extended second moment `∫⁻ z, ENNReal.ofReal (z ^ 2) ∂weakL2Measure = ⊤`. -/
theorem lintegral_ofReal_sq_weakL2Measure :
    ∫⁻ z : ℝ, ENNReal.ofReal (z ^ 2) ∂weakL2Measure = ⊤ := by
  by_contra hne
  have hlt : ∫⁻ z : ℝ, ‖z ^ 2‖ₑ ∂weakL2Measure < ⊤ := by
    have heq : (fun z : ℝ ↦ ‖z ^ 2‖ₑ) = fun z : ℝ ↦ ENNReal.ofReal (z ^ 2) :=
      funext fun z ↦ Real.eNorm_of_nonneg (sq_nonneg z)
    rw [heq]
    exact lt_top_iff_ne_top.mpr hne
  have hint : Integrable (fun z : ℝ ↦ z ^ 2) weakL2Measure :=
    ⟨(continuous_pow 2).aestronglyMeasurable, hlt⟩
  exact not_integrable_sq_weakL2Measure hint

/-! ### 2. Weak-`L₂` Noise with Infinite Variance (`prop:p2-infinite-variance`) -/

section PerturbedSmooth

private lemma hasGradientAt_add_mul_coord_zero {d : ℕ} [NeZero d]
    {L : ℝ} {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hf₀ : Optimization.IsGradSmooth L f₀)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun y ↦ f₀ y + c * y.ofLp 0)
      (gradient f₀ x + c • EuclideanSpace.single (0 : Fin d) (1 : ℝ)) x := by
  let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (0 : Fin d) (1 : ℝ)
  have hf₀_fderiv : HasFDerivAt f₀ (toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient f₀ x)) x :=
    (hf₀.differentiable x).hasGradientAt.hasFDerivAt
  have hlin_fderiv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ c * y.ofLp 0)
      (toDual ℝ (EuclideanSpace ℝ (Fin d)) (c • e₁)) x := by
    have hcoord : (fun y : EuclideanSpace ℝ (Fin d) ↦ c * y.ofLp 0) =
        fun y ↦ toDual ℝ (EuclideanSpace ℝ (Fin d)) (c • e₁) y := by
      ext y
      simp [e₁, EuclideanSpace.inner_single_left]
    rw [hcoord]
    exact (toDual ℝ (EuclideanSpace ℝ (Fin d)) (c • e₁)).hasFDerivAt
  have hsum := hf₀_fderiv.add hlin_fderiv
  rw [← map_add] at hsum
  exact hasGradientAt_iff_hasFDerivAt.mpr hsum

private lemma isGradSmooth_add_mul_coord_zero {d : ℕ} [NeZero d]
    {L : ℝ} {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hf₀ : Optimization.IsGradSmooth L f₀)
    (c : ℝ) :
    Optimization.IsGradSmooth L (fun y ↦ f₀ y + c * y.ofLp 0) := by
  refine Optimization.isGradSmooth_iff.mpr ⟨hf₀.nonneg, fun y ↦ ?_, fun x y ↦ ?_⟩
  · exact (hasGradientAt_add_mul_coord_zero hf₀ c y).differentiableAt
  · rw [(hasGradientAt_add_mul_coord_zero hf₀ c x).gradient,
      (hasGradientAt_add_mul_coord_zero hf₀ c y).gradient, add_sub_add_right_eq_sub]
    exact hf₀.norm_gradient_sub_le x y

end PerturbedSmooth

/-- **Weak-$L_2$ noise can have infinite variance**: adding a linear first-coordinate perturbation
`Z ξ * x.ofLp 0` (where `Z` has law `weakL2Measure`) to any `L`-smooth function `f₀` preserves
sample-wise and population `L`-smoothness, satisfies `popObj ℙ F x = f₀ x`, gives sample gradient
noise `Z ξ • e₁`, satisfies `HasWeakLpGradNoise ℙ F 2 1` (with exact tail `t ^ (-2)` for
`1 ≤ t`), and has infinite gradient-noise variance at every point `x`. -/
theorem prop_p2_infinite_variance {d : ℕ} [NeZero d] {L : ℝ}
    {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hf₀ : Optimization.IsGradSmooth L f₀)
    {Ξ : Type*} [MeasurableSpace Ξ] {ℙ : Measure Ξ} [IsProbabilityMeasure ℙ] {Z : Ξ → ℝ}
    (hZ_meas : Measurable Z) (hZ_law : ℙ.map Z = weakL2Measure) :
    let F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ := fun x ξ ↦ f₀ x + Z ξ * x.ofLp 0
    IsSampleSmooth ℙ L F ∧
      (∀ ξ, Optimization.IsGradSmooth L (fun x ↦ F x ξ)) ∧
      (∀ x, popObj ℙ F x = f₀ x) ∧
      (∀ x ξ, gradient (fun y ↦ F y ξ) x - gradient (popObj ℙ F) x =
        Z ξ • EuclideanSpace.single (0 : Fin d) (1 : ℝ)) ∧
      HasWeakLpGradNoise ℙ F 2 1 ∧
      (∀ x {t : ℝ}, 1 ≤ t →
        ℙ.real {ξ | t < ‖gradient (fun y ↦ F y ξ) x - gradient (popObj ℙ F) x‖} =
          t ^ (-2 : ℝ)) ∧
      (∀ x, ¬ Integrable (fun ξ ↦
        ‖gradient (fun y ↦ F y ξ) x - gradient (popObj ℙ F) x‖ ^ 2) ℙ) ∧
      (∀ x, ∫⁻ ξ, ENNReal.ofReal
        (‖gradient (fun y ↦ F y ξ) x - gradient (popObj ℙ F) x‖ ^ 2) ∂ℙ = ⊤) := by
  dsimp only
  let F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ := fun x ξ ↦ f₀ x + Z ξ * x.ofLp 0
  let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (0 : Fin d) (1 : ℝ)
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have hZ_int : Integrable Z ℙ := by
    refine (integrable_map_measure (g := (id : ℝ → ℝ))
      continuous_id.aestronglyMeasurable hZ_meas.aemeasurable).mp ?_
    rw [hZ_law]
    exact integrable_id_weakL2Measure
  have hZ_abs_int : Integrable (fun ξ ↦ |Z ξ|) ℙ := hZ_int.abs
  have hZ_mean : ∫ ξ, Z ξ ∂ℙ = 0 := by
    have hmap := integral_map (μ := ℙ) hZ_meas.aemeasurable
      (continuous_id : Continuous (id : ℝ → ℝ)).aestronglyMeasurable
    rw [hZ_law] at hmap
    change ∫ z : ℝ, z ∂weakL2Measure = ∫ ξ, Z ξ ∂ℙ at hmap
    rw [← hmap, integral_id_weakL2Measure]
  have hsmooth_pt : ∀ ξ, Optimization.IsGradSmooth L (fun x ↦ F x ξ) := fun ξ ↦
    isGradSmooth_add_mul_coord_zero hf₀ (Z ξ)
  have hgrad_pt : ∀ x ξ, gradient (fun y ↦ F y ξ) x = gradient f₀ x + Z ξ • e₁ := fun x ξ ↦
    (hasGradientAt_add_mul_coord_zero hf₀ (Z ξ) x).gradient
  have hsample : IsSampleSmooth ℙ L F := by
    rw [isSampleSmooth_iff]
    refine ⟨fun ξ ↦ (hsmooth_pt ξ).differentiable, fun x ↦ ?_, ⟨0, ?_, ?_⟩,
      Eventually.of_forall hsmooth_pt⟩
    · exact measurable_const.add (hZ_meas.mul measurable_const)
    · simp [F]
    · have hmeas_norm : AEStronglyMeasurable
          (fun ξ ↦ ‖gradient (fun x ↦ F x ξ) 0‖) ℙ := by
        simp_rw [hgrad_pt]
        exact ((continuous_const.add
          (continuous_id.smul continuous_const)).norm.measurable.comp
            hZ_meas).aestronglyMeasurable
      refine ((integrable_const ‖gradient f₀ 0‖).add hZ_abs_int).mono' hmeas_norm ?_
      filter_upwards with ξ
      rw [Real.norm_of_nonneg (norm_nonneg _), hgrad_pt]
      calc ‖gradient f₀ 0 + Z ξ • e₁‖
          ≤ ‖gradient f₀ 0‖ + ‖Z ξ • e₁‖ := norm_add_le _ _
        _ = ‖gradient f₀ 0‖ + |Z ξ| := by rw [norm_smul, Real.norm_eq_abs, he₁_norm, mul_one]
  have hpop : ∀ x, popObj ℙ F x = f₀ x := fun x ↦ by
    rw [popObj_def]
    have hconst : Integrable (fun _ : Ξ ↦ f₀ x) ℙ := integrable_const _
    have hmul : Integrable (fun ξ : Ξ ↦ Z ξ * x.ofLp 0) ℙ := hZ_int.mul_const (x.ofLp 0)
    rw [integral_add hconst hmul, integral_const, probReal_univ, one_smul, integral_mul_const,
      hZ_mean, zero_mul, add_zero]
  have hpop_eq : popObj ℙ F = f₀ := funext hpop
  have hnoise : ∀ x ξ, gradient (fun y ↦ F y ξ) x - gradient (popObj ℙ F) x = Z ξ • e₁ :=
    fun x ξ ↦ by
      rw [hpop_eq, hgrad_pt x ξ, add_sub_cancel_left]
  have hnoise_norm : ∀ x ξ,
      ‖gradient (fun y ↦ F y ξ) x - gradient (popObj ℙ F) x‖ = |Z ξ| := fun x ξ ↦ by
    rw [hnoise x ξ, norm_smul, Real.norm_eq_abs, he₁_norm, mul_one]
  have htail_eq_map : ∀ (x : EuclideanSpace ℝ (Fin d)) (t : ℝ),
      ℙ.real {ξ | t < ‖gradient (fun y ↦ F y ξ) x - gradient (popObj ℙ F) x‖} =
        weakL2Measure.real {z : ℝ | t < |z|} := fun x t ↦ by
    have hset : {ξ | t < ‖gradient (fun y ↦ F y ξ) x - gradient (popObj ℙ F) x‖} =
        Z ⁻¹' {z : ℝ | t < |z|} := by
      ext ξ
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, hnoise_norm x ξ]
    have hm : MeasurableSet {z : ℝ | t < |z|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    rw [hset, measureReal_def, measureReal_def, ← hZ_law, Measure.map_apply hZ_meas hm]
  have hweak : HasWeakLpGradNoise ℙ F 2 1 := by
    refine hasWeakLpGradNoise_iff.mpr ⟨by norm_num, le_rfl, zero_lt_one, fun x {t} ht ↦ ?_⟩
    rw [htail_eq_map x t, one_div, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le]
    exact weakL2Measure_real_abs_gt_le ht
  have htail_exact : ∀ (x : EuclideanSpace ℝ (Fin d)) {t : ℝ}, 1 ≤ t →
      ℙ.real {ξ | t < ‖gradient (fun y ↦ F y ξ) x - gradient (popObj ℙ F) x‖} =
        t ^ (-2 : ℝ) := fun x {t} ht ↦ by
    rw [htail_eq_map x t, weakL2Measure_real_abs_gt_eq ht]
  have hnot_int : ∀ x, ¬ Integrable (fun ξ ↦
      ‖gradient (fun y ↦ F y ξ) x - gradient (popObj ℙ F) x‖ ^ 2) ℙ := fun x hint ↦ by
    have heq : (fun ξ ↦ ‖gradient (fun y ↦ F y ξ) x - gradient (popObj ℙ F) x‖ ^ 2) =
        fun ξ ↦ Z ξ ^ 2 := funext fun ξ ↦ by rw [hnoise_norm x ξ, sq_abs]
    rw [heq] at hint
    have hmap : Integrable (fun z : ℝ ↦ z ^ 2) (ℙ.map Z) :=
      (integrable_map_measure (continuous_pow 2).aestronglyMeasurable hZ_meas.aemeasurable).mpr
        hint
    rw [hZ_law] at hmap
    exact not_integrable_sq_weakL2Measure hmap
  have hlint : ∀ x, ∫⁻ ξ, ENNReal.ofReal
      (‖gradient (fun y ↦ F y ξ) x - gradient (popObj ℙ F) x‖ ^ 2) ∂ℙ = ⊤ := fun x ↦ by
    have heq : (fun ξ ↦ ENNReal.ofReal
        (‖gradient (fun y ↦ F y ξ) x - gradient (popObj ℙ F) x‖ ^ 2)) =
        fun ξ ↦ ENNReal.ofReal (Z ξ ^ 2) := funext fun ξ ↦ by rw [hnoise_norm x ξ, sq_abs]
    rw [heq]
    have hmap := lintegral_map (f := fun z : ℝ ↦ ENNReal.ofReal (z ^ 2))
      ((continuous_pow 2).measurable.ennreal_ofReal) hZ_meas (μ := ℙ)
    rw [hZ_law, lintegral_ofReal_sq_weakL2Measure] at hmap
    exact hmap.symm
  exact ⟨hsample, hsmooth_pt, hpop, hnoise, hweak, htail_exact, hnot_int, hlint⟩

/-! ### 3. Concrete Non-Vacuity Witness -/

/-- Concrete `1`-dimensional instantiation of `prop_p2_infinite_variance` on
`f₀(x) = ‖x‖ ^ 2 / 2` (`1`-smooth, bounded below) and `weakL2Measure` (`Z = id`), confirming
joint non-vacuity of all standing assumptions (`IsSampleSmooth`, `BddBelow`,
`HasWeakLpGradNoise ℙ F 2 1`) together with infinite gradient-noise variance. -/
theorem weakL2Counterexample_witness :
    let f₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
    let F : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun x z ↦ f₀ x + z * x.ofLp 0
    Optimization.IsGradSmooth 1 f₀ ∧
      BddBelow (Set.range f₀) ∧
      IsSampleSmooth weakL2Measure 1 F ∧
      (∀ z, Optimization.IsGradSmooth 1 (fun x ↦ F x z)) ∧
      (∀ x, popObj weakL2Measure F x = f₀ x) ∧
      (∀ x z, gradient (fun y ↦ F y z) x - gradient (popObj weakL2Measure F) x =
        z • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) ∧
      HasWeakLpGradNoise weakL2Measure F 2 1 ∧
      (∀ x {t : ℝ}, 1 ≤ t →
        weakL2Measure.real
          {z | t < ‖gradient (fun y ↦ F y z) x - gradient (popObj weakL2Measure F) x‖} =
          t ^ (-2 : ℝ)) ∧
      (∀ x, ¬ Integrable (fun z ↦
        ‖gradient (fun y ↦ F y z) x - gradient (popObj weakL2Measure F) x‖ ^ 2) weakL2Measure) ∧
      (∀ x, ∫⁻ z, ENNReal.ofReal
        (‖gradient (fun y ↦ F y z) x - gradient (popObj weakL2Measure F) x‖ ^ 2)
          ∂weakL2Measure = ⊤) := by
  dsimp only
  let f₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  have hf₀_grad : ∀ x : EuclideanSpace ℝ (Fin 1), HasGradientAt f₀ x x := fun x ↦ by
    have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ 2)
        (toDual ℝ (EuclideanSpace ℝ (Fin 1)) ((2 : ℝ) • x)) x :=
      (hasFDerivAt_id x).norm_sq.congr_fderiv (by ext v; simp)
    have hhalf : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)
        ((1 / 2 : ℝ) • toDual ℝ (EuclideanSpace ℝ (Fin 1)) ((2 : ℝ) • x)) x :=
      hsq.const_mul (1 / 2 : ℝ)
    rw [← map_smul, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at hhalf
    refine (hasGradientAt_iff_hasFDerivAt.mpr hhalf).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ ?_)
    dsimp only [f₀]
    ring
  have hf₀_smooth : Optimization.IsGradSmooth 1 f₀ := by
    refine Optimization.isGradSmooth_iff.mpr
      ⟨zero_le_one, fun x ↦ (hf₀_grad x).differentiableAt, fun x y ↦ ?_⟩
    rw [(hf₀_grad x).gradient, (hf₀_grad y).gradient, one_mul]
  have hf₀_bdd : BddBelow (Set.range f₀) := ⟨0, by rintro _ ⟨x, rfl⟩; positivity⟩
  have hprop := prop_p2_infinite_variance (d := 1) (L := 1) hf₀_smooth
    (ℙ := weakL2Measure) (Z := id) measurable_id Measure.map_id
  exact ⟨hf₀_smooth, hf₀_bdd, hprop⟩

end Papers.arxiv_2605_17394
