module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandros Kouridakis, Anay Mehrotra, Alkis
   Kalavasis, Constantine Caramanis, "Linear Regression with Unknown Truncation Beyond Gaussian
   Features", arXiv:2602.12534 (v1), https://arxiv.org/abs/2602.12534. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12534.MainTheorem
public import Mathlib.Probability.Distributions.Gaussian.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Intended-Domain Non-Vacuity Witness (`thm:main`)

Concrete, non-degenerate witness proving that all hypotheses of `main_parameter_estimation`
(`thm:main`) hold simultaneously on a non-Gaussian base distribution in dimension $d = 2$ with
non-zero parameter vector $w^\star = 2 e_0$ and multi-interval survival set
$S^\star = [-3, -1] \cup [1, 3]$ ($k = 2$).

## Main declarations

- `Papers.«arxiv-2602.12534».nonGaussianWitnessMeasure`
- `Papers.«arxiv-2602.12534».nonGaussianWitnessWStar`
- `Papers.«arxiv-2602.12534».nonGaussianWitnessSStar`
- `Papers.«arxiv-2602.12534».not_isGaussian_nonGaussianWitnessMeasure`
- `Papers.«arxiv-2602.12534».nonGaussian_twoInterval_joint_witness`

## Source correspondence

- Joint non-vacuity check for `thm:main` (`main.tex` L366--385).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real Filter TauCeti.Probability
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2602_12534

private abbrev Euc2 := EuclideanSpace ℝ (Fin 2)

section NonVacuityWitness

private def e0 : Euc2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

private def e1 : Euc2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

/-- Uniform $4$-point non-Gaussian base covariate measure supported on $\{\pm e_0, \pm e_1\}$ in
$\mathbb{R}^2$. -/
def nonGaussianWitnessMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (1 / 4 : ℝ≥0∞) • (Measure.dirac e0 + Measure.dirac (-e0) + Measure.dirac e1 + Measure.dirac (-e1))

private lemma nonGaussianWitnessMeasure_def :
    nonGaussianWitnessMeasure =
      (1 / 4 : ℝ≥0∞) •
        (Measure.dirac e0 + Measure.dirac (-e0) + Measure.dirac e1 + Measure.dirac (-e1)) := by
  rfl

/-- Non-zero true parameter vector $w^\star = 2 e_0 \in \mathbb{R}^2$. -/
def nonGaussianWitnessWStar : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • e0

private lemma nonGaussianWitnessWStar_def : nonGaussianWitnessWStar = (2 : ℝ) • e0 := by rfl

/-- Two-interval survival set $S^\star = [-3, -1] \cup [1, 3] \subseteq \mathbb{R}$. -/
def nonGaussianWitnessSStar : Set ℝ := Set.Icc (-3 : ℝ) (-1) ∪ Set.Icc 1 3

theorem nonGaussianWitnessSStar_def :
    nonGaussianWitnessSStar = Set.Icc (-3 : ℝ) (-1) ∪ Set.Icc 1 3 := by rfl

theorem measurableSet_nonGaussianWitnessSStar : MeasurableSet nonGaussianWitnessSStar :=
  measurableSet_Icc.union measurableSet_Icc

theorem isUnionOfIntervals_nonGaussianWitnessSStar :
    IsUnionOfIntervals 2 nonGaussianWitnessSStar := by
  refine ⟨![Set.Icc (-3 : ℝ) (-1), Set.Icc 1 3], fun i ↦ ?_, ?_⟩
  · fin_cases i <;> exact Set.ordConnected_Icc
  · ext z
    simp only [nonGaussianWitnessSStar_def, Set.mem_iUnion, Fin.exists_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Set.mem_union]

private lemma norm_e0 : ‖e0‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).norm_eq_one 0

private lemma norm_e1 : ‖e1‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).norm_eq_one 1

theorem nonGaussianWitnessWStar_ne_zero : nonGaussianWitnessWStar ≠ 0 := by
  intro h
  have hn : ‖nonGaussianWitnessWStar‖ = 2 := by
    rw [nonGaussianWitnessWStar_def, norm_smul, norm_e0, mul_one, Real.norm_of_nonneg zero_le_two]
  rw [h, norm_zero] at hn
  norm_num at hn

theorem norm_nonGaussianWitnessWStar_le : ‖nonGaussianWitnessWStar‖ ≤ 2 := by
  rw [nonGaussianWitnessWStar_def, norm_smul, norm_e0, mul_one, Real.norm_of_nonneg zero_le_two]

instance isProbabilityMeasure_nonGaussianWitnessMeasure :
    IsProbabilityMeasure nonGaussianWitnessMeasure := ⟨by
  rw [nonGaussianWitnessMeasure_def, smul_apply, add_apply, add_apply,
    add_apply, measure_univ, measure_univ, measure_univ, measure_univ, smul_eq_mul]
  rw [show (1 : ℝ≥0∞) + 1 + 1 + 1 = 4 by norm_num, one_div]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

private lemma lintegral_nonGaussianWitnessMeasure (f : Euc2 → ℝ≥0∞) :
    ∫⁻ x, f x ∂nonGaussianWitnessMeasure =
      (1 / 4 : ℝ≥0∞) * (f e0 + f (-e0) + f e1 + f (-e1)) := by
  rw [nonGaussianWitnessMeasure_def, lintegral_smul_measure, lintegral_add_measure,
    lintegral_add_measure, lintegral_add_measure, lintegral_dirac, lintegral_dirac,
    lintegral_dirac, lintegral_dirac, smul_eq_mul]

private lemma integrable_nonGaussianWitnessMeasure {E : Type*} [NormedAddCommGroup E]
    (f : Euc2 → E) : Integrable f nonGaussianWitnessMeasure := by
  have h12 : Integrable f (Measure.dirac e0 + Measure.dirac (-e0)) :=
    (integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))
  have h123 : Integrable f (Measure.dirac e0 + Measure.dirac (-e0) + Measure.dirac e1) :=
    h12.add_measure (integrable_dirac (by simp))
  have hsum : Integrable f
      (Measure.dirac e0 + Measure.dirac (-e0) + Measure.dirac e1 + Measure.dirac (-e1)) :=
    h123.add_measure (integrable_dirac (by simp))
  rw [nonGaussianWitnessMeasure_def]
  exact hsum.smul_measure (by norm_num)

private lemma integral_nonGaussianWitnessMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : Euc2 → E) :
    ∫ x, f x ∂nonGaussianWitnessMeasure =
      (1 / 4 : ℝ) • (f e0 + f (-e0) + f e1 + f (-e1)) := by
  have i1 : Integrable f (Measure.dirac e0) := integrable_dirac (by simp)
  have i2 : Integrable f (Measure.dirac (-e0)) := integrable_dirac (by simp)
  have i3 : Integrable f (Measure.dirac e1) := integrable_dirac (by simp)
  have i4 : Integrable f (Measure.dirac (-e1)) := integrable_dirac (by simp)
  rw [nonGaussianWitnessMeasure_def, integral_smul_measure,
    integral_add_measure ((i1.add_measure i2).add_measure i3) i4,
    integral_add_measure (i1.add_measure i2) i3, integral_add_measure i1 i2,
    integral_dirac, integral_dirac, integral_dirac, integral_dirac]
  norm_num

theorem integral_id_nonGaussianWitnessMeasure :
    ∫ x, x ∂nonGaussianWitnessMeasure = 0 := by
  rw [integral_nonGaussianWitnessMeasure]
  simp only [add_neg_cancel, zero_add, smul_zero]

/-- `nonGaussianWitnessMeasure` is not Gaussian (`¬ IsGaussian`). -/
theorem not_isGaussian_nonGaussianWitnessMeasure : ¬ IsGaussian nonGaussianWitnessMeasure := by
  intro hG
  let L : StrongDual ℝ Euc2 := innerSL ℝ e0
  have hL : nonGaussianWitnessMeasure.map L =
      gaussianReal (nonGaussianWitnessMeasure[L]) (Var[L; nonGaussianWitnessMeasure]).toNNReal :=
    hG.map_eq_gaussianReal L
  have hL_e0 : L e0 = 1 := by simp [L, e0]
  have hL_ne0 : L (-e0) = -1 := by simp [L, inner_neg_right, e0]
  have hm_one : (1 / 4 : ℝ≥0∞) ≤ (nonGaussianWitnessMeasure.map L) {1} := by
    rw [Measure.map_apply L.continuous.measurable (measurableSet_singleton 1),
      nonGaussianWitnessMeasure_def, smul_apply, add_apply, add_apply, add_apply,
      Measure.dirac_apply' _ (L.continuous.measurable (measurableSet_singleton 1))]
    have hmem : e0 ∈ L ⁻¹' ({1} : Set ℝ) := by simp [hL_e0]
    rw [Set.indicator_of_mem hmem, Pi.one_apply, smul_eq_mul]
    calc (1 / 4 : ℝ≥0∞) = (1 / 4 : ℝ≥0∞) * (1 + 0 + 0 + 0) := by ring
      _ ≤ _ := by gcongr <;> exact bot_le
  have hm_neg : (1 / 4 : ℝ≥0∞) ≤ (nonGaussianWitnessMeasure.map L) {-1} := by
    rw [Measure.map_apply L.continuous.measurable (measurableSet_singleton (-1)),
      nonGaussianWitnessMeasure_def, smul_apply, add_apply, add_apply, add_apply]
    have h2 : (1 : ℝ≥0∞) ≤ (Measure.dirac (-e0)) (L ⁻¹' {-1}) := by
      rw [Measure.dirac_apply' _ (L.continuous.measurable (measurableSet_singleton (-1))),
        Set.indicator_of_mem (by simp [hL_ne0]), Pi.one_apply]
    rw [smul_eq_mul]
    calc (1 / 4 : ℝ≥0∞) = (1 / 4 : ℝ≥0∞) * (0 + 1 + 0 + 0) := by ring
      _ ≤ _ := by gcongr <;> exact bot_le
  rw [hL] at hm_one hm_neg
  set m := nonGaussianWitnessMeasure[L]
  set v := (Var[L; nonGaussianWitnessMeasure]).toNNReal
  rcases eq_or_ne v 0 with hv0 | hv0
  · rw [hv0, gaussianReal_zero_var] at hm_one hm_neg
    by_cases hm1 : m = 1
    · rw [Measure.dirac_apply' _ (measurableSet_singleton (-1)), Set.indicator_of_notMem (by
        intro h; rw [Set.mem_singleton_iff] at h; linarith)] at hm_neg
      simp at hm_neg
    · rw [Measure.dirac_apply' _ (measurableSet_singleton 1), Set.indicator_of_notMem (by
        intro h; exact hm1 (Set.mem_singleton_iff.mp h))] at hm_one
      simp at hm_one
  · rw [gaussianReal_of_var_ne_zero m hv0, withDensity_apply _ (measurableSet_singleton 1),
      Measure.restrict_eq_zero.mpr (by simp), lintegral_zero_measure] at hm_one
    norm_num at hm_one

theorem isSubGaussianFeature_nonGaussianWitnessMeasure :
    IsSubGaussianFeature nonGaussianWitnessMeasure 2 := by
  rw [isSubGaussianFeature_def]
  refine ⟨by norm_num, integrable_nonGaussianWitnessMeasure id, fun v hv ↦ ?_⟩
  rw [integral_id_nonGaussianWitnessMeasure]
  have hmeas : AEStronglyMeasurable (fun x : Euc2 ↦ ⟪x - 0, v⟫_ℝ) nonGaussianWitnessMeasure :=
    ((continuous_id.sub continuous_const).inner continuous_const).aestronglyMeasurable
  have hexp_quarter : Real.exp (1 / 4 : ℝ) ≤ 2 := by
    have h := Real.exp_bound_div_one_sub_of_interval (x := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
    linarith
  have hpt : ∀ x : Euc2, ‖x‖ = 1 →
      ENNReal.ofReal (Real.exp ((|⟪x - 0, v⟫_ℝ| / 2) ^ (2 : ℝ))) ≤ 2 := fun x hx ↦ by
    have habs : |⟪x - 0, v⟫_ℝ| ≤ 1 := by
      simpa [sub_zero, hx, hv] using abs_real_inner_le_norm x v
    have hsq : (|⟪x - 0, v⟫_ℝ| / 2) ^ (2 : ℝ) ≤ (1 / 4 : ℝ) := by
      rw [Real.rpow_two]
      have hdiv : |⟪x - 0, v⟫_ℝ| / 2 ≤ 1 / 2 := by linarith
      calc (|⟪x - 0, v⟫_ℝ| / 2) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hdiv 2
        _ = 1 / 4 := by norm_num
    exact (ENNReal.ofReal_le_ofReal ((Real.exp_le_exp.mpr hsq).trans hexp_quarter)).trans_eq
      (by norm_num)
  have hlint : ∫⁻ x, ENNReal.ofReal (Real.exp ((|⟪x - 0, v⟫_ℝ| / 2) ^ (2 : ℝ)))
      ∂nonGaussianWitnessMeasure ≤ 2 := by
    rw [lintegral_nonGaussianWitnessMeasure]
    have h0 := hpt e0 norm_e0; have h0n := hpt (-e0) (by simpa using norm_e0)
    have h1 := hpt e1 norm_e1; have h1n := hpt (-e1) (by simpa using norm_e1)
    calc (1 / 4 : ℝ≥0∞) * _ ≤ (1 / 4 : ℝ≥0∞) * (2 + 2 + 2 + 2) := by gcongr
      _ = (1 / 4 : ℝ≥0∞) * (4 * 2) := by norm_num
      _ = 2 := by rw [← mul_assoc, one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
        one_mul]
  exact psiOrliczNorm_le_of_lintegral_exp_le_two zero_lt_two (by norm_num) hmeas hlint

private lemma one_div_27_le_gaussianReal_zero_one_Icc_one_two :
    (1 / 27 : ℝ) ≤ (gaussianReal 0 1).real (Set.Icc 1 2) := by
  have hex2 : Real.exp 2 < 9 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith only [Real.exp_one_lt_d9, Real.exp_pos (1 : ℝ)]
  have hinv_exp : (1 / 9 : ℝ) ≤ Real.exp (-2) := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos _) hex2.le
  have hpi : Real.sqrt (2 * π) < 3 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith [Real.pi_lt_d2])
  have hinv_pi : (1 / 3 : ℝ) ≤ (Real.sqrt (2 * π))⁻¹ :=
    (le_inv_comm₀ (by positivity) (Real.sqrt_pos.mpr (by positivity))).mpr (by linarith)
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Icc 1 2),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun _ _ ↦
      gaussianPDFReal_nonneg 0 1 _),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
  have hint_g : IntervalIntegrable (gaussianPDFReal 0 1) volume 1 2 :=
    (integrable_gaussianPDFReal 0 1).intervalIntegrable
  have hint_c : IntervalIntegrable (fun _ : ℝ ↦ (1 / 27 : ℝ)) volume 1 2 :=
    intervalIntegrable_const
  have hmono : ∫ _ in (1 : ℝ)..2, (1 / 27 : ℝ) ≤ ∫ x in (1 : ℝ)..2, gaussianPDFReal 0 1 x := by
    refine intervalIntegral.integral_mono_on (by norm_num) hint_c hint_g fun x hx ↦ ?_
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    have hx2 : -(x ^ 2 / 2) ≥ -2 := by nlinarith [hx.1, hx.2]
    have hexp_ge : Real.exp (-2) ≤ Real.exp (-(x ^ 2 / 2)) := Real.exp_le_exp.mpr hx2
    rw [neg_div]
    calc (1 / 27 : ℝ) = (1 / 3) * (1 / 9) := by norm_num
      _ ≤ (Real.sqrt (2 * π))⁻¹ * Real.exp (-(x ^ 2 / 2)) :=
          mul_le_mul hinv_pi (hinv_exp.trans hexp_ge) (by norm_num) (by positivity)
  calc (1 / 27 : ℝ) = ∫ _ in (1 : ℝ)..2, (1 / 27 : ℝ) := by norm_num
    _ ≤ ∫ x in (1 : ℝ)..2, gaussianPDFReal 0 1 x := hmono

private lemma one_half_le_gaussianReal_zero_one_Icc :
    (1 / 2 : ℝ) ≤ (gaussianReal 0 1).real (Set.Icc (-1) 1) := by
  have hpi : Real.sqrt (2 * π) < 13 / 5 := by
    have h1 : 2 * π < (13 / 5 : ℝ) ^ 2 := by linarith [Real.pi_lt_d2]
    exact (Real.sqrt_lt' (by norm_num)).mpr h1
  have hinv : (5 / 13 : ℝ) ≤ (Real.sqrt (2 * π))⁻¹ :=
    (le_inv_comm₀ (by positivity) (Real.sqrt_pos.mpr (by positivity))).mpr (by linarith)
  have hmeas_eq : (gaussianReal 0 1).real (Set.Icc (-1) 1) =
      ∫ x in (-1 : ℝ)..1, gaussianPDFReal 0 1 x := by
    rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Icc (-1) 1),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun _ _ ↦
        gaussianPDFReal_nonneg 0 1 _),
      integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  rw [hmeas_eq]
  have hint_g : IntervalIntegrable (gaussianPDFReal 0 1) volume (-1) 1 :=
    (integrable_gaussianPDFReal 0 1).intervalIntegrable
  have hint_p : IntervalIntegrable (fun x : ℝ ↦ (5 / 13 : ℝ) * (1 - x ^ 2 / 2)) volume (-1) 1 :=
    Continuous.intervalIntegrable (by fun_prop) (-1) 1
  have hmono : ∫ x in (-1 : ℝ)..1, (5 / 13 : ℝ) * (1 - x ^ 2 / 2) ≤
      ∫ x in (-1 : ℝ)..1, gaussianPDFReal 0 1 x := by
    refine intervalIntegral.integral_mono_on (by norm_num) hint_p hint_g fun x hx ↦ ?_
    have hexp : 1 - x ^ 2 / 2 ≤ Real.exp (-(x ^ 2 / 2)) := by
      linarith [Real.add_one_le_exp (-(x ^ 2 / 2))]
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    rw [neg_div]
    exact (mul_le_mul_of_nonneg_left hexp (by norm_num)).trans
      (mul_le_mul_of_nonneg_right hinv (Real.exp_nonneg _))
  have hval : ∫ x in (-1 : ℝ)..1, (5 / 13 : ℝ) * (1 - x ^ 2 / 2) = 25 / 39 := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_div, integral_pow]
    norm_num
  linarith

private lemma half_le_gaussianReal_add_Icc (m a b : ℝ) (h : Set.Icc (m - 1) (m + 1) ⊆ Set.Icc a b) :
    (1 / 2 : ℝ) ≤ (gaussianReal m 1).real (Set.Icc a b) := by
  have hmap : gaussianReal m 1 = (gaussianReal 0 1).map (fun x : ℝ ↦ x + m) := by
    rw [gaussianReal_map_add_const, zero_add]
  have heq : (gaussianReal m 1).real (Set.Icc (m - 1) (m + 1)) =
      (gaussianReal 0 1).real (Set.Icc (-1) 1) := by
    have hpre : (fun x : ℝ ↦ x + m) ⁻¹' Set.Icc (m - 1) (m + 1) = Set.Icc (-1) 1 := by
      ext x; simp only [Set.mem_preimage, Set.mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;>
        exact ⟨by linarith, by linarith⟩
    rw [hmap, measureReal_def,
      Measure.map_apply (by fun_prop : Measurable (fun x : ℝ ↦ x + m)) measurableSet_Icc, hpre,
      ← measureReal_def]
  exact one_half_le_gaussianReal_zero_one_Icc.trans (heq ▸ measureReal_mono h (measure_ne_top _ _))

private lemma survivalProb_witness_pts :
    (1 / 2 : ℝ) ≤ survivalProb e0 nonGaussianWitnessWStar nonGaussianWitnessSStar ∧
      (1 / 2 : ℝ) ≤ survivalProb (-e0) nonGaussianWitnessWStar nonGaussianWitnessSStar ∧
      (1 / 27 : ℝ) ≤ survivalProb e1 nonGaussianWitnessWStar nonGaussianWitnessSStar ∧
      (1 / 27 : ℝ) ≤ survivalProb (-e1) nonGaussianWitnessWStar nonGaussianWitnessSStar := by
  have he0_in : ⟪nonGaussianWitnessWStar, e0⟫_ℝ = 2 := by
    rw [nonGaussianWitnessWStar_def, inner_smul_left]
    simp [e0]
  have hne0_in : ⟪nonGaussianWitnessWStar, -e0⟫_ℝ = -2 := by rw [inner_neg_right, he0_in]
  have he1_in : ⟪nonGaussianWitnessWStar, e1⟫_ℝ = 0 := by
    rw [nonGaussianWitnessWStar_def, inner_smul_left]
    simp [e0, e1, EuclideanSpace.inner_single_left]
  have hne1_in : ⟪nonGaussianWitnessWStar, -e1⟫_ℝ = 0 := by rw [inner_neg_right, he1_in, neg_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [survivalProb_def, he0_in]
    exact (half_le_gaussianReal_add_Icc 2 1 3 fun _ ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩).trans
      (measureReal_mono (Set.subset_union_right) (measure_ne_top _ _))
  · rw [survivalProb_def, hne0_in]
    exact (half_le_gaussianReal_add_Icc (-2) (-3) (-1) fun _ ⟨h1, h2⟩ ↦
      ⟨by linarith, by linarith⟩).trans
      (measureReal_mono Set.subset_union_left (measure_ne_top _ _))
  · rw [survivalProb_def, he1_in]
    exact one_div_27_le_gaussianReal_zero_one_Icc_one_two.trans
      (measureReal_mono ((Set.Icc_subset_Icc (by norm_num) (by norm_num)).trans
        Set.subset_union_right) (measure_ne_top _ _))
  · rw [survivalProb_def, hne1_in]
    exact one_div_27_le_gaussianReal_zero_one_Icc_one_two.trans
      (measureReal_mono ((Set.Icc_subset_Icc (by norm_num) (by norm_num)).trans
        Set.subset_union_right) (measure_ne_top _ _))

theorem hasSurvivalMass_nonGaussianWitness :
    HasSurvivalMass nonGaussianWitnessMeasure nonGaussianWitnessWStar nonGaussianWitnessSStar
      (1 / 4) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [expectedSurvivalProb_def, integral_nonGaussianWitnessMeasure, smul_eq_mul]
  obtain ⟨h1, h2, h3, h4⟩ := survivalProb_witness_pts
  linarith

theorem hasIdentifiableObsSecondMoment_nonGaussianWitness :
    HasIdentifiableObsSecondMoment nonGaussianWitnessMeasure nonGaussianWitnessWStar
      nonGaussianWitnessSStar (1 / 8) := by
  refine ⟨by norm_num, fun v ↦ ?_⟩
  rw [integral_obsFeatureMeasure_real _ _ measurableSet_nonGaussianWitnessSStar]
  have hZ_pos : 0 < expectedSurvivalProb nonGaussianWitnessMeasure nonGaussianWitnessWStar
      nonGaussianWitnessSStar := hasSurvivalMass_nonGaussianWitness.expectedSurvivalProb_pos
  have hZ_le1 : expectedSurvivalProb nonGaussianWitnessMeasure nonGaussianWitnessWStar
      nonGaussianWitnessSStar ≤ 1 :=
    expectedSurvivalProb_le_one _ _ measurableSet_nonGaussianWitnessSStar
  refine (le_div_iff₀ hZ_pos).mpr ?_
  have hrhs : (1 / 8 : ℝ) ^ 2 * ‖v‖ ^ 2 * expectedSurvivalProb nonGaussianWitnessMeasure
      nonGaussianWitnessWStar nonGaussianWitnessSStar ≤ (1 / 64 : ℝ) * ‖v‖ ^ 2 := by
    calc _ ≤ (1 / 8 : ℝ) ^ 2 * ‖v‖ ^ 2 * 1 := by gcongr
      _ = (1 / 64 : ℝ) * ‖v‖ ^ 2 := by norm_num
  refine hrhs.trans ?_
  rw [integral_nonGaussianWitnessMeasure, smul_eq_mul]
  obtain ⟨hp0, hp0n, hp1, hp1n⟩ := survivalProb_witness_pts
  have hv_sq : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hi0 : ⟪e0, v⟫_ℝ = v 0 := by simp [e0, EuclideanSpace.inner_single_left]
  have hi1 : ⟪e1, v⟫_ℝ = v 1 := by simp [e1, EuclideanSpace.inner_single_left]
  have hi0n : ⟪-e0, v⟫_ℝ = -v 0 := by rw [inner_neg_left, hi0]
  have hi1n : ⟪-e1, v⟫_ℝ = -v 1 := by rw [inner_neg_left, hi1]
  rw [hi0, hi0n, hi1, hi1n, hv_sq]
  simp only [neg_sq]
  calc (1 / 64 : ℝ) * (v 0 ^ 2 + v 1 ^ 2)
      ≤ (1 / 4 : ℝ) * ((1 / 27 : ℝ) * v 0 ^ 2 + (1 / 27 : ℝ) * v 0 ^ 2 +
          (1 / 27 : ℝ) * v 1 ^ 2 + (1 / 27 : ℝ) * v 1 ^ 2) := by
        have hv0 : 0 ≤ v 0 ^ 2 := sq_nonneg _
        have hv1 : 0 ≤ v 1 ^ 2 := sq_nonneg _
        linarith only [hv0, hv1]
    _ ≤ (1 / 4 : ℝ) *
          (survivalProb e0 nonGaussianWitnessWStar nonGaussianWitnessSStar * v 0 ^ 2 +
            survivalProb (-e0) nonGaussianWitnessWStar nonGaussianWitnessSStar * v 0 ^ 2 +
            survivalProb e1 nonGaussianWitnessWStar nonGaussianWitnessSStar * v 1 ^ 2 +
            survivalProb (-e1) nonGaussianWitnessWStar nonGaussianWitnessSStar * v 1 ^ 2) := by
        gcongr <;> linarith only [hp0, hp0n, hp1, hp1n]

/-- **Intended-domain joint non-vacuity witness for `main_parameter_estimation` (`thm:main`)**:
in dimension $d = 2$ with $k = 2$, $w^\star = 2 e_0 \ne 0$, multi-interval survival set
$S^\star = [-3, -1] \cup [1, 3]$, and the explicit non-Gaussian base distribution
`nonGaussianWitnessMeasure`, for every $\zeta > 0$ and $\delta \in (0, 1/2)$, there exists a
probability space $(\Omega, P)$ carrying independent i.i.d. data, noise, and DGT19 seed streams
such that all joint assumptions of `main_parameter_estimation` hold and `algMain` satisfies the
$\zeta$-estimation and $10^{15} N^7$-work conclusion. -/
theorem nonGaussian_twoInterval_joint_witness {ζ δ : ℝ} (hζ : 0 < ζ) (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / 2) :
    let α := (1 / 4 : ℝ)
    let β := (0 : ℝ)
    let R := (2 : ℝ)
    let σ := (2 : ℝ)
    let ρ := (1 / 8 : ℝ)
    let N := mainSampleSize 2 2 α β R σ ρ ζ δ
    let n_set := mainSetSampleSize 2 2 α β R σ ρ ζ δ
    let K := mainBoosterReps δ
    let T := mainHorizon 2 α β R σ ρ ζ
    let B := ((2 : ℝ) + 1) * (1 + R) * ((2 : ℝ) + 1) * (1 / ζ + 1) * (2 + Real.log (1 / δ))
    let P_exp := 6 * 10 ^ 11 * ((σ + β) * (1 / ρ + 1) * (1 / α)) ^ 12
    ¬ IsGaussian nonGaussianWitnessMeasure ∧
      nonGaussianWitnessWStar ≠ 0 ∧
      IsUnionOfIntervals 2 nonGaussianWitnessSStar ∧
      HasSurvivalMass nonGaussianWitnessMeasure nonGaussianWitnessWStar nonGaussianWitnessSStar α ∧
      IsSubGaussianFeature nonGaussianWitnessMeasure σ ∧
      HasIdentifiableObsSecondMoment nonGaussianWitnessMeasure nonGaussianWitnessWStar
        nonGaussianWitnessSStar ρ ∧
      ‖∫ x, x ∂nonGaussianWitnessMeasure‖ ≤ β ∧
      ‖nonGaussianWitnessWStar‖ ≤ R ∧
      (N : ℝ) ≤ B ^ P_exp ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (xy : Fin N → Ω → EuclideanSpace ℝ (Fin 2) × ℝ) (ξ : Fin n_set → Ω → ℝ)
        (u : Fin K → Fin T → Ω → Set.Ioo (0 : ℝ) 1),
        1 - δ ≤ P.real {ω |
          ‖algMain α β R σ ρ ζ δ (fun i ↦ xy i ω) (fun i ↦ ξ i ω)
              (fun k_run t ↦ u k_run t ω) - nonGaussianWitnessWStar‖ ≤ ζ ∧
          algMainWork α β R σ ρ ζ δ (fun i ↦ xy i ω) (fun i ↦ ξ i ω)
              (fun k_run t ↦ u k_run t ω) ≤ 10 ^ 15 * (N : ℝ) ^ 7} := by
  intro α β R σ ρ N n_set K T B P_exp
  have hk : (1 : ℕ) ≤ 2 := by norm_num
  have hS_int := isUnionOfIntervals_nonGaussianWitnessSStar
  have hmass := hasSurvivalMass_nonGaussianWitness
  have hsg := isSubGaussianFeature_nonGaussianWitnessMeasure
  have hcons := hasIdentifiableObsSecondMoment_nonGaussianWitness
  have hβ : ‖∫ x, x ∂nonGaussianWitnessMeasure‖ ≤ β := by
    rw [integral_id_nonGaussianWitnessMeasure, norm_zero]
  have hR : ‖nonGaussianWitnessWStar‖ ≤ R := norm_nonGaussianWitnessWStar_le
  have _ : IsProbabilityMeasure
      (truncatedModelMeasure nonGaussianWitnessMeasure nonGaussianWitnessWStar
        nonGaussianWitnessSStar) :=
    isProbabilityMeasure_truncatedModelMeasure nonGaussianWitnessMeasure nonGaussianWitnessWStar
      measurableSet_nonGaussianWitnessSStar hmass.expectedSurvivalProb_pos
  let μtr := truncatedModelMeasure nonGaussianWitnessMeasure nonGaussianWitnessWStar
    nonGaussianWitnessSStar
  let P1 : Measure (Fin N → Euc2 × ℝ) := Measure.pi fun _ ↦ μtr
  let P2 : Measure (Fin n_set → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let P3 : Measure (Fin K × Fin T → Set.Ioo (0 : ℝ) 1) := Measure.pi fun _ ↦ unifIooMeasure
  let Ω := (Fin N → Euc2 × ℝ) × (Fin n_set → ℝ) × (Fin K × Fin T → Set.Ioo (0 : ℝ) 1)
  let P : Measure Ω := P1.prod (P2.prod P3)
  let xy : Fin N → Ω → Euc2 × ℝ := fun i ω ↦ ω.1 i
  let ξ : Fin n_set → Ω → ℝ := fun i ω ↦ ω.2.1 i
  let u : Fin K → Fin T → Ω → Set.Ioo (0 : ℝ) 1 := fun k_run t ω ↦ ω.2.2 (k_run, t)
  have hxy_m : ∀ i, Measurable (xy i) := fun i ↦ (measurable_pi_apply i).comp measurable_fst
  have hξ_m : ∀ i, Measurable (ξ i) := fun i ↦
    (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
  have hu_m : ∀ k_run t, Measurable (u k_run t) := fun k_run t ↦
    (measurable_pi_apply (k_run, t)).comp (measurable_snd.comp measurable_snd)
  have hP1 : P.map Prod.fst = P1 := by rw [← Measure.fst, Measure.fst_prod]
  have hP23 : P.map Prod.snd = P2.prod P3 := by rw [← Measure.snd, Measure.snd_prod]
  have hP2 : P.map (Prod.fst ∘ Prod.snd) = P2 := by
    rw [← Measure.map_map measurable_fst measurable_snd, hP23, ← Measure.fst, Measure.fst_prod]
  have hP3 : P.map (Prod.snd ∘ Prod.snd) = P3 := by
    rw [← Measure.map_map measurable_snd measurable_snd, hP23, ← Measure.snd, Measure.snd_prod]
  have hxy_law : ∀ i, HasLaw (xy i) μtr P := fun i ↦
    ⟨(hxy_m i).aemeasurable, by
      rw [show xy i = (fun x ↦ x i) ∘ Prod.fst from rfl,
        ← Measure.map_map (measurable_pi_apply i) measurable_fst, hP1]
      exact (measurePreserving_eval _ i).map_eq⟩
  have hξ_law : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P := fun i ↦
    ⟨(hξ_m i).aemeasurable, by
      rw [show ξ i = (fun x ↦ x i) ∘ (Prod.fst ∘ Prod.snd) from rfl,
        ← Measure.map_map (measurable_pi_apply i) (measurable_fst.comp measurable_snd), hP2]
      exact (measurePreserving_eval _ i).map_eq⟩
  have hu_law : ∀ k_run t, HasLaw (u k_run t) unifIooMeasure P := fun k_run t ↦
    ⟨(hu_m k_run t).aemeasurable, by
      rw [show u k_run t = (fun x ↦ x (k_run, t)) ∘ (Prod.snd ∘ Prod.snd) from rfl,
        ← Measure.map_map (measurable_pi_apply (k_run, t)) (measurable_snd.comp measurable_snd),
        hP3]
      exact (measurePreserving_eval _ (k_run, t)).map_eq⟩
  have hxy_indep : iIndepFun xy P := by
    refine (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hxy_m i).aemeasurable)).mpr ?_
    rw [show (fun ω i ↦ xy i ω) = Prod.fst from rfl, hP1]
    exact congrArg Measure.pi (funext fun i ↦ (hxy_law i).map_eq.symm)
  have hξ_indep : iIndepFun ξ P := by
    refine (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hξ_m i).aemeasurable)).mpr ?_
    rw [show (fun ω i ↦ ξ i ω) = Prod.fst ∘ Prod.snd from rfl, hP2]
    exact congrArg Measure.pi (funext fun i ↦ (hξ_law i).map_eq.symm)
  have hu_indep : iIndepFun (fun (p : Fin K × Fin T) ω ↦ u p.1 p.2 ω) P := by
    refine (iIndepFun_iff_map_fun_eq_pi_map
      (fun (p : Fin K × Fin T) ↦ (hu_m p.1 p.2).aemeasurable)).mpr ?_
    rw [show (fun ω (p : Fin K × Fin T) ↦ u p.1 p.2 ω) = Prod.snd ∘ Prod.snd from rfl, hP3]
    exact congrArg Measure.pi (funext fun p ↦ (hu_law p.1 p.2).map_eq.symm)
  have h_xyξ : IndepFun (fun ω i ↦ xy i ω) (fun ω i ↦ ξ i ω) P := by
    refine (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      (measurable_fst.comp measurable_snd).aemeasurable).mpr ?_
    rw [hP1, hP2]
    change (P1.prod (P2.prod P3)).map (Prod.map id Prod.fst) = P1.prod P2
    rw [← Measure.map_prod_map P1 (P2.prod P3) measurable_id measurable_fst, Measure.map_id,
      ← Measure.fst, Measure.fst_prod]
  have h_xyξu : IndepFun (fun ω ↦ (fun i ↦ xy i ω, fun i ↦ ξ i ω))
      (fun ω (p : Fin K × Fin T) ↦ u p.1 p.2 ω) P := by
    have hm12 : Measurable (fun ω : Ω ↦ (ω.1, ω.2.1)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    have hm3 : Measurable (fun ω : Ω ↦ ω.2.2) := measurable_snd.comp measurable_snd
    refine (indepFun_iff_map_prod_eq_prod_map_map hm12.aemeasurable hm3.aemeasurable).mpr ?_
    have hmap12 : P.map (fun ω : Ω ↦ (ω.1, ω.2.1)) = P1.prod P2 := by
      change (P1.prod (P2.prod P3)).map (Prod.map id Prod.fst) = P1.prod P2
      rw [← Measure.map_prod_map P1 (P2.prod P3) measurable_id measurable_fst, Measure.map_id,
        ← Measure.fst, Measure.fst_prod]
    rw [hmap12, show (fun ω : Ω ↦ ω.2.2) = Prod.snd ∘ Prod.snd from rfl, hP3]
    have hassoc : (fun ω : Ω ↦ ((ω.1, ω.2.1), ω.2.2)) = ⇑(MeasurableEquiv.prodAssoc.symm) := rfl
    rw [hassoc]
    dsimp only [P]
    rw [← Measure.prodAssoc_prod (μ := P1) (ν := P2) (τ := P3), Measure.map_map
      MeasurableEquiv.prodAssoc.symm.measurable MeasurableEquiv.prodAssoc.measurable]
    simp
  have hmain := main_parameter_estimation hk hS_int hmass hsg hcons hβ hR hζ hδ0 hδ1
    hxy_m hxy_indep hxy_law hξ_m hξ_indep hξ_law hu_m hu_indep hu_law h_xyξ h_xyξu
  dsimp only at hmain
  exact ⟨not_isGaussian_nonGaussianWitnessMeasure, nonGaussianWitnessWStar_ne_zero, hS_int, hmass,
    hsg, hcons, hβ, hR, hmain.1, Ω, inferInstance, P, inferInstance, xy, ξ, u, hmain.2⟩

end NonVacuityWitness

end Papers.arxiv_2602_12534

end
