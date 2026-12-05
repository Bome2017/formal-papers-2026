module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. D. Johnson, R. N. Mohapatra, Shankhadeep
   Mondal, "Inequalities for Pairs of Measure Spaces and Applications", arXiv:2603.06241,
   https://arxiv.org/abs/2603.06241. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2603_06241.ProductMeasureInequality

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Weighted Counting Measures on `ℕ`, Weight Reduction, and Infinite-Product Bounds

This module formalizes the `ℕ`-weighted counting measure framework, absolute-continuity weight
transfer, and diagonal infinite-series / infinite-product logarithmic inequalities:

1. Weighted counting measure `Papers.arxiv_2603_06241.weightedCount` on `ℕ` and its singleton,
   total-mass, finiteness, summability, and Bochner integration APIs.
2. Automatic Tonelli product integrability on `ℕ × ℕ` for nonnegative kernels, the double-series
   Jensen inequality, and its equality characterization.
3. Weight-transfer reduction (`Papers.arxiv_2603_06241.absContinuous_weight_reduction` and
   `Papers.arxiv_2603_06241.absContinuous_weight_prod_integral_eq`) replacing a measure
   `τ = ν.withDensity (fun y ↦ ENNReal.ofReal (b y))` by `ν` and weight `wt * b`.
4. Diagonal weighted series inequalities (`Papers.arxiv_2603_06241.nat_diag_weighted_ineq`,
   `Papers.arxiv_2603_06241.nat_diag_weighted_eq_iff`) and the infinite-product logarithmic
   bound (`Papers.arxiv_2603_06241.nat_diag_tprod_log_ineq`,
   `Papers.arxiv_2603_06241.nat_diag_tprod_log_eq_iff`).
5. Concrete geometric-series strictness witness
   (`Papers.arxiv_2603_06241.nat_diag_geometric_witness`).

## Main declarations

* `Papers.arxiv_2603_06241.weightedCount`, `Papers.arxiv_2603_06241.weightedCount_def`,
  `Papers.arxiv_2603_06241.weightedCount_singleton`,
  `Papers.arxiv_2603_06241.weightedCount_univ`,
  `Papers.arxiv_2603_06241.weightedCount_real_univ`,
  `Papers.arxiv_2603_06241.weightedCount_pos_of_pos`,
  `Papers.arxiv_2603_06241.isFiniteMeasure_weightedCount`,
  `Papers.arxiv_2603_06241.integrable_weightedCount_iff`,
  `Papers.arxiv_2603_06241.integral_weightedCount`: weighted counting measure on `ℕ` and its
  integration API.
* `Papers.arxiv_2603_06241.nat_weightedCount_nonneg_prod_integrable`: Tonelli product
  integrability for nonnegative kernels on `ℕ × ℕ`.
* `Papers.arxiv_2603_06241.nat_weightedCount_jensen_ineq`,
  `Papers.arxiv_2603_06241.nat_weightedCount_jensen_eq_iff`: infinite double-series kernel Jensen
  inequality on `ℕ` and its equality characterization.
* `Papers.arxiv_2603_06241.absContinuous_weight_reduction`,
  `Papers.arxiv_2603_06241.absContinuous_weight_prod_integral_eq`: weight-transfer reduction for
  measures with density `b` relative to a base measure `ν`.
* `Papers.arxiv_2603_06241.nat_diag_weighted_ineq`,
  `Papers.arxiv_2603_06241.nat_diag_weighted_eq_iff`,
  `Papers.arxiv_2603_06241.nat_diag_hasProd_rpow`,
  `Papers.arxiv_2603_06241.nat_diag_tprod_log_ineq`,
  `Papers.arxiv_2603_06241.nat_diag_tprod_log_eq_iff`: diagonal weighted series inequality and
  infinite product log-inequality with equality characterization.
* `Papers.arxiv_2603_06241.nat_diag_geometric_witness`: concrete non-constant positive summable
  witness with `a i = (1 / 2) ^ (i + 1)` and `u i = (1 / 3) ^ (i + 1)` establishing strict
  inequality in `Papers.arxiv_2603_06241.nat_diag_tprod_log_ineq`.

## Source correspondence

* `new_main.tex` (`arXiv:2603.06241`, Section 5, lines 542–587):
  - Weighted counting measure and hypotheses `(i)`–`(vi)` (lines 542–571):
    `Papers.arxiv_2603_06241.weightedCount`,
    `Papers.arxiv_2603_06241.nat_weightedCount_nonneg_prod_integrable`,
    `Papers.arxiv_2603_06241.nat_weightedCount_jensen_ineq`,
    `Papers.arxiv_2603_06241.nat_weightedCount_jensen_eq_iff`.
  - Weight-transfer remark (lines 573–574):
    `Papers.arxiv_2603_06241.absContinuous_weight_reduction`,
    `Papers.arxiv_2603_06241.absContinuous_weight_prod_integral_eq`.
  - Diagonal matrix and infinite-product inequalities (lines 575–587):
    `Papers.arxiv_2603_06241.nat_diag_weighted_ineq`,
    `Papers.arxiv_2603_06241.nat_diag_weighted_eq_iff`,
    `Papers.arxiv_2603_06241.nat_diag_hasProd_rpow`,
    `Papers.arxiv_2603_06241.nat_diag_tprod_log_ineq`,
    `Papers.arxiv_2603_06241.nat_diag_tprod_log_eq_iff`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_06241

open Filter MeasureTheory
open scoped ENNReal NNReal

section WeightedCounting

/-- Weighted counting measure on `ℕ` assigning mass `ENNReal.ofReal (a i)` to each singleton
`{i}`. -/
noncomputable def weightedCount (a : ℕ → ℝ) : Measure ℕ :=
  Measure.count.withDensity (fun i ↦ ENNReal.ofReal (a i))

/-- Definitional unfolding of `Papers.arxiv_2603_06241.weightedCount`. -/
theorem weightedCount_def (a : ℕ → ℝ) :
    weightedCount a = Measure.count.withDensity (fun i ↦ ENNReal.ofReal (a i)) := rfl

@[simp]
theorem weightedCount_singleton (a : ℕ → ℝ) (i : ℕ) :
    weightedCount a {i} = ENNReal.ofReal (a i) := by
  rw [weightedCount_def, withDensity_apply _ (MeasurableSet.singleton i), lintegral_singleton]
  simp

@[simp]
theorem weightedCount_univ (a : ℕ → ℝ) :
    weightedCount a Set.univ = ∑' i, ENNReal.ofReal (a i) := by
  rw [weightedCount_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_count]

/-- Real total mass of `weightedCount a` when `a` is nonnegative and summable. -/
theorem weightedCount_real_univ {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (has : Summable a) :
    (weightedCount a).real Set.univ = ∑' i, a i := by
  rw [measureReal_def, weightedCount_univ, ← ENNReal.ofReal_tsum_of_nonneg ha has,
    ENNReal.toReal_ofReal (tsum_nonneg ha)]

/-- Positivity of `weightedCount a Set.univ` when some weight `a i` is positive. -/
theorem weightedCount_pos_of_pos {a : ℕ → ℝ} (i : ℕ) (hi : 0 < a i) :
    0 < weightedCount a Set.univ := by
  calc
    (0 : ENNReal) < ENNReal.ofReal (a i) := ENNReal.ofReal_pos.mpr hi
    _ = weightedCount a {i} := (weightedCount_singleton a i).symm
    _ ≤ weightedCount a Set.univ := measure_mono (Set.subset_univ _)

/-- `weightedCount a` is a finite measure whenever `a` is nonnegative and summable. -/
theorem isFiniteMeasure_weightedCount {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (has : Summable a) :
    IsFiniteMeasure (weightedCount a) :=
  ⟨by
    rw [weightedCount_univ, ← ENNReal.ofReal_tsum_of_nonneg ha has]
    exact ENNReal.ofReal_lt_top⟩

/-- A function `f : ℕ → ℝ` is integrable with respect to `weightedCount a` (`0 ≤ a`) if and only
if `i ↦ a i * |f i|` is summable. -/
theorem integrable_weightedCount_iff {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) {f : ℕ → ℝ} :
    Integrable f (weightedCount a) ↔ Summable (fun i ↦ a i * |f i|) := by
  rw [weightedCount_def, integrable_withDensity_iff_integrable_smul'
    (Measurable.of_discrete) (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    integrable_count_iff]
  refine summable_congr fun i ↦ ?_
  rw [smul_eq_mul, ENNReal.toReal_ofReal (ha i), Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (ha i)]

/-- Evaluation of the Bochner integral against `weightedCount a` (`0 ≤ a`) as an infinite sum. -/
theorem integral_weightedCount {a f : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hf : Integrable f (weightedCount a)) :
    ∫ i, f i ∂weightedCount a = ∑' i, a i * f i := by
  have hf_count : Integrable (fun i ↦ a i * f i) Measure.count := by
    rw [integrable_count_iff]
    refine ((integrable_weightedCount_iff ha).mp hf).congr fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha i)]
  rw [weightedCount_def, integral_withDensity_eq_integral_toReal_smul Measurable.of_discrete
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr : (fun i ↦ (ENNReal.ofReal (a i)).toReal • f i) = fun i ↦ a i * f i := by
    ext i
    rw [smul_eq_mul, ENNReal.toReal_ofReal (ha i)]
  rw [hcongr, integral_countable hf_count]
  refine tsum_congr fun i ↦ ?_
  simp

private lemma ae_weightedCount_iff {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) {P : ℕ → Prop} :
    (∀ᵐ i ∂weightedCount a, P i) ↔ ∀ i, P i := by
  constructor
  · intro hP i
    by_contra hni
    have h0 : weightedCount a {i} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr hni) (ae_iff.mp hP)
    rw [weightedCount_singleton] at h0
    exact (ENNReal.ofReal_pos.mpr (ha i)).ne' h0
  · exact fun hP ↦ Eventually.of_forall hP

private lemma integrable_weightedCount_prod_iff {a b : ℕ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) {f : ℕ × ℕ → ℝ} :
    Integrable f ((weightedCount a).prod (weightedCount b)) ↔
      Summable (fun p : ℕ × ℕ ↦ a p.1 * b p.2 * |f p|) := by
  have hm : AEStronglyMeasurable f ((weightedCount a).prod (weightedCount b)) :=
    (Measurable.of_discrete (f := f)).aestronglyMeasurable
  have hfin : HasFiniteIntegral f ((weightedCount a).prod (weightedCount b)) ↔
      Summable (fun p : ℕ × ℕ ↦ a p.1 * b p.2 * |f p|) := by
    rw [hasFiniteIntegral_iff_eNorm]
    have hmeas : Measurable (fun p : ℕ × ℕ ↦ ‖f p‖ₑ) := Measurable.of_discrete
    rw [lintegral_prod _ hmeas.aemeasurable]
    have hinner : ∀ i : ℕ, ∫⁻ j, ‖f (i, j)‖ₑ ∂weightedCount b =
        ∑' j, ENNReal.ofReal (b j * |f (i, j)|) := fun i ↦ by
      rw [weightedCount_def, lintegral_withDensity_eq_lintegral_mul _ Measurable.of_discrete
        Measurable.of_discrete, lintegral_count]
      refine tsum_congr fun j ↦ ?_
      rw [Pi.mul_apply, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_mul (hb j)]
    simp_rw [hinner]
    have houter : ∫⁻ i, (∑' j, ENNReal.ofReal (b j * |f (i, j)|)) ∂weightedCount a =
        ∑' p : ℕ × ℕ, ENNReal.ofReal (a p.1 * b p.2 * |f p|) := by
      rw [weightedCount_def, lintegral_withDensity_eq_lintegral_mul _ Measurable.of_discrete
        Measurable.of_discrete, lintegral_count, tsum_prod']
      refine tsum_congr fun i ↦ ?_
      rw [Pi.mul_apply, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun j ↦ ?_
      dsimp only
      rw [← ENNReal.ofReal_mul (ha i), mul_assoc]
    rw [houter]
    have hnn : ∀ p : ℕ × ℕ, 0 ≤ a p.1 * b p.2 * |f p| := fun p ↦
      mul_nonneg (mul_nonneg (ha p.1) (hb p.2)) (abs_nonneg _)
    have hcoe : (fun p : ℕ × ℕ ↦ ENNReal.ofReal (a p.1 * b p.2 * |f p|)) =
        fun p : ℕ × ℕ ↦ (((a p.1 * b p.2 * |f p|).toNNReal : ℝ≥0) : ℝ≥0∞) := rfl
    rw [hcoe, lt_top_iff_ne_top, ENNReal.tsum_coe_ne_top_iff_summable_coe]
    exact summable_congr fun p ↦ Real.coe_toNNReal _ (hnn p)
  exact ⟨fun hf ↦ hfin.mp hf.hasFiniteIntegral, fun hs ↦ ⟨hm, hfin.mpr hs⟩⟩

private lemma integral_weightedCount_prod {a b : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    {f : ℕ × ℕ → ℝ} (hf : Integrable f ((weightedCount a).prod (weightedCount b))) :
    ∫ p : ℕ × ℕ, f p ∂((weightedCount a).prod (weightedCount b)) =
      ∑' i, ∑' j, a i * b j * f (i, j) := by
  rw [integral_prod f hf, integral_weightedCount ha hf.integral_prod_left]
  refine tsum_congr fun i ↦ ?_
  by_cases hai : a i = 0
  · simp [hai]
  · have hai_pos : 0 < a i := lt_of_le_of_ne (ha i) (Ne.symm hai)
    have h_ae : Integrable (fun j ↦ f (i, j)) (weightedCount b) := by
      have h_all := hf.prod_right_ae
      by_contra hnot
      have h0 : weightedCount a {i} = 0 :=
        measure_mono_null (Set.singleton_subset_iff.mpr hnot) (ae_iff.mp h_all)
      rw [weightedCount_singleton] at h0
      exact (ENNReal.ofReal_pos.mpr hai_pos).ne' h0
    rw [integral_weightedCount hb h_ae, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    ring

/-- **Tonelli product integrability for nonnegative kernels on `ℕ × ℕ`**: if `0 < a i`,
`0 < b j`, `0 < w j`, `j ↦ w j * b j` is summable, `0 ≤ m i j`, and `i ↦ a i * m i j` sums to
`c` for every `j`, then `(i, j) ↦ m i j * w j` is integrable on
`(weightedCount a).prod (weightedCount b)`. -/
theorem nat_weightedCount_nonneg_prod_integrable {a b w : ℕ → ℝ} {m : ℕ → ℕ → ℝ} {c : ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hw : ∀ j, 0 < w j)
    (hs : Summable (fun j ↦ w j * b j)) (hm : ∀ i j, 0 ≤ m i j)
    (hm_sum : ∀ j, Summable (fun i ↦ a i * m i j))
    (hc : ∀ j, ∑' i, a i * m i j = c) :
    Integrable (fun p : ℕ × ℕ ↦ m p.1 p.2 * w p.2)
      ((weightedCount a).prod (weightedCount b)) := by
  have ha0 : ∀ i, 0 ≤ a i := fun i ↦ (ha i).le
  have hb0 : ∀ j, 0 ≤ b j := fun j ↦ (hb j).le
  have hm_meas : AEStronglyMeasurable (fun p : ℕ × ℕ ↦ m p.1 p.2 * w p.2)
      ((weightedCount a).prod (weightedCount b)) :=
    (Measurable.of_discrete (f := fun p : ℕ × ℕ ↦ m p.1 p.2 * w p.2)).aestronglyMeasurable
  rw [integrable_prod_iff' hm_meas]
  have hcol : ∀ j, Integrable (fun i ↦ m i j * w j) (weightedCount a) := fun j ↦ by
    rw [integrable_weightedCount_iff ha0]
    refine ((hm_sum j).mul_right (w j)).congr fun i ↦ ?_
    rw [abs_of_nonneg (mul_nonneg (hm i j) (hw j).le)]
    ring
  refine ⟨Eventually.of_forall hcol, ?_⟩
  rw [integrable_weightedCount_iff hb0]
  have heq : (fun j ↦ b j * |∫ i, ‖m i j * w j‖ ∂weightedCount a|) =
      fun j ↦ |c| * (w j * b j) := by
    ext j
    have hnorm : (fun i ↦ ‖m i j * w j‖) = fun i ↦ m i j * w j := by
      ext i
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hm i j) (hw j).le)]
    rw [hnorm, integral_weightedCount ha0 (hcol j)]
    have hsum : ∑' i, a i * (m i j * w j) = c * w j := by
      calc
        ∑' i, a i * (m i j * w j) = ∑' i, (a i * m i j) * w j :=
          tsum_congr fun i ↦ by ring
        _ = (∑' i, a i * m i j) * w j := tsum_mul_right
        _ = c * w j := by rw [hc j]
    rw [hsum, abs_mul, abs_of_pos (hw j)]
    ring
  rw [heq]
  exact hs.mul_left |c|

private lemma nat_weightedCount_jensen_setup {a b w : ℕ → ℝ} {m : ℕ → ℕ → ℝ} {φ : ℝ → ℝ} {c : ℝ}
    (ha : ∀ i, 0 < a i) (has : Summable a)
    (hb : ∀ j, 0 < b j) (hw : ∀ j, 0 < w j) (hs : Summable (fun j ↦ w j * b j))
    (hprod : Summable (fun p : ℕ × ℕ ↦ a p.1 * b p.2 * (|m p.1 p.2| * w p.2)))
    (hc : ∀ j, ∑' i, a i * m i j = c)
    (hδ_pos : ∀ i, 0 < ∑' j, m i j * w j * b j)
    (hφprod : Summable (fun p : ℕ × ℕ ↦
      a p.1 * b p.2 * (|φ (∑' k, m p.1 k * w k * b k)| * |m p.1 p.2| * w p.2))) :
    0 < weightedCount a Set.univ ∧ weightedCount a Set.univ < ⊤ ∧
      0 < ∫ e, w e ∂weightedCount b ∧
      Integrable (fun p : ℕ × ℕ ↦ m p.1 p.2 * w p.2)
        ((weightedCount a).prod (weightedCount b)) ∧
      (∀ᵐ e ∂weightedCount b, ∫ v, m v e ∂weightedCount a = c) ∧
      (∀ i, kernelDegree m w (weightedCount b) i = ∑' k, m i k * w k * b k) ∧
      (∀ᵐ v ∂weightedCount a, kernelDegree m w (weightedCount b) v ∈ Set.Ioi (0 : ℝ)) ∧
      Integrable (fun p : ℕ × ℕ ↦
        φ (kernelDegree m w (weightedCount b) p.1) * m p.1 p.2 * w p.2)
        ((weightedCount a).prod (weightedCount b)) := by
  have ha0 : ∀ i, 0 ≤ a i := fun i ↦ (ha i).le
  have hb0 : ∀ j, 0 ≤ b j := fun j ↦ (hb j).le
  have hfin_a : IsFiniteMeasure (weightedCount a) := isFiniteMeasure_weightedCount ha0 has
  have hμ_pos : 0 < weightedCount a Set.univ := weightedCount_pos_of_pos 0 (ha 0)
  have hμ_fin : weightedCount a Set.univ < ⊤ := hfin_a.measure_univ_lt_top
  have hw_int : Integrable w (weightedCount b) := by
    rw [integrable_weightedCount_iff hb0]
    refine hs.congr fun j ↦ ?_
    rw [abs_of_pos (hw j), mul_comm]
  have hs_eq : ∫ e, w e ∂weightedCount b = ∑' j, w j * b j := by
    rw [integral_weightedCount hb0 hw_int]
    exact tsum_congr fun j ↦ mul_comm (b j) (w j)
  have hs_pos : 0 < ∫ e, w e ∂weightedCount b := by
    rw [hs_eq]
    have h0 : 0 < w 0 * b 0 := mul_pos (hw 0) (hb 0)
    exact lt_of_lt_of_le h0 (hs.le_tsum 0 fun j _ ↦ (mul_pos (hw j) (hb j)).le)
  have hMwt : Integrable (fun p : ℕ × ℕ ↦ m p.1 p.2 * w p.2)
      ((weightedCount a).prod (weightedCount b)) := by
    rw [integrable_weightedCount_prod_iff ha0 hb0]
    refine hprod.congr fun p ↦ ?_
    rw [abs_mul, abs_of_pos (hw p.2)]
  have hc_ae : ∀ᵐ e ∂weightedCount b, ∫ v, m v e ∂weightedCount a = c := by
    refine Eventually.of_forall fun j ↦ ?_
    have hcol_int : Integrable (fun i ↦ m i j) (weightedCount a) := by
      rw [integrable_weightedCount_iff ha0]
      have hslice : Summable (fun i ↦ a i * b j * (|m i j| * w j)) :=
        Summable.comp_injective hprod (Prod.mk_left_injective j)
      refine (hslice.mul_right (b j * w j)⁻¹).congr fun i ↦ ?_
      have hbw : b j * w j ≠ 0 := (mul_pos (hb j) (hw j)).ne'
      calc
        a i * b j * (|m i j| * w j) * (b j * w j)⁻¹
          = (a i * |m i j|) * ((b j * w j) * (b j * w j)⁻¹) := by ring
        _ = a i * |m i j| := by rw [mul_inv_cancel₀ hbw, mul_one]
    rw [integral_weightedCount ha0 hcol_int, hc j]
  have hδ_eq : ∀ i, kernelDegree m w (weightedCount b) i = ∑' k, m i k * w k * b k := by
    intro i
    rw [kernelDegree_def]
    have hrow_int : Integrable (fun j ↦ m i j * w j) (weightedCount b) := by
      rw [integrable_weightedCount_iff hb0]
      have hslice : Summable (fun j ↦ a i * b j * (|m i j| * w j)) :=
        Summable.comp_injective hprod (Prod.mk_right_injective i)
      refine (hslice.mul_right (a i)⁻¹).congr fun j ↦ ?_
      rw [abs_mul, abs_of_pos (hw j)]
      calc
        a i * b j * (|m i j| * w j) * (a i)⁻¹
          = (b j * (|m i j| * w j)) * (a i * (a i)⁻¹) := by ring
        _ = b j * (|m i j| * w j) := by rw [mul_inv_cancel₀ (ha i).ne', mul_one]
    rw [integral_weightedCount hb0 hrow_int]
    exact tsum_congr fun k ↦ by ring
  have hδI : ∀ᵐ v ∂weightedCount a, kernelDegree m w (weightedCount b) v ∈ Set.Ioi (0 : ℝ) := by
    refine Eventually.of_forall fun i ↦ ?_
    rw [Set.mem_Ioi, hδ_eq i]
    exact hδ_pos i
  have hφMwt : Integrable (fun p : ℕ × ℕ ↦
      φ (kernelDegree m w (weightedCount b) p.1) * m p.1 p.2 * w p.2)
      ((weightedCount a).prod (weightedCount b)) := by
    rw [integrable_weightedCount_prod_iff ha0 hb0]
    refine hφprod.congr fun p ↦ ?_
    rw [hδ_eq p.1, abs_mul, abs_mul, abs_of_pos (hw p.2)]
  exact ⟨hμ_pos, hμ_fin, hs_pos, hMwt, hc_ae, hδ_eq, hδI, hφMwt⟩

/-- **Weighted counting measure Jensen inequality on `ℕ`**: double-series specialization of the
product-measure kernel Jensen inequality for `weightedCount a` and `weightedCount b` on
`I = (0, ∞)`. -/
theorem nat_weightedCount_jensen_ineq {a b w : ℕ → ℝ} {m : ℕ → ℕ → ℝ} {φ : ℝ → ℝ} {c : ℝ}
    (ha : ∀ i, 0 < a i) (has : Summable a)
    (hb : ∀ j, 0 < b j) (hw : ∀ j, 0 < w j) (hs : Summable (fun j ↦ w j * b j))
    (hprod : Summable (fun p : ℕ × ℕ ↦ a p.1 * b p.2 * (|m p.1 p.2| * w p.2)))
    (hc : ∀ j, ∑' i, a i * m i j = c)
    (hδ_pos : ∀ i, 0 < ∑' j, m i j * w j * b j)
    (hφprod : Summable (fun p : ℕ × ℕ ↦
      a p.1 * b p.2 * (|φ (∑' k, m p.1 k * w k * b k)| * |m p.1 p.2| * w p.2)))
    (hφ : ConvexOn ℝ (Set.Ioi 0) (fun t ↦ t * φ t)) :
    c * φ (c * (∑' j, w j * b j) / ∑' i, a i) ≤
      (∑' j, w j * b j)⁻¹ *
        ∑' i, ∑' j, a i * φ (∑' k, m i k * w k * b k) * m i j * w j * b j := by
  have ha0 : ∀ i, 0 ≤ a i := fun i ↦ (ha i).le
  have hb0 : ∀ j, 0 ≤ b j := fun j ↦ (hb j).le
  rcases nat_weightedCount_jensen_setup ha has hb hw hs hprod hc hδ_pos hφprod with
    ⟨hμ_pos, hμ_fin, hs_pos, hMwt, hc_ae, hδ_eq, hδI, hφMwt⟩
  have hs_eq : ∫ e, w e ∂weightedCount b = ∑' j, w j * b j := by
    rw [integral_weightedCount hb0]
    · exact tsum_congr fun j ↦ mul_comm (b j) (w j)
    · rw [integrable_weightedCount_iff hb0]
      exact hs.congr fun j ↦ by rw [abs_of_pos (hw j), mul_comm]
  have havg_eq : avgKernelDegree (weightedCount a) (kernelDegree m w (weightedCount b)) =
      c * (∑' j, w j * b j) / ∑' i, a i := by
    rw [avgKernelDegree_eq hμ_pos hμ_fin hMwt hc_ae, hs_eq, weightedCount_real_univ ha0 has]
  have hjen := productKernel_jensen_ineq m w (Set.Ioi 0) φ c
    hμ_pos hμ_fin hs_pos hMwt hc_ae hδI hφMwt hφ
  rw [havg_eq, hs_eq, integral_weightedCount_prod ha0 hb0 hφMwt] at hjen
  refine hjen.trans_eq ?_
  congr 1
  refine tsum_congr fun i ↦ tsum_congr fun j ↦ ?_
  rw [hδ_eq i]
  ring

/-- **Equality characterization for the weighted counting measure Jensen inequality on `ℕ`**. -/
theorem nat_weightedCount_jensen_eq_iff {a b w : ℕ → ℝ} {m : ℕ → ℕ → ℝ} {φ : ℝ → ℝ} {c : ℝ}
    (ha : ∀ i, 0 < a i) (has : Summable a)
    (hb : ∀ j, 0 < b j) (hw : ∀ j, 0 < w j) (hs : Summable (fun j ↦ w j * b j))
    (hprod : Summable (fun p : ℕ × ℕ ↦ a p.1 * b p.2 * (|m p.1 p.2| * w p.2)))
    (hc : ∀ j, ∑' i, a i * m i j = c)
    (hδ_pos : ∀ i, 0 < ∑' j, m i j * w j * b j)
    (hφprod : Summable (fun p : ℕ × ℕ ↦
      a p.1 * b p.2 * (|φ (∑' k, m p.1 k * w k * b k)| * |m p.1 p.2| * w p.2)))
    (hφ : StrictConvexOn ℝ (Set.Ioi 0) (fun t ↦ t * φ t)) :
    (∑' j, w j * b j)⁻¹ *
        ∑' i, ∑' j, a i * φ (∑' k, m i k * w k * b k) * m i j * w j * b j =
      c * φ (c * (∑' j, w j * b j) / ∑' i, a i) ↔
      ∀ i₁ i₂ : ℕ, (∑' k, m i₁ k * w k * b k) = ∑' k, m i₂ k * w k * b k := by
  have ha0 : ∀ i, 0 ≤ a i := fun i ↦ (ha i).le
  have hb0 : ∀ j, 0 ≤ b j := fun j ↦ (hb j).le
  rcases nat_weightedCount_jensen_setup ha has hb hw hs hprod hc hδ_pos hφprod with
    ⟨hμ_pos, hμ_fin, hs_pos, hMwt, hc_ae, hδ_eq, hδI, hφMwt⟩
  have hfin_a : IsFiniteMeasure (weightedCount a) := isFiniteMeasure_weightedCount ha0 has
  have hnz_a : NeZero (weightedCount a) := ⟨fun h ↦ hμ_pos.ne' (by simp [h])⟩
  have hs_eq : ∫ e, w e ∂weightedCount b = ∑' j, w j * b j := by
    rw [integral_weightedCount hb0]
    · exact tsum_congr fun j ↦ mul_comm (b j) (w j)
    · rw [integrable_weightedCount_iff hb0]
      exact hs.congr fun j ↦ by rw [abs_of_pos (hw j), mul_comm]
  have havg_eq : avgKernelDegree (weightedCount a) (kernelDegree m w (weightedCount b)) =
      c * (∑' j, w j * b j) / ∑' i, a i := by
    rw [avgKernelDegree_eq hμ_pos hμ_fin hMwt hc_ae, hs_eq, weightedCount_real_univ ha0 has]
  have heq := productKernel_jensen_eq_iff m w (Set.Ioi 0) φ c
    hμ_pos hμ_fin hs_pos hMwt hc_ae hδI hφMwt hφ
  have hlhs : (∫ e, w e ∂weightedCount b)⁻¹ *
      ∫ p : ℕ × ℕ, φ (kernelDegree m w (weightedCount b) p.1) * m p.1 p.2 * w p.2
        ∂((weightedCount a).prod (weightedCount b)) =
      (∑' j, w j * b j)⁻¹ *
        ∑' i, ∑' j, a i * φ (∑' k, m i k * w k * b k) * m i j * w j * b j := by
    rw [hs_eq, integral_weightedCount_prod ha0 hb0 hφMwt]
    congr 1
    refine tsum_congr fun i ↦ tsum_congr fun j ↦ ?_
    rw [hδ_eq i]
    ring
  rw [hlhs, havg_eq] at heq
  refine heq.trans ?_
  change (∀ᵐ i ∂weightedCount a, kernelDegree m w (weightedCount b) i =
      c * (∑' j, w j * b j) / ∑' t, a t) ↔ _
  rw [ae_weightedCount_iff ha]
  constructor
  · intro hconst i₁ i₂
    rw [← hδ_eq i₁, ← hδ_eq i₂]
    exact (hconst i₁).trans (hconst i₂).symm
  · intro hpair i
    have hconst_ae : kernelDegree m w (weightedCount b) =ᵐ[weightedCount a]
        fun _ ↦ kernelDegree m w (weightedCount b) 0 :=
      Eventually.of_forall fun k ↦ by
        rw [hδ_eq k, hδ_eq 0]
        exact hpair k 0
    have havg0 : c * (∑' j, w j * b j) / ∑' t, a t =
        kernelDegree m w (weightedCount b) 0 := by
      rw [← havg_eq, avgKernelDegree_congr_ae hconst_ae]
      exact avgKernelDegree_const _ _
    rw [havg0, hδ_eq i, hδ_eq 0]
    exact hpair i 0

end WeightedCounting

section WeightReduction

/-- **Absolutely-continuous weight reduction**: if
`τ = ν.withDensity (fun y ↦ ENNReal.ofReal (b y))` with `ν`-a.e. nonnegative `AEMeasurable`
density `b`, then both `kernelDegree M wt τ` and the total weight integral `∫ wt ∂τ` coincide with
those over `ν` with weight `y ↦ wt y * b y`. -/
theorem absContinuous_weight_reduction {V E : Type*} [MeasurableSpace E]
    (M : V → E → ℝ) (wt b : E → ℝ) (ν : Measure E)
    (hb_meas : AEMeasurable b ν) (hb_nn : 0 ≤ᵐ[ν] b) :
    (∀ v : V, kernelDegree M wt (ν.withDensity (fun y ↦ ENNReal.ofReal (b y))) v =
      kernelDegree M (fun y ↦ wt y * b y) ν v) ∧
      ∫ e, wt e ∂(ν.withDensity (fun y ↦ ENNReal.ofReal (b y))) = ∫ y, wt y * b y ∂ν := by
  have hmeas_en : AEMeasurable (fun y ↦ ENNReal.ofReal (b y)) ν :=
    ENNReal.measurable_ofReal.comp_aemeasurable hb_meas
  have hlt_top : ∀ᵐ y ∂ν, ENNReal.ofReal (b y) < ∞ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  refine ⟨fun v ↦ ?_, ?_⟩
  · rw [kernelDegree_def, kernelDegree_def,
      integral_withDensity_eq_integral_toReal_smul₀ hmeas_en hlt_top]
    refine integral_congr_ae ?_
    filter_upwards [hb_nn] with y hy
    rw [smul_eq_mul, ENNReal.toReal_ofReal hy]
    ring
  · rw [integral_withDensity_eq_integral_toReal_smul₀ hmeas_en hlt_top]
    refine integral_congr_ae ?_
    filter_upwards [hb_nn] with y hy
    rw [smul_eq_mul, ENNReal.toReal_ofReal hy, mul_comm]

/-- **Product-integral weight transfer**: for `τ = ν.withDensity (fun y ↦ ENNReal.ofReal (b y))`
with `ν`-a.e. nonnegative `AEMeasurable` density `b` and `SFinite` measure `ν`, integrating
`φ (δ v) * M v e * wt e` against `μ.prod τ` equals integrating
`φ (δ' v) * M v e * (wt e * b e)` against `μ.prod ν`, where `δ' = kernelDegree M (wt * b) ν`. -/
theorem absContinuous_weight_prod_integral_eq {V E : Type*}
    [MeasurableSpace V] [MeasurableSpace E]
    (M : V → E → ℝ) (wt b : E → ℝ) (φ : ℝ → ℝ) (μ : Measure V) (ν : Measure E) [SFinite ν]
    (hb_meas : AEMeasurable b ν) (hb_nn : 0 ≤ᵐ[ν] b) :
    let τ := ν.withDensity (fun y ↦ ENNReal.ofReal (b y))
    ∫ p : V × E, φ (kernelDegree M wt τ p.1) * M p.1 p.2 * wt p.2 ∂(μ.prod τ) =
      ∫ p : V × E,
        φ (kernelDegree M (fun y ↦ wt y * b y) ν p.1) * M p.1 p.2 * (wt p.2 * b p.2)
        ∂(μ.prod ν) := by
  intro τ
  have hmeas_en : AEMeasurable (fun y ↦ ENNReal.ofReal (b y)) ν :=
    ENNReal.measurable_ofReal.comp_aemeasurable hb_meas
  have hmeas_snd : AEMeasurable (fun p : V × E ↦ ENNReal.ofReal (b p.2)) (μ.prod ν) :=
    hmeas_en.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hlt_top : ∀ᵐ p : V × E ∂(μ.prod ν), ENNReal.ofReal (b p.2) < ∞ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hdeg : ∀ v, kernelDegree M wt τ v = kernelDegree M (fun y ↦ wt y * b y) ν v :=
    (absContinuous_weight_reduction M wt b ν hb_meas hb_nn).1
  change ∫ p : V × E, φ (kernelDegree M wt τ p.1) * M p.1 p.2 * wt p.2
      ∂(μ.prod (ν.withDensity (fun y ↦ ENNReal.ofReal (b y)))) = _
  rw [prod_withDensity_right₀ hmeas_en,
    integral_withDensity_eq_integral_toReal_smul₀ hmeas_snd hlt_top]
  refine integral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hb_nn] with p hp
  rw [smul_eq_mul, ENNReal.toReal_ofReal hp, hdeg p.1]
  ring

end WeightReduction

section DiagonalAndInfiniteProduct

private noncomputable def natDiagKernel (a : ℕ → ℝ) (i j : ℕ) : ℝ :=
  if i = j then (a i)⁻¹ else 0

private lemma natDiagKernel_col_sum {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) (j : ℕ) :
    ∑' i, a i * natDiagKernel a i j = 1 := by
  have hfun : (fun i ↦ a i * natDiagKernel a i j) = fun i ↦ if i = j then (1 : ℝ) else 0 := by
    ext i
    by_cases hij : i = j
    · simp [natDiagKernel, hij, mul_inv_cancel₀ (ha j).ne']
    · simp [natDiagKernel, hij]
  rw [hfun, tsum_ite_eq]

private lemma natDiagKernel_degree {a u : ℕ → ℝ} (i : ℕ) :
    ∑' k, natDiagKernel a i k * u k * 1 = u i / a i := by
  have hfun : (fun k ↦ natDiagKernel a i k * u k * 1) =
      fun k ↦ if i = k then u i / a i else 0 := by
    ext k
    by_cases hik : i = k
    · simp [natDiagKernel, hik, div_eq_inv_mul]
    · simp [natDiagKernel, hik]
  rw [hfun, tsum_ite_eq']

private lemma summable_diag_iff {f : ℕ → ℝ} :
    Summable (fun p : ℕ × ℕ ↦ if p.1 = p.2 then f p.1 else 0) ↔ Summable f := by
  have hinj : Function.Injective (fun i : ℕ ↦ (i, i)) :=
    fun i₁ i₂ h ↦ (Prod.ext_iff.mp h).1
  refine (hinj.summable_iff (f := fun p : ℕ × ℕ ↦ if p.1 = p.2 then f p.1 else 0) ?_).symm.trans ?_
  · intro p hp
    have hne : p.1 ≠ p.2 := fun heq ↦ hp ⟨p.1, Prod.ext rfl heq⟩
    simp [hne]
  · simp [Function.comp_def]

private lemma natDiagKernel_prod_summable {a u : ℕ → ℝ} (ha : ∀ i, 0 < a i) (hus : Summable u) :
    Summable (fun p : ℕ × ℕ ↦ a p.1 * 1 * (|natDiagKernel a p.1 p.2| * u p.2)) := by
  have hm_eq : (fun p : ℕ × ℕ ↦ a p.1 * 1 * (|natDiagKernel a p.1 p.2| * u p.2)) =
      fun p : ℕ × ℕ ↦ if p.1 = p.2 then u p.1 else 0 := by
    ext p
    by_cases hp : p.1 = p.2
    · simp only [natDiagKernel, hp, ↓reduceIte, mul_one, abs_inv, abs_of_pos (ha p.2)]
      calc
        a p.2 * ((a p.2)⁻¹ * u p.2) = (a p.2 * (a p.2)⁻¹) * u p.2 := by ring
        _ = u p.2 := by rw [mul_inv_cancel₀ (ha p.2).ne', one_mul]
    · simp [natDiagKernel, hp]
  rw [hm_eq]
  exact summable_diag_iff.mpr hus

private lemma natDiagKernel_φ_prod_summable {a u : ℕ → ℝ} {φ : ℝ → ℝ}
    (ha : ∀ i, 0 < a i) (hφu : Summable (fun i ↦ u i * |φ (u i / a i)|)) :
    Summable (fun p : ℕ × ℕ ↦
      a p.1 * 1 *
        (|φ (∑' k, natDiagKernel a p.1 k * u k * 1)| * |natDiagKernel a p.1 p.2| * u p.2)) := by
  have hm_eq : (fun p : ℕ × ℕ ↦
      a p.1 * 1 *
        (|φ (∑' k, natDiagKernel a p.1 k * u k * 1)| * |natDiagKernel a p.1 p.2| * u p.2)) =
      fun p : ℕ × ℕ ↦ if p.1 = p.2 then u p.1 * |φ (u p.1 / a p.1)| else 0 := by
    ext p
    rw [natDiagKernel_degree]
    by_cases hp : p.1 = p.2
    · simp only [natDiagKernel, hp, ↓reduceIte, mul_one, abs_inv, abs_of_pos (ha p.2)]
      calc
        a p.2 * (|φ (u p.2 / a p.2)| * (a p.2)⁻¹ * u p.2)
          = (a p.2 * (a p.2)⁻¹) * (u p.2 * |φ (u p.2 / a p.2)|) := by ring
        _ = u p.2 * |φ (u p.2 / a p.2)| := by rw [mul_inv_cancel₀ (ha p.2).ne', one_mul]
    · simp [natDiagKernel, hp]
  rw [hm_eq]
  exact summable_diag_iff.mpr hφu

private lemma natDiagKernel_sum_eq {a u : ℕ → ℝ} {φ : ℝ → ℝ} (ha : ∀ i, 0 < a i) :
    ∑' i, ∑' j, a i * φ (∑' k, natDiagKernel a i k * u k * 1) * natDiagKernel a i j * u j * 1 =
      ∑' i, φ (u i / a i) * u i := by
  refine tsum_congr fun i ↦ ?_
  have hfun : (fun j ↦ a i * φ (∑' k, natDiagKernel a i k * u k * 1) *
      natDiagKernel a i j * u j * 1) =
      fun j ↦ if i = j then φ (u i / a i) * u i else 0 := by
    ext j
    rw [natDiagKernel_degree]
    by_cases hij : i = j
    · simp only [natDiagKernel, hij, ↓reduceIte, mul_one]
      calc
        a j * φ (u j / a j) * (a j)⁻¹ * u j
          = (a j * (a j)⁻¹) * (φ (u j / a j) * u j) := by ring
        _ = φ (u j / a j) * u j := by rw [mul_inv_cancel₀ (ha j).ne', one_mul]
    · simp [natDiagKernel, hij]
  rw [hfun, tsum_ite_eq']

/-- **Diagonal weighted series inequality on `ℕ`**: specializing the weighted counting measure
Jensen inequality to the diagonal kernel `m i j = if i = j then (a i)⁻¹ else 0` (`c = 1`). -/
theorem nat_diag_weighted_ineq {a u : ℕ → ℝ} {φ : ℝ → ℝ}
    (ha : ∀ i, 0 < a i) (has : Summable a)
    (hu : ∀ i, 0 < u i) (hus : Summable u)
    (hφu : Summable (fun i ↦ u i * |φ (u i / a i)|))
    (hφ : ConvexOn ℝ (Set.Ioi 0) (fun t ↦ t * φ t)) :
    φ ((∑' i, u i) / ∑' i, a i) ≤ (∑' i, u i)⁻¹ * ∑' i, φ (u i / a i) * u i := by
  have hs1 : Summable (fun j ↦ u j * (1 : ℝ)) := by simpa using hus
  have hδ_pos : ∀ i, 0 < ∑' j, natDiagKernel a i j * u j * 1 := fun i ↦ by
    rw [natDiagKernel_degree]
    exact div_pos (hu i) (ha i)
  have hineq := nat_weightedCount_jensen_ineq ha has (fun _ ↦ zero_lt_one) hu hs1
    (natDiagKernel_prod_summable ha hus) (natDiagKernel_col_sum ha) hδ_pos
    (natDiagKernel_φ_prod_summable ha hφu) hφ
  have hsum_u1 : ∑' j, u j * (1 : ℝ) = ∑' i, u i := tsum_congr fun j ↦ mul_one (u j)
  rw [one_mul, one_mul, hsum_u1, natDiagKernel_sum_eq ha] at hineq
  exact hineq

/-- **Equality characterization for the diagonal weighted series inequality on `ℕ`**. -/
theorem nat_diag_weighted_eq_iff {a u : ℕ → ℝ} {φ : ℝ → ℝ}
    (ha : ∀ i, 0 < a i) (has : Summable a)
    (hu : ∀ i, 0 < u i) (hus : Summable u)
    (hφu : Summable (fun i ↦ u i * |φ (u i / a i)|))
    (hφ : StrictConvexOn ℝ (Set.Ioi 0) (fun t ↦ t * φ t)) :
    (∑' i, u i)⁻¹ * ∑' i, φ (u i / a i) * u i = φ ((∑' i, u i) / ∑' i, a i) ↔
      ∀ i j : ℕ, u i / a i = u j / a j := by
  have hs1 : Summable (fun j ↦ u j * (1 : ℝ)) := by simpa using hus
  have hδ_pos : ∀ i, 0 < ∑' j, natDiagKernel a i j * u j * 1 := fun i ↦ by
    rw [natDiagKernel_degree]
    exact div_pos (hu i) (ha i)
  have heq := nat_weightedCount_jensen_eq_iff ha has (fun _ ↦ zero_lt_one) hu hs1
    (natDiagKernel_prod_summable ha hus) (natDiagKernel_col_sum ha) hδ_pos
    (natDiagKernel_φ_prod_summable ha hφu) hφ
  have hsum_u1 : ∑' j, u j * (1 : ℝ) = ∑' i, u i := tsum_congr fun j ↦ mul_one (u j)
  rw [one_mul, one_mul, hsum_u1, natDiagKernel_sum_eq ha] at heq
  refine heq.trans ?_
  simp only [natDiagKernel_degree]

/-- Convergence of the infinite product `∏' i, (u i / a i) ^ u i` to
`Real.exp (∑' i, u i * Real.log (u i / a i))`. -/
theorem nat_diag_hasProd_rpow {a u : ℕ → ℝ}
    (ha : ∀ i, 0 < a i) (hu : ∀ i, 0 < u i)
    (hlog : Summable (fun i ↦ u i * |Real.log (u i / a i)|)) :
    HasProd (fun i ↦ (u i / a i) ^ u i) (Real.exp (∑' i, u i * Real.log (u i / a i))) := by
  have hterm_pos : ∀ i, 0 < (u i / a i) ^ u i :=
    fun i ↦ Real.rpow_pos_of_pos (div_pos (hu i) (ha i)) (u i)
  have hsum_log : Summable (fun i ↦ Real.log ((u i / a i) ^ u i)) := by
    have heq : (fun i ↦ Real.log ((u i / a i) ^ u i)) =
        fun i ↦ u i * Real.log (u i / a i) := by
      ext i
      exact Real.log_rpow (div_pos (hu i) (ha i)) (u i)
    rw [heq]
    refine Summable.of_norm (hlog.congr fun i ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hu i)]
  have hhas := Real.hasProd_of_hasSum_log hterm_pos hsum_log.hasSum
  have heq : (∑' i, Real.log ((u i / a i) ^ u i)) = ∑' i, u i * Real.log (u i / a i) :=
    tsum_congr fun i ↦ Real.log_rpow (div_pos (hu i) (ha i)) (u i)
  rwa [heq] at hhas

/-- **Infinite-product log inequality**: for positive summable sequences `(a_i), (u_i)` with
`∑' i, u i * |Real.log (u i / a i)| < ∞`,
`((∑' i, u i) / (∑' i, a i)) ^ (∑' j, u j) ≤ ∏' i, (u i / a i) ^ u i`. -/
theorem nat_diag_tprod_log_ineq {a u : ℕ → ℝ}
    (ha : ∀ i, 0 < a i) (has : Summable a)
    (hu : ∀ i, 0 < u i) (hus : Summable u)
    (hlog : Summable (fun i ↦ u i * |Real.log (u i / a i)|)) :
    ((∑' i, u i) / (∑' i, a i)) ^ (∑' j, u j) ≤ ∏' i, (u i / a i) ^ u i := by
  have ha_sum_pos : 0 < ∑' i, a i :=
    lt_of_lt_of_le (ha 0) (has.le_tsum 0 fun i _ ↦ (ha i).le)
  have hu_sum_pos : 0 < ∑' i, u i :=
    lt_of_lt_of_le (hu 0) (hus.le_tsum 0 fun i _ ↦ (hu i).le)
  have hconv : ConvexOn ℝ (Set.Ioi 0) (fun t ↦ t * Real.log t) :=
    Real.convexOn_mul_log.subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi 0)
  have hineq := nat_diag_weighted_ineq ha has hu hus hlog hconv
  have hmul : (∑' j, u j) * Real.log ((∑' i, u i) / ∑' i, a i) ≤
      ∑' i, u i * Real.log (u i / a i) := by
    have h1 := mul_le_mul_of_nonneg_left hineq hu_sum_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hu_sum_pos.ne', one_mul] at h1
    exact h1.trans_eq (tsum_congr fun i ↦ mul_comm _ _)
  have hexp := Real.exp_le_exp.mpr hmul
  rw [← (nat_diag_hasProd_rpow ha hu hlog).tprod_eq] at hexp
  have hlhs : ((∑' i, u i) / (∑' i, a i)) ^ (∑' j, u j) =
      Real.exp ((∑' j, u j) * Real.log ((∑' i, u i) / ∑' i, a i)) := by
    rw [Real.rpow_def_of_pos (div_pos hu_sum_pos ha_sum_pos), mul_comm]
  rwa [hlhs]

/-- **Equality characterization for the infinite-product log inequality**: equality holds if and
only if the ratio `u i / a i` is constant in `i`. -/
theorem nat_diag_tprod_log_eq_iff {a u : ℕ → ℝ}
    (ha : ∀ i, 0 < a i) (has : Summable a)
    (hu : ∀ i, 0 < u i) (hus : Summable u)
    (hlog : Summable (fun i ↦ u i * |Real.log (u i / a i)|)) :
    ∏' i, (u i / a i) ^ u i = ((∑' i, u i) / (∑' i, a i)) ^ (∑' j, u j) ↔
      ∀ i j : ℕ, u i / a i = u j / a j := by
  have ha_sum_pos : 0 < ∑' i, a i :=
    lt_of_lt_of_le (ha 0) (has.le_tsum 0 fun i _ ↦ (ha i).le)
  have hu_sum_pos : 0 < ∑' i, u i :=
    lt_of_lt_of_le (hu 0) (hus.le_tsum 0 fun i _ ↦ (hu i).le)
  have hstrict : StrictConvexOn ℝ (Set.Ioi 0) (fun t ↦ t * Real.log t) :=
    Real.strictConvexOn_mul_log.subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi 0)
  have hlhs : ∏' i, (u i / a i) ^ u i = Real.exp (∑' i, u i * Real.log (u i / a i)) :=
    (nat_diag_hasProd_rpow ha hu hlog).tprod_eq
  have hrhs : ((∑' i, u i) / (∑' i, a i)) ^ (∑' j, u j) =
      Real.exp ((∑' j, u j) * Real.log ((∑' i, u i) / ∑' i, a i)) := by
    rw [Real.rpow_def_of_pos (div_pos hu_sum_pos ha_sum_pos), mul_comm]
  rw [hlhs, hrhs, Real.exp_eq_exp]
  have heq_scaled : (∑' i, u i * Real.log (u i / a i) =
      (∑' j, u j) * Real.log ((∑' i, u i) / ∑' i, a i)) ↔
      ((∑' i, u i)⁻¹ * ∑' i, Real.log (u i / a i) * u i =
        Real.log ((∑' i, u i) / ∑' i, a i)) := by
    have hsum_comm : ∑' i, u i * Real.log (u i / a i) = ∑' i, Real.log (u i / a i) * u i :=
      tsum_congr fun i ↦ mul_comm _ _
    rw [hsum_comm]
    constructor
    · intro h
      rw [h, ← mul_assoc, inv_mul_cancel₀ hu_sum_pos.ne', one_mul]
    · intro h
      have h' := congrArg (fun x ↦ (∑' j, u j) * x) h
      rwa [← mul_assoc, mul_inv_cancel₀ hu_sum_pos.ne', one_mul] at h'
  rw [heq_scaled]
  exact nat_diag_weighted_eq_iff ha has hu hus hlog hstrict

end DiagonalAndInfiniteProduct

section NonvacuityWitness

/-- Concrete positive summable witness on `ℕ` with `a i = (1 / 2) ^ (i + 1)` and
`u i = (1 / 3) ^ (i + 1)`, verifying all hypotheses of
`Papers.arxiv_2603_06241.nat_diag_tprod_log_ineq` and
`Papers.arxiv_2603_06241.nat_diag_tprod_log_eq_iff` and establishing strict inequality. -/
theorem nat_diag_geometric_witness :
    let a : ℕ → ℝ := fun i ↦ (1 / 2 : ℝ) ^ (i + 1)
    let u : ℕ → ℝ := fun i ↦ (1 / 3 : ℝ) ^ (i + 1)
    ((∑' i, u i) / (∑' i, a i)) ^ (∑' j, u j) < ∏' i, (u i / a i) ^ u i := by
  intro a u
  have ha : ∀ i, 0 < a i := fun i ↦ by positivity
  have hu : ∀ i, 0 < u i := fun i ↦ by positivity
  have has : Summable a := by
    have ha_eq : a = fun i : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ i := funext fun i ↦ pow_succ' _ i
    rw [ha_eq]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hus : Summable u := by
    have hu_eq : u = fun i : ℕ ↦ (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ i := funext fun i ↦ pow_succ' _ i
    rw [hu_eq]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hlog : Summable (fun i ↦ u i * |Real.log (u i / a i)|) := by
    have hgeom23 : Summable (fun i : ℕ ↦ |Real.log (2 / 3 : ℝ)| * (2 / 3 : ℝ) ^ (i + 1)) := by
      have h0 : Summable (fun i : ℕ ↦ (2 / 3 : ℝ) ^ (i + 1)) := by
        have h_eq : (fun i : ℕ ↦ (2 / 3 : ℝ) ^ (i + 1)) = fun i ↦ (2 / 3 : ℝ) * (2 / 3 : ℝ) ^ i :=
          funext fun i ↦ pow_succ' _ i
        rw [h_eq]
        exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      exact h0.mul_left _
    refine Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (hu i).le (abs_nonneg _)) (fun i ↦ ?_)
      hgeom23
    have hdiv : u i / a i = (2 / 3 : ℝ) ^ (i + 1) := by
      dsimp only [a, u]
      rw [← div_pow]
      norm_num
    rw [hdiv, Real.log_pow, abs_mul, Nat.abs_cast]
    have h_two_pow : ((i + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (i + 1) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := i + 1)).le
    have hmul : u i * (((i + 1 : ℕ) : ℝ) * |Real.log (2 / 3 : ℝ)|) ≤
        u i * ((2 : ℝ) ^ (i + 1) * |Real.log (2 / 3 : ℝ)|) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_two_pow (abs_nonneg _)) (hu i).le
    refine hmul.trans_eq ?_
    calc
      u i * ((2 : ℝ) ^ (i + 1) * |Real.log (2 / 3 : ℝ)|)
        = |Real.log (2 / 3 : ℝ)| * ((1 / 3 : ℝ) ^ (i + 1) * (2 : ℝ) ^ (i + 1)) := by
            dsimp only [u]; ring
      _ = |Real.log (2 / 3 : ℝ)| * (2 / 3 : ℝ) ^ (i + 1) := by
            rw [← mul_pow]
            norm_num
  refine lt_of_le_of_ne (nat_diag_tprod_log_ineq ha has hu hus hlog) ?_
  intro heq
  have hconst := (nat_diag_tprod_log_eq_iff ha has hu hus hlog).mp heq.symm 0 1
  norm_num [a, u] at hconst

end NonvacuityWitness

end Papers.arxiv_2603_06241
