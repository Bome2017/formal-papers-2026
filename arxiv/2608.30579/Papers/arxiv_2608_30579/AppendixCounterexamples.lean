module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tong Ye, Liu-Quan Yao, Shuai Yuan, Guanghui Wang,
"A Finite-Entropy Criterion for the Entropic Conditional Central Limit Theorem",
arXiv:2608.30579 (v1), https://arxiv.org/abs/2608.30579.
Original paper copyright (c) 2026 Tong Ye, Liu-Quan Yao, Shuai Yuan, Guanghui Wang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by or affiliation with the original
authors or copyright holders is implied. See Papers/arxiv-2608.30579/README.md.
-/

public import Papers.arxiv_2608_30579.TailSecondMoment

import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Appendix A Discrepancy Counterexamples

Compiling counterexamples on canonical Borel probability laws demonstrating two discrepancies in
Appendix A (`\label{app:fisher-continuity}`) of `arXiv:2608.30579v1`, verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2608.30579».not_gaussianReal_abs_le_sq_bound`: shows that for
  $G_a \sim \mathcal{N}(0, a)$ with $a = 1/4$ and $R = 1/2$,
  $\mathbb{P}(|G_a| \le R) < 1 - a^2 / R^2 = 3/4$.
- `Papers.«arxiv-2608.30579».counterexample_appendix_eq_A7`: exhibits a centered
  square-integrable probability law $P_0 = \frac{1}{2}(\delta_{-1} + \delta_1)$,
  $a = 1/4 \in (0, 1)$, and $R = 1/2 > 0$ with $L_{P_0}(2R) = 1 > 0$ refuting the $1 - a^2 / R^2$
  factor in Eq. (`\label{A.7}`).
- `Papers.«arxiv-2608.30579».counterexample_appendix_tail_drop`: exhibits $P_0 = \delta_0$ and
  $a = 1/2 \in (0, 1)$ refuting Appendix A line 764 (where $L_{X_0}(0) = 0$ makes the right-hand
  side $0$ while the left-hand side $L_Z(R) > 0$ because the coefficient $2 e^{2t} L_{X_0}(0)$ omits
  the $+ 1$ summand).

## Source correspondence

- `finite_entropy_cclt_arxiv.tex` (`arXiv:2608.30579v1`):
  - Appendix A (`\label{app:fisher-continuity}`), Eq. (`\label{A.7}`) (lines 725–733) and
    lines 756–765.

See `README.md#formalization-notes` for full details and the repaired Eq. (A.7)
bound `Papers.«arxiv-2608.30579».tailSecondMoment_unconv_gaussianReal_le`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_30579

section AppendixCounterexamples

/-- **Appendix A Eq. (`\label{A.7}`) counterexample (Gaussian probability bound)**:
for `a = 1 / 4 ∈ (0, 1)` and `R = 1 / 2 > 0`,
`(gaussianReal 0 a).real {z | |z| ≤ R} < 1 - a^2 / R^2` (`≈ 0.6827 < 3/4`), refuting the
`1 - a^2 / R^2` Chebyshev exponent in Eq. (`\label{A.7}`) (whereas `1 - a / R^2 = 0` holds via
`tailSecondMoment_unconv_gaussianReal_le`). -/
theorem not_gaussianReal_abs_le_sq_bound :
    let a : ℝ := 1 / 4
    let R : ℝ := 1 / 2
    0 < a ∧ a < 1 ∧ 0 < R ∧
      (gaussianReal 0 a.toNNReal).real {z : ℝ | |z| ≤ R} < 1 - a ^ 2 / R ^ 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  set v : ℝ≥0 := (1 / 4 : ℝ).toNNReal
  have hv_ne : v ≠ 0 := (Real.toNNReal_pos.mpr (by norm_num)).ne'
  have hv_real : (v : ℝ) = 1 / 4 := Real.coe_toNNReal _ (by norm_num)
  have hS_eq : {z : ℝ | |z| ≤ (1 / 2 : ℝ)} = Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
    ext z; simp only [mem_ofPred_eq, mem_Icc, abs_le]; constructor <;> rintro ⟨h1, h2⟩ <;>
      exact ⟨by linarith, by linarith⟩
  have hint_on : IntegrableOn (gaussianPDFReal 0 v) (Set.Icc (-1 / 2 : ℝ) (1 / 2)) volume :=
    (Continuous.continuousOn (by
      have h : gaussianPDFReal 0 v = fun x : ℝ ↦
          (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-x ^ 2 / (2 * (v : ℝ))) := by
        ext x; rw [gaussianPDFReal_def]; simp
      rw [h]; fun_prop)).integrableOn_Icc
  have hreal_eq : (gaussianReal 0 v).real {z : ℝ | |z| ≤ (1 / 2 : ℝ)} =
      ∫ z in (-1 / 2 : ℝ)..(1 / 2), gaussianPDFReal 0 v z := by
    rw [hS_eq, Measure.real_def, gaussianReal_apply_eq_integral _ hv_ne,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun _ _ ↦
        gaussianPDFReal_nonneg _ _ _),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  have hle_pt (z : ℝ) : gaussianPDFReal 0 v z ≤
      (4 / 5 : ℝ) * (1 - 2 * z ^ 2 + 2 * z ^ 4) := by
    rw [gaussianPDFReal_def]
    dsimp only
    rw [sub_zero, hv_real]
    have hpi_gt : (5 / 4 : ℝ) ^ 2 < Real.pi / 2 := by linarith [Real.pi_gt_d2]
    have hsqrt_gt : (5 / 4 : ℝ) < Real.sqrt (2 * Real.pi * (1 / 4 : ℝ)) := by
      rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring]
      exact (Real.lt_sqrt (by positivity)).mpr hpi_gt
    have hinv_lt : (Real.sqrt (2 * Real.pi * (1 / 4 : ℝ)))⁻¹ ≤ 4 / 5 :=
      ((inv_lt_inv₀ (by linarith) (by positivity)).mpr hsqrt_gt).le.trans_eq (by norm_num)
    have hexp_le : Real.exp (-z ^ 2 / (2 * (1 / 4 : ℝ))) ≤ 1 - 2 * z ^ 2 + 2 * z ^ 4 := by
      have hw : 0 ≤ 2 * z ^ 2 := by positivity
      have habs := abs_one_sub_sub_exp_neg_le hw
      rw [show -z ^ 2 / (2 * (1 / 4 : ℝ)) = -(2 * z ^ 2) by ring]
      have hsub := (abs_le.mp habs).1
      linarith
    calc (Real.sqrt (2 * Real.pi * (1 / 4 : ℝ)))⁻¹ * Real.exp (-z ^ 2 / (2 * (1 / 4 : ℝ)))
        ≤ (4 / 5 : ℝ) * Real.exp (-z ^ 2 / (2 * (1 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_right hinv_lt (Real.exp_pos _).le
      _ ≤ (4 / 5 : ℝ) * (1 - 2 * z ^ 2 + 2 * z ^ 4) :=
          mul_le_mul_of_nonneg_left hexp_le (by norm_num)
  have hint1 : IntervalIntegrable (gaussianPDFReal 0 v) volume (-1 / 2) (1 / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    exact hint_on.mono_set Set.Ioc_subset_Icc_self
  have hint2 : IntervalIntegrable (fun z : ℝ ↦ (4 / 5 : ℝ) * (1 - 2 * z ^ 2 + 2 * z ^ 4)) volume
      (-1 / 2) (1 / 2) :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  have hmono := intervalIntegral.integral_mono_on (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2) hint1 hint2
    fun z _ ↦ hle_pt z
  have heval :
      ∫ z in (-1 / 2 : ℝ)..(1 / 2), (4 / 5 : ℝ) * (1 - 2 * z ^ 2 + 2 * z ^ 4) = 103 / 150 := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((Continuous.continuousOn (by fun_prop)).intervalIntegrable)
        ((Continuous.continuousOn (by fun_prop)).intervalIntegrable),
      intervalIntegral.integral_sub ((Continuous.continuousOn (by fun_prop)).intervalIntegrable)
        ((Continuous.continuousOn (by fun_prop)).intervalIntegrable),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_pow, integral_pow]
    norm_num
  rw [hreal_eq]
  linarith [show (103 / 150 : ℝ) < 1 - (1 / 4 : ℝ) ^ 2 / (1 / 2 : ℝ) ^ 2 by norm_num]

/-- **Appendix A Eq. (`\label{A.7}`) full inequality counterexample**:
there exist a centered square-integrable probability law `P₀` (`(1/2)(δ_{-1} + δ_1)`), `a ∈ (0, 1)`,
and `R > 0` with `0 < tailSecondMoment P₀ (2 * R)` such that
`tailSecondMoment P₀ (2 * R) * (gaussianReal 0 a.toNNReal).real {z | |z| ≤ R} <
  tailSecondMoment P₀ (2 * R) * (1 - a ^ 2 / R ^ 2)`. -/
theorem counterexample_appendix_eq_A7 :
    ∃ (P₀ : Measure ℝ) (_ : IsProbabilityMeasure P₀), MemLp id 2 P₀ ∧ (∫ x, x ∂P₀ = 0) ∧
      ∃ a R : ℝ, 0 < a ∧ a < 1 ∧ 0 < R ∧ 0 < tailSecondMoment P₀ (2 * R) ∧
        tailSecondMoment P₀ (2 * R) * (gaussianReal 0 a.toNNReal).real {z : ℝ | |z| ≤ R} <
          tailSecondMoment P₀ (2 * R) * (1 - a ^ 2 / R ^ 2) := by
  let P₀ : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac (-1) + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
  have _ : IsProbabilityMeasure P₀ := ⟨by simp [P₀, ENNReal.inv_two_add_inv_two]⟩
  have h2 : MemLp id 2 P₀ := by
    refine MemLp.of_bound aestronglyMeasurable_id 1 (ae_iff.mpr ?_)
    simp [P₀]
  have hmean : ∫ x, x ∂P₀ = 0 := by
    have hint1 : Integrable (fun x : ℝ ↦ x) ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1)) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    have hint2 : Integrable (fun x : ℝ ↦ x) ((1 / 2 : ℝ≥0∞) • Measure.dirac 1) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    rw [show P₀ = (1 / 2 : ℝ≥0∞) • Measure.dirac (-1) + (1 / 2 : ℝ≥0∞) • Measure.dirac 1 from rfl,
      integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    norm_num
  obtain ⟨ha0, ha1, hR0, hlt⟩ := not_gaussianReal_abs_le_sq_bound
  have hL : tailSecondMoment P₀ (2 * (1 / 2 : ℝ)) = 1 := by
    rw [tailSecondMoment_def, hmean]
    simp only [sub_zero, show 2 * (1 / 2 : ℝ) = 1 by norm_num]
    have hint1 : Integrable (fun x : ℝ ↦ x ^ 2)
        (((1 / 2 : ℝ≥0∞) • Measure.dirac (-1)).restrict {x : ℝ | 1 ≤ |x|}) := by
      rw [Measure.restrict_smul]
      exact (integrable_dirac (by simp)).restrict.smul_measure (by simp)
    have hint2 : Integrable (fun x : ℝ ↦ x ^ 2)
        (((1 / 2 : ℝ≥0∞) • Measure.dirac 1).restrict {x : ℝ | 1 ≤ |x|}) := by
      rw [Measure.restrict_smul]
      exact (integrable_dirac (by simp)).restrict.smul_measure (by simp)
    rw [show P₀ = (1 / 2 : ℝ≥0∞) • Measure.dirac (-1) + (1 / 2 : ℝ≥0∞) • Measure.dirac 1 from rfl,
      Measure.restrict_add, integral_add_measure hint1 hint2,
      Measure.restrict_smul, Measure.restrict_smul, integral_smul_measure, integral_smul_measure,
      setIntegral_dirac, setIntegral_dirac]
    have hmem1 : (-1 : ℝ) ∈ {x : ℝ | (1 : ℝ) ≤ |x|} := by norm_num
    have hmem2 : (1 : ℝ) ∈ {x : ℝ | (1 : ℝ) ≤ |x|} := by norm_num
    simp [hmem1, hmem2]
    norm_num
  refine ⟨P₀, inferInstance, h2, hmean, 1 / 4, 1 / 2, ha0, ha1, hR0, ?_, ?_⟩
  · rw [hL]; exact one_pos
  · rw [hL, one_mul, one_mul]; exact hlt

/-- **Appendix A line 764 counterexample**:
for `X₀ = Measure.dirac 0` (so `𝔼[X₀] = 0` and `L_{X₀}(0) = L_{X₀}(r) = 0`) and
`a = 1 / 2 ∈ (0, 1)`, both `L_Z(R) > 0` and `2 e^{2t} L_{\hat G_{a/2}}(r) > 0` while the
right-hand side of Appendix A line 764
(`e^{2t}(a + 2) L_{X₀}(r) + 2 e^{2t} L_{X₀}(0) L_{\hat G_{a/2}}(r)`) equals `0` because the
coefficient `L_{X₀}(0)` omits the `+ 1` summand (`2 e^{2t} L_{\hat G_{a/2}}(r)`). -/
theorem counterexample_appendix_tail_drop :
    let P₀ : Measure ℝ := Measure.dirac 0
    let a : ℝ := 1 / 2
    let t : ℝ := -Real.log (1 - a / 2) / 2
    let R : ℝ := 2 * Real.exp t + 1
    let r : ℝ := R * Real.exp (-t) / 2
    let Z_law : Measure ℝ := (P₀ ∗ gaussianReal 0 (a / 2).toNNReal).map (Real.exp t * ·)
    0 < tailSecondMoment Z_law R ∧
      0 < 2 * Real.exp (2 * t) * tailSecondMoment (gaussianReal 0 (a / 2).toNNReal) r ∧
      Real.exp (2 * t) * (a + 2) * tailSecondMoment P₀ r +
        2 * Real.exp (2 * t) * tailSecondMoment P₀ 0 *
          tailSecondMoment (gaussianReal 0 (a / 2).toNNReal) r = 0 := by
  intro P₀ a t R r Z_law
  have hdirac_tsm (R' : ℝ) : tailSecondMoment P₀ R' = 0 := by
    rw [tailSecondMoment_def]
    simp only [P₀, integral_dirac, sub_zero, setIntegral_dirac]
    split_ifs <;> norm_num
  have hgaussian_tsm_pos {v : ℝ≥0} (hv : v ≠ 0) {R' : ℝ} (hR' : 0 < R') :
      0 < tailSecondMoment (gaussianReal 0 v) R' := by
    rw [tailSecondMoment_def, integral_id_gaussianReal]
    simp only [sub_zero]
    have hsub : Set.Icc R' (R' + 1) ⊆ {x : ℝ | R' ≤ |x|} := fun x hx ↦
      hx.1.trans (le_abs_self x)
    have hint_univ : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 v) :=
      (memLp_id_gaussianReal 2).integrable_sq
    have hmono := setIntegral_mono_set hint_univ.integrableOn (ae_of_all _ fun _ ↦ sq_nonneg _)
      (Eventually.of_forall hsub)
    refine lt_of_lt_of_le ?_ hmono
    rw [← integral_indicator measurableSet_Icc, integral_gaussianReal_eq_integral_smul hv]
    have hind_eq : (fun x : ℝ ↦ gaussianPDFReal 0 v x •
          (Set.Icc R' (R' + 1)).indicator (fun y : ℝ ↦ y ^ 2) x) =
        (Set.Icc R' (R' + 1)).indicator (fun y : ℝ ↦ gaussianPDFReal 0 v y * y ^ 2) := by
      ext x; by_cases hx : x ∈ Set.Icc R' (R' + 1) <;> simp [hx]
    rw [hind_eq, integral_indicator measurableSet_Icc]
    have hc : 0 < gaussianPDFReal 0 v (R' + 1) * R' ^ 2 :=
      mul_pos (gaussianPDFReal_pos 0 v (R' + 1) hv) (sq_pos_of_pos hR')
    have hpdf_mono (x : ℝ) (hx : x ∈ Set.Icc R' (R' + 1)) :
        gaussianPDFReal 0 v (R' + 1) * R' ^ 2 ≤ gaussianPDFReal 0 v x * x ^ 2 := by
      have h1 : R' ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hR'.le hx.1 2
      have h2' : gaussianPDFReal 0 v (R' + 1) ≤ gaussianPDFReal 0 v x := by
        rw [gaussianPDFReal_def]
        dsimp only
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
        refine div_le_div_of_nonneg_right (neg_le_neg ?_) (by positivity)
        simpa only [sub_zero] using pow_le_pow_left₀ (by linarith [hx.1]) hx.2 2
      exact mul_le_mul h2' h1 (sq_nonneg R') (gaussianPDFReal_nonneg _ _ _)
    have hint_Icc : IntegrableOn (fun x ↦ gaussianPDFReal 0 v x * x ^ 2)
        (Set.Icc R' (R' + 1)) volume :=
      (Continuous.continuousOn (by unfold gaussianPDFReal; fun_prop)).integrableOn_Icc
    have hset := setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne)) hint_Icc
      measurableSet_Icc hpdf_mono
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
      show R' + 1 - R' = 1 by ring, ENNReal.ofReal_one, ENNReal.toReal_one, one_mul] at hset
    exact hc.trans_le hset
  have hv1 : (a / 2 : ℝ).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (by positivity)).ne'
  let s_exp : ℝ≥0 := ⟨Real.exp t ^ 2, sq_nonneg _⟩
  have hZ_eq : Z_law = gaussianReal 0 (s_exp * (a / 2).toNNReal) := by
    dsimp only [Z_law, P₀]
    rw [Measure.dirac_conv, gaussianReal_map_const_add, add_zero, gaussianReal_map_const_mul,
      mul_zero]; rfl
  have hvZ : s_exp * (a / 2).toNNReal ≠ 0 := by
    apply mul_ne_zero
    · exact ne_of_gt (Subtype.mk_lt_mk.mpr (sq_pos_of_pos (Real.exp_pos t)))
    · exact hv1
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [hZ_eq]; exact hgaussian_tsm_pos hvZ hR_pos
  · exact mul_pos (by positivity) (hgaussian_tsm_pos hv1 hr_pos)
  · rw [hdirac_tsm r, hdirac_tsm 0]; ring

end AppendixCounterexamples

end Papers.arxiv_2608_30579
