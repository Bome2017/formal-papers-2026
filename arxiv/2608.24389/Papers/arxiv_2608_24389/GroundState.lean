module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof Bogdan, Bartłomiej Dyda, Antoni
   Szczukiewicz, "Critical fractional Hardy inequalities", arXiv:2608.24389v1,
   https://arxiv.org/abs/2608.24389v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Krzysztof Bogdan, Bartłomiej Dyda, and Antoni
Szczukiewicz, "Critical fractional Hardy inequalities", arXiv:2608.24389 (2026),
https://arxiv.org/abs/2608.24389. Original paper copyright (c) 2026 Krzysztof Bogdan, Bartłomiej
Dyda, and Antoni Szczukiewicz, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2608.24389/README.md.
-/

public import Papers.arxiv_2608_24389.Preliminaries
public import Papers.arxiv_2608_24389.Constants

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Ground State Representation and General Hardy Inequalities

Formalization of Section 4.1 integrability and ground-state kernel identities
(Lemmas `\label{lemma: calkowalnosc h}` and `\label{lemma: rownosc Kw}`), Theorem 3.1
(`\label{theorem: Hardy Identity}`, ground state representation via Doob conditioning and
monotone approximation), and Corollary 3.2 (`\label{c.Hip}`, general and critical Hardy
inequalities) from Bogdan, Dyda, and Szczukiewicz (*Critical fractional Hardy inequalities*,
`arXiv:2608.24389`).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2608.24389»`:

- **Weighted `L^p(|x|^{-α} dx)` helpers**: `memLp_weightMeasure_iff_integrable`,
  `memLp_weightMeasure_of_integrable`, `integrable_abs_rpow_mul_rpow_neg_of_memLp`,
  `integrableOn_Ioi_abs_rpow_mul_rpow_neg_of_memLp`,
  `integrableOn_Iio_abs_rpow_mul_rpow_neg_of_memLp`,
  `integrable_abs_rpow_mul_hardyWeight_of_memLp`, and `integral_abs_rpow_mul_hardyWeight`.
- **Lemma 4.5 (`\label{lemma: calkowalnosc h}`)**:
  `integrable_groundStateBase_diff_mul_kernel`,
  `exists_integral_abs_groundStateBase_diff_mul_kernel_le`,
  `integrable_doob_prod_of_isMuBoundedKernel`, and `lintegral_doob_abs_lt_top`.
- **Lemma 4.6 (`\label{lemma: rownosc Kw}`)**:
  `integral_groundStateBase_sub_mul_kernel`.
- **Ground state representation (Theorem 3.1, `\label{theorem: Hardy Identity}`)**:
  `groundStateRemainder`, `groundStateRemainder_def`, and `ground_state_representation`.
- **General Hardy inequalities (Corollary 3.2, `\label{c.Hip}`)**:
  `hardy_inequality_of_memLp`, `crit_hardy_inequality_of_memLp`,
  `isHardyWeight_hardyWeight`, and `isHardyWeight_critHardyWeight`.

## Source correspondence

- `cHi-3-arXiv.tex` (`arXiv:2608.24389`):
  - Section 3 (`\label{theorem: Hardy Identity}`, `\label{c.Hip}`, lines 498–526):
    `groundStateRemainder`, `ground_state_representation`, `hardy_inequality_of_memLp`,
    `crit_hardy_inequality_of_memLp`, `isHardyWeight_hardyWeight`,
    `isHardyWeight_critHardyWeight`.
  - Section 4.1 (Lemmas `\label{lemma: calkowalnosc h}`, `\label{lemma: rownosc Kw}`, and
    Proof of Theorem `\label{theorem: Hardy Identity}`, lines 885–1013):
    `integrable_groundStateBase_diff_mul_kernel`,
    `exists_integral_abs_groundStateBase_diff_mul_kernel_le`,
    `integrable_doob_prod_of_isMuBoundedKernel`, `lintegral_doob_abs_lt_top`,
    `integral_groundStateBase_sub_mul_kernel`, `ground_state_representation`.
-/

@[expose] public section

namespace Papers.arxiv_2608_24389

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

/-! ### Weighted `L^p(|x|^{-α} dx)` helpers -/

private lemma integral_eq_add_Ioi_Iio {f : ℝ → ℝ} (hf : Integrable f volume) :
    ∫ x, f x = (∫ x in Ioi (0 : ℝ), f x) + ∫ x in Iio (0 : ℝ), f x := by
  rw [← integral_add_compl measurableSet_Ioi hf, compl_Ioi, setIntegral_congr_set Iio_ae_eq_Iic]

/-- Equivalence between `MemLp u (ENNReal.ofReal p) (weightMeasure α)` and Lebesgue integrability
of `x ↦ |u x| ^ p * |x| ^ (-α)` for measurable `u` and `0 < p`. -/
theorem memLp_weightMeasure_iff_integrable {α p : ℝ} (hp : 0 < p) {u : ℝ → ℝ}
    (hu_meas : Measurable u) :
    MemLp u (ENNReal.ofReal p) (weightMeasure α) ↔
      Integrable (fun x ↦ |u x| ^ p * |x| ^ (-α)) volume := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hprod_meas : Measurable (fun x : ℝ ↦ |u x| ^ p * |x| ^ (-α)) :=
    ((continuous_abs.measurable.comp hu_meas).pow_const p).mul
      (continuous_abs.measurable.pow_const (-α))
  have hdens_meas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (|x| ^ (-α))) :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.pow_const (-α))
  have hlint : ∫⁻ x, ‖u x‖ₑ ^ (ENNReal.ofReal p).toReal ∂(weightMeasure α) =
      ∫⁻ x, ‖|u x| ^ p * |x| ^ (-α)‖ₑ ∂volume := by
    rw [weightMeasure_def, lintegral_withDensity_eq_lintegral_mul _ hdens_meas
      (hu_meas.eNorm.pow_const _), ENNReal.toReal_ofReal hp.le]
    refine lintegral_congr fun x ↦ ?_
    rw [Pi.mul_apply, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
        (Real.rpow_nonneg (abs_nonneg _) (-α))),
      ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) p),
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le, mul_comm]
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 ENNReal.ofReal_ne_top
    hu_meas.aestronglyMeasurable, hlint]
  exact ⟨fun h ↦ ⟨hprod_meas.aestronglyMeasurable, h⟩, fun h ↦ h.2⟩

/-- Membership in `L^p(weightMeasure α)` from integrability of `|u x| ^ p * |x| ^ (-α)`. -/
theorem memLp_weightMeasure_of_integrable {α p : ℝ} (hp : 0 < p) {u : ℝ → ℝ}
    (hu_meas : Measurable u) (hint : Integrable (fun x ↦ |u x| ^ p * |x| ^ (-α)) volume) :
    MemLp u (ENNReal.ofReal p) (weightMeasure α) :=
  (memLp_weightMeasure_iff_integrable hp hu_meas).mpr hint

/-- Every measurable `u ∈ L^p(weightMeasure α)` satisfies
`Integrable (fun x ↦ |u x| ^ p * |x| ^ (-α)) volume`. -/
theorem integrable_abs_rpow_mul_rpow_neg_of_memLp {α p : ℝ} (hp : 0 < p) {u : ℝ → ℝ}
    (hu_meas : Measurable u) (hu : MemLp u (ENNReal.ofReal p) (weightMeasure α)) :
    Integrable (fun x ↦ |u x| ^ p * |x| ^ (-α)) volume :=
  (memLp_weightMeasure_iff_integrable hp hu_meas).mp hu

/-- Half-line integrability on `(0, ∞)` of `|u x| ^ p * |x| ^ (-α)` for
`u ∈ L^p(weightMeasure α)`. -/
theorem integrableOn_Ioi_abs_rpow_mul_rpow_neg_of_memLp {α p : ℝ} (hp : 0 < p) {u : ℝ → ℝ}
    (hu_meas : Measurable u) (hu : MemLp u (ENNReal.ofReal p) (weightMeasure α)) :
    IntegrableOn (fun x ↦ |u x| ^ p * |x| ^ (-α)) (Ioi (0 : ℝ)) volume :=
  (integrable_abs_rpow_mul_rpow_neg_of_memLp hp hu_meas hu).integrableOn

/-- Half-line integrability on `(-∞, 0)` of `|u x| ^ p * |x| ^ (-α)` for
`u ∈ L^p(weightMeasure α)`. -/
theorem integrableOn_Iio_abs_rpow_mul_rpow_neg_of_memLp {α p : ℝ} (hp : 0 < p) {u : ℝ → ℝ}
    (hu_meas : Measurable u) (hu : MemLp u (ENNReal.ofReal p) (weightMeasure α)) :
    IntegrableOn (fun x ↦ |u x| ^ p * |x| ^ (-α)) (Iio (0 : ℝ)) volume :=
  (integrable_abs_rpow_mul_rpow_neg_of_memLp hp hu_meas hu).integrableOn

/-- Every measurable `u ∈ L^p(weightMeasure α)` satisfies
`Integrable (fun x ↦ |u x| ^ p * hardyWeight α k p s β x) volume`. -/
theorem integrable_abs_rpow_mul_hardyWeight_of_memLp {α p s β : ℝ} {k : ℝ → ℝ → ℝ≥0∞}
    (hp : 0 < p) {u : ℝ → ℝ} (hu_meas : Measurable u)
    (hu : MemLp u (ENNReal.ofReal p) (weightMeasure α)) :
    Integrable (fun x ↦ |u x| ^ p * hardyWeight α k p s β x) volume := by
  let M : ℝ := max |coeffPlus α k p s β| |coeffMinus α k p s β|
  have hint := (integrable_abs_rpow_mul_rpow_neg_of_memLp hp hu_meas hu).const_mul M
  have hmeas : Measurable (fun x ↦ |u x| ^ p * hardyWeight α k p s β x) :=
    ((continuous_abs.measurable.comp hu_meas).pow_const p).mul (measurable_hardyWeight α k p s β)
  refine hint.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have hnn : 0 ≤ |u x| ^ p * |x| ^ (-α) :=
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (Real.rpow_nonneg (abs_nonneg _) (-α))
  rw [Real.norm_eq_abs, hardyWeight_def, ← mul_assoc, abs_mul, abs_of_nonneg hnn, mul_comm M]
  refine mul_le_mul_of_nonneg_left ?_ hnn
  split_ifs
  · exact le_max_left _ _
  · exact le_max_right _ _
  · rw [abs_zero]; exact le_trans (abs_nonneg _) (le_max_left _ _)

/-- Splitting formula for `∫ x, |u x| ^ p * hardyWeight α k p s β x` into positive and negative
half-line integrals weighted by `coeffPlus` and `coeffMinus`. -/
theorem integral_abs_rpow_mul_hardyWeight {α p s β : ℝ} {k : ℝ → ℝ → ℝ≥0∞}
    (hp : 0 < p) {u : ℝ → ℝ} (hu_meas : Measurable u)
    (hu : MemLp u (ENNReal.ofReal p) (weightMeasure α)) :
    ∫ x, |u x| ^ p * hardyWeight α k p s β x =
      coeffPlus α k p s β * (∫ x in Ioi (0 : ℝ), |u x| ^ p * |x| ^ (-α)) +
        coeffMinus α k p s β * (∫ x in Iio (0 : ℝ), |u x| ^ p * |x| ^ (-α)) := by
  rw [integral_eq_add_Ioi_Iio (integrable_abs_rpow_mul_hardyWeight_of_memLp hp hu_meas hu)]
  congr 1
  · rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [hardyWeight_of_pos _ _ _ _ _ hx, abs_of_pos hx]; ring
  · rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Iio fun x hx ↦ ?_
    rw [hardyWeight_of_neg _ _ _ _ _ hx, abs_of_neg hx]; ring

/-! ### Lemma 4.5 (`lemma: calkowalnosc h`): integrability of Doob difference terms -/

private lemma isMuBoundedKernel_ne_top_of_left_ne_zero {α : ℝ} {k : ℝ → ℝ → ℝ≥0∞}
    [IsMuBoundedKernel α k] {x : ℝ} (hx : x ≠ 0) (y : ℝ) : k x y ≠ ⊤ := by
  obtain ⟨c, _, hbd⟩ := IsMuBoundedKernel.bound_mu (α := α) (k := k)
  have hm : 0 < max |x| |y| := lt_of_lt_of_le (abs_pos.mpr hx) (le_max_left _ _)
  refine ne_top_of_le_ne_top ?_ (hbd x y)
  rw [muAlpha_def, ENNReal.ofReal_rpow_of_pos hm]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

private lemma isMuBoundedKernel_toReal_le {α : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsMuBoundedKernel α k] :
    ∃ c : ℝ, 0 < c ∧ ∀ {x : ℝ}, x ≠ 0 → ∀ y : ℝ,
      (k x y).toReal ≤ c * (max |x| |y|) ^ (-α - 1) := by
  obtain ⟨c, hc, hbd⟩ := IsMuBoundedKernel.bound_mu (α := α) (k := k)
  refine ⟨c, hc, fun {x} hx y ↦ ?_⟩
  have hm : 0 < max |x| |y| := lt_of_lt_of_le (abs_pos.mpr hx) (le_max_left _ _)
  have h := hbd x y; rw [muAlpha_def, ENNReal.ofReal_rpow_of_pos hm] at h
  simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hm.le _)] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) h

private noncomputable def domMuIntegrand (α ρ t : ℝ) : ℝ :=
  (1 + |t| ^ ρ) * (max 1 |t|) ^ (-α - 1)

private lemma integrable_domMuIntegrand {α ρ : ℝ} (hα₀ : 0 < α) (hρ₁ : -1 < ρ) (hρα : ρ < α) :
    Integrable (domMuIntegrand α ρ) volume := by
  have hIoi : IntegrableOn (domMuIntegrand α ρ) (Ioi (0 : ℝ)) volume := by
    rw [(Ioc_union_Ioi_eq_Ioi zero_le_one).symm]
    refine IntegrableOn.union ?_ ?_
    · have h1 : IntegrableOn (fun t : ℝ ↦ 1 + t ^ ρ) (Ioc (0 : ℝ) 1) volume :=
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)).add
          (intervalIntegral.intervalIntegrable_rpow' hρ₁).1
      exact h1.congr_fun
        (fun t ht ↦ by simp [domMuIntegrand, abs_of_pos ht.1, max_eq_left ht.2])
        measurableSet_Ioc
    · have h2 : IntegrableOn (fun t : ℝ ↦ t ^ (-α - 1) + t ^ (ρ - α - 1))
          (Ioi (1 : ℝ)) volume :=
        (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).add
          (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one)
      refine h2.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
      have ht0 : 0 < t := zero_lt_one.trans ht
      simp only [domMuIntegrand, abs_of_pos ht0, max_eq_right ht.le, add_mul, one_mul]
      rw [← Real.rpow_add ht0]; ring_nf
  have hIic : IntegrableOn (domMuIntegrand α ρ) (Iic (0 : ℝ)) volume := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding (fun x : ℝ ↦ -x) := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    have hcomp : (domMuIntegrand α ρ ∘ fun x : ℝ ↦ -x) = domMuIntegrand α ρ := by
      ext t; simp [domMuIntegrand]
    rw [hcomp, neg_preimage, neg_Iic, neg_zero]
    exact hIoi.congr_set_ae Ioi_ae_eq_Ici.symm
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

private lemma scaled_domMuIntegrand_eq {α ρ x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    (|x| ^ ρ + |y| ^ ρ) * (max |x| |y|) ^ (-α - 1) =
      |x| ^ (ρ - α - 1) * domMuIntegrand α ρ (|x|⁻¹ * y) := by
  have hx0 : 0 < |x| := abs_pos.mpr hx
  have hinv : 0 < |x|⁻¹ := inv_pos.mpr hx0
  have hmax : max 1 (|x|⁻¹ * |y|) = |x|⁻¹ * max |x| |y| := by
    rw [mul_max_of_nonneg _ _ hinv.le, inv_mul_cancel₀ hx0.ne']
  have h1 : 1 + (|x|⁻¹ * |y|) ^ ρ = |x| ^ (-ρ) * (|x| ^ ρ + |y| ^ ρ) := by
    rw [Real.mul_rpow hinv.le (abs_nonneg y), Real.inv_rpow hx0.le, ← Real.rpow_neg hx0.le,
      mul_add, ← Real.rpow_add hx0, neg_add_cancel, Real.rpow_zero]
  have h2 : (|x|⁻¹ * max |x| |y|) ^ (-α - 1) = |x| ^ (α + 1) * (max |x| |y|) ^ (-α - 1) := by
    rw [Real.mul_rpow hinv.le (le_trans hx0.le (le_max_left _ _)), Real.inv_rpow hx0.le,
      ← Real.rpow_neg hx0.le, show -(-α - 1) = α + 1 by ring]
  have hpow : |x| ^ (ρ - α - 1) * |x| ^ (-ρ) * |x| ^ (α + 1) = 1 := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, show ρ - α - 1 + -ρ + (α + 1) = 0 by ring,
      Real.rpow_zero]
  simp only [domMuIntegrand, abs_mul, abs_of_pos hinv, hmax, h1, h2]
  linear_combination ((|x| ^ ρ + |y| ^ ρ) * (max |x| |y|) ^ (-α - 1)) * hpow.symm

private lemma integrable_scaled_domMu {α ρ x : ℝ} (hα₀ : 0 < α) (hρ₁ : -1 < ρ) (hρα : ρ < α)
    (hx : x ≠ 0) :
    Integrable (fun y : ℝ ↦ (|x| ^ ρ + |y| ^ ρ) * (max |x| |y|) ^ (-α - 1)) volume :=
  (((integrable_domMuIntegrand hα₀ hρ₁ hρα).comp_mul_left'
    (inv_ne_zero (abs_pos.mpr hx).ne')).const_mul (|x| ^ (ρ - α - 1))).congr
    (ae_of_all _ fun y ↦ (scaled_domMuIntegrand_eq hx y).symm)

private lemma integral_scaled_domMu {α ρ x : ℝ} (hx : x ≠ 0) :
    ∫ y : ℝ, (|x| ^ ρ + |y| ^ ρ) * (max |x| |y|) ^ (-α - 1) =
      |x| ^ (ρ - α) * ∫ t : ℝ, domMuIntegrand α ρ t := by
  have hx0 : 0 < |x| := abs_pos.mpr hx
  simp_rw [scaled_domMuIntegrand_eq hx]
  rw [integral_const_mul, Measure.integral_comp_mul_left (domMuIntegrand α ρ) |x|⁻¹,
    inv_inv, abs_of_pos hx0, smul_eq_mul, ← mul_assoc,
    ← Real.rpow_add_one hx0.ne' (ρ - α - 1), show ρ - α - 1 + 1 = ρ - α by ring]

private lemma groundStateBase_le_max_mul_abs_rpow (ρ r y : ℝ) :
    groundStateBase ρ r y ≤ max 1 r * |y| ^ ρ := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [groundStateBase_of_neg ρ r hy, abs_of_neg hy]
    exact mul_le_mul_of_nonneg_right (le_max_right 1 r) (Real.rpow_nonneg (neg_pos.mpr hy).le ρ)
  · rw [groundStateBase_zero]
    exact mul_nonneg (le_trans zero_le_one (le_max_left 1 r)) (Real.rpow_nonneg (abs_nonneg 0) ρ)
  · rw [groundStateBase_of_pos ρ r hy, abs_of_pos hy]
    simpa using mul_le_mul_of_nonneg_right (le_max_left 1 r) (Real.rpow_nonneg hy.le ρ)

private lemma min_mul_abs_rpow_le_groundStateBase (ρ r : ℝ) {x : ℝ} (hx : x ≠ 0) :
    min 1 r * |x| ^ ρ ≤ groundStateBase ρ r x := by
  rcases hx.lt_or_gt with hx' | hx'
  · rw [groundStateBase_of_neg ρ r hx', abs_of_neg hx']
    exact mul_le_mul_of_nonneg_right (min_le_right 1 r) (Real.rpow_nonneg (neg_pos.mpr hx').le ρ)
  · rw [groundStateBase_of_pos ρ r hx', abs_of_pos hx']
    simpa using mul_le_mul_of_nonneg_right (min_le_left 1 r) (Real.rpow_nonneg hx'.le ρ)

private lemma abs_groundStateBase_diff_mul_le {α ρ r c : ℝ} {k : ℝ → ℝ → ℝ≥0∞}
    (hbd : ∀ {x : ℝ}, x ≠ 0 → ∀ y : ℝ, (k x y).toReal ≤ c * (max |x| |y|) ^ (-α - 1))
    (hr : 0 < r) {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    |groundStateBase ρ r x - groundStateBase ρ r y| * (k x y).toReal ≤
      c * max 1 r * ((|x| ^ ρ + |y| ^ ρ) * (max |x| |y|) ^ (-α - 1)) := by
  have hdiff : |groundStateBase ρ r x - groundStateBase ρ r y| ≤
      max 1 r * (|x| ^ ρ + |y| ^ ρ) := by
    calc |groundStateBase ρ r x - groundStateBase ρ r y|
        ≤ |groundStateBase ρ r x| + |groundStateBase ρ r y| := abs_sub _ _
      _ = groundStateBase ρ r x + groundStateBase ρ r y := by
          rw [abs_of_nonneg (groundStateBase_nonneg ρ hr.le x),
            abs_of_nonneg (groundStateBase_nonneg ρ hr.le y)]
      _ ≤ max 1 r * |x| ^ ρ + max 1 r * |y| ^ ρ :=
          add_le_add (groundStateBase_le_max_mul_abs_rpow ρ r x)
            (groundStateBase_le_max_mul_abs_rpow ρ r y)
      _ = max 1 r * (|x| ^ ρ + |y| ^ ρ) := (mul_add _ _ _).symm
  calc |groundStateBase ρ r x - groundStateBase ρ r y| * (k x y).toReal
      ≤ (max 1 r * (|x| ^ ρ + |y| ^ ρ)) * (c * (max |x| |y|) ^ (-α - 1)) :=
        mul_le_mul hdiff (hbd hx y) ENNReal.toReal_nonneg
          (mul_nonneg (le_trans zero_le_one (le_max_left 1 r))
            (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)))
    _ = c * max 1 r * ((|x| ^ ρ + |y| ^ ρ) * (max |x| |y|) ^ (-α - 1)) := by ring

/-- For `k ∈ K_\alpha^0`, `0 < α`, `-1 < ρ < α`, `0 < r`, and `x ≠ 0`,
`y ↦ (h_{ρ, r}(x) - h_{ρ, r}(y)) * (k x y).toReal` is Lebesgue integrable on `ℝ`. -/
theorem integrable_groundStateBase_diff_mul_kernel {α ρ r : ℝ} {k : ℝ → ℝ → ℝ≥0∞}
    [IsMuBoundedKernel α k] (hα₀ : 0 < α) (hρ₁ : -1 < ρ) (hρα : ρ < α)
    (hr : 0 < r) {x : ℝ} (hx : x ≠ 0) :
    Integrable (fun y ↦ (groundStateBase ρ r x - groundStateBase ρ r y) * (k x y).toReal)
      volume := by
  obtain ⟨c, _, hbd⟩ := isMuBoundedKernel_toReal_le (α := α) (k := k)
  have hmeas : Measurable
      (fun y ↦ (groundStateBase ρ r x - groundStateBase ρ r y) * (k x y).toReal) :=
    (measurable_const.sub (measurable_groundStateBase ρ r)).mul
      (ENNReal.measurable_toReal.comp (IsHomogKernel.measurable_right (α := α) (k := k) x))
  refine ((integrable_scaled_domMu hα₀ hρ₁ hρα hx).const_mul (c * max 1 r)).mono'
    hmeas.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact abs_groundStateBase_diff_mul_le hbd hr hx y

/-- Uniform slice bound: for `k ∈ K_\alpha^0`, `0 < α`, `-1 < ρ < α`, and `0 < r`, there exists
`C > 0` such that `∫ y, |h_{ρ, r}(x) - h_{ρ, r}(y)| * (k x y).toReal ≤ C * |x| ^ (ρ - α)` for
all `x ≠ 0`. -/
theorem exists_integral_abs_groundStateBase_diff_mul_kernel_le {α ρ r : ℝ} {k : ℝ → ℝ → ℝ≥0∞}
    [IsMuBoundedKernel α k] (hα₀ : 0 < α) (hρ₁ : -1 < ρ) (hρα : ρ < α) (hr : 0 < r) :
    ∃ C > 0, ∀ x ≠ 0,
      ∫ y, |groundStateBase ρ r x - groundStateBase ρ r y| * (k x y).toReal ≤
        C * |x| ^ (ρ - α) := by
  obtain ⟨c, hc, hbd⟩ := isMuBoundedKernel_toReal_le (α := α) (k := k)
  let I : ℝ := ∫ t : ℝ, domMuIntegrand α ρ t
  have hI_nonneg : 0 ≤ I := integral_nonneg fun t ↦
    mul_nonneg (add_nonneg zero_le_one (Real.rpow_nonneg (abs_nonneg _) _))
      (Real.rpow_nonneg (le_trans zero_le_one (le_max_left 1 |t|)) _)
  refine ⟨c * max 1 r * I + 1, by positivity, fun x hx ↦ ?_⟩
  have hint_abs : Integrable
      (fun y ↦ |groundStateBase ρ r x - groundStateBase ρ r y| * (k x y).toReal) volume :=
    (integrable_groundStateBase_diff_mul_kernel (k := k) hα₀ hρ₁ hρα hr hx).norm.congr
      (ae_of_all _ fun y ↦ by
        dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg])
  have hle := integral_mono hint_abs
    ((integrable_scaled_domMu hα₀ hρ₁ hρα hx).const_mul (c * max 1 r))
    (abs_groundStateBase_diff_mul_le hbd hr hx)
  rw [integral_const_mul, integral_scaled_domMu hx] at hle
  have hpos : 0 ≤ |x| ^ (ρ - α) := Real.rpow_nonneg (abs_nonneg x) _
  calc ∫ y, |groundStateBase ρ r x - groundStateBase ρ r y| * (k x y).toReal
      ≤ c * max 1 r * I * |x| ^ (ρ - α) := by linarith
    _ ≤ (c * max 1 r * I + 1) * |x| ^ (ρ - α) := by nlinarith

/-- Product Bochner integrability of the Doob difference kernel integrand: for `k ∈ K_\alpha^0`,
`0 < α`, `1 < p`, `-1 < ρ < α`, `0 < r`, and measurable `u ∈ L^p(weightMeasure α)`,
`(x, y) ↦ (|u x| ^ p / h_{ρ, r}(x)) * (h_{ρ, r}(x) - h_{ρ, r}(y)) * (k x y).toReal` is
integrable on `ℝ × ℝ`. -/
theorem integrable_doob_prod_of_isMuBoundedKernel {α p ρ r : ℝ} {k : ℝ → ℝ → ℝ≥0∞}
    [IsMuBoundedKernel α k] (hα₀ : 0 < α) (hp : 1 < p) (hρ₁ : -1 < ρ) (hρα : ρ < α)
    (hr : 0 < r) {u : ℝ → ℝ} (hu_meas : Measurable u)
    (hu : MemLp u (ENNReal.ofReal p) (weightMeasure α)) :
    Integrable (fun xy : ℝ × ℝ ↦
      (|u xy.1| ^ p / groundStateBase ρ r xy.1) *
        (groundStateBase ρ r xy.1 - groundStateBase ρ r xy.2) * (k xy.1 xy.2).toReal)
      (volume.prod volume) := by
  let F : ℝ → ℝ → ℝ := fun x y ↦
    (|u x| ^ p / groundStateBase ρ r x) *
      (groundStateBase ρ r x - groundStateBase ρ r y) * (k x y).toReal
  have hF_meas : Measurable (Function.uncurry F) :=
    (((((continuous_abs.measurable.comp hu_meas).pow_const p).div
      (measurable_groundStateBase ρ r)).comp measurable_fst).mul
      (((measurable_groundStateBase ρ r).comp measurable_fst).sub
        ((measurable_groundStateBase ρ r).comp measurable_snd))).mul
      (ENNReal.measurable_toReal.comp (IsHomogKernel.measurable (α := α)))
  have hae_ne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by rw [ae_iff]; simp
  obtain ⟨C, hC, hslice⟩ :=
    exists_integral_abs_groundStateBase_diff_mul_kernel_le (α := α) (ρ := ρ) (r := r) (k := k)
      hα₀ hρ₁ hρα hr
  change Integrable (Function.uncurry F) (volume.prod volume)
  rw [integrable_prod_iff hF_meas.aestronglyMeasurable]
  refine ⟨hae_ne.mono fun x hx ↦ ?_, ?_⟩
  · simpa [F, mul_assoc] using
      (integrable_groundStateBase_diff_mul_kernel (k := k) hα₀ hρ₁ hρα hr hx).const_mul
        (|u x| ^ p / groundStateBase ρ r x)
  · have hmin : 0 < min 1 r := lt_min one_pos hr
    have hdom := (integrable_abs_rpow_mul_rpow_neg_of_memLp (zero_lt_one.trans hp) hu_meas
      hu).const_mul (C / min 1 r)
    refine hdom.mono' hF_meas.norm.aestronglyMeasurable.integral_prod_right'
      (hae_ne.mono fun x hx ↦ ?_)
    have hgx : 0 < groundStateBase ρ r x := groundStateBase_pos_of_ne_zero ρ hr hx
    have hnorm_eq : (fun y ↦ ‖F x y‖) = fun y ↦
        (|u x| ^ p / groundStateBase ρ r x) *
          (|groundStateBase ρ r x - groundStateBase ρ r y| * (k x y).toReal) := by
      ext y
      rw [Real.norm_eq_abs, show F x y = (|u x| ^ p / groundStateBase ρ r x) *
          ((groundStateBase ρ r x - groundStateBase ρ r y) * (k x y).toReal) by
            dsimp [F]; ring,
        abs_mul, abs_of_nonneg (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hgx.le),
        abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    dsimp only [Function.uncurry]
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
      hnorm_eq, integral_const_mul]
    have hx_pos : 0 < |x| := abs_pos.mpr hx
    have hdiv_le : |u x| ^ p / groundStateBase ρ r x ≤ |u x| ^ p / (min 1 r * |x| ^ ρ) :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)
        (mul_pos hmin (Real.rpow_pos_of_pos hx_pos ρ))
        (min_mul_abs_rpow_le_groundStateBase ρ r hx)
    have hrpow_cancel : |x| ^ (ρ - α) / |x| ^ ρ = |x| ^ (-α) := by
      rw [div_eq_iff (Real.rpow_pos_of_pos hx_pos ρ).ne', ← Real.rpow_add hx_pos,
        show -α + ρ = ρ - α by ring]
    calc (|u x| ^ p / groundStateBase ρ r x) *
          ∫ y, |groundStateBase ρ r x - groundStateBase ρ r y| * (k x y).toReal
        ≤ (|u x| ^ p / (min 1 r * |x| ^ ρ)) * (C * |x| ^ (ρ - α)) :=
          mul_le_mul hdiv_le (hslice x hx)
            (integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg)
            (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
              (mul_pos hmin (Real.rpow_pos_of_pos hx_pos ρ)).le)
      _ = C / min 1 r * (|u x| ^ p * (|x| ^ (ρ - α) / |x| ^ ρ)) := by ring
      _ = C / min 1 r * (|u x| ^ p * |x| ^ (-α)) := by rw [hrpow_cancel]

/-- For `k ∈ K_\alpha^0`, `0 < α`, `1 < p`, `-1 < ρ < α`, `0 < r`, and measurable
`u ∈ L^p(weightMeasure α)`, the iterated `ℝ≥0∞` integral
`∫⁻ x, ∫⁻ y, ENNReal.ofReal (|u x| ^ p / h_{ρ, r}(x) * |h_{ρ, r}(x) - h_{ρ, r}(y)|) * k x y`
is finite. -/
theorem lintegral_doob_abs_lt_top {α p ρ r : ℝ} {k : ℝ → ℝ → ℝ≥0∞}
    [IsMuBoundedKernel α k] (hα₀ : 0 < α) (hp : 1 < p) (hρ₁ : -1 < ρ) (hρα : ρ < α)
    (hr : 0 < r) {u : ℝ → ℝ} (hu_meas : Measurable u)
    (hu : MemLp u (ENNReal.ofReal p) (weightMeasure α)) :
    ∫⁻ x, ∫⁻ y,
      ENNReal.ofReal (|u x| ^ p / groundStateBase ρ r x *
        |groundStateBase ρ r x - groundStateBase ρ r y|) * k x y < ⊤ := by
  have hint := integrable_doob_prod_of_isMuBoundedKernel (k := k) hα₀ hp hρ₁ hρα hr hu_meas hu
  have hfin : ∫⁻ xy,
      ‖(|u xy.1| ^ p / groundStateBase ρ r xy.1) *
        (groundStateBase ρ r xy.1 - groundStateBase ρ r xy.2) * (k xy.1 xy.2).toReal‖ₑ
      ∂(volume.prod volume) < ⊤ := hint.2
  rw [lintegral_prod _ hint.1.eNorm] at hfin
  refine lt_of_eq_of_lt ?_ hfin
  have hae_ne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by rw [ae_iff]; simp
  refine lintegral_congr_ae (hae_ne.mono fun x hx ↦ lintegral_congr fun y ↦ ?_)
  have hnonneg : 0 ≤ |u x| ^ p / groundStateBase ρ r x :=
    div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (groundStateBase_pos_of_ne_zero ρ hr hx).le
  rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_mul, abs_of_nonneg hnonneg,
    abs_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_mul (mul_nonneg hnonneg (abs_nonneg _)),
    ENNReal.ofReal_toReal (isMuBoundedKernel_ne_top_of_left_ne_zero (α := α) (k := k) hx y)]

/-! ### Lemma 4.6 (`lemma: rownosc Kw`): kernel action on `h_{ρ, r}` -/

private lemma isMuBoundedKernel_reflect {α : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsMuBoundedKernel α k] :
    IsMuBoundedKernel α (fun x y ↦ k (-x) (-y)) := by
  have : IsHomogKernel α (fun x y ↦ k (-x) (-y)) := isHomogKernel_reflect
  obtain ⟨c, hc, hbd⟩ := IsMuBoundedKernel.bound_mu (α := α) (k := k)
  exact ⟨⟨c, hc, fun x y ↦ by simpa [muAlpha_def] using hbd (-x) (-y)⟩⟩

private lemma groundStateBase_neg_eq {ρ r : ℝ} (hr : 0 < r) (z : ℝ) :
    groundStateBase ρ r (-z) = r * groundStateBase ρ r⁻¹ z := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · rw [groundStateBase_of_pos ρ r (neg_pos.mpr hz), groundStateBase_of_neg ρ r⁻¹ hz,
      ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  · simp
  · rw [groundStateBase_of_neg ρ r (neg_lt_zero.mpr hz), neg_neg, groundStateBase_of_pos ρ r⁻¹ hz]

private lemma integrableOn_Ioi_one_sub_rpow_mul_kernel {α ρ : ℝ} {k : ℝ → ℝ → ℝ≥0∞}
    [IsMuBoundedKernel α k] (hα₀ : 0 < α) (hρ₁ : -1 < ρ) (hρα : ρ < α) :
    IntegrableOn (fun t : ℝ ↦ (1 - t ^ ρ) * (k 1 t).toReal) (Ioi (0 : ℝ)) volume := by
  obtain ⟨c, _, hbd⟩ := isMuBoundedKernel_toReal_le (α := α) (k := k)
  have hmeas : Measurable (fun t : ℝ ↦ (1 - t ^ ρ) * (k 1 t).toReal) :=
    (measurable_const.sub (measurable_id.pow_const ρ)).mul
      (ENNReal.measurable_toReal.comp (IsHomogKernel.measurable_right (α := α) (k := k) 1))
  refine ((integrable_domMuIntegrand hα₀ hρ₁ hρα).const_mul c).integrableOn.mono'
    hmeas.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht ↦ ?_))
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  have h1 : |1 - t ^ ρ| ≤ 1 + t ^ ρ := by
    simpa [abs_of_nonneg (Real.rpow_nonneg ht.le ρ)] using abs_sub (1 : ℝ) (t ^ ρ)
  have hk := hbd (x := 1) one_ne_zero t; rw [abs_one, abs_of_pos ht] at hk
  calc |1 - t ^ ρ| * (k 1 t).toReal
      ≤ (1 + t ^ ρ) * (c * (max 1 t) ^ (-α - 1)) :=
        mul_le_mul h1 hk ENNReal.toReal_nonneg (add_nonneg zero_le_one (Real.rpow_nonneg ht.le ρ))
    _ = c * domMuIntegrand α ρ t := by simp [domMuIntegrand, abs_of_pos ht]; ring

private lemma integral_Ioi_one_sub_rpow_mul_kernel_eq_gammaPlus {α ρ : ℝ} {k : ℝ → ℝ → ℝ≥0∞}
    [IsMuBoundedKernel α k] (hα₀ : 0 < α) (hρ₁ : -1 < ρ) (hρα : ρ < α) :
    ∫ t in Ioi (0 : ℝ), (1 - t ^ ρ) * (k 1 t).toReal = gammaPlus α k ρ := by
  have hint_all := integrableOn_Ioi_one_sub_rpow_mul_kernel (α := α) (k := k) hα₀ hρ₁ hρα
  have hint_Ioc : IntegrableOn (fun t : ℝ ↦ (1 - t ^ ρ) * (k 1 t).toReal)
      (Ioc (0 : ℝ) 1) volume := hint_all.mono_set Ioc_subset_Ioi_self
  have hint_Ioo : IntegrableOn (fun t : ℝ ↦ (1 - t ^ ρ) * (k 1 t).toReal)
      (Ioo (0 : ℝ) 1) volume := hint_Ioc.mono_set Ioo_subset_Ioc_self
  have hint_Ioi1 : IntegrableOn (fun t : ℝ ↦ (1 - t ^ ρ) * (k 1 t).toReal)
      (Ioi (1 : ℝ)) volume := hint_all.mono_set (Ioi_subset_Ioi zero_le_one)
  have hsplit : ∫ t in Ioi (0 : ℝ), (1 - t ^ ρ) * (k 1 t).toReal =
      (∫ t in Ioo (0 : ℝ) 1, (1 - t ^ ρ) * (k 1 t).toReal) +
        ∫ t in Ioi (1 : ℝ), (1 - t ^ ρ) * (k 1 t).toReal := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint_Ioc hint_Ioi1,
      setIntegral_congr_set Ioo_ae_eq_Ioc]
  have hfold : ∫ t in Ioi (1 : ℝ), (1 - t ^ ρ) * (k 1 t).toReal =
      ∫ u in Ioo (0 : ℝ) 1, (u ^ (α - 1) - u ^ (α - 1 - ρ)) * (k 1 u).toReal := by
    have himg : (fun u : ℝ ↦ u⁻¹) '' Ioo (0 : ℝ) 1 = Ioi (1 : ℝ) := by
      ext t; constructor
      · rintro ⟨u, hu, rfl⟩; exact (one_lt_inv₀ hu.1).mpr hu.2
      · intro ht; exact ⟨t⁻¹, ⟨inv_pos.mpr (zero_lt_one.trans ht), inv_lt_one_of_one_lt₀ ht⟩,
          inv_inv t⟩
    have hderiv : ∀ u ∈ Ioo (0 : ℝ) 1,
        HasDerivWithinAt (fun x : ℝ ↦ x⁻¹) (-(u ^ 2)⁻¹) (Ioo 0 1) u :=
      fun u hu ↦ (hasDerivAt_inv hu.1.ne').hasDerivWithinAt
    have hinj : InjOn (fun u : ℝ ↦ u⁻¹) (Ioo (0 : ℝ) 1) := fun _ _ _ _ h ↦ inv_injective h
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    simp only [smul_eq_mul, abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hu.1))]
    rw [IsHomogKernel.toReal_ofReal_rpow_mul_inv (α := α) (k := k) (inv_pos.mpr hu.1), inv_inv,
      Real.inv_rpow hu.1.le, Real.inv_rpow hu.1.le, ← Real.rpow_neg hu.1.le,
      ← Real.rpow_neg hu.1.le, show -(-α - 1) = α + 1 by ring,
      show (u ^ 2)⁻¹ = u ^ (-2 : ℝ) by
        rw [Real.rpow_neg hu.1.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast],
      ← mul_assoc, mul_sub, mul_one, ← Real.rpow_add hu.1, sub_mul,
      ← mul_assoc (u ^ (-2 : ℝ)), ← mul_assoc (u ^ (-2 + -ρ)),
      ← Real.rpow_add hu.1, ← Real.rpow_add hu.1, ← sub_mul]
    congr 2 <;> ring_nf
  have hint_second : IntegrableOn (fun u : ℝ ↦ (u ^ (α - 1) - u ^ (α - 1 - ρ)) * (k 1 u).toReal)
      (Ioo (0 : ℝ) 1) volume := by
    obtain ⟨c, _, hbd⟩ := isMuBoundedKernel_toReal_le (α := α) (k := k)
    have hdom : IntegrableOn (fun u : ℝ ↦ c * (u ^ (α - 1) + u ^ (α - 1 - ρ)))
        (Ioo (0 : ℝ) 1) volume :=
      (((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α - 1)).1.mono_set
        Ioo_subset_Ioc_self).add
        ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α - 1 - ρ)).1.mono_set
          Ioo_subset_Ioc_self)).const_mul c
    have hmeas : Measurable (fun u : ℝ ↦ (u ^ (α - 1) - u ^ (α - 1 - ρ)) * (k 1 u).toReal) :=
      ((measurable_id.pow_const _).sub (measurable_id.pow_const _)).mul
        (ENNReal.measurable_toReal.comp (IsHomogKernel.measurable_right (α := α) (k := k) 1))
    refine hdom.mono' hmeas.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun u hu ↦ ?_))
    have hk : (k 1 u).toReal ≤ c := by
      simpa [abs_of_pos hu.1, max_eq_left hu.2.le] using hbd (x := 1) one_ne_zero u
    have hsub : |u ^ (α - 1) - u ^ (α - 1 - ρ)| ≤ u ^ (α - 1) + u ^ (α - 1 - ρ) := by
      simpa [abs_of_nonneg (Real.rpow_nonneg hu.1.le _)] using
        abs_sub (u ^ (α - 1)) (u ^ (α - 1 - ρ))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, mul_comm c]
    exact mul_le_mul hsub hk ENNReal.toReal_nonneg
      (add_nonneg (Real.rpow_nonneg hu.1.le _) (Real.rpow_nonneg hu.1.le _))
  rw [hsplit, hfold, ← integral_add hint_Ioo hint_second, gammaPlus_def]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  have hprod : u ^ ρ * u ^ (α - 1 - ρ) = u ^ (α - 1) := by
    rw [← Real.rpow_add hu.1, show ρ + (α - 1 - ρ) = α - 1 by ring]
  linear_combination -(k 1 u).toReal * hprod

private lemma integral_groundStateBase_sub_mul_kernel_of_pos {α ρ r : ℝ} {k : ℝ → ℝ → ℝ≥0∞}
    [IsMuBoundedKernel α k] (hα₀ : 0 < α) (hρ₁ : -1 < ρ) (hρα : ρ < α)
    (hr : 0 < r) {x : ℝ} (hx : 0 < x) :
    ∫ y, (groundStateBase ρ r x - groundStateBase ρ r y) * (k x y).toReal =
      |x| ^ (-α) * groundStateBase ρ r x * constPlus α k r ρ := by
  have hxpow : x * x ^ ρ * x ^ (-α - 1) = x ^ (ρ - α) := by
    rw [mul_assoc, ← Real.rpow_add hx, mul_comm x, ← Real.rpow_add_one hx.ne']; congr 1; ring
  rw [integral_eq_add_Ioi_Iio
    (integrable_groundStateBase_diff_mul_kernel (k := k) hα₀ hρ₁ hρα hr hx.ne')]
  have hpos_part : ∫ y in Ioi (0 : ℝ),
      (groundStateBase ρ r x - groundStateBase ρ r y) * (k x y).toReal =
      x ^ (ρ - α) * gammaPlus α k ρ := by
    have himg : (fun t : ℝ ↦ x * t) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
      ext y; exact ⟨fun ⟨_, ht, h⟩ ↦ h ▸ mul_pos hx ht,
        fun hy ↦ ⟨y / x, div_pos hy hx, mul_div_cancel₀ y hx.ne'⟩⟩
    have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun s : ℝ ↦ x * s) x (Ioi 0) t :=
      fun t _ ↦ by simpa using ((hasDerivAt_id t).const_mul x).hasDerivWithinAt
    have hinj : InjOn (fun t : ℝ ↦ x * t) (Ioi (0 : ℝ)) :=
      fun _ _ _ _ h ↦ mul_left_cancel₀ hx.ne' h
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj,
      ← integral_Ioi_one_sub_rpow_mul_kernel_eq_gammaPlus (α := α) (k := k) hα₀ hρ₁ hρα,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    simp only [smul_eq_mul, abs_of_pos hx, groundStateBase_of_pos ρ r hx,
      groundStateBase_of_pos ρ r (mul_pos hx ht)]
    rw [Real.mul_rpow hx.le ht.le, IsHomogKernel.toReal_homog_one (α := α) (k := k) hx (x * t),
      mul_div_cancel_left₀ t hx.ne']
    linear_combination ((1 - t ^ ρ) * (k 1 t).toReal) * hxpow
  have hneg_part : ∫ y in Iio (0 : ℝ),
      (groundStateBase ρ r x - groundStateBase ρ r y) * (k x y).toReal =
      x ^ (ρ - α) * ((∫ t in Ioi (0 : ℝ), (k 1 (-t)).toReal) -
        r * ∫ t in Ioi (0 : ℝ), t ^ ρ * (k 1 (-t)).toReal) := by
    have himg : (fun t : ℝ ↦ (-x) * t) '' Ioi (0 : ℝ) = Iio (0 : ℝ) := by
      ext y; constructor
      · rintro ⟨t, ht, rfl⟩; exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hx) ht
      · intro hy; refine ⟨(-y) / x, div_pos (neg_pos.mpr hy) hx, ?_⟩
        dsimp only; rw [neg_mul, mul_div_cancel₀ (-y) hx.ne', neg_neg]
    have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun s : ℝ ↦ (-x) * s) (-x) (Ioi 0) t :=
      fun t _ ↦ by simpa using ((hasDerivAt_id t).const_mul (-x)).hasDerivWithinAt
    have hinj : InjOn (fun t : ℝ ↦ (-x) * t) (Ioi (0 : ℝ)) :=
      fun _ _ _ _ h ↦ mul_left_cancel₀ (neg_ne_zero.mpr hx.ne') h
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
    have hcongr : ∫ t in Ioi (0 : ℝ),
        |-x| • ((groundStateBase ρ r x - groundStateBase ρ r ((-x) * t)) *
          (k x ((-x) * t)).toReal) =
        ∫ t in Ioi (0 : ℝ),
          x ^ (ρ - α) * ((k 1 (-t)).toReal - r * (t ^ ρ * (k 1 (-t)).toReal)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have hxt : -(x * t) < 0 := neg_lt_zero.mpr (mul_pos hx ht)
      simp only [smul_eq_mul, abs_neg, abs_of_pos hx, neg_mul, groundStateBase_of_pos ρ r hx,
        groundStateBase_of_neg ρ r hxt, neg_neg]
      rw [Real.mul_rpow hx.le ht.le,
        IsHomogKernel.toReal_homog_one (α := α) (k := k) hx (-(x * t)),
        neg_div, mul_div_cancel_left₀ t hx.ne']
      linear_combination ((1 - r * t ^ ρ) * (k 1 (-t)).toReal) * hxpow
    rw [hcongr, integral_const_mul, integral_sub (integrableOn_kernel_one_neg hα₀ (k := k))
      ((integrableOn_rpow_mul_kernel_one_neg hρ₁ hρα (k := k)).const_mul r), integral_const_mul]
  rw [hpos_part, hneg_part, constPlus_def, abs_of_pos hx, groundStateBase_of_pos ρ r hx,
    ← Real.rpow_add hx, show -α + ρ = ρ - α by ring]
  ring

/-- Pointwise kernel action on the power ground state: for `k ∈ K_\alpha^0`, `0 < α`,
`-1 < ρ < α`, `0 < r`, and `x ≠ 0`,
`∫ y, (h_{ρ, r}(x) - h_{ρ, r}(y)) * (k x y).toReal = |x|^{-α} * h_{ρ, r}(x) * C_±(k, r, ρ)`. -/
theorem integral_groundStateBase_sub_mul_kernel {α ρ r : ℝ} {k : ℝ → ℝ → ℝ≥0∞}
    [IsMuBoundedKernel α k] (hα₀ : 0 < α) (hρ₁ : -1 < ρ) (hρα : ρ < α)
    (hr : 0 < r) {x : ℝ} (hx : x ≠ 0) :
    ∫ y, (groundStateBase ρ r x - groundStateBase ρ r y) * (k x y).toReal =
      |x| ^ (-α) * groundStateBase ρ r x *
        (if 0 < x then constPlus α k r ρ else constMinus α k r ρ) := by
  rcases hx.lt_or_gt with hx' | hx'
  · simp only [hx'.not_gt, ↓reduceIte]
    let k' : ℝ → ℝ → ℝ≥0∞ := fun a b ↦ k (-a) (-b)
    have : IsMuBoundedKernel α k' := isMuBoundedKernel_reflect
    have hnx : 0 < -x := neg_pos.mpr hx'
    have hcomp_neg : ∫ z, (groundStateBase ρ r x - groundStateBase ρ r (-z)) * (k x (-z)).toReal =
        ∫ y, (groundStateBase ρ r x - groundStateBase ρ r y) * (k x y).toReal := by
      simpa using Measure.integral_comp_mul_left
        (fun y ↦ (groundStateBase ρ r x - groundStateBase ρ r y) * (k x y).toReal) (-1)
    have hneg_sub : ∫ y, (groundStateBase ρ r x - groundStateBase ρ r y) * (k x y).toReal =
        r * ∫ z, (groundStateBase ρ r⁻¹ (-x) - groundStateBase ρ r⁻¹ z) * (k' (-x) z).toReal := by
      rw [← hcomp_neg, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      have hx_eq : groundStateBase ρ r x = r * groundStateBase ρ r⁻¹ (-x) := by
        simpa using groundStateBase_neg_eq (ρ := ρ) hr (-x)
      dsimp only; rw [hx_eq, groundStateBase_neg_eq hr z]; dsimp [k']; rw [neg_neg]; ring
    rw [hneg_sub, integral_groundStateBase_sub_mul_kernel_of_pos (k := k') hα₀ hρ₁ hρα
      (inv_pos.mpr hr) hnx, abs_neg, groundStateBase_of_pos ρ r⁻¹ hnx,
      groundStateBase_of_neg ρ r hx', ← constMinus_eq_constPlus_reflect]
    ring
  · simp only [hx', ↓reduceIte]
    exact integral_groundStateBase_sub_mul_kernel_of_pos hα₀ hρ₁ hρα hr hx'

/-! ### Ground state remainder and Theorem 3.1 (`theorem: Hardy Identity`) -/

/-- The nonnegative ground state remainder form:
`p⁻¹ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (F_p(u x / h_{p,β,s} x, u y / h_{p,β,s} y) * h_{q,β,s} x *`
`h_{p,β,s} y) * k x y`. -/
noncomputable def groundStateRemainder (k : ℝ → ℝ → ℝ≥0∞) (p q β s : ℝ) (u : ℝ → ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal p)⁻¹ *
    ∫⁻ x, ∫⁻ y,
      ENNReal.ofReal
        (bregmanPow p (u x / groundState p β s x) (u y / groundState p β s y) *
          groundState q β s x * groundState p β s y) * k x y

/-- Defining formula for `groundStateRemainder`. -/
theorem groundStateRemainder_def (k : ℝ → ℝ → ℝ≥0∞) (p q β s : ℝ) (u : ℝ → ℝ) :
    groundStateRemainder k p q β s u =
      (ENNReal.ofReal p)⁻¹ *
        ∫⁻ x, ∫⁻ y,
          ENNReal.ofReal
            (bregmanPow p (u x / groundState p β s x) (u y / groundState p β s y) *
              groundState q β s x * groundState p β s y) * k x y := rfl

private lemma ae_prod_ne_zero :
    ∀ᵐ xy : ℝ × ℝ ∂(volume.prod volume), xy.1 ≠ 0 ∧ xy.2 ≠ 0 := by
  have h1 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by rw [ae_iff]; simp
  exact (Measure.quasiMeasurePreserving_fst.ae h1).and (Measure.quasiMeasurePreserving_snd.ae h1)

private lemma ereal_eq_add_of_ennreal_add_eq {I_E I_G : ℝ≥0∞} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (heq : I_E + ENNReal.ofReal b = I_G + ENNReal.ofReal a) :
    (I_E : EReal) = (((a - b : ℝ) : EReal) + (I_G : EReal)) := by
  by_cases hG : I_G = ⊤
  · subst hG
    have hE : I_E = ⊤ := by
      by_contra hE_ne
      have htop : I_E + ENNReal.ofReal b ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨hE_ne, ENNReal.ofReal_ne_top⟩
      rw [heq, top_add] at htop; exact htop rfl
    rw [hE, EReal.coe_ennreal_top, EReal.coe_add_top]
  · have hE : I_E ≠ ⊤ := fun hE_top ↦ by
      rw [hE_top, top_add] at heq
      exact ENNReal.add_ne_top.mpr ⟨hG, ENNReal.ofReal_ne_top⟩ heq.symm
    have hreal : I_E.toReal + b = I_G.toReal + a := by
      have h := congrArg ENNReal.toReal heq
      rwa [ENNReal.toReal_add hE ENNReal.ofReal_ne_top,
        ENNReal.toReal_add hG ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hb, ENNReal.toReal_ofReal ha] at h
    rw [← EReal.coe_ennreal_toReal hE, ← EReal.coe_ennreal_toReal hG, ← EReal.coe_add]
    exact congrArg (fun r : ℝ ↦ (r : EReal)) (by linarith)

private lemma integral_doob_slice_eq {α p r ρ : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsMuBoundedKernel α k]
    (hα₀ : 0 < α) (hρ₁ : -1 < ρ) (hρα : ρ < α) (hr : 0 < r) {u : ℝ → ℝ} {x : ℝ} (hx : x ≠ 0) :
    ∫ y, (|u x| ^ p / groundStateBase ρ r x) *
        (groundStateBase ρ r x - groundStateBase ρ r y) * (k x y).toReal =
      |u x| ^ p * |x| ^ (-α) * (if 0 < x then constPlus α k r ρ else constMinus α k r ρ) := by
  have hg_pos := groundStateBase_pos_of_ne_zero ρ hr hx
  have hpull : (fun y ↦ (|u x| ^ p / groundStateBase ρ r x) *
      (groundStateBase ρ r x - groundStateBase ρ r y) * (k x y).toReal) = fun y ↦
      (|u x| ^ p / groundStateBase ρ r x) *
        ((groundStateBase ρ r x - groundStateBase ρ r y) * (k x y).toReal) := by
    ext y; ring
  rw [hpull, integral_const_mul,
    integral_groundStateBase_sub_mul_kernel (k := k) hα₀ hρ₁ hρα hr hx]
  field_simp [hg_pos.ne']

private lemma integral_doob_sum_eq_hardyWeight {α p q β s : ℝ} {k : ℝ → ℝ → ℝ≥0∞}
    [IsMuBoundedKernel α k] (hα₀ : 0 < α) (hpq : p.HolderConjugate q)
    (hβp₁ : -p < β) (hβp₂ : β < p * α) (hβq₁ : -q < β) (hβq₂ : β < q * α)
    (hs : 0 < s) {u : ℝ → ℝ} (hu_meas : Measurable u)
    (hu : MemLp u (ENNReal.ofReal p) (weightMeasure α)) :
    ∫ xy, (q⁻¹ * ((|u xy.1| ^ p / groundState p β s xy.1) *
          (groundState p β s xy.1 - groundState p β s xy.2) * (k xy.1 xy.2).toReal) +
        p⁻¹ * ((|u xy.2| ^ p / groundState q β s xy.2) *
          (groundState q β s xy.2 - groundState q β s xy.1) * (k xy.2 xy.1).toReal))
        ∂(volume.prod volume) =
      ∫ x, |u x| ^ p * hardyWeight α k p s β x := by
  have hβp_lo : -1 < β / p := (lt_div_iff₀ hpq.pos).mpr (by linarith)
  have hβp_hi : β / p < α := (div_lt_iff₀ hpq.pos).mpr (by linarith)
  have hβq_lo : -1 < β / q := (lt_div_iff₀ hpq.symm.pos).mpr (by linarith)
  have hβq_hi : β / q < α := (div_lt_iff₀ hpq.symm.pos).mpr (by linarith)
  have hsp : 0 < s ^ (1 / p) := Real.rpow_pos_of_pos hs (1 / p)
  have hsq : 0 < s ^ (1 / q) := Real.rpow_pos_of_pos hs (1 / q)
  let F₁ : ℝ × ℝ → ℝ := fun xy ↦
    q⁻¹ * ((|u xy.1| ^ p / groundState p β s xy.1) *
      (groundState p β s xy.1 - groundState p β s xy.2) * (k xy.1 xy.2).toReal)
  let F₂ : ℝ × ℝ → ℝ := fun xy ↦
    p⁻¹ * ((|u xy.1| ^ p / groundState q β s xy.1) *
      (groundState q β s xy.1 - groundState q β s xy.2) * (k xy.1 xy.2).toReal)
  have hF₁_int : Integrable F₁ (volume.prod volume) := by
    simpa [F₁, groundState_def] using
      (integrable_doob_prod_of_isMuBoundedKernel (k := k) hα₀ hpq.lt hβp_lo hβp_hi hsp hu_meas
        hu).const_mul q⁻¹
  have hF₂_int : Integrable F₂ (volume.prod volume) := by
    simpa [F₂, groundState_def] using
      (integrable_doob_prod_of_isMuBoundedKernel (k := k) hα₀ hpq.lt hβq_lo hβq_hi hsq hu_meas
        hu).const_mul p⁻¹
  have hF₂_swap_int : Integrable (fun xy : ℝ × ℝ ↦ F₂ xy.swap) (volume.prod volume) := hF₂_int.swap
  change ∫ xy, (F₁ xy + F₂ xy.swap) ∂(volume.prod volume) = _
  rw [integral_add hF₁_int hF₂_swap_int, integral_prod_swap F₂, integral_prod F₁ hF₁_int,
    integral_prod F₂ hF₂_int, ← integral_add hF₁_int.integral_prod_left hF₂_int.integral_prod_left]
  have hae_ne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by rw [ae_iff]; simp
  refine integral_congr_ae (hae_ne.mono fun x hx ↦ ?_)
  have h1 : ∫ y, F₁ (x, y) = q⁻¹ * (|u x| ^ p * |x| ^ (-α) *
      (if 0 < x then constPlus α k (s ^ (1 / p)) (β / p)
       else constMinus α k (s ^ (1 / p)) (β / p))) := by
    dsimp only [F₁]; rw [integral_const_mul]; simp_rw [groundState_def]
    exact congrArg (q⁻¹ * ·) (integral_doob_slice_eq (k := k) hα₀ hβp_lo hβp_hi hsp hx)
  have h2 : ∫ y, F₂ (x, y) = p⁻¹ * (|u x| ^ p * |x| ^ (-α) *
      (if 0 < x then constPlus α k (s ^ (1 / q)) (β / q)
       else constMinus α k (s ^ (1 / q)) (β / q))) := by
    dsimp only [F₂]; rw [integral_const_mul]; simp_rw [groundState_def]
    exact congrArg (p⁻¹ * ·) (integral_doob_slice_eq (k := k) hα₀ hβq_lo hβq_hi hsq hx)
  dsimp only; rw [h1, h2]
  rcases hx.lt_or_gt with hx' | hx'
  · simp only [hx'.not_gt, ↓reduceIte, hardyWeight_of_neg _ _ _ _ _ hx', coeffMinus_eq hpq,
      abs_of_neg hx']; ring
  · simp only [hx', ↓reduceIte, hardyWeight_of_pos _ _ _ _ _ hx', coeffPlus_eq hpq,
      abs_of_pos hx']; ring

private lemma ground_state_representation_of_isMuBoundedKernel {α p q β s : ℝ}
    {k : ℝ → ℝ → ℝ≥0∞} [IsMuBoundedKernel α k] (hα₀ : 0 < α) (hpq : p.HolderConjugate q)
    (hβp₁ : -p < β) (hβp₂ : β < p * α) (hβq₁ : -q < β) (hβq₂ : β < q * α)
    (hs : 0 < s) {u : ℝ → ℝ} (hu_meas : Measurable u)
    (hu : MemLp u (ENNReal.ofReal p) (weightMeasure α)) :
    (sobolevBregmanForm k p u : EReal) =
      ((∫ x, |u x| ^ p * hardyWeight α k p s β x : ℝ) : EReal) +
        (groundStateRemainder k p q β s u : EReal) := by
  have hp : 1 < p := hpq.lt
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hpq_ratio : p⁻¹ * (p - 1) = q⁻¹ := by
    have hinv := hpq.inv_add_inv_eq_one
    field_simp [hp0.ne', hq0.ne'] at hinv ⊢; linarith
  let μ : Measure (ℝ × ℝ) := volume.prod volume
  let E : ℝ × ℝ → ℝ := fun xy ↦ p⁻¹ * bregmanPow p (u xy.1) (u xy.2) * (k xy.1 xy.2).toReal
  let G : ℝ × ℝ → ℝ := fun xy ↦
    p⁻¹ * (bregmanPow p (u xy.1 / groundState p β s xy.1) (u xy.2 / groundState p β s xy.2) *
      groundState q β s xy.1 * groundState p β s xy.2) * (k xy.1 xy.2).toReal
  let H : ℝ × ℝ → ℝ := fun xy ↦
    q⁻¹ * ((|u xy.1| ^ p / groundState p β s xy.1) *
        (groundState p β s xy.1 - groundState p β s xy.2) * (k xy.1 xy.2).toReal) +
      p⁻¹ * ((|u xy.2| ^ p / groundState q β s xy.2) *
        (groundState q β s xy.2 - groundState q β s xy.1) * (k xy.2 xy.1).toReal)
  have hH_int : Integrable H μ := by
    have hF₁ := (integrable_doob_prod_of_isMuBoundedKernel (k := k) (ρ := β / p) hα₀ hp
      ((lt_div_iff₀ hp0).mpr (by linarith)) ((div_lt_iff₀ hp0).mpr (by linarith))
      (Real.rpow_pos_of_pos hs (1 / p)) hu_meas hu).const_mul q⁻¹
    have hF₂ := (integrable_doob_prod_of_isMuBoundedKernel (k := k) (ρ := β / q) hα₀ hp
      ((lt_div_iff₀ hq0).mpr (by linarith)) ((div_lt_iff₀ hq0).mpr (by linarith))
      (Real.rpow_pos_of_pos hs (1 / q)) hu_meas hu).const_mul p⁻¹
    exact (hF₁.add hF₂.swap).congr (ae_of_all _ fun xy ↦ by simp [H, groundState_def])
  have hHpos_int : Integrable (fun xy ↦ max (H xy) 0) μ := hH_int.pos_part
  have hHneg_int : Integrable (fun xy ↦ max (-H xy) 0) μ := hH_int.neg.pos_part
  have hH_split : ∫ xy, H xy ∂μ = (∫ xy, max (H xy) 0 ∂μ) - ∫ xy, max (-H xy) 0 ∂μ := by
    rw [← integral_sub hHpos_int hHneg_int]
    refine integral_congr_ae (ae_of_all _ fun xy ↦ ?_)
    dsimp only
    rcases le_total 0 (H xy) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  have hu_div : Measurable (fun x ↦ u x / groundState p β s x) :=
    hu_meas.div (measurable_groundState p β s)
  have hE_meas : Measurable (fun xy ↦ ENNReal.ofReal (E xy)) :=
    ENNReal.measurable_ofReal.comp ((measurable_const.mul ((measurable_bregmanPow p).comp
      ((hu_meas.comp measurable_fst).prodMk (hu_meas.comp measurable_snd)))).mul
      (ENNReal.measurable_toReal.comp (IsHomogKernel.measurable (α := α))))
  have hG_meas : Measurable (fun xy ↦ ENNReal.ofReal (G xy)) :=
    ENNReal.measurable_ofReal.comp ((measurable_const.mul ((((measurable_bregmanPow p).comp
      ((hu_div.comp measurable_fst).prodMk (hu_div.comp measurable_snd))).mul
      ((measurable_groundState q β s).comp measurable_fst)).mul
      ((measurable_groundState p β s).comp measurable_snd))).mul
      (ENNReal.measurable_toReal.comp (IsHomogKernel.measurable (α := α))))
  have hpt : ∀ᵐ xy ∂μ, E xy + max (-H xy) 0 = G xy + max (H xy) 0 := by
    refine ae_prod_ne_zero.mono fun xy ⟨hx, hy⟩ ↦ ?_
    have hdoob := bregmanPow_doob_identity hp (groundState_pos_of_ne_zero p β hs hx)
      (groundState_pos_of_ne_zero p β hs hy) (a₁ := u xy.1) (a₂ := u xy.2)
    rw [groundState_rpow_sub_one hpq hs xy.1, groundState_rpow_sub_one hpq hs xy.2] at hdoob
    have hEq : E xy = G xy + H xy := by
      dsimp only [E, G, H]
      rw [hdoob, IsHomogKernel.toReal_symm (α := α) (k := k) xy.2 xy.1]
      linear_combination
        (|u xy.1| ^ p * ((groundState p β s xy.1 - groundState p β s xy.2) /
          groundState p β s xy.1) * (k xy.1 xy.2).toReal) * hpq_ratio
    rcases le_total 0 (H xy) with h | h
    · rw [max_eq_right (neg_nonpos.mpr h), max_eq_left h]; linarith
    · rw [max_eq_left (neg_nonneg.mpr h), max_eq_right h]; linarith
  have hE_nonneg : ∀ xy, 0 ≤ E xy := fun xy ↦
    mul_nonneg (mul_nonneg (inv_nonneg.mpr hp0.le) (bregmanPow_nonneg hp.le _ _))
      ENNReal.toReal_nonneg
  have hG_nonneg : ∀ xy, 0 ≤ G xy := fun xy ↦
    mul_nonneg (mul_nonneg (inv_nonneg.mpr hp0.le)
      (mul_nonneg (mul_nonneg (bregmanPow_nonneg hp.le _ _) (groundState_nonneg q β hs.le _))
        (groundState_nonneg p β hs.le _))) ENNReal.toReal_nonneg
  have hlint_eq : (∫⁻ xy, ENNReal.ofReal (E xy) ∂μ) + ENNReal.ofReal (∫ xy, max (-H xy) 0 ∂μ) =
      (∫⁻ xy, ENNReal.ofReal (G xy) ∂μ) + ENNReal.ofReal (∫ xy, max (H xy) 0 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hHneg_int (ae_of_all _ fun _ ↦ le_max_right _ _),
      ofReal_integral_eq_lintegral_ofReal hHpos_int (ae_of_all _ fun _ ↦ le_max_right _ _),
      ← lintegral_add_left hE_meas, ← lintegral_add_left hG_meas]
    refine lintegral_congr_ae (hpt.mono fun xy hxy ↦ ?_)
    dsimp only
    rw [← ENNReal.ofReal_add (hE_nonneg xy) (le_max_right _ _),
      ← ENNReal.ofReal_add (hG_nonneg xy) (le_max_right _ _), hxy]
  have hI_E : ∫⁻ xy, ENNReal.ofReal (E xy) ∂μ = sobolevBregmanForm k p u := by
    rw [sobolevBregmanForm_eq_bregmanPow (α := α) hp.le hu_meas]
    have hf_meas : Measurable (fun xy : ℝ × ℝ ↦
        ENNReal.ofReal (bregmanPow p (u xy.1) (u xy.2)) * k xy.1 xy.2) :=
      (ENNReal.measurable_ofReal.comp ((measurable_bregmanPow p).comp
        ((hu_meas.comp measurable_fst).prodMk (hu_meas.comp measurable_snd)))).mul
        (IsHomogKernel.measurable (α := α))
    rw [← lintegral_prod _ hf_meas.aemeasurable, ← lintegral_const_mul _ hf_meas]
    refine lintegral_congr_ae (ae_prod_ne_zero.mono fun xy ⟨hx, _⟩ ↦ ?_)
    dsimp only [E]
    rw [ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hp0.le) (bregmanPow_nonneg hp.le _ _)),
      ENNReal.ofReal_mul (inv_nonneg.mpr hp0.le), ENNReal.ofReal_inv_of_pos hp0,
      ENNReal.ofReal_toReal (isMuBoundedKernel_ne_top_of_left_ne_zero (α := α) (k := k) hx xy.2),
      mul_assoc]
  have hI_G : ∫⁻ xy, ENNReal.ofReal (G xy) ∂μ = groundStateRemainder k p q β s u := by
    rw [groundStateRemainder_def]
    have hf_meas : Measurable (fun xy : ℝ × ℝ ↦
        ENNReal.ofReal (bregmanPow p (u xy.1 / groundState p β s xy.1)
          (u xy.2 / groundState p β s xy.2) *
          groundState q β s xy.1 * groundState p β s xy.2) * k xy.1 xy.2) :=
      (ENNReal.measurable_ofReal.comp ((((measurable_bregmanPow p).comp
        ((hu_div.comp measurable_fst).prodMk (hu_div.comp measurable_snd))).mul
        ((measurable_groundState q β s).comp measurable_fst)).mul
        ((measurable_groundState p β s).comp measurable_snd))).mul
        (IsHomogKernel.measurable (α := α))
    rw [← lintegral_prod _ hf_meas.aemeasurable, ← lintegral_const_mul _ hf_meas]
    refine lintegral_congr_ae (ae_prod_ne_zero.mono fun xy ⟨hx, _⟩ ↦ ?_)
    dsimp only [G]
    have hb_nn : 0 ≤ bregmanPow p (u xy.1 / groundState p β s xy.1)
        (u xy.2 / groundState p β s xy.2) * groundState q β s xy.1 * groundState p β s xy.2 :=
      mul_nonneg (mul_nonneg (bregmanPow_nonneg hp.le _ _) (groundState_nonneg q β hs.le _))
        (groundState_nonneg p β hs.le _)
    rw [ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hp0.le) hb_nn),
      ENNReal.ofReal_mul (inv_nonneg.mpr hp0.le), ENNReal.ofReal_inv_of_pos hp0,
      ENNReal.ofReal_toReal (isMuBoundedKernel_ne_top_of_left_ne_zero (α := α) (k := k) hx xy.2),
      mul_assoc]
  have hH_eval : ∫ xy, H xy ∂μ = ∫ x, |u x| ^ p * hardyWeight α k p s β x :=
    integral_doob_sum_eq_hardyWeight hα₀ hpq hβp₁ hβp₂ hβq₁ hβq₂ hs hu_meas hu
  rw [hI_E, hI_G] at hlint_eq
  rw [← hH_eval, hH_split]
  exact ereal_eq_add_of_ennreal_add_eq
    (integral_nonneg fun _ ↦ le_max_right _ _)
    (integral_nonneg fun _ ↦ le_max_right _ _) hlint_eq

private noncomputable def approxSeq (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)

private lemma approxSeq_pos (n : ℕ) : 0 < approxSeq n := by
  dsimp [approxSeq]; positivity

private lemma approxSeq_lt_one (n : ℕ) : approxSeq n < 1 := by
  dsimp [approxSeq]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma approxSeq_antitone : Antitone approxSeq := fun _ _ hnm ↦ by
  dsimp [approxSeq]; exact one_div_le_one_div_of_le (by positivity) (by gcongr)

private lemma tendsto_approxSeq : Tendsto approxSeq atTop (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
    (Eventually.of_forall approxSeq_pos)
  change Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0)
  have hadd : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hadd

private lemma tendsto_lintegral_prod_mul_approxKernel {α : ℝ} {k : ℝ → ℝ → ℝ≥0∞}
    [IsHomogKernel α k] {f : ℝ → ℝ → ℝ≥0∞} (hf_meas : Measurable (Function.uncurry f))
    (hf_diag : ∀ x, f x x = 0) (c : ℝ≥0∞) :
    Tendsto (fun n : ℕ ↦ c * ∫⁻ x, ∫⁻ y, f x y * approxKernel k (approxSeq n) x y)
      atTop (𝓝 (c * ∫⁻ x, ∫⁻ y, f x y * k x y)) := by
  let kn : ℕ → ℝ → ℝ → ℝ≥0∞ := fun n ↦ approxKernel k (approxSeq n)
  have hkn_mono : ∀ x y, Monotone (fun n ↦ kn n x y) := fun x y n m hnm ↦
    approxKernel_antitone (approxSeq_antitone hnm) (approxSeq_lt_one n) k x y
  have hkn_sup : ∀ x y, f x y * k x y = ⨆ n : ℕ, f x y * kn n x y := fun x y ↦ by
    by_cases hxy : x = y
    · subst hxy; simp [hf_diag]
    · have hsup : ⨆ n : ℕ, kn n x y = k x y :=
        tendsto_nhds_unique (tendsto_atTop_iSup (hkn_mono x y))
          ((tendsto_approxKernel hxy).comp tendsto_approxSeq)
      rw [← ENNReal.mul_iSup, hsup]
  have hkn_meas : ∀ n : ℕ, Measurable (Function.uncurry (fun x y ↦ f x y * kn n x y)) :=
    fun n ↦ hf_meas.mul
      (@IsHomogKernel.measurable α (kn n) (isHomogKernel_approxKernel (approxSeq_lt_one n)))
  have houter_meas : ∀ n : ℕ, Measurable (fun x ↦ ∫⁻ y, f x y * kn n x y) :=
    fun n ↦ (hkn_meas n).lintegral_prod_right'
  have hinner_meas : ∀ x n, Measurable (fun y ↦ f x y * kn n x y) :=
    fun _ n ↦ (hkn_meas n).of_uncurry_left
  have hmono_inner : ∀ x, Monotone (fun n y ↦ f x y * kn n x y) :=
    fun x _ _ hnm y ↦ mul_le_mul_of_nonneg_left (hkn_mono x y hnm) zero_le
  have hmono_outer : Monotone (fun n x ↦ ∫⁻ y, f x y * kn n x y) :=
    fun _ _ hnm x ↦ lintegral_mono fun y ↦ mul_le_mul_of_nonneg_left (hkn_mono x y hnm) zero_le
  have hmono_val : Monotone (fun n : ℕ ↦ c * ∫⁻ x, ∫⁻ y, f x y * kn n x y) :=
    fun _ _ hnm ↦ mul_le_mul_of_nonneg_left (lintegral_mono (hmono_outer hnm)) zero_le
  have hsup_eq : ⨆ n : ℕ, (c * ∫⁻ x, ∫⁻ y, f x y * kn n x y) =
      c * ∫⁻ x, ∫⁻ y, f x y * k x y := by
    rw [← ENNReal.mul_iSup]
    congr 1
    rw [← lintegral_iSup houter_meas hmono_outer]
    refine lintegral_congr fun x ↦ ?_
    rw [← lintegral_iSup (hinner_meas x) (hmono_inner x)]
    exact lintegral_congr fun y ↦ (hkn_sup x y).symm
  rw [← hsup_eq]
  exact tendsto_atTop_iSup hmono_val

/-- Ground state representation: for `0 < α < 2`, conjugate exponents `p, q`,
`β ∈ (-p, p * α) ∩ (-q, q * α)`, `0 < s`, `k ∈ K_\alpha`, and measurable
`u ∈ L^p(weightMeasure α)`,
`sobolevBregmanForm k p u = ∫ |u x| ^ p * hardyWeight α k p s β x + groundStateRemainder ...`
in `EReal`. -/
theorem ground_state_representation {α p q β s : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k]
    (hα₀ : 0 < α) (hα₂ : α < 2) (hpq : p.HolderConjugate q)
    (hβp₁ : -p < β) (hβp₂ : β < p * α) (hβq₁ : -q < β) (hβq₂ : β < q * α)
    (hs : 0 < s) {u : ℝ → ℝ} (hu_meas : Measurable u)
    (hu : MemLp u (ENNReal.ofReal p) (weightMeasure α)) :
    (sobolevBregmanForm k p u : EReal) =
      ((∫ x, |u x| ^ p * hardyWeight α k p s β x : ℝ) : EReal) +
        (groundStateRemainder k p q β s u : EReal) := by
  let kn : ℕ → ℝ → ℝ → ℝ≥0∞ := fun n ↦ approxKernel k (approxSeq n)
  have hkn_mu : ∀ n : ℕ, IsMuBoundedKernel α (kn n) := fun n ↦
    isMuBoundedKernel_approxKernel (approxSeq_pos n) (approxSeq_lt_one n)
  have hkn_hom : ∀ n : ℕ, IsHomogKernel α (kn n) := fun n ↦ (hkn_mu n).toIsHomogKernel
  have hkn_lim : ∀ x y, x ≠ y → Tendsto (fun n ↦ kn n x y) atTop (𝓝 (k x y)) :=
    fun _ _ hxy ↦ (tendsto_approxKernel hxy).comp tendsto_approxSeq
  have hkn_eq : ∀ n : ℕ, (sobolevBregmanForm (kn n) p u : EReal) =
      ((∫ x, |u x| ^ p * hardyWeight α (kn n) p s β x : ℝ) : EReal) +
        (groundStateRemainder (kn n) p q β s u : EReal) := fun n ↦
    @ground_state_representation_of_isMuBoundedKernel α p q β s (kn n) (hkn_mu n)
      hα₀ hpq hβp₁ hβp₂ hβq₁ hβq₂ hs u hu_meas hu
  have hLHS_lim : Tendsto (fun n ↦ (sobolevBregmanForm (kn n) p u : EReal)) atTop
      (𝓝 (sobolevBregmanForm k p u : EReal)) := by
    have hsp := (measurable_signedPow (p - 1)).comp hu_meas
    have hf_meas : Measurable (Function.uncurry fun x y : ℝ ↦
        ENNReal.ofReal ((u x - u y) * (signedPow (u x) (p - 1) - signedPow (u y) (p - 1)))) :=
      ENNReal.measurable_ofReal.comp (((hu_meas.comp measurable_fst).sub
        (hu_meas.comp measurable_snd)).mul
        ((hsp.comp measurable_fst).sub (hsp.comp measurable_snd)))
    exact EReal.tendsto_coe_ennreal.mpr (tendsto_lintegral_prod_mul_approxKernel (α := α) (k := k)
      hf_meas (fun x ↦ by simp) 2⁻¹)
  have hRem_lim : Tendsto (fun n ↦ (groundStateRemainder (kn n) p q β s u : EReal)) atTop
      (𝓝 (groundStateRemainder k p q β s u : EReal)) := by
    have hu_div : Measurable (fun x ↦ u x / groundState p β s x) :=
      hu_meas.div (measurable_groundState p β s)
    have hf_meas : Measurable (Function.uncurry fun x y : ℝ ↦
        ENNReal.ofReal (bregmanPow p (u x / groundState p β s x) (u y / groundState p β s y) *
          groundState q β s x * groundState p β s y)) :=
      ENNReal.measurable_ofReal.comp ((((measurable_bregmanPow p).comp
        ((hu_div.comp measurable_fst).prodMk (hu_div.comp measurable_snd))).mul
        ((measurable_groundState q β s).comp measurable_fst)).mul
        ((measurable_groundState p β s).comp measurable_snd))
    exact EReal.tendsto_coe_ennreal.mpr (tendsto_lintegral_prod_mul_approxKernel (α := α) (k := k)
      hf_meas (fun x ↦ by simp) (ENNReal.ofReal p)⁻¹)
  have hW_lim : Tendsto (fun n ↦ ((∫ x, |u x| ^ p * hardyWeight α (kn n) p s β x : ℝ) : EReal))
      atTop (𝓝 ((∫ x, |u x| ^ p * hardyWeight α k p s β x : ℝ) : EReal)) := by
    refine EReal.tendsto_coe.mpr ?_
    simp_rw [integral_abs_rpow_mul_hardyWeight hpq.pos hu_meas hu]
    exact ((tendsto_coeffPlus_seq hα₀ hα₂ hpq hβp₁ hβp₂ hβq₁ hβq₂ hkn_hom
      (fun n x y ↦ approxKernel_le k (approxSeq n) x y) hkn_lim).mul_const _).add
      ((tendsto_coeffMinus_seq hα₀ hα₂ hpq hβp₁ hβp₂ hβq₁ hβq₂ hkn_hom
        (fun n x y ↦ approxKernel_le k (approxSeq n) x y) hkn_lim).mul_const _)
  have hRHS_lim : Tendsto (fun n ↦
      ((∫ x, |u x| ^ p * hardyWeight α (kn n) p s β x : ℝ) : EReal) +
        (groundStateRemainder (kn n) p q β s u : EReal))
      atTop (𝓝 (((∫ x, |u x| ^ p * hardyWeight α k p s β x : ℝ) : EReal) +
        (groundStateRemainder k p q β s u : EReal))) :=
    (EReal.continuousAt_add (Or.inl (EReal.coe_ne_top _))
      (Or.inl (EReal.coe_ne_bot _))).tendsto.comp (hW_lim.prodMk_nhds hRem_lim)
  exact tendsto_nhds_unique hLHS_lim (hRHS_lim.congr fun n ↦ (hkn_eq n).symm)

/-! ### Corollary 3.2 (`c.Hip`): general and critical Hardy inequalities -/

private lemma holderConjugate_of_one_lt {p : ℝ} (hp : 1 < p) :
    p.HolderConjugate (p / (p - 1)) :=
  Real.holderConjugate_iff.mpr ⟨hp, by
    have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
    have hp1 : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
    field_simp [hp0, hp1]; ring⟩

/-- General Hardy inequality on `L^p(weightMeasure α)`: for `0 < α < 2`, conjugate exponents
`p, q`, `β ∈ (-p, p * α) ∩ (-q, q * α)`, `0 < s`, `k ∈ K_\alpha`, and measurable
`u ∈ L^p(weightMeasure α)`,
`∫ |u x| ^ p * hardyWeight α k p s β x ≤ sobolevBregmanForm k p u` in `EReal`. -/
theorem hardy_inequality_of_memLp {α p q β s : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k]
    (hα₀ : 0 < α) (hα₂ : α < 2) (hpq : p.HolderConjugate q)
    (hβp₁ : -p < β) (hβp₂ : β < p * α) (hβq₁ : -q < β) (hβq₂ : β < q * α)
    (hs : 0 < s) {u : ℝ → ℝ} (hu_meas : Measurable u)
    (hu : MemLp u (ENNReal.ofReal p) (weightMeasure α)) :
    ((∫ x, |u x| ^ p * hardyWeight α k p s β x : ℝ) : EReal) ≤
      (sobolevBregmanForm k p u : EReal) := by
  rw [ground_state_representation hα₀ hα₂ hpq hβp₁ hβp₂ hβq₁ hβq₂ hs hu_meas hu]
  calc ((∫ x, |u x| ^ p * hardyWeight α k p s β x : ℝ) : EReal)
      = ((∫ x, |u x| ^ p * hardyWeight α k p s β x : ℝ) : EReal) + 0 := (add_zero _).symm
    _ ≤ ((∫ x, |u x| ^ p * hardyWeight α k p s β x : ℝ) : EReal) +
          (groundStateRemainder k p q β s u : EReal) :=
        add_le_add le_rfl (EReal.coe_ennreal_nonneg _)

/-- Critical Hardy inequality (`β = α - 1`) on `L^p(weightMeasure α)` without an explicit
conjugate exponent parameter. -/
theorem crit_hardy_inequality_of_memLp {α p s : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k]
    (hα₀ : 0 < α) (hα₂ : α < 2) (hp : 1 < p) (hs : 0 < s) {u : ℝ → ℝ} (hu_meas : Measurable u)
    (hu : MemLp u (ENNReal.ofReal p) (weightMeasure α)) :
    ((∫ x, |u x| ^ p * critHardyWeight α k p s x : ℝ) : EReal) ≤
      (sobolevBregmanForm k p u : EReal) := by
  have hpq := holderConjugate_of_one_lt hp
  have hbp := critBeta_bounds hα₀ hp
  have hbq := critBeta_bounds hα₀ hpq.symm.lt
  simpa only [critHardyWeight_def] using
    hardy_inequality_of_memLp hα₀ hα₂ hpq hbp.1 hbp.2 hbq.1 hbq.2 hs hu_meas hu

/-- Every `hardyWeight α k p s β` with `β ∈ (-p, pα) ∩ (-q, qα)` and `0 < s` is a
`(k, p)`-Hardy weight. -/
theorem isHardyWeight_hardyWeight {α p q β s : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k]
    (hα₀ : 0 < α) (hα₂ : α < 2) (hpq : p.HolderConjugate q)
    (hβp₁ : -p < β) (hβp₂ : β < p * α) (hβq₁ : -q < β) (hβq₂ : β < q * α)
    (hs : 0 < s) : IsHardyWeight k p (hardyWeight α k p s β) :=
  ⟨measurable_hardyWeight α k p s β, locallyIntegrableOn_hardyWeight α k p s β, fun _ hu ↦
    hardy_inequality_of_memLp hα₀ hα₂ hpq hβp₁ hβp₂ hβq₁ hβq₂ hs hu.measurable
      (memLp_weightMeasure_of_isCompactlySupportedContinuousOn (ENNReal.ofReal p) hu)⟩

/-- Every critical weight `critHardyWeight α k p s` (`W_{k, p, s}`) is a `(k, p)`-Hardy weight. -/
theorem isHardyWeight_critHardyWeight {α p s : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k]
    (hα₀ : 0 < α) (hα₂ : α < 2) (hp : 1 < p) (hs : 0 < s) :
    IsHardyWeight k p (critHardyWeight α k p s) :=
  ⟨measurable_critHardyWeight α k p s, locallyIntegrableOn_critHardyWeight α k p s, fun _ hu ↦
    crit_hardy_inequality_of_memLp hα₀ hα₂ hp hs hu.measurable
      (memLp_weightMeasure_of_isCompactlySupportedContinuousOn (ENNReal.ofReal p) hu)⟩

end Papers.arxiv_2608_24389
