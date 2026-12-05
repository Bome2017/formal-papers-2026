module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Poland, Gordon Rogelberg, "Maximally
   heavy dynamics in the causal diamond", arXiv:2603.28853 (v1),
   https://arxiv.org/abs/2603.28853v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.DiracProba
public import Papers.arxiv_2603_28853.ClassicalMeasures
public import Papers.arxiv_2603_28853.CoherentStates
public import Papers.arxiv_2603_28853.Defs

import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Sharp Moment Bounds and Extremal Classical Measures

This module formalizes the moments $\tilde{\omega}_{j,k} = \int \eta_0^j \eta_1^k \,
d\nu(\boldsymbol{\eta})$ of classical OPE measures $\nu \in \mathcal{P}(\mathcal{D})^G$, sharp
upper and lower bounds across $j, k \in \mathbb{N}$, extremal measures $\nu^{(+)}$, $\nu^{(0)}$,
and $\nu^{(-)}$, and the explicit crossing-symmetric correlator witness `nuPlusCorrelator` built
from `coherentStateOPEMeasure nuPlus Δ` from Section 3.2 of Poland and Rogelberg,
`arXiv:2603.28853v1`, under standard Lean axioms.

## Main declarations

- `classicalMeasure_moment`, `classicalMeasure_moment_chiral`,
  `classicalMeasure_mixedMoment_nonneg`, `classicalMeasure_moment_le`,
  `classicalMeasure_pureMoment_ge`: moment symmetries and sharp bounds $\tilde{\omega}_{j,k} \le
  2^{(j+k-2)/2}$ and $\tilde{\omega}_{k,0} \ge 2^{-k/2}$.
- `nuPlus`, `nuZero`, `nuMinus`: extremal classical measures saturating the upper, pure lower, and
  mixed lower moment bounds.
- `nuPlusCorrelator`: canonical `CrossingCorrelator Δ` witness constructed from
  `coherentStateOPEMeasure nuPlus Δ` for every $\Delta > 0$.
- `integrable_gaussian1D`, `integral_gaussian1D`, `integral_abs_gaussian1D_sub_le`,
  `integral_abs_gaussian2D_sub_le`, `hasSum_mul_coherentSelfDualWeight`,
  `hasSum_sq_coherentSelfDualWeight_sub`, `tsum_coherentSelfDualWeight_mul_abs_le`,
  `integral_abs_gaussianSmoothDensity_nuPlusCorrelator_sub_le`: $L^1(\mathbb{R}^2)$ Gaussian
  smoothing error bounds for `nuPlusCorrelator`.

## Source correspondence

- `\label{cor:momentbounds}`: `classicalMeasure_moment`, `classicalMeasure_moment_le`,
  `classicalMeasure_pureMoment_ge`, `classicalMeasure_mixedMoment_nonneg`, `nuPlus`, `nuZero`,
  `nuMinus`, `nuPlusCorrelator`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_28853

open Filter Function MeasureTheory Set TopologicalSpace Topology
open scoped Real InnerProductSpace ENNReal

/-! ### 1. Moment bounds and extremal classical measures -/

/-- Rescaled moments $\tilde{\omega}_{j,k} = \int \eta_0^j \eta_1^k \, d\nu(\boldsymbol{\eta})$
of a probability measure $\nu$ on $\mathbb{R}^2$. -/
noncomputable def classicalMeasure_moment (ν : ProbabilityMeasure R2) (j k : ℕ) : ℝ :=
  ∫ η : R2, η 0 ^ j * η 1 ^ k ∂(ν : Measure R2)

theorem classicalMeasure_moment_def (ν : ProbabilityMeasure R2) (j k : ℕ) :
    classicalMeasure_moment ν j k = ∫ η : R2, η 0 ^ j * η 1 ^ k ∂(ν : Measure R2) := by rfl

private lemma measurable_monomial (j k : ℕ) : Measurable (fun η : R2 ↦ η 0 ^ j * η 1 ^ k) :=
  ((PiLp.continuous_apply 2 _ 0).measurable.pow_const j).mul
    ((PiLp.continuous_apply 2 _ 1).measurable.pow_const k)

private lemma integrable_monomial_of_isClassicalMeasure {ν : ProbabilityMeasure R2}
    (hν : IsClassicalMeasure ν) (j k : ℕ) :
    Integrable (fun η : R2 ↦ η 0 ^ j * η 1 ^ k) (ν : Measure R2) := by
  refine (integrable_const (Real.sqrt 2 ^ (j + k))).mono'
    (measurable_monomial j k).aestronglyMeasurable ?_
  filter_upwards [mem_ae_iff.mpr (isClassicalMeasure_iff.mp hν).1] with η hη
  rw [mem_classicalSquare_iff] at hη
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hη.1.1 j) (pow_nonneg hη.2.1 k)), pow_add]
  exact mul_le_mul (pow_le_pow_left₀ hη.1.1 hη.1.2 j) (pow_le_pow_left₀ hη.2.1 hη.2.2 k)
    (pow_nonneg hη.2.1 k) (pow_nonneg (Real.sqrt_nonneg 2) j)

theorem classicalMeasure_moment_chiral {ν : ProbabilityMeasure R2} (hν : IsClassicalMeasure ν)
    (j k : ℕ) : classicalMeasure_moment ν j k = classicalMeasure_moment ν k j := by
  rw [classicalMeasure_moment_def, classicalMeasure_moment_def]
  conv_lhs => rw [← (isClassicalMeasure_iff.mp hν).2.2]
  rw [integral_map measurable_chiralSwap.aemeasurable
    (measurable_monomial j k).aestronglyMeasurable]
  congr 1 with η; simp [mul_comm]

theorem classicalMeasure_mixedMoment_nonneg {ν : ProbabilityMeasure R2} (hν : IsClassicalMeasure ν)
    (j k : ℕ) : 0 ≤ classicalMeasure_moment ν j k := by
  rw [classicalMeasure_moment_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [mem_ae_iff.mpr (isClassicalMeasure_iff.mp hν).1] with η hη
  rw [mem_classicalSquare_iff] at hη
  exact mul_nonneg (pow_nonneg hη.1.1 j) (pow_nonneg hη.2.1 k)

private lemma orbit_average_moment_le {a b : ℝ} (ha : a ∈ Set.Icc 0 (Real.sqrt 2))
    (hb : b ∈ Set.Icc 0 (Real.sqrt 2)) {j k : ℕ} (hjk : 1 ≤ j + k) :
    (a ^ j * b ^ k + b ^ j * a ^ k + (Real.sqrt 2 - b) ^ j * (Real.sqrt 2 - a) ^ k +
      (Real.sqrt 2 - a) ^ j * (Real.sqrt 2 - b) ^ k) / 4 ≤
      2 ^ (((j + k : ℝ) - 2) / 2) := by
  have hr2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hr_pair (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      x ^ j * y ^ k + y ^ j * x ^ k ≤ x ^ (j + k) + y ^ (j + k) := by
    have hdiff : x ^ (j + k) + y ^ (j + k) - (x ^ j * y ^ k + y ^ j * x ^ k) =
        (x ^ j - y ^ j) * (x ^ k - y ^ k) := by rw [pow_add, pow_add]; ring
    have hprod : 0 ≤ (x ^ j - y ^ j) * (x ^ k - y ^ k) := by
      rcases le_total x y with hxy | hxy
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (pow_le_pow_left₀ hx hxy j))
          (sub_nonpos.mpr (pow_le_pow_left₀ hx hxy k))
      · exact mul_nonneg
          (sub_nonneg.mpr (pow_le_pow_left₀ hy hxy j))
          (sub_nonneg.mpr (pow_le_pow_left₀ hy hxy k))
    linarith
  have hterm (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) (Real.sqrt 2)) :
      x ^ (j + k) + (Real.sqrt 2 - x) ^ (j + k) ≤ Real.sqrt 2 ^ (j + k) := by
    set u := x / Real.sqrt 2
    have hu0 : 0 ≤ u := div_nonneg hx.1 hr2_pos.le
    have hu1 : u ≤ 1 := (div_le_one hr2_pos).mpr hx.2
    have hu_pow : u ^ (j + k) ≤ u := pow_le_of_le_one hu0 hu1 (by omega : j + k ≠ 0)
    have hv_pow : (1 - u) ^ (j + k) ≤ 1 - u :=
      pow_le_of_le_one (sub_nonneg.mpr hu1) (by linarith) (by omega : j + k ≠ 0)
    have hx_eq : x = Real.sqrt 2 * u := by dsimp [u]; field_simp [hr2_pos.ne']
    have hv_eq : Real.sqrt 2 - x = Real.sqrt 2 * (1 - u) := by rw [hx_eq]; ring
    rw [hv_eq, hx_eq, mul_pow, mul_pow, ← mul_add]
    exact mul_le_of_le_one_right (pow_nonneg hr2_pos.le _) (by linarith)
  have hp1 := hr_pair a b ha.1 hb.1
  have hp2 := hr_pair (Real.sqrt 2 - b) (Real.sqrt 2 - a) (sub_nonneg.mpr hb.2)
    (sub_nonneg.mpr ha.2)
  have ht1 := hterm a ha; have ht2 := hterm b hb
  have hr2_rpow : Real.sqrt 2 ^ (j + k) / 2 = 2 ^ (((j + k : ℝ) - 2) / 2) := by
    have hsqrt : Real.sqrt 2 ^ (j + k) = (2 : ℝ) ^ ((j + k : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ (j + k), ← Real.rpow_mul two_pos.le]
      congr 1; push_cast; ring
    rw [hsqrt, show (2 : ℝ) ^ ((j + k : ℝ) / 2) / 2 =
        (2 : ℝ) ^ ((j + k : ℝ) / 2) / (2 : ℝ) ^ (1 : ℝ) by norm_num,
      ← Real.rpow_sub two_pos]
    congr 1; ring
  linarith

/-- **Sharp upper moment bound (`\label{cor:momentbounds}`)**: for every classical measure
$\nu \in \mathcal{P}(\mathcal{D})^G$ and $j + k \ge 1$,
$\tilde{\omega}_{j,k} \le 2^{(j + k - 2)/2}$. -/
theorem classicalMeasure_moment_le {ν : ProbabilityMeasure R2} (hν : IsClassicalMeasure ν)
    {j k : ℕ} (hjk : 1 ≤ j + k) :
    classicalMeasure_moment ν j k ≤ 2 ^ (((j + k : ℝ) - 2) / 2) := by
  have hint_g (g : KleinFour) :
      Integrable (fun η : R2 ↦ (g • η) 0 ^ j * (g • η) 1 ^ k) (ν : Measure R2) :=
    (integrable_map_measure (measurable_monomial j k).aestronglyMeasurable
      (measurable_kleinFour_smul g).aemeasurable).mp
      (by rw [hν.map_kleinFour g]; exact integrable_monomial_of_isClassicalMeasure hν j k)
  have havg : classicalMeasure_moment ν j k =
      (4 : ℝ)⁻¹ * ∑ g : KleinFour,
        ∫ η : R2, (g • η) 0 ^ j * (g • η) 1 ^ k ∂(ν : Measure R2) := by
    have hterm (g : KleinFour) :
        (∫ η : R2, (g • η) 0 ^ j * (g • η) 1 ^ k ∂(ν : Measure R2)) =
          classicalMeasure_moment ν j k := by
      rw [classicalMeasure_moment_def]; conv_rhs => rw [← hν.map_kleinFour g]
      exact (integral_map (measurable_kleinFour_smul g).aemeasurable
        (measurable_monomial j k).aestronglyMeasurable).symm
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, card_kleinFour, nsmul_eq_mul]; ring
  have hsum_int : (∑ g : KleinFour, ∫ η : R2, (g • η) 0 ^ j * (g • η) 1 ^ k ∂(ν : Measure R2)) =
      ∫ η : R2, ∑ g : KleinFour, (g • η) 0 ^ j * (g • η) 1 ^ k ∂(ν : Measure R2) :=
    (integral_finsetSum Finset.univ fun g _ ↦ hint_g g).symm
  have hint_avg : Integrable
      (fun η : R2 ↦ (4 : ℝ)⁻¹ * ∑ g : KleinFour, (g • η) 0 ^ j * (g • η) 1 ^ k)
      (ν : Measure R2) :=
    (integrable_finsetSum Finset.univ fun g _ ↦ hint_g g).const_mul _
  rw [havg, hsum_int, ← integral_const_mul]
  refine (integral_mono_ae hint_avg (integrable_const ((2 : ℝ) ^ (((j + k : ℝ) - 2) / 2)))
    ?_).trans_eq (by simp)
  filter_upwards [mem_ae_iff.mpr (isClassicalMeasure_iff.mp hν).1] with η hη
  rw [mem_classicalSquare_iff] at hη
  have hsum_eq : (4 : ℝ)⁻¹ * ∑ g : KleinFour, (g • η) 0 ^ j * (g • η) 1 ^ k =
      (η 0 ^ j * η 1 ^ k + η 1 ^ j * η 0 ^ k + (Real.sqrt 2 - η 1) ^ j * (Real.sqrt 2 - η 0) ^ k +
        (Real.sqrt 2 - η 0) ^ j * (Real.sqrt 2 - η 1) ^ k) / 4 := by
    rw [sum_kleinFour]; simp; ring
  rw [hsum_eq]; exact orbit_average_moment_le hη.1 hη.2 hjk

/-- **Sharp lower pure moment bound (`\label{cor:momentbounds}`)**: for every classical measure
$\nu \in \mathcal{P}(\mathcal{D})^G$ and $k \ge 1$,
$2^{-k/2} \le \tilde{\omega}_{k,0} = \tilde{\omega}_{0,k}$. -/
theorem classicalMeasure_pureMoment_ge {ν : ProbabilityMeasure R2} (hν : IsClassicalMeasure ν)
    (k : ℕ) :
    2 ^ (-(k : ℝ) / 2) ≤ classicalMeasure_moment ν k 0 ∧
      2 ^ (-(k : ℝ) / 2) ≤ classicalMeasure_moment ν 0 k := by
  have hge : 2 ^ (-(k : ℝ) / 2) ≤ classicalMeasure_moment ν k 0 := by
    have hmean (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) (Real.sqrt 2)) :
        ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ k ≤ (x ^ k + (Real.sqrt 2 - x) ^ k) / 2 := by
      have hconv := (convexOn_pow k).2 (Set.mem_Ici.mpr hx.1)
        (Set.mem_Ici.mpr (sub_nonneg.mpr hx.2)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      dsimp only at hconv
      have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (Real.sqrt 2 - x) = Real.sqrt 2 / 2 := by
        rw [smul_eq_mul, smul_eq_mul]; ring
      have hlhs : (Real.sqrt 2 / 2) ^ k = ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ k := by
        congr 1; rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg_one,
          ← Real.rpow_add two_pos]; norm_num
      rw [hmid, hlhs, smul_eq_mul, smul_eq_mul] at hconv; linarith
    have hint0 : Integrable (fun η : R2 ↦ η 0 ^ k) (ν : Measure R2) := by
      simpa using integrable_monomial_of_isClassicalMeasure hν k 0
    have hint1 : Integrable (fun η : R2 ↦ (Real.sqrt 2 - η 0) ^ k) (ν : Measure R2) := by
      have hcomp := (integrable_map_measure (measurable_monomial k 0).aestronglyMeasurable
        measurable_reflChiral.aemeasurable).mp
        (by rw [hν.map_reflChiral]; exact integrable_monomial_of_isClassicalMeasure hν k 0)
      exact hcomp.congr (Filter.Eventually.of_forall fun η ↦ by
        simp only [Function.comp_apply, reflChiral_zero_coord, pow_zero, mul_one])
    have heq_refl : (∫ η : R2, (Real.sqrt 2 - η 0) ^ k ∂(ν : Measure R2)) =
        classicalMeasure_moment ν k 0 := by
      rw [classicalMeasure_moment_def]; conv_rhs => rw [← hν.map_reflChiral]
      rw [integral_map measurable_reflChiral.aemeasurable
        (measurable_monomial k 0).aestronglyMeasurable]; simp
    have hpow_eq : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ k = 2 ^ (-(k : ℝ) / 2) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 2 : ℝ))) k, ← Real.rpow_mul two_pos.le]
      congr 1; ring
    have havg_eq : classicalMeasure_moment ν k 0 =
        ∫ η : R2, (η 0 ^ k + (Real.sqrt 2 - η 0) ^ k) / 2 ∂(ν : Measure R2) := by
      rw [integral_div, integral_add hint0 hint1,
        show (∫ η : R2, η 0 ^ k ∂(ν : Measure R2)) = classicalMeasure_moment ν k 0 from by
          simp [classicalMeasure_moment_def], heq_refl]; ring
    rw [havg_eq, ← hpow_eq]
    refine le_trans (by simp) (integral_mono_ae
      (integrable_const (((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ k)) ((hint0.add hint1).div_const 2) ?_)
    filter_upwards [mem_ae_iff.mpr (isClassicalMeasure_iff.mp hν).1] with η hη
    rw [mem_classicalSquare_iff] at hη; exact hmean (η 0) hη.1
  exact ⟨hge, (classicalMeasure_moment_chiral hν k 0).symm ▸ hge⟩

private lemma symmetrizeDirac_two_point {p q : R2}
    (hc : chiralSwap p = p) (hr : reflR p = q) (hrc : reflChiral p = q) :
    (symmetrizeDirac p : Measure R2) =
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac p + (2 : ℝ≥0∞)⁻¹ • Measure.dirac q := by
  ext s hs
  rw [symmetrizeDirac_def, symmetrizeClassical_toMeasure, smul_apply, smul_eq_mul,
    sum_kleinFour_measure_apply, sum_kleinFour, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul]
  have hm (g : KleinFour) :
      ((diracProba p : Measure R2).map (fun x ↦ g • x)) s = Measure.dirac (g • p) s := by
    rw [Measure.map_apply (measurable_kleinFour_smul g) hs,
      diracProba_toMeasure_apply' _ (hs.preimage (measurable_kleinFour_smul g)),
      Measure.dirac_apply' _ hs]; rfl
  simp_rw [hm, kleinFour_id_smul, kleinFour_chiral_smul, kleinFour_refl_smul,
    kleinFour_reflChiral_smul, hc, hr, hrc]
  have h42 : (4 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ := by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
  calc (4 : ℝ≥0∞)⁻¹ *
        (Measure.dirac p s + Measure.dirac p s + Measure.dirac q s + Measure.dirac q s)
      = ((4 : ℝ≥0∞)⁻¹ * 2) * Measure.dirac p s + ((4 : ℝ≥0∞)⁻¹ * 2) * Measure.dirac q s := by ring
    _ = (2 : ℝ≥0∞)⁻¹ * Measure.dirac p s + (2 : ℝ≥0∞)⁻¹ * Measure.dirac q s := by rw [h42]

/-- Extremal classical measure $\nu^{(+)} = \frac{1}{2}(\delta_{(0, 0)} + \delta_{(\sqrt{2},
\sqrt{2})})$ saturating the upper moment bound. -/
noncomputable def nuPlus : ProbabilityMeasure R2 := symmetrizeDirac (vec2 0 0)

theorem nuPlus_def : nuPlus = symmetrizeDirac (vec2 0 0) := by rfl

theorem nuPlus_toMeasure :
    (nuPlus : Measure R2) =
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac (vec2 0 0) +
        (2 : ℝ≥0∞)⁻¹ • Measure.dirac (vec2 (Real.sqrt 2) (Real.sqrt 2)) := by
  rw [nuPlus_def]
  exact symmetrizeDirac_two_point (chiralSwap_vec2 0 0) (by rw [reflR_vec2, sub_zero])
    (by rw [reflChiral_vec2, sub_zero])

theorem isClassicalMeasure_nuPlus : IsClassicalMeasure nuPlus :=
  isClassicalMeasure_symmetrizeDirac (by simp [Real.sqrt_nonneg])

theorem classicalMeasure_moment_nuPlus {j k : ℕ} (hjk : 1 ≤ j + k) :
    classicalMeasure_moment nuPlus j k = 2 ^ (((j + k : ℝ) - 2) / 2) := by
  rw [classicalMeasure_moment_def, nuPlus_def,
    integral_symmetrizeDirac _ _ (measurable_monomial j k), sum_kleinFour]
  simp only [kleinFour_id_smul, kleinFour_chiral_smul, kleinFour_refl_smul,
    kleinFour_reflChiral_smul, chiralSwap_vec2, reflR_vec2, reflChiral_vec2, sub_zero,
    vec2_zero, vec2_one]
  have h00 : (0 : ℝ) ^ j * (0 : ℝ) ^ k = 0 := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [pow_zero, one_mul, zero_pow (by omega : k ≠ 0)]
    · rw [zero_pow hj.ne', zero_mul]
  rw [h00, zero_add, zero_add, ← pow_add, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast (2 ^ (1 / 2 : ℝ)) (j + k), ← Real.rpow_mul two_pos.le]
  push_cast
  rw [show (4 : ℝ)⁻¹ * (2 ^ ((1 / 2 : ℝ) * (j + k : ℝ)) + 2 ^ ((1 / 2 : ℝ) * (j + k : ℝ))) =
      2 ^ ((1 / 2 : ℝ) * (j + k : ℝ)) / (2 : ℝ) ^ (1 : ℝ) by norm_num; ring,
    ← Real.rpow_sub two_pos]
  congr 1; ring

/-- Extremal classical measure $\nu^{(0)} = \delta_{(1/\sqrt{2}, 1/\sqrt{2})}$ saturating the
lower pure moment bound. -/
noncomputable def nuZero : ProbabilityMeasure R2 :=
  diracProba (vec2 (1 / Real.sqrt 2) (1 / Real.sqrt 2))

theorem nuZero_def : nuZero = diracProba (vec2 (1 / Real.sqrt 2) (1 / Real.sqrt 2)) := by rfl

theorem isClassicalMeasure_nuZero : IsClassicalMeasure nuZero := by
  classical
  have hhalf : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
    rw [div_eq_div_iff (Real.sqrt_pos.mpr two_pos).ne' two_ne_zero]
    nlinarith [Real.sq_sqrt two_pos.le]
  have hmem : vec2 (1 / Real.sqrt 2) (1 / Real.sqrt 2) ∈ ClassicalSquare := by
    rw [mem_classicalSquare_iff, vec2_zero, vec2_one, hhalf]
    exact ⟨⟨by positivity, by linarith [Real.sqrt_nonneg 2]⟩,
      ⟨by positivity, by linarith [Real.sqrt_nonneg 2]⟩⟩
  have hrefl : reflR (vec2 (1 / Real.sqrt 2) (1 / Real.sqrt 2)) =
      vec2 (1 / Real.sqrt 2) (1 / Real.sqrt 2) := by
    rw [reflR_vec2, hhalf, r2_ext_iff]; simp only [vec2_zero, vec2_one]; constructor <;> ring
  rw [isClassicalMeasure_iff, nuZero_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [diracProba_toMeasure_apply' _ measurableSet_classicalSquare.compl]
    exact Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem) _
  · ext s hs
    rw [Measure.map_apply measurable_reflR hs,
      diracProba_toMeasure_apply' _ (hs.preimage measurable_reflR),
      diracProba_toMeasure_apply' _ hs, Set.indicator_apply, Set.indicator_apply,
      Set.mem_preimage, hrefl]
  · ext s hs
    rw [Measure.map_apply measurable_chiralSwap hs,
      diracProba_toMeasure_apply' _ (hs.preimage measurable_chiralSwap),
      diracProba_toMeasure_apply' _ hs, Set.indicator_apply, Set.indicator_apply,
      Set.mem_preimage, chiralSwap_vec2]

theorem classicalMeasure_moment_nuZero (k : ℕ) :
    classicalMeasure_moment nuZero k 0 = 2 ^ (-(k : ℝ) / 2) ∧
      classicalMeasure_moment nuZero 0 k = 2 ^ (-(k : ℝ) / 2) := by
  have h0 : classicalMeasure_moment nuZero k 0 = 2 ^ (-(k : ℝ) / 2) := by
    rw [classicalMeasure_moment_def, nuZero_def,
      show (diracProba (vec2 (1 / Real.sqrt 2) (1 / Real.sqrt 2)) : Measure R2) =
        Measure.dirac (vec2 (1 / Real.sqrt 2) (1 / Real.sqrt 2)) from by
        ext s hs; rw [diracProba_toMeasure_apply' _ hs, Measure.dirac_apply' _ hs],
      integral_dirac' _ _ (measurable_monomial k 0).stronglyMeasurable]
    rw [vec2_zero, vec2_one, pow_zero, mul_one, one_div, inv_pow, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast _ k, ← Real.rpow_mul two_pos.le, ← Real.rpow_neg (by positivity)]
    congr 1; ring
  exact ⟨h0, (classicalMeasure_moment_chiral isClassicalMeasure_nuZero k 0).symm ▸ h0⟩

/-- Extremal classical measure $\nu^{(-)} = \frac{1}{2}(\delta_{(0, \sqrt{2})} +
\delta_{(\sqrt{2}, 0)})$ saturating the mixed moment lower bound $\tilde{\omega}_{j,k} = 0$. -/
noncomputable def nuMinus : ProbabilityMeasure R2 := symmetrizeDirac (vec2 0 (Real.sqrt 2))

theorem nuMinus_def : nuMinus = symmetrizeDirac (vec2 0 (Real.sqrt 2)) := by rfl

theorem nuMinus_toMeasure :
    (nuMinus : Measure R2) =
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac (vec2 0 (Real.sqrt 2)) +
        (2 : ℝ≥0∞)⁻¹ • Measure.dirac (vec2 (Real.sqrt 2) 0) := by
  rw [nuMinus_def, symmetrizeDirac_def]
  ext s hs
  rw [symmetrizeClassical_toMeasure, smul_apply, smul_eq_mul, sum_kleinFour_measure_apply,
    sum_kleinFour, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  have hm (g : KleinFour) :
      ((diracProba (vec2 0 (Real.sqrt 2)) : Measure R2).map (fun x ↦ g • x)) s =
        Measure.dirac (g • vec2 0 (Real.sqrt 2)) s := by
    rw [Measure.map_apply (measurable_kleinFour_smul g) hs,
      diracProba_toMeasure_apply' _ (hs.preimage (measurable_kleinFour_smul g)),
      Measure.dirac_apply' _ hs]; rfl
  simp_rw [hm, kleinFour_id_smul, kleinFour_chiral_smul, kleinFour_refl_smul,
    kleinFour_reflChiral_smul, chiralSwap_vec2, reflR_vec2, reflChiral_vec2, sub_self, sub_zero]
  have h42 : (4 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ := by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
  calc (4 : ℝ≥0∞)⁻¹ * (Measure.dirac (vec2 0 (Real.sqrt 2)) s +
        Measure.dirac (vec2 (Real.sqrt 2) 0) s + Measure.dirac (vec2 0 (Real.sqrt 2)) s +
        Measure.dirac (vec2 (Real.sqrt 2) 0) s)
      = ((4 : ℝ≥0∞)⁻¹ * 2) * Measure.dirac (vec2 0 (Real.sqrt 2)) s +
          ((4 : ℝ≥0∞)⁻¹ * 2) * Measure.dirac (vec2 (Real.sqrt 2) 0) s := by ring
    _ = (2 : ℝ≥0∞)⁻¹ * Measure.dirac (vec2 0 (Real.sqrt 2)) s +
          (2 : ℝ≥0∞)⁻¹ * Measure.dirac (vec2 (Real.sqrt 2) 0) s := by rw [h42]

theorem isClassicalMeasure_nuMinus : IsClassicalMeasure nuMinus :=
  isClassicalMeasure_symmetrizeDirac (by simp [Real.sqrt_nonneg])

theorem classicalMeasure_moment_nuMinus {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) :
    classicalMeasure_moment nuMinus j k = 0 := by
  rw [classicalMeasure_moment_def, nuMinus_def,
    integral_symmetrizeDirac _ _ (measurable_monomial j k), sum_kleinFour]
  simp [zero_pow (Nat.pos_iff_ne_zero.mp hj), zero_pow (Nat.pos_iff_ne_zero.mp hk)]

private lemma measurable_ascPochhammer_eval_local (k : ℕ) :
    Measurable (fun x : ℝ ↦ (ascPochhammer ℝ k).eval x) := by
  induction k with
  | zero => simp [ascPochhammer_zero]
  | succ k ih =>
      simp_rw [ascPochhammer_succ_eval]; exact ih.mul (measurable_id.add measurable_const)

private lemma coherentStateOPEMeasure_chiral {ν : ProbabilityMeasure R2}
    (hν : IsClassicalMeasure ν) (Δ : ℝ) :
    (coherentStateOPEMeasure ν Δ).map chiralSwap = coherentStateOPEMeasure ν Δ := by
  ext s hs
  rw [Measure.map_apply measurable_chiralSwap hs, coherentStateOPEMeasure_def,
    Measure.sum_apply _ (hs.preimage measurable_chiralSwap), Measure.sum_apply _ hs]
  let w : ℕ × ℕ → R2 → ℝ≥0∞ := fun p η ↦
    ENNReal.ofReal (coherentSelfDualWeight (coherentExpCoord Δ (η 0)) p.1 *
      coherentSelfDualWeight (coherentExpCoord Δ (η 1)) p.2)
  let sh : ℕ × ℕ → R2 → R2 := fun p η ↦
    vec2 (coherentExpCoord Δ (η 0) + p.1) (coherentExpCoord Δ (η 1) + p.2)
  have hm_exp (i : Fin 2) : Measurable (fun η : R2 ↦ coherentExpCoord Δ (η i)) := by
    simp_rw [coherentExpCoord_apply]
    exact measurable_const.max
      ((measurable_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).measurable).div_const
        _)
  have hm_sh (p : ℕ × ℕ) : Measurable (sh p) := by
    have heq : sh p = fun η : R2 ↦
        WithLp.toLp 2 ![coherentExpCoord Δ (η 0) + p.1, coherentExpCoord Δ (η 1) + p.2] := by
      funext η; dsimp [sh]; rw [vec2_def]
    rw [heq]
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp
      (Measurable.of_eval fun i ↦ ?_)
    fin_cases i
    · exact (hm_exp 0).add measurable_const
    · exact (hm_exp 1).add measurable_const
  have hm_sw (k : ℕ) (i : Fin 2) :
      Measurable (fun η : R2 ↦ coherentSelfDualWeight (coherentExpCoord Δ (η i)) k) := by
    simp_rw [coherentSelfDualWeight_apply, coherentRadialCoeff_apply]
    exact (((measurable_const.pow (hm_exp i)).mul
      ((measurable_ascPochhammer_eval_local k).comp ((hm_exp i).const_mul 2))).div_const _).mul
        (measurable_const.pow ((hm_exp i).add measurable_const))
  have hm_w (p : ℕ × ℕ) : Measurable (w p) := ((hm_sw p.1 0).mul (hm_sw p.2 1)).ennreal_ofReal
  have hterm (p : ℕ × ℕ) :
      (((ν : Measure R2).withDensity (w p)).map (sh p)) (chiralSwap ⁻¹' s) =
        (((ν : Measure R2).withDensity (w p.swap)).map (sh p.swap)) s := by
    classical
    rw [Measure.map_apply (hm_sh p) (hs.preimage measurable_chiralSwap),
      Measure.map_apply (hm_sh p.swap) hs,
      withDensity_apply _ ((hs.preimage measurable_chiralSwap).preimage (hm_sh p)),
      withDensity_apply _ (hs.preimage (hm_sh p.swap))]
    have hpre : sh p ⁻¹' (chiralSwap ⁻¹' s) = chiralSwap ⁻¹' (sh p.swap ⁻¹' s) := by
      ext η; simp [sh, chiralSwap_vec2]
    rw [hpre, ← lintegral_indicator (hs.preimage (hm_sh p.swap)),
      ← lintegral_indicator ((hs.preimage (hm_sh p.swap)).preimage measurable_chiralSwap)]
    conv_rhs => rw [← (isClassicalMeasure_iff.mp hν).2.2]
    rw [lintegral_map ((hm_w p.swap).indicator (hs.preimage (hm_sh p.swap))) measurable_chiralSwap]
    congr 1 with η
    rw [Set.indicator_apply, Set.indicator_apply]
    simp only [Set.mem_preimage]
    split_ifs
    · dsimp [w]; simp only [chiralSwap_zero_coord, chiralSwap_one_coord, mul_comm]
    · rfl
  change (∑' p : ℕ × ℕ, (((ν : Measure R2).withDensity (w p)).map (sh p)) (chiralSwap ⁻¹' s)) =
    ∑' p : ℕ × ℕ, (((ν : Measure R2).withDensity (w p)).map (sh p)) s
  simp_rw [hterm]
  exact (Equiv.prodComm ℕ ℕ).tsum_eq
    fun p : ℕ × ℕ ↦ (((ν : Measure R2).withDensity (w p)).map (sh p)) s

/-- Canonical finite-dimension crossing correlator built from `coherentStateOPEMeasure nuPlus Δ`. -/
noncomputable def nuPlusCorrelator {Δ : ℝ} (hΔ : 0 < Δ) : CrossingCorrelator Δ where
  dim_pos := hΔ
  baseMeasure := ⟨coherentStateOPEMeasure nuPlus Δ,
    instIsProbabilityMeasureCoherentStateOPEMeasure nuPlus Δ⟩
  support_nonneg := coherentStateOPEMeasure_support_nonneg nuPlus Δ
  unnormSelfDual := 2
  unnormSelfDual_pos := two_pos
  identity_lower := by
    have hm : (coherentStateOPEMeasure nuPlus Δ) {(0 : R2)} ≥ (2 : ℝ≥0∞)⁻¹ := by
      rw [coherentStateOPEMeasure_def, Measure.sum_apply _ (measurableSet_singleton 0)]
      refine le_trans ?_ (le_tsum _ ((0, 0) : ℕ × ℕ))
      have hm_exp (i : Fin 2) : Measurable (fun η : R2 ↦ coherentExpCoord Δ (η i)) := by
        simp_rw [coherentExpCoord_apply]
        exact measurable_const.max ((measurable_const.mul
          (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).measurable).div_const _)
      have hm_sh : Measurable (fun η : R2 ↦
          vec2 (coherentExpCoord Δ (η 0) + (0 : ℕ)) (coherentExpCoord Δ (η 1) + (0 : ℕ))) := by
        have heq : (fun η : R2 ↦
            vec2 (coherentExpCoord Δ (η 0) + (0 : ℕ)) (coherentExpCoord Δ (η 1) + (0 : ℕ))) =
            fun η : R2 ↦ WithLp.toLp 2
              ![coherentExpCoord Δ (η 0) + (0 : ℕ), coherentExpCoord Δ (η 1) + (0 : ℕ)] := by
          funext η; rw [vec2_def]
        rw [heq]
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp
          (Measurable.of_eval fun i ↦ ?_)
        fin_cases i <;> exact (hm_exp _).add measurable_const
      rw [Measure.map_apply hm_sh (measurableSet_singleton 0),
        withDensity_apply _ ((measurableSet_singleton 0).preimage hm_sh)]
      refine le_trans ?_ (lintegral_mono_set (s := {(0 : R2)}) (fun _ hh ↦ Set.mem_preimage.mpr (by
        rw [Set.mem_singleton_iff] at hh ⊢; subst hh; simp [coherentExpCoord_apply])))
      rw [lintegral_singleton]
      have hw0 : ENNReal.ofReal (coherentSelfDualWeight (coherentExpCoord Δ ((0 : R2) 0)) 0 *
          coherentSelfDualWeight (coherentExpCoord Δ ((0 : R2) 1)) 0) = 1 := by
        simp [coherentExpCoord_apply, coherentSelfDualWeight_apply]
      have hnu0 : (nuPlus : Measure R2) {(0 : R2)} = (2 : ℝ≥0∞)⁻¹ := by
        rw [nuPlus_toMeasure, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
          Measure.dirac_apply' _ (measurableSet_singleton 0),
          Measure.dirac_apply' _ (measurableSet_singleton 0)]
        have hne : vec2 (Real.sqrt 2) (Real.sqrt 2) ≠ (0 : R2) := fun h ↦ by
          have := congrArg (fun p : R2 ↦ p 0) h; simp at this
        simp [hne]
      rw [hw0, hnu0, one_mul]
    have hr : (1 / 2 : ℝ) ≤ (coherentStateOPEMeasure nuPlus Δ).real {(0 : R2)} := by
      simpa [measureReal_def, ENNReal.toReal_inv] using
        ENNReal.toReal_mono (measure_ne_top (coherentStateOPEMeasure nuPlus Δ) _) hm
    change 1 ≤ 2 * (coherentStateOPEMeasure nuPlus Δ).real {(0 : R2)}; linarith
  chiral_symm := coherentStateOPEMeasure_chiral isClassicalMeasure_nuPlus Δ
  integrable_radial r₁ hr₁ r₂ hr₂ := by
    have heq := isClassicalMeasure_nuPlus.coherentStateCorrelatorRho_eq_integral_opeMeasure
      hΔ.le hr₁ hr₂
    have hpos : 0 < coherentStateCorrelatorRho nuPlus Δ r₁ r₂ := by
      rw [coherentStateCorrelatorRho_def]
      have hnn (η : R2) : 0 ≤ chiOfRho r₁ ^ (Δ * η 0 / Real.sqrt 2) *
          chiOfRho r₂ ^ (Δ * η 1 / Real.sqrt 2) :=
        mul_nonneg (Real.rpow_nonneg (chiOfRho_pos hr₁).le _)
          (Real.rpow_nonneg (chiOfRho_pos hr₂).le _)
      have hm : Measurable (fun η : R2 ↦ chiOfRho r₁ ^ (Δ * η 0 / Real.sqrt 2) *
          chiOfRho r₂ ^ (Δ * η 1 / Real.sqrt 2)) :=
        (measurable_const.pow ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).const_mul Δ
          |>.div_const _).measurable).mul
          (measurable_const.pow ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).const_mul Δ
            |>.div_const _).measurable)
      rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hnn)
          hm.aestronglyMeasurable,
        nuPlus_toMeasure, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
        lintegral_dirac' _ hm.ennreal_ofReal, lintegral_dirac' _ hm.ennreal_ofReal]
      have h2inv : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2 : ℝ) := by
        rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one]; norm_num
      have hc_nn : 0 ≤ chiOfRho r₁ ^ (Δ * Real.sqrt 2 / Real.sqrt 2) *
          chiOfRho r₂ ^ (Δ * Real.sqrt 2 / Real.sqrt 2) := by
        simpa only [vec2_zero, vec2_one] using hnn (vec2 (Real.sqrt 2) (Real.sqrt 2))
      simp only [vec2_zero, vec2_one, mul_zero, zero_div, Real.rpow_zero, mul_one,
        ENNReal.ofReal_one, smul_eq_mul]
      rw [h2inv, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num)
        (by positivity), ENNReal.toReal_ofReal (by positivity)]
      linarith
    by_contra hnot
    change ¬ Integrable _ (coherentStateOPEMeasure nuPlus Δ) at hnot
    rw [integral_undef hnot] at heq
    exact hpos.ne' heq
  crossing r₁ hr₁ r₂ hr₂ := by
    change (∫ h : R2, (r₁ / rhoStar) ^ (h 0) * (r₂ / rhoStar) ^ (h 1)
        ∂coherentStateOPEMeasure nuPlus Δ) =
      (chiOfRho r₁ * chiOfRho r₂) ^ Δ *
        (∫ h : R2, (rhoHat r₁ / rhoStar) ^ (h 0) * (rhoHat r₂ / rhoStar) ^ (h 1)
          ∂coherentStateOPEMeasure nuPlus Δ)
    rw [← isClassicalMeasure_nuPlus.coherentStateCorrelatorRho_eq_integral_opeMeasure hΔ.le hr₁ hr₂,
      ← isClassicalMeasure_nuPlus.coherentStateCorrelatorRho_eq_integral_opeMeasure hΔ.le
        (rhoHat_mem_Ioo hr₁) (rhoHat_mem_Ioo hr₂)]
    exact isClassicalMeasure_nuPlus.coherentStateCorrelatorRho_crossing Δ hr₁ hr₂

@[simp] theorem nuPlusCorrelator_baseMeasure {Δ : ℝ} (hΔ : 0 < Δ) :
    ((nuPlusCorrelator hΔ).baseMeasure : Measure R2) = coherentStateOPEMeasure nuPlus Δ := by
  rfl

@[simp] theorem nuPlusCorrelator_unnormSelfDual {Δ : ℝ} (hΔ : 0 < Δ) :
    (nuPlusCorrelator hΔ).unnormSelfDual = 2 := by
  rfl

/-! ### 2. Gaussian $L^1$ smoothing bounds for `nuPlusCorrelator` -/

/-- Lebesgue integrability of the normalized 1D Gaussian kernel `gaussian1D σ` for $\sigma > 0$. -/
theorem integrable_gaussian1D {σ : ℝ} (hσ : 0 < σ) : Integrable (gaussian1D σ) volume := by
  have hb : 0 < (2 * σ ^ 2)⁻¹ := by positivity
  rw [show gaussian1D σ =
      fun x : ℝ ↦ (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(2 * σ ^ 2)⁻¹ * x ^ 2) by
      ext x; rw [gaussian1D_apply]; congr 2; ring]
  exact (integrable_exp_neg_mul_sq hb).const_mul _

/-- Unit mass $\int_{\mathbb{R}} \Lambda_\sigma(x) \, dx = 1$ for $\sigma > 0$. -/
theorem integral_gaussian1D {σ : ℝ} (hσ : 0 < σ) : ∫ x : ℝ, gaussian1D σ x = 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [show (fun x : ℝ ↦ gaussian1D σ x) =
      fun x : ℝ ↦ (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(2 * σ ^ 2)⁻¹ * x ^ 2) by
      ext x; rw [gaussian1D_apply]; congr 2; ring,
    integral_const_mul, integral_gaussian]
  have hdiv : Real.pi / (2 * σ ^ 2)⁻¹ = 2 * Real.pi * σ ^ 2 := by
    rw [div_inv_eq_mul]; ring
  have hne : Real.sqrt (2 * Real.pi * σ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [hdiv, inv_mul_cancel₀ hne]

/-- 1D Gaussian $L^1$ shift bound
$\int_{\mathbb{R}} |\Lambda_\sigma(x - y) - \Lambda_\sigma(x - z)| \, dx \le |y - z| / \sigma$
for $\sigma > 0$. -/
theorem integral_abs_gaussian1D_sub_le {σ : ℝ} (hσ : 0 < σ) (y z : ℝ) :
    ∫ x : ℝ, |gaussian1D σ (x - y) - gaussian1D σ (x - z)| ≤ |y - z| / σ := by
  rcases eq_or_ne y z with rfl | hyz
  · simp
  wlog hzy : z < y generalizing y z
  · have hyz' : y < z := lt_of_le_of_ne (not_lt.mp hzy) hyz
    have hcomm : (fun x : ℝ ↦ |gaussian1D σ (x - y) - gaussian1D σ (x - z)|) =
        fun x : ℝ ↦ |gaussian1D σ (x - z) - gaussian1D σ (x - y)| := by
      ext x; exact abs_sub_comm _ _
    rw [hcomm, abs_sub_comm y z]
    exact this z y hyz.symm hyz'
  set δ : ℝ := y - z
  have hδ : 0 < δ := sub_pos.mpr hzy
  rw [abs_of_pos hδ,
    ← integral_add_right_eq_self
      (fun x : ℝ ↦ |gaussian1D σ (x - y) - gaussian1D σ (x - z)|) ((y + z) / 2)]
  have hshift_eq :
      (fun x : ℝ ↦ |gaussian1D σ (x + (y + z) / 2 - y) - gaussian1D σ (x + (y + z) / 2 - z)|) =
        fun x : ℝ ↦ |gaussian1D σ (x - δ / 2) - gaussian1D σ (x + δ / 2)| := by
    ext x
    have h1 : x + (y + z) / 2 - y = x - δ / 2 := by dsimp [δ]; ring
    have h2 : x + (y + z) / 2 - z = x + δ / 2 := by dsimp [δ]; ring
    rw [h1, h2]
  rw [hshift_eq]
  let g₁ : ℝ → ℝ := fun x ↦ gaussian1D σ (x - δ / 2)
  let g₂ : ℝ → ℝ := fun x ↦ gaussian1D σ (x + δ / 2)
  let f : ℝ → ℝ := fun x ↦ g₁ x - g₂ x
  have hg₁ : Integrable g₁ volume := (integrable_gaussian1D hσ).comp_sub_right (δ / 2)
  have hg₂ : Integrable g₂ volume := by
    simpa [g₂, sub_neg_eq_add] using (integrable_gaussian1D hσ).comp_sub_right (-(δ / 2))
  have hf : Integrable f volume := hg₁.sub hg₂
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsign : ∀ x : ℝ, 0 ≤ x → g₂ x ≤ g₁ x := by
    intro x hx
    dsimp [g₁, g₂]
    rw [gaussian1D_apply, gaussian1D_apply]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    rw [div_le_div_iff_of_pos_right (by positivity)]
    nlinarith
  have hsign_neg : ∀ x : ℝ, x < 0 → g₁ x ≤ g₂ x := by
    intro x hx
    dsimp [g₁, g₂]
    rw [gaussian1D_apply, gaussian1D_apply]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    rw [div_le_div_iff_of_pos_right (by positivity)]
    nlinarith
  have habs_eq (x : ℝ) : |f x| = 2 * (Set.Ici (0 : ℝ)).indicator f x - f x := by
    by_cases hx : 0 ≤ x
    · rw [Set.indicator_of_mem hx, abs_of_nonneg (sub_nonneg.mpr (hsign x hx))]; ring
    · have hle : f x ≤ 0 := sub_nonpos.mpr (hsign_neg x (lt_of_not_ge hx))
      rw [Set.indicator_of_notMem hx, abs_of_nonpos hle]; ring
  have hf_int_zero : ∫ x : ℝ, f x = 0 := by
    change ∫ x : ℝ, g₁ x - g₂ x = 0
    rw [integral_sub hg₁ hg₂]
    have h1 : ∫ x : ℝ, g₁ x = 1 := by
      dsimp [g₁]; rw [integral_sub_right_eq_self (gaussian1D σ) (δ / 2), integral_gaussian1D hσ]
    have h2 : ∫ x : ℝ, g₂ x = 1 := by
      dsimp [g₂]; rw [integral_add_right_eq_self (gaussian1D σ) (δ / 2), integral_gaussian1D hσ]
    rw [h1, h2, sub_self]
  have habs_int : (∫ x : ℝ, |f x|) = 2 * ∫ x in Set.Ici (0 : ℝ), f x := by
    rw [show (fun x : ℝ ↦ |f x|) = fun x : ℝ ↦ 2 * (Set.Ici (0 : ℝ)).indicator f x - f x from
        funext habs_eq,
      integral_sub ((hf.indicator measurableSet_Ici).const_mul 2) hf, integral_const_mul,
      integral_indicator measurableSet_Ici, hf_int_zero, sub_zero]
  have hset_sub : (∫ x in Set.Ici (0 : ℝ), f x) =
      (∫ x in Set.Ici (0 : ℝ), g₁ x) - ∫ x in Set.Ici (0 : ℝ), g₂ x :=
    integral_sub hg₁.integrableOn hg₂.integrableOn
  have hs1 : (∫ x in Set.Ici (0 : ℝ), g₁ x) = ∫ x in Set.Ici (-δ / 2), gaussian1D σ x := by
    rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ici,
      ← integral_add_right_eq_self
        (fun x : ℝ ↦ (Set.Ici (0 : ℝ)).indicator g₁ x) (δ / 2)]
    congr 1 with x
    dsimp [g₁]
    simp only [Set.indicator_apply, Set.mem_Ici]
    split_ifs with h1 h2 h2
    · congr 1; ring
    · exfalso; exact h2 (by linarith)
    · exfalso; exact h1 (by linarith)
    · rfl
  have hs2 : (∫ x in Set.Ici (0 : ℝ), g₂ x) = ∫ x in Set.Ici (δ / 2), gaussian1D σ x := by
    rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ici,
      ← integral_sub_right_eq_self
        (fun x : ℝ ↦ (Set.Ici (0 : ℝ)).indicator g₂ x) (δ / 2)]
    congr 1 with x
    dsimp [g₂]
    simp only [Set.indicator_apply, Set.mem_Ici]
    split_ifs with h1 h2 h2
    · congr 1; ring
    · exfalso; exact h2 (by linarith)
    · exfalso; exact h1 (by linarith)
    · rfl
  have hdisj : Disjoint (Set.Ico (-δ / 2) (δ / 2)) (Set.Ici (δ / 2)) :=
    (Set.Iio_disjoint_Ici le_rfl).mono Set.Ico_subset_Iio_self le_rfl
  have hunion : (∫ x in Set.Ici (-δ / 2), gaussian1D σ x) =
      (∫ x in Set.Ico (-δ / 2) (δ / 2), gaussian1D σ x) +
        ∫ x in Set.Ici (δ / 2), gaussian1D σ x := by
    rw [← setIntegral_union hdisj measurableSet_Ici
      (integrable_gaussian1D hσ).integrableOn (integrable_gaussian1D hσ).integrableOn,
      Set.Ico_union_Ici_eq_Ici (by linarith)]
  have hpt_le (x : ℝ) : gaussian1D σ x ≤ (2 * σ)⁻¹ := by
    rw [gaussian1D_apply]
    have hexp_le : Real.exp (-x ^ 2 / (2 * σ ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by positivity))
    have hsqrt_ge : 2 * σ ≤ Real.sqrt (2 * Real.pi * σ ^ 2) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * σ)]
      apply Real.sqrt_le_sqrt
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      nlinarith [sq_nonneg σ]
    have hinv_le : (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ ≤ (2 * σ)⁻¹ :=
      inv_anti₀ (by positivity) hsqrt_ge
    exact (mul_le_of_le_one_right (by positivity) hexp_le).trans hinv_le
  have hint_ico : (∫ x in Set.Ico (-δ / 2) (δ / 2), gaussian1D σ x) ≤ δ / (2 * σ) := by
    have hle : (∫ x in Set.Ico (-δ / 2) (δ / 2), gaussian1D σ x) ≤
        ∫ _ in Set.Ico (-δ / 2) (δ / 2), (2 * σ)⁻¹ :=
      setIntegral_mono_on (integrable_gaussian1D hσ).integrableOn
        (integrableOn_const (hs := measure_Ico_lt_top.ne)) measurableSet_Ico (fun x _ ↦ hpt_le x)
    have hconst : (∫ _ in Set.Ico (-δ / 2) (δ / 2), (2 * σ)⁻¹) = δ / (2 * σ) := by
      rw [setIntegral_const, Real.volume_real_Ico_of_le (by linarith), smul_eq_mul]
      ring
    exact hle.trans_eq hconst
  change (∫ x : ℝ, |f x|) ≤ δ / σ
  rw [habs_int, hset_sub, hs1, hs2, hunion, add_sub_cancel_right]
  calc 2 * (∫ x in Set.Ico (-δ / 2) (δ / 2), gaussian1D σ x)
      ≤ 2 * (δ / (2 * σ)) := mul_le_mul_of_nonneg_left hint_ico (by norm_num)
    _ = δ / σ := by ring

/-- 2D Gaussian $L^1$ shift bound
$\int_{\mathbb{R}^2} |\boldsymbol{\Lambda}_\sigma(\boldsymbol{x} - \boldsymbol{y}) -
\boldsymbol{\Lambda}_\sigma(\boldsymbol{x} - \boldsymbol{z})| \, d\boldsymbol{x} \le
(|y_0 - z_0| + |y_1 - z_1|) / \sigma$ for $\sigma > 0$. -/
theorem integral_abs_gaussian2D_sub_le {σ : ℝ} (hσ : 0 < σ) (y z : R2) :
    ∫ x : R2, |gaussian2D σ (x - y) - gaussian2D σ (x - z)| ≤
      (|y 0 - z 0| + |y 1 - z 1|) / σ := by
  let ψ : (ℝ × ℝ) ≃ᵐ R2 :=
    (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm.trans
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have hψ : MeasurePreserving ψ (volume.prod volume) volume :=
    (MeasureTheory.volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm.trans
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm
  let f₀ : ℝ → ℝ := fun u ↦ |gaussian1D σ (u - y 0) - gaussian1D σ (u - z 0)|
  let g₁ : ℝ → ℝ := fun v ↦ gaussian1D σ (v - y 1)
  let g₀ : ℝ → ℝ := fun u ↦ gaussian1D σ (u - z 0)
  let f₁ : ℝ → ℝ := fun v ↦ |gaussian1D σ (v - y 1) - gaussian1D σ (v - z 1)|
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpt (p : ℝ × ℝ) :
      |gaussian2D σ (ψ p - y) - gaussian2D σ (ψ p - z)| ≤
        f₀ p.1 * g₁ p.2 + g₀ p.1 * f₁ p.2 := by
    have h0 : (ψ p - y) 0 = p.1 - y 0 := rfl
    have h1 : (ψ p - y) 1 = p.2 - y 1 := rfl
    have hz0 : (ψ p - z) 0 = p.1 - z 0 := rfl
    have hz1 : (ψ p - z) 1 = p.2 - z 1 := rfl
    rw [gaussian2D_eq_mul_gaussian1D hσ.ne', gaussian2D_eq_mul_gaussian1D hσ.ne',
      h0, h1, hz0, hz1]
    set a₀ := gaussian1D σ (p.1 - y 0)
    set a₁ := gaussian1D σ (p.2 - y 1)
    set b₀ := gaussian1D σ (p.1 - z 0)
    set b₁ := gaussian1D σ (p.2 - z 1)
    have ha₁ : 0 ≤ a₁ := by dsimp [a₁]; rw [gaussian1D_apply]; positivity
    have hb₀ : 0 ≤ b₀ := by dsimp [b₀]; rw [gaussian1D_apply]; positivity
    calc |a₀ * a₁ - b₀ * b₁|
        = |(a₀ - b₀) * a₁ + b₀ * (a₁ - b₁)| := by ring_nf
      _ ≤ |(a₀ - b₀) * a₁| + |b₀ * (a₁ - b₁)| := abs_add_le _ _
      _ = |a₀ - b₀| * a₁ + b₀ * |a₁ - b₁| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha₁, abs_of_nonneg hb₀]
  have hf₀_int : Integrable f₀ volume :=
    (((integrable_gaussian1D hσ).comp_sub_right (y 0)).sub
      ((integrable_gaussian1D hσ).comp_sub_right (z 0))).abs
  have hg₁_int : Integrable g₁ volume := (integrable_gaussian1D hσ).comp_sub_right (y 1)
  have hg₀_int : Integrable g₀ volume := (integrable_gaussian1D hσ).comp_sub_right (z 0)
  have hf₁_int : Integrable f₁ volume :=
    (((integrable_gaussian1D hσ).comp_sub_right (y 1)).sub
      ((integrable_gaussian1D hσ).comp_sub_right (z 1))).abs
  have hp1_int : Integrable (fun p : ℝ × ℝ ↦ f₀ p.1 * g₁ p.2) (volume.prod volume) :=
    hf₀_int.mul_prod hg₁_int
  have hp2_int : Integrable (fun p : ℝ × ℝ ↦ g₀ p.1 * f₁ p.2) (volume.prod volume) :=
    hg₀_int.mul_prod hf₁_int
  have hL_int : Integrable (fun x : R2 ↦ |gaussian2D σ (x - y) - gaussian2D σ (x - z)|) volume :=
    (((integrable_gaussian2D hσ).comp_sub_right y).sub
      ((integrable_gaussian2D hσ).comp_sub_right z)).abs
  have hL_prod_int :
      Integrable (fun p : ℝ × ℝ ↦ |gaussian2D σ (ψ p - y) - gaussian2D σ (ψ p - z)|)
        (volume.prod volume) :=
    (hψ.integrable_comp_emb ψ.measurableEmbedding).mpr hL_int
  rw [← hψ.integral_comp']
  calc (∫ p : ℝ × ℝ, |gaussian2D σ (ψ p - y) - gaussian2D σ (ψ p - z)| ∂(volume.prod volume))
      ≤ ∫ p : ℝ × ℝ, (f₀ p.1 * g₁ p.2 + g₀ p.1 * f₁ p.2) ∂(volume.prod volume) :=
        integral_mono hL_prod_int (hp1_int.add hp2_int) hpt
    _ = (∫ p : ℝ × ℝ, f₀ p.1 * g₁ p.2 ∂(volume.prod volume)) +
          (∫ p : ℝ × ℝ, g₀ p.1 * f₁ p.2 ∂(volume.prod volume)) :=
        integral_add hp1_int hp2_int
    _ = (∫ u : ℝ, f₀ u) * (∫ v : ℝ, g₁ v) + (∫ u : ℝ, g₀ u) * (∫ v : ℝ, f₁ v) := by
        rw [integral_prod_mul, integral_prod_mul]
    _ ≤ (|y 0 - z 0| / σ) * 1 + 1 * (|y 1 - z 1| / σ) := by
        have hg₁_eq : ∫ v : ℝ, g₁ v = 1 := by
          dsimp [g₁]; rw [integral_sub_right_eq_self (gaussian1D σ) (y 1), integral_gaussian1D hσ]
        have hg₀_eq : ∫ u : ℝ, g₀ u = 1 := by
          dsimp [g₀]; rw [integral_sub_right_eq_self (gaussian1D σ) (z 0), integral_gaussian1D hσ]
        rw [hg₁_eq, hg₀_eq]
        gcongr
        · exact integral_abs_gaussian1D_sub_le hσ (y 0) (z 0)
        · exact integral_abs_gaussian1D_sub_le hσ (y 1) (z 1)
    _ = (|y 0 - z 0| + |y 1 - z 1|) / σ := by ring

private lemma two_mul_rhoStar_div_one_sub_rhoStar (a : ℝ) :
    2 * a * rhoStar / (1 - rhoStar) = (Real.sqrt 2 - 1) * a := by
  rw [one_sub_rhoStar, rhoStar_eq_sq]
  have h12 : (1 : ℝ) < Real.sqrt 2 :=
    Real.sqrt_one ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hne : Real.sqrt 2 - 1 ≠ 0 := sub_ne_zero.mpr h12.ne'
  field_simp [hne]

private lemma succ_mul_coherentSelfDualWeight (a : ℝ) (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * coherentSelfDualWeight a (k + 1) =
      (2 * a * rhoStar / (1 - rhoStar)) * coherentSelfDualWeight (a + 1 / 2) k := by
  rw [coherentSelfDualWeight_apply, coherentSelfDualWeight_apply,
    coherentRadialCoeff_apply, coherentRadialCoeff_apply]
  have hpoch : (ascPochhammer ℝ (k + 1)).eval (2 * a) =
      (2 * a) * (ascPochhammer ℝ k).eval (2 * (a + 1 / 2)) := by
    rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    congr 2; ring
  have hfour : (4 : ℝ) ^ (a + 1 / 2) = 2 * (4 : ℝ) ^ a := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 4),
      show (4 : ℝ) ^ (1 / 2 : ℝ) = 2 by
        rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    ring
  have hrho_half : rhoStar ^ (a + 1 / 2 + (k : ℝ)) =
      (Real.sqrt 2 - 1) * rhoStar ^ (a + (k : ℝ)) := by
    rw [show a + 1 / 2 + (k : ℝ) = (a + (k : ℝ)) + (1 / 2 : ℝ) by ring,
      Real.rpow_add rhoStar_pos, ← Real.sqrt_eq_rpow, sqrt_rhoStar, mul_comm]
  have hrho_succ : rhoStar ^ (a + ((k + 1 : ℕ) : ℝ)) =
      rhoStar * rhoStar ^ (a + (k : ℝ)) := by
    rw [Nat.cast_succ, show a + ((k : ℝ) + 1) = (a + (k : ℝ)) + 1 by ring,
      Real.rpow_add rhoStar_pos, Real.rpow_one, mul_comm]
  have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h1mr : 1 - rhoStar ≠ 0 := sub_ne_zero.mpr rhoStar_lt_one.ne'
  rw [hpoch, hfour, hrho_half, hrho_succ, hfac]
  have h1mr_eq : 2 * (Real.sqrt 2 - 1) = 1 - rhoStar := one_sub_rhoStar.symm
  calc ((k + 1 : ℕ) : ℝ) *
        (4 ^ a * (2 * a * (ascPochhammer ℝ k).eval (2 * (a + 1 / 2))) /
          (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ)) * (rhoStar * rhoStar ^ (a + (k : ℝ))))
      = 2 * a * rhoStar *
          (4 ^ a * (ascPochhammer ℝ k).eval (2 * (a + 1 / 2)) / (k.factorial : ℝ) *
            rhoStar ^ (a + (k : ℝ))) := by field_simp [hk1]
    _ = (2 * a * rhoStar / (1 - rhoStar)) * (2 * (Real.sqrt 2 - 1)) *
          (4 ^ a * (ascPochhammer ℝ k).eval (2 * (a + 1 / 2)) / (k.factorial : ℝ) *
            rhoStar ^ (a + (k : ℝ))) := by
        rw [h1mr_eq, div_mul_cancel₀ _ h1mr]
    _ = (2 * a * rhoStar / (1 - rhoStar)) *
          (2 * 4 ^ a * (ascPochhammer ℝ k).eval (2 * (a + 1 / 2)) / (k.factorial : ℝ) *
            ((Real.sqrt 2 - 1) * rhoStar ^ (a + (k : ℝ)))) := by ring

/-- Exact first moment $\sum_{k=0}^\infty k \, w_k(a) = \frac{2 a \rho_*}{1 - \rho_*}$. -/
theorem hasSum_mul_coherentSelfDualWeight (a : ℝ) :
    HasSum (fun k : ℕ ↦ (k : ℝ) * coherentSelfDualWeight a k)
      (2 * a * rhoStar / (1 - rhoStar)) := by
  have hshift : HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * coherentSelfDualWeight a (k + 1))
      (2 * a * rhoStar / (1 - rhoStar)) := by
    have h1 := (hasSum_coherentSelfDualWeight (a +
      1 / 2)).mul_left (2 * a * rhoStar / (1 - rhoStar))
    rw [mul_one] at h1
    exact h1.congr_fun fun k ↦ succ_mul_coherentSelfDualWeight a k
  refine (hasSum_nat_add_iff' 1).mp ?_
  simpa using hshift

/-- Exact variance $\sum_{k=0}^\infty w_k(a) (a + k - \sqrt{2} a)^2 = a / 2$. -/
theorem hasSum_sq_coherentSelfDualWeight_sub {a : ℝ} (ha : 0 ≤ a) :
    HasSum (fun k : ℕ ↦ coherentSelfDualWeight a k * (a + (k : ℝ) - Real.sqrt 2 * a) ^ 2)
      (a / 2) := by
  have _ := ha
  let μ : ℝ → ℝ := fun x ↦ 2 * x * rhoStar / (1 - rhoStar)
  have hμ_eq (x : ℝ) : μ x = (Real.sqrt 2 - 1) * x := two_mul_rhoStar_div_one_sub_rhoStar x
  have hshift2 :
      HasSum (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) *
          coherentSelfDualWeight a (k + 2))
        (μ a * μ (a + 1 / 2)) := by
    have h1 := (hasSum_coherentSelfDualWeight (a + 1)).mul_left (μ a * μ (a + 1 / 2))
    rw [mul_one] at h1
    refine h1.congr_fun fun k ↦ ?_
    have hstep1 := succ_mul_coherentSelfDualWeight a (k + 1)
    have hstep2 := succ_mul_coherentSelfDualWeight (a + 1 / 2) k
    have ha1 : a + 1 / 2 + 1 / 2 = a + 1 := by ring
    have hk1 : (((k + 2 : ℕ) : ℝ) - 1) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hk1]
    calc ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * coherentSelfDualWeight a (k + 2)
        = ((k + 1 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) * coherentSelfDualWeight a (k + 2)) := by ring
      _ = ((k + 1 : ℕ) : ℝ) * (μ a * coherentSelfDualWeight (a + 1 / 2) (k + 1)) := by
          rw [hstep1]
      _ = μ a * (((k + 1 : ℕ) : ℝ) * coherentSelfDualWeight (a + 1 / 2) (k + 1)) := by ring
      _ = μ a * (μ (a + 1 / 2) * coherentSelfDualWeight (a + 1 / 2 + 1 / 2) k) := by
          rw [hstep2]
      _ = (μ a * μ (a + 1 / 2)) * coherentSelfDualWeight (a + 1) k := by
          rw [ha1]; ring
  have hfact2 :
      HasSum (fun k : ℕ ↦ (k : ℝ) * ((k : ℝ) - 1) * coherentSelfDualWeight a k)
        (μ a * μ (a + 1 / 2)) := by
    refine (hasSum_nat_add_iff' 2).mp ?_
    have hrange :
        (∑ i ∈ Finset.range 2, (i : ℝ) * ((i : ℝ) - 1) * coherentSelfDualWeight a i) = 0 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      norm_num
    rw [hrange, sub_zero]
    exact hshift2
  have hlin :
      HasSum (fun k : ℕ ↦ (1 - 2 * μ a) * ((k : ℝ) * coherentSelfDualWeight a k))
        ((1 - 2 * μ a) * μ a) :=
    (hasSum_mul_coherentSelfDualWeight a).mul_left (1 - 2 * μ a)
  have hconst :
      HasSum (fun k : ℕ ↦ μ a ^ 2 * coherentSelfDualWeight a k) (μ a ^ 2 * 1) :=
    (hasSum_coherentSelfDualWeight a).mul_left (μ a ^ 2)
  have hcomb := (hfact2.add hlin).add hconst
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  have hsum_eq : μ a * μ (a + 1 / 2) + (1 - 2 * μ a) * μ a + μ a ^ 2 * 1 = a / 2 := by
    rw [hμ_eq a, hμ_eq (a + 1 / 2)]
    calc ((Real.sqrt 2 - 1) * a) * ((Real.sqrt 2 - 1) * (a + 1 / 2)) +
          (1 - 2 * ((Real.sqrt 2 - 1) * a)) * ((Real.sqrt 2 - 1) * a) +
          ((Real.sqrt 2 - 1) * a) ^ 2 * 1
        = (Real.sqrt 2 ^ 2 - 1) * a / 2 := by ring
      _ = (2 - 1) * a / 2 := by rw [hsq2]
      _ = a / 2 := by ring
  rw [hsum_eq] at hcomb
  refine hcomb.congr_fun fun k ↦ ?_
  have hd : a + (k : ℝ) - Real.sqrt 2 * a = (k : ℝ) - μ a := by
    rw [hμ_eq a]; ring
  rw [hd]
  ring

private lemma summable_and_tsum_coherentSelfDualWeight_mul_abs {a : ℝ} (ha : 0 ≤ a) :
    Summable (fun k : ℕ ↦ coherentSelfDualWeight a k * |a + (k : ℝ) - Real.sqrt 2 * a|) ∧
      (∑' k : ℕ, coherentSelfDualWeight a k * |a + (k : ℝ) - Real.sqrt 2 * a|) ≤
        Real.sqrt (a / 2) := by
  let w : ℕ → ℝ := coherentSelfDualWeight a
  let d : ℕ → ℝ := fun k ↦ a + (k : ℝ) - Real.sqrt 2 * a
  have hw_nn : ∀ k, 0 ≤ w k := coherentSelfDualWeight_nonneg ha
  have hpart : ∀ M : ℕ, ∑ k ∈ Finset.range M, w k * |d k| ≤ Real.sqrt (a / 2) := by
    intro M
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range M)
      (fun k ↦ Real.sqrt (w k)) (fun k ↦ Real.sqrt (w k) * |d k|)
    have h1 : (∑ k ∈ Finset.range M, Real.sqrt (w k) * (Real.sqrt (w k) * |d k|)) =
        ∑ k ∈ Finset.range M, w k * |d k| := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hw_nn k)]
    have h2 : (∑ k ∈ Finset.range M, Real.sqrt (w k) ^ 2) = ∑ k ∈ Finset.range M, w k := by
      refine Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (hw_nn k)
    have h3 : (∑ k ∈ Finset.range M, (Real.sqrt (w k) * |d k|) ^ 2) =
        ∑ k ∈ Finset.range M, w k * d k ^ 2 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (hw_nn k), sq_abs]
    rw [h1, h2, h3] at hcs
    have hw_le : ∑ k ∈ Finset.range M, w k ≤ 1 :=
      sum_le_hasSum (Finset.range M) (fun k _ ↦ hw_nn k) (hasSum_coherentSelfDualWeight a)
    have hd_le : ∑ k ∈ Finset.range M, w k * d k ^ 2 ≤ a / 2 :=
      sum_le_hasSum (Finset.range M) (fun k _ ↦ mul_nonneg (hw_nn k) (sq_nonneg _))
        (hasSum_sq_coherentSelfDualWeight_sub ha)
    have hsq_le : (∑ k ∈ Finset.range M, w k * |d k|) ^ 2 ≤ a / 2 := by
      calc (∑ k ∈ Finset.range M, w k * |d k|) ^ 2
          ≤ (∑ k ∈ Finset.range M, w k) * ∑ k ∈ Finset.range M, w k * d k ^ 2 := hcs
        _ ≤ 1 * (a / 2) := mul_le_mul hw_le hd_le
            (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw_nn k) (sq_nonneg _)) zero_le_one
        _ = a / 2 := one_mul _
    exact Real.le_sqrt_of_sq_le hsq_le
  have hnn : ∀ k : ℕ, 0 ≤ w k * |d k| := fun k ↦ mul_nonneg (hw_nn k) (abs_nonneg _)
  exact ⟨summable_of_sum_range_le hnn hpart, Real.tsum_le_of_sum_range_le hnn hpart⟩

/-- First absolute deviation bound
$\sum_{k=0}^\infty w_k(a) |a + k - \sqrt{2} a| \le \sqrt{a / 2}$ for $a \ge 0$. -/
theorem tsum_coherentSelfDualWeight_mul_abs_le {a : ℝ} (ha : 0 ≤ a) :
    (∑' k : ℕ, coherentSelfDualWeight a k * |a + (k : ℝ) - Real.sqrt 2 * a|) ≤
      Real.sqrt (a / 2) :=
  (summable_and_tsum_coherentSelfDualWeight_mul_abs ha).2

private lemma coherentSelfDualWeight_zero_left_local (k : ℕ) :
    coherentSelfDualWeight 0 k = if k = 0 then 1 else 0 := by
  rw [coherentSelfDualWeight_apply, coherentRadialCoeff_apply, mul_zero, ascPochhammer_eval_zero,
    zero_add]
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · simp [hk]

/-- Gaussian-smoothed $L^1(\mathbb{R}^2)$ error bound between `nuPlusCorrelator hΔ` and
`pullbackMeasure nuPlus Δ`:
$\|\boldsymbol{\Lambda}_\sigma * (\mu_{\Delta} - \nu^{(+)}_\Delta)\|_{L^1(\mathbb{R}^2)} \le
\sqrt{\Delta / 2} / \sigma$ for all $\Delta, \sigma > 0$. -/
theorem integral_abs_gaussianSmoothDensity_nuPlusCorrelator_sub_le
    {Δ σ : ℝ} (hΔ : 0 < Δ) (hσ : 0 < σ) :
    ∫ x : R2,
      |gaussianSmoothDensity σ ((nuPlusCorrelator hΔ).baseMeasure : Measure R2) x -
        gaussianSmoothDensity σ (pullbackMeasure nuPlus Δ) x| ≤
      Real.sqrt (Δ / 2) / σ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  let u : ℕ → ℝ := coherentSelfDualWeight Δ
  have hu_nn : ∀ k : ℕ, 0 ≤ u k := coherentSelfDualWeight_nonneg hΔ.le
  have hu_hasSum : HasSum u 1 := hasSum_coherentSelfDualWeight Δ
  have hu_sum : Summable u := hu_hasSum.summable
  let w : ℕ × ℕ → ℝ := fun p ↦ u p.1 * u p.2
  have hw_nn : ∀ p : ℕ × ℕ, 0 ≤ w p := fun p ↦ mul_nonneg (hu_nn p.1) (hu_nn p.2)
  have hw_sum : Summable w := summable_mul_of_summable_norm hu_sum.norm hu_sum.norm
  have hw_hasSum : HasSum w 1 := by
    have hm := hu_hasSum.mul hu_hasSum hw_sum
    rwa [one_mul] at hm
  have hope_eq (x : R2) :
      gaussianSmoothDensity σ ((nuPlusCorrelator hΔ).baseMeasure : Measure R2) x =
        (2 : ℝ)⁻¹ * (gaussian2D σ x +
          ∑' p : ℕ × ℕ, w p * gaussian2D σ (x - vec2 (Δ + p.1) (Δ + p.2))) := by
    rw [nuPlusCorrelator_baseMeasure, gaussianSmoothDensity_apply]
    have hcont : Continuous (fun y : R2 ↦ gaussian2D σ (x - y)) :=
      (continuous_gaussian2D σ).comp (continuous_const.sub continuous_id)
    have hint_ope : Integrable (fun y : R2 ↦ gaussian2D σ (x - y))
        (coherentStateOPEMeasure nuPlus Δ) := by
      refine (integrable_const ((2 * Real.pi * σ ^ 2)⁻¹)).mono'
        hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (gaussian2D_nonneg σ (x - y)), gaussian2D_apply]
      exact mul_le_of_le_one_right (by positivity) (Real.exp_zero ▸ Real.exp_le_exp.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
    rw [coherentStateOPEMeasure_def] at hint_ope ⊢
    rw [integral_sum_measure hint_ope]
    have hterm (p : ℕ × ℕ) :
        (∫ y : R2, gaussian2D σ (x - y)
          ∂(((nuPlus : Measure R2).withDensity fun η ↦
            ENNReal.ofReal (coherentSelfDualWeight (coherentExpCoord Δ (η 0)) p.1 *
              coherentSelfDualWeight (coherentExpCoord Δ (η 1)) p.2)).map
            (fun η ↦ vec2 (coherentExpCoord Δ (η 0) + p.1)
              (coherentExpCoord Δ (η 1) + p.2)))) =
        (2 : ℝ)⁻¹ * ((if p = (0, 0) then gaussian2D σ x else 0) +
          w p * gaussian2D σ (x - vec2 (Δ + p.1) (Δ + p.2))) := by
      let wp : R2 → ℝ≥0∞ := fun η ↦ ENNReal.ofReal
        (coherentSelfDualWeight (coherentExpCoord Δ (η 0)) p.1 *
          coherentSelfDualWeight (coherentExpCoord Δ (η 1)) p.2)
      let sh : R2 → R2 := fun η ↦
        vec2 (coherentExpCoord Δ (η 0) + p.1) (coherentExpCoord Δ (η 1) + p.2)
      have hm_exp (i : Fin 2) : Measurable (fun η : R2 ↦ coherentExpCoord Δ (η i)) := by
        simp_rw [coherentExpCoord_apply]
        exact measurable_const.max
          ((measurable_const.mul
            (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).measurable).div_const _)
      have hm_sh : Measurable sh := by
        have heq : sh = fun η : R2 ↦
            WithLp.toLp 2 ![coherentExpCoord Δ (η 0) + p.1, coherentExpCoord Δ (η 1) + p.2] := by
          funext η; dsimp [sh]; rw [vec2_def]
        rw [heq]
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp
          (Measurable.of_eval fun i ↦ ?_)
        fin_cases i <;> exact (hm_exp _).add measurable_const
      have hm_sw (k : ℕ) (i : Fin 2) :
          Measurable (fun η : R2 ↦ coherentSelfDualWeight (coherentExpCoord Δ (η i)) k) := by
        simp_rw [coherentSelfDualWeight_apply, coherentRadialCoeff_apply]
        exact (((measurable_const.pow (hm_exp i)).mul
          ((measurable_ascPochhammer_eval_local k).comp ((hm_exp i).const_mul 2))).div_const _).mul
            (measurable_const.pow ((hm_exp i).add measurable_const))
      have hm_wp : Measurable wp := ((hm_sw p.1 0).mul (hm_sw p.2 1)).ennreal_ofReal
      rw [integral_map hm_sh.aemeasurable hcont.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul hm_wp
          (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
        nuPlus_toMeasure]
      have hint_part (q : R2) :
          Integrable (fun η : R2 ↦ (wp η).toReal • gaussian2D σ (x - sh η))
            ((2 : ℝ≥0∞)⁻¹ • Measure.dirac q) :=
        (integrable_dirac eNorm_lt_top).smul_measure (by norm_num)
      have hsm : StronglyMeasurable (fun η : R2 ↦ (wp η).toReal • gaussian2D σ (x - sh η)) :=
        hm_wp.ennreal_toReal.stronglyMeasurable.smul
          (hcont.measurable.comp hm_sh).stronglyMeasurable
      rw [integral_add_measure (hint_part _) (hint_part _), integral_smul_measure,
        integral_smul_measure, integral_dirac' _ _ hsm, integral_dirac' _ _ hsm,
        ENNReal.toReal_inv, ENNReal.toReal_ofNat]
      simp only [smul_eq_mul]
      have h0_eval :
          (wp (vec2 0 0)).toReal * gaussian2D σ (x - sh (vec2 0 0)) =
            if p = (0, 0) then gaussian2D σ x else 0 := by
        have hexp0 : coherentExpCoord Δ 0 = 0 := by simp [coherentExpCoord_apply]
        have hw0 : (wp (vec2 0 0)).toReal = if p = (0, 0) then 1 else 0 := by
          dsimp [wp]
          simp only [vec2_zero, vec2_one, hexp0, coherentSelfDualWeight_zero_left_local]
          rcases p with ⟨a, b⟩
          by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]
        rw [hw0]
        by_cases hp0 : p = (0, 0)
        · subst hp0
          simp only [↓reduceIte, one_mul]
          dsimp [sh]; simp [hexp0]
        · simp [hp0]
      have hΔ_eval :
          (wp (vec2 (Real.sqrt 2) (Real.sqrt 2))).toReal *
              gaussian2D σ (x - sh (vec2 (Real.sqrt 2) (Real.sqrt 2))) =
            w p * gaussian2D σ (x - vec2 (Δ + p.1) (Δ + p.2)) := by
        have hexpΔ : coherentExpCoord Δ (Real.sqrt 2) = Δ := by
          rw [coherentExpCoord_apply]
          have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
          rw [mul_div_cancel_right₀ _ h2ne]; exact max_eq_right hΔ.le
        have hwΔ : (wp (vec2 (Real.sqrt 2) (Real.sqrt 2))).toReal = w p := by
          dsimp [wp, w, u]
          simp only [vec2_zero, vec2_one, hexpΔ]
          exact ENNReal.toReal_ofReal (mul_nonneg (hu_nn p.1) (hu_nn p.2))
        dsimp [sh]
        simp only [vec2_zero, vec2_one, hexpΔ]
        rw [hwΔ]
      rw [h0_eval, hΔ_eval]
      ring
    simp_rw [hterm, tsum_mul_left]
    congr 1
    have hs0 : HasSum (fun p : ℕ × ℕ ↦ if p = (0, 0) then gaussian2D σ x else 0)
        (gaussian2D σ x) :=
      hasSum_ite_eq ((0, 0) : ℕ × ℕ) (gaussian2D σ x)
    have hsum2 : Summable (fun p : ℕ × ℕ ↦ w p * gaussian2D σ (x - vec2 (Δ + p.1) (Δ + p.2))) := by
      refine Summable.of_norm_bounded (hw_sum.mul_left ((2 * Real.pi * σ ^ 2)⁻¹)) fun p ↦ ?_
      rw [norm_mul, Real.norm_of_nonneg (hw_nn p),
        Real.norm_of_nonneg (gaussian2D_nonneg σ _), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (hw_nn p)
      rw [gaussian2D_apply]
      exact mul_le_of_le_one_right (by positivity) (Real.exp_zero ▸ Real.exp_le_exp.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
    rw [hs0.summable.tsum_add hsum2, hs0.tsum_eq]
  have hpull_eq (x : R2) :
      gaussianSmoothDensity σ (pullbackMeasure nuPlus Δ) x =
        (2 : ℝ)⁻¹ * (gaussian2D σ x +
          gaussian2D σ (x - vec2 (Real.sqrt 2 * Δ) (Real.sqrt 2 * Δ))) := by
    rw [gaussianSmoothDensity_apply, pullbackMeasure_def]
    have hcont : Continuous (fun y : R2 ↦ gaussian2D σ (x - y)) :=
      (continuous_gaussian2D σ).comp (continuous_const.sub continuous_id)
    rw [integral_map (continuous_const_smul Δ).measurable.aemeasurable hcont.aestronglyMeasurable,
      nuPlus_toMeasure]
    have hint_part (q : R2) : Integrable (fun η : R2 ↦ gaussian2D σ (x - Δ • η))
        ((2 : ℝ≥0∞)⁻¹ • Measure.dirac q) :=
      (integrable_dirac eNorm_lt_top).smul_measure (by norm_num)
    have hsm : StronglyMeasurable (fun η : R2 ↦ gaussian2D σ (x - Δ • η)) :=
      (hcont.comp (continuous_const_smul Δ)).stronglyMeasurable
    rw [integral_add_measure (hint_part _) (hint_part _), integral_smul_measure,
      integral_smul_measure, integral_dirac' _ _ hsm, integral_dirac' _ _ hsm,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul, smul_eq_mul]
    simp only [vec2_smul, vec2_zero_zero, smul_zero, sub_zero, mul_comm Δ (Real.sqrt 2)]
    rw [← mul_add]
  let G : ℕ × ℕ → R2 → ℝ := fun p x ↦
    gaussian2D σ (x - vec2 (Δ + p.1) (Δ + p.2)) -
      gaussian2D σ (x - vec2 (Real.sqrt 2 * Δ) (Real.sqrt 2 * Δ))
  have hG_bound (p : ℕ × ℕ) (x : R2) : |G p x| ≤ 2 * (2 * Real.pi * σ ^ 2)⁻¹ := by
    have hle1 : gaussian2D σ (x - vec2 (Δ + p.1) (Δ + p.2)) ≤ (2 * Real.pi * σ ^ 2)⁻¹ := by
      rw [gaussian2D_apply]
      exact mul_le_of_le_one_right (by positivity) (Real.exp_zero ▸ Real.exp_le_exp.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
    have hle2 :
        gaussian2D σ (x - vec2 (Real.sqrt 2 * Δ) (Real.sqrt 2 * Δ)) ≤
          (2 * Real.pi * σ ^ 2)⁻¹ := by
      rw [gaussian2D_apply]
      exact mul_le_of_le_one_right (by positivity) (Real.exp_zero ▸ Real.exp_le_exp.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
    have hnn1 := gaussian2D_nonneg σ (x - vec2 (Δ + p.1) (Δ + p.2))
    have hnn2 := gaussian2D_nonneg σ (x - vec2 (Real.sqrt 2 * Δ) (Real.sqrt 2 * Δ))
    dsimp [G]
    rw [abs_le]; constructor <;> linarith
  have hsum_wG_norm (x : R2) : Summable (fun p : ℕ × ℕ ↦ ‖w p * G p x‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
      (hw_sum.mul_left (2 * (2 * Real.pi * σ ^ 2)⁻¹))
    rw [norm_mul, Real.norm_of_nonneg (hw_nn p), Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hG_bound p x) (hw_nn p)
  have hdiff_le (x : R2) :
      |gaussianSmoothDensity σ ((nuPlusCorrelator hΔ).baseMeasure : Measure R2) x -
          gaussianSmoothDensity σ (pullbackMeasure nuPlus Δ) x| ≤
        (2 : ℝ)⁻¹ * ∑' p : ℕ × ℕ, w p * |G p x| := by
    rw [hope_eq x, hpull_eq x]
    set c : ℝ := gaussian2D σ (x - vec2 (Real.sqrt 2 * Δ) (Real.sqrt 2 * Δ))
    have hc_sum : HasSum (fun p : ℕ × ℕ ↦ w p * c) c := by
      simpa using hw_hasSum.mul_right c
    have hsum1 : Summable (fun p : ℕ × ℕ ↦ w p * gaussian2D σ (x - vec2 (Δ + p.1) (Δ + p.2))) :=
      Summable.of_norm_bounded (hw_sum.mul_left ((2 * Real.pi * σ ^ 2)⁻¹)) fun p ↦ by
        rw [norm_mul, Real.norm_of_nonneg (hw_nn p),
          Real.norm_of_nonneg (gaussian2D_nonneg σ _), mul_comm, gaussian2D_apply]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity)
          (Real.exp_zero ▸ Real.exp_le_exp.mpr
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))))
          (hw_nn p)
    have hsub_eq :
        (2 : ℝ)⁻¹ * (gaussian2D σ x +
            ∑' p : ℕ × ℕ, w p * gaussian2D σ (x - vec2 (Δ + p.1) (Δ + p.2))) -
          (2 : ℝ)⁻¹ * (gaussian2D σ x + c) =
        (2 : ℝ)⁻¹ * ∑' p : ℕ × ℕ, w p * G p x := by
      rw [← hc_sum.tsum_eq,
        show (2 : ℝ)⁻¹ * (gaussian2D σ x +
            ∑' p : ℕ × ℕ, w p * gaussian2D σ (x - vec2 (Δ + p.1) (Δ + p.2))) -
          (2 : ℝ)⁻¹ * (gaussian2D σ x + ∑' p : ℕ × ℕ, w p * c) =
        (2 : ℝ)⁻¹ * ((∑' p : ℕ × ℕ, w p * gaussian2D σ (x - vec2 (Δ + p.1) (Δ + p.2))) -
          ∑' p : ℕ × ℕ, w p * c) by ring,
        ← hsum1.tsum_sub hc_sum.summable]
      congr 1; refine tsum_congr fun p ↦ ?_; dsimp [G, c]; ring
    rw [hsub_eq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have htsum_norm := norm_tsum_le_tsum_norm (hsum_wG_norm x)
    rw [Real.norm_eq_abs] at htsum_norm
    refine htsum_norm.trans_eq (tsum_congr fun p ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (hw_nn p), Real.norm_eq_abs]
  let lhsFn : R2 → ℝ := fun x ↦
    |gaussianSmoothDensity σ ((nuPlusCorrelator hΔ).baseMeasure : Measure R2) x -
      gaussianSmoothDensity σ (pullbackMeasure nuPlus Δ) x|
  have hlhs_int : Integrable lhsFn volume :=
    ((integrable_gaussianSmoothDensity hσ _).sub (integrable_gaussianSmoothDensity hσ _)).abs
  have hcont_G (p : ℕ × ℕ) : Continuous (G p) :=
    ((continuous_gaussian2D σ).comp (continuous_id.sub continuous_const)).sub
      ((continuous_gaussian2D σ).comp (continuous_id.sub continuous_const))
  have hmeas_term (p : ℕ × ℕ) :
      Measurable (fun x : R2 ↦ ENNReal.ofReal (w p * |G p x|)) :=
    ((hcont_G p).abs.const_mul (w p)).measurable.ennreal_ofReal
  have hofReal_lhs :
      ENNReal.ofReal (∫ x : R2, lhsFn x) ≤
        ENNReal.ofReal (2 : ℝ)⁻¹ *
          ∑' p : ℕ × ℕ, ∫⁻ x : R2, ENNReal.ofReal (w p * |G p x|) := by
    rw [ofReal_integral_eq_lintegral_ofReal hlhs_int
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)]
    have hpt_ennreal (x : R2) :
        ENNReal.ofReal (lhsFn x) ≤
          ENNReal.ofReal (2 : ℝ)⁻¹ * ∑' p : ℕ × ℕ, ENNReal.ofReal (w p * |G p x|) := by
      have hsum_abs : Summable (fun p : ℕ × ℕ ↦ w p * |G p x|) := by
        refine (hsum_wG_norm x).congr fun p ↦ ?_
        rw [norm_mul, Real.norm_of_nonneg (hw_nn p), Real.norm_eq_abs]
      calc ENNReal.ofReal (lhsFn x)
          ≤ ENNReal.ofReal ((2 : ℝ)⁻¹ * ∑' p : ℕ × ℕ, w p * |G p x|) :=
            ENNReal.ofReal_le_ofReal (hdiff_le x)
        _ = ENNReal.ofReal (2 : ℝ)⁻¹ * ENNReal.ofReal (∑' p : ℕ × ℕ, w p * |G p x|) :=
            ENNReal.ofReal_mul (by norm_num)
        _ = ENNReal.ofReal (2 : ℝ)⁻¹ * ∑' p : ℕ × ℕ, ENNReal.ofReal (w p * |G p x|) := by
            rw [ENNReal.ofReal_tsum_of_nonneg
              (fun p ↦ mul_nonneg (hw_nn p) (abs_nonneg _)) hsum_abs]
    calc (∫⁻ x : R2, ENNReal.ofReal (lhsFn x))
        ≤ ∫⁻ x : R2, ENNReal.ofReal (2 : ℝ)⁻¹ * ∑' p : ℕ × ℕ, ENNReal.ofReal (w p * |G p x|) :=
          lintegral_mono hpt_ennreal
      _ = ENNReal.ofReal (2 : ℝ)⁻¹ *
            ∫⁻ x : R2, ∑' p : ℕ × ℕ, ENNReal.ofReal (w p * |G p x|) :=
          lintegral_const_mul _ (Measurable.tsum hmeas_term)
      _ = ENNReal.ofReal (2 : ℝ)⁻¹ *
            ∑' p : ℕ × ℕ, ∫⁻ x : R2, ENNReal.ofReal (w p * |G p x|) := by
          rw [MeasureTheory.lintegral_tsum fun p ↦ (hmeas_term p).aemeasurable]
  let d : ℕ → ℝ := fun k ↦ |Δ + (k : ℝ) - Real.sqrt 2 * Δ|
  let v : ℕ → ℝ := fun k ↦ u k * d k
  have hv_nn : ∀ k : ℕ, 0 ≤ v k := fun k ↦ mul_nonneg (hu_nn k) (abs_nonneg _)
  obtain ⟨hv_sum, hv_tsum_le⟩ := summable_and_tsum_coherentSelfDualWeight_mul_abs hΔ.le
  let rhs : ℕ × ℕ → ℝ := fun p ↦ (v p.1 * u p.2 + u p.1 * v p.2) / σ
  have hrhs_nn : ∀ p : ℕ × ℕ, 0 ≤ rhs p := fun p ↦
    div_nonneg (add_nonneg (mul_nonneg (hv_nn p.1) (hu_nn p.2))
      (mul_nonneg (hu_nn p.1) (hv_nn p.2))) hσ.le
  have hsum_vu : Summable (fun p : ℕ × ℕ ↦ v p.1 * u p.2) :=
    summable_mul_of_summable_norm hv_sum.norm hu_sum.norm
  have hsum_uv : Summable (fun p : ℕ × ℕ ↦ u p.1 * v p.2) :=
    summable_mul_of_summable_norm hu_sum.norm hv_sum.norm
  have hrhs_sum : Summable rhs := (hsum_vu.add hsum_uv).div_const σ
  have hterm_le (p : ℕ × ℕ) :
      (∫⁻ x : R2, ENNReal.ofReal (w p * |G p x|)) ≤ ENNReal.ofReal (rhs p) := by
    have hint_p : Integrable (fun x : R2 ↦ w p * |G p x|) volume :=
      (((integrable_gaussian2D hσ).comp_sub_right _).sub
        ((integrable_gaussian2D hσ).comp_sub_right _)).abs.const_mul (w p)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_p
      (Filter.Eventually.of_forall fun _ ↦ mul_nonneg (hw_nn p) (abs_nonneg _)),
      integral_const_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2d := integral_abs_gaussian2D_sub_le hσ
      (vec2 (Δ + p.1) (Δ + p.2)) (vec2 (Real.sqrt 2 * Δ) (Real.sqrt 2 * Δ))
    simp only [vec2_zero, vec2_one] at h2d
    calc w p * ∫ x : R2, |G p x|
        ≤ w p * ((|Δ + (p.1 : ℝ) - Real.sqrt 2 * Δ| + |Δ + (p.2 : ℝ) - Real.sqrt 2 * Δ|) / σ) :=
          mul_le_mul_of_nonneg_left h2d (hw_nn p)
      _ = rhs p := by dsimp [rhs, w, v, d]; ring
  have hrhs_tsum_le : (∑' p : ℕ × ℕ, rhs p) ≤ 2 * Real.sqrt (Δ / 2) / σ := by
    have htsum_eq :
        (∑' p : ℕ × ℕ, rhs p) =
          ((∑' p : ℕ × ℕ, v p.1 * u p.2) + ∑' p : ℕ × ℕ, u p.1 * v p.2) / σ := by
      change (∑' p : ℕ × ℕ, (v p.1 * u p.2 + u p.1 * v p.2) / σ) = _
      rw [tsum_div_const, hsum_vu.tsum_add hsum_uv]
    have hprod1 : (∑' p : ℕ × ℕ, v p.1 * u p.2) = (∑' k : ℕ, v k) * (∑' k : ℕ, u k) :=
      (tsum_mul_tsum_of_summable_norm hv_sum.norm hu_sum.norm).symm
    have hprod2 : (∑' p : ℕ × ℕ, u p.1 * v p.2) = (∑' k : ℕ, u k) * (∑' k : ℕ, v k) :=
      (tsum_mul_tsum_of_summable_norm hu_sum.norm hv_sum.norm).symm
    rw [htsum_eq, hprod1, hprod2, hu_hasSum.tsum_eq, mul_one, one_mul]
    have hle1 : (∑' k : ℕ, v k) ≤ Real.sqrt (Δ / 2) := hv_tsum_le
    have hdiv : ((∑' k : ℕ, v k) + ∑' k : ℕ, v k) / σ ≤
      (Real.sqrt (Δ / 2) + Real.sqrt (Δ / 2)) / σ :=
      div_le_div_of_nonneg_right (add_le_add hle1 hle1) hσ.le
    refine hdiv.trans_eq ?_; ring
  have hfinal_ennreal :
      ENNReal.ofReal (∫ x : R2, lhsFn x) ≤ ENNReal.ofReal (Real.sqrt (Δ / 2) / σ) := by
    calc ENNReal.ofReal (∫ x : R2, lhsFn x)
        ≤ ENNReal.ofReal (2 : ℝ)⁻¹ *
            ∑' p : ℕ × ℕ, ∫⁻ x : R2, ENNReal.ofReal (w p * |G p x|) := hofReal_lhs
      _ ≤ ENNReal.ofReal (2 : ℝ)⁻¹ * ∑' p : ℕ × ℕ, ENNReal.ofReal (rhs p) :=
          mul_le_mul_of_nonneg_left (tsum_le_tsum hterm_le) zero_le
      _ = ENNReal.ofReal (2 : ℝ)⁻¹ * ENNReal.ofReal (∑' p : ℕ × ℕ, rhs p) := by
          rw [ENNReal.ofReal_tsum_of_nonneg hrhs_nn hrhs_sum]
      _ = ENNReal.ofReal ((2 : ℝ)⁻¹ * ∑' p : ℕ × ℕ, rhs p) :=
          (ENNReal.ofReal_mul (by norm_num)).symm
      _ ≤ ENNReal.ofReal ((2 : ℝ)⁻¹ * (2 * Real.sqrt (Δ / 2) / σ)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hrhs_tsum_le (by norm_num))
      _ = ENNReal.ofReal (Real.sqrt (Δ / 2) / σ) := by congr 1; ring
  exact (ENNReal.ofReal_le_ofReal_iff (div_nonneg (Real.sqrt_nonneg _) hσ.le)).mp hfinal_ennreal

end Papers.arxiv_2603_28853
