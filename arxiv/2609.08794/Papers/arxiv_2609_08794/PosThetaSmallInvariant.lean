module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Aurzada, Virginia Worf, "MA(1)
   processes with Laplace innovations conditioned to stay positive", arXiv:2609.08794v1,
   https://arxiv.org/abs/2609.08794v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2609_08794.PosThetaAR1Law

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Invariant Distribution of the Limiting Doob $h$-Transform Chain for $0 < \theta < 1$

Formalizes Theorem 1.2(i) of `arXiv:2609.08794`, constructing the left eigenfunction
`hTildePosSmall`, identifying the resulting Doob $h$-transform invariant measure with
`posSmallAR1Law θ`, and proving global uniqueness among invariant probability measures on
$\mathbb{R}$ via characteristic functions for $0 < \theta < 1$ and $\xi \in [0, 1)$.

## Main declarations

- `hTildePosSmall`, `isLeftEigenfunction_hTildePosSmall`: left eigenfunction equation on
  $\mathbb{R}$.
- `invariant_doobInvariantMeasure_posSmall`, `eq_posSmallAR1Law_of_invariant`: Doob invariant
  probability measure and uniqueness via characteristic functions.
- `theorem1_2_i`: Theorem 1.2(i) (`invariant_distribution`) on $\mathbb{R}$.

## Source correspondence

Corresponds to Theorem `\ref{invariant_distribution}`(i) (lines 231--240) and Section 3.4
`\ref{invariant distributions}` (lines 1034--1165) of `arXiv:2609.08794`.

-/

public section

namespace Papers.arxiv_2609_08794

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

/-! ### 3. Theorem 1.2(i): $0 < \theta < 1$, $\xi \in [0, 1)$, $\Omega = \mathbb{R}$ -/

/-- Left eigenfunction $\tilde{h}_{\theta, \xi}(x) = \mathbf{1}_{\{x > 0\}}
h_{\theta^{-1}, 1 - \xi}(-x)$ for $0 < \theta < 1$ and $\xi \in [0, 1)$. -/
noncomputable def hTildePosSmall (θ ξ x : ℝ) : ℝ :=
  if 0 < x then hPosLarge θ⁻¹ (1 - ξ) (-x) else 0

lemma hTildePosSmall_def (θ ξ x : ℝ) :
    hTildePosSmall θ ξ x = if 0 < x then hPosLarge θ⁻¹ (1 - ξ) (-x) else 0 := by
  unfold hTildePosSmall; rfl

lemma hTildePosSmall_eq {θ ξ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hξ1 : ξ < 1) (x : ℝ) :
    hTildePosSmall θ ξ x = hPosLarge θ⁻¹ (1 - ξ) (-x) := by
  have hinv1 : 1 < θ⁻¹ := (one_lt_inv₀ hθ0).mpr hθ1
  have h1ξ : 0 < 1 - ξ := sub_pos.mpr hξ1
  rw [hTildePosSmall_def]
  split_ifs with hx
  · rfl
  · exact (hPosLarge_eq_zero_of_nonneg hinv1 h1ξ (neg_nonneg.mpr (not_lt.mp hx))).symm

lemma hTildePosSmall_pos_of_pos {θ ξ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) {x : ℝ} (hx : 0 < x) :
    0 < hTildePosSmall θ ξ x := by
  have hinv1 : 1 < θ⁻¹ := (one_lt_inv₀ hθ0).mpr hθ1
  rw [hTildePosSmall_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
  exact hPosLarge_pos_of_neg hinv1 (sub_pos.mpr hξ1) (sub_le_self 1 hξ0) (neg_lt_zero.mpr hx)

lemma hTildePosSmall_nonneg {θ ξ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) (x : ℝ) :
    0 ≤ hTildePosSmall θ ξ x := by
  have hinv1 : 1 < θ⁻¹ := (one_lt_inv₀ hθ0).mpr hθ1
  rw [hTildePosSmall_def]
  split_ifs
  · exact hPosLarge_nonneg hinv1 (sub_pos.mpr hξ1) (sub_le_self 1 hξ0) (-x)
  · exact le_rfl

lemma measurable_hTildePosSmall {θ ξ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hξ1 : ξ < 1) :
    Measurable (hTildePosSmall θ ξ) := by
  have hinv1 : 1 < θ⁻¹ := (one_lt_inv₀ hθ0).mpr hθ1
  have heq : hTildePosSmall θ ξ = fun x ↦ hPosLarge θ⁻¹ (1 - ξ) (-x) :=
    funext (hTildePosSmall_eq hθ0 hθ1 hξ1)
  rw [heq]
  exact (continuous_hPosLarge hinv1 (sub_pos.mpr hξ1)).measurable.comp measurable_neg

/-- Left eigenfunction equation for $\tilde{h}_{\theta, \xi}$ on $\mathbb{R}$ when
$0 < \theta < 1$ and $\xi \in [0, 1)$. -/
theorem isLeftEigenfunction_hTildePosSmall {θ ξ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) :
    IsLeftEigenfunctionOn Set.univ θ ξ ((1 - ξ) * (1 - θ)) (hTildePosSmall θ ξ) := by
  rw [isLeftEigenfunctionOn_def]
  have hinv1 : 1 < θ⁻¹ := (one_lt_inv₀ hθ0).mpr hθ1
  have h1ξ0 : 0 < 1 - ξ := sub_pos.mpr hξ1
  have h1ξ1 : 1 - ξ ≤ 1 := sub_le_self 1 hξ0
  have heig := (isRightEigenfunction_def _ _ _ _).mp
    (isRightEigenfunction_hPosLarge hinv1 h1ξ0 h1ξ1)
  have hlam_eq : (1 - ξ) * (1 - θ) = (1 - (θ⁻¹)⁻¹) * (1 - ξ) := by
    rw [inv_inv]; ring
  intro y _
  rw [hTildePosSmall_eq hθ0 hθ1 hξ1 y, hlam_eq, heig (-y), Set.univ_inter]
  have hset_eq : (fun x : ℝ ↦ hTildePosSmall θ ξ x * laplaceDensity ξ x) =
      fun x : ℝ ↦ hPosLarge θ⁻¹ (1 - ξ) (-x) * laplaceDensity ξ x :=
    funext fun x ↦ by rw [hTildePosSmall_eq hθ0 hθ1 hξ1 x]
  have hm : MeasurableSet {x : ℝ | θ * x < y} :=
    measurableSet_lt (measurable_const.mul measurable_id) measurable_const
  have hrhs :
      (∫ x in {x : ℝ | θ * x < y}, hTildePosSmall θ ξ x * laplaceDensity ξ x) =
        ∫ x in {x : ℝ | θ * x < y}, hPosLarge θ⁻¹ (1 - ξ) (-x) * laplaceDensity ξ x :=
    setIntegral_congr_fun hm (fun x _ ↦ by rw [hTildePosSmall_eq hθ0 hθ1 hξ1 x])
  rw [hrhs, ← integral_indicator hm, ← integral_indicator measurableSet_Ioi]
  have hind_eq :
      ({x : ℝ | θ * x < y}.indicator (fun x ↦ hPosLarge θ⁻¹ (1 - ξ) (-x) * laplaceDensity ξ x)) =
        fun x ↦
          ((Ioi (θ⁻¹ * (-y))).indicator (fun z ↦ hPosLarge θ⁻¹ (1 - ξ) z) (-x)) *
            laplaceDensity ξ x := by
    ext x
    have hiff : θ * x < y ↔ θ⁻¹ * (-y) < -x := by
      constructor
      · intro h
        have := mul_lt_mul_of_pos_left h (inv_pos.mpr hθ0)
        rw [← mul_assoc, inv_mul_cancel₀ hθ0.ne', one_mul] at this
        linarith
      · intro h
        have : -x * (-1) < (θ⁻¹ * (-y)) * (-1) := by linarith
        have h1 : x < θ⁻¹ * y := by linarith
        have := mul_lt_mul_of_pos_left h1 hθ0
        rwa [← mul_assoc, mul_inv_cancel₀ hθ0.ne', one_mul] at this
    by_cases hx : x ∈ {x : ℝ | θ * x < y}
    · have hnx : -x ∈ Ioi (θ⁻¹ * (-y)) := hiff.mp hx
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hnx]
    · have hnx : -x ∉ Ioi (θ⁻¹ * (-y)) := fun h ↦ hx (hiff.mpr h)
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hnx, zero_mul]
  rw [hind_eq, integral_laplaceDensity_reflect]
  congr 1
  ext z
  by_cases hz : z ∈ Ioi (θ⁻¹ * (-y))
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
  · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, zero_mul]

lemma integrable_hTildePosSmall_mul_laplace {θ ξ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) :
    Integrable (fun x : ℝ ↦ hTildePosSmall θ ξ x * laplaceDensity ξ x) volume := by
  have hinv1 : 1 < θ⁻¹ := (one_lt_inv₀ hθ0).mpr hθ1
  obtain ⟨M, _, hM⟩ := exists_bound_hPosLarge hinv1 (sub_pos.mpr hξ1) (sub_le_self 1 hξ0)
  refine ((integrable_laplaceDensity ξ).const_mul M).mono'
    ((measurable_hTildePosSmall hθ0 hθ1 hξ1).mul
      (measurable_laplaceDensity ξ)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (hTildePosSmall_nonneg hθ0 hθ1 hξ0 hξ1 x)
    (laplaceDensity_nonneg hξ0 hξ1.le x))]
  refine mul_le_mul_of_nonneg_right ?_ (laplaceDensity_nonneg hξ0 hξ1.le x)
  rw [hTildePosSmall_eq hθ0 hθ1 hξ1 x]
  exact hM (-x)

lemma integrable_hPosSmall_mul_hTildePosSmall_mul_laplace {θ ξ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) :
    Integrable (fun x : ℝ ↦ hPosSmall θ ξ x * hTildePosSmall θ ξ x * laplaceDensity ξ x)
      volume := by
  have hinv1 : 1 < θ⁻¹ := (one_lt_inv₀ hθ0).mpr hθ1
  obtain ⟨M₁, hM₁_nn, hM₁⟩ := exists_bound_hPosSmall hθ0 hθ1 hξ0 hξ1
  obtain ⟨M₂, hM₂_nn, hM₂⟩ := exists_bound_hPosLarge hinv1 (sub_pos.mpr hξ1) (sub_le_self 1 hξ0)
  refine ((integrable_laplaceDensity ξ).const_mul (M₁ * M₂)).mono'
    ((((continuous_hPosSmall hθ0 hθ1 ξ).measurable.mul
      (measurable_hTildePosSmall hθ0 hθ1 hξ1)).mul
        (measurable_laplaceDensity ξ)).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  have hnn : 0 ≤ hPosSmall θ ξ x * hTildePosSmall θ ξ x * laplaceDensity ξ x :=
    mul_nonneg (mul_nonneg (hPosSmall_pos hθ0 hθ1 hξ0 hξ1 x).le
      (hTildePosSmall_nonneg hθ0 hθ1 hξ0 hξ1 x)) (laplaceDensity_nonneg hξ0 hξ1.le x)
  change ‖hPosSmall θ ξ x * hTildePosSmall θ ξ x * laplaceDensity ξ x‖ ≤
    M₁ * M₂ * laplaceDensity ξ x
  rw [Real.norm_of_nonneg hnn]
  refine mul_le_mul_of_nonneg_right ?_ (laplaceDensity_nonneg hξ0 hξ1.le x)
  refine mul_le_mul (hM₁ x) ?_ (hTildePosSmall_nonneg hθ0 hθ1 hξ0 hξ1 x) hM₁_nn
  rw [hTildePosSmall_eq hθ0 hθ1 hξ1 x]
  exact hM₂ (-x)

lemma integral_pos_hPosSmall_mul_hTildePosSmall_mul_laplace {θ ξ : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1) (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) :
    0 < ∫ x : ℝ, hPosSmall θ ξ x * hTildePosSmall θ ξ x * laplaceDensity ξ x := by
  have hint := integrable_hPosSmall_mul_hTildePosSmall_mul_laplace hθ0 hθ1 hξ0 hξ1
  have hnn : 0 ≤ᵐ[volume] fun x : ℝ ↦
      hPosSmall θ ξ x * hTildePosSmall θ ξ x * laplaceDensity ξ x :=
    ae_of_all _ fun x ↦
      mul_nonneg (mul_nonneg (hPosSmall_pos hθ0 hθ1 hξ0 hξ1 x).le
        (hTildePosSmall_nonneg hθ0 hθ1 hξ0 hξ1 x)) (laplaceDensity_nonneg hξ0 hξ1.le x)
  rw [integral_pos_iff_support_of_nonneg_ae hnn hint]
  have hsub : Ioi (0 : ℝ) ⊆
      Function.support fun x : ℝ ↦ hPosSmall θ ξ x * hTildePosSmall θ ξ x * laplaceDensity ξ x := by
    intro x hx
    rw [Function.mem_support]
    have hx0 : 0 < x := mem_Ioi.mp hx
    have h1 : 0 < hPosSmall θ ξ x := hPosSmall_pos hθ0 hθ1 hξ0 hξ1 x
    have h2 : 0 < hTildePosSmall θ ξ x := hTildePosSmall_pos_of_pos hθ0 hθ1 hξ0 hξ1 hx0
    have h3 : 0 < laplaceDensity ξ x := by
      rw [laplaceDensity_of_pos ξ hx0]
      exact mul_pos (sub_pos.mpr hξ1) (Real.exp_pos (-x))
    exact (mul_pos (mul_pos h1 h2) h3).ne'
  exact lt_of_lt_of_le (by simp) (measure_mono hsub)

/-- The Doob $h$-transform reduced transition kernel on $\mathbb{R}$ for $0 < \theta < 1$ and
$\xi \in [0, 1)$ is a Markov kernel. -/
lemma isMarkovKernel_reducedLimKernel_posSmall_univ {θ ξ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) :
    IsMarkovKernel (reducedLimKernel θ ξ (hPosSmall θ ξ) ((1 - ξ) * (1 - θ))) := by
  have hmk := isMarkovKernel_reducedLimKernel_posSmall hθ0 hθ1 hξ0 hξ1
  refine ⟨fun x ↦ ⟨?_⟩⟩
  let x' : (Set.univ : Set ℝ) := ⟨x, Set.mem_univ x⟩
  have h1 : reducedLimKernelOn Set.univ MeasurableSet.univ θ ξ (hPosSmall θ ξ)
      ((1 - ξ) * (1 - θ)) x' Set.univ = 1 :=
    measure_univ
  rwa [reducedLimKernelOn_apply_set, Subtype.coe_image_univ] at h1

theorem invariant_doobInvariantMeasure_posSmall {θ ξ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) :
    IsProbabilityMeasure (doobInvariantMeasure ξ (hPosSmall θ ξ) (hTildePosSmall θ ξ)) ∧
      (reducedLimKernel θ ξ (hPosSmall θ ξ) ((1 - ξ) * (1 - θ))).Invariant
        (doobInvariantMeasure ξ (hPosSmall θ ξ) (hTildePosSmall θ ξ)) :=
  invariant_doob_of_left_eigenfunction_univ hξ0 hξ1.le (mul_pos (sub_pos.mpr hξ1) (sub_pos.mpr hθ1))
    (continuous_hPosSmall hθ0 hθ1 ξ).measurable (hPosSmall_pos hθ0 hθ1 hξ0 hξ1)
    (measurable_hTildePosSmall hθ0 hθ1 hξ1) (hTildePosSmall_nonneg hθ0 hθ1 hξ0 hξ1)
    (isLeftEigenfunction_hTildePosSmall hθ0 hθ1 hξ0 hξ1)
    (fun _ ↦ (integrable_hTildePosSmall_mul_laplace hθ0 hθ1 hξ0 hξ1).integrableOn)
    (integrable_hPosSmall_mul_hTildePosSmall_mul_laplace hθ0 hθ1 hξ0 hξ1)
    (integral_pos_hPosSmall_mul_hTildePosSmall_mul_laplace hθ0 hθ1 hξ0 hξ1)

private lemma reducedLimKernel_posSmall_Ioi_zero_pos {θ ξ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) (x : ℝ) :
    0 < reducedLimKernel θ ξ (hPosSmall θ ξ) ((1 - ξ) * (1 - θ)) x (Ioi 0) := by
  have hh_meas : Measurable (hPosSmall θ ξ) := (continuous_hPosSmall hθ0 hθ1 ξ).measurable
  rw [reducedLimKernel_apply_set hh_meas x (Ioi 0)]
  let a : ℝ := max 0 (θ * x)
  have ha_sub : Ioi a ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi (le_max_left 0 (θ * x))
  have hpos_a :
      0 < ∫⁻ y in Ioi a, doobKernelDensity θ ξ (hPosSmall θ ξ) ((1 - ξ) * (1 - θ)) x y := by
    have hmeas_d : Measurable (doobKernelDensity θ ξ (hPosSmall θ ξ) ((1 - ξ) * (1 - θ)) x) :=
      (measurable_doobKernelDensity hh_meas).comp (measurable_const.prodMk measurable_id)
    rw [← lintegral_indicator measurableSet_Ioi, lintegral_pos_iff_support (hmeas_d.indicator
      measurableSet_Ioi)]
    have hsub_supp : Ioi a ⊆ Function.support ((Ioi a).indicator
        (doobKernelDensity θ ξ (hPosSmall θ ξ) ((1 - ξ) * (1 - θ)) x)) := by
      intro y hy
      rw [Function.mem_support, Set.indicator_of_mem hy]
      have hy0 : 0 < y := lt_of_le_of_lt (le_max_left 0 (θ * x)) (mem_Ioi.mp hy)
      have hyθ : θ * x < y := lt_of_le_of_lt (le_max_right 0 (θ * x)) (mem_Ioi.mp hy)
      rw [doobKernelDensity_def, ite_eq_left_iff.mpr fun h ↦ absurd hyθ h]
      refine (ENNReal.ofReal_pos.mpr ?_).ne'
      have h1 : 0 < hPosSmall θ ξ y := hPosSmall_pos hθ0 hθ1 hξ0 hξ1 y
      have h2 : 0 < hPosSmall θ ξ x := hPosSmall_pos hθ0 hθ1 hξ0 hξ1 x
      have h3 : 0 < (1 - ξ) * (1 - θ) := mul_pos (sub_pos.mpr hξ1) (sub_pos.mpr hθ1)
      have h4 : 0 < laplaceDensity ξ y := by
        rw [laplaceDensity_of_pos ξ hy0]
        exact mul_pos (sub_pos.mpr hξ1) (Real.exp_pos (-y))
      positivity
    exact lt_of_lt_of_le (by simp) (measure_mono hsub_supp)
  refine lt_of_lt_of_le hpos_a ?_
  exact lintegral_mono_set ha_sub

private lemma reducedLimKernel_posSmall_Ioi_zero_eq_one {θ ξ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) {x : ℝ} (hx : 0 < x) :
    reducedLimKernel θ ξ (hPosSmall θ ξ) ((1 - ξ) * (1 - θ)) x (Ioi 0) = 1 := by
  have := isMarkovKernel_reducedLimKernel_posSmall_univ hθ0 hθ1 hξ0 hξ1
  have hh_meas : Measurable (hPosSmall θ ξ) := (continuous_hPosSmall hθ0 hθ1 ξ).measurable
  have hcompl :
      reducedLimKernel θ ξ (hPosSmall θ ξ) ((1 - ξ) * (1 - θ)) x (Ioi (0 : ℝ))ᶜ = 0 := by
    rw [reducedLimKernel_apply_set hh_meas x (Ioi 0)ᶜ]
    refine (setLIntegral_eq_zero_iff' measurableSet_Ioi.compl ?_).mpr ?_
    · exact ((measurable_doobKernelDensity hh_meas).comp
        (measurable_const.prodMk measurable_id)).aemeasurable
    · refine ae_of_all _ fun y hy ↦ ?_
      rw [mem_compl_iff, mem_Ioi, not_lt] at hy
      have hnot : ¬ θ * x < y := not_lt.mpr (hy.trans (mul_pos hθ0 hx).le)
      rw [doobKernelDensity_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
  have hsplit := measure_add_measure_compl
    (μ := reducedLimKernel θ ξ (hPosSmall θ ξ) ((1 - ξ) * (1 - θ)) x)
    (measurableSet_Ioi (a := (0 : ℝ)))
  rwa [hcompl, add_zero, measure_univ] at hsplit

private lemma ae_pos_of_invariant_posSmall {θ ξ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) {π : Measure ℝ} [IsProbabilityMeasure π]
    (hπ : (reducedLimKernel θ ξ (hPosSmall θ ξ) ((1 - ξ) * (1 - θ))).Invariant π) :
    ∀ᵐ x ∂π, 0 < x := by
  let κ := reducedLimKernel θ ξ (hPosSmall θ ξ) ((1 - ξ) * (1 - θ))
  have hA : π (Ioi 0) = π (Ioi 0) + ∫⁻ x in (Ioi 0)ᶜ, κ x (Ioi 0) ∂π := by
    conv_lhs => rw [← hπ, Measure.bind_apply measurableSet_Ioi (Kernel.aemeasurable κ)]
    rw [← lintegral_add_compl _ measurableSet_Ioi]
    congr 1
    have hcongr :
        (∫⁻ x in Ioi 0, κ x (Ioi 0) ∂π) = ∫⁻ _ in Ioi 0, (1 : ℝ≥0∞) ∂π :=
      setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦
        reducedLimKernel_posSmall_Ioi_zero_eq_one hθ0 hθ1 hξ0 hξ1 (mem_Ioi.mp hx)
    rw [hcongr, setLIntegral_const, one_mul]
  have hint_zero : ∫⁻ x in (Ioi 0)ᶜ, κ x (Ioi 0) ∂π = 0 := by
    have hfin : π (Ioi 0) ≠ ⊤ := measure_ne_top π _
    exact (ENNReal.add_right_inj hfin).mp (by simpa only [add_zero] using hA.symm)
  have hae_zero : ∀ᵐ x ∂(π.restrict (Ioi 0)ᶜ), κ x (Ioi 0) = 0 :=
    (ae_restrict_iff' measurableSet_Ioi.compl).mpr
      ((setLIntegral_eq_zero_iff' measurableSet_Ioi.compl
        (Kernel.measurable_coe κ measurableSet_Ioi).aemeasurable).mp hint_zero)
  have hae_pos : ∀ᵐ x ∂(π.restrict (Ioi 0)ᶜ), 0 < κ x (Ioi 0) :=
    ae_of_all _ (reducedLimKernel_posSmall_Ioi_zero_pos hθ0 hθ1 hξ0 hξ1)
  have hfalse : ∀ᵐ x ∂(π.restrict (Ioi 0)ᶜ), False := by
    filter_upwards [hae_zero, hae_pos] with x hx0 hxp
    exact hxp.ne' hx0
  have hcompl_zero : π (Ioi 0)ᶜ = 0 := by
    have h := ae_iff.mp hfalse
    simpa [Measure.restrict_apply_univ] using h
  rw [ae_iff]
  exact hcompl_zero

private lemma integral_char_reducedLimKernel_posSmall {θ ξ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) {x : ℝ} (hx : 0 < x) (t : ℝ) :
    ∫ y : ℝ, Complex.exp ((t * y : ℝ) * Complex.I)
        ∂(reducedLimKernel θ ξ (hPosSmall θ ξ) ((1 - ξ) * (1 - θ)) x) =
      Complex.exp ((θ * t * x : ℝ) * Complex.I) *
        ((1 : ℂ) / (1 - Complex.I * ((1 - θ) * t : ℝ))) := by
  have hh_meas : Measurable (hPosSmall θ ξ) := (continuous_hPosSmall hθ0 hθ1 ξ).measurable
  have hd_meas : Measurable (doobKernelDensity θ ξ (hPosSmall θ ξ) ((1 - ξ) * (1 - θ)) x) :=
    (measurable_doobKernelDensity hh_meas).comp (measurable_const.prodMk measurable_id)
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have h1ξ : 0 < 1 - ξ := sub_pos.mpr hξ1
  have hlam : 0 < (1 - ξ) * (1 - θ) := mul_pos h1ξ h1θ
  have := isMarkovKernel_reducedLimKernel_posSmall_univ hθ0 hθ1 hξ0 hξ1
  rw [reducedLimKernel_apply hh_meas x,
    integral_withDensity_eq_integral_toReal_smul hd_meas
      (ae_of_all _ fun y ↦ by rw [doobKernelDensity_def]; split_ifs <;> simp)]
  have hdens_eq : ∀ y : ℝ,
      (doobKernelDensity θ ξ (hPosSmall θ ξ) ((1 - ξ) * (1 - θ)) x y).toReal =
        (Ioi 0).indicator (fun u ↦ (1 - θ)⁻¹ * Real.exp (-((1 - θ)⁻¹ * u))) (y - θ * x) := by
    intro y
    rw [doobKernelDensity_def]
    by_cases hy : θ * x < y
    · have hy0 : 0 < y := lt_trans (mul_pos hθ0 hx) hy
      have hyx : 0 < y - θ * x := sub_pos.mpr hy
      have hr :
          hPosSmall θ ξ y / hPosSmall θ ξ x * (1 / ((1 - ξ) * (1 - θ))) * laplaceDensity ξ y =
            (1 - θ)⁻¹ * Real.exp (-((1 - θ)⁻¹ * (y - θ * x))) := by
        rw [hPosSmall_of_pos θ ξ hy0, hPosSmall_of_pos θ ξ hx, laplaceDensity_of_pos ξ hy0]
        have hexp : Real.exp (θ / (θ - 1) * y) / Real.exp (θ / (θ - 1) * x) * Real.exp (-y) =
            Real.exp (-((1 - θ)⁻¹ * (y - θ * x))) := by
          rw [← Real.exp_sub, ← Real.exp_add]
          congr 1
          have hθ1_ne : θ - 1 ≠ 0 := (sub_neg.mpr hθ1).ne
          have h1θ_ne : 1 - θ ≠ 0 := h1θ.ne'
          field_simp [hθ1_ne, h1θ_ne]
          ring
        calc Real.exp (θ / (θ - 1) * y) / Real.exp (θ / (θ - 1) * x) *
              (1 / ((1 - ξ) * (1 - θ))) * ((1 - ξ) * Real.exp (-y))
            = (Real.exp (θ / (θ - 1) * y) / Real.exp (θ / (θ - 1) * x) * Real.exp (-y)) *
                ((1 - ξ) / ((1 - ξ) * (1 - θ))) := by ring
          _ = Real.exp (-((1 - θ)⁻¹ * (y - θ * x))) * (1 - θ)⁻¹ := by
                rw [hexp]
                congr 1
                field_simp [h1ξ.ne', h1θ.ne']
          _ = (1 - θ)⁻¹ * Real.exp (-((1 - θ)⁻¹ * (y - θ * x))) := mul_comm _ _
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h, hr,
        ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr h1θ.le) (Real.exp_pos _).le),
        Set.indicator_of_mem (mem_Ioi.mpr hyx)]
    · have hyx : ¬ 0 < y - θ * x := fun h ↦ hy (sub_pos.mp h)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy, ENNReal.toReal_zero,
        Set.indicator_of_notMem hyx]
  have hsub :
      (∫ y : ℝ,
        (doobKernelDensity θ ξ (hPosSmall θ ξ) ((1 - ξ) * (1 - θ)) x y).toReal •
          Complex.exp ((t * y : ℝ) * Complex.I)) =
        ∫ y : ℝ,
          (Ioi 0).indicator (fun u ↦
            ((1 - θ)⁻¹ * Real.exp (-((1 - θ)⁻¹ * u))) •
              Complex.exp ((t * (θ * x + u) : ℝ) * Complex.I)) (y - θ * x) := by
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [hdens_eq y]
    by_cases hy : y - θ * x ∈ Ioi 0
    · simp only [Set.indicator_of_mem hy, add_sub_cancel]
    · simp [Set.indicator_of_notMem hy]
  rw [hsub, integral_sub_right_eq_self]
  have hfactor :
      (fun u : ℝ ↦ (Ioi 0).indicator (fun u ↦
          ((1 - θ)⁻¹ * Real.exp (-((1 - θ)⁻¹ * u))) •
            Complex.exp ((t * (θ * x + u) : ℝ) * Complex.I)) u) =
        fun u : ℝ ↦
          Complex.exp ((θ * t * x : ℝ) * Complex.I) *
            ((Ioi 0).indicator (fun u ↦
              ((1 - θ)⁻¹ * Real.exp (-((1 - θ)⁻¹ * u))) •
                Complex.exp ((t * u : ℝ) * Complex.I)) u) := by
    ext u
    by_cases hu : u ∈ Ioi 0
    · simp only [Set.indicator_of_mem hu, Complex.real_smul]
      have hexp :
          Complex.exp ((t * (θ * x + u) : ℝ) * Complex.I) =
            Complex.exp ((θ * t * x : ℝ) * Complex.I) * Complex.exp ((t * u : ℝ) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hexp]
      ring
    · simp [Set.indicator_of_notMem hu]
  rw [hfactor, integral_const_mul, integral_indicator measurableSet_Ioi,
    ← TauCeti.Probability.integral_expMeasure_eq_integral_Ioi (inv_pos.mpr h1θ)
      (fun u : ℝ ↦ Complex.exp ((t * u : ℝ) * Complex.I))]
  simp only [Complex.ofReal_mul]
  rw [← charFun_apply_real t, TauCeti.Probability.charFun_expMeasure (inv_pos.mpr h1θ) t]
  congr 1
  have h1θC : (1 - (θ : ℂ)) ≠ 0 := by exact_mod_cast h1θ.ne'
  push_cast
  field_simp [h1θC]

private lemma charFun_recur_of_invariant_posSmall {θ ξ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) {π : Measure ℝ} [IsProbabilityMeasure π]
    (hπ : (reducedLimKernel θ ξ (hPosSmall θ ξ) ((1 - ξ) * (1 - θ))).Invariant π) (t : ℝ) :
    charFun π t =
      charFun π (θ * t) * ((1 : ℂ) / (1 - Complex.I * ((1 - θ) * t : ℝ))) := by
  let κ := reducedLimKernel θ ξ (hPosSmall θ ξ) ((1 - ξ) * (1 - θ))
  have hcont : Continuous fun y : ℝ ↦ Complex.exp ((t * y : ℝ) * Complex.I) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul_const Complex.I)
  have hint : Integrable (fun y : ℝ ↦ Complex.exp ((t * y : ℝ) * Complex.I)) (π.bind κ) := by
    have hbind : π.bind κ = π := hπ
    rw [hbind]
    refine Integrable.of_bound hcont.aestronglyMeasurable 1 (ae_of_all _ fun y ↦ ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  have hleft : charFun π t = ∫ y : ℝ, Complex.exp ((t * y : ℝ) * Complex.I) ∂(π.bind κ) := by
    have hbind : π.bind κ = π := hπ
    rw [hbind, charFun_apply_real]
    simp only [Complex.ofReal_mul]
  rw [hleft, Measure.integral_bind (Kernel.aemeasurable κ) hint]
  have hcongr :
      (fun x : ℝ ↦ ∫ y : ℝ, Complex.exp ((t * y : ℝ) * Complex.I) ∂κ x) =ᵐ[π]
        fun x : ℝ ↦
          Complex.exp (((θ * t) * x : ℝ) * Complex.I) *
            ((1 : ℂ) / (1 - Complex.I * ((1 - θ) * t : ℝ))) := by
    filter_upwards [ae_pos_of_invariant_posSmall hθ0 hθ1 hξ0 hξ1 hπ] with x hx
    exact integral_char_reducedLimKernel_posSmall hθ0 hθ1 hξ0 hξ1 hx t
  rw [integral_congr_ae hcongr, integral_mul_const, charFun_apply_real (θ * t)]
  simp only [Complex.ofReal_mul]

private lemma eq_posSmallAR1Law_of_charFun_recur {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {π : Measure ℝ} [IsProbabilityMeasure π]
    (hrec : ∀ t : ℝ,
      charFun π t = charFun π (θ * t) * ((1 : ℂ) / (1 - Complex.I * ((1 - θ) * t : ℝ)))) :
    π = posSmallAR1Law θ := by
  have : IsProbabilityMeasure (posSmallAR1Law θ) := isProbabilityMeasure_posSmallAR1Law hθ0 hθ1
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  let c : ℝ → ℂ := fun s ↦ (1 : ℂ) / (1 - Complex.I * ((1 - θ) * s : ℝ))
  have hc_norm : ∀ s : ℝ, ‖c s‖ ≤ 1 := fun s ↦ by
    have hden_ge : 1 ≤ ‖1 - Complex.I * (((1 - θ) * s : ℝ) : ℂ)‖ := by
      have hre : (1 - Complex.I * (((1 - θ) * s : ℝ) : ℂ)).re = 1 := by simp
      calc (1 : ℝ) = |(1 - Complex.I * (((1 - θ) * s : ℝ) : ℂ)).re| := by rw [hre, abs_one]
        _ ≤ ‖1 - Complex.I * (((1 - θ) * s : ℝ) : ℂ)‖ := Complex.abs_re_le_norm _
    rw [show c s = (1 : ℂ) / (1 - Complex.I * (((1 - θ) * s : ℝ) : ℂ)) from rfl,
      norm_div, norm_one]
    exact div_le_one_of_le₀ hden_ge (norm_nonneg _)
  have hiter : ∀ (φ : ℝ → ℂ),
      (∀ s : ℝ, φ s = φ (θ * s) * c s) →
        ∀ n : ℕ, ∀ s : ℝ, φ s = φ (θ ^ n * s) * ∏ k ∈ Finset.range n, c (θ ^ k * s) := by
    intro φ hφ n s
    induction n generalizing s with
    | zero => simp
    | succ n ih =>
      calc φ s = φ (θ * s) * c s := hφ s
        _ = (φ (θ ^ n * (θ * s)) * ∏ k ∈ Finset.range n, c (θ ^ k * (θ * s))) * c s := by
          rw [ih (θ * s)]
        _ = φ (θ ^ (n + 1) * s) *
            ((∏ k ∈ Finset.range n, c (θ ^ (k + 1) * s)) * c (θ ^ 0 * s)) := by
          rw [show θ ^ n * (θ * s) = θ ^ (n + 1) * s by rw [pow_succ]; ring, pow_zero, one_mul,
            mul_assoc]
          congr 2
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          rw [show θ ^ k * (θ * s) = θ ^ (k + 1) * s by rw [pow_succ]; ring]
        _ = φ (θ ^ (n + 1) * s) * ∏ k ∈ Finset.range (n + 1), c (θ ^ k * s) := by
          rw [Finset.prod_range_succ']
  have hnorm_le : ∀ n : ℕ,
      ‖charFun π t - charFun (posSmallAR1Law θ) t‖ ≤
        ‖charFun π (θ ^ n * t) - charFun (posSmallAR1Law θ) (θ ^ n * t)‖ := by
    intro n
    have h1 := hiter (charFun π) hrec n t
    have h2 := hiter (charFun (posSmallAR1Law θ)) (charFun_posSmallAR1Law_recur hθ0 hθ1) n t
    rw [h1, h2, ← sub_mul, norm_mul]
    have hprod_le : ‖∏ k ∈ Finset.range n, c (θ ^ k * t)‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun k _ ↦ norm_nonneg _) (fun k _ ↦ hc_norm _)
    exact mul_le_of_le_one_right (norm_nonneg _) hprod_le
  have ht_zero : Tendsto (fun n : ℕ ↦ θ ^ n * t) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0.le hθ1).mul_const t
  have hdiff_zero :
      Tendsto (fun n : ℕ ↦ ‖charFun π (θ ^ n * t) - charFun (posSmallAR1Law θ) (θ ^ n * t)‖)
        atTop (𝓝 0) := by
    have hcont1 := (continuous_charFun (μ := π)).continuousAt.tendsto.comp ht_zero
    have hcont2 :=
      (continuous_charFun (μ := posSmallAR1Law θ)).continuousAt.tendsto.comp ht_zero
    have h0_1 : charFun π 0 = 1 := by simp [charFun_zero]
    have h0_2 : charFun (posSmallAR1Law θ) 0 = 1 := by simp [charFun_zero]
    rw [h0_1] at hcont1
    rw [h0_2] at hcont2
    simpa only [Function.comp_apply, sub_self, norm_zero] using (hcont1.sub hcont2).norm
  have hnorm0 : ‖charFun π t - charFun (posSmallAR1Law θ) t‖ ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hdiff_zero (Eventually.of_forall hnorm_le)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm0)

/-- Uniqueness of the invariant probability measure for $0 < \theta < 1$ and $\xi \in [0, 1)$ on
$\mathbb{R}$, proved via characteristic functions. -/
theorem eq_posSmallAR1Law_of_invariant {θ ξ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) {π : Measure ℝ} [IsProbabilityMeasure π]
    (hπ : (reducedLimKernel θ ξ (hPosSmall θ ξ) ((1 - ξ) * (1 - θ))).Invariant π) :
    π = posSmallAR1Law θ :=
  eq_posSmallAR1Law_of_charFun_recur hθ0 hθ1
    (charFun_recur_of_invariant_posSmall hθ0 hθ1 hξ0 hξ1 hπ)

/-- Identification of the Doob $h$-transform invariant measure with `posSmallAR1Law θ` for
$0 < \theta < 1$ and $\xi \in [0, 1)$. -/
theorem doobInvariantMeasure_posSmall_eq_posSmallAR1Law {θ ξ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) :
    doobInvariantMeasure ξ (hPosSmall θ ξ) (hTildePosSmall θ ξ) = posSmallAR1Law θ := by
  have ⟨hprob, hinv⟩ := invariant_doobInvariantMeasure_posSmall hθ0 hθ1 hξ0 hξ1
  exact eq_posSmallAR1Law_of_invariant hθ0 hθ1 hξ0 hξ1 hinv

/-- Theorem 1.2(i) (`invariant_distribution`): for $0 < \theta < 1$, $\xi \in [0, 1)$, and
$\Omega = \mathbb{R}$, the reduced Doob $h$-transform kernel admits a unique invariant
probability measure on $\mathbb{R}$, namely `posSmallAR1Law θ`, which agrees with
`doobInvariantMeasure ξ (hPosSmall θ ξ) (hTildePosSmall θ ξ)`. -/
theorem theorem1_2_i {θ ξ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) :
    (∃! π : Measure ℝ, IsProbabilityMeasure π ∧
      (reducedLimKernel θ ξ (hPosSmall θ ξ) ((1 - ξ) * (1 - θ))).Invariant π) ∧
      doobInvariantMeasure ξ (hPosSmall θ ξ) (hTildePosSmall θ ξ) = posSmallAR1Law θ ∧
      IsProbabilityMeasure (posSmallAR1Law θ) ∧
      (reducedLimKernel θ ξ (hPosSmall θ ξ) ((1 - ξ) * (1 - θ))).Invariant
        (posSmallAR1Law θ) := by
  have hdoob := invariant_doobInvariantMeasure_posSmall hθ0 hθ1 hξ0 hξ1
  have hid : doobInvariantMeasure ξ (hPosSmall θ ξ) (hTildePosSmall θ ξ) = posSmallAR1Law θ :=
    doobInvariantMeasure_posSmall_eq_posSmallAR1Law hθ0 hθ1 hξ0 hξ1
  have hprob : IsProbabilityMeasure (posSmallAR1Law θ) :=
    isProbabilityMeasure_posSmallAR1Law hθ0 hθ1
  have hinv : (reducedLimKernel θ ξ (hPosSmall θ ξ) ((1 - ξ) * (1 - θ))).Invariant
      (posSmallAR1Law θ) := hid ▸ hdoob.2
  refine ⟨⟨posSmallAR1Law θ, ⟨hprob, hinv⟩, fun π ⟨hπ_prob, hπ_inv⟩ ↦
    eq_posSmallAR1Law_of_invariant hθ0 hθ1 hξ0 hξ1 hπ_inv⟩, hid, hprob, hinv⟩

end Papers.arxiv_2609_08794
