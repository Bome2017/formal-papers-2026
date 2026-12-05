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
public import Papers.arxiv_2609_08794.PosThetaSmallInvariant

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Invariant Distribution of the Limiting Doob $h$-Transform Chain for $\theta > 1$

Formalizes Theorem 1.2(ii) of `arXiv:2609.08794`, constructing the left eigenfunction
`hTildePosLarge` on $(-\infty, 0)$, identifying the resulting Doob $h$-transform invariant measure
with `(posLargeAR1Law θ).comap Subtype.val`, and proving uniqueness via Chapman--Kolmogorov
strictly positive transition densities for $\theta > 1$ and $\xi \in (0, 1]$.

## Main declarations

- `hTildePosLarge`, `isLeftEigenfunctionOn_hTildePosLarge`: left eigenfunction equation on
  $(-\infty, 0)$.
- `invariant_doobInvariantMeasureOn_posLarge`, `doobInvariantMeasureOn_posLarge_map_val`,
  `doobInvariantMeasureOn_posLarge_eq_comap`: Doob invariant probability measure and its pushforward
  to `posLargeAR1Law θ`.
- `theorem1_2_ii`: Theorem 1.2(ii) (`invariant_distribution`) on $(-\infty, 0)$.

## Source correspondence

Corresponds to Theorem `\ref{invariant_distribution}`(ii) (lines 241--249) and Section 3.4
`\ref{invariant distributions}` (lines 1166--1207) of `arXiv:2609.08794`.

-/

public section

namespace Papers.arxiv_2609_08794

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

/-! ### 4. Theorem 1.2(ii): $\theta > 1$, $\xi \in (0, 1]$, $\Omega = (-\infty, 0)$ -/

/-- Left eigenfunction $\tilde{h}_{\theta, \xi}(x) = h_{\theta^{-1}, 1 - \xi}(-x)$ on
$\Omega = (-\infty, 0)$ for $\theta > 1$ and $\xi \in (0, 1]$. -/
noncomputable def hTildePosLarge (θ ξ x : ℝ) : ℝ :=
  hPosSmall θ⁻¹ (1 - ξ) (-x)

lemma hTildePosLarge_def (θ ξ x : ℝ) :
    hTildePosLarge θ ξ x = hPosSmall θ⁻¹ (1 - ξ) (-x) := by
  unfold hTildePosLarge; rfl

lemma hTildePosLarge_pos {θ ξ : ℝ} (hθ : 1 < θ) (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) (x : ℝ) :
    0 < hTildePosLarge θ ξ x := by
  have hinv0 : 0 < θ⁻¹ := inv_pos.mpr (zero_lt_one.trans hθ)
  have hinv1 : θ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hθ
  rw [hTildePosLarge_def]
  exact hPosSmall_pos hinv0 hinv1 (sub_nonneg.mpr hξ1) (sub_lt_self 1 hξ0) (-x)

lemma measurable_hTildePosLarge {θ : ℝ} (hθ : 1 < θ) (ξ : ℝ) :
    Measurable (hTildePosLarge θ ξ) := by
  have hinv0 : 0 < θ⁻¹ := inv_pos.mpr (zero_lt_one.trans hθ)
  have hinv1 : θ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hθ
  have heq : hTildePosLarge θ ξ = fun x ↦ hPosSmall θ⁻¹ (1 - ξ) (-x) :=
    funext (hTildePosLarge_def θ ξ)
  rw [heq]
  exact (continuous_hPosSmall hinv0 hinv1 (1 - ξ)).measurable.comp measurable_neg

/-- Left eigenfunction equation for $\tilde{h}_{\theta, \xi}$ on $\Omega = (-\infty, 0)$ when
$\theta > 1$ and $\xi \in (0, 1]$. -/
theorem isLeftEigenfunctionOn_hTildePosLarge {θ ξ : ℝ} (hθ : 1 < θ) (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) :
    IsLeftEigenfunctionOn (Set.Iio 0) θ ξ ((1 - θ⁻¹) * ξ) (hTildePosLarge θ ξ) := by
  rw [isLeftEigenfunctionOn_def]
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  have hinv0 : 0 < θ⁻¹ := inv_pos.mpr hθ0
  have hinv1 : θ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hθ
  have h1ξ0 : 0 ≤ 1 - ξ := sub_nonneg.mpr hξ1
  have h1ξ1 : 1 - ξ < 1 := sub_lt_self 1 hξ0
  have heig := (isRightEigenfunction_def _ _ _ _).mp
    (isRightEigenfunction_hPosSmall hinv0 hinv1 h1ξ0 h1ξ1)
  have hlam_eq : (1 - θ⁻¹) * ξ = (1 - (1 - ξ)) * (1 - θ⁻¹) := by ring
  intro y hy
  have hy_neg : y < 0 := mem_Iio.mp hy
  have hm : MeasurableSet (Set.Iio (0 : ℝ) ∩ {x : ℝ | θ * x < y}) :=
    measurableSet_Iio.inter (measurableSet_lt (measurable_const.mul measurable_id) measurable_const)
  have hlhs :
      (∫ z in Ioi (θ⁻¹ * (-y)), hPosSmall θ⁻¹ (1 - ξ) z * laplaceDensity (1 - ξ) z) =
        ∫ z : ℝ, (Ioi (θ⁻¹ * (-y))).indicator
          (fun z ↦ hPosSmall θ⁻¹ (1 - ξ) z * laplaceDensity (1 - ξ) z) z :=
    (integral_indicator measurableSet_Ioi).symm
  have hrhs :
      (∫ x in Set.Iio 0 ∩ {x : ℝ | θ * x < y}, hTildePosLarge θ ξ x * laplaceDensity ξ x) =
        ∫ x : ℝ, (Set.Iio 0 ∩ {x : ℝ | θ * x < y}).indicator
          (fun x ↦ hTildePosLarge θ ξ x * laplaceDensity ξ x) x :=
    (integral_indicator hm).symm
  rw [hTildePosLarge_def, hlam_eq, heig (-y), hlhs, hrhs]
  have hind_eq :
      ((Set.Iio 0 ∩ {x : ℝ | θ * x < y}).indicator
          (fun x ↦ hTildePosLarge θ ξ x * laplaceDensity ξ x)) =
        fun x : ℝ ↦
          ((Ioi (θ⁻¹ * (-y))).indicator (fun z ↦ hPosSmall θ⁻¹ (1 - ξ) z) (-x)) *
            laplaceDensity ξ x := by
    ext x
    have hiff : (x < 0 ∧ θ * x < y) ↔ θ⁻¹ * (-y) < -x := by
      constructor
      · rintro ⟨_, h⟩
        have := mul_lt_mul_of_pos_left h hinv0
        rw [← mul_assoc, inv_mul_cancel₀ hθ0.ne', one_mul] at this
        linarith
      · intro h
        have h1 : x < θ⁻¹ * y := by linarith
        have h2 : θ * x < y := by
          have := mul_lt_mul_of_pos_left h1 hθ0
          rwa [← mul_assoc, mul_inv_cancel₀ hθ0.ne', one_mul] at this
        have hx0 : x < 0 := by
          have : θ * x < 0 := h2.trans hy_neg
          exact (mul_neg_iff.mp this).elim (fun h' ↦ h'.2) (fun h' ↦ absurd hθ0 h'.1.not_gt)
        exact ⟨hx0, h2⟩
    by_cases hx : x ∈ Set.Iio 0 ∩ {x : ℝ | θ * x < y}
    · have hx' : x < 0 ∧ θ * x < y := by simpa using hx
      have hnx : -x ∈ Ioi (θ⁻¹ * (-y)) := hiff.mp hx'
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hnx, hTildePosLarge_def]
    · have hnx : -x ∉ Ioi (θ⁻¹ * (-y)) := fun h ↦ hx (hiff.mpr h)
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hnx, zero_mul]
  rw [hind_eq, integral_laplaceDensity_reflect]
  congr 1
  ext z
  by_cases hz : z ∈ Ioi (θ⁻¹ * (-y))
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
  · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, zero_mul]

lemma integrable_hTildePosLarge_mul_laplace {θ ξ : ℝ} (hθ : 1 < θ) (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) :
    Integrable (fun x : ℝ ↦ hTildePosLarge θ ξ x * laplaceDensity ξ x) volume := by
  have hinv0 : 0 < θ⁻¹ := inv_pos.mpr (zero_lt_one.trans hθ)
  have hinv1 : θ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hθ
  obtain ⟨M, _, hM⟩ := exists_bound_hPosSmall hinv0 hinv1 (sub_nonneg.mpr hξ1) (sub_lt_self 1 hξ0)
  refine ((integrable_laplaceDensity ξ).const_mul M).mono'
    ((measurable_hTildePosLarge hθ ξ).mul (measurable_laplaceDensity ξ)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (hTildePosLarge_pos hθ hξ0 hξ1 x).le
    (laplaceDensity_nonneg hξ0.le hξ1 x)), hTildePosLarge_def]
  exact mul_le_mul_of_nonneg_right (hM (-x)) (laplaceDensity_nonneg hξ0.le hξ1 x)

lemma integrableOn_hPosLarge_mul_hTildePosLarge_mul_laplace {θ ξ : ℝ} (hθ : 1 < θ)
    (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) :
    IntegrableOn (fun x : ℝ ↦ hPosLarge θ ξ x * hTildePosLarge θ ξ x * laplaceDensity ξ x)
      (Set.Iio 0) volume := by
  have hinv0 : 0 < θ⁻¹ := inv_pos.mpr (zero_lt_one.trans hθ)
  have hinv1 : θ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hθ
  obtain ⟨M₁, hM₁_nn, hM₁⟩ := exists_bound_hPosLarge hθ hξ0 hξ1
  obtain ⟨M₂, _, hM₂⟩ := exists_bound_hPosSmall hinv0 hinv1 (sub_nonneg.mpr hξ1) (sub_lt_self 1 hξ0)
  refine (((integrable_laplaceDensity ξ).const_mul (M₁ * M₂)).mono'
    ((((continuous_hPosLarge hθ hξ0).measurable.mul (measurable_hTildePosLarge hθ ξ)).mul
      (measurable_laplaceDensity ξ)).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)).integrableOn
  have hnn : 0 ≤ hPosLarge θ ξ x * hTildePosLarge θ ξ x * laplaceDensity ξ x :=
    mul_nonneg (mul_nonneg (hPosLarge_nonneg hθ hξ0 hξ1 x)
      (hTildePosLarge_pos hθ hξ0 hξ1 x).le) (laplaceDensity_nonneg hξ0.le hξ1 x)
  change ‖hPosLarge θ ξ x * hTildePosLarge θ ξ x * laplaceDensity ξ x‖ ≤
    M₁ * M₂ * laplaceDensity ξ x
  rw [Real.norm_of_nonneg hnn]
  refine mul_le_mul_of_nonneg_right ?_ (laplaceDensity_nonneg hξ0.le hξ1 x)
  exact mul_le_mul (hM₁ x) (hM₂ (-x)) (hTildePosLarge_pos hθ hξ0 hξ1 x).le hM₁_nn

lemma integral_pos_hPosLarge_mul_hTildePosLarge_mul_laplace {θ ξ : ℝ} (hθ : 1 < θ)
    (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) :
    0 < ∫ x in Set.Iio 0, hPosLarge θ ξ x * hTildePosLarge θ ξ x * laplaceDensity ξ x := by
  have hint := integrableOn_hPosLarge_mul_hTildePosLarge_mul_laplace hθ hξ0 hξ1
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Iio 0)] fun x : ℝ ↦
      hPosLarge θ ξ x * hTildePosLarge θ ξ x * laplaceDensity ξ x :=
    ae_of_all _ fun x ↦
      mul_nonneg (mul_nonneg (hPosLarge_nonneg hθ hξ0 hξ1 x)
        (hTildePosLarge_pos hθ hξ0 hξ1 x).le) (laplaceDensity_nonneg hξ0.le hξ1 x)
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hint]
  have hsub : Set.Iio (0 : ℝ) ⊆
      (Function.support fun x : ℝ ↦
        hPosLarge θ ξ x * hTildePosLarge θ ξ x * laplaceDensity ξ x) ∩ Set.Iio 0 := by
    intro x hx
    refine ⟨?_, hx⟩
    rw [Function.mem_support]
    have hx0 : x < 0 := mem_Iio.mp hx
    have h1 : 0 < hPosLarge θ ξ x := hPosLarge_pos_of_neg hθ hξ0 hξ1 hx0
    have h2 : 0 < hTildePosLarge θ ξ x := hTildePosLarge_pos hθ hξ0 hξ1 x
    have h3 : 0 < laplaceDensity ξ x := by
      rw [laplaceDensity_of_neg ξ hx0]
      exact mul_pos hξ0 (Real.exp_pos x)
    exact (mul_pos (mul_pos h1 h2) h3).ne'
  exact lt_of_lt_of_le (by simp) (measure_mono hsub)

theorem invariant_doobInvariantMeasureOn_posLarge {θ ξ : ℝ} (hθ : 1 < θ)
    (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) :
    IsProbabilityMeasure
        (doobInvariantMeasureOn (Set.Iio 0) ξ (hPosLarge θ ξ) (hTildePosLarge θ ξ)) ∧
      (reducedLimKernelOn (Set.Iio 0) measurableSet_Iio θ ξ (hPosLarge θ ξ)
          ((1 - θ⁻¹) * ξ)).Invariant
        (doobInvariantMeasureOn (Set.Iio 0) ξ (hPosLarge θ ξ) (hTildePosLarge θ ξ)) := by
  have hlam : 0 < (1 - θ⁻¹) * ξ := mul_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ hθ)) hξ0
  exact invariant_doob_of_left_eigenfunction measurableSet_Iio hξ0.le hξ1 hlam
    (continuous_hPosLarge hθ hξ0).measurable (fun _ hx ↦ hPosLarge_pos_of_neg hθ hξ0 hξ1 hx)
    (measurable_hTildePosLarge hθ ξ) (fun x _ ↦ (hTildePosLarge_pos hθ hξ0 hξ1 x).le)
    (isLeftEigenfunctionOn_hTildePosLarge hθ hξ0 hξ1)
    (fun _ _ ↦ (integrable_hTildePosLarge_mul_laplace hθ hξ0 hξ1).integrableOn)
    (integrableOn_hPosLarge_mul_hTildePosLarge_mul_laplace hθ hξ0 hξ1)
    (integral_pos_hPosLarge_mul_hTildePosLarge_mul_laplace hθ hξ0 hξ1)

theorem doobInvariantMeasureOn_posLarge_map_val {θ ξ : ℝ} (hθ : 1 < θ)
    (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) :
    (doobInvariantMeasureOn (Set.Iio 0) ξ (hPosLarge θ ξ) (hTildePosLarge θ ξ)).map Subtype.val =
      posLargeAR1Law θ := by
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  have hinv0 : 0 < θ⁻¹ := inv_pos.mpr hθ0
  have hinv1 : θ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hθ
  have h1ξ0 : 0 ≤ 1 - ξ := sub_nonneg.mpr hξ1
  have h1ξ1 : 1 - ξ < 1 := sub_lt_self 1 hξ0
  let μ_small : Measure ℝ :=
    doobInvariantMeasure (1 - ξ) (hPosSmall θ⁻¹ (1 - ξ)) (hTildePosSmall θ⁻¹ (1 - ξ))
  have hsmall : μ_small = posSmallAR1Law θ⁻¹ :=
    doobInvariantMeasure_posSmall_eq_posSmallAR1Law hinv0 hinv1 h1ξ0 h1ξ1
  have hI_eq :
      (∫ t : ℝ,
          hPosSmall θ⁻¹ (1 - ξ) t * hTildePosSmall θ⁻¹ (1 - ξ) t * laplaceDensity (1 - ξ) t) =
        ∫ x in Set.Iio 0, hPosLarge θ ξ x * hTildePosLarge θ ξ x * laplaceDensity ξ x := by
    have h1 :
        (∫ t : ℝ,
            hPosSmall θ⁻¹ (1 - ξ) t * hTildePosSmall θ⁻¹ (1 - ξ) t * laplaceDensity (1 - ξ) t) =
          ∫ x : ℝ, hPosLarge θ ξ x * hTildePosLarge θ ξ x * laplaceDensity ξ x := by
      have href : ∀ t : ℝ,
          hPosSmall θ⁻¹ (1 - ξ) t * hTildePosSmall θ⁻¹ (1 - ξ) t =
            hPosLarge θ ξ (-t) * hTildePosLarge θ ξ (-t) := fun t ↦ by
        rw [hTildePosSmall_eq hinv0 hinv1 h1ξ1 t, inv_inv, sub_sub_cancel,
          hTildePosLarge_def, neg_neg, mul_comm]
      simp_rw [href]
      have href2 := integral_laplaceDensity_reflect (ξ := 1 - ξ)
        (fun t ↦ hPosLarge θ ξ t * hTildePosLarge θ ξ t)
      rwa [sub_sub_cancel] at href2
    rw [h1]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
    have hx_ge : 0 ≤ x := not_lt.mp (by simpa using hx)
    simp [hPosLarge_eq_zero_of_nonneg hθ hξ0 hx_ge]
  rw [posLargeAR1Law_def, ← hsmall]
  dsimp only [μ_small]
  rw [doobInvariantMeasure_eq_withDensity, doobInvariantMeasureOn_map_val measurableSet_Iio]
  ext s hs
  rw [Measure.map_apply measurable_neg hs, withDensity_apply _ (measurable_neg hs),
    withDensity_apply _ hs, Measure.restrict_restrict hs,
    ← lintegral_indicator (hs.inter measurableSet_Iio),
    ← lintegral_indicator (measurable_neg hs)]
  have hpres := Measure.measurePreserving_neg (volume : Measure ℝ)
  let F : ℝ → ℝ≥0∞ := (s ∩ Set.Iio 0).indicator fun x ↦ ENNReal.ofReal
    (hPosLarge θ ξ x * hTildePosLarge θ ξ x /
        (∫ t in Set.Iio 0, hPosLarge θ ξ t * hTildePosLarge θ ξ t * laplaceDensity ξ t) *
      laplaceDensity ξ x)
  change (∫⁻ x : ℝ, F x ∂volume) = _
  rw [← hpres.lintegral_comp_emb (Homeomorph.neg ℝ).measurableEmbedding F]
  refine lintegral_congr fun z ↦ ?_
  dsimp only [F]
  by_cases hz : -z ∈ s
  · have hz_pre : z ∈ Neg.neg ⁻¹' s := hz
    simp only [Set.indicator_of_mem hz_pre]
    have hd_eq :
        hPosSmall θ⁻¹ (1 - ξ) z * hTildePosSmall θ⁻¹ (1 - ξ) z /
            (∫ t : ℝ,
              hPosSmall θ⁻¹ (1 - ξ) t * hTildePosSmall θ⁻¹ (1 - ξ) t *
                laplaceDensity (1 - ξ) t) *
            laplaceDensity (1 - ξ) z =
          hPosLarge θ ξ (-z) * hTildePosLarge θ ξ (-z) /
              (∫ t in Set.Iio 0, hPosLarge θ ξ t * hTildePosLarge θ ξ t * laplaceDensity ξ t) *
            laplaceDensity ξ (-z) := by
      rw [hI_eq, hTildePosSmall_eq hinv0 hinv1 h1ξ1 z, inv_inv, sub_sub_cancel,
        hTildePosLarge_def, neg_neg, ← laplaceDensity_neg_arg ξ z]
      ring
    by_cases hzn : -z < 0
    · have hm : -z ∈ s ∩ Set.Iio 0 := ⟨hz, hzn⟩
      simp only [Set.indicator_of_mem hm, hd_eq]
    · have hnot : -z ∉ s ∩ Set.Iio 0 := fun h ↦ hzn h.2
      have hge : 0 ≤ -z := not_lt.mp hzn
      simp only [Set.indicator_of_notMem hnot, hd_eq,
        hPosLarge_eq_zero_of_nonneg hθ hξ0 hge, zero_mul, zero_div, ENNReal.ofReal_zero]
  · have hz_pre : z ∉ Neg.neg ⁻¹' s := hz
    have hnot : -z ∉ s ∩ Set.Iio 0 := fun h ↦ hz h.1
    rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hz_pre]

theorem doobInvariantMeasureOn_posLarge_eq_comap {θ ξ : ℝ} (hθ : 1 < θ)
    (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) :
    doobInvariantMeasureOn (Set.Iio 0) ξ (hPosLarge θ ξ) (hTildePosLarge θ ξ) =
      (posLargeAR1Law θ).comap (Subtype.val : Set.Iio (0 : ℝ) → ℝ) := by
  have hemb := MeasurableEmbedding.subtype_coe (measurableSet_Iio (a := (0 : ℝ)))
  rw [← doobInvariantMeasureOn_posLarge_map_val hθ hξ0 hξ1, hemb.comap_map _]

private noncomputable def posLargeIterDensity (θ ξ : ℝ) (n : ℕ) :
    Set.Iio (0 : ℝ) → Set.Iio (0 : ℝ) → ℝ≥0∞ :=
  match n with
  | 0 => fun x y ↦ doobKernelDensity θ ξ (hPosLarge θ ξ) ((1 - θ⁻¹) * ξ) x.1 y.1
  | n + 1 => fun x y ↦
      ∫⁻ z : Set.Iio (0 : ℝ),
        posLargeIterDensity θ ξ n x z *
          doobKernelDensity θ ξ (hPosLarge θ ξ) ((1 - θ⁻¹) * ξ) z.1 y.1
        ∂(volume.comap Subtype.val)

private lemma sigmaFinite_volume_comap_Iio :
    SigmaFinite (volume.comap (Subtype.val : Set.Iio (0 : ℝ) → ℝ)) := by
  refine SigmaFinite.of_map _ measurable_subtype_coe.aemeasurable ?_
  rw [map_comap_subtype_coe (measurableSet_Iio (a := (0 : ℝ)))]
  infer_instance

private lemma measurable_posLargeIterDensity {θ ξ : ℝ} (hθ : 1 < θ) (hξ0 : 0 < ξ) (n : ℕ) :
    Measurable (Function.uncurry (posLargeIterDensity θ ξ n)) := by
  have : SigmaFinite (volume.comap (Subtype.val : Set.Iio (0 : ℝ) → ℝ)) :=
    sigmaFinite_volume_comap_Iio
  have hd_meas :
      Measurable (Function.uncurry (doobKernelDensity θ ξ (hPosLarge θ ξ) ((1 - θ⁻¹) * ξ))) :=
    measurable_doobKernelDensity (continuous_hPosLarge hθ hξ0).measurable
  induction n with
  | zero =>
    exact hd_meas.comp
      ((measurable_subtype_coe.comp measurable_fst).prodMk
        (measurable_subtype_coe.comp measurable_snd))
  | succ n ih =>
    let F : (Set.Iio (0 : ℝ) × Set.Iio (0 : ℝ)) × Set.Iio (0 : ℝ) → ℝ≥0∞ := fun p ↦
      posLargeIterDensity θ ξ n p.1.1 p.2 *
        doobKernelDensity θ ξ (hPosLarge θ ξ) ((1 - θ⁻¹) * ξ) p.2.1 p.1.2.1
    have hF_meas : Measurable F := by
      refine Measurable.mul ?_ ?_
      · exact ih.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
      · exact hd_meas.comp
          ((measurable_subtype_coe.comp measurable_snd).prodMk
            (measurable_subtype_coe.comp (measurable_snd.comp measurable_fst)))
    exact hF_meas.lintegral_prod_right'

private lemma reducedLimKernelOn_posLarge_apply_eq_withDensity {θ ξ : ℝ} (hθ : 1 < θ)
    (hξ0 : 0 < ξ) (x : Set.Iio (0 : ℝ)) :
    reducedLimKernelOn (Set.Iio 0) measurableSet_Iio θ ξ (hPosLarge θ ξ) ((1 - θ⁻¹) * ξ) x =
      (volume.comap (Subtype.val : Set.Iio (0 : ℝ) → ℝ)).withDensity
        (posLargeIterDensity θ ξ 0 x) := by
  have hemb := MeasurableEmbedding.subtype_coe (measurableSet_Iio (a := (0 : ℝ)))
  have hh_meas : Measurable (hPosLarge θ ξ) := (continuous_hPosLarge hθ hξ0).measurable
  ext s hs
  rw [reducedLimKernelOn_apply_set, reducedLimKernel_apply_set hh_meas x.1 (Subtype.val '' s),
    withDensity_apply _ hs]
  have himg : MeasurableSet (Subtype.val '' s) := hemb.measurableSet_image.mpr hs
  have h1 :
      (∫⁻ y in Subtype.val '' s,
          doobKernelDensity θ ξ (hPosLarge θ ξ) ((1 - θ⁻¹) * ξ) x.1 y) =
        ∫⁻ y in Subtype.val '' s,
          doobKernelDensity θ ξ (hPosLarge θ ξ) ((1 - θ⁻¹) * ξ) x.1 y
          ∂(volume.restrict (Set.Iio 0)) := by
    rw [Measure.restrict_restrict_of_subset (Subtype.coe_image_subset (Set.Iio 0) s)]
  rw [h1, ← map_comap_subtype_coe (measurableSet_Iio (a := (0 : ℝ))), ← lintegral_indicator himg,
    lintegral_map _ measurable_subtype_coe]
  · rw [← lintegral_indicator hs]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ s
    · have hy_img : y.1 ∈ Subtype.val '' s := ⟨y, hy, rfl⟩
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy_img, posLargeIterDensity]
    · have hnot : y.1 ∉ Subtype.val '' s := fun ⟨z, hzs, hzx⟩ ↦ hy (Subtype.ext hzx ▸ hzs)
      rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hnot]
  · refine Measurable.indicator ?_ himg
    exact (measurable_doobKernelDensity hh_meas).comp (measurable_const.prodMk measurable_id)

private lemma pow_reducedLimKernelOn_posLarge_eq_withDensity {θ ξ : ℝ} (hθ : 1 < θ)
    (hξ0 : 0 < ξ) (n : ℕ) (x : Set.Iio (0 : ℝ)) :
    ((reducedLimKernelOn (Set.Iio 0) measurableSet_Iio θ ξ (hPosLarge θ ξ)
        ((1 - θ⁻¹) * ξ)) ^ (n + 1)) x =
      (volume.comap (Subtype.val : Set.Iio (0 : ℝ) → ℝ)).withDensity
        (posLargeIterDensity θ ξ n x) := by
  let μ : Measure (Set.Iio (0 : ℝ)) := volume.comap Subtype.val
  have : SigmaFinite μ := sigmaFinite_volume_comap_Iio
  let κ := reducedLimKernelOn (Set.Iio 0) measurableSet_Iio θ ξ (hPosLarge θ ξ) ((1 - θ⁻¹) * ξ)
  induction n with
  | zero =>
    rw [zero_add, pow_one]
    exact reducedLimKernelOn_posLarge_apply_eq_withDensity hθ hξ0 x
  | succ n ih =>
    ext s hs
    rw [Kernel.pow_succ_apply_eq_lintegral κ (n + 1) x hs, ih, withDensity_apply _ hs]
    have hpn_meas : Measurable (posLargeIterDensity θ ξ n x) :=
      (measurable_posLargeIterDensity hθ hξ0 n).comp (measurable_const.prodMk measurable_id)
    have hp0_meas : Measurable (Function.uncurry (posLargeIterDensity θ ξ 0)) :=
      measurable_posLargeIterDensity hθ hξ0 0
    have hcongr : ∀ z : Set.Iio (0 : ℝ),
        κ z s = ∫⁻ y in s, posLargeIterDensity θ ξ 0 z y ∂μ := fun z ↦ by
      rw [reducedLimKernelOn_posLarge_apply_eq_withDensity hθ hξ0 z, withDensity_apply _ hs]
    simp_rw [hcongr]
    have hs_meas : Measurable fun z : Set.Iio (0 : ℝ) ↦
        ∫⁻ y in s, posLargeIterDensity θ ξ 0 z y ∂μ :=
      hp0_meas.lintegral_prod_right'
    rw [lintegral_withDensity_eq_lintegral_mul μ hpn_meas hs_meas]
    have hpull :
        (∫⁻ z : Set.Iio (0 : ℝ),
            (posLargeIterDensity θ ξ n x * fun z ↦ ∫⁻ y in s, posLargeIterDensity θ ξ 0 z y ∂μ)
              z ∂μ) =
          ∫⁻ z : Set.Iio (0 : ℝ),
            (∫⁻ y in s, posLargeIterDensity θ ξ n x z * posLargeIterDensity θ ξ 0 z y ∂μ) ∂μ := by
      refine lintegral_congr fun z ↦ ?_
      have hpz : Measurable (posLargeIterDensity θ ξ 0 z) :=
        hp0_meas.comp (measurable_const.prodMk measurable_id)
      exact (lintegral_const_mul _ hpz).symm
    rw [hpull]
    have hprod_meas :
        AEMeasurable
          (Function.uncurry fun z y ↦ posLargeIterDensity θ ξ n x z * posLargeIterDensity θ ξ 0 z y)
          (μ.prod (μ.restrict s)) :=
      ((hpn_meas.comp measurable_fst).mul hp0_meas).aemeasurable
    rw [lintegral_lintegral_swap hprod_meas]
    refine setLIntegral_congr_fun hs fun y _ ↦ ?_
    rfl

private lemma posLargeIterDensity_pos {θ ξ : ℝ} (hθ : 1 < θ) (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1)
    (n : ℕ) (x y : Set.Iio (0 : ℝ)) (hxy : θ ^ (n + 1) * x.1 < y.1) :
    0 < posLargeIterDensity θ ξ n x y := by
  let μ : Measure (Set.Iio (0 : ℝ)) := volume.comap Subtype.val
  have : SigmaFinite μ := sigmaFinite_volume_comap_Iio
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  have hinv0 : 0 < θ⁻¹ := inv_pos.mpr hθ0
  have hinv1 : θ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hθ
  have hlam : 0 < (1 - θ⁻¹) * ξ := mul_pos (sub_pos.mpr hinv1) hξ0
  have hd_pos : ∀ a b : Set.Iio (0 : ℝ), θ * a.1 < b.1 →
      0 < doobKernelDensity θ ξ (hPosLarge θ ξ) ((1 - θ⁻¹) * ξ) a.1 b.1 := by
    intro a b hab
    rw [doobKernelDensity_def, ite_eq_left_iff.mpr fun h ↦ absurd hab h, ENNReal.ofReal_pos]
    have ha : 0 < hPosLarge θ ξ a.1 := hPosLarge_pos_of_neg hθ hξ0 hξ1 a.2
    have hb : 0 < hPosLarge θ ξ b.1 := hPosLarge_pos_of_neg hθ hξ0 hξ1 b.2
    have hlap : 0 < laplaceDensity ξ b.1 := by
      rw [laplaceDensity_of_neg ξ b.2]
      exact mul_pos hξ0 (Real.exp_pos b.1)
    positivity
  induction n generalizing y with
  | zero =>
    rw [pow_one] at hxy
    exact hd_pos x y hxy
  | succ n ih =>
    dsimp only [posLargeIterDensity]
    let a : ℝ := θ ^ (n + 1) * x.1
    let b : ℝ := θ⁻¹ * y.1
    have hab : a < b := by
      dsimp only [a, b]
      have h1 : θ * (θ ^ (n + 1) * x.1) < y.1 := by
        simpa [pow_succ', mul_assoc] using hxy
      have := mul_lt_mul_of_pos_left h1 hinv0
      rwa [← mul_assoc, inv_mul_cancel₀ hθ0.ne', one_mul] at this
    have hb0 : b < 0 := mul_neg_of_pos_of_neg hinv0 y.2
    let S : Set (Set.Iio (0 : ℝ)) := Subtype.val ⁻¹' Ioo a b
    have hS : MeasurableSet S := measurableSet_Ioo.preimage measurable_subtype_coe
    have hf_meas : Measurable fun z : Set.Iio (0 : ℝ) ↦
        posLargeIterDensity θ ξ n x z *
          doobKernelDensity θ ξ (hPosLarge θ ξ) ((1 - θ⁻¹) * ξ) z.1 y.1 := by
      refine Measurable.mul ?_ ?_
      · exact (measurable_posLargeIterDensity hθ hξ0 n).comp
          (measurable_const.prodMk measurable_id)
      · exact (measurable_doobKernelDensity (continuous_hPosLarge hθ hξ0).measurable).comp
          (measurable_subtype_coe.prodMk measurable_const)
    have hS_pos : 0 < μ S := by
      have himg : Subtype.val '' S = Ioo a b := by
        ext z
        simp only [S, Set.mem_image, Set.mem_preimage, Set.mem_Ioo]
        exact ⟨by rintro ⟨⟨w, hw0⟩, hw, rfl⟩; exact hw, fun hz ↦ ⟨⟨z, hz.2.trans hb0⟩, hz, rfl⟩⟩
      have hemb := MeasurableEmbedding.subtype_coe (measurableSet_Iio (a := (0 : ℝ)))
      have hmap : μ S = (μ.map Subtype.val) (Subtype.val '' S) := by
        rw [Measure.map_apply measurable_subtype_coe (hemb.measurableSet_image.mpr hS),
          Subtype.val_injective.preimage_image]
      rw [hmap, map_comap_subtype_coe (measurableSet_Iio (a := (0 : ℝ))), himg,
        Measure.restrict_apply' measurableSet_Iio,
        inter_eq_left.mpr (fun z (hz : z ∈ Ioo a b) ↦ mem_Iio.mpr (hz.2.trans hb0)),
        Real.volume_Ioo, ENNReal.ofReal_pos]
      exact sub_pos.mpr hab
    have hge :
        (∫⁻ z in S,
            posLargeIterDensity θ ξ n x z *
              doobKernelDensity θ ξ (hPosLarge θ ξ) ((1 - θ⁻¹) * ξ) z.1 y.1 ∂μ) ≤
          ∫⁻ z,
            posLargeIterDensity θ ξ n x z *
              doobKernelDensity θ ξ (hPosLarge θ ξ) ((1 - θ⁻¹) * ξ) z.1 y.1 ∂μ :=
      setLIntegral_le_lintegral _ _
    refine lt_of_lt_of_le ?_ hge
    rw [← lintegral_indicator hS, lintegral_pos_iff_support (hf_meas.indicator hS)]
    have hsub : S ⊆ Function.support (S.indicator fun z ↦
        posLargeIterDensity θ ξ n x z *
          doobKernelDensity θ ξ (hPosLarge θ ξ) ((1 - θ⁻¹) * ξ) z.1 y.1) := by
      intro z hz
      rw [Function.mem_support, Set.indicator_of_mem hz]
      have hzI : a < z.1 ∧ z.1 < b := mem_Ioo.mp hz
      have h1 : 0 < posLargeIterDensity θ ξ n x z := ih z hzI.1
      have h2 : θ * z.1 < y.1 := by
        have hlt := mul_lt_mul_of_pos_left hzI.2 hθ0
        have hb_eq : θ * b = y.1 := by
          dsimp only [b]; rw [← mul_assoc, mul_inv_cancel₀ hθ0.ne', one_mul]
        linarith
      exact (ENNReal.mul_pos h1.ne' (hd_pos z y h2).ne').ne'
    exact lt_of_lt_of_le hS_pos (measure_mono hsub)

/-- Theorem 1.2(ii) (`invariant_distribution`): for $\theta > 1$, $\xi \in (0, 1]$, and
$\Omega = (-\infty, 0)$, the reduced Doob $h$-transform kernel admits a unique invariant
probability measure on $(-\infty, 0)$, namely `(posLargeAR1Law θ).comap Subtype.val`, whose
pushforward to $\mathbb{R}$ is `posLargeAR1Law θ` and which agrees with
`doobInvariantMeasureOn (Set.Iio 0) ξ (hPosLarge θ ξ) (hTildePosLarge θ ξ)`. -/
theorem theorem1_2_ii {θ ξ : ℝ} (hθ : 1 < θ) (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) :
    (∃! π : Measure (Set.Iio (0 : ℝ)), IsProbabilityMeasure π ∧
      (reducedLimKernelOn (Set.Iio 0) measurableSet_Iio θ ξ (hPosLarge θ ξ)
        ((1 - θ⁻¹) * ξ)).Invariant π) ∧
      (doobInvariantMeasureOn (Set.Iio 0) ξ (hPosLarge θ ξ)
        (hTildePosLarge θ ξ)).map Subtype.val = posLargeAR1Law θ ∧
      IsProbabilityMeasure ((posLargeAR1Law θ).comap (Subtype.val : Set.Iio (0 : ℝ) → ℝ)) ∧
      (reducedLimKernelOn (Set.Iio 0) measurableSet_Iio θ ξ (hPosLarge θ ξ)
        ((1 - θ⁻¹) * ξ)).Invariant
        ((posLargeAR1Law θ).comap (Subtype.val : Set.Iio (0 : ℝ) → ℝ)) := by
  have : IsMarkovKernel (reducedLimKernelOn (Set.Iio 0) measurableSet_Iio θ ξ (hPosLarge θ ξ)
      ((1 - θ⁻¹) * ξ)) :=
    isMarkovKernel_reducedLimKernelOn_posLarge hθ hξ0 hξ1
  have : SigmaFinite (volume.comap (Subtype.val : Set.Iio (0 : ℝ) → ℝ)) :=
    sigmaFinite_volume_comap_Iio
  have hdoob := invariant_doobInvariantMeasureOn_posLarge hθ hξ0 hξ1
  have hmap :
      (doobInvariantMeasureOn (Set.Iio 0) ξ (hPosLarge θ ξ) (hTildePosLarge θ ξ)).map Subtype.val =
        posLargeAR1Law θ :=
    doobInvariantMeasureOn_posLarge_map_val hθ hξ0 hξ1
  have hcomap :
      doobInvariantMeasureOn (Set.Iio 0) ξ (hPosLarge θ ξ) (hTildePosLarge θ ξ) =
        (posLargeAR1Law θ).comap (Subtype.val : Set.Iio (0 : ℝ) → ℝ) :=
    doobInvariantMeasureOn_posLarge_eq_comap hθ hξ0 hξ1
  have hprob :
      IsProbabilityMeasure ((posLargeAR1Law θ).comap (Subtype.val : Set.Iio (0 : ℝ) → ℝ)) := by
    rw [← hcomap]; exact hdoob.1
  have hinv :
      (reducedLimKernelOn (Set.Iio 0) measurableSet_Iio θ ξ (hPosLarge θ ξ)
        ((1 - θ⁻¹) * ξ)).Invariant
        ((posLargeAR1Law θ).comap (Subtype.val : Set.Iio (0 : ℝ) → ℝ)) := by
    rw [← hcomap]; exact hdoob.2
  have huniq :
      ∀ π₁ π₂ : Measure (Set.Iio (0 : ℝ)), IsProbabilityMeasure π₁ → IsProbabilityMeasure π₂ →
        (reducedLimKernelOn (Set.Iio 0) measurableSet_Iio θ ξ (hPosLarge θ ξ)
          ((1 - θ⁻¹) * ξ)).Invariant π₁ →
        (reducedLimKernelOn (Set.Iio 0) measurableSet_Iio θ ξ (hPosLarge θ ξ)
          ((1 - θ⁻¹) * ξ)).Invariant π₂ →
        π₁ = π₂ := by
    intro π₁ π₂ _ _ h₁ h₂
    refine unique_invariant_of_eventually_pos_density
      (μ := volume.comap (Subtype.val : Set.Iio (0 : ℝ) → ℝ))
      (fun x ↦ ?_) (fun n x ↦ ?_) (pow_reducedLimKernelOn_posLarge_eq_withDensity hθ hξ0)
      (fun x ↦ ae_of_all _ fun y ↦ ?_) h₁ h₂
    · rw [reducedLimKernelOn_posLarge_apply_eq_withDensity hθ hξ0 x]
      exact withDensity_absolutelyContinuous _ _
    · exact ((measurable_posLargeIterDensity hθ hξ0 n).comp
        (measurable_const.prodMk measurable_id)).aemeasurable
    · have htend : Tendsto (fun n : ℕ ↦ θ ^ (n + 1) * (-x.1)) atTop atTop :=
        ((tendsto_pow_atTop_atTop_of_one_lt hθ).comp
          (tendsto_add_atTop_nat 1)).atTop_mul_const (neg_pos.mpr x.2)
      obtain ⟨n, hn⟩ := (htend.eventually (eventually_gt_atTop (-y.1))).exists
      exact ⟨n, posLargeIterDensity_pos hθ hξ0 hξ1 n x y (by linarith)⟩
  refine ⟨⟨(posLargeAR1Law θ).comap (Subtype.val : Set.Iio (0 : ℝ) → ℝ), ⟨hprob, hinv⟩,
    fun π ⟨hπ_prob, hπ_inv⟩ ↦
      huniq π ((posLargeAR1Law θ).comap (Subtype.val : Set.Iio (0 : ℝ) → ℝ))
        hπ_prob hprob hπ_inv hinv⟩, hmap, hprob, hinv⟩

end Papers.arxiv_2609_08794
