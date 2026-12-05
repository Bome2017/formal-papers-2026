module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiantian Zhou, Yutian Lei, "Reversed
   inequality of the Herbst-type and the related Euler-Lagrange system", arXiv:2607.05928,
   https://arxiv.org/abs/2607.05928. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2607.05928/README.md.
-/

public import Papers.arxiv_2607_05928.Defs

import Papers.arxiv_2607_05928.WeightedRearrangement
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Minimizing Sequence Normalization and Scaling for the Reversed Herbst Functional

Step 1 of the proof of Theorem 1.2 in `arXiv:2607.05928v1` (Zhou–Lei): two-point finiteness and
weighted `L¹` bounds from finite negative-exponent potential norm, normalized weighted Schwarz
rearrangement `step1_normalized_weighted_rearrangement`, and critical radial dilation invariance
`step1_radial_dilation_invariance`, proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2607.05928».step1_normalized_weighted_rearrangement`: replaces any nonnegative
  `L^p`-normalized test function with finite `V_α` `L^q` norm by a radially decreasing function
  `f ‖x‖` with decreasing `r ↦ r^{α/q'} f r`, `‖f ‖·‖‖_{L^p} = 1`, and non-increased `‖V_α‖_{L^q}`.
- `Papers.«arxiv-2607.05928».step1_radial_dilation_invariance`: invariance of `‖·‖_{L^p}` and
  `‖V_α(·)‖_{L^q}` under critical radial scaling `x ↦ λ^{n/p} f(λ ‖x‖)`.

## Source correspondence

- `20246.tex` (`arXiv:2607.05928v1`):
  - Section 3, Step 1 (`L777-805`): `step1_normalized_weighted_rearrangement`,
    `step1_radial_dilation_invariance`.

-/

public section

noncomputable section

namespace Papers.arxiv_2607_05928

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology

private lemma ennreal_mul_rpow {x y : ℝ≥0∞} (hx0 : x ≠ 0) (hxt : x ≠ ⊤) (z : ℝ) :
    (x * y) ^ z = x ^ z * y ^ z := by
  simp [ENNReal.mul_rpow_eq_ite, hx0, hxt]

private lemma two_distinct_points_of_signedLpNorm_lt_top {n : ℕ} (hn : 1 ≤ n) {q : ℝ}
    (hq : q < 0) {V : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hV_lt : signedLpNorm V q volume < ⊤) :
    ∃ x₁ x₂ : EuclideanSpace ℝ (Fin n), x₁ ≠ x₂ ∧ V x₁ < ⊤ ∧ V x₂ < ⊤ := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have h1q : 1 / q < 0 := one_div_neg.2 hq
  have h_ex1 : ∃ x₁ : E, V x₁ < ⊤ := by
    by_contra hno
    push Not at hno
    have htop : ∀ x : E, V x = ⊤ := fun x ↦ top_le_iff.1 (hno x)
    have hae : (fun x : E ↦ V x ^ q) = fun _ ↦ 0 :=
      funext fun x ↦ by rw [htop x, ENNReal.top_rpow_of_neg hq]
    have hnorm : signedLpNorm V q volume = ⊤ := by
      rw [signedLpNorm_def, hae, lintegral_zero, ENNReal.zero_rpow_of_neg h1q]
    exact hV_lt.ne hnorm
  obtain ⟨x₁, hx₁⟩ := h_ex1
  refine ⟨x₁, ?_⟩
  by_contra hno
  push Not at hno
  have hae : (fun x : E ↦ V x ^ q) =ᵐ[volume] fun _ ↦ 0 := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton x₁)] with x hx
    have hxt : V x = ⊤ := top_le_iff.1 (hno x (Ne.symm hx) hx₁)
    simp [hxt, ENNReal.top_rpow_of_neg hq]
  have hnorm : signedLpNorm V q volume = ⊤ := by
    rw [signedLpNorm_def, lintegral_congr_ae hae, lintegral_zero, ENNReal.zero_rpow_of_neg h1q]
  exact hV_lt.ne hnorm

private lemma two_point_weighted_l1_bound {n : ℕ} {α q' : ℝ} (hq'0 : 0 < q') (hq'1 : q' < 1)
    (hα : (n : ℝ) < α) {h : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hh : AEMeasurable h volume)
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)} (hx : x₁ ≠ x₂)
    (hV₁ : herbstPotential n α q' h x₁ < ⊤) (hV₂ : herbstPotential n α q' h x₂ < ⊤) :
    (∫⁻ y : EuclideanSpace ℝ (Fin n),
        h y * ENNReal.ofReal (‖y‖ ^ (α / q'))) < ⊤ ∧
      (∫⁻ y : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (‖y‖ ^ (α / q' - (n : ℝ))) *
          (h y * ENNReal.ofReal (‖y‖ ^ (α / q')))) < ⊤ := by
  let E := EuclideanSpace ℝ (Fin n)
  have hγ_pos : 0 < α / q' - (n : ℝ) := alpha_div_q'_sub_n_pos hq'0 hq'1 hα
  have hdx_pos : 0 < ‖x₁ - x₂‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  let c₀ : ℝ := (2 : ℝ) ^ (-(α / q' - (n : ℝ))) * ‖x₁ - x₂‖ ^ (α / q' - (n : ℝ))
  have hc₀_pos : 0 < c₀ := mul_pos (Real.rpow_pos_of_pos zero_lt_two _)
    (Real.rpow_pos_of_pos hdx_pos _)
  have htri : ∀ y : E,
      ENNReal.ofReal c₀ * (h y * ENNReal.ofReal (‖y‖ ^ (α / q'))) ≤
        ENNReal.ofReal (‖x₁ - y‖ ^ (α / q' - (n : ℝ))) * h y * ENNReal.ofReal (‖y‖ ^ (α / q')) +
        ENNReal.ofReal (‖x₂ - y‖ ^ (α / q' - (n : ℝ))) * h y * ENNReal.ofReal (‖y‖ ^ (α / q')) := by
    intro y
    have hnorm_max : ‖x₁ - x₂‖ / 2 ≤ max ‖x₁ - y‖ ‖x₂ - y‖ := by
      have hsum := norm_sub_le_norm_sub_add_norm_sub x₁ y x₂
      rw [norm_sub_rev y x₂] at hsum
      have hmax2 : ‖x₁ - x₂‖ ≤ 2 * max ‖x₁ - y‖ ‖x₂ - y‖ :=
        hsum.trans (by linarith [le_max_left ‖x₁ - y‖ ‖x₂ - y‖, le_max_right ‖x₁ - y‖ ‖x₂ - y‖])
      linarith
    have hpow_le : c₀ ≤ ‖x₁ - y‖ ^ (α / q' - (n : ℝ)) + ‖x₂ - y‖ ^ (α / q' - (n : ℝ)) := by
      have hc₀_eq : c₀ = (‖x₁ - x₂‖ / 2) ^ (α / q' - (n : ℝ)) := by
        dsimp only [c₀]
        rw [div_eq_mul_inv ‖x₁ - x₂‖ 2,
          Real.mul_rpow (norm_nonneg _) (inv_nonneg.2 zero_le_two), mul_comm,
          ← Real.rpow_neg_one 2, ← Real.rpow_mul zero_le_two, neg_one_mul]
      rw [hc₀_eq]
      rcases le_total ‖x₁ - y‖ ‖x₂ - y‖ with h12 | h21
      · rw [max_eq_right h12] at hnorm_max
        exact (Real.rpow_le_rpow (by positivity) hnorm_max hγ_pos.le).trans
          (le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _))
      · rw [max_eq_left h21] at hnorm_max
        exact (Real.rpow_le_rpow (by positivity) hnorm_max hγ_pos.le).trans
          (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))
    calc ENNReal.ofReal c₀ * (h y * ENNReal.ofReal (‖y‖ ^ (α / q')))
        ≤ ENNReal.ofReal (‖x₁ - y‖ ^ (α / q' - (n : ℝ)) +
            ‖x₂ - y‖ ^ (α / q' - (n : ℝ))) * (h y * ENNReal.ofReal (‖y‖ ^ (α / q'))) :=
          mul_le_mul_left (ENNReal.ofReal_le_ofReal hpow_le) _
      _ = (ENNReal.ofReal (‖x₁ - y‖ ^ (α / q' - (n : ℝ))) +
            ENNReal.ofReal (‖x₂ - y‖ ^ (α / q' - (n : ℝ)))) *
            (h y * ENNReal.ofReal (‖y‖ ^ (α / q'))) := by
          rw [ENNReal.ofReal_add (Real.rpow_nonneg (norm_nonneg _) _)
            (Real.rpow_nonneg (norm_nonneg _) _)]
      _ = ENNReal.ofReal (‖x₁ - y‖ ^ (α / q' - (n : ℝ))) * h y * ENNReal.ofReal (‖y‖ ^ (α / q')) +
            ENNReal.ofReal (‖x₂ - y‖ ^ (α / q' - (n : ℝ))) * h y *
              ENNReal.ofReal (‖y‖ ^ (α / q')) := by ring
  have hI₁_lt : (∫⁻ y : E, h y * ENNReal.ofReal (‖y‖ ^ (α / q'))) < ⊤ := by
    have hm1 : AEMeasurable (fun y : E ↦
        ENNReal.ofReal (‖x₁ - y‖ ^ (α / q' - (n : ℝ))) * h y * ENNReal.ofReal (‖y‖ ^ (α / q')))
        volume :=
      ((ENNReal.measurable_ofReal.comp
        (((continuous_const.sub continuous_id).norm.measurable).pow_const _)).aemeasurable.mul
        hh).mul
        (ENNReal.measurable_ofReal.comp (continuous_norm.measurable.pow_const _)).aemeasurable
    have hsum_le : ENNReal.ofReal c₀ * (∫⁻ y : E, h y * ENNReal.ofReal (‖y‖ ^ (α / q'))) ≤
        herbstPotential n α q' h x₁ + herbstPotential n α q' h x₂ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, herbstPotential_apply,
        herbstPotential_apply, ← lintegral_add_left' hm1]
      exact lintegral_mono htri
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc₀_pos).ne'] at hsum_le
    exact (ENNReal.add_lt_top.2 ⟨hV₁, hV₂⟩).not_ge hsum_le
  have hI₂_lt : (∫⁻ y : E,
      ENNReal.ofReal (‖y‖ ^ (α / q' - (n : ℝ))) *
        (h y * ENNReal.ofReal (‖y‖ ^ (α / q')))) < ⊤ := by
    let R₀ : ℝ := max 1 (2 * ‖x₁‖)
    let A : Set E := closedBall (0 : E) R₀
    have hpt_in : ∀ y ∈ A,
        ENNReal.ofReal (‖y‖ ^ (α / q' - (n : ℝ))) * (h y * ENNReal.ofReal (‖y‖ ^ (α / q'))) ≤
          ENNReal.ofReal (R₀ ^ (α / q' - (n : ℝ))) * (h y * ENNReal.ofReal (‖y‖ ^ (α / q'))) :=
      fun y hy ↦ mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow (norm_nonneg y) (mem_closedBall_zero_iff.1 hy) hγ_pos.le)) _
    have hpt_out : ∀ y ∈ Aᶜ,
        ENNReal.ofReal (‖y‖ ^ (α / q' - (n : ℝ))) * (h y * ENNReal.ofReal (‖y‖ ^ (α / q'))) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (α / q' - (n : ℝ))) *
            (ENNReal.ofReal (‖x₁ - y‖ ^ (α / q' - (n : ℝ))) * h y *
              ENNReal.ofReal (‖y‖ ^ (α / q'))) := fun y hy ↦ by
      have hy_gt : R₀ < ‖y‖ := not_le.1 (by simpa [A, mem_closedBall_zero_iff] using hy)
      have hx₁_le : ‖x₁‖ ≤ ‖y‖ / 2 := by
        have : 2 * ‖x₁‖ ≤ R₀ := le_max_right _ _
        linarith
      have hsub_ge : ‖y‖ / 2 ≤ ‖x₁ - y‖ := by
        have h1 : ‖y‖ - ‖x₁‖ ≤ ‖y - x₁‖ := norm_sub_norm_le y x₁
        rw [norm_sub_rev] at h1
        linarith
      have hpow : ‖y‖ ^ (α / q' - (n : ℝ)) ≤ (2 : ℝ) ^ (α / q' - (n : ℝ)) *
          ‖x₁ - y‖ ^ (α / q' - (n : ℝ)) := by
        calc ‖y‖ ^ (α / q' - (n : ℝ))
            = (2 * (‖y‖ / 2)) ^ (α / q' - (n : ℝ)) := by ring_nf
          _ = (2 : ℝ) ^ (α / q' - (n : ℝ)) * (‖y‖ / 2) ^ (α / q' - (n : ℝ)) :=
              Real.mul_rpow zero_le_two (by positivity)
          _ ≤ (2 : ℝ) ^ (α / q' - (n : ℝ)) * ‖x₁ - y‖ ^ (α / q' - (n : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (by positivity) hsub_ge hγ_pos.le)
                (Real.rpow_nonneg zero_le_two _)
      calc ENNReal.ofReal (‖y‖ ^ (α / q' - (n : ℝ))) * (h y * ENNReal.ofReal (‖y‖ ^ (α / q')))
          ≤ ENNReal.ofReal ((2 : ℝ) ^ (α / q' - (n : ℝ)) * ‖x₁ - y‖ ^ (α / q' - (n : ℝ))) *
              (h y * ENNReal.ofReal (‖y‖ ^ (α / q'))) :=
            mul_le_mul_left (ENNReal.ofReal_le_ofReal hpow) _
        _ = ENNReal.ofReal ((2 : ℝ) ^ (α / q' - (n : ℝ))) *
              (ENNReal.ofReal (‖x₁ - y‖ ^ (α / q' - (n : ℝ))) * h y *
                ENNReal.ofReal (‖y‖ ^ (α / q'))) := by
            rw [ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _)]; ring
    have hsplit : (∫⁻ y : E,
        ENNReal.ofReal (‖y‖ ^ (α / q' - (n : ℝ))) *
          (h y * ENNReal.ofReal (‖y‖ ^ (α / q')))) =
        (∫⁻ y in A, ENNReal.ofReal (‖y‖ ^ (α / q' - (n : ℝ))) *
          (h y * ENNReal.ofReal (‖y‖ ^ (α / q')))) +
        ∫⁻ y in Aᶜ, ENNReal.ofReal (‖y‖ ^ (α / q' - (n : ℝ))) *
          (h y * ENNReal.ofReal (‖y‖ ^ (α / q'))) := by
      rw [← lintegral_add_compl _ measurableSet_closedBall]
    rw [hsplit]
    refine ENNReal.add_lt_top.2 ⟨?_, ?_⟩
    · refine ((setLIntegral_mono' measurableSet_closedBall hpt_in).trans
        (setLIntegral_le_lintegral _ _)).trans_lt ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI₁_lt
    · refine ((setLIntegral_mono' measurableSet_closedBall.compl hpt_out).trans
        (setLIntegral_le_lintegral _ _)).trans_lt ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← herbstPotential_apply]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hV₁
  exact ⟨hI₁_lt, hI₂_lt⟩

private lemma step1_rearr_small_bound {n : ℕ} (hn : 1 ≤ n)
    {htilde : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hhtilde_meas : AEMeasurable htilde volume) {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    TauCeti.schwarzRearrangement volume htilde y ≤
      (∫⁻ z : EuclideanSpace ℝ (Fin n), htilde z) *
        (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
        ENNReal.ofReal (‖y‖ ^ (-(n : ℝ))) := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hvol1_pos : 0 < (volume : Measure E) (ball (0 : E) 1) :=
    measure_ball_pos volume (0 : E) zero_lt_one
  have hvol1_top : (volume : Measure E) (ball (0 : E) 1) < ⊤ := measure_ball_lt_top
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hvol_y : volume (ball (0 : E) ‖y‖) = ENNReal.ofReal (‖y‖ ^ n) * volume (ball (0 : E) 1) := by
    rw [Measure.addHaar_ball volume (0 : E) hy_pos.le, finrank_euclideanSpace_fin,
      ENNReal.ofReal_pow hy_pos.le]
  refine le_of_forall_lt fun s hs ↦ ?_
  obtain ⟨t, hst, ht⟩ := TauCeti.exists_lt_lt_measure_setOf_lt volume
    ((TauCeti.lt_schwarzRearrangement_iff volume).1 hs)
  have hmarkov : t * volume (ball (0 : E) ‖y‖) ≤ ∫⁻ z : E, htilde z := by
    have hsub : volume (ball (0 : E) ‖y‖) ≤ volume {z : E | t ≤ htilde z} :=
      ht.le.trans (measure_mono fun z hz ↦ mem_ofPred.2 (le_of_lt (mem_ofPred.1 hz)))
    exact (mul_le_mul_right hsub t).trans (mul_meas_ge_le_lintegral₀ hhtilde_meas t)
  have hprod_le : t * ENNReal.ofReal (‖y‖ ^ n) * volume (ball (0 : E) 1) ≤ ∫⁻ z : E, htilde z := by
    rwa [mul_assoc, ← hvol_y]
  have h1 : t * ENNReal.ofReal (‖y‖ ^ n) ≤ (∫⁻ z : E, htilde z) * (volume (ball (0 : E) 1))⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (ENNReal.le_div_iff_mul_le (Or.inl hvol1_pos.ne') (Or.inl hvol1_top.ne)).2 hprod_le
  have hyn_pos : 0 < ENNReal.ofReal (‖y‖ ^ n) := ENNReal.ofReal_pos.2 (pow_pos hy_pos n)
  have ht_le : t ≤ (∫⁻ z : E, htilde z) * (volume (ball (0 : E) 1))⁻¹ *
      ENNReal.ofReal (‖y‖ ^ (-(n : ℝ))) := by
    calc t = t * ENNReal.ofReal (‖y‖ ^ n) * (ENNReal.ofReal (‖y‖ ^ n))⁻¹ := by
          rw [mul_assoc, ENNReal.mul_inv_cancel hyn_pos.ne' ENNReal.ofReal_ne_top, mul_one]
      _ ≤ (∫⁻ z : E, htilde z) * (volume (ball (0 : E) 1))⁻¹ * (ENNReal.ofReal (‖y‖ ^ n))⁻¹ :=
          mul_le_mul_left h1 _
      _ = (∫⁻ z : E, htilde z) * (volume (ball (0 : E) 1))⁻¹ *
            ENNReal.ofReal (‖y‖ ^ (-(n : ℝ))) := by
          congr 1
          rw [← ENNReal.ofReal_inv_of_pos (pow_pos hy_pos n), Real.rpow_neg hy_pos.le,
            Real.rpow_natCast]
  exact hst.trans_le ht_le

private lemma step1_rearr_large_bound {n : ℕ} (hn : 1 ≤ n) {α q' : ℝ}
    (hγ_pos : 0 < α / q' - (n : ℝ)) {htilde : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hhtilde_meas : AEMeasurable htilde volume) {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    TauCeti.schwarzRearrangement volume htilde y ≤
      (∫⁻ z : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (‖z‖ ^ (α / q' - (n : ℝ))) * htilde z) *
        ENNReal.ofReal ((2 : ℝ) ^ (α / q' - (n : ℝ) + 1)) *
        (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
        ENNReal.ofReal (‖y‖ ^ (-(α / q'))) := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hvol1_pos : 0 < (volume : Measure E) (ball (0 : E) 1) :=
    measure_ball_pos volume (0 : E) zero_lt_one
  have hvol1_top : (volume : Measure E) (ball (0 : E) 1) < ⊤ := measure_ball_lt_top
  let M₂ : ℝ≥0∞ := ∫⁻ z : E, ENNReal.ofReal (‖z‖ ^ (α / q' - (n : ℝ))) * htilde z
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hvol_y : volume (ball (0 : E) ‖y‖) = ENNReal.ofReal (‖y‖ ^ n) * volume (ball (0 : E) 1) := by
    rw [Measure.addHaar_ball volume (0 : E) hy_pos.le, finrank_euclideanSpace_fin,
      ENNReal.ofReal_pow hy_pos.le]
  have hvol_half : volume (ball (0 : E) (‖y‖ / 2)) ≤ 2⁻¹ * volume (ball (0 : E) ‖y‖) := by
    rw [Measure.addHaar_ball volume (0 : E) (by positivity), finrank_euclideanSpace_fin,
      div_pow, ENNReal.ofReal_div_of_pos (pow_pos zero_lt_two n), hvol_y,
      ← ENNReal.mul_div_right_comm, ENNReal.div_eq_inv_mul]
    refine mul_le_mul_left ?_ _
    rw [ENNReal.inv_le_inv, ← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal (le_self_pow₀ (by norm_num) (by omega))
  refine le_of_forall_lt fun s hs ↦ ?_
  obtain ⟨t, hst, ht⟩ := TauCeti.exists_lt_lt_measure_setOf_lt volume
    ((TauCeti.lt_schwarzRearrangement_iff volume).1 hs)
  let T : Set E := {z : E | t < htilde z}
  let B : Set E := ball (0 : E) (‖y‖ / 2)
  have hT_diff : (2 : ℝ≥0∞)⁻¹ * volume (ball (0 : E) ‖y‖) ≤ volume (T \ B) := by
    have h_le : volume T ≤ volume B + volume (T \ B) :=
      (measure_mono fun z hz ↦ (Classical.em (z ∈ B)).elim Or.inl fun h ↦ Or.inr ⟨hz, h⟩).trans
        (measure_union_le _ _)
    have hlt : 2⁻¹ * volume (ball (0 : E) ‖y‖) + 2⁻¹ * volume (ball (0 : E) ‖y‖) <
        volume B + volume (T \ B) := by
      rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
      exact ht.trans_le h_le
    by_contra hcon
    rw [not_le] at hcon
    exact hlt.not_ge (add_le_add hvol_half hcon.le)
  let ht_mk := hhtilde_meas.mk htilde
  have hht_ae : htilde =ᵐ[volume] ht_mk := hhtilde_meas.ae_eq_mk
  let T' : Set E := {z : E | t < ht_mk z}
  have hT'_meas : MeasurableSet T' :=
    measurableSet_lt measurable_const hhtilde_meas.measurable_mk
  have hTT'_vol : volume (T \ B) = volume (T' \ B) := by
    refine measure_congr ?_
    filter_upwards [hht_ae] with z hz
    exact and_congr_left fun _ ↦ by change t < htilde z ↔ t < ht_mk z; rw [hz]
  have hM₂_ge : t * ENNReal.ofReal ((‖y‖ / 2) ^ (α / q' - (n : ℝ))) * volume (T' \ B) ≤ M₂ := by
    rw [← setLIntegral_const]
    have hmono : (∫⁻ _ in T' \ B, t * ENNReal.ofReal ((‖y‖ / 2) ^ (α / q' - (n : ℝ)))) ≤
        ∫⁻ z in T' \ B, ENNReal.ofReal (‖z‖ ^ (α / q' - (n : ℝ))) * ht_mk z := by
      refine setLIntegral_mono' (hT'_meas.diff measurableSet_ball) fun z hz ↦ ?_
      have hzB : ‖y‖ / 2 ≤ ‖z‖ := not_lt.1 (mem_ball_zero_iff.not.1 hz.2)
      have hpow : (‖y‖ / 2) ^ (α / q' - (n : ℝ)) ≤ ‖z‖ ^ (α / q' - (n : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hzB hγ_pos.le
      have htz : t ≤ ht_mk z := le_of_lt (mem_ofPred.1 hz.1)
      calc t * ENNReal.ofReal ((‖y‖ / 2) ^ (α / q' - (n : ℝ)))
          ≤ ht_mk z * ENNReal.ofReal (‖z‖ ^ (α / q' - (n : ℝ))) :=
            mul_le_mul' htz (ENNReal.ofReal_le_ofReal hpow)
        _ = ENNReal.ofReal (‖z‖ ^ (α / q' - (n : ℝ))) * ht_mk z := mul_comm _ _
    refine hmono.trans ((setLIntegral_le_lintegral _ _).trans_eq ?_)
    exact lintegral_congr_ae (hht_ae.symm.mono fun z hz ↦ by dsimp only; rw [hz])
  have hprod_ge : t * ENNReal.ofReal (‖y‖ ^ (α / q')) * volume (ball (0 : E) 1) ≤
      M₂ * ENNReal.ofReal ((2 : ℝ) ^ (α / q' - (n : ℝ) + 1)) := by
    have hsub_ge : t * ENNReal.ofReal ((‖y‖ / 2) ^ (α / q' - (n : ℝ))) *
        ((2 : ℝ≥0∞)⁻¹ * volume (ball (0 : E) ‖y‖)) ≤ M₂ :=
      (mul_le_mul_right (hT_diff.trans_eq hTT'_vol) _).trans hM₂_ge
    have hfac : ENNReal.ofReal ((‖y‖ / 2) ^ (α / q' - (n : ℝ))) * (2 : ℝ≥0∞)⁻¹ *
          ENNReal.ofReal (‖y‖ ^ n) =
        ENNReal.ofReal (‖y‖ ^ (α / q')) *
          (ENNReal.ofReal ((2 : ℝ) ^ (α / q' - (n : ℝ) + 1)))⁻¹ := by
      rw [show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal 2⁻¹ by
          rw [ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat],
        ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos zero_lt_two _),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
        ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (by positivity) _) (inv_nonneg.2
          zero_le_two)),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hy_pos.le _)]
      congr 1
      rw [div_eq_mul_inv ‖y‖ 2, Real.mul_rpow hy_pos.le (inv_nonneg.2 zero_le_two),
        ← Real.rpow_neg_one 2, ← Real.rpow_mul zero_le_two, neg_one_mul,
        ← Real.rpow_natCast ‖y‖ n]
      calc ‖y‖ ^ (α / q' - (n : ℝ)) * 2 ^ (-(α / q' - (n : ℝ))) * 2 ^ (-1 : ℝ) *
            ‖y‖ ^ (n : ℝ)
          = (‖y‖ ^ (α / q' - (n : ℝ)) * ‖y‖ ^ (n : ℝ)) *
              (2 ^ (-(α / q' - (n : ℝ))) * 2 ^ (-1 : ℝ)) := by ring
        _ = ‖y‖ ^ (α / q') * 2 ^ (-(α / q' - (n : ℝ) + 1)) := by
            rw [← Real.rpow_add hy_pos, ← Real.rpow_add zero_lt_two,
              show α / q' - (n : ℝ) + (n : ℝ) = α / q' by ring,
              show -(α / q' - (n : ℝ)) + (-1 : ℝ) = -(α / q' - (n : ℝ) + 1) by ring]
        _ = ‖y‖ ^ (α / q') * (2 ^ (α / q' - (n : ℝ) + 1))⁻¹ := by
            rw [Real.rpow_neg zero_le_two]
    have hreord : t * ENNReal.ofReal (‖y‖ ^ (α / q')) * volume (ball (0 : E) 1) *
          (ENNReal.ofReal ((2 : ℝ) ^ (α / q' - (n : ℝ) + 1)))⁻¹ ≤ M₂ := by
      calc t * ENNReal.ofReal (‖y‖ ^ (α / q')) * volume (ball (0 : E) 1) *
            (ENNReal.ofReal ((2 : ℝ) ^ (α / q' - (n : ℝ) + 1)))⁻¹
          = t * (ENNReal.ofReal (‖y‖ ^ (α / q')) *
              (ENNReal.ofReal ((2 : ℝ) ^ (α / q' - (n : ℝ) + 1)))⁻¹) *
              volume (ball (0 : E) 1) := by ring
        _ = t * (ENNReal.ofReal ((‖y‖ / 2) ^ (α / q' - (n : ℝ))) * (2 : ℝ≥0∞)⁻¹ *
              ENNReal.ofReal (‖y‖ ^ n)) * volume (ball (0 : E) 1) := by rw [hfac]
        _ = t * ENNReal.ofReal ((‖y‖ / 2) ^ (α / q' - (n : ℝ))) *
              ((2 : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (‖y‖ ^ n) * volume (ball (0 : E) 1))) := by ring
        _ = t * ENNReal.ofReal ((‖y‖ / 2) ^ (α / q' - (n : ℝ))) *
              ((2 : ℝ≥0∞)⁻¹ * volume (ball (0 : E) ‖y‖)) := by rw [← hvol_y]
        _ ≤ M₂ := hsub_ge
    have h2pos : 0 < ENNReal.ofReal ((2 : ℝ) ^ (α / q' - (n : ℝ) + 1)) :=
      ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos zero_lt_two _)
    calc t * ENNReal.ofReal (‖y‖ ^ (α / q')) * volume (ball (0 : E) 1)
        = (t * ENNReal.ofReal (‖y‖ ^ (α / q')) * volume (ball (0 : E) 1) *
            (ENNReal.ofReal ((2 : ℝ) ^ (α / q' - (n : ℝ) + 1)))⁻¹) *
            ENNReal.ofReal ((2 : ℝ) ^ (α / q' - (n : ℝ) + 1)) := by
          rw [mul_assoc _ (ENNReal.ofReal _)⁻¹ _,
            ENNReal.inv_mul_cancel h2pos.ne' ENNReal.ofReal_ne_top, mul_one]
      _ ≤ M₂ * ENNReal.ofReal ((2 : ℝ) ^ (α / q' - (n : ℝ) + 1)) :=
          mul_le_mul_left hreord _
  have h1 : t * ENNReal.ofReal (‖y‖ ^ (α / q')) ≤
      M₂ * ENNReal.ofReal ((2 : ℝ) ^ (α / q' - (n : ℝ) + 1)) * (volume (ball (0 : E) 1))⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (ENNReal.le_div_iff_mul_le (Or.inl hvol1_pos.ne') (Or.inl hvol1_top.ne)).2 hprod_ge
  have hyα_pos : 0 < ENNReal.ofReal (‖y‖ ^ (α / q')) :=
    ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hy_pos _)
  have ht_le : t ≤ M₂ * ENNReal.ofReal ((2 : ℝ) ^ (α / q' - (n : ℝ) + 1)) *
      (volume (ball (0 : E) 1))⁻¹ * ENNReal.ofReal (‖y‖ ^ (-(α / q'))) := by
    calc t = t * ENNReal.ofReal (‖y‖ ^ (α / q')) * (ENNReal.ofReal (‖y‖ ^ (α / q')))⁻¹ := by
          rw [mul_assoc, ENNReal.mul_inv_cancel hyα_pos.ne' ENNReal.ofReal_ne_top, mul_one]
      _ ≤ M₂ * ENNReal.ofReal ((2 : ℝ) ^ (α / q' - (n : ℝ) + 1)) * (volume (ball (0 : E) 1))⁻¹ *
            (ENNReal.ofReal (‖y‖ ^ (α / q')))⁻¹ := mul_le_mul_left h1 _
      _ = M₂ * ENNReal.ofReal ((2 : ℝ) ^ (α / q' - (n : ℝ) + 1)) * (volume (ball (0 : E) 1))⁻¹ *
            ENNReal.ofReal (‖y‖ ^ (-(α / q'))) := by
          congr 1
          rw [← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hy_pos _),
            Real.rpow_neg hy_pos.le]
  exact hst.trans_le ht_le

/-- Normalized weighted Schwarz rearrangement reduction (Step 1): replaces a nonnegative
`L^p`-normalized test function `h₀` with finite `‖V_α(h₀)‖_{L^q}` by a radially nonincreasing
profile `x ↦ f ‖x‖` whose weighted profile `r ↦ r^{α/q'} f r` is also nonincreasing on `(0, ∞)`,
preserving `‖f ‖·‖‖_{L^p} = 1` and not increasing `‖V_α(·)‖_{L^q}`. -/
lemma step1_normalized_weighted_rearrangement {n : ℕ} (hn : 1 ≤ n) {α p q' : ℝ}
    (hp0 : 0 < p) (hq'0 : 0 < q') (hq'1 : q' < 1) (hα : (n : ℝ) < α)
    (hcri : IsReversedHerbstCritical n α p q')
    {h₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hh₀_meas : AEMeasurable h₀ volume)
    (hh₀_nn : ∀ x, 0 ≤ h₀ x) (hh₀_norm : realSignedLpNorm h₀ p volume = 1)
    (hV₀_lt : signedLpNorm (realHerbstPotential n α q' h₀) (negConjugate q') volume < ⊤) :
    ∃ (f : ℝ → ℝ),
      Measurable f ∧ f 0 = 0 ∧ (∀ r, 0 ≤ f r) ∧ AntitoneOn f (Ioi 0) ∧
      AntitoneOn (fun r ↦ r ^ (α / q') * f r) (Ioi 0) ∧
      realSignedLpNorm (fun x : EuclideanSpace ℝ (Fin n) ↦ f ‖x‖) p volume = 1 ∧
      MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ f ‖x‖) (ENNReal.ofReal p) volume ∧
      signedLpNorm (realHerbstPotential n α q' (fun x : EuclideanSpace ℝ (Fin n) ↦ f ‖x‖))
          (negConjugate q') volume ≤
        signedLpNorm (realHerbstPotential n α q' h₀) (negConjugate q') volume := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hα_pos : 0 < α := lt_trans (by positivity) hα
  have hαq'_pos : 0 < α / q' := div_pos hα_pos hq'0
  have hγ_pos : 0 < α / q' - (n : ℝ) := alpha_div_q'_sub_n_pos hq'0 hq'1 hα
  have hq_neg : negConjugate q' < 0 := negConjugate_neg hq'0 hq'1
  let h₀E : E → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (h₀ z)
  have hh₀E_meas : AEMeasurable h₀E volume := ENNReal.measurable_ofReal.comp_aemeasurable hh₀_meas
  have hh₀E_norm : signedLpNorm h₀E p volume = 1 := by
    rw [realSignedLpNorm_def] at hh₀_norm
    have heq : (fun z ↦ ENNReal.ofReal |h₀ z|) = h₀E := by
      ext z; rw [abs_of_nonneg (hh₀_nn z)]
    rwa [heq] at hh₀_norm
  obtain ⟨x₁, x₂, hx₁₂, hV₁, hV₂⟩ :=
    two_distinct_points_of_signedLpNorm_lt_top hn hq_neg
      (by simpa [realHerbstPotential_def] using hV₀_lt)
  obtain ⟨hI₁_lt, hI₂_lt⟩ := two_point_weighted_l1_bound hq'0 hq'1 hα hh₀E_meas hx₁₂ hV₁ hV₂
  let htilde : E → ℝ≥0∞ := fun z ↦ h₀E z * ENNReal.ofReal (‖z‖ ^ (α / q'))
  have hhtilde_meas : AEMeasurable htilde volume :=
    hh₀E_meas.mul (ENNReal.measurable_ofReal.comp
      (continuous_norm.measurable.pow_const _)).aemeasurable
  let S : E → ℝ≥0∞ := TauCeti.schwarzRearrangement volume htilde
  have hvol1_pos : 0 < (volume : Measure E) (ball (0 : E) 1) :=
    measure_ball_pos volume (0 : E) zero_lt_one
  have hvol1_top : (volume : Measure E) (ball (0 : E) 1) < ⊤ := measure_ball_lt_top
  let M₁ : ℝ≥0∞ := ∫⁻ z : E, htilde z
  let M₂ : ℝ≥0∞ := ∫⁻ z : E, ENNReal.ofReal (‖z‖ ^ (α / q' - (n : ℝ))) * htilde z
  let C₁ : ℝ≥0∞ := M₁ * (volume (ball (0 : E) 1))⁻¹
  let C₂ : ℝ≥0∞ := M₂ * ENNReal.ofReal ((2 : ℝ) ^ (α / q' - (n : ℝ) + 1)) *
    (volume (ball (0 : E) 1))⁻¹
  have hC₁_top : C₁ < ⊤ := ENNReal.mul_lt_top hI₁_lt (ENNReal.inv_lt_top.2 hvol1_pos)
  have hC₂_top : C₂ < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top hI₂_lt ENNReal.ofReal_lt_top)
      (ENNReal.inv_lt_top.2 hvol1_pos)
  have hS_small : ∀ y : E, y ≠ 0 → S y ≤ C₁ * ENNReal.ofReal (‖y‖ ^ (-(n : ℝ))) := fun y hy ↦
    step1_rearr_small_bound hn hhtilde_meas hy
  have hS_large : ∀ y : E, y ≠ 0 → S y ≤ C₂ * ENNReal.ofReal (‖y‖ ^ (-(α / q'))) := fun y hy ↦
    step1_rearr_large_bound hn hγ_pos hhtilde_meas hy
  let hW : E → ℝ≥0∞ := weightedRearrangement n α q' h₀E
  have hhW_meas : Measurable hW := measurable_weightedRearrangement n α q' h₀E
  have hhW_bd_small : ∀ y : E, y ≠ 0 →
      hW y ^ p ≤ C₁ ^ p * ENNReal.ofReal (‖y‖ ^ (-p * ((n : ℝ) + α / q'))) := fun y hy ↦ by
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy
    have hW_le : hW y ≤ C₁ * ENNReal.ofReal (‖y‖ ^ (-((n : ℝ) + α / q'))) := by
      dsimp only [hW]
      rw [weightedRearrangement_apply]
      calc ENNReal.ofReal (‖y‖ ^ (-(α / q'))) * S y
          ≤ ENNReal.ofReal (‖y‖ ^ (-(α / q'))) * (C₁ * ENNReal.ofReal (‖y‖ ^ (-(n : ℝ)))) :=
            mul_le_mul_right (hS_small y hy) _
        _ = C₁ * (ENNReal.ofReal (‖y‖ ^ (-(α / q'))) * ENNReal.ofReal (‖y‖ ^ (-(n : ℝ)))) := by
            ring
        _ = C₁ * ENNReal.ofReal (‖y‖ ^ (-((n : ℝ) + α / q'))) := by
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hy_pos.le _), ← Real.rpow_add hy_pos,
              show -(α / q') + -(n : ℝ) = -((n : ℝ) + α / q') by ring]
    calc hW y ^ p ≤ (C₁ * ENNReal.ofReal (‖y‖ ^ (-((n : ℝ) + α / q')))) ^ p :=
          ENNReal.rpow_le_rpow hW_le hp0.le
      _ = C₁ ^ p * ENNReal.ofReal (‖y‖ ^ (-((n : ℝ) + α / q'))) ^ p :=
          ENNReal.mul_rpow_of_nonneg _ _ hp0.le
      _ = C₁ ^ p * ENNReal.ofReal (‖y‖ ^ (-p * ((n : ℝ) + α / q'))) := by
          rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hy_pos _),
            ← Real.rpow_mul hy_pos.le,
            show -((n : ℝ) + α / q') * p = -p * ((n : ℝ) + α / q') by ring]
  have hhW_bd_large : ∀ y : E, y ≠ 0 →
      hW y ^ p ≤ C₂ ^ p * ENNReal.ofReal (‖y‖ ^ (-(2 * p * α / q'))) := fun y hy ↦ by
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy
    have hW_le : hW y ≤ C₂ * ENNReal.ofReal (‖y‖ ^ (-(2 * α / q'))) := by
      dsimp only [hW]
      rw [weightedRearrangement_apply]
      calc ENNReal.ofReal (‖y‖ ^ (-(α / q'))) * S y
          ≤ ENNReal.ofReal (‖y‖ ^ (-(α / q'))) * (C₂ * ENNReal.ofReal (‖y‖ ^ (-(α / q')))) :=
            mul_le_mul_right (hS_large y hy) _
        _ = C₂ * (ENNReal.ofReal (‖y‖ ^ (-(α / q'))) * ENNReal.ofReal (‖y‖ ^ (-(α / q')))) := by
            ring
        _ = C₂ * ENNReal.ofReal (‖y‖ ^ (-(2 * α / q'))) := by
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hy_pos.le _), ← Real.rpow_add hy_pos,
              show -(α / q') + -(α / q') = -(2 * α / q') by ring]
    calc hW y ^ p ≤ (C₂ * ENNReal.ofReal (‖y‖ ^ (-(2 * α / q')))) ^ p :=
          ENNReal.rpow_le_rpow hW_le hp0.le
      _ = C₂ ^ p * ENNReal.ofReal (‖y‖ ^ (-(2 * α / q'))) ^ p :=
          ENNReal.mul_rpow_of_nonneg _ _ hp0.le
      _ = C₂ ^ p * ENNReal.ofReal (‖y‖ ^ (-(2 * p * α / q'))) := by
          rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hy_pos _),
            ← Real.rpow_mul hy_pos.le, show -(2 * α / q') * p = -(2 * p * α / q') by ring]
  have hhW_int_lt : ∫⁻ y : E, hW y ^ p < ⊤ := by
    rw [← lintegral_add_compl _ isClosed_closedBall.measurableSet (s := closedBall (0 : E) 1)]
    refine ENNReal.add_lt_top.2 ⟨?_, ?_⟩
    · have hexp_in : -(Module.finrank ℝ E : ℝ) < -p * ((n : ℝ) + α / q') := by
        rw [finrank_euclideanSpace_fin]
        have h1 : p * (1 + α / ((n : ℝ) * q')) < p * (1 / p) :=
          mul_lt_mul_of_pos_left (one_add_alpha_div_lt_one_div_p hn hq'0 hα hcri) hp0
        rw [mul_one_div_cancel hp0.ne'] at h1
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have h2 : p * ((n : ℝ) + α / q') = (n : ℝ) * (p * (1 + α / ((n : ℝ) * q'))) := by
          field_simp [hn_pos.ne', hq'0.ne']
        nlinarith
      have hint_in : IntegrableOn (fun y : E ↦ ‖y‖ ^ (-p * ((n : ℝ) + α / q')))
          (ball (0 : E) 2) volume := TauCeti.integrableOn_norm_rpow_ball hexp_in
      have hfin_in : ∫⁻ y in closedBall (0 : E) 1,
          ENNReal.ofReal (‖y‖ ^ (-p * ((n : ℝ) + α / q'))) < ⊤ := by
        refine (lintegral_mono_set (closedBall_subset_ball (by norm_num : (1 : ℝ) < 2))).trans_lt ?_
        have hnn : 0 ≤ᵐ[volume.restrict (ball (0 : E) 2)]
            fun y : E ↦ ‖y‖ ^ (-p * ((n : ℝ) + α / q')) :=
          Eventually.of_forall fun y ↦ Real.rpow_nonneg (norm_nonneg y) _
        rw [← ofReal_integral_eq_lintegral_ofReal hint_in hnn]
        exact ENNReal.ofReal_lt_top
      have hae_in : (closedBall (0 : E) 1).indicator (fun y ↦ hW y ^ p) ≤ᵐ[volume]
          (closedBall (0 : E) 1).indicator
            (fun y ↦ C₁ ^ p * ENNReal.ofReal (‖y‖ ^ (-p * ((n : ℝ) + α / q')))) := by
        filter_upwards [(volume : Measure E).ae_ne 0] with y hy
        by_cases hmem : y ∈ closedBall (0 : E) 1
        · simp only [hmem, indicator_of_mem]; exact hhW_bd_small y hy
        · simp [hmem]
      refine ((lintegral_indicator isClosed_closedBall.measurableSet _).symm.trans_le
        ((lintegral_mono_ae hae_in).trans_eq
          (lintegral_indicator isClosed_closedBall.measurableSet _))).trans_lt ?_
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le hC₁_top.ne)]
      exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp0.le hC₁_top.ne) hfin_in
    · have hexp_out : -(2 * p * α / q') < -(Module.finrank ℝ E : ℝ) := by
        rw [finrank_euclideanSpace_fin]
        linarith [n_lt_two_mul_p_mul_alpha_div_q' hn hp0 hq'0 hq'1 hcri]
      have hint_out : IntegrableOn (fun y : E ↦ ‖y‖ ^ (-(2 * p * α / q')))
          (closedBall (0 : E) 1)ᶜ volume :=
        (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff zero_lt_one).2 hexp_out
      have hfin_out : ∫⁻ y in (closedBall (0 : E) 1)ᶜ,
          ENNReal.ofReal (‖y‖ ^ (-(2 * p * α / q'))) < ⊤ := by
        have hnn : 0 ≤ᵐ[volume.restrict (closedBall (0 : E) 1)ᶜ]
            fun y : E ↦ ‖y‖ ^ (-(2 * p * α / q')) :=
          Eventually.of_forall fun y ↦ Real.rpow_nonneg (norm_nonneg y) _
        rw [← ofReal_integral_eq_lintegral_ofReal hint_out hnn]
        exact ENNReal.ofReal_lt_top
      have hmono_out : ∫⁻ y in (closedBall (0 : E) 1)ᶜ, hW y ^ p ≤
          ∫⁻ y in (closedBall (0 : E) 1)ᶜ,
            C₂ ^ p * ENNReal.ofReal (‖y‖ ^ (-(2 * p * α / q'))) :=
        setLIntegral_mono' isClosed_closedBall.measurableSet.compl fun y hy ↦ by
          have hy0 : y ≠ 0 := fun h0 ↦ hy (by simp [h0])
          exact hhW_bd_large y hy0
      refine hmono_out.trans_lt ?_
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le hC₂_top.ne)]
      exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp0.le hC₂_top.ne) hfin_out
  have hhW_norm_ge1 : 1 ≤ signedLpNorm hW p volume := by
    rw [← hh₀E_norm]
    exact signedLpNorm_le_weightedRearrangement hn hp0 hq'0 hα_pos hh₀E_meas
  have hhW_norm_lt : signedLpNorm hW p volume < ⊤ := by
    rw [signedLpNorm_def]
    exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 hp0.le) hhW_int_lt.ne
  have hhW_norm_pos : 0 < signedLpNorm hW p volume := lt_of_lt_of_le zero_lt_one hhW_norm_ge1
  let c : ℝ := (signedLpNorm hW p volume).toReal⁻¹
  have hc_pos : 0 < c := inv_pos.2 (ENNReal.toReal_pos hhW_norm_pos.ne' hhW_norm_lt.ne)
  have hc_le1 : c ≤ 1 := by
    dsimp only [c]
    rw [inv_le_one_iff₀]
    right
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hhW_norm_lt.ne hhW_norm_ge1
  obtain ⟨e₀, he₀⟩ := exists_norm_eq E zero_le_one
  let f : ℝ → ℝ := fun r ↦ if 0 < r then c * (hW (r • e₀)).toReal else 0
  have hf_meas : Measurable f :=
    Measurable.ite measurableSet_Ioi
      (measurable_const.mul (ENNReal.measurable_toReal.comp
        (hhW_meas.comp (measurable_id.smul_const e₀)))) measurable_const
  have hf0 : f 0 = 0 := by simp [f]
  have hf_nn : ∀ r, 0 ≤ f r := fun r ↦ by
    by_cases hr : 0 < r
    · simp only [f, hr, ↓reduceIte]; exact mul_nonneg hc_pos.le ENNReal.toReal_nonneg
    · simp [f, hr]
  have hf_ne_top : ∀ r : ℝ, 0 < r → hW (r • e₀) ≠ ⊤ := fun r hr ↦ by
    have hr0 : r • e₀ ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_smul, he₀, mul_one, Real.norm_of_nonneg hr.le]
      exact hr.ne'
    have hle : hW (r • e₀) ^ p ≤ C₁ ^ p * ENNReal.ofReal (‖r • e₀‖ ^ (-p * ((n : ℝ) + α / q'))) :=
      hhW_bd_small (r • e₀) hr0
    have hpow_lt : hW (r • e₀) ^ p < ⊤ :=
      hle.trans_lt (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp0.le hC₁_top.ne)
        ENNReal.ofReal_lt_top)
    intro htop
    rw [htop, ENNReal.top_rpow_of_pos hp0] at hpow_lt
    exact lt_irrefl _ hpow_lt
  have hS_ne_top : ∀ r : ℝ, 0 < r → S (r • e₀) ≠ ⊤ := fun r hr ↦ by
    have hr0 : r • e₀ ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_smul, he₀, mul_one, Real.norm_of_nonneg hr.le]
      exact hr.ne'
    exact ((hS_small (r • e₀) hr0).trans_lt
      (ENNReal.mul_lt_top hC₁_top ENNReal.ofReal_lt_top)).ne
  have hf_anti : AntitoneOn f (Ioi 0) := fun r₁ hr₁ r₂ hr₂ hr ↦ by
    simp only [f, mem_Ioi.1 hr₁, mem_Ioi.1 hr₂, ↓reduceIte]
    refine mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (hf_ne_top r₁ hr₁) ?_) hc_pos.le
    dsimp only [hW]
    rw [weightedRearrangement_apply, weightedRearrangement_apply]
    have h1 : ENNReal.ofReal (‖r₂ • e₀‖ ^ (-(α / q'))) ≤
        ENNReal.ofReal (‖r₁ • e₀‖ ^ (-(α / q'))) := by
      rw [norm_smul, norm_smul, he₀, mul_one, mul_one,
        Real.norm_of_nonneg (mem_Ioi.1 hr₁).le, Real.norm_of_nonneg (mem_Ioi.1 hr₂).le]
      exact ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_nonpos hr₁ hr (neg_nonpos.2 hαq'_pos.le))
    have h2 : S (r₂ • e₀) ≤ S (r₁ • e₀) :=
      TauCeti.schwarzRearrangement_le_of_norm_le volume htilde (by
        rw [norm_smul, norm_smul, he₀, mul_one, mul_one,
          Real.norm_of_nonneg (mem_Ioi.1 hr₁).le, Real.norm_of_nonneg (mem_Ioi.1 hr₂).le]
        exact hr)
    exact mul_le_mul' h1 h2
  have hwf_anti : AntitoneOn (fun r ↦ r ^ (α / q') * f r) (Ioi 0) := fun r₁ hr₁ r₂ hr₂ hr ↦ by
    have hr₁' : 0 < r₁ := mem_Ioi.1 hr₁
    have hr₂' : 0 < r₂ := mem_Ioi.1 hr₂
    simp only [f, hr₁', hr₂', ↓reduceIte]
    have hre1 : r₁ ^ (α / q') * (c * (hW (r₁ • e₀)).toReal) = c * (S (r₁ • e₀)).toReal := by
      have hnrm : ‖r₁ • e₀‖ = r₁ := by
        rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg hr₁'.le]
      have hne : r₁ • e₀ ≠ 0 := by rw [← norm_ne_zero_iff, hnrm]; exact hr₁'.ne'
      have heq := weightedRearrangement_mul_weight_of_ne_zero α q' h₀E hne
      rw [hnrm] at heq
      have hto : (hW (r₁ • e₀)).toReal * r₁ ^ (α / q') = (S (r₁ • e₀)).toReal := by
        rw [← ENNReal.toReal_ofReal (Real.rpow_nonneg hr₁'.le _), ← ENNReal.toReal_mul]
        exact congrArg ENNReal.toReal heq
      rw [← hto]; ring
    have hre2 : r₂ ^ (α / q') * (c * (hW (r₂ • e₀)).toReal) = c * (S (r₂ • e₀)).toReal := by
      have hnrm : ‖r₂ • e₀‖ = r₂ := by
        rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg hr₂'.le]
      have hne : r₂ • e₀ ≠ 0 := by rw [← norm_ne_zero_iff, hnrm]; exact hr₂'.ne'
      have heq := weightedRearrangement_mul_weight_of_ne_zero α q' h₀E hne
      rw [hnrm] at heq
      have hto : (hW (r₂ • e₀)).toReal * r₂ ^ (α / q') = (S (r₂ • e₀)).toReal := by
        rw [← ENNReal.toReal_ofReal (Real.rpow_nonneg hr₂'.le _), ← ENNReal.toReal_mul]
        exact congrArg ENNReal.toReal heq
      rw [← hto]; ring
    rw [hre1, hre2]
    refine mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (hS_ne_top r₁ hr₁') ?_) hc_pos.le
    exact TauCeti.schwarzRearrangement_le_of_norm_le volume htilde (by
      rw [norm_smul, norm_smul, he₀, mul_one, mul_one,
        Real.norm_of_nonneg hr₁'.le, Real.norm_of_nonneg hr₂'.le]
      exact hr)
  have hf_ae_eq :
      (fun x : E ↦ ENNReal.ofReal (f ‖x‖)) =ᵐ[volume] fun x ↦ ENNReal.ofReal c * hW x := by
    filter_upwards [(volume : Measure E).ae_ne 0] with x hx
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hsym : hW x = hW (‖x‖ • e₀) :=
      weightedRearrangement_eq_of_norm_eq n α q' h₀E (by
        rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg hx_pos.le])
    dsimp only [f]
    simp only [hx_pos, ↓reduceIte]
    rw [ENNReal.ofReal_mul hc_pos.le, hsym, ENNReal.ofReal_toReal (hf_ne_top ‖x‖ hx_pos)]
  have hf_norm : realSignedLpNorm (fun x : E ↦ f ‖x‖) p volume = 1 := by
    rw [realSignedLpNorm_def,
      show (fun x : E ↦ ENNReal.ofReal |f ‖x‖|) = fun x : E ↦ ENNReal.ofReal (f ‖x‖) from
        funext fun x ↦ by rw [abs_of_nonneg (hf_nn _)],
      signedLpNorm_congr_ae hf_ae_eq,
      signedLpNorm_const_mul hp0.ne' (ENNReal.ofReal_pos.2 hc_pos).ne' ENNReal.ofReal_ne_top]
    dsimp only [c]
    rw [ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hhW_norm_pos.ne' hhW_norm_lt.ne),
      ENNReal.ofReal_toReal hhW_norm_lt.ne, ENNReal.inv_mul_cancel hhW_norm_pos.ne' hhW_norm_lt.ne]
  have hf_mem : MemLp (fun x : E ↦ f ‖x‖) (ENNReal.ofReal p) volume := by
    have hmeas : AEStronglyMeasurable (fun x : E ↦ f ‖x‖) volume :=
      (hf_meas.comp continuous_norm.measurable).aestronglyMeasurable
    rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.2 hp0).ne'
      ENNReal.ofReal_ne_top hmeas, ENNReal.toReal_ofReal hp0.le]
    have hcongr : (fun x : E ↦ ‖f ‖x‖‖ₑ ^ p) =ᵐ[volume] fun x ↦ (ENNReal.ofReal c * hW x) ^ p :=
      hf_ae_eq.mono fun x hx ↦ by
        dsimp only at hx ⊢
        rw [Real.eNorm_eq_ofReal (hf_nn _), hx]
    rw [lintegral_congr_ae hcongr]
    have hmul : ∫⁻ x : E, (ENNReal.ofReal c * hW x) ^ p =
        ENNReal.ofReal c ^ p * ∫⁻ x : E, hW x ^ p := by
      rw [← lintegral_const_mul _ (hhW_meas.pow_const p)]
      exact lintegral_congr fun x ↦ ENNReal.mul_rpow_of_nonneg _ _ hp0.le
    rw [hmul]
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp0.le ENNReal.ofReal_ne_top) hhW_int_lt
  have hpot_le : signedLpNorm (realHerbstPotential n α q' (fun x ↦ f ‖x‖))
      (negConjugate q') volume ≤
      signedLpNorm (realHerbstPotential n α q' h₀) (negConjugate q') volume := by
    have hV_eq : realHerbstPotential n α q' (fun x ↦ f ‖x‖) =
        fun x ↦ ENNReal.ofReal c * herbstPotential n α q' hW x := by
      ext x
      rw [realHerbstPotential_apply, herbstPotential_congr_ae α q' hf_ae_eq x,
        herbstPotential_apply, herbstPotential_apply,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_congr fun y ↦ by ring
    rw [hV_eq, signedLpNorm_const_mul hq_neg.ne (ENNReal.ofReal_pos.2 hc_pos).ne'
      ENNReal.ofReal_ne_top]
    calc ENNReal.ofReal c * signedLpNorm (herbstPotential n α q' hW) (negConjugate q') volume
        ≤ 1 * signedLpNorm (herbstPotential n α q' hW) (negConjugate q') volume :=
          mul_le_mul_left (ENNReal.ofReal_le_one.2 hc_le1) _
      _ = signedLpNorm (herbstPotential n α q' hW) (negConjugate q') volume := one_mul _
      _ ≤ signedLpNorm (herbstPotential n α q' h₀E) (negConjugate q') volume :=
          signedLpNorm_herbstPotential_weightedRearrangement_le hn hq'0 hq'1 hα hh₀E_meas
      _ = signedLpNorm (realHerbstPotential n α q' h₀) (negConjugate q') volume := by
          rw [realHerbstPotential_def]
  exact ⟨f, hf_meas, hf0, hf_nn, hf_anti, hwf_anti, hf_norm, hf_mem, hpot_le⟩

/-- Critical radial dilation invariance (Step 1): under `IsReversedHerbstCritical n α p q'`,
rescaling `x ↦ λ^{n/p} f(λ ‖x‖)` (`0 < λ`) preserves both the `L^p(ℝⁿ)` norm and the `L^q(ℝⁿ)`
norm of `realHerbstPotential n α q'`. -/
lemma step1_radial_dilation_invariance {n : ℕ} (hn : 1 ≤ n) {α p q' lam : ℝ}
    (hp0 : 0 < p) (hq'0 : 0 < q') (hq'1 : q' < 1) (hcri : IsReversedHerbstCritical n α p q')
    (hlam : 0 < lam) (f : ℝ → ℝ) (hf_nn : ∀ r, 0 ≤ f r) :
    let H : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ lam ^ ((n : ℝ) / p) * f (lam * ‖x‖)
    realSignedLpNorm H p volume =
        realSignedLpNorm (fun x : EuclideanSpace ℝ (Fin n) ↦ f ‖x‖) p volume ∧
      signedLpNorm (realHerbstPotential n α q' H) (negConjugate q') volume =
        signedLpNorm (realHerbstPotential n α q' (fun x : EuclideanSpace ℝ (Fin n) ↦ f ‖x‖))
          (negConjugate q') volume := by
  intro H
  let E := EuclideanSpace ℝ (Fin n)
  have hq_neg : negConjugate q' < 0 := negConjugate_neg hq'0 hq'1
  have hcri' := (isReversedHerbstCritical_iff n α p q').1 hcri
  have hhn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hscale : α / q' + (n : ℝ) / negConjugate q' = -(α / q') + (n : ℝ) / p := by
    have h1q : 1 / negConjugate q' = 1 - 1 / q' := by linarith [one_div_negConjugate_add q']
    have hmul : (n : ℝ) / p + (n : ℝ) / q' - 2 * α / q' = (n : ℝ) := by
      calc (n : ℝ) / p + (n : ℝ) / q' - 2 * α / q'
          = (n : ℝ) * (1 / p + 1 / q' - 2 * α / (q' * (n : ℝ))) := by
              field_simp [hp0.ne', hq'0.ne', hhn_pos.ne']
        _ = (n : ℝ) := by rw [hcri', mul_one]
    have hnq : (n : ℝ) / negConjugate q' = (n : ℝ) - (n : ℝ) / q' := by
      calc (n : ℝ) / negConjugate q' = (n : ℝ) * (1 / negConjugate q') := by ring
        _ = (n : ℝ) - (n : ℝ) / q' := by rw [h1q]; ring
    linarith [show 2 * α / q' = α / q' + α / q' by ring]
  have hH_nn : ∀ x : E, 0 ≤ H x := fun x ↦ mul_nonneg (Real.rpow_nonneg hlam.le _) (hf_nn _)
  have hnorm_eq :
      realSignedLpNorm H p volume = realSignedLpNorm (fun x : E ↦ f ‖x‖) p volume := by
    rw [realSignedLpNorm_def, realSignedLpNorm_def, signedLpNorm_def, signedLpNorm_def]
    congr 1
    have h1 : (fun x : E ↦ ENNReal.ofReal |H x| ^ p) =
        fun x : E ↦ ENNReal.ofReal (lam ^ n) * ENNReal.ofReal |f ‖lam • x‖| ^ p := by
      ext x
      have hlam_norm : ‖lam • x‖ = lam * ‖x‖ := by
        rw [norm_smul, Real.norm_of_nonneg hlam.le]
      rw [abs_of_nonneg (hH_nn x), abs_of_nonneg (hf_nn _), hlam_norm]
      dsimp only [H]
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg hlam.le _),
        ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hlam _),
        ← Real.rpow_mul hlam.le, div_mul_cancel₀ _ hp0.ne', Real.rpow_natCast]
    rw [h1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      Measure.lintegral_comp_smul (μ := (volume : Measure E))
        (fun z : E ↦ ENNReal.ofReal |f ‖z‖| ^ p) hlam.ne',
      finrank_euclideanSpace_fin, abs_inv, abs_of_pos (pow_pos hlam n),
      ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hlam.le n),
      mul_inv_cancel₀ (pow_pos hlam n).ne', ENNReal.ofReal_one, one_mul]
  have hV_scale : ∀ x : E,
      realHerbstPotential n α q' H x =
        ENNReal.ofReal (lam ^ ((n : ℝ) / negConjugate q')) *
          realHerbstPotential n α q' (fun z : E ↦ f ‖z‖) (lam • x) := fun x ↦ by
    rw [realHerbstPotential_apply, herbstPotential_apply, realHerbstPotential_apply,
      herbstPotential_apply]
    have hpt : (fun y : E ↦ ENNReal.ofReal (‖x - y‖ ^ (α / q' - (n : ℝ))) *
          ENNReal.ofReal (H y) * ENNReal.ofReal (‖y‖ ^ (α / q'))) =
        fun y : E ↦ ENNReal.ofReal (lam ^ ((n : ℝ) / negConjugate q')) *
          (ENNReal.ofReal (lam ^ n) *
            (ENNReal.ofReal (‖lam • x - lam • y‖ ^ (α / q' - (n : ℝ))) *
              ENNReal.ofReal (f ‖lam • y‖) * ENNReal.ofReal (‖lam • y‖ ^ (α / q')))) := by
      ext y
      have hlam_y : ‖lam • y‖ = lam * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg hlam.le]
      have hlam_sub : ‖lam • x - lam • y‖ = lam * ‖x - y‖ := by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg hlam.le]
      dsimp only [H]
      rw [hlam_y, hlam_sub, Real.mul_rpow hlam.le (norm_nonneg _),
        Real.mul_rpow hlam.le (norm_nonneg _),
        ENNReal.ofReal_mul (Real.rpow_nonneg hlam.le _),
        ENNReal.ofReal_mul (Real.rpow_nonneg hlam.le _),
        ENNReal.ofReal_mul (Real.rpow_nonneg hlam.le _)]
      have hpow_lam : ENNReal.ofReal (lam ^ ((n : ℝ) / p)) =
          ENNReal.ofReal (lam ^ ((n : ℝ) / negConjugate q')) * ENNReal.ofReal (lam ^ n) *
            ENNReal.ofReal (lam ^ (α / q' - (n : ℝ))) * ENNReal.ofReal (lam ^ (α / q')) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hlam.le _),
          ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hlam.le _) (pow_nonneg hlam.le n)),
          ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (Real.rpow_nonneg hlam.le _)
            (pow_nonneg hlam.le n)) (Real.rpow_nonneg hlam.le _)),
          ← Real.rpow_natCast lam n, ← Real.rpow_add hlam, ← Real.rpow_add hlam,
          ← Real.rpow_add hlam]
        congr 2; linarith
      calc ENNReal.ofReal (‖x - y‖ ^ (α / q' - (n : ℝ))) *
              (ENNReal.ofReal (lam ^ ((n : ℝ) / p)) * ENNReal.ofReal (f (lam * ‖y‖))) *
              ENNReal.ofReal (‖y‖ ^ (α / q'))
          = ENNReal.ofReal (lam ^ ((n : ℝ) / p)) *
              (ENNReal.ofReal (‖x - y‖ ^ (α / q' - (n : ℝ))) * ENNReal.ofReal (f (lam * ‖y‖)) *
                ENNReal.ofReal (‖y‖ ^ (α / q'))) := by ring
        _ = (ENNReal.ofReal (lam ^ ((n : ℝ) / negConjugate q')) * ENNReal.ofReal (lam ^ n) *
                ENNReal.ofReal (lam ^ (α / q' - (n : ℝ))) * ENNReal.ofReal (lam ^ (α / q'))) *
              (ENNReal.ofReal (‖x - y‖ ^ (α / q' - (n : ℝ))) * ENNReal.ofReal (f (lam * ‖y‖)) *
                ENNReal.ofReal (‖y‖ ^ (α / q'))) := by rw [← hpow_lam]
        _ = ENNReal.ofReal (lam ^ ((n : ℝ) / negConjugate q')) *
              (ENNReal.ofReal (lam ^ n) *
                ((ENNReal.ofReal (lam ^ (α / q' - (n : ℝ))) *
                    ENNReal.ofReal (‖x - y‖ ^ (α / q' - (n : ℝ)))) *
                  ENNReal.ofReal (f (lam * ‖y‖)) *
                  (ENNReal.ofReal (lam ^ (α / q')) * ENNReal.ofReal (‖y‖ ^ (α / q'))))) := by
            ring
    rw [hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    have hcomp_smul := Measure.lintegral_comp_smul (μ := (volume : Measure E))
      (fun z : E ↦ ENNReal.ofReal (‖lam • x - z‖ ^ (α / q' - (n : ℝ))) *
        ENNReal.ofReal (f ‖z‖) * ENNReal.ofReal (‖z‖ ^ (α / q'))) hlam.ne'
    rw [finrank_euclideanSpace_fin, abs_inv, abs_of_pos (pow_pos hlam n)] at hcomp_smul
    calc (∫⁻ y : E, ENNReal.ofReal (lam ^ n) *
            (ENNReal.ofReal (‖lam • x - lam • y‖ ^ (α / q' - (n : ℝ))) *
              ENNReal.ofReal (f ‖lam • y‖) * ENNReal.ofReal (‖lam • y‖ ^ (α / q'))))
        = ENNReal.ofReal (lam ^ n) *
            ∫⁻ y : E, ENNReal.ofReal (‖lam • x - lam • y‖ ^ (α / q' - (n : ℝ))) *
              ENNReal.ofReal (f ‖lam • y‖) * ENNReal.ofReal (‖lam • y‖ ^ (α / q')) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (lam ^ n) * (ENNReal.ofReal ((lam ^ n)⁻¹) *
            ∫⁻ z : E, ENNReal.ofReal (‖lam • x - z‖ ^ (α / q' - (n : ℝ))) *
              ENNReal.ofReal (f ‖z‖) * ENNReal.ofReal (‖z‖ ^ (α / q'))) := by
          rw [hcomp_smul]
      _ = (ENNReal.ofReal (lam ^ n) * ENNReal.ofReal ((lam ^ n)⁻¹)) *
            ∫⁻ z : E, ENNReal.ofReal (‖lam • x - z‖ ^ (α / q' - (n : ℝ))) *
              ENNReal.ofReal (f ‖z‖) * ENNReal.ofReal (‖z‖ ^ (α / q')) := by ring
      _ = ∫⁻ z : E, ENNReal.ofReal (‖lam • x - z‖ ^ (α / q' - (n : ℝ))) *
            ENNReal.ofReal (f ‖z‖) * ENNReal.ofReal (‖z‖ ^ (α / q')) := by
          rw [← ENNReal.ofReal_mul (pow_nonneg hlam.le n),
            mul_inv_cancel₀ (pow_pos hlam n).ne', ENNReal.ofReal_one, one_mul]
  let q := negConjugate q'
  have hV_norm : signedLpNorm (realHerbstPotential n α q' H) q volume =
      signedLpNorm (realHerbstPotential n α q' (fun z : E ↦ f ‖z‖)) q volume := by
    rw [signedLpNorm_def, signedLpNorm_def]
    have hpt : (fun x : E ↦ realHerbstPotential n α q' H x ^ q) =
        fun x : E ↦ ENNReal.ofReal (lam ^ n) *
          realHerbstPotential n α q' (fun z : E ↦ f ‖z‖) (lam • x) ^ q := by
      ext x
      rw [hV_scale x, ennreal_mul_rpow
        (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hlam _)).ne' ENNReal.ofReal_ne_top q,
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hlam _),
        ← Real.rpow_mul hlam.le, div_mul_cancel₀ _ hq_neg.ne, Real.rpow_natCast]
    have hcomp := Measure.lintegral_comp_smul (μ := (volume : Measure E))
      (fun z : E ↦ realHerbstPotential n α q' (fun w : E ↦ f ‖w‖) z ^ q) hlam.ne'
    rw [finrank_euclideanSpace_fin, abs_inv, abs_of_pos (pow_pos hlam n)] at hcomp
    rw [hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hcomp,
      ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hlam.le n),
      mul_inv_cancel₀ (pow_pos hlam n).ne', ENNReal.ofReal_one, one_mul]
  exact ⟨hnorm_eq, hV_norm⟩

end Papers.arxiv_2607_05928

end
