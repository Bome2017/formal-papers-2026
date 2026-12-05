module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Majdoub, "An extension of a
   critical Hardy--Rellich inequality: explicit constants and the sharp weight range",
   arXiv:2606.15668, https://arxiv.org/abs/2606.15668. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2606_15668.PointwiseBounds
public import TauCeti.Analysis.Fourier.RieszTransform.Basic

import PaperLib.Analysis.HarmonicAnalysis.CalderonZygmundCorollaries.Weighted
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Euclidean Power Weights, Muckenhoupt Thresholds, and Weighted Calderón–Zygmund Bounds

This module formalizes under standard Lean axioms the Euclidean power-weight Muckenhoupt theory
and the weighted Calderón–Zygmund Hessian-by-Laplacian inequality on `ℝ^N \ {0}`:

* the Euclidean power weight `euclideanPowerWeight N a x = ‖x‖ₑ ^ a` on `EuclideanSpace ℝ (Fin N)`
  together with measurability and almost-everywhere positivity and finiteness for `N ≥ 1`;
* the sharp Muckenhoupt $A_1(\mathbb{R}^N)$ (`-N < a ≤ 0`), $A_p(\mathbb{R}^N)$
  (`-N < a < N(p - 1)` for `1 < p`), and $A_N(\mathbb{R}^N)$ (`-N < a < N(N - 1)` for `N ≥ 2`)
  power-weight characterizations, including endpoint divergence of the $A_p$ characteristic and
  interiority of the critical exponent `a = N` when `N ≥ 3`;
* the second-order Riesz transform factorization `∂_i ∂_j u = -R_i R_j Δ u` on complexified test
  functions, Coifman–Fefferman weighted $L^N(|x|^a\,\mathrm{d}x)$ boundedness of `R_i R_j`, and the
  resulting weighted Calderón–Zygmund estimate bounding `∫ |D²u|^N |x|^a` by `C ∫ |Δ u|^N |x|^a`
  on `𝓓(puncturedEuclidean N, ℝ)` throughout `-N < a < N(N - 1)`;
* strict positivity witnesses `exists_testFunction_pos_laplacian_integral` and
  `exists_testFunction_pos_hessian_integral` confirming non-vacuity of the weighted integrals for
  every `N ≥ 1` and `a ∈ ℝ`.

## Main declarations

* `Papers.arxiv_2606_15668.euclideanPowerWeight`, `euclideanPowerWeight_def`,
  `euclideanPowerWeight_apply`, `euclideanPowerWeight_zero`, `measurable_euclideanPowerWeight`,
  `ae_pos_lt_top_euclideanPowerWeight`
* `Papers.arxiv_2606_15668.isMuckenhouptOne_euclideanPowerWeight`,
  `isMuckenhouptOne_euclideanPowerWeight_iff`
* `Papers.arxiv_2606_15668.isMuckenhouptWeight_euclideanPowerWeight`,
  `not_isMuckenhouptWeight_euclideanPowerWeight_of_le_neg_dim`,
  `not_isMuckenhouptWeight_euclideanPowerWeight_of_ge`,
  `isMuckenhouptWeight_euclideanPowerWeight_iff`,
  `isMuckenhouptWeight_euclideanPowerWeight_dim_iff`,
  `isMuckenhouptWeight_euclideanPowerWeight_two_iff`,
  `isMuckenhouptWeight_euclideanPowerWeight_dim_self`
* `Papers.arxiv_2606_15668.rieszTransform_rieszTransform_weighted_Lp_bound`,
  `exists_weighted_calderon_zygmund_hessian`,
  `exists_weighted_calderon_zygmund_hessian_at_dim`,
  `exists_hessian_laplacian_weighted_equiv`,
  `weighted_calderon_zygmund_hessian_fin_one`
* `Papers.arxiv_2606_15668.exists_testFunction_pos_laplacian_integral`,
  `exists_testFunction_pos_hessian_integral`

## Source correspondence

* `Final12062026.tex`:
  * Section 3.6, lines 511–513 ($A_N(\mathbb{R}^N)$ power-weight characterization):
    `isMuckenhouptWeight_euclideanPowerWeight`,
    `not_isMuckenhouptWeight_euclideanPowerWeight_of_le_neg_dim`,
    `not_isMuckenhouptWeight_euclideanPowerWeight_of_ge`,
    `isMuckenhouptWeight_euclideanPowerWeight_iff`,
    `isMuckenhouptWeight_euclideanPowerWeight_dim_iff`,
    `isMuckenhouptWeight_euclideanPowerWeight_two_iff`.
  * Section 3.6, lines 513–521, Eq. `(3.7)`:
    `rieszTransform_rieszTransform_weighted_Lp_bound`,
    `exists_weighted_calderon_zygmund_hessian`,
    `exists_hessian_laplacian_weighted_equiv`.
  * Section 3.6, Remark 3.4 (lines 526–531):
    `isMuckenhouptWeight_euclideanPowerWeight_dim_self`,
    `exists_weighted_calderon_zygmund_hessian_at_dim`.

## Formalization Notes

None in the Muckenhoupt power-weight characterization or the weighted Calderón–Zygmund step.
-/

public section

noncomputable section

open Filter FourierTransform Function InnerProductSpace Laplacian LineDeriv MeasureTheory Metric Set
  TopologicalSpace
open scoped Distributions ENNReal FourierTransform Gradient LineDeriv NNReal
  RealInnerProductSpace SchwartzMap Topology

namespace Papers.arxiv_2606_15668

/-! ### 1. Euclidean power weights on `ℝ^N` -/

/-- The Euclidean power weight `w_a(x) = ‖x‖ₑ ^ a` on `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def euclideanPowerWeight (N : ℕ) (a : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ≥0∞ :=
  ‖x‖ₑ ^ a

/-- Definitional unfolding of `euclideanPowerWeight`. -/
theorem euclideanPowerWeight_def (N : ℕ) (a : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    euclideanPowerWeight N a x = ‖x‖ₑ ^ a := by
  rfl

/-- Evaluation formula for `euclideanPowerWeight`. -/
@[simp, grind =]
theorem euclideanPowerWeight_apply (N : ℕ) (a : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    euclideanPowerWeight N a x = ‖x‖ₑ ^ a := by
  rfl

/-- At exponent `0`, `euclideanPowerWeight N 0` is identically `1`. -/
@[simp]
theorem euclideanPowerWeight_zero (N : ℕ) :
    euclideanPowerWeight N 0 = fun _ ↦ (1 : ℝ≥0∞) := by
  ext x; simp

/-- Away from the origin, `euclideanPowerWeight N a x` agrees with `ENNReal.ofReal (‖x‖ ^ a)`. -/
theorem euclideanPowerWeight_eq_ofReal_rpow_of_ne_zero {N : ℕ} (a : ℝ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    euclideanPowerWeight N a x = ENNReal.ofReal (‖x‖ ^ a) := by
  rw [euclideanPowerWeight_apply, ← ofReal_norm,
    ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr hx)]

/-- Raising `euclideanPowerWeight N a x` to a real power multiplies the weight exponent. -/
theorem euclideanPowerWeight_rpow (N : ℕ) (a s : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    euclideanPowerWeight N a x ^ s = euclideanPowerWeight N (a * s) x := by
  rw [euclideanPowerWeight_apply, euclideanPowerWeight_apply, ← ENNReal.rpow_mul]

/-- Measurability of `euclideanPowerWeight N a` on `EuclideanSpace ℝ (Fin N)`. -/
@[fun_prop]
theorem measurable_euclideanPowerWeight (N : ℕ) (a : ℝ) :
    Measurable (euclideanPowerWeight N a) :=
  measurable_id.eNorm.pow_const a

private theorem nontrivial_euclideanSpace_of_one_le {N : ℕ} (hN : 1 ≤ N) :
    Nontrivial (EuclideanSpace ℝ (Fin N)) := by
  refine ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), 0, fun h ↦ ?_⟩⟩
  have hnorm := congrArg norm h
  simp at hnorm

private theorem ae_ne_zero_volume {N : ℕ} (hN : 1 ≤ N) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))), x ≠ 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace_of_one_le hN
  exact compl_mem_ae_iff.mpr (measure_singleton 0)

/-- For `N ≥ 1` and every `a : ℝ`, `euclideanPowerWeight N a` is positive and finite almost
everywhere with respect to Lebesgue `volume` on `EuclideanSpace ℝ (Fin N)`. -/
theorem ae_pos_lt_top_euclideanPowerWeight {N : ℕ} (hN : 1 ≤ N) (a : ℝ) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))),
      0 < euclideanPowerWeight N a x ∧ euclideanPowerWeight N a x < ∞ := by
  filter_upwards [ae_ne_zero_volume hN] with x hx
  have hx0 : 0 < ‖x‖ₑ := eNorm_pos.mpr hx
  exact ⟨ENNReal.rpow_pos hx0 eNorm_ne_top,
    (ENNReal.rpow_ne_top_of_ne_zero hx0.ne' eNorm_ne_top).lt_top⟩

/-! ### 2. Sharp Muckenhoupt $A_1(\mathbb{R}^N)$, $A_p(\mathbb{R}^N)$, and $A_N(\mathbb{R}^N)$
characterizations -/

private theorem volume_ball_euclidean {N : ℕ} (c : EuclideanSpace ℝ (Fin N)) {r : ℝ}
    (hr : 0 < r) :
    (volume : Measure (EuclideanSpace ℝ (Fin N))) (ball c r) =
      ENNReal.ofReal (r ^ N * (volume : Measure (EuclideanSpace ℝ (Fin N))).real
        (ball (0 : EuclideanSpace ℝ (Fin N)) 1)) := by
  have hreal : (volume : Measure (EuclideanSpace ℝ (Fin N))).real (ball c r) =
      r ^ N * (volume : Measure (EuclideanSpace ℝ (Fin N))).real
        (ball (0 : EuclideanSpace ℝ (Fin N)) 1) := by
    simpa [finrank_euclideanSpace] using
      (volume : Measure (EuclideanSpace ℝ (Fin N))).addHaar_real_ball_of_pos c hr
  rw [← hreal, measureReal_def, ENNReal.ofReal_toReal measure_ball_lt_top.ne]

private theorem unitBall_volumeReal_pos (N : ℕ) :
    0 < (volume : Measure (EuclideanSpace ℝ (Fin N))).real
      (ball (0 : EuclideanSpace ℝ (Fin N)) 1) :=
  ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne

private theorem setLIntegral_ball_zero_euclideanPowerWeight {N : ℕ} {a R : ℝ}
    (ha : -(N : ℝ) < a) (hR : 0 < R) :
    ∫⁻ y in ball (0 : EuclideanSpace ℝ (Fin N)) R, euclideanPowerWeight N a y ∂volume =
      ENNReal.ofReal ((N : ℝ) *
        (volume : Measure (EuclideanSpace ℝ (Fin N))).real
          (ball (0 : EuclideanSpace ℝ (Fin N)) 1) *
        (R ^ ((N : ℝ) + a) / ((N : ℝ) + a))) := by
  have h1 := TauCeti.setLIntegral_closedBall_enorm_sub_rpow
    (E := EuclideanSpace ℝ (Fin N)) (mu := volume) (s := a)
    (by simpa [finrank_euclideanSpace] using ha) hR.le 0
  have hcb :=
    ((volume : Measure (EuclideanSpace ℝ (Fin N))).addHaar_closedBall_ae_eq_ball_of_ne_zero
      0 R hR.ne').symm
  rw [Measure.restrict_congr_set hcb]
  simpa [euclideanPowerWeight_apply, finrank_euclideanSpace, zero_sub, eNorm_neg] using h1

private theorem setLIntegral_ball_zero_one_euclideanPowerWeight_eq_top {N : ℕ} {a : ℝ}
    (hN : 1 ≤ N) (ha : a ≤ -(N : ℝ)) :
    ∫⁻ y in ball (0 : EuclideanSpace ℝ (Fin N)) 1, euclideanPowerWeight N a y ∂volume = ∞ := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace_of_one_le hN
  by_contra hlt
  have hint : IntegrableOn (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ a) (ball 0 1) volume := by
    refine ⟨(by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ a)
      |>.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hae : (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖‖x‖ ^ a‖ₑ) =ᵐ[(volume :
        Measure (EuclideanSpace ℝ (Fin N))).restrict (ball 0 1)] euclideanPowerWeight N a := by
      filter_upwards [ae_restrict_of_ae (ae_ne_zero_volume hN)] with x hx
      rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg x) _),
        euclideanPowerWeight_eq_ofReal_rpow_of_ne_zero a hx]
    simpa only [lintegral_congr_ae hae] using lt_top_iff_ne_top.mpr hlt
  have hiff := (TauCeti.integrableOn_norm_rpow_ball_iff
    (E := EuclideanSpace ℝ (Fin N)) (mu := volume) (s := a) (R := 1) zero_lt_one).mp hint
  rw [finrank_euclideanSpace, Fintype.card_fin] at hiff
  linarith

private theorem setLAverage_ball_euclideanPowerWeight_le {N : ℕ} {a : ℝ} (hN : 1 ≤ N)
    (ha : -(N : ℝ) < a) (c : EuclideanSpace ℝ (Fin N)) {r : ℝ} (hr : 0 < r) :
    ⨍⁻ y in ball c r, euclideanPowerWeight N a y ∂volume ≤
      if ‖c‖ ≤ 2 * r then ENNReal.ofReal ((N : ℝ) * (3 : ℝ) ^ N / (a + (N : ℝ)) * (3 * r) ^ a)
      else ENNReal.ofReal (max ((‖c‖ / 2) ^ a) ((3 * ‖c‖ / 2) ^ a)) := by
  have hv₁ : 0 < (volume : Measure (EuclideanSpace ℝ (Fin N))).real
      (ball (0 : EuclideanSpace ℝ (Fin N)) 1) := unitBall_volumeReal_pos N
  have hvol := volume_ball_euclidean c hr
  split_ifs with hc
  · have hsub : ball c r ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) (3 * r) := fun y hy ↦ by
      rw [mem_ball_iff_norm] at hy; rw [mem_ball_zero_iff]
      have htri := norm_add_le (y - c) c; rw [sub_add_cancel] at htri; linarith
    have h3r : 0 < 3 * r := by positivity
    have haN : 0 < (N : ℝ) + a := by linarith
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
    rw [setLAverage_eq, hvol]
    refine (ENNReal.div_le_div_right (lintegral_mono_set hsub) _).trans_eq ?_
    rw [setLIntegral_ball_zero_euclideanPowerWeight ha h3r,
      ← ENNReal.ofReal_div_of_pos (by positivity)]
    congr 1
    rw [Real.rpow_add h3r, Real.rpow_natCast, mul_pow]
    field_simp [hv₁.ne', pow_ne_zero N hr.ne', (by linarith : a + (N : ℝ) ≠ 0), haN.ne']
    ring
  · push Not at hc
    have hc_pos : 0 < ‖c‖ := by linarith
    have hc2_pos : 0 < ‖c‖ / 2 := half_pos hc_pos
    have hpt : ∀ y ∈ ball c r, euclideanPowerWeight N a y ≤
        ENNReal.ofReal (max ((‖c‖ / 2) ^ a) ((3 * ‖c‖ / 2) ^ a)) := by
      intro y hy; rw [mem_ball_iff_norm] at hy
      have hy_lo : ‖c‖ / 2 < ‖y‖ := by
        have hrev := norm_sub_norm_le c y; rw [norm_sub_rev] at hrev; linarith
      have hy_hi : ‖y‖ < 3 * ‖c‖ / 2 := by
        have htri := norm_add_le c (y - c); rw [add_sub_cancel] at htri; linarith
      have hy_pos : 0 < ‖y‖ := hc2_pos.trans hy_lo
      rw [euclideanPowerWeight_eq_ofReal_rpow_of_ne_zero a (norm_pos_iff.mp hy_pos)]
      refine ENNReal.ofReal_le_ofReal ?_
      rcases le_or_gt 0 a with ha0 | ha0
      · exact (Real.rpow_le_rpow hy_pos.le hy_hi.le ha0).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos hc2_pos hy_lo.le ha0.le).trans (le_max_left _ _)
    rw [setLAverage_eq]
    refine (ENNReal.div_le_div_right (setLIntegral_mono' measurableSet_ball hpt) _).trans_eq ?_
    rw [setLIntegral_const, ENNReal.mul_div_cancel_right
      (hvol ▸ (ENNReal.ofReal_pos.mpr (by positivity)).ne') (hvol ▸ ENNReal.ofReal_ne_top)]

/-- Positive Muckenhoupt $A_1(\mathbb{R}^N)$ power-weight threshold (`N ≥ 1`, `-N < a ≤ 0`). -/
theorem isMuckenhouptOne_euclideanPowerWeight {N : ℕ} {a : ℝ} (hN : 1 ≤ N)
    (ha_lo : -(N : ℝ) < a) (ha_hi : a ≤ 0) :
    IsMuckenhouptOne (volume : Measure (EuclideanSpace ℝ (Fin N))) (euclideanPowerWeight N a) := by
  let M : ℝ := max ((N : ℝ) * (3 : ℝ) ^ N / (a + (N : ℝ))) ((3 : ℝ) ^ (-a))
  let C : ℝ≥0 := Real.toNNReal M
  have hM_nonneg : 0 ≤ M := le_max_of_le_right (Real.rpow_nonneg (by norm_num) _)
  rw [isMuckenhouptOne_iff]
  refine ⟨(measurable_euclideanPowerWeight N a).aemeasurable,
    ae_pos_lt_top_euclideanPowerWeight hN a, C, ?_⟩
  rw [isMuckenhouptOneWith_iff]
  filter_upwards [ae_ne_zero_volume hN] with x hx
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  refine TauCeti.uncenteredMaximalFunction_le fun c r hxc ↦ ?_
  have hr : 0 < r := pos_of_mem_ball hxc
  simp only [eNorm_eq_self]
  refine (setLAverage_ball_euclideanPowerWeight_le hN ha_lo c hr).trans ?_
  have hC_eq : (C : ℝ≥0∞) = ENNReal.ofReal M := rfl
  rw [hC_eq, euclideanPowerWeight_eq_ofReal_rpow_of_ne_zero a hx, ← ENNReal.ofReal_mul hM_nonneg]
  split_ifs with hc
  · refine ENNReal.ofReal_le_ofReal ?_
    rw [mem_ball_iff_norm] at hxc
    have htri := norm_add_le (x - c) c; rw [sub_add_cancel] at htri
    exact mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_nonpos hx_pos (by linarith) ha_hi)
      (Real.rpow_nonneg (by positivity) _) hM_nonneg
  · push Not at hc; refine ENNReal.ofReal_le_ofReal ?_
    rw [mem_ball_iff_norm] at hxc
    have htri := norm_add_le c (x - c); rw [add_sub_cancel] at htri
    have hc2_pos : 0 < ‖c‖ / 2 := by linarith
    rw [max_eq_left (Real.rpow_le_rpow_of_nonpos hc2_pos (by linarith) ha_hi)]
    have hbound : (‖c‖ / 2) ^ a ≤ (3 : ℝ) ^ (-a) * ‖x‖ ^ a := by
      have h1 : (‖x‖ / 3) ^ a = ‖x‖ ^ a * (3 : ℝ) ^ (-a) := by
        rw [div_eq_mul_inv, Real.mul_rpow hx_pos.le (by norm_num), Real.inv_rpow (by norm_num),
          ← Real.rpow_neg (by norm_num)]
      linarith [Real.rpow_le_rpow_of_nonpos (by positivity : 0 < ‖x‖ / 3)
        (by linarith : ‖x‖ / 3 ≤ ‖c‖ / 2) ha_hi]
    exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg hx_pos.le _))

private theorem euclideanPowerWeight_dual_eq (N : ℕ) (p a : ℝ) :
    (fun y : EuclideanSpace ℝ (Fin N) ↦ euclideanPowerWeight N a y ^ (-(1 / (p - 1)))) =
      euclideanPowerWeight N (-a / (p - 1)) := by
  ext y; rw [euclideanPowerWeight_rpow]; congr 1; ring

private theorem setLAverage_ball_zero_one_pos {N : ℕ} {a : ℝ} (hN : 1 ≤ N) (ha : -(N : ℝ) < a) :
    0 < ⨍⁻ y in ball (0 : EuclideanSpace ℝ (Fin N)) 1, euclideanPowerWeight N a y ∂volume := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have haN : 0 < (N : ℝ) + a := by linarith
  have hω : 0 < (volume : Measure (EuclideanSpace ℝ (Fin N))).real
      (ball (0 : EuclideanSpace ℝ (Fin N)) 1) := unitBall_volumeReal_pos N
  rw [setLAverage_eq, setLIntegral_ball_zero_euclideanPowerWeight ha zero_lt_one]
  exact ENNReal.div_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' measure_ball_lt_top.ne

private theorem setLAverage_ball_zero_one_eq_top {N : ℕ} {a : ℝ} (hN : 1 ≤ N)
    (ha : a ≤ -(N : ℝ)) :
    ⨍⁻ y in ball (0 : EuclideanSpace ℝ (Fin N)) 1, euclideanPowerWeight N a y ∂volume = ∞ := by
  rw [setLAverage_eq, setLIntegral_ball_zero_one_euclideanPowerWeight_eq_top hN ha,
    ENNReal.top_div_of_ne_top measure_ball_lt_top.ne]

/-- Positive Muckenhoupt $A_p(\mathbb{R}^N)$ power-weight threshold (`N ≥ 1`, `1 < p`,
`-N < a < N(p - 1)`). -/
theorem isMuckenhouptWeight_euclideanPowerWeight {N : ℕ} {p a : ℝ} (hN : 1 ≤ N) (hp : 1 < p)
    (ha_lo : -(N : ℝ) < a) (ha_hi : a < (N : ℝ) * (p - 1)) :
    IsMuckenhouptWeight (volume : Measure (EuclideanSpace ℝ (Fin N))) p
      (euclideanPowerWeight N a) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let b : ℝ := -a / (p - 1)
  have hb_lo : -(N : ℝ) < b := by dsimp [b]; rw [lt_div_iff₀ hp1]; linarith
  let K₁ : ℝ := ((N : ℝ) * (3 : ℝ) ^ N / (a + (N : ℝ))) *
    ((N : ℝ) * (3 : ℝ) ^ N / (b + (N : ℝ))) ^ (p - 1)
  let K₂ : ℝ := max ((2 : ℝ)⁻¹ ^ a) ((3 / 2 : ℝ) ^ a) *
    max ((2 : ℝ)⁻¹ ^ b) ((3 / 2 : ℝ) ^ b) ^ (p - 1)
  rw [isMuckenhouptWeight_iff]
  refine ⟨(measurable_euclideanPowerWeight N a).aemeasurable,
    ae_pos_lt_top_euclideanPowerWeight hN a, ?_⟩
  refine (muckenhouptConst_le_iff.mpr fun c r hr ↦ ?_).trans_lt
    (ENNReal.ofReal_lt_top : ENNReal.ofReal (max K₁ K₂) < ∞)
  rw [euclideanPowerWeight_dual_eq N p a]
  refine (mul_le_mul (setLAverage_ball_euclideanPowerWeight_le hN ha_lo c hr)
    (ENNReal.rpow_le_rpow (setLAverage_ball_euclideanPowerWeight_le hN hb_lo c hr) hp1.le)
    zero_le zero_le).trans ?_
  have hexp : a + b * (p - 1) = 0 := by dsimp [b]; field_simp [hp1.ne']; ring
  split_ifs with hc
  · have h3r : 0 < 3 * r := by positivity
    have haN : 0 < a + (N : ℝ) := by linarith
    have hbN : 0 < b + (N : ℝ) := by linarith
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp1.le, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcancel : (3 * r) ^ a * ((3 * r) ^ b) ^ (p - 1) = 1 := by
      rw [← Real.rpow_mul h3r.le, ← Real.rpow_add h3r, hexp, Real.rpow_zero]
    rw [Real.mul_rpow (x := (N : ℝ) * (3 : ℝ) ^ N / (b + (N : ℝ))) (y := (3 * r) ^ b)
        (by positivity) (by positivity),
      show ((N : ℝ) * (3 : ℝ) ^ N / (a + (N : ℝ)) * (3 * r) ^ a) *
          (((N : ℝ) * (3 : ℝ) ^ N / (b + (N : ℝ))) ^ (p - 1) * ((3 * r) ^ b) ^ (p - 1)) =
        K₁ * ((3 * r) ^ a * ((3 * r) ^ b) ^ (p - 1)) by dsimp [K₁]; ring,
      hcancel, mul_one]
    exact le_max_left _ _
  · push Not at hc
    have hc_pos : 0 < ‖c‖ := by linarith
    have hscale : ∀ α : ℝ, max ((‖c‖ / 2) ^ α) ((3 * ‖c‖ / 2) ^ α) =
        ‖c‖ ^ α * max ((2 : ℝ)⁻¹ ^ α) ((3 / 2 : ℝ) ^ α) := fun α ↦ by
      rw [div_eq_mul_inv, Real.mul_rpow hc_pos.le (by norm_num),
        show 3 * ‖c‖ / 2 = ‖c‖ * (3 / 2) by ring, Real.mul_rpow hc_pos.le (by norm_num),
        ← mul_max_of_nonneg _ _ (Real.rpow_nonneg hc_pos.le α)]
    rw [hscale a, hscale b]
    have hpos_m : ∀ α : ℝ, 0 ≤ max ((2 : ℝ)⁻¹ ^ α) ((3 / 2 : ℝ) ^ α) := fun α ↦
      le_max_of_le_left (Real.rpow_nonneg (by norm_num) α)
    rw [ENNReal.ofReal_rpow_of_nonneg
        (mul_nonneg (Real.rpow_nonneg hc_pos.le _) (hpos_m b)) hp1.le,
      ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hc_pos.le _) (hpos_m a))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcancel : ‖c‖ ^ a * (‖c‖ ^ b) ^ (p - 1) = 1 := by
      rw [← Real.rpow_mul hc_pos.le, ← Real.rpow_add hc_pos, hexp, Real.rpow_zero]
    rw [Real.mul_rpow (Real.rpow_nonneg hc_pos.le _) (hpos_m b),
      show (‖c‖ ^ a * max ((2 : ℝ)⁻¹ ^ a) ((3 / 2 : ℝ) ^ a)) *
          ((‖c‖ ^ b) ^ (p - 1) * max ((2 : ℝ)⁻¹ ^ b) ((3 / 2 : ℝ) ^ b) ^ (p - 1)) =
        K₂ * (‖c‖ ^ a * (‖c‖ ^ b) ^ (p - 1)) by dsimp [K₂]; ring,
      hcancel, mul_one]
    exact le_max_right _ _

/-- For `N ≥ 1`, `1 < p`, and `a ≤ -N`, the Muckenhoupt characteristic
`muckenhouptConst volume p (euclideanPowerWeight N a)` is infinite. -/
theorem muckenhouptConst_euclideanPowerWeight_eq_top_of_le_neg_dim {N : ℕ} {p a : ℝ}
    (hN : 1 ≤ N) (hp : 1 < p) (ha : a ≤ -(N : ℝ)) :
    muckenhouptConst (volume : Measure (EuclideanSpace ℝ (Fin N))) p
      (euclideanPowerWeight N a) = ∞ := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hb_gt : -(N : ℝ) < -a / (p - 1) := lt_trans (by linarith) (div_pos (by linarith) hp1)
  have hle := mul_rpow_setLAverage_le_muckenhouptConst
    (volume : Measure (EuclideanSpace ℝ (Fin N))) p (euclideanPowerWeight N a) 0 zero_lt_one
  rw [euclideanPowerWeight_dual_eq N p a, setLAverage_ball_zero_one_eq_top hN ha,
    ENNReal.top_mul (ENNReal.rpow_pos_of_nonneg
      (setLAverage_ball_zero_one_pos hN hb_gt) hp1.le).ne'] at hle
  exact top_le_iff.mp hle

/-- Lower-endpoint failure: for `N ≥ 1`, `1 < p`, and `a ≤ -N`, `euclideanPowerWeight N a` does not
belong to `IsMuckenhouptWeight volume p`. -/
theorem not_isMuckenhouptWeight_euclideanPowerWeight_of_le_neg_dim {N : ℕ} {p a : ℝ}
    (hN : 1 ≤ N) (hp : 1 < p) (ha : a ≤ -(N : ℝ)) :
    ¬ IsMuckenhouptWeight (volume : Measure (EuclideanSpace ℝ (Fin N))) p
      (euclideanPowerWeight N a) := by
  rw [isMuckenhouptWeight_iff, muckenhouptConst_euclideanPowerWeight_eq_top_of_le_neg_dim hN hp ha]
  simp

/-- For `N ≥ 1`, `1 < p`, and `N(p - 1) ≤ a`, the Muckenhoupt characteristic
`muckenhouptConst volume p (euclideanPowerWeight N a)` is infinite. -/
theorem muckenhouptConst_euclideanPowerWeight_eq_top_of_ge {N : ℕ} {p a : ℝ}
    (hN : 1 ≤ N) (hp : 1 < p) (ha : (N : ℝ) * (p - 1) ≤ a) :
    muckenhouptConst (volume : Measure (EuclideanSpace ℝ (Fin N))) p
      (euclideanPowerWeight N a) = ∞ := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have ha_gt : -(N : ℝ) < a := lt_trans (by linarith) (lt_of_lt_of_le (mul_pos hN_pos hp1) ha)
  have hb_le : -a / (p - 1) ≤ -(N : ℝ) := by rw [div_le_iff₀ hp1]; linarith
  have hle := mul_rpow_setLAverage_le_muckenhouptConst
    (volume : Measure (EuclideanSpace ℝ (Fin N))) p (euclideanPowerWeight N a) 0 zero_lt_one
  rw [euclideanPowerWeight_dual_eq N p a, setLAverage_ball_zero_one_eq_top hN hb_le,
    ENNReal.top_rpow_of_pos hp1,
    ENNReal.mul_top (setLAverage_ball_zero_one_pos hN ha_gt).ne'] at hle
  exact top_le_iff.mp hle

/-- Upper-endpoint failure: for `N ≥ 1`, `1 < p`, and `N(p - 1) ≤ a`, `euclideanPowerWeight N a`
does not belong to `IsMuckenhouptWeight volume p`. -/
theorem not_isMuckenhouptWeight_euclideanPowerWeight_of_ge {N : ℕ} {p a : ℝ}
    (hN : 1 ≤ N) (hp : 1 < p) (ha : (N : ℝ) * (p - 1) ≤ a) :
    ¬ IsMuckenhouptWeight (volume : Measure (EuclideanSpace ℝ (Fin N))) p
      (euclideanPowerWeight N a) := by
  rw [isMuckenhouptWeight_iff, muckenhouptConst_euclideanPowerWeight_eq_top_of_ge hN hp ha]
  simp

/-- For `N ≥ 1` and `a ≤ -N`, `euclideanPowerWeight N a` does not belong to `IsMuckenhouptOne`. -/
theorem not_isMuckenhouptOne_euclideanPowerWeight_of_le_neg_dim {N : ℕ} {a : ℝ}
    (hN : 1 ≤ N) (ha : a ≤ -(N : ℝ)) :
    ¬ IsMuckenhouptOne (volume : Measure (EuclideanSpace ℝ (Fin N)))
      (euclideanPowerWeight N a) := fun h1 ↦
  not_isMuckenhouptWeight_euclideanPowerWeight_of_le_neg_dim hN one_lt_two ha
    (h1.isMuckenhouptWeight one_lt_two)

/-- For `N ≥ 1` and `0 < a`, `euclideanPowerWeight N a` does not belong to `IsMuckenhouptOne`. -/
theorem not_isMuckenhouptOne_euclideanPowerWeight_of_pos {N : ℕ} {a : ℝ}
    (hN : 1 ≤ N) (ha : 0 < a) :
    ¬ IsMuckenhouptOne (volume : Measure (EuclideanSpace ℝ (Fin N)))
      (euclideanPowerWeight N a) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  let p : ℝ := 1 + a / (2 * (N : ℝ))
  have hp : 1 < p := by dsimp [p]; linarith [div_pos ha (by positivity : 0 < 2 * (N : ℝ))]
  have ha_ge : (N : ℝ) * (p - 1) ≤ a := by
    dsimp [p]; field_simp [hN_pos.ne']; linarith
  exact fun h1 ↦ not_isMuckenhouptWeight_euclideanPowerWeight_of_ge hN hp ha_ge
    (h1.isMuckenhouptWeight hp)

/-- Sharp Muckenhoupt $A_1(\mathbb{R}^N)$ power-weight characterization (`N ≥ 1`):
`|x|^a ∈ A_1(\mathbb{R}^N)` if and only if `-N < a ≤ 0`. -/
theorem isMuckenhouptOne_euclideanPowerWeight_iff {N : ℕ} {a : ℝ} (hN : 1 ≤ N) :
    IsMuckenhouptOne (volume : Measure (EuclideanSpace ℝ (Fin N))) (euclideanPowerWeight N a) ↔
      -(N : ℝ) < a ∧ a ≤ 0 :=
  ⟨fun h1 ↦ ⟨not_le.mp fun ha ↦ not_isMuckenhouptOne_euclideanPowerWeight_of_le_neg_dim hN ha h1,
    not_lt.mp fun ha ↦ not_isMuckenhouptOne_euclideanPowerWeight_of_pos hN ha h1⟩,
    fun ⟨ha_lo, ha_hi⟩ ↦ isMuckenhouptOne_euclideanPowerWeight hN ha_lo ha_hi⟩

/-- Sharp Muckenhoupt $A_p(\mathbb{R}^N)$ power-weight characterization (`N ≥ 1`, `1 < p`):
`|x|^a ∈ A_p(\mathbb{R}^N)` if and only if `-N < a < N(p - 1)`. -/
theorem isMuckenhouptWeight_euclideanPowerWeight_iff {N : ℕ} {p a : ℝ}
    (hN : 1 ≤ N) (hp : 1 < p) :
    IsMuckenhouptWeight (volume : Measure (EuclideanSpace ℝ (Fin N))) p
        (euclideanPowerWeight N a) ↔
      -(N : ℝ) < a ∧ a < (N : ℝ) * (p - 1) :=
  ⟨fun hw ↦
    ⟨not_le.mp fun ha ↦ not_isMuckenhouptWeight_euclideanPowerWeight_of_le_neg_dim hN hp ha hw,
      not_le.mp fun ha ↦ not_isMuckenhouptWeight_euclideanPowerWeight_of_ge hN hp ha hw⟩,
    fun ⟨ha_lo, ha_hi⟩ ↦ isMuckenhouptWeight_euclideanPowerWeight hN hp ha_lo ha_hi⟩

/-- Sharp Muckenhoupt $A_N(\mathbb{R}^N)$ power-weight characterization (`N ≥ 2`):
`|x|^a ∈ A_N(\mathbb{R}^N)` if and only if `-N < a < N(N - 1)`. -/
theorem isMuckenhouptWeight_euclideanPowerWeight_dim_iff {N : ℕ} {a : ℝ} (hN : 2 ≤ N) :
    IsMuckenhouptWeight (volume : Measure (EuclideanSpace ℝ (Fin N))) (N : ℝ)
        (euclideanPowerWeight N a) ↔
      -(N : ℝ) < a ∧ a < (N : ℝ) * ((N : ℝ) - 1) :=
  isMuckenhouptWeight_euclideanPowerWeight_iff (by omega)
    (by exact_mod_cast hN : (1 : ℝ) < (N : ℝ))

/-- Planar specialization (`N = 2`): `|x|^a ∈ A_2(\mathbb{R}^2)` if and only if `-2 < a < 2`
(in particular `a ≠ 2` is automatic throughout the planar $A_2$ range). -/
theorem isMuckenhouptWeight_euclideanPowerWeight_two_iff {a : ℝ} :
    IsMuckenhouptWeight (volume : Measure (EuclideanSpace ℝ (Fin 2))) 2
        (euclideanPowerWeight 2 a) ↔
      -2 < a ∧ a < 2 := by
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    isMuckenhouptWeight_euclideanPowerWeight_dim_iff le_rfl]
  norm_num

/-- For `N ≥ 3`, the critical exponent `a = N` lies strictly inside the Muckenhoupt $A_N$ interval
`(-N, N(N - 1))`, so `euclideanPowerWeight N N` belongs to $A_N(\mathbb{R}^N)$. -/
theorem isMuckenhouptWeight_euclideanPowerWeight_dim_self {N : ℕ} (hN : 3 ≤ N) :
    IsMuckenhouptWeight (volume : Measure (EuclideanSpace ℝ (Fin N))) (N : ℝ)
      (euclideanPowerWeight N (N : ℝ)) := by
  rw [isMuckenhouptWeight_euclideanPowerWeight_dim_iff (by omega)]
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  exact ⟨by linarith, by nlinarith⟩

/-! ### 3. Second-order Riesz transforms and the weighted Calderón–Zygmund Hessian inequality -/

private noncomputable def toComplexSchwartz {N : ℕ} (u : 𝓓(puncturedEuclidean N, ℝ)) :
    𝓢(EuclideanSpace ℝ (Fin N), ℂ) :=
  (u.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp u.contDiff)

private theorem toComplexSchwartz_apply {N : ℕ} (u : 𝓓(puncturedEuclidean N, ℝ))
    (x : EuclideanSpace ℝ (Fin N)) :
    toComplexSchwartz u x = (u x : ℂ) :=
  rfl

private theorem laplacian_toComplexSchwartz_apply {N : ℕ} (u : 𝓓(puncturedEuclidean N, ℝ))
    (x : EuclideanSpace ℝ (Fin N)) :
    Δ (toComplexSchwartz u) x = (Δ (u : EuclideanSpace ℝ (Fin N) → ℝ) x : ℂ) := by
  rw [SchwartzMap.laplacian_apply]
  have hfn : ((toComplexSchwartz u : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)) :
      EuclideanSpace ℝ (Fin N) → ℂ) =
      Complex.ofRealCLM ∘ (u : EuclideanSpace ℝ (Fin N) → ℝ) := rfl
  have hu2 : ContDiffAt ℝ 2 (u : EuclideanSpace ℝ (Fin N) → ℝ) x :=
    (u.contDiff.of_le (by simp)).contDiffAt
  rw [hfn, hu2.laplacian_CLM_comp_left (l := Complex.ofRealCLM)]
  rfl

private theorem lineDerivOp_toComplexSchwartz_apply {N : ℕ} (u : 𝓓(puncturedEuclidean N, ℝ))
    (v x : EuclideanSpace ℝ (Fin N)) :
    (∂_{v} (toComplexSchwartz u)) x =
      (⟪v, gradient (u : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ : ℂ) := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hfn : ((toComplexSchwartz u : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)) :
      EuclideanSpace ℝ (Fin N) → ℂ) =
      Complex.ofRealCLM ∘ (u : EuclideanSpace ℝ (Fin N) → ℝ) := rfl
  have hu1 : DifferentiableAt ℝ (u : EuclideanSpace ℝ (Fin N) → ℝ) x :=
    (u.contDiff.of_le (by simp) : ContDiff ℝ 1 (u : EuclideanSpace ℝ (Fin N) → ℝ))
      |>.differentiable one_ne_zero x
  have hfd : HasFDerivAt (Complex.ofRealCLM ∘ (u : EuclideanSpace ℝ (Fin N) → ℝ))
      (Complex.ofRealCLM.comp (fderiv ℝ (u : EuclideanSpace ℝ (Fin N) → ℝ) x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hu1.hasFDerivAt
  rw [hfn, hfd.fderiv, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
  congr 1
  rw [real_inner_comm, ← toDual_apply_apply, toDual_gradient]

private theorem lineDerivOp_lineDerivOp_toComplexSchwartz_apply {N : ℕ}
    (u : 𝓓(puncturedEuclidean N, ℝ)) (v w x : EuclideanSpace ℝ (Fin N)) :
    (∂_{v} (∂_{w} (toComplexSchwartz u))) x =
      (⟪w, fderiv ℝ (gradient (u : EuclideanSpace ℝ (Fin N) → ℝ)) x v⟫_ℝ : ℂ) := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  let L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (innerSL ℝ w)
  have hfn : ((∂_{w} (toComplexSchwartz u) : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)) :
      EuclideanSpace ℝ (Fin N) → ℂ) =
      L ∘ gradient (u : EuclideanSpace ℝ (Fin N) → ℝ) := by
    ext z
    exact lineDerivOp_toComplexSchwartz_apply u w z
  have hgrad_smooth : ContDiff ℝ (⊤ : ℕ∞)
      (gradient (u : EuclideanSpace ℝ (Fin N) → ℝ)) :=
    (toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.contDiff.comp
      (u.contDiff.fderiv_right (m := (⊤ : ℕ∞)) (by simp))
  have hgrad_diff : DifferentiableAt ℝ
      (gradient (u : EuclideanSpace ℝ (Fin N) → ℝ)) x :=
    (hgrad_smooth.of_le (by simp) : ContDiff ℝ 1 _).differentiable one_ne_zero x
  have hfd : HasFDerivAt (L ∘ gradient (u : EuclideanSpace ℝ (Fin N) → ℝ))
      (L.comp (fderiv ℝ (gradient (u : EuclideanSpace ℝ (Fin N) → ℝ)) x)) x :=
    L.hasFDerivAt.comp x hgrad_diff.hasFDerivAt
  rw [hfn, hfd.fderiv]
  rfl

private theorem hessianHSNorm_pow_le_mul_sum_abs_pow {N : ℕ} (hN : 1 ≤ N)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    hessianHSNorm u x ^ N ≤ (N : ℝ) ^ N *
      ∑ i : Fin N, ∑ j : Fin N,
        |⟪EuclideanSpace.single j (1 : ℝ),
          fderiv ℝ (gradient u) x (EuclideanSpace.single i (1 : ℝ))⟫_ℝ| ^ N := by
  let S : Finset (Fin N × Fin N) := Finset.univ
  let entry : Fin N × Fin N → ℝ := fun p ↦
    |⟪EuclideanSpace.single p.2 (1 : ℝ),
      fderiv ℝ (gradient u) x (EuclideanSpace.single p.1 (1 : ℝ))⟫_ℝ|
  have hS_ne : S.Nonempty := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
  obtain ⟨p₀, hp₀_mem, hp₀_max⟩ := Finset.exists_max_image S entry hS_ne
  have hsq_le : hessianHSNorm u x ^ 2 ≤ ((N : ℝ) * entry p₀) ^ 2 := by
    rw [sq_hessianHSNorm_eq_sum]
    have hprod : (∑ i : Fin N, ∑ j : Fin N,
        ⟪EuclideanSpace.single j (1 : ℝ),
          fderiv ℝ (gradient u) x (EuclideanSpace.single i (1 : ℝ))⟫_ℝ ^ 2) =
        ∑ p ∈ S, entry p ^ 2 := by
      dsimp only [S]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [entry, sq_abs]
    rw [hprod]
    calc ∑ p ∈ S, entry p ^ 2
        ≤ ∑ _p ∈ S, entry p₀ ^ 2 := Finset.sum_le_sum fun p hp ↦
          pow_le_pow_left₀ (abs_nonneg _) (hp₀_max p hp) 2
      _ = ((N : ℝ) * entry p₀) ^ 2 := by simp [S, nsmul_eq_mul]; ring
  have hnorm_le : hessianHSNorm u x ≤ (N : ℝ) * entry p₀ := by
    have hsqrt := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq (hessianHSNorm_nonneg u x),
      Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg N) (abs_nonneg _))] at hsqrt
  calc hessianHSNorm u x ^ N
      ≤ ((N : ℝ) * entry p₀) ^ N :=
        pow_le_pow_left₀ (hessianHSNorm_nonneg u x) hnorm_le N
    _ = (N : ℝ) ^ N * entry p₀ ^ N := mul_pow _ _ _
    _ ≤ (N : ℝ) ^ N * ∑ p ∈ S, entry p ^ N :=
        mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := fun p : Fin N × Fin N ↦ entry p ^ N)
            (fun p _ ↦ pow_nonneg (abs_nonneg _) N) hp₀_mem)
          (pow_nonneg (Nat.cast_nonneg N) N)
    _ = (N : ℝ) ^ N * ∑ i : Fin N, ∑ j : Fin N,
          |⟪EuclideanSpace.single j (1 : ℝ),
            fderiv ℝ (gradient u) x (EuclideanSpace.single i (1 : ℝ))⟫_ℝ| ^ N := by
        rw [Fintype.sum_prod_type]

/-- Weighted $L^p(w)$ boundedness (`1 < p < ∞`, `N ≥ 1`, `w ∈ A_p(\mathbb{R}^N)`) for any
second-order composition of Riesz transforms `R_v ∘ R_{v'}` on `L^2(\mathbb{R}^N, \mathbb{C})`. -/
theorem rieszTransform_rieszTransform_weighted_Lp_bound {N : ℕ} (hN : 1 ≤ N)
    (v v' : EuclideanSpace ℝ (Fin N)) {p : ℝ} (hp : 1 < p)
    {w : EuclideanSpace ℝ (Fin N) → ℝ≥0∞}
    (hw : IsMuckenhouptWeight (volume : Measure (EuclideanSpace ℝ (Fin N))) p w) :
    ∃ C : ℝ≥0, ∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin N))),
      (∫⁻ x, ‖TauCeti.rieszTransform ℂ v (TauCeti.rieszTransform ℂ v' f) x‖ₑ ^ p * w x) ^
          (1 / p) ≤
        (C : ℝ≥0∞) * (∫⁻ x, ‖f x‖ₑ ^ p * w x) ^ (1 / p) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace_of_one_le hN
  rw [isMuckenhouptWeight_iff] at hw
  let κ : ℝ≥0 := (muckenhouptConst (volume : Measure (EuclideanSpace ℝ (Fin N))) p w).toNNReal
  have hκ : muckenhouptConst (volume : Measure (EuclideanSpace ℝ (Fin N))) p w ≤ κ :=
    (ENNReal.coe_toNNReal hw.2.2.ne).ge
  have hw' : IsMuckenhouptWeight (volume : Measure (EuclideanSpace ℝ (Fin N))) p w := by
    rw [isMuckenhouptWeight_iff]; exact hw
  obtain ⟨N₁, _, hN₁⟩ := rieszTransform_weighted_Lp_bound (F := ℂ) v hp
  obtain ⟨N₂, _, hN₂⟩ := rieszTransform_weighted_Lp_bound (F := ℂ) v' hp
  refine ⟨N₁ κ * N₂ κ, fun f ↦ ?_⟩
  calc (∫⁻ x, ‖TauCeti.rieszTransform ℂ v (TauCeti.rieszTransform ℂ v' f) x‖ₑ ^ p * w x) ^
        (1 / p)
      ≤ (N₁ κ : ℝ≥0∞) *
          (∫⁻ x, ‖TauCeti.rieszTransform ℂ v' f x‖ₑ ^ p * w x) ^ (1 / p) :=
        hN₁ w κ hw' hκ (TauCeti.rieszTransform ℂ v' f)
    _ ≤ (N₁ κ : ℝ≥0∞) * ((N₂ κ : ℝ≥0∞) * (∫⁻ x, ‖f x‖ₑ ^ p * w x) ^ (1 / p)) :=
        mul_le_mul_right (hN₂ w κ hw' hκ f) _
    _ = ((N₁ κ * N₂ κ : ℝ≥0) : ℝ≥0∞) * (∫⁻ x, ‖f x‖ₑ ^ p * w x) ^ (1 / p) := by
        rw [ENNReal.coe_mul, mul_assoc]

/-- **Weighted Calderón–Zygmund Hessian-by-Laplacian Inequality**: for `N ≥ 2` and
`-N < a < N(N - 1)`, there exists a constant `C > 0` depending only on `N` and `a` such that
`∫ |D²u(x)|^N |x|^a dx ≤ C ∫ |Δ u(x)|^N |x|^a dx` for every test function
`u ∈ 𝓓(puncturedEuclidean N, ℝ)`. -/
theorem exists_weighted_calderon_zygmund_hessian {N : ℕ} {a : ℝ} (hN : 2 ≤ N)
    (ha_lo : -(N : ℝ) < a) (ha_hi : a < (N : ℝ) * ((N : ℝ) - 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : 𝓓(puncturedEuclidean N, ℝ),
      ∫ x : EuclideanSpace ℝ (Fin N), hessianHSNorm u x ^ N * ‖x‖ ^ a ≤
        C * ∫ x : EuclideanSpace ℝ (Fin N),
          |Δ (u : EuclideanSpace ℝ (Fin N) → ℝ) x| ^ N * ‖x‖ ^ a := by
  have hN1 : 1 ≤ N := by omega
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace_of_one_le hN1
  have hN_gt_one : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let w := euclideanPowerWeight N a
  have hw : IsMuckenhouptWeight (volume : Measure (EuclideanSpace ℝ (Fin N))) (N : ℝ) w :=
    isMuckenhouptWeight_euclideanPowerWeight hN1 hN_gt_one ha_lo ha_hi
  let e : Fin N → EuclideanSpace ℝ (Fin N) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have hpair : ∀ p : Fin N × Fin N, ∃ K : ℝ≥0,
      ∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin N))),
        (∫⁻ x, ‖TauCeti.rieszTransform ℂ (e p.1)
            (TauCeti.rieszTransform ℂ (e p.2) f) x‖ₑ ^ (N : ℝ) * w x) ^ (1 / (N : ℝ)) ≤
          (K : ℝ≥0∞) * (∫⁻ x, ‖f x‖ₑ ^ (N : ℝ) * w x) ^ (1 / (N : ℝ)) :=
    fun p ↦ rieszTransform_rieszTransform_weighted_Lp_bound hN1 (e p.1) (e p.2) hN_gt_one hw
  choose K hK using hpair
  let C₀ : ℝ := (N : ℝ) ^ N * ∑ i : Fin N, ∑ j : Fin N, ((K (i, j) : ℝ) ^ N)
  have hC₀_nonneg : 0 ≤ C₀ := mul_nonneg (pow_nonneg (Nat.cast_nonneg N) N)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ pow_nonneg (NNReal.coe_nonneg _) N)
  let C : ℝ := C₀ + 1
  refine ⟨C, by linarith, fun u ↦ ?_⟩
  let u_𝓢 := toComplexSchwartz u
  let gΔ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin N))) := (Δ u_𝓢).toLp 2 volume
  have h0_null : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))), x ≠ 0 :=
    compl_mem_ae_iff.mpr (measure_singleton (μ := (volume : Measure (EuclideanSpace ℝ (Fin N)))) 0)
  have hΔ_ae : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))),
      ‖gΔ x‖ₑ ^ N * w x =
        ENNReal.ofReal (|Δ (u : EuclideanSpace ℝ (Fin N) → ℝ) x| ^ N * ‖x‖ ^ a) := by
    filter_upwards [(Δ u_𝓢).coeFn_toLp 2 volume, h0_null] with x hx_lp hx0
    dsimp only [w]
    rw [hx_lp, laplacian_toComplexSchwartz_apply,
      euclideanPowerWeight_eq_ofReal_rpow_of_ne_zero a hx0,
      ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
      ← ENNReal.ofReal_pow (abs_nonneg _),
      ← ENNReal.ofReal_mul (pow_nonneg (abs_nonneg _) N)]
  have hij_bound : ∀ i j : Fin N,
      ∫⁻ x, ENNReal.ofReal
          (|⟪e j, fderiv ℝ (gradient (u : EuclideanSpace ℝ (Fin N) → ℝ)) x (e i)⟫_ℝ| ^ N *
            ‖x‖ ^ a) ≤
        ENNReal.ofReal ((K (i, j) : ℝ) ^ N) *
          ∫⁻ x, ENNReal.ofReal (|Δ (u : EuclideanSpace ℝ (Fin N) → ℝ) x| ^ N * ‖x‖ ^ a) := by
    intro i j
    have h_op := SchwartzMap.toLp_lineDerivOp_lineDerivOp_eq_neg_rieszTransform u_𝓢 (e i) (e j)
    have h_ae_ij : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))),
        ‖TauCeti.rieszTransform ℂ (e i) (TauCeti.rieszTransform ℂ (e j) gΔ) x‖ₑ ^ N * w x =
          ENNReal.ofReal
            (|⟪e j, fderiv ℝ (gradient (u : EuclideanSpace ℝ (Fin N) → ℝ)) x (e i)⟫_ℝ| ^ N *
              ‖x‖ ^ a) := by
      have h_coe := (∂_{e i} (∂_{e j} u_𝓢)).coeFn_toLp 2 volume
      rw [h_op] at h_coe
      have hneg_ae := Lp.coeFn_neg
        (TauCeti.rieszTransform ℂ (e i) (TauCeti.rieszTransform ℂ (e j) gΔ))
      filter_upwards [h_coe, hneg_ae, h0_null] with x hx_lhs hx_neg hx0
      have henorm : ‖TauCeti.rieszTransform ℂ (e i) (TauCeti.rieszTransform ℂ (e j) gΔ) x‖ₑ =
          ‖(∂_{e i} (∂_{e j} u_𝓢)) x‖ₑ := by
        rw [← eNorm_neg, ← Pi.neg_apply, ← hx_neg, hx_lhs]
      dsimp only [w]
      rw [henorm, lineDerivOp_lineDerivOp_toComplexSchwartz_apply,
        euclideanPowerWeight_eq_ofReal_rpow_of_ne_zero a hx0,
        ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
        ← ENNReal.ofReal_pow (abs_nonneg _),
        ← ENNReal.ofReal_mul (pow_nonneg (abs_nonneg _) N)]
    have hpow := ENNReal.rpow_le_rpow (hK (i, j) gΔ) hN_pos.le
    have hexp_cancel : (1 / (N : ℝ)) * (N : ℝ) = 1 := one_div_mul_cancel hN_pos.ne'
    rw [← ENNReal.rpow_mul, hexp_cancel, ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ hN_pos.le, ← ENNReal.rpow_mul, hexp_cancel,
      ENNReal.rpow_one] at hpow
    simp only [ENNReal.rpow_natCast] at hpow
    have hK_eq : ((K (i, j) : ℝ≥0∞) ^ N) = ENNReal.ofReal ((K (i, j) : ℝ) ^ N) := by
      rw [ENNReal.ofReal_pow (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
    rw [← lintegral_congr_ae h_ae_ij, ← lintegral_congr_ae hΔ_ae, ← hK_eq]
    exact hpow
  have hgrad_smooth : ContDiff ℝ (⊤ : ℕ∞) (gradient (u : EuclideanSpace ℝ (Fin N) → ℝ)) :=
    (toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.contDiff.comp
      (u.contDiff.fderiv_right (m := (⊤ : ℕ∞)) (by simp))
  have hfderiv_cont : Continuous (fderiv ℝ (gradient (u : EuclideanSpace ℝ (Fin N) → ℝ))) :=
    (hgrad_smooth.of_le (by simp) : ContDiff ℝ 1 _).continuous_fderiv one_ne_zero
  have hmeas_ij : ∀ i j : Fin N, Measurable (fun x : EuclideanSpace ℝ (Fin N) ↦
      ENNReal.ofReal
        (|⟪e j, fderiv ℝ (gradient (u : EuclideanSpace ℝ (Fin N) → ℝ)) x (e i)⟫_ℝ| ^ N *
          ‖x‖ ^ a)) := by
    intro i j
    have hcont_entry : Continuous (fun x : EuclideanSpace ℝ (Fin N) ↦
        |⟪e j, fderiv ℝ (gradient (u : EuclideanSpace ℝ (Fin N) → ℝ)) x (e i)⟫_ℝ| ^ N) := by
      fun_prop
    exact ENNReal.measurable_ofReal.comp
      (hcont_entry.measurable.mul (measurable_norm.pow_const a))
  have hpt_ae : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))),
      ENNReal.ofReal (hessianHSNorm u x ^ N * ‖x‖ ^ a) ≤
        ENNReal.ofReal ((N : ℝ) ^ N) *
          ∑ i : Fin N, ∑ j : Fin N,
            ENNReal.ofReal
              (|⟪e j, fderiv ℝ (gradient (u : EuclideanSpace ℝ (Fin N) → ℝ)) x (e i)⟫_ℝ| ^ N *
                ‖x‖ ^ a) := by
    filter_upwards with x
    have hwx_nonneg : 0 ≤ ‖x‖ ^ a := Real.rpow_nonneg (norm_nonneg x) a
    have hle_real : hessianHSNorm u x ^ N * ‖x‖ ^ a ≤
        (N : ℝ) ^ N * ∑ i : Fin N, ∑ j : Fin N,
          (|⟪e j, fderiv ℝ (gradient (u : EuclideanSpace ℝ (Fin N) → ℝ)) x (e i)⟫_ℝ| ^ N *
            ‖x‖ ^ a) := by
      have h1 := mul_le_mul_of_nonneg_right (hessianHSNorm_pow_le_mul_sum_abs_pow hN1 u x)
        hwx_nonneg
      refine h1.trans_eq ?_
      rw [mul_assoc, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_mul]
    refine (ENNReal.ofReal_le_ofReal hle_real).trans_eq ?_
    rw [ENNReal.ofReal_mul (pow_nonneg (Nat.cast_nonneg N) N),
      ENNReal.ofReal_sum_of_nonneg fun i _ ↦
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (pow_nonneg (abs_nonneg _) N) hwx_nonneg]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact ENNReal.ofReal_sum_of_nonneg fun j _ ↦
      mul_nonneg (pow_nonneg (abs_nonneg _) N) hwx_nonneg
  let I_lhs := ∫⁻ x : EuclideanSpace ℝ (Fin N),
    ENNReal.ofReal (hessianHSNorm u x ^ N * ‖x‖ ^ a)
  let I_rhs := ∫⁻ x : EuclideanSpace ℝ (Fin N),
    ENNReal.ofReal (|Δ (u : EuclideanSpace ℝ (Fin N) → ℝ) x| ^ N * ‖x‖ ^ a)
  have hlin_bound : I_lhs ≤ ENNReal.ofReal C * I_rhs := by
    calc I_lhs
        ≤ ∫⁻ x, ENNReal.ofReal ((N : ℝ) ^ N) *
            ∑ i : Fin N, ∑ j : Fin N,
              ENNReal.ofReal
                (|⟪e j, fderiv ℝ (gradient (u : EuclideanSpace ℝ (Fin N) → ℝ)) x (e i)⟫_ℝ| ^ N *
                  ‖x‖ ^ a) := lintegral_mono_ae hpt_ae
      _ = ENNReal.ofReal ((N : ℝ) ^ N) *
            ∑ i : Fin N, ∑ j : Fin N,
              ∫⁻ x, ENNReal.ofReal
                (|⟪e j, fderiv ℝ (gradient (u : EuclideanSpace ℝ (Fin N) → ℝ)) x (e i)⟫_ℝ| ^ N *
                  ‖x‖ ^ a) := by
          rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ ↦
            Finset.measurable_sum _ fun j _ ↦ hmeas_ij i j),
            lintegral_finsetSum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ hmeas_ij i j]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact lintegral_finsetSum _ fun j _ ↦ hmeas_ij i j
      _ ≤ ENNReal.ofReal ((N : ℝ) ^ N) *
            ∑ i : Fin N, ∑ j : Fin N, (ENNReal.ofReal ((K (i, j) : ℝ) ^ N) * I_rhs) :=
          mul_le_mul_right
            (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hij_bound i j) _
      _ = ENNReal.ofReal C₀ * I_rhs := by
          simp_rw [← Finset.sum_mul, ← mul_assoc]
          congr 1
          dsimp only [C₀]
          rw [ENNReal.ofReal_mul (pow_nonneg (Nat.cast_nonneg N) N),
            ENNReal.ofReal_sum_of_nonneg fun i _ ↦
              Finset.sum_nonneg fun j _ ↦ pow_nonneg (NNReal.coe_nonneg _) N]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact (ENNReal.ofReal_sum_of_nonneg fun j _ ↦ pow_nonneg (NNReal.coe_nonneg _) N).symm
      _ ≤ ENNReal.ofReal C * I_rhs :=
          mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)) I_rhs
  have hint_hess := integrable_hessianHSNorm_pow_mul_rpow hN1 a u
  have hint_lap := integrable_abs_laplacian_pow_mul_rpow hN1 a u
  have hnonneg_hess : ∀ x : EuclideanSpace ℝ (Fin N),
      0 ≤ hessianHSNorm u x ^ N * ‖x‖ ^ a := fun x ↦
    mul_nonneg (pow_nonneg (hessianHSNorm_nonneg u x) N) (Real.rpow_nonneg (norm_nonneg x) a)
  have hnonneg_lap : ∀ x : EuclideanSpace ℝ (Fin N),
      0 ≤ |Δ (u : EuclideanSpace ℝ (Fin N) → ℝ) x| ^ N * ‖x‖ ^ a := fun x ↦
    mul_nonneg (pow_nonneg (abs_nonneg _) N) (Real.rpow_nonneg (norm_nonneg x) a)
  have h_eq_lhs : I_lhs = ENNReal.ofReal
      (∫ x : EuclideanSpace ℝ (Fin N), hessianHSNorm u x ^ N * ‖x‖ ^ a) :=
    (ofReal_integral_eq_lintegral_ofReal hint_hess (ae_of_all _ hnonneg_hess)).symm
  have h_eq_rhs : I_rhs = ENNReal.ofReal
      (∫ x : EuclideanSpace ℝ (Fin N),
        |Δ (u : EuclideanSpace ℝ (Fin N) → ℝ) x| ^ N * ‖x‖ ^ a) :=
    (ofReal_integral_eq_lintegral_ofReal hint_lap (ae_of_all _ hnonneg_lap)).symm
  have hC_nonneg : 0 ≤ C := by linarith
  have hrhs_int_nonneg : 0 ≤ ∫ x : EuclideanSpace ℝ (Fin N),
      |Δ (u : EuclideanSpace ℝ (Fin N) → ℝ) x| ^ N * ‖x‖ ^ a :=
    integral_nonneg hnonneg_lap
  rw [h_eq_lhs, h_eq_rhs, ← ENNReal.ofReal_mul hC_nonneg] at hlin_bound
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_nonneg hrhs_int_nonneg)).mp hlin_bound

/-- For `N ≥ 3`, the weighted Calderón–Zygmund Hessian-by-Laplacian estimate remains valid at the
critical Hardy–Rellich exponent `a = N`, because `a = N` lies strictly inside `(-N, N(N - 1))`. -/
theorem exists_weighted_calderon_zygmund_hessian_at_dim {N : ℕ} (hN : 3 ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : 𝓓(puncturedEuclidean N, ℝ),
      ∫ x : EuclideanSpace ℝ (Fin N), hessianHSNorm u x ^ N * ‖x‖ ^ (N : ℝ) ≤
        C * ∫ x : EuclideanSpace ℝ (Fin N),
          |Δ (u : EuclideanSpace ℝ (Fin N) → ℝ) x| ^ N * ‖x‖ ^ (N : ℝ) := by
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  exact exists_weighted_calderon_zygmund_hessian (by omega) (by linarith) (by nlinarith)

/-- Integrated Cauchy–Schwarz upper bound comparing the weighted Laplacian integral against the
weighted Hilbert–Schmidt Hessian integral (`N ≥ 1`, `a ∈ ℝ`). -/
theorem integral_abs_laplacian_pow_mul_rpow_le {N : ℕ} (hN : 1 ≤ N) (a : ℝ)
    (u : 𝓓(puncturedEuclidean N, ℝ)) :
    ∫ x : EuclideanSpace ℝ (Fin N),
        |Δ (u : EuclideanSpace ℝ (Fin N) → ℝ) x| ^ N * ‖x‖ ^ a ≤
      (N : ℝ) ^ ((N : ℝ) / 2) *
        ∫ x : EuclideanSpace ℝ (Fin N), hessianHSNorm u x ^ N * ‖x‖ ^ a := by
  rw [← integral_const_mul]
  refine integral_mono (integrable_abs_laplacian_pow_mul_rpow hN a u)
    ((integrable_hessianHSNorm_pow_mul_rpow hN a u).const_mul _) fun x ↦ ?_
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
    (abs_laplacian_pow_le_hessianHSNorm_pow N u x) (Real.rpow_nonneg (norm_nonneg x) a)

/-- Two-sided weighted $L^N(|x|^a\,\mathrm{d}x)$ equivalence between `|D²u|` and `|Δ u|` on
`𝓓(puncturedEuclidean N, ℝ)` for `N ≥ 2` and `-N < a < N(N - 1)`. -/
theorem exists_hessian_laplacian_weighted_equiv {N : ℕ} {a : ℝ} (hN : 2 ≤ N)
    (ha_lo : -(N : ℝ) < a) (ha_hi : a < (N : ℝ) * ((N : ℝ) - 1)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ u : 𝓓(puncturedEuclidean N, ℝ),
      c * ∫ x : EuclideanSpace ℝ (Fin N),
          |Δ (u : EuclideanSpace ℝ (Fin N) → ℝ) x| ^ N * ‖x‖ ^ a ≤
        ∫ x : EuclideanSpace ℝ (Fin N), hessianHSNorm u x ^ N * ‖x‖ ^ a ∧
      ∫ x : EuclideanSpace ℝ (Fin N), hessianHSNorm u x ^ N * ‖x‖ ^ a ≤
        C * ∫ x : EuclideanSpace ℝ (Fin N),
          |Δ (u : EuclideanSpace ℝ (Fin N) → ℝ) x| ^ N * ‖x‖ ^ a := by
  have hN1 : 1 ≤ N := by omega
  have hK_pos : 0 < (N : ℝ) ^ ((N : ℝ) / 2) := Real.rpow_pos_of_pos (by exact_mod_cast hN1) _
  obtain ⟨C, hC_pos, hC⟩ := exists_weighted_calderon_zygmund_hessian hN ha_lo ha_hi
  exact ⟨((N : ℝ) ^ ((N : ℝ) / 2))⁻¹, C, inv_pos.mpr hK_pos, hC_pos, fun u ↦
    ⟨(inv_mul_le_iff₀ hK_pos).mpr (integral_abs_laplacian_pow_mul_rpow_le hN1 a u), hC u⟩⟩

/-- One-dimensional specialization (`N = 1`): for every `a : ℝ` and every
`u ∈ 𝓓(puncturedEuclidean 1, ℝ)`, the weighted Hessian and Laplacian integrals coincide. -/
theorem weighted_calderon_zygmund_hessian_fin_one (a : ℝ) (u : 𝓓(puncturedEuclidean 1, ℝ)) :
    ∫ x : EuclideanSpace ℝ (Fin 1), hessianHSNorm u x * ‖x‖ ^ a =
      ∫ x : EuclideanSpace ℝ (Fin 1),
        |Δ (u : EuclideanSpace ℝ (Fin 1) → ℝ) x| * ‖x‖ ^ a := by
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [abs_laplacian_fin_one_eq_hessianHSNorm]

/-! ### 4. Non-vacuity and strict positivity witnesses -/

private noncomputable def bumpTestFunction {N : ℕ} (hN : 1 ≤ N) :
    𝓓(puncturedEuclidean N, ℝ) :=
  let c : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, by omega⟩ (2 : ℝ)
  let b : ContDiffBump c := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  { toFun := b
    contDiff' := b.contDiff
    hasCompactSupport' := b.hasCompactSupport
    tsupport_subset' := fun x hx ↦ by
      rw [SetLike.mem_coe, mem_puncturedEuclidean_iff]
      rw [b.tsupport_eq, mem_closedBall_iff_norm] at hx
      rintro rfl
      have hc : ‖c‖ = 2 := by simp [c]
      rw [zero_sub, norm_neg, hc] at hx; linarith }

private theorem bumpTestFunction_ne_zero_at_center {N : ℕ} (hN : 1 ≤ N) :
    bumpTestFunction hN (EuclideanSpace.single ⟨0, by omega⟩ (2 : ℝ)) = 1 := by
  let c : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, by omega⟩ (2 : ℝ)
  let b : ContDiffBump c := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  exact b.one_of_mem_closedBall (mem_closedBall_self (by norm_num))

private theorem exists_laplacian_ne_zero_of_ne_zero {N : ℕ} (hN : 1 ≤ N)
    {u : 𝓓(puncturedEuclidean N, ℝ)} {x₁ : EuclideanSpace ℝ (Fin N)} (hu_ne : u x₁ ≠ 0) :
    ∃ x₀ : EuclideanSpace ℝ (Fin N), Δ (u : EuclideanSpace ℝ (Fin N) → ℝ) x₀ ≠ 0 := by
  by_contra h_all; push Not at h_all
  let u_𝓢 := toComplexSchwartz u
  have hΔ0 : Δ u_𝓢 = 0 := by
    ext x; rw [zero_apply, laplacian_toComplexSchwartz_apply, h_all x, Complex.ofReal_zero]
  have hF_ne_zero : ∀ ξ : EuclideanSpace ℝ (Fin N), ξ ≠ 0 → 𝓕 u_𝓢 ξ = 0 := fun ξ hξ ↦ by
    have h1 := SchwartzMap.fourier_laplacian_apply u_𝓢 ξ
    rw [hΔ0, FourierTransform.fourier_zero, zero_apply, Complex.real_smul] at h1
    have hcoeff : ((-(2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]
      exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (mul_ne_zero two_ne_zero Real.pi_ne_zero)))
        (pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ))
    exact (mul_eq_zero.mp h1.symm).resolve_left hcoeff
  have hF0 : (𝓕 u_𝓢 : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)) = 0 := by
    ext ξ; rcases eq_or_ne ξ 0 with rfl | hξ
    · let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
      have he₀ : e₀ ≠ 0 := fun h0 ↦ by have hn := congrArg norm h0; simp [e₀] at hn
      have htend : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹) • e₀) atTop (𝓝 0) := by
        have h0 := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add
          (tendsto_const_nhds (x := (1 : ℝ))))).smul_const e₀
        rwa [zero_smul] at h0
      have hseq0 :
          (fun n : ℕ ↦ (𝓕 u_𝓢 : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)) (((n + 1 : ℝ)⁻¹) • e₀)) =
            fun _ ↦ 0 := funext fun n ↦
        hF_ne_zero _ (smul_ne_zero (inv_pos.mpr (by positivity : (0 : ℝ) < n + 1)).ne' he₀)
      have hlim := ((𝓕 u_𝓢 : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)).continuous.tendsto 0).comp htend
      rw [Function.comp_def, hseq0] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
    · exact hF_ne_zero ξ hξ
  have hu0 : u_𝓢 = 0 :=
    (FourierTransform.fourierCLE ℂ 𝓢(EuclideanSpace ℝ (Fin N), ℂ)).injective (by simpa using hF0)
  have hx₁_zero : (u x₁ : ℂ) = 0 := by
    rw [← toComplexSchwartz_apply]; change u_𝓢 x₁ = 0; rw [hu0, zero_apply]
  exact hu_ne (Complex.ofReal_eq_zero.mp hx₁_zero)

private theorem zero_notMem_tsupport_testFunction {N : ℕ} (u : 𝓓(puncturedEuclidean N, ℝ)) :
    (0 : EuclideanSpace ℝ (Fin N)) ∉ tsupport (u : EuclideanSpace ℝ (Fin N) → ℝ) :=
  fun h0 ↦ (mem_puncturedEuclidean_iff.mp (u.tsupport_subset h0)) rfl

private theorem continuous_abs_laplacian_pow_mul_rpow {N : ℕ} (hN : 1 ≤ N) (a : ℝ)
    (u : 𝓓(puncturedEuclidean N, ℝ)) :
    Continuous (fun x : EuclideanSpace ℝ (Fin N) ↦
      |Δ (u : EuclideanSpace ℝ (Fin N) → ℝ) x| ^ N * ‖x‖ ^ a) := by
  have hN0 : N ≠ 0 := by omega
  have hΔ_cont : Continuous (Δ (u : EuclideanSpace ℝ (Fin N) → ℝ)) :=
    ((u.contDiff.of_le (by simp) : ContDiff ℝ 2 (u : EuclideanSpace ℝ (Fin N) → ℝ))
      |>.continuous_laplacian)
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx
  · refine continuousAt_const (y := (0 : ℝ)).congr ?_
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds
      (zero_notMem_tsupport_testFunction u)] with y hy
    have hyΔ : y ∉ tsupport (Δ (u : EuclideanSpace ℝ (Fin N) → ℝ)) := fun hmem ↦
      hy (TauCeti.tsupport_laplacian_subset _ hmem)
    simp [image_eq_zero_of_notMem_tsupport hyΔ, zero_pow hN0]
  · exact ((continuous_abs.comp hΔ_cont).pow N).continuousAt.mul
      (continuous_norm.continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.mpr hx)))

/-- Non-vacuity witness: for every `N ≥ 1` and `a : ℝ`, there exists a test function
`u ∈ 𝓓(puncturedEuclidean N, ℝ)` whose weighted Laplacian integral
`∫ |Δ u(x)|^N ‖x‖^a dx` is strictly positive. -/
theorem exists_testFunction_pos_laplacian_integral {N : ℕ} (hN : 1 ≤ N) (a : ℝ) :
    ∃ u : 𝓓(puncturedEuclidean N, ℝ),
      0 < ∫ x : EuclideanSpace ℝ (Fin N),
        |Δ (u : EuclideanSpace ℝ (Fin N) → ℝ) x| ^ N * ‖x‖ ^ a := by
  let u := bumpTestFunction hN
  refine ⟨u, ?_⟩
  have hu_center : u (EuclideanSpace.single ⟨0, by omega⟩ (2 : ℝ)) ≠ 0 := by
    rw [bumpTestFunction_ne_zero_at_center hN]; exact one_ne_zero
  obtain ⟨x₀, hx₀_Δ⟩ := exists_laplacian_ne_zero_of_ne_zero hN hu_center
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ hx₀_Δ <| image_eq_zero_of_notMem_tsupport fun hmem ↦
    zero_notMem_tsupport_testFunction u (TauCeti.tsupport_laplacian_subset _ (h0 ▸ hmem))
  let F : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
    |Δ (u : EuclideanSpace ℝ (Fin N) → ℝ) x| ^ N * ‖x‖ ^ a
  have hF_nonneg : 0 ≤ F := fun x ↦
    mul_nonneg (pow_nonneg (abs_nonneg _) N) (Real.rpow_nonneg (norm_nonneg x) a)
  have hFx₀_pos : 0 < F x₀ :=
    mul_pos (pow_pos (abs_pos.mpr hx₀_Δ) N) (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx₀_ne) a)
  rw [integral_pos_iff_support_of_nonneg hF_nonneg (integrable_abs_laplacian_pow_mul_rpow hN a u)]
  exact (continuous_abs_laplacian_pow_mul_rpow hN a u).isOpen_support.measure_pos volume
    ⟨x₀, hFx₀_pos.ne'⟩

/-- Non-vacuity witness for the Hilbert–Schmidt Hessian integral: for every `N ≥ 1` and `a : ℝ`,
there exists `u ∈ 𝓓(puncturedEuclidean N, ℝ)` with `0 < ∫ hessianHSNorm u x ^ N * ‖x‖ ^ a`. -/
theorem exists_testFunction_pos_hessian_integral {N : ℕ} (hN : 1 ≤ N) (a : ℝ) :
    ∃ u : 𝓓(puncturedEuclidean N, ℝ),
      0 < ∫ x : EuclideanSpace ℝ (Fin N), hessianHSNorm u x ^ N * ‖x‖ ^ a := by
  obtain ⟨u, hu_pos⟩ := exists_testFunction_pos_laplacian_integral hN a
  have hK_pos : 0 < (N : ℝ) ^ ((N : ℝ) / 2) := Real.rpow_pos_of_pos (by exact_mod_cast hN) _
  exact ⟨u, pos_of_mul_pos_right
    (hu_pos.trans_le (integral_abs_laplacian_pow_mul_rpow_le hN a u)) hK_pos.le⟩

end Papers.arxiv_2606_15668

end
