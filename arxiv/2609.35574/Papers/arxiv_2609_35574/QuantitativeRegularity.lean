module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Ford, "Quantitative Stability,
   Coercivity and Uniqueness of Optimal Transport Plans", arXiv:2609.35574,
   https://arxiv.org/abs/2609.35574. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_35574.FenchelGap

import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Divergence
import PaperLib.Analysis.Sobolev.OptimalPoincare.ConvexDomain
import PaperLib.MeasureTheory.OptimalTransport.BrenierMcCann
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Convex.Hessian
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Quantitative $L^q$ Subgradient Oscillation Regularity and Sharpness

This module formalizes Section 2.1 (`body.tex` lines 214--323) of `arXiv:2609.35574v1`: the
interior $L^\infty$-to-$L^1$ gradient oscillation estimate for globally convex functions
(Lemma 2.1), the quantitative $L^q(\tilde{\rho})$
subgradient oscillation theorem under $A(M, \theta)$ (Theorem 2.2,
together with `\eqref{eq: local integral regularity}` and bounded-support diameter forms), and the
sharpness example for the $\eta^\theta$ exponent (Remark 2.3), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_35574.setIntegral_halfBall_inner_eq`,
  `Papers.arxiv_2609_35574.norm_sub_mem_subdifferential_le_avg_integral_gradient`,
  `Papers.arxiv_2609_35574.subgradOsc_le_avg_integral_gradient`: eqs. (2.3)--(2.4) and Lemma 2.1.
- `Papers.arxiv_2609_35574.integral_subgradOsc_rpow_le_local`,
  `Papers.arxiv_2609_35574.integral_subgradOsc_rpow_le_ball`,
  `Papers.arxiv_2609_35574.setIntegral_subgradOsc_rpow_le_ball`,
  `Papers.arxiv_2609_35574.integral_subgradOsc_rpow_le_local_diam`,
  `Papers.arxiv_2609_35574.integral_subgradOsc_rpow_le_diam`: eq. (2.6) and Theorem 2.2.
- `Papers.arxiv_2609_35574.sharpRegPotential`, `Papers.arxiv_2609_35574.sharpRegMeasure`,
  `Papers.arxiv_2609_35574.convexOn_sharpRegPotential`,
  `Papers.arxiv_2609_35574.isSupportedProbOn_sharpRegMeasure`,
  `Papers.arxiv_2609_35574.isUpperAhlforsMeasure_sharpRegMeasure`,
  `Papers.arxiv_2609_35574.subgradOsc_sharpRegPotential`,
  `Papers.arxiv_2609_35574.integral_subgradOsc_sharpRegPotential`: Remark 2.3
  (`body.tex:311-323`).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology Gradient Convolution

namespace Papers.arxiv_2609_35574

/-! ### 1. Half-Ball Integral and Lemma 2.1 -/

private lemma convex_epigraph_coe {d : ℕ} {φ : Euc d → ℝ} (hφ : ConvexOn ℝ Set.univ φ) :
    Convex ℝ {p : Euc d × ℝ | (φ p.1 : EReal) ≤ p.2} := by
  rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
  rw [Set.mem_ofPred_eq] at hx₁ hx₂ ⊢
  exact EReal.coe_le_coe_iff.mpr ((hφ.2 (Set.mem_univ x₁) (Set.mem_univ x₂) ha hb hab).trans
    (add_le_add (mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp hx₁) ha)
      (mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp hx₂) hb)))

private lemma integrableOn_ball_of_continuous {E : Type*} [NormedAddCommGroup E] {d : ℕ}
    {g : Euc d → E} (hg : Continuous g) (x : Euc d) (r : ℝ) :
    IntegrableOn g (Metric.ball x r) volume :=
  hg.continuousOn.integrableOn_compact (isCompact_closedBall x r)
    |>.mono_set Metric.ball_subset_closedBall

private lemma volume_ball_orthogonal_eq {d : ℕ} {u : Euc d} (hu : ‖u‖ = 1) {r : ℝ} (hr : 0 < r) :
    (volume : Measure (ℝ ∙ u)ᗮ) (Metric.ball 0 r) =
      ENNReal.ofReal (r ^ (d - 1) * unitBallVol (d - 1)) := by
  have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu
  have hdim : Module.finrank ℝ (ℝ ∙ u)ᗮ = d - 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
    rw [finrank_span_singleton hu_ne, finrank_euclideanSpace_fin] at hsum; omega
  let iso : (ℝ ∙ u)ᗮ ≃ₗᵢ[ℝ] Euc (d - 1) :=
    (stdOrthonormalBasis ℝ (ℝ ∙ u)ᗮ).equiv (EuclideanSpace.basisFun (Fin (d - 1)) ℝ) (finCongr hdim)
  have hpre : iso ⁻¹' Metric.ball (0 : Euc (d - 1)) r = Metric.ball (0 : (ℝ ∙ u)ᗮ) r := by
    ext w; simp [Metric.mem_ball, dist_zero_right]
  rw [← hpre, iso.measurePreserving.measure_preimage measurableSet_ball.nullMeasurableSet,
    volume.addHaar_ball_of_pos (0 : Euc (d - 1)) hr, finrank_euclideanSpace_fin,
    ENNReal.ofReal_mul (pow_nonneg hr.le _), unitBallVol_def, measureReal_def,
    ENNReal.ofReal_toReal measure_ball_lt_top.ne]

private lemma intervalIntegral_mul_sq_sub_rpow (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∫ t in (0 : ℝ)..η, t * (η ^ 2 - t ^ 2) ^ ((k : ℝ) / 2) = η ^ (k + 2) / ((k : ℝ) + 2) := by
  let s : ℝ := (k : ℝ) / 2
  have hs_nn : 0 ≤ s := by positivity
  have hs1_pos : 0 < s + 1 := by positivity
  have h2s : 2 * (s + 1) = (k : ℝ) + 2 := by dsimp [s]; ring
  let F : ℝ → ℝ := fun t ↦ -((η ^ 2 - t ^ 2) ^ (s + 1)) / ((k : ℝ) + 2)
  have hF_cont : ContinuousOn F (Set.Icc 0 η) :=
    (((continuous_const.sub (continuous_pow 2)).continuousOn.rpow_const
      fun _ _ ↦ Or.inr hs1_pos.le).neg.div_const _)
  have hF_deriv : ∀ t ∈ Set.Ioo 0 η, HasDerivAt F (t * (η ^ 2 - t ^ 2) ^ s) t := fun t ht ↦ by
    have hsub_pos : 0 < η ^ 2 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hd_in : HasDerivAt (fun x : ℝ ↦ η ^ 2 - x ^ 2) (-(2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_sub (η ^ 2)
    have hd_rpow : HasDerivAt (fun u : ℝ ↦ u ^ (s + 1))
        ((s + 1) * (η ^ 2 - t ^ 2) ^ s) (η ^ 2 - t ^ 2) := by
      simpa [add_sub_cancel_right] using
        Real.hasDerivAt_rpow_const (x := η ^ 2 - t ^ 2) (p := s + 1) (Or.inl hsub_pos.ne')
    refine ((hd_rpow.comp t hd_in).neg.div_const ((k : ℝ) + 2)).congr_deriv ?_
    rw [← h2s]; field_simp [hs1_pos.ne']
  have hint : IntervalIntegrable (fun t : ℝ ↦ t * (η ^ 2 - t ^ 2) ^ s) volume 0 η := by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hη.le]
    exact continuousOn_id.mul ((continuous_const.sub (continuous_pow 2)).continuousOn.rpow_const
      fun _ _ ↦ Or.inr hs_nn)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hη.le hF_cont hF_deriv hint]
  have hpow : (η ^ 2) ^ (s + 1) = η ^ (k + 2) := by
    rw [← Real.rpow_natCast η 2, ← Real.rpow_mul hη.le,
      show ((2 : ℕ) : ℝ) * (s + 1) = ((k + 2 : ℕ) : ℝ) by push_cast; exact h2s, Real.rpow_natCast]
  simp [F, Real.zero_rpow hs1_pos.ne', hpow]; ring

/-- Exact Lebesgue integral of $\langle z' - z, y\rangle$ over the half-ball
$\{z' \in B_\eta(z) \mid \langle z' - z, y\rangle \ge 0\}$ (`body.tex` eq. (2.3)). -/
theorem setIntegral_halfBall_inner_eq {d : ℕ} (hd : 1 ≤ d)
    (z y : EuclideanSpace ℝ (Fin d)) {η : ℝ} (hη : 0 < η) :
    ∫ z' in {z' ∈ Metric.ball z η | 0 ≤ ⟪z' - z, y⟫}, ⟪z' - z, y⟫ =
      (unitBallVol (d - 1) / ((d : ℝ) + 1)) * η ^ (d + 1) * ‖y‖ := by
  by_cases hy : y = 0; · simp [hy]
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  let u : Euc d := ‖y‖⁻¹ • y
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hy_pos.ne']
  have hy_eq : y = ‖y‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hy_pos.ne']
  let A : Set (Euc d) := {z' ∈ Metric.ball z η | 0 ≤ ⟪z' - z, y⟫}
  have hcont_Az : Continuous (fun z' : Euc d ↦ ⟪z' - z, y⟫) := by fun_prop
  have hA_meas : MeasurableSet A :=
    measurableSet_ball.inter (isClosed_le continuous_const hcont_Az).measurableSet
  rw [integral_eq_lintegral_of_nonneg_ae ((ae_restrict_mem hA_meas).mono fun _ hz' ↦ hz'.2)
      hcont_Az.measurable.aestronglyMeasurable, ← lintegral_indicator hA_meas]
  let A₀ : Set (Euc d) := {w ∈ Metric.ball 0 η | 0 ≤ ⟪w, y⟫}
  have hcont_A0 : Continuous (fun w : Euc d ↦ ⟪w, y⟫) := by fun_prop
  let g : Euc d → ℝ≥0∞ := A₀.indicator fun w ↦ ENNReal.ofReal ⟪w, y⟫
  have hg_meas : Measurable g := (ENNReal.measurable_ofReal.comp hcont_A0.measurable).indicator
    (measurableSet_ball.inter (isClosed_le continuous_const hcont_A0).measurableSet)
  have hshift : (fun z' ↦ A.indicator (fun z' ↦ ENNReal.ofReal ⟪z' - z, y⟫) z') =
      fun z' ↦ g (z' - z) := by
    ext z'; by_cases hz' : z' ∈ A <;>
      simp [g, hz', show (z' - z ∈ A₀) ↔ z' ∈ A by simp [A, A₀, Metric.mem_ball, dist_eq_norm]]
  have hg_prod : Measurable
      (Function.uncurry fun (w' : (ℝ ∙ u)ᗮ) (t : ℝ) ↦ g ((w' : Euc d) + t • u)) :=
    hg_meas.comp (by fun_prop)
  rw [hshift, lintegral_sub_right_eq_self g z,
    TauCeti.lintegral_eq_lintegral_lintegral_line u hu hg_meas.aemeasurable,
    lintegral_lintegral_swap hg_prod.aemeasurable]
  have hslice : ∀ t : ℝ, (∫⁻ w' : (ℝ ∙ u)ᗮ, g ((w' : Euc d) + t • u)) =
      (Set.Ico 0 η).indicator (fun t ↦ ENNReal.ofReal (‖y‖ * unitBallVol (d - 1) *
        (t * (η ^ 2 - t ^ 2) ^ (((d - 1 : ℕ) : ℝ) / 2)))) t := fun t ↦ by
    by_cases ht : t ∈ Set.Ico 0 η
    · rw [Set.indicator_of_mem ht]; rcases ht with ⟨ht0, htη⟩
      have hrad_pos : 0 < η ^ 2 - t ^ 2 := by nlinarith
      let r : ℝ := √(η ^ 2 - t ^ 2)
      have hfn : (fun w' : (ℝ ∙ u)ᗮ ↦ g ((w' : Euc d) + t • u)) =
          (Metric.ball (0 : (ℝ ∙ u)ᗮ) r).indicator fun _ ↦ ENNReal.ofReal (‖y‖ * t) := by
        ext w'
        have hin : ⟪(w' : Euc d) + t • u, y⟫ = ‖y‖ * t := by
          conv_lhs => rw [hy_eq]
          rw [real_inner_smul_right, real_inner_comm, TauCeti.inner_add_smul u hu w' t]
        have hmem_iff : (w' : Euc d) + t • u ∈ A₀ ↔ w' ∈ Metric.ball (0 : (ℝ ∙ u)ᗮ) r := by
          simp only [A₀, Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right]; rw [hin]
          refine ⟨fun ⟨hn, _⟩ ↦ ?_, fun hw' ↦ ?_⟩
          · have hsq := pow_lt_pow_left₀ hn (norm_nonneg _) two_ne_zero
            rw [TauCeti.norm_add_smul_sq u hu w' t] at hsq
            exact (Real.lt_sqrt (norm_nonneg w')).mpr (by linarith)
          · have hw_sq := (Real.lt_sqrt (norm_nonneg w')).mp hw'
            exact ⟨lt_of_pow_lt_pow_left₀ 2 hη.le
              (by rw [TauCeti.norm_add_smul_sq u hu w' t]; linarith), mul_nonneg hy_pos.le ht0⟩
        by_cases hw' : w' ∈ Metric.ball (0 : (ℝ ∙ u)ᗮ) r <;> simp [g, hw', hmem_iff, hin]
      rw [hfn, lintegral_indicator measurableSet_ball, setLIntegral_const,
        volume_ball_orthogonal_eq hu (Real.sqrt_pos.mpr hrad_pos),
        ← ENNReal.ofReal_mul (mul_nonneg hy_pos.le ht0)]
      congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ (d - 1), ← Real.rpow_mul hrad_pos.le]
      ring_nf
    · rw [Set.indicator_of_notMem ht]
      have hzero : ∀ w' : (ℝ ∙ u)ᗮ, g ((w' : Euc d) + t • u) = 0 := fun w' ↦ by
        refine Set.indicator_of_notMem (s := A₀) (fun h ↦ ht ?_) _
        rcases h with ⟨hn, hinner⟩
        rw [Metric.mem_ball, dist_zero_right] at hn
        rw [hy_eq, real_inner_smul_right, real_inner_comm,
          TauCeti.inner_add_smul u hu w' t] at hinner
        have hsq := pow_lt_pow_left₀ hn (norm_nonneg _) two_ne_zero
        rw [TauCeti.norm_add_smul_sq u hu w' t] at hsq
        exact ⟨nonneg_of_mul_nonneg_right hinner hy_pos,
          lt_of_pow_lt_pow_left₀ 2 hη.le (by nlinarith [sq_nonneg ‖w'‖])⟩
      simp [hzero]
  simp_rw [hslice]; rw [lintegral_indicator measurableSet_Ico]
  let h1d : ℝ → ℝ := fun t ↦
    ‖y‖ * unitBallVol (d - 1) * (t * (η ^ 2 - t ^ 2) ^ (((d - 1 : ℕ) : ℝ) / 2))
  have hh1d_int : IntegrableOn h1d (Set.Ico 0 η) volume :=
    (continuousOn_const.mul (continuousOn_id.mul
      ((continuous_const.sub (continuous_pow 2)).continuousOn.rpow_const
        fun _ _ ↦ Or.inr (by positivity)))).integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have hh1d_nn : 0 ≤ᵐ[volume.restrict (Set.Ico 0 η)] h1d :=
    (ae_restrict_mem measurableSet_Ico).mono fun t ht ↦
      mul_nonneg (mul_nonneg hy_pos.le (unitBallVol_nonneg _))
        (mul_nonneg ht.1 (Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _))
  rw [← ofReal_integral_eq_lintegral_ofReal hh1d_int hh1d_nn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hh1d_nn),
    ← MeasureTheory.integral_Icc_eq_integral_Ico,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hη.le]
  dsimp [h1d]; rw [intervalIntegral.integral_const_mul, intervalIntegral_mul_sq_sub_rpow (d - 1) hη]
  rw [show d - 1 + 2 = d + 1 by omega, show ((d - 1 : ℕ) : ℝ) + 2 = (d : ℝ) + 1 from
    by exact_mod_cast congrArg (· + 1) (show (d - 1 : ℕ) + 1 = d by omega)]; ring

private lemma norm_le_of_ae_halfBall_le {d : ℕ} (hd : 1 ≤ d) {x z v : Euc d} {η δ : ℝ}
    (hη : 0 < η) (hδ : 0 ≤ δ) (hz : z ∈ Metric.closedBall x η) {g : Euc d → ℝ}
    (hg_nn : ∀ u, 0 ≤ g u) (hg_int : IntegrableOn g (Metric.ball x (2 * η)) volume)
    (hpt : ∀ᵐ z' ∂volume, z' ∈ Metric.ball z η → ⟪z' - z, v⟫ ≤ δ + η * g z') :
    ‖v‖ ≤
      (((d : ℝ) + 1) / (unitBallVol (d - 1) * η ^ (d + 1))) *
        (volume : Measure (Euc d)).real (Metric.ball 0 η) * δ +
      (((d : ℝ) + 1) / (unitBallVol (d - 1) * η ^ d)) * ∫ z' in Metric.ball x (2 * η), g z' := by
  let A : Set (Euc d) := {z' ∈ Metric.ball z η | 0 ≤ ⟪z' - z, v⟫}
  have hcont_A : Continuous (fun z' : Euc d ↦ ⟪z' - z, v⟫) := by fun_prop
  have hA_meas : MeasurableSet A :=
    measurableSet_ball.inter (isClosed_le continuous_const hcont_A).measurableSet
  have hA_sub : A ⊆ Metric.ball x (2 * η) := fun z' hz' ↦ Metric.mem_ball.mpr
    (by linarith [dist_triangle z' z x, show dist z' z < η from hz'.1, show dist z x ≤ η from hz])
  have hint_lhs : IntegrableOn (fun z' ↦ ⟪z' - z, v⟫) A volume :=
    (integrableOn_ball_of_continuous hcont_A z η).mono_set (Set.sep_subset _ _)
  have hint_const : IntegrableOn (fun _ : Euc d ↦ δ) A volume :=
    integrableOn_const (lt_of_le_of_lt (measure_mono (Set.sep_subset _ _)) measure_ball_lt_top).ne
  have hA_int : ∫ z' in A, ⟪z' - z, v⟫ ≤
      (volume : Measure (Euc d)).real (Metric.ball 0 η) * δ +
        η * ∫ z' in Metric.ball x (2 * η), g z' := by
    calc ∫ z' in A, ⟪z' - z, v⟫
        ≤ (volume : Measure (Euc d)).real A * δ + η * ∫ z' in A, g z' := by
          refine (setIntegral_mono_ae_restrict hint_lhs
            (hint_const.add ((hg_int.mono_set hA_sub).const_mul η)) ?_).trans_eq ?_
          · filter_upwards [ae_restrict_of_ae hpt, ae_restrict_mem hA_meas] with z' hz'_pt hz'_A
            exact hz'_pt hz'_A.1
          · dsimp only [Pi.add_apply]
            rw [integral_add hint_const ((hg_int.mono_set hA_sub).const_mul η),
              setIntegral_const, smul_eq_mul, integral_const_mul]
      _ ≤ (volume : Measure (Euc d)).real (Metric.ball 0 η) * δ +
            η * ∫ z' in Metric.ball x (2 * η), g z' :=
          add_le_add (mul_le_mul_of_nonneg_right
            ((measureReal_mono (Set.sep_subset _ _) measure_ball_lt_top.ne).trans_eq
              (by simp [measureReal_def, Measure.addHaar_ball_center])) hδ)
            (mul_le_mul_of_nonneg_left
              (setIntegral_mono_set hg_int (.of_forall hg_nn) (Eventually.of_forall hA_sub)) hη.le)
  rw [setIntegral_halfBall_inner_eq hd z v hη] at hA_int
  have hβ_pos := unitBallVol_pos (d - 1); have hd_pos : 0 < (d : ℝ) + 1 := by positivity
  refine le_of_mul_le_mul_left (hA_int.trans_eq ?_)
    (show 0 < (unitBallVol (d - 1) / ((d : ℝ) + 1)) * η ^ (d + 1) by positivity)
  rw [mul_add]; congr 1
  · field_simp [hβ_pos.ne', hd_pos.ne', (pow_pos hη (d + 1)).ne']
  · rw [pow_succ]; field_simp [hβ_pos.ne', hd_pos.ne', (pow_pos hη d).ne', hη.ne']

private lemma convexOn_sub_inner {d : ℕ} {φ : Euc d → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) (c : Euc d) : ConvexOn ℝ Set.univ (fun z ↦ φ z - ⟪z, c⟫) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h := hφ.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [smul_eq_mul, inner_add_left, real_inner_smul_left] at h ⊢; linarith

private lemma integrableOn_norm_gradient_ball {d : ℕ} (hd : 1 ≤ d) {φ : Euc d → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) (x : Euc d) (r : ℝ) :
    IntegrableOn (fun z ↦ ‖∇ φ z‖) (Metric.ball x r) volume := by
  have hvan : VanishesOnLipschitzGraphs (volume : Measure (Euc d)) :=
    VanishesOnLipschitzGraphs.of_isAddHaarMeasure volume (by simpa using hd)
  obtain ⟨B, hB⟩ := (TauCeti.isCompact_subgradientImage (convex_epigraph_coe hφ)
    (fun _ ↦ EReal.coe_ne_bot _) (isCompact_closedBall x r) (by simp)).isBounded.exists_pos_norm_le
  refine Measure.integrableOn_of_bounded measure_ball_lt_top.ne
    (TauCeti.measurable_gradient φ).norm.aestronglyMeasurable (M := B) ?_
  filter_upwards [ae_restrict_of_ae (hvan.ae_differentiableAt_of_convexOn_univ hφ),
    ae_restrict_mem measurableSet_ball] with z hz hball
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact hB.2 _ ((TauCeti.mem_subgradientImage_iff (innerₗ (Euc d))).mpr
    ⟨z, Metric.ball_subset_closedBall hball, hz.2 ▸ Set.mem_singleton _⟩)

/-- **Interior $L^\infty$-to-$L^1$ subgradient control.** For convex $\phi : \mathbb{R}^d \to
\mathbb{R}$ ($d \ge 1$), $\eta > 0$, $z \in \overline{B}_\eta(x)$, and $y \in \partial\phi(z)$,
$\|y - c\| \le \frac{d + 1}{\beta_{d - 1} \eta^d}
\int_{B_{2\eta}(x)} \|\nabla\phi(z') - c\|\,dz'$. -/
theorem norm_sub_mem_subdifferential_le_avg_integral_gradient {d : ℕ} (hd : 1 ≤ d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    {x : EuclideanSpace ℝ (Fin d)} (c : EuclideanSpace ℝ (Fin d))
    {z y : EuclideanSpace ℝ (Fin d)} {η : ℝ} (hη : 0 < η) (hz : z ∈ Metric.closedBall x η)
    (hy : y ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun u ↦ (φ u : EReal)) z) :
    ‖y - c‖ ≤ (((d : ℝ) + 1) / (unitBallVol (d - 1) * η ^ d)) *
      ∫ z' in Metric.ball x (2 * η), ‖∇ φ z' - c‖ := by
  let g_lin : Euc d → ℝ := fun u ↦ ⟪u, c⟫; let ψ : Euc d → ℝ := φ - g_lin
  have hψ : ConvexOn ℝ Set.univ ψ := convexOn_sub_inner hφ c
  have hvan : VanishesOnLipschitzGraphs (volume : Measure (Euc d)) :=
    VanishesOnLipschitzGraphs.of_isAddHaarMeasure volume (by simpa using hd)
  have hint_eq : ∫ z' in Metric.ball x (2 * η), ‖∇ ψ z'‖ =
      ∫ z' in Metric.ball x (2 * η), ‖∇ φ z' - c‖ := by
    refine setIntegral_congr_ae measurableSet_ball ?_
    filter_upwards [hvan.ae_differentiableAt_of_convexOn_univ hφ] with z' hz' _
    have hd_lin : HasGradientAt g_lin c z' := by
      rw [hasGradientAt_iff_hasFDerivAt]
      exact ((InnerProductSpace.toDual ℝ (Euc d) c).hasFDerivAt (x := z')).congr_of_eventuallyEq
        (.of_forall fun u ↦ by simp [g_lin, real_inner_comm])
    rw [TauCeti.gradient_sub hz'.1 hd_lin.differentiableAt, hd_lin.gradient]
  rw [← hint_eq]
  have hy_ψ : y - c ∈ TauCeti.subdifferential (innerₗ (Euc d)) (fun u ↦ (ψ u : EReal)) z := by
    rw [TauCeti.mem_subdifferential_coe_iff (innerₗ (Euc d))] at hy ⊢
    intro u; have h := hy u
    simp only [ψ, g_lin, Pi.sub_apply, innerₗ_apply_apply, inner_sub_left, inner_sub_right] at h ⊢
    linarith
  refine (norm_le_of_ae_halfBall_le hd (v := y - c) hη le_rfl hz (fun _ ↦ norm_nonneg _)
    (integrableOn_norm_gradient_ball hd hψ x (2 * η)) ?_).trans_eq (by simp)
  filter_upwards [hvan.ae_differentiableAt_of_convexOn_univ hψ] with z' hz'_diff hz'_ball
  have hg_sub : ∇ ψ z' ∈ TauCeti.subdifferential (innerₗ (Euc d)) (fun u ↦ (ψ u : EReal)) z' :=
    hz'_diff.2 ▸ Set.mem_singleton _
  have h1 := (TauCeti.mem_subdifferential_coe_iff (innerₗ (Euc d)) ψ).mp hy_ψ z'
  have h2 := (TauCeti.mem_subdifferential_coe_iff (innerₗ (Euc d)) ψ).mp hg_sub z
  simp only [innerₗ_apply_apply] at h1 h2
  have hneg : ⟪z - z', ∇ ψ z'⟫ = -⟪z' - z, ∇ ψ z'⟫ := by rw [← inner_neg_left, neg_sub]
  have hdist : ‖z' - z‖ ≤ η := by simpa [Metric.mem_ball, dist_eq_norm] using hz'_ball.le
  exact ((by linarith : ⟪z' - z, y - c⟫ ≤ ⟪z' - z, ∇ ψ z'⟫).trans (real_inner_le_norm _ _)).trans
    ((mul_le_mul_of_nonneg_right hdist (norm_nonneg _)).trans_eq (zero_add _).symm)

/-- **Lemma 2.1.** Let $\phi : \mathbb{R}^d \to \mathbb{R}$
be convex. For any $x, c \in \mathbb{R}^d$ and $\eta > 0$,
$D_\eta\phi(x) \le \frac{2(d + 1)}{\beta_{d - 1} \eta^d}
\int_{B_{2\eta}(x)} \|\nabla\phi(z) - c\|\,dz$. -/
theorem subgradOsc_le_avg_integral_gradient {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    (x c : EuclideanSpace ℝ (Fin d)) {η : ℝ} (hη : 0 < η) :
    subgradOsc φ η x ≤ (2 * ((d : ℝ) + 1) / (unitBallVol (d - 1) * η ^ d)) *
      ∫ z in Metric.ball x (2 * η), ‖∇ φ z - c‖ := by
  have hβ : 0 < unitBallVol (d - 1) := unitBallVol_pos (d - 1)
  have hint_nn : 0 ≤ ∫ z in Metric.ball x (2 * η), ‖∇ φ z - c‖ :=
    integral_nonneg fun _ ↦ norm_nonneg _
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h0 : subgradOsc φ η x = 0 := by
      rw [subgradOsc_def]
      exact le_antisymm (Metric.diam_le_of_forall_dist_le le_rfl fun y₁ _ y₂ _ ↦
        by simp [Subsingleton.elim y₁ y₂]) Metric.diam_nonneg
    rw [h0]; positivity
  · rw [subgradOsc_def]
    refine Metric.diam_le_of_forall_dist_le (by positivity) fun y₁ h₁ y₂ h₂ ↦ ?_
    obtain ⟨z₁, hz₁, hy₁⟩ := (TauCeti.mem_subgradientImage_iff (innerₗ (Euc d))).mp h₁
    obtain ⟨z₂, hz₂, hy₂⟩ := (TauCeti.mem_subgradientImage_iff (innerₗ (Euc d))).mp h₂
    have hb₁ := norm_sub_mem_subdifferential_le_avg_integral_gradient hd hφ c hη hz₁ hy₁
    have hb₂ := norm_sub_mem_subdifferential_le_avg_integral_gradient hd hφ c hη hz₂ hy₂
    calc dist y₁ y₂ = ‖(y₁ - c) - (y₂ - c)‖ := by rw [dist_eq_norm, sub_sub_sub_cancel_right]
      _ ≤ ‖y₁ - c‖ + ‖y₂ - c‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add hb₁ hb₂
      _ = _ := by ring

/-! ### 2. Quantitative $L^q$ Subgradient Oscillation Regularity (Theorem 2.2) -/

private lemma one_le_quantRegConst {d : ℕ} (hd : 1 ≤ d) : 1 ≤ quantRegConst d := by
  let e₀ : Euc d := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hslice_le : ∀ t ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2),
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (d - 1) * unitBallVol (d - 1)) ≤
        volume {y : (ℝ ∙ e₀)ᗮ | (y : Euc d) + t • e₀ ∈ Metric.ball 0 1} := fun t ht ↦ by
    rw [← volume_ball_orthogonal_eq he₀ (by norm_num : (0 : ℝ) < 1 / 2)]
    refine measure_mono fun y hy ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hy
    rw [Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
    have hy_sq := pow_lt_pow_left₀ hy (norm_nonneg y) two_ne_zero
    exact lt_of_pow_lt_pow_left₀ 2 zero_le_one
      (by rw [TauCeti.norm_add_smul_sq e₀ he₀ y t]; nlinarith [ht.1, ht.2])
  have hcyl : ENNReal.ofReal ((1 / 2 : ℝ) ^ (d - 1) * unitBallVol (d - 1)) ≤
      volume (Metric.ball (0 : Euc d) 1) := by
    have h1 : volume (Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) = 1 := by rw [Real.volume_Ioo]; norm_num
    calc ENNReal.ofReal ((1 / 2 : ℝ) ^ (d - 1) * unitBallVol (d - 1))
        = ∫⁻ _ in Set.Ioo (-(1 / 2 : ℝ)) (1 / 2),
            ENNReal.ofReal ((1 / 2 : ℝ) ^ (d - 1) * unitBallVol (d - 1)) := by
          rw [setLIntegral_const, h1, mul_one]
      _ ≤ ∫⁻ t : ℝ, volume {y : (ℝ ∙ e₀)ᗮ | (y : Euc d) + t • e₀ ∈ Metric.ball 0 1} :=
          (setLIntegral_mono_ae
            (TauCeti.measurable_volume_hyperplaneSection e₀ he₀ measurableSet_ball).aemeasurable
            (.of_forall hslice_le)).trans (setLIntegral_le_lintegral _ _)
      _ = volume (Metric.ball (0 : Euc d) 1) :=
          (TauCeti.volume_eq_lintegral_volume_hyperplaneSection e₀ he₀
            measurableSet_ball.nullMeasurableSet).symm
  have hβ_le : (1 / 2 : ℝ) ^ (d - 1) * unitBallVol (d - 1) ≤ unitBallVol d := by
    conv_rhs => rw [unitBallVol_def, measureReal_def]
    rw [← ENNReal.toReal_ofReal (mul_nonneg (by positivity) (unitBallVol_nonneg _))]
    exact ENNReal.toReal_mono measure_ball_lt_top.ne hcyl
  have hhalf_inv : unitBallVol (d - 1) ≤ (2 : ℝ) ^ (d - 1) * unitBallVol d := by
    have hm := mul_le_mul_of_nonneg_left hβ_le (show (0 : ℝ) ≤ 2 ^ (d - 1) by positivity)
    rwa [← mul_assoc, ← mul_pow, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_pow, one_mul] at hm
  have hd_cast : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hpow6 : (2 : ℝ) * (2 : ℝ) ^ (d - 1) ≤ (6 : ℝ) ^ d := by
    have h2d : (2 : ℝ) * (2 : ℝ) ^ (d - 1) = (2 : ℝ) ^ d := by
      conv_rhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
    linarith [pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 6) d]
  rw [quantRegConst_def]
  have hβ1_pos := unitBallVol_pos (d - 1); have h2pos : (0 : ℝ) < (2 : ℝ) ^ (d - 1) := by positivity
  calc (1 : ℝ) ≤ (4 / 3 : ℝ) * (((2 : ℝ) * (2 : ℝ) ^ (d - 1) * (d : ℝ) ^ 2 * ((d : ℝ) + 1)) /
          (2 : ℝ) ^ (d - 1)) := by field_simp [h2pos.ne']; nlinarith
    _ ≤ (4 / 3 : ℝ) * (((6 : ℝ) ^ d * (d : ℝ) ^ 2 * ((d : ℝ) + 1) * unitBallVol d) /
          unitBallVol (d - 1)) := by
        refine mul_le_mul_of_nonneg_left ((div_le_div_iff₀ h2pos hβ1_pos).mpr ?_) (by positivity)
        refine (?_ : _ ≤ (6 : ℝ) ^ d * (d : ℝ) ^ 2 * ((d : ℝ) + 1) *
          ((2 : ℝ) ^ (d - 1) * unitBallVol d)).trans_eq (by ring)
        gcongr

private lemma exists_sub_inner_lipschitzWith_diam {d : ℕ} {φ : Euc d → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) {Y : Set (Euc d)} (hY : Bornology.IsBounded Y)
    (hsub : TauCeti.subgradientImage (innerₗ (Euc d)) (fun z ↦ (φ z : EReal)) Set.univ ⊆ Y) :
    ∃ ψ : Euc d → ℝ, ConvexOn ℝ Set.univ ψ ∧
      (∀ η x, subgradOsc ψ η x = subgradOsc φ η x) ∧
      LipschitzWith (Real.toNNReal (Metric.diam Y)) ψ := by
  obtain ⟨y₀, hy₀⟩ := TauCeti.nonempty_subdifferential_of_mem_interior
    (convex_epigraph_coe hφ) (fun _ ↦ EReal.coe_ne_bot _) (x := 0) (by simp)
  have hy₀_Y : y₀ ∈ Y := hsub
    ((TauCeti.mem_subgradientImage_iff (innerₗ (Euc d))).mpr ⟨0, Set.mem_univ 0, hy₀⟩)
  let ψ : Euc d → ℝ := fun z ↦ φ z - ⟪z, y₀⟫
  have hψ_conv : ConvexOn ℝ Set.univ ψ := convexOn_sub_inner hφ y₀
  refine ⟨ψ, hψ_conv, subgradOsc_sub_inner φ y₀, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩
  have hsub_norm : ∀ z g, g ∈ TauCeti.subdifferential (innerₗ (Euc d))
      (fun u ↦ (ψ u : EReal)) z → ‖g‖ ≤ Metric.diam Y := fun z g hg ↦ by
    have hg_Y : g + y₀ ∈ Y := hsub
      ((TauCeti.mem_subgradientImage_iff (innerₗ (Euc d))).mpr ⟨z, Set.mem_univ z, by
        rw [TauCeti.mem_subdifferential_coe_iff (innerₗ (Euc d))] at hg ⊢
        intro u; have h := hg u
        simp only [ψ, innerₗ_apply_apply, inner_add_right, inner_sub_left] at h ⊢; linarith⟩)
    simpa [dist_eq_norm] using Metric.dist_le_diam_of_mem hY hg_Y hy₀_Y
  rw [Real.coe_toNNReal _ Metric.diam_nonneg, Real.dist_eq, dist_eq_norm, abs_le]
  obtain ⟨g₁, hg₁⟩ := TauCeti.nonempty_subdifferential_of_mem_interior
    (convex_epigraph_coe hψ_conv) (fun _ ↦ EReal.coe_ne_bot _) (x := z₁) (by simp)
  obtain ⟨g₂, hg₂⟩ := TauCeti.nonempty_subdifferential_of_mem_interior
    (convex_epigraph_coe hψ_conv) (fun _ ↦ EReal.coe_ne_bot _) (x := z₂) (by simp)
  have h1 := (TauCeti.mem_subdifferential_coe_iff (innerₗ (Euc d)) ψ).mp hg₁ z₂
  have h2 := (TauCeti.mem_subdifferential_coe_iff (innerₗ (Euc d)) ψ).mp hg₂ z₁
  simp only [innerₗ_apply_apply] at h1 h2; refine ⟨?_, ?_⟩
  · have hcs : ⟪z₁ - z₂, -g₂⟫ ≤ Metric.diam Y * ‖z₁ - z₂‖ := (real_inner_le_norm _ _).trans
      (by rw [norm_neg, mul_comm]
          exact mul_le_mul_of_nonneg_right (hsub_norm z₂ g₂ hg₂) (by positivity))
    rw [inner_neg_right] at hcs; linarith
  · have hcs : ⟪z₂ - z₁, -g₁⟫ ≤ Metric.diam Y * ‖z₁ - z₂‖ := (real_inner_le_norm _ _).trans
      (by rw [norm_sub_rev, norm_neg, mul_comm]
          exact mul_le_mul_of_nonneg_right (hsub_norm z₁ g₁ hg₁) (by positivity))
    rw [inner_neg_right] at hcs; linarith

private lemma mollified_convex_and_subgradOsc_le {d : ℕ} (hd : 1 ≤ d) {ψ : Euc d → ℝ}
    (hψ_conv : ConvexOn ℝ Set.univ ψ) {D : ℝ} (hD : 0 ≤ D)
    (hψ_lip : LipschitzWith (Real.toNNReal D) ψ) (b : ContDiffBump (0 : Euc d))
    (x c : Euc d) {η : ℝ} (hη : 0 < η) :
    let φ_b := b.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ
    Differentiable ℝ φ_b ∧ ContDiff ℝ 1 (∇ φ_b) ∧ ConvexOn ℝ Set.univ φ_b ∧
    LipschitzWith (Real.toNNReal D) φ_b ∧
    subgradOsc ψ η x ≤
      (2 * ((d : ℝ) + 1) / (unitBallVol (d - 1) * η ^ (d + 1))) *
        (volume : Measure (Euc d)).real (Metric.ball 0 η) * (D * b.rOut) +
      (2 * ((d : ℝ) + 1) / (unitBallVol (d - 1) * η ^ d)) *
        ∫ z' in Metric.ball x (2 * η), ‖∇ φ_b z' - c‖ := by
  intro φ_b; have hψ_cont : Continuous ψ := hψ_lip.continuous
  have hce : ConvolutionExists (b.normed volume) ψ (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
    b.hasCompactSupport_normed.convolutionExists_left_of_continuous_right
      (ContinuousLinearMap.lsmul ℝ ℝ) b.integrable_normed.locallyIntegrable hψ_cont
  have hi : ∀ u, Integrable (fun w ↦ b.normed volume w * ψ (u - w)) volume :=
    fun u ↦ (hce u).integrable
  have hφ_b_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ_b :=
    b.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      b.contDiff_normed hψ_cont.locallyIntegrable
  have hφ_b_diff : Differentiable ℝ φ_b :=
    (hφ_b_smooth.of_le (by decide : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable one_ne_zero
  have hφ_b_grad : ContDiff ℝ 1 (∇ φ_b) := hφ_b_smooth.gradient_right (by decide)
  have hφ_b_conv : ConvexOn ℝ Set.univ φ_b := by
    refine ⟨convex_univ, fun x₁ _ x₂ _ α β hα hβ hαβ ↦ ?_⟩
    simp only [φ_b, MeasureTheory.convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hi x₁).const_mul α) ((hi x₂).const_mul β)]
    refine integral_mono (hi (α • x₁ + β • x₂))
      (((hi x₁).const_mul α).add ((hi x₂).const_mul β)) fun w ↦ ?_
    have hsplit : α • x₁ + β • x₂ - w = α • (x₁ - w) + β • (x₂ - w) := by
      calc α • x₁ + β • x₂ - w = α • x₁ + β • x₂ - (α + β) • w := by rw [hαβ, one_smul]
        _ = α • (x₁ - w) + β • (x₂ - w) := by module
    have hpt := hψ_conv.2 (Set.mem_univ (x₁ - w)) (Set.mem_univ (x₂ - w)) hα hβ hαβ
    simp only [smul_eq_mul] at hpt; rw [hsplit]
    exact (mul_le_mul_of_nonneg_left hpt (b.nonneg_normed w)).trans_eq (by ring)
  refine ⟨hφ_b_diff, hφ_b_grad, hφ_b_conv, hψ_lip.normed_convolution b, ?_⟩
  have hdist_le : ∀ z, φ_b z - ψ z ≤ D * b.rOut := fun z ↦ by
    have hd_conv : dist (φ_b z) (ψ z) ≤ D * b.rOut :=
      b.dist_normed_convolution_le hψ_cont.aestronglyMeasurable fun w hw ↦
        (hψ_lip.dist_le_mul w z).trans ((by rw [Real.coe_toNNReal D hD] :
          (Real.toNNReal D : ℝ) * dist w z = D * dist w z).trans_le
            (mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hw).le hD))
    exact (le_abs_self _).trans (by rwa [Real.dist_eq] at hd_conv)
  have hodd : ∀ y : Euc d, ∫ w, b.normed volume w * ⟪w, y⟫ = 0 := fun y ↦ by
    let k : Euc d → ℝ := fun w ↦ b.normed volume w * ⟪w, y⟫
    have h1 : ∫ w, k (-w) = ∫ w, k w := integral_neg_eq_self k volume
    have hk_neg : (fun w ↦ k (-w)) = fun w ↦ -k w := by ext w; simp [k, b.normed_neg]
    rw [hk_neg, integral_neg] at h1; linarith
  have hint_grad : IntegrableOn (fun z' ↦ ‖∇ φ_b z' - c‖) (Metric.ball x (2 * η)) volume :=
    integrableOn_ball_of_continuous ((hφ_b_grad.continuous.sub continuous_const).norm) x (2 * η)
  have hnorm_sub_le : ∀ z ∈ Metric.closedBall x η,
      ∀ y ∈ TauCeti.subdifferential (innerₗ (Euc d)) (fun u ↦ (ψ u : EReal)) z,
      ‖y - c‖ ≤
        (((d : ℝ) + 1) / (unitBallVol (d - 1) * η ^ (d + 1))) *
          (volume : Measure (Euc d)).real (Metric.ball 0 η) * (D * b.rOut) +
        (((d : ℝ) + 1) / (unitBallVol (d - 1) * η ^ d)) *
          ∫ z' in Metric.ball x (2 * η), ‖∇ φ_b z' - c‖ := fun z hz y hy ↦ by
    refine norm_le_of_ae_halfBall_le hd hη (mul_nonneg hD b.rOut_pos.le) hz
      (fun _ ↦ norm_nonneg _) hint_grad (.of_forall fun z' hz' ↦ ?_)
    have h1_low : ψ z + ⟪z' - z, y⟫ ≤ φ_b z' := by
      have hint_c : Integrable (fun w ↦ b.normed volume w * (ψ z + ⟪z' - z, y⟫)) volume :=
        b.integrable_normed.mul_const _
      have hint_lin : Integrable (fun w ↦ b.normed volume w * ⟪w, y⟫) volume :=
        (b.continuous_normed.mul (continuous_id.inner continuous_const))
          |>.integrable_of_hasCompactSupport b.hasCompactSupport_normed.mul_right
      have hle_int : ∫ w, (b.normed volume w * (ψ z + ⟪z' - z, y⟫) -
          b.normed volume w * ⟪w, y⟫) ≤ ∫ w, b.normed volume w * ψ (z' - w) :=
        integral_mono (hint_c.sub hint_lin) (hi z') fun w ↦ by
          have hsub_w := (TauCeti.mem_subdifferential_coe_iff (innerₗ (Euc d)) ψ).mp hy (z' - w)
          simp only [innerₗ_apply_apply] at hsub_w; rw [sub_right_comm, inner_sub_left] at hsub_w
          exact (by ring : b.normed volume w * (ψ z + ⟪z' - z, y⟫) - b.normed volume w * ⟪w, y⟫ =
            b.normed volume w * (ψ z + (⟪z' - z, y⟫ - ⟪w, y⟫))) ▸
              mul_le_mul_of_nonneg_left hsub_w (b.nonneg_normed w)
      rw [integral_sub hint_c hint_lin, integral_mul_const, b.integral_normed, one_mul,
        hodd y, sub_zero] at hle_int
      simpa only [φ_b, MeasureTheory.convolution_def, ContinuousLinearMap.lsmul_apply,
        smul_eq_mul] using hle_int
    have h2_up := hφ_b_conv.inner_gradient_sub_le (hφ_b_diff z') z
    have hneg : ⟪∇ φ_b z', z - z'⟫ = -⟪z' - z, ∇ φ_b z'⟫ := by
      rw [real_inner_comm, ← inner_neg_left, neg_sub]
    have hsum : ⟪z' - z, y - c⟫ ≤ (φ_b z - ψ z) + ⟪z' - z, ∇ φ_b z' - c⟫ := by
      simp only [inner_sub_right]; linarith
    exact hsum.trans ((add_le_add (hdist_le z) (real_inner_le_norm _ _)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (by simpa [Metric.mem_ball, dist_eq_norm] using hz'.le) (norm_nonneg _))))
  rw [subgradOsc_def]
  have hβ_pos := unitBallVol_pos (d - 1); have hrOut_pos := b.rOut_pos
  have hint_nn : 0 ≤ ∫ z' in Metric.ball x (2 * η), ‖∇ φ_b z' - c‖ :=
    integral_nonneg fun _ ↦ norm_nonneg _
  have hvol_nn : 0 ≤ (volume : Measure (Euc d)).real (Metric.ball 0 η) := measureReal_nonneg
  refine Metric.diam_le_of_forall_dist_le (by positivity) fun y₁ h₁ y₂ h₂ ↦ ?_
  obtain ⟨z₁, hz₁, hy₁⟩ := (TauCeti.mem_subgradientImage_iff (innerₗ (Euc d))).mp h₁
  obtain ⟨z₂, hz₂, hy₂⟩ := (TauCeti.mem_subgradientImage_iff (innerₗ (Euc d))).mp h₂
  calc dist y₁ y₂ = ‖(y₁ - c) - (y₂ - c)‖ := by rw [dist_eq_norm, sub_sub_sub_cancel_right]
    _ ≤ ‖y₁ - c‖ + ‖y₂ - c‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add (hnorm_sub_le z₁ hz₁ y₁ hy₁) (hnorm_sub_le z₂ hz₂ y₂ hy₂)
    _ = _ := by ring

private lemma euclidean_norm_le_sum_abs_inner {d : ℕ} (v : Euc d) :
    ‖v‖ ≤ ∑ i : Fin d, |⟪EuclideanSpace.single i (1 : ℝ), v⟫| := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ; conv_lhs => rw [← b.sum_repr' v]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, b.orthonormal.1 i, mul_one, EuclideanSpace.basisFun_apply]

private lemma sum_abs_inner_le_dim_mul_trace {d : ℕ} {H : Euc d →ₗ[ℝ] Euc d} (hH : H.IsPositive) :
    ∑ i : Fin d, ∑ j : Fin d,
      |⟪EuclideanSpace.single j (1 : ℝ), H (EuclideanSpace.single i (1 : ℝ))⟫| ≤
      (d : ℝ) * LinearMap.trace ℝ (Euc d) H := by
  rcases (LinearMap.isPositive_iff H).mp hH with ⟨hSymm, hPos⟩
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hb_eq : ∀ i, b i = EuclideanSpace.single i (1 : ℝ) := fun i ↦ by
    simp [b, EuclideanSpace.basisFun_apply]
  have hentry : ∀ i j : Fin d,
      |⟪b j, H (b i)⟫| ≤ (⟪b i, H (b i)⟫ + ⟪b j, H (b j)⟫) / 2 := fun i j ↦ by
    have hp := hPos (b i + b j); have hm := hPos (b i - b j)
    have hii : ⟪H (b i), b i⟫ = ⟪b i, H (b i)⟫ := real_inner_comm _ _
    have hjj : ⟪H (b j), b j⟫ = ⟪b j, H (b j)⟫ := real_inner_comm _ _
    have hij : ⟪H (b i), b j⟫ = ⟪b j, H (b i)⟫ := real_inner_comm _ _
    have hji : ⟪H (b j), b i⟫ = ⟪b j, H (b i)⟫ := hSymm (b j) (b i)
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      hii, hjj, hij, hji] at hp hm
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  simp_rw [← hb_eq]
  calc ∑ i : Fin d, ∑ j : Fin d, |⟪b j, H (b i)⟫|
      ≤ ∑ i : Fin d, ∑ j : Fin d, (⟪b i, H (b i)⟫ + ⟪b j, H (b j)⟫) / 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
    _ = (d : ℝ) * ∑ i : Fin d, ⟪b i, H (b i)⟫ := by
        simp only [add_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum]; ring
    _ = (d : ℝ) * LinearMap.trace ℝ (Euc d) H := by rw [LinearMap.trace_eq_sum_inner H b]

private lemma continuous_trace_fderiv_grad {d : ℕ} {f : Euc d → ℝ} (hf_grad : ContDiff ℝ 1 (∇ f)) :
    Continuous (fun z ↦ LinearMap.trace ℝ (Euc d) (fderiv ℝ (∇ f) z : Euc d →ₗ[ℝ] Euc d)) := by
  have _ : Continuous (fderiv ℝ (∇ f)) := hf_grad.continuous_fderiv one_ne_zero
  have heq : (fun z ↦ LinearMap.trace ℝ (Euc d) (fderiv ℝ (∇ f) z : Euc d →ₗ[ℝ] Euc d)) =
      fun z ↦ ∑ i : Fin d, ⟪EuclideanSpace.basisFun (Fin d) ℝ i,
        fderiv ℝ (∇ f) z (EuclideanSpace.basisFun (Fin d) ℝ i)⟫ := by
    ext z; exact LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin d) ℝ)
  rw [heq]; fun_prop

private lemma setIntegral_norm_gradient_sub_avg_le_trace {d : ℕ} {f : Euc d → ℝ}
    (hf_diff : Differentiable ℝ f) (hf_conv : ConvexOn ℝ Set.univ f) (hf_grad : ContDiff ℝ 1 (∇ f))
    (x : Euc d) {η : ℝ} (hη : 0 < η) :
    let U := Metric.ball x (2 * η)
    let c := ((volume : Measure (Euc d)).real U)⁻¹ • ∫ y in U, ∇ f y
    ∫ z in U, ‖∇ f z - c‖ ≤
      2 * (d : ℝ) * η *
        ∫ z in U, LinearMap.trace ℝ (Euc d) (fderiv ℝ (∇ f) z : Euc d →ₗ[ℝ] Euc d) := by
  intro U c
  have hPos : ∀ z, (fderiv ℝ (∇ f) z : Euc d →ₗ[ℝ] Euc d).IsPositive := fun z ↦
    hf_conv.isPositive_of_hasFDerivAt_gradient Filter.univ_mem (.of_forall hf_diff)
      (hf_grad.differentiable one_ne_zero z).hasFDerivAt
  have hint_grad := integrableOn_ball_of_continuous hf_grad.continuous x (2 * η)
  have hint_fderiv : Continuous (fderiv ℝ (∇ f)) := hf_grad.continuous_fderiv one_ne_zero
  let τ : Euc d → ℝ := fun z ↦ LinearMap.trace ℝ (Euc d) (fderiv ℝ (∇ f) z : Euc d →ₗ[ℝ] Euc d)
  have hτ_int := integrableOn_ball_of_continuous (continuous_trace_fderiv_grad hf_grad) x (2 * η)
  have hint_ij : ∀ i j : Fin d, IntegrableOn
      (fun z ↦ |⟪EuclideanSpace.single j (1 : ℝ),
        fderiv ℝ (∇ f) z (EuclideanSpace.single i (1 : ℝ))⟫|) U volume := fun i j ↦
    integrableOn_ball_of_continuous
      ((continuous_const.inner (hint_fderiv.clm_apply continuous_const)).abs) x (2 * η)
  have hcoord : ∀ i : Fin d, ∫ z in U, |⟪EuclideanSpace.single i (1 : ℝ), ∇ f z - c⟫| ≤
      2 * η * ∑ j : Fin d, ∫ z in U,
        |⟪EuclideanSpace.single j (1 : ℝ),
          fderiv ℝ (∇ f) z (EuclideanSpace.single i (1 : ℝ))⟫| := fun i ↦ by
    let e_i : Euc d := EuclideanSpace.single i 1
    let L_i := InnerProductSpace.toDual ℝ (Euc d) e_i
    let u_i : Euc d → ℝ := L_i ∘ ∇ f
    have hgrad_ui : ∀ z, ∇ u_i z = fderiv ℝ (∇ f) z e_i := fun z ↦ by
      have hsymm := ((LinearMap.isPositive_iff _).mp (hPos z)).1
      have hfd : HasFDerivAt u_i (L_i.comp (fderiv ℝ (∇ f) z)) z :=
        L_i.hasFDerivAt.comp z (hf_grad.differentiable one_ne_zero z).hasFDerivAt
      have hclm : L_i.comp (fderiv ℝ (∇ f) z) =
          InnerProductSpace.toDual ℝ (Euc d) (fderiv ℝ (∇ f) z e_i) := by
        ext v; simp only [ContinuousLinearMap.comp_apply, L_i, toDual_apply_apply]
        exact (hsymm e_i v).symm
      rw [hclm, ← hasGradientAt_iff_hasFDerivAt] at hfd; exact hfd.gradient
    have havg_i : ⟪e_i, c⟫ =
        (∫ _ in U, ((1 : ℝ≥0∞)).toReal ∂volume)⁻¹ * ∫ y in U, u_i y * ((1 : ℝ≥0∞)).toReal := by
      have hc_apply : ⟪e_i, c⟫ = ((volume : Measure (Euc d)).real U)⁻¹ * ∫ y in U, u_i y := by
        change L_i c = _; dsimp only [U, c]
        rw [map_smul, smul_eq_mul, ← L_i.integral_comp_comm hint_grad]; rfl
      simpa [setIntegral_const] using hc_apply
    have hpoinc := MeasureTheory.setIntegral_norm_sub_avg_mul_le_half_diam_of_logConcave
      (μ := volume) Metric.isOpen_ball (convex_ball x (2 * η)) Metric.isBounded_ball
      measurable_const (TauCeti.logConcave_const 1) (fun _ _ ↦ one_ne_zero)
      (((iSup₂_le fun _ _ ↦ le_rfl).trans_lt ENNReal.one_lt_top).ne) (L_i.contDiff.comp hf_grad)
    have hpoinc' : ∫ z in U, |⟪e_i, ∇ f z - c⟫| ≤
        (Metric.diam U / 2) * ∫ z in U, ‖fderiv ℝ (∇ f) z e_i‖ := by
      have hlhs : (fun z ↦ |⟪e_i, ∇ f z - c⟫|) =
          fun z ↦ |u_i z - ⟪e_i, c⟫| * ((1 : ℝ≥0∞)).toReal := by
        ext z; simp [u_i, L_i, inner_sub_right]
      rw [hlhs, havg_i]; refine hpoinc.trans_eq ?_
      dsimp only [U]; simp only [ENNReal.toReal_one, mul_one]; congr 1
      exact setIntegral_congr_fun measurableSet_ball fun z _ ↦ congrArg norm (hgrad_ui z)
    have hdiam_half : Metric.diam U / 2 ≤ 2 * η := by
      linarith [Metric.diam_ball (x := x) (r := 2 * η) (by positivity)]
    have hint_he : IntegrableOn (fun z ↦ ‖fderiv ℝ (∇ f) z e_i‖) U volume :=
      integrableOn_ball_of_continuous ((hint_fderiv.clm_apply continuous_const).norm) x (2 * η)
    calc ∫ z in U, |⟪e_i, ∇ f z - c⟫|
        ≤ 2 * η * ∫ z in U, ‖fderiv ℝ (∇ f) z e_i‖ :=
          hpoinc'.trans (mul_le_mul_of_nonneg_right hdiam_half
            (integral_nonneg fun _ ↦ norm_nonneg _))
      _ ≤ 2 * η * ∫ z in U, ∑ j : Fin d,
            |⟪EuclideanSpace.single j (1 : ℝ), fderiv ℝ (∇ f) z e_i⟫| :=
          mul_le_mul_of_nonneg_left (setIntegral_mono hint_he
            (integrable_finsetSum _ fun j _ ↦ hint_ij i j) fun _ ↦
              euclidean_norm_le_sum_abs_inner _) (by positivity)
      _ = _ := by rw [integral_finsetSum _ fun j _ ↦ hint_ij i j]
  have hint_sub : IntegrableOn (fun z ↦ ‖∇ f z - c‖) U volume :=
    (hint_grad.sub (integrableOn_const measure_ball_lt_top.ne)).norm
  have hint_abs_i : ∀ i : Fin d,
      IntegrableOn (fun z ↦ |⟪EuclideanSpace.single i (1 : ℝ), ∇ f z - c⟫|) U volume := fun i ↦
    integrableOn_ball_of_continuous
      ((continuous_const.inner (hf_grad.continuous.sub continuous_const)).abs) x (2 * η)
  calc ∫ z in U, ‖∇ f z - c‖
      ≤ ∑ i : Fin d, ∫ z in U, |⟪EuclideanSpace.single i (1 : ℝ), ∇ f z - c⟫| :=
        (setIntegral_mono hint_sub (integrable_finsetSum _ fun i _ ↦ hint_abs_i i) fun _ ↦
          euclidean_norm_le_sum_abs_inner _).trans_eq (integral_finsetSum _ fun i _ ↦ hint_abs_i i)
    _ ≤ ∑ i : Fin d, 2 * η * ∑ j : Fin d, ∫ z in U,
          |⟪EuclideanSpace.single j (1 : ℝ),
            fderiv ℝ (∇ f) z (EuclideanSpace.single i (1 : ℝ))⟫| :=
        Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = 2 * η * ∫ z in U, ∑ i : Fin d, ∑ j : Fin d,
          |⟪EuclideanSpace.single j (1 : ℝ),
            fderiv ℝ (∇ f) z (EuclideanSpace.single i (1 : ℝ))⟫| := by
        rw [← Finset.mul_sum, integral_finsetSum _ fun i _ ↦
          integrable_finsetSum _ fun j _ ↦ hint_ij i j]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦
          (integral_finsetSum _ fun j _ ↦ hint_ij i j).symm
    _ ≤ 2 * η * ∫ z in U, (d : ℝ) * τ z :=
        mul_le_mul_of_nonneg_left (setIntegral_mono
          (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j)
          (hτ_int.const_mul d) fun z ↦ sum_abs_inner_le_dim_mul_trace (hPos z)) (by positivity)
    _ = 2 * (d : ℝ) * η * ∫ z in U, τ z := by rw [integral_const_mul]; ring

private lemma setIntegral_ball_trace_le_diam_mul {d : ℕ} (hd : 1 ≤ d) {f : Euc d → ℝ}
    (hf_grad : ContDiff ℝ 1 (∇ f)) {D : ℝ} (hD : 0 ≤ D)
    (hf_lip : LipschitzWith (Real.toNNReal D) f) {R' : ℝ} (hR' : 0 < R') :
    ∫ z in Metric.ball (0 : Euc d) R',
        LinearMap.trace ℝ (Euc d) (fderiv ℝ (∇ f) z : Euc d →ₗ[ℝ] Euc d) ≤
      D * (d : ℝ) * unitBallVol d * R' ^ (d - 1) := by
  have h1 : 1 ≤ Module.finrank ℝ (Euc d) := by simpa using hd
  rw [TauCeti.setIntegral_ball_trace_fderiv_eq_sphere h1 0 hR' hf_grad]
  have hsphere_meas := TauCeti.euclideanHausdorffMeasure_sphere (0 : Euc d) hR'
  rw [finrank_euclideanSpace_fin] at hsphere_meas ⊢
  have hsphere_lt : μHE[d - 1] (Metric.sphere (0 : Euc d) R') < ⊤ := by
    rw [hsphere_meas]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_ne_top d).lt_top
      measure_ball_lt_top) (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
  have hbound : ∀ y ∈ Metric.sphere (0 : Euc d) R', ‖⟪∇ f y, R'⁻¹ • (y - 0)⟫‖ ≤ D := fun y hy ↦ by
    have hy_norm : ‖y - 0‖ = R' := by simpa [Metric.mem_sphere, dist_eq_norm] using hy
    have hgrad_le : ‖∇ f y‖ ≤ D := by
      rw [TauCeti.norm_gradient_eq_norm_fderiv]
      exact (norm_fderiv_le_of_lipschitz ℝ hf_lip).trans_eq (Real.coe_toNNReal D hD)
    calc ‖⟪∇ f y, R'⁻¹ • (y - 0)⟫‖ ≤ ‖∇ f y‖ * ‖R'⁻¹ • (y - 0)‖ := norm_inner_le_norm _ _
      _ = ‖∇ f y‖ * 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR'.le), hy_norm,
            inv_mul_cancel₀ hR'.ne']
      _ ≤ D := by linarith
  refine ((le_abs_self _).trans
    (MeasureTheory.norm_setIntegral_le_of_norm_le_const hsphere_lt hbound)).trans_eq ?_
  rw [measureReal_def, hsphere_meas, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR'.le,
    ← measureReal_def, ← unitBallVol_def]; ring

/-- **Local quantitative $L^q$ subgradient oscillation bound.** Let $d \ge 2$, $\phi :
\mathbb{R}^d \to \mathbb{R}$ be
convex with $\partial\phi(\mathbb{R}^d) \subseteq Y$ for bounded $Y \subseteq \mathbb{R}^d$,
$R \ge 0$, and $\tilde{\rho} \in \mathcal{P}(\overline{B}_R(0))$ satisfy $A(M, \theta)$. For every
$q \ge 1$ and $\eta \ge 0$, $\int D_\eta\phi(x)^q\,d\tilde{\rho}(x) \le
3^{1 - d} c_d M (R + 2\eta)^{d - 1} D_Y^q \eta^\theta$. -/
theorem integral_subgradOsc_rpow_le_local {d : ℕ} (hd : 2 ≤ d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : Bornology.IsBounded Y)
    (hsub : TauCeti.subgradientImage (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun z ↦ (φ z : EReal)) Set.univ ⊆ Y)
    {R : ℝ} (hR : 0 ≤ R) {M θ : ℝ} {ρ_tilde : Measure (EuclideanSpace ℝ (Fin d))}
    (hρ_supp : IsSupportedProbOn (Metric.closedBall 0 R) ρ_tilde)
    (hρ_reg : IsUpperAhlforsMeasure M θ ρ_tilde)
    {q : ℝ} (hq : 1 ≤ q) {η : ℝ} (hη : 0 ≤ η) :
    ∫ x, subgradOsc φ η x ^ q ∂ρ_tilde ≤
      (3 : ℝ) ^ (1 - (d : ℝ)) * quantRegConst d * M *
        (R + 2 * η) ^ (d - 1) * Metric.diam Y ^ q * η ^ θ := by
  have _ : IsProbabilityMeasure ρ_tilde := hρ_supp.isProbabilityMeasure
  have hd1 : 1 ≤ d := by omega
  have hM_pos := hρ_reg.M_pos; have hθ_pos := hρ_reg.θ_pos; have hθ_le := hρ_reg.θ_le_one
  have hc_pos := quantRegConst_pos hd1
  let D : ℝ := Metric.diam Y
  have hD_nn : 0 ≤ D := Metric.diam_nonneg; have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hpos_η : ∀ {η' : ℝ}, 0 < η' → ∫ x, subgradOsc φ η' x ^ q ∂ρ_tilde ≤
      (3 : ℝ) ^ (1 - (d : ℝ)) * quantRegConst d * M *
        (R + 2 * η') ^ (d - 1) * D ^ q * η' ^ θ := fun {η'} hη' ↦ by
    rcases hD_nn.eq_or_lt with hD0 | hD_pos
    · have hzero : ∀ x, subgradOsc φ η' x ^ q = 0 := fun x ↦ by
        rw [le_antisymm ((subgradOsc_le_diam hY hsub η' x).trans_eq hD0.symm)
          (subgradOsc_nonneg φ η' x), Real.zero_rpow hq_pos.ne']
      simp [hzero, ← hD0, Real.zero_rpow hq_pos.ne']
    obtain ⟨ψ, hψ_conv, hψ_osc, hψ_lip⟩ := exists_sub_inner_lipschitzWith_diam hφ hY hsub
    have hq1 : ∫ x, subgradOsc φ η' x ∂ρ_tilde ≤
        (3 : ℝ) ^ (1 - (d : ℝ)) * quantRegConst d * M * (R + 2 * η') ^ (d - 1) * D * η' ^ θ := by
      let b : ℕ → ContDiffBump (0 : Euc d) := fun n ↦ ContDiffBump.shrinking zero_lt_one n
      let err : ℕ → ℝ := fun n ↦
        (2 * ((d : ℝ) + 1) / (unitBallVol (d - 1) * η' ^ (d + 1))) *
          (volume : Measure (Euc d)).real (Metric.ball 0 η') * D * (b n).rOut
      let B_rhs : ℝ := (3 : ℝ) ^ (1 - (d : ℝ)) * quantRegConst d * M *
        (R + 2 * η') ^ (d - 1) * D * η' ^ θ
      have hB_nn : 0 ≤ B_rhs := by dsimp [B_rhs]; positivity
      have hn_le : ∀ n : ℕ, ∫ x, subgradOsc φ η' x ∂ρ_tilde ≤ err n + B_rhs := fun n ↦ by
        let φ_n := (b n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ
        let c_x : Euc d → Euc d := fun x ↦
          ((volume : Measure (Euc d)).real (Metric.ball x (2 * η')))⁻¹ •
            ∫ y in Metric.ball x (2 * η'), ∇ φ_n y
        rcases mollified_convex_and_subgradOsc_le hd1 hψ_conv hD_nn hψ_lip (b n) 0 0 hη' with
          ⟨hφn_diff, hφn_grad, hφn_conv, hφn_lip, -⟩
        let τ : Euc d → ℝ := fun z ↦
          LinearMap.trace ℝ (Euc d) (fderiv ℝ (∇ φ_n) z : Euc d →ₗ[ℝ] Euc d)
        have hτ_nn : ∀ z, 0 ≤ τ z := fun z ↦
          (hφn_conv.isPositive_of_hasFDerivAt_gradient Filter.univ_mem (.of_forall hφn_diff)
            (hφn_grad.differentiable one_ne_zero z).hasFDerivAt).trace_nonneg
        have hτ_cont : Continuous τ := continuous_trace_fderiv_grad hφn_grad
        let K_coef : ℝ := 4 * (d : ℝ) * ((d : ℝ) + 1) / (unitBallVol (d - 1) * η' ^ (d - 1))
        have hβ_pos := unitBallVol_pos (d - 1); have hrOut_pos := (b n).rOut_pos
        have hvol_nn : 0 ≤ (volume : Measure (Euc d)).real (Metric.ball 0 η') := measureReal_nonneg
        have hK_nn : 0 ≤ K_coef := by dsimp [K_coef]; positivity
        have herr_nn : 0 ≤ err n := by dsimp [err]; positivity
        have hpt_x : ∀ x : Euc d,
            subgradOsc φ η' x ≤ err n + K_coef * ∫ z in Metric.ball x (2 * η'), τ z := fun x ↦ by
          have hm := (mollified_convex_and_subgradOsc_le hd1 hψ_conv hD_nn hψ_lip
            (b n) x (c_x x) hη').2.2.2.2
          have hp := setIntegral_norm_gradient_sub_avg_le_trace hφn_diff hφn_conv hφn_grad x hη'
          have hcoef_eq : (2 * ((d : ℝ) + 1) / (unitBallVol (d - 1) * η' ^ d)) *
              (2 * (d : ℝ) * η') = K_coef := by
            dsimp [K_coef]
            have hpow_d : η' ^ d = η' ^ (d - 1) * η' := by
              conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
            rw [hpow_d]; field_simp [hβ_pos.ne', (pow_pos hη' (d - 1)).ne', hη'.ne']; ring
          calc subgradOsc φ η' x = subgradOsc ψ η' x := (hψ_osc η' x).symm
            _ ≤ err n + (2 * ((d : ℝ) + 1) / (unitBallVol (d - 1) * η' ^ d)) *
                  ∫ z in Metric.ball x (2 * η'), ‖∇ φ_n z - c_x x‖ := by
                simpa only [err, mul_assoc] using hm
            _ ≤ err n + (2 * ((d : ℝ) + 1) / (unitBallVol (d - 1) * η' ^ d)) *
                  (2 * (d : ℝ) * η' * ∫ z in Metric.ball x (2 * η'), τ z) :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_left hp (by positivity))
            _ = err n + K_coef * ∫ z in Metric.ball x (2 * η'), τ z := by
                rw [← mul_assoc, hcoef_eq]
        have hint_osc : Integrable (subgradOsc φ η') ρ_tilde := by
          simpa using integrable_subgradOsc_rpow hφ hY hsub η' zero_le_one ρ_tilde
        rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg herr_nn hB_nn),
          ofReal_integral_eq_lintegral_ofReal hint_osc (.of_forall fun _ ↦ subgradOsc_nonneg _ _ _),
          ← hρ_supp.restrict_eq_self]
        let R' : ℝ := R + 2 * η'; have hR'_pos : 0 < R' := by dsimp [R']; linarith
        let G : Euc d × Euc d → ℝ≥0∞ :=
          fun p ↦ if dist p.1 p.2 < 2 * η' then ENNReal.ofReal (τ p.2) else 0
        have hG_meas : Measurable G :=
          Measurable.ite (isOpen_lt (continuous_fst.dist continuous_snd)
            continuous_const).measurableSet
            (ENNReal.measurable_ofReal.comp (hτ_cont.comp continuous_snd).measurable)
            measurable_const
        have hpt_enn : ∀ x ∈ Metric.closedBall (0 : Euc d) R,
            ENNReal.ofReal (subgradOsc φ η' x) ≤ ENNReal.ofReal (err n) +
              ENNReal.ofReal K_coef * ∫⁻ z, G (x, z) ∂volume := fun x _ ↦ by
          have hG_eq : (∫⁻ z, G (x, z) ∂volume) =
              ENNReal.ofReal (∫ z in Metric.ball x (2 * η'), τ z) := by
            rw [ofReal_integral_eq_lintegral_ofReal
              (integrableOn_ball_of_continuous hτ_cont x (2 * η')) (.of_forall hτ_nn),
              ← lintegral_indicator measurableSet_ball]
            refine lintegral_congr fun z ↦ ?_
            by_cases hz : z ∈ Metric.ball x (2 * η')
            · simp [G, hz, show dist x z < 2 * η' by rw [dist_comm]; exact Metric.mem_ball.mp hz]
            · simp [G, hz, show ¬dist x z < 2 * η' by
                rw [dist_comm]; exact Metric.mem_ball.not.mp hz]
          rw [hG_eq, ← ENNReal.ofReal_mul hK_nn,
            ← ENNReal.ofReal_add herr_nn (mul_nonneg hK_nn (integral_nonneg hτ_nn))]
          exact ENNReal.ofReal_le_ofReal (hpt_x x)
        have hswap : ∫⁻ x in Metric.closedBall 0 R, (∫⁻ z, G (x, z) ∂volume) ∂ρ_tilde ≤
            ENNReal.ofReal (M * (2 * η') ^ ((d : ℝ) - 1 + θ)) *
              ENNReal.ofReal (∫ z in Metric.ball 0 R', τ z) := by
          rw [lintegral_lintegral_swap hG_meas.aemeasurable]
          have hslice_z : ∀ z : Euc d, (∫⁻ x in Metric.closedBall 0 R, G (x, z) ∂ρ_tilde) ≤
              (Metric.ball 0 R').indicator (fun z ↦
                ENNReal.ofReal (M * (2 * η') ^ ((d : ℝ) - 1 + θ)) *
                  ENNReal.ofReal (τ z)) z := fun z ↦ by
            by_cases hz : z ∈ Metric.ball (0 : Euc d) R'
            · rw [Set.indicator_of_mem hz]
              calc ∫⁻ x in Metric.closedBall 0 R, G (x, z) ∂ρ_tilde
                  ≤ ∫⁻ x, (Metric.ball z (2 * η')).indicator
                      (fun _ ↦ ENNReal.ofReal (τ z)) x ∂ρ_tilde :=
                    (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun x ↦ by
                      by_cases hxz : dist x z < 2 * η' <;> simp [G, hxz, Metric.mem_ball])
                _ = ENNReal.ofReal (τ z) * ρ_tilde (Metric.ball z (2 * η')) := by
                    rw [lintegral_indicator measurableSet_ball, setLIntegral_const]
                _ ≤ ENNReal.ofReal (M * (2 * η') ^ ((d : ℝ) - 1 + θ)) * ENNReal.ofReal (τ z) := by
                    rw [mul_comm]
                    have hb := hρ_reg.measure_ball_le z (by positivity : 0 < 2 * η'); gcongr
            · rw [Set.indicator_of_notMem hz]
              have h0 : Set.EqOn (fun x ↦ G (x, z)) 0 (Metric.closedBall 0 R) := fun x hx ↦ by
                have hnot : ¬dist x z < 2 * η' := fun hlt ↦ hz (Metric.mem_ball.mpr (by
                  linarith [dist_triangle z x 0, dist_comm z x, Metric.mem_closedBall.mp hx]))
                simp [G, hnot]
              rw [setLIntegral_congr_fun measurableSet_closedBall h0]; simp
          calc ∫⁻ z, (∫⁻ x in Metric.closedBall 0 R, G (x, z) ∂ρ_tilde) ∂volume
              ≤ ∫⁻ z, (Metric.ball 0 R').indicator (fun z ↦
                  ENNReal.ofReal (M * (2 * η') ^ ((d : ℝ) - 1 + θ)) *
                    ENNReal.ofReal (τ z)) z ∂volume := lintegral_mono hslice_z
            _ = ENNReal.ofReal (M * (2 * η') ^ ((d : ℝ) - 1 + θ)) *
                  ENNReal.ofReal (∫ z in Metric.ball 0 R', τ z) := by
                rw [lintegral_indicator measurableSet_ball,
                  lintegral_const_mul _ hτ_cont.measurable.ennreal_ofReal,
                  ofReal_integral_eq_lintegral_ofReal
                    (integrableOn_ball_of_continuous hτ_cont 0 R') (.of_forall hτ_nn)]
        have hprob_one : (ρ_tilde.restrict (Metric.closedBall 0 R)) Set.univ = 1 := by
          rw [hρ_supp.restrict_eq_self, measure_univ]
        calc ∫⁻ x in Metric.closedBall 0 R, ENNReal.ofReal (subgradOsc φ η' x) ∂ρ_tilde
            ≤ ∫⁻ x in Metric.closedBall 0 R,
                (ENNReal.ofReal (err n) + ENNReal.ofReal K_coef * ∫⁻ z, G (x, z) ∂volume)
                  ∂ρ_tilde :=
              setLIntegral_mono_ae ((ENNReal.measurable_ofReal.comp measurable_const).add
                (hG_meas.lintegral_prod_right'.const_mul _)).aemeasurable (.of_forall hpt_enn)
          _ = ENNReal.ofReal (err n) + ENNReal.ofReal K_coef *
                ∫⁻ x in Metric.closedBall 0 R, (∫⁻ z, G (x, z) ∂volume) ∂ρ_tilde := by
              rw [lintegral_add_left measurable_const, lintegral_const, hprob_one, mul_one,
                lintegral_const_mul _ hG_meas.lintegral_prod_right']
          _ ≤ ENNReal.ofReal (err n) + ENNReal.ofReal K_coef *
                (ENNReal.ofReal (M * (2 * η') ^ ((d : ℝ) - 1 + θ)) *
                  ENNReal.ofReal (∫ z in Metric.ball 0 R', τ z)) := by gcongr
          _ ≤ ENNReal.ofReal (err n + B_rhs) := by
              rw [ENNReal.ofReal_add herr_nn hB_nn]; refine add_le_add le_rfl ?_
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hK_nn]
              refine ENNReal.ofReal_le_ofReal ?_
              have htrace_le := setIntegral_ball_trace_le_diam_mul hd1 hφn_grad
                hD_nn hφn_lip hR'_pos
              have h2_pow : (2 * η') ^ ((d : ℝ) - 1 + θ) ≤
                  (2 : ℝ) ^ d * (η' ^ (d - 1) * η' ^ θ) := by
                rw [Real.mul_rpow (by positivity) hη'.le, Real.rpow_add hη',
                  show (d : ℝ) - 1 = ((d - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hd1]; simp,
                  Real.rpow_natCast]
                exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le one_le_two
                  (by rw [Nat.cast_sub hd1]; push_cast; linarith)).trans_eq (Real.rpow_natCast 2 d))
                  (by positivity)
              have halg : K_coef * (M * ((2 : ℝ) ^ d * (η' ^ (d - 1) * η' ^ θ))) *
                  (D * (d : ℝ) * unitBallVol d * R' ^ (d - 1)) = B_rhs := by
                have h3 : (3 : ℝ) ^ (1 - (d : ℝ)) * quantRegConst d =
                    4 * (2 : ℝ) ^ d * (d : ℝ) ^ 2 * ((d : ℝ) + 1) *
                      unitBallVol d / unitBallVol (d - 1) := by
                  rw [quantRegConst_def]
                  have h6 : (6 : ℝ) ^ d = (3 : ℝ) ^ (d : ℝ) * (2 : ℝ) ^ d := by
                    rw [show (6 : ℝ) = 3 * 2 by norm_num, mul_pow, Real.rpow_natCast]
                  have h3a : (3 : ℝ) ^ (1 - (d : ℝ)) * (3 : ℝ) ^ (d : ℝ) = 3 := by
                    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3), sub_add_cancel, Real.rpow_one]
                  rw [h6]; linear_combination
                    (4 / 3 : ℝ) * (2 : ℝ) ^ d * (d : ℝ) ^ 2 * ((d : ℝ) + 1) *
                      unitBallVol d / unitBallVol (d - 1) * h3a
                dsimp [K_coef, B_rhs, R']; rw [h3]
                field_simp [hβ_pos.ne', (pow_pos hη' (d - 1)).ne']
              rw [← mul_assoc]
              exact (mul_le_mul (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left h2_pow hM_pos.le) hK_nn) htrace_le
                (integral_nonneg hτ_nn) (by positivity)).trans_eq halg
      have herr_tend : Tendsto err atTop (𝓝 0) := by
        have hr0 : Tendsto (fun n ↦ (b n).rOut) atTop (𝓝 0) :=
          ContDiffBump.tendsto_rOut_shrinking (c := (0 : Euc d)) zero_lt_one
        simpa [err, mul_zero] using hr0.const_mul _
      exact ge_of_tendsto (by simpa [zero_add] using herr_tend.add_const B_rhs)
        (Eventually.of_forall hn_le)
    have hpt_q : ∀ x, subgradOsc φ η' x ^ q ≤ D ^ (q - 1) * subgradOsc φ η' x := fun x ↦ by
      rcases (subgradOsc_nonneg φ η' x).eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow hq_pos.ne', mul_zero]
      · conv_lhs => rw [show q = (q - 1) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hpos.le (subgradOsc_le_diam hY hsub η' x) (by linarith)) hpos.le
    have hint_1 : Integrable (subgradOsc φ η') ρ_tilde := by
      simpa using integrable_subgradOsc_rpow hφ hY hsub η' zero_le_one ρ_tilde
    have hDq : D ^ (q - 1) * D = D ^ q := by
      conv_rhs => rw [show q = (q - 1) + 1 by ring, Real.rpow_add hD_pos, Real.rpow_one]
    calc ∫ x, subgradOsc φ η' x ^ q ∂ρ_tilde
        ≤ D ^ (q - 1) * ∫ x, subgradOsc φ η' x ∂ρ_tilde :=
          (integral_mono (integrable_subgradOsc_rpow hφ hY hsub η' hq_pos.le ρ_tilde)
            (hint_1.const_mul _) hpt_q).trans_eq (integral_const_mul _ _)
      _ ≤ D ^ (q - 1) * ((3 : ℝ) ^ (1 - (d : ℝ)) * quantRegConst d * M *
            (R + 2 * η') ^ (d - 1) * D * η' ^ θ) :=
          mul_le_mul_of_nonneg_left hq1 (Real.rpow_nonneg hD_nn _)
      _ = _ := by rw [← hDq]; ring
  rcases hη.eq_or_lt with rfl | hη_pos
  · rw [Real.zero_rpow hθ_pos.ne', mul_zero]
    let η_seq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    let U_bound : ℝ := (3 : ℝ) ^ (1 - (d : ℝ)) * quantRegConst d * M * (R + 2) ^ (d - 1) * D ^ q
    have hle_n : ∀ n : ℕ, ∫ x, subgradOsc φ 0 x ^ q ∂ρ_tilde ≤ U_bound * η_seq n ^ θ := fun n ↦ by
      have hηn_pos : 0 < η_seq n := by dsimp [η_seq]; positivity
      have hηn_le1 : η_seq n ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      calc ∫ x, subgradOsc φ 0 x ^ q ∂ρ_tilde
          ≤ ∫ x, subgradOsc φ (η_seq n) x ^ q ∂ρ_tilde :=
            integral_mono (integrable_subgradOsc_rpow hφ hY hsub 0 hq_pos.le ρ_tilde)
              (integrable_subgradOsc_rpow hφ hY hsub (η_seq n) hq_pos.le ρ_tilde) fun x ↦
                Real.rpow_le_rpow (subgradOsc_nonneg _ _ _) (subgradOsc_mono hφ hηn_pos.le x)
                  hq_pos.le
        _ ≤ (3 : ℝ) ^ (1 - (d : ℝ)) * quantRegConst d * M *
              (R + 2 * η_seq n) ^ (d - 1) * D ^ q * η_seq n ^ θ := hpos_η hηn_pos
        _ ≤ U_bound * η_seq n ^ θ := by
            dsimp [U_bound]
            have hR_le : (R + 2 * η_seq n) ^ (d - 1) ≤ (R + 2) ^ (d - 1) :=
              pow_le_pow_left₀ (by positivity) (by linarith) (d - 1)
            gcongr
    have htend : Tendsto (fun n ↦ U_bound * η_seq n ^ θ) atTop (𝓝 0) := by
      have hinv : Tendsto η_seq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [Real.zero_rpow hθ_pos.ne'] using
        ((Real.continuousAt_rpow_const 0 θ (Or.inr hθ_pos.le)).tendsto.comp hinv).const_mul U_bound
    exact ge_of_tendsto htend (Eventually.of_forall hle_n)
  · exact hpos_η hη_pos

/-- **Theorem 2.2 (`\label{thrm: quant reg}`, full-measure form).** Let $d \ge 2$ and let
$\phi : \mathbb{R}^d \to \mathbb{R}$ be convex with $\partial\phi(\mathbb{R}^d) \subseteq Y$ for
bounded $Y \subseteq \mathbb{R}^d$ (generalizing compact convex $\mathcal{Y}$). Let $R > 0$ and
$\tilde{\rho} \in \mathcal{P}(\overline{B}_R(0))$ satisfy $A(M, \theta)$. For every $q \ge 1$ and
$\eta \ge 0$,
$\int D_\eta\phi(x)^q\,d\tilde{\rho}(x) \le c_d M R^{d - 1 + \theta} D_Y^q (\eta / R)^\theta$. -/
theorem integral_subgradOsc_rpow_le_ball {d : ℕ} (hd : 2 ≤ d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : Bornology.IsBounded Y)
    (hsub : TauCeti.subgradientImage (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun z ↦ (φ z : EReal)) Set.univ ⊆ Y)
    {R : ℝ} (hR : 0 < R) {M θ : ℝ} {ρ_tilde : Measure (EuclideanSpace ℝ (Fin d))}
    (hρ_supp : IsSupportedProbOn (Metric.closedBall 0 R) ρ_tilde)
    (hρ_reg : IsUpperAhlforsMeasure M θ ρ_tilde)
    {q : ℝ} (hq : 1 ≤ q) {η : ℝ} (hη : 0 ≤ η) :
    ∫ x, subgradOsc φ η x ^ q ∂ρ_tilde ≤
      quantRegConst d * M * R ^ ((d : ℝ) - 1 + θ) * Metric.diam Y ^ q * (η / R) ^ θ := by
  have hd1 : 1 ≤ d := by omega
  have hM_pos := hρ_reg.M_pos; have hθ_pos := hρ_reg.θ_pos
  have hD_nn : 0 ≤ Metric.diam Y := Metric.diam_nonneg
  by_cases hηR : η ≤ R
  · refine (integral_subgradOsc_rpow_le_local hd hφ hY hsub hR.le hρ_supp hρ_reg hq hη).trans ?_
    have hR3 : (R + 2 * η) ^ (d - 1) ≤ (3 : ℝ) ^ ((d : ℝ) - 1) * R ^ (d - 1) := by
      refine (pow_le_pow_left₀ (by positivity) (by linarith : _ ≤ 3 * R) (d - 1)).trans_eq ?_
      rw [mul_pow, show (d : ℝ) - 1 = ((d - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hd1]; simp,
        Real.rpow_natCast]
    have h3_cancel : (3 : ℝ) ^ (1 - (d : ℝ)) * (3 : ℝ) ^ ((d : ℝ) - 1) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3), sub_add_sub_cancel, sub_self, Real.rpow_zero]
    have hR_theta : R ^ (d - 1) * η ^ θ = R ^ ((d : ℝ) - 1 + θ) * (η / R) ^ θ := by
      rw [Real.div_rpow hη hR.le, Real.rpow_add hR,
        show (d : ℝ) - 1 = ((d - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hd1]; simp, Real.rpow_natCast]
      field_simp [(Real.rpow_pos_of_pos hR θ).ne']
    have hc_nn := quantRegConst_nonneg d
    calc (3 : ℝ) ^ (1 - (d : ℝ)) * quantRegConst d * M *
          (R + 2 * η) ^ (d - 1) * Metric.diam Y ^ q * η ^ θ
        ≤ (3 : ℝ) ^ (1 - (d : ℝ)) * quantRegConst d * M *
            ((3 : ℝ) ^ ((d : ℝ) - 1) * R ^ (d - 1)) * Metric.diam Y ^ q * η ^ θ := by gcongr
      _ = ((3 : ℝ) ^ (1 - (d : ℝ)) * (3 : ℝ) ^ ((d : ℝ) - 1)) *
            quantRegConst d * M * (R ^ (d - 1) * η ^ θ) * Metric.diam Y ^ q := by ring
      _ = _ := by rw [h3_cancel, hR_theta]; ring
  · push Not at hηR
    have _ : IsProbabilityMeasure ρ_tilde := hρ_supp.isProbabilityMeasure
    have h1_MR := hρ_reg.one_le_mul_rpow_of_closedBall hR
      (hρ_supp.measure_eq_one measurableSet_closedBall)
    have h1_c := one_le_quantRegConst hd1; have hhq : 0 ≤ q := zero_le_one.trans hq
    have h1_ηR : 1 ≤ (η / R) ^ θ := Real.one_le_rpow ((one_le_div hR).mpr hηR.le) hθ_pos.le
    calc ∫ x, subgradOsc φ η x ^ q ∂ρ_tilde
        ≤ ∫ _, Metric.diam Y ^ q ∂ρ_tilde :=
          integral_mono (integrable_subgradOsc_rpow hφ hY hsub η hhq ρ_tilde) (integrable_const _)
            fun x ↦ Real.rpow_le_rpow (subgradOsc_nonneg _ _ _) (subgradOsc_le_diam hY hsub η x) hhq
      _ = 1 * 1 * Metric.diam Y ^ q * 1 := by simp
      _ ≤ quantRegConst d * (M * R ^ ((d : ℝ) - 1 + θ)) * Metric.diam Y ^ q * (η / R) ^ θ :=
          mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul h1_c h1_MR zero_le_one (quantRegConst_nonneg d))
            (Real.rpow_nonneg hD_nn q)) h1_ηR zero_le_one (by positivity)
      _ = _ := by ring

/-- **Theorem 2.2 (`\label{thrm: quant reg}`, restricted-integral form
`\eqref{eq: Lq quant reg}`).** Under Theorem 2.2's hypotheses,
$\int_{\overline{B}_R(0)} D_\eta\phi(x)^q\,d\tilde{\rho}(x) \le
c_d M R^{d - 1 + \theta} D_Y^q (\eta / R)^\theta$. -/
theorem setIntegral_subgradOsc_rpow_le_ball {d : ℕ} (hd : 2 ≤ d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : Bornology.IsBounded Y)
    (hsub : TauCeti.subgradientImage (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun z ↦ (φ z : EReal)) Set.univ ⊆ Y)
    {R : ℝ} (hR : 0 < R) {M θ : ℝ} {ρ_tilde : Measure (EuclideanSpace ℝ (Fin d))}
    (hρ_supp : IsSupportedProbOn (Metric.closedBall 0 R) ρ_tilde)
    (hρ_reg : IsUpperAhlforsMeasure M θ ρ_tilde) {q : ℝ} (hq : 1 ≤ q) {η : ℝ} (hη : 0 ≤ η) :
    ∫ x in Metric.closedBall 0 R, subgradOsc φ η x ^ q ∂ρ_tilde ≤
      quantRegConst d * M * R ^ ((d : ℝ) - 1 + θ) * Metric.diam Y ^ q * (η / R) ^ θ := by
  rw [hρ_supp.restrict_eq_self]
  exact integral_subgradOsc_rpow_le_ball hd hφ hY hsub hR hρ_supp hρ_reg hq hη

private lemma exists_shifted_closedBall_diam {d : ℕ} {φ : Euc d → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    {X Y : Set (Euc d)} (hX : Bornology.IsBounded X)
    (hsub : TauCeti.subgradientImage (innerₗ (Euc d)) (fun z ↦ (φ z : EReal)) Set.univ ⊆ Y)
    {M θ : ℝ} {ρ_tilde : Measure (Euc d)}
    (hρ_supp : IsSupportedProbOn X ρ_tilde) (hρ_reg : IsUpperAhlforsMeasure M θ ρ_tilde)
    (q η : ℝ) :
    ∃ (φ₀ : Euc d → ℝ) (ρ₀ : Measure (Euc d)), ConvexOn ℝ Set.univ φ₀ ∧
      TauCeti.subgradientImage (innerₗ (Euc d)) (fun z ↦ (φ₀ z : EReal)) Set.univ ⊆ Y ∧
      IsSupportedProbOn (Metric.closedBall 0 (Metric.diam X)) ρ₀ ∧
      IsUpperAhlforsMeasure M θ ρ₀ ∧
      ∫ x, subgradOsc φ η x ^ q ∂ρ_tilde = ∫ z, subgradOsc φ₀ η z ^ q ∂ρ₀ := by
  obtain ⟨x₀, hx₀⟩ := hρ_supp.nonempty
  let sh : Euc d → Euc d := (· + -x₀); have hm_sh : Measurable sh := measurable_id.add_const (-x₀)
  let φ₀ : Euc d → ℝ := fun z ↦ φ (z + x₀)
  have hφ₀_conv : ConvexOn ℝ Set.univ φ₀ := by
    refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
    have hsplit : a • x₁ + b • x₂ + x₀ = a • (x₁ + x₀) + b • (x₂ + x₀) := by
      calc a • x₁ + b • x₂ + x₀ = a • x₁ + b • x₂ + (a + b) • x₀ := by rw [hab, one_smul]
        _ = a • (x₁ + x₀) + b • (x₂ + x₀) := by module
    simpa only [φ₀, hsplit] using hφ.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  refine ⟨φ₀, ρ_tilde.map sh, hφ₀_conv, fun y hy ↦ ?_,
    hρ_supp.map hm_sh.aemeasurable (fun x hx ↦ ?_) measurableSet_closedBall,
    hρ_reg.map_add_right (-x₀), ?_⟩
  · obtain ⟨z, -, hz⟩ := (TauCeti.mem_subgradientImage_iff (innerₗ (Euc d))).mp hy
    refine hsub ((TauCeti.mem_subgradientImage_iff (innerₗ (Euc d))).mpr
      ⟨z + x₀, Set.mem_univ _, ?_⟩)
    rw [TauCeti.mem_subdifferential_coe_iff (innerₗ (Euc d))] at hz ⊢
    intro u; have h := hz (u - x₀); dsimp only [φ₀] at h
    rwa [sub_add_cancel u x₀, show u - x₀ - z = u - (z + x₀) by abel] at h
  · rw [Metric.mem_closedBall, dist_zero_right]
    simpa [sh, ← sub_eq_add_neg, dist_eq_norm] using Metric.dist_le_diam_of_mem hX hx hx₀
  · rw [integral_map hm_sh.aemeasurable
      ((measurable_subgradOsc hφ₀_conv η).pow_const q).aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [φ₀, sh]; rw [subgradOsc_comp_add_right, ← sub_eq_add_neg, sub_add_cancel]

/-- Translation-invariant local $L^q$ subgradient oscillation bound on any bounded support $X$:
$\int D_\eta\phi(x)^q\,d\tilde{\rho}(x) \le
3^{1 - d} c_d M (D_X + 2\eta)^{d - 1} D_Y^q \eta^\theta$. -/
theorem integral_subgradOsc_rpow_le_local_diam {d : ℕ} (hd : 2 ≤ d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    {X Y : Set (EuclideanSpace ℝ (Fin d))} (hX : Bornology.IsBounded X)
    (hY : Bornology.IsBounded Y)
    (hsub : TauCeti.subgradientImage (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun z ↦ (φ z : EReal)) Set.univ ⊆ Y)
    {M θ : ℝ} {ρ_tilde : Measure (EuclideanSpace ℝ (Fin d))}
    (hρ_supp : IsSupportedProbOn X ρ_tilde) (hρ_reg : IsUpperAhlforsMeasure M θ ρ_tilde)
    {q : ℝ} (hq : 1 ≤ q) {η : ℝ} (hη : 0 ≤ η) :
    ∫ x, subgradOsc φ η x ^ q ∂ρ_tilde ≤
      (3 : ℝ) ^ (1 - (d : ℝ)) * quantRegConst d * M *
        (Metric.diam X + 2 * η) ^ (d - 1) * Metric.diam Y ^ q * η ^ θ := by
  obtain ⟨φ₀, ρ₀, hφ₀_conv, hsub₀, hρ₀_supp, hρ₀_reg, hint_eq⟩ :=
    exists_shifted_closedBall_diam hφ hX hsub hρ_supp hρ_reg q η
  rw [hint_eq]
  exact integral_subgradOsc_rpow_le_local hd hφ₀_conv hY hsub₀ Metric.diam_nonneg
    hρ₀_supp hρ₀_reg hq hη

/-- Translation-invariant global $L^q$ subgradient oscillation bound on any bounded support $X$:
$\int D_\eta\phi(x)^q\,d\tilde{\rho}(x) \le
c_d M D_X^{d - 1 + \theta} D_Y^q (\eta / D_X)^\theta$. -/
theorem integral_subgradOsc_rpow_le_diam {d : ℕ} (hd : 2 ≤ d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    {X Y : Set (EuclideanSpace ℝ (Fin d))} (hX : Bornology.IsBounded X)
    (hY : Bornology.IsBounded Y)
    (hsub : TauCeti.subgradientImage (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun z ↦ (φ z : EReal)) Set.univ ⊆ Y)
    {M θ : ℝ} {ρ_tilde : Measure (EuclideanSpace ℝ (Fin d))}
    (hρ_supp : IsSupportedProbOn X ρ_tilde) (hρ_reg : IsUpperAhlforsMeasure M θ ρ_tilde)
    {q : ℝ} (hq : 1 ≤ q) {η : ℝ} (hη : 0 ≤ η) :
    ∫ x, subgradOsc φ η x ^ q ∂ρ_tilde ≤
      quantRegConst d * M * Metric.diam X ^ ((d : ℝ) - 1 + θ) *
        Metric.diam Y ^ q * (η / Metric.diam X) ^ θ := by
  have hDX_pos : 0 < Metric.diam X := (hρ_reg.diam_and_setRadius_pos hX (by omega) hρ_supp).1
  obtain ⟨φ₀, ρ₀, hφ₀_conv, hsub₀, hρ₀_supp, hρ₀_reg, hint_eq⟩ :=
    exists_shifted_closedBall_diam hφ hX hsub hρ_supp hρ_reg q η
  rw [hint_eq]
  exact integral_subgradOsc_rpow_le_ball hd hφ₀_conv hY hsub₀ hDX_pos hρ₀_supp hρ₀_reg hq hη

/-! ### 3. Sharpness of the $\eta^\theta$ Exponent (Remark 2.3) -/

/-- Sharpness potential $\phi(x) = |x_1|$ (`body.tex:312`, Remark 2.3). -/
def sharpRegPotential (d : ℕ) [NeZero d] (x : EuclideanSpace ℝ (Fin d)) : ℝ := |x 0|

/-- Definitional unfolding of `sharpRegPotential`. -/
theorem sharpRegPotential_def (d : ℕ) [NeZero d] (x : EuclideanSpace ℝ (Fin d)) :
    sharpRegPotential d x = |x 0| := by rfl

/-- Coordinate evaluation of `sharpRegPotential`. -/
@[simp]
theorem sharpRegPotential_apply (d : ℕ) [NeZero d] (x : EuclideanSpace ℝ (Fin d)) :
    sharpRegPotential d x = |x 0| := by rfl

/-- Sharpness probability law $\rho(dx) = \theta 2^{-d} |x_1|^{\theta - 1}
\mathbf{1}_{[-1, 1]^d}(x)\,dx$ (`body.tex:312`, Remark 2.3). -/
def sharpRegMeasure (d : ℕ) [NeZero d] (θ : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (volume.restrict {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1}).withDensity
    (fun x ↦ ENNReal.ofReal ((θ / 2 ^ d) * |x 0| ^ (θ - 1)))

/-- Definitional unfolding of `sharpRegMeasure`. -/
theorem sharpRegMeasure_def (d : ℕ) [NeZero d] (θ : ℝ) :
    sharpRegMeasure d θ =
      (volume.restrict {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1}).withDensity
        (fun x ↦ ENNReal.ofReal ((θ / 2 ^ d) * |x 0| ^ (θ - 1))) := by rfl

/-- Global convexity of `sharpRegPotential d` (`x ↦ |x 0|`). -/
theorem convexOn_sharpRegPotential (d : ℕ) [NeZero d] :
    ConvexOn ℝ Set.univ (sharpRegPotential d) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [sharpRegPotential_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])

private lemma measurableSet_pi_box {d : ℕ} {A : Fin d → Set ℝ} (hA : ∀ i, MeasurableSet (A i)) :
    MeasurableSet {x : Euc d | ∀ i, x i ∈ A i} := by
  rw [show {x : Euc d | ∀ i, x i ∈ A i} = ⋂ i : Fin d, (fun x : Euc d ↦ x i) ⁻¹' A i by ext; simp]
  exact MeasurableSet.iInter fun i ↦ (hA i).preimage (PiLp.continuous_apply 2 _ i).measurable

private lemma isBounded_sharpCube (d : ℕ) :
    Bornology.IsBounded {x : Euc d | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1} := by
  refine Metric.isBounded_closedBall (x := (0 : Euc d)) (r := d) |>.subset fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]; refine (euclidean_norm_le_sum_abs_inner x).trans ?_
  refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun i _ ↦ ?_).trans_eq (by simp)
  rw [show ⟪EuclideanSpace.single i (1 : ℝ), x⟫ = x i by simp [PiLp.inner_apply], abs_le]
  exact hx i

private lemma lintegral_Icc_abs_rpow {θ r : ℝ} (hθ : 0 < θ) (hr : 0 < r) :
    ∫⁻ t in Set.Icc (-r) r, ENNReal.ofReal ((θ / 2) * |t| ^ (θ - 1)) ∂volume =
      ENNReal.ofReal (r ^ θ) := by
  have hint_Ioc : IntegrableOn (fun t : ℝ ↦ (θ / 2) * t ^ (θ - 1)) (Set.Ioc 0 r) volume :=
    ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := r)
      (by linarith : -1 < θ - 1)).1).const_mul (θ / 2)
  have hnn_Ioc : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 r)] fun t : ℝ ↦ (θ / 2) * t ^ (θ - 1) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ ht ↦
      mul_nonneg (by positivity) (Real.rpow_nonneg ht.1.le _)
  have hpos_half : ∫⁻ t in Set.Ioc 0 r, ENNReal.ofReal ((θ / 2) * |t| ^ (θ - 1)) ∂volume =
      ENNReal.ofReal (r ^ θ / 2) := by
    have hcongr : ∫⁻ t in Set.Ioc 0 r, ENNReal.ofReal ((θ / 2) * |t| ^ (θ - 1)) ∂volume =
        ∫⁻ t in Set.Ioc 0 r, ENNReal.ofReal ((θ / 2) * t ^ (θ - 1)) ∂volume :=
      setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by simp [abs_of_pos ht.1]
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_Ioc hnn_Ioc,
      ← intervalIntegral.integral_of_le hr.le, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : -1 < θ - 1)), sub_add_cancel, Real.zero_rpow hθ.ne',
      sub_zero]
    congr 1; field_simp [hθ.ne']
  let g : ℝ → ℝ≥0∞ := (Set.Ioc 0 r).indicator fun t ↦ ENNReal.ofReal ((θ / 2) * |t| ^ (θ - 1))
  have hg_meas : Measurable g := (ENNReal.measurable_ofReal.comp
    (measurable_const.mul (continuous_abs.measurable.pow_const _))).indicator measurableSet_Ioc
  have hae_ne : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by rw [ae_iff]; simp
  rw [← lintegral_indicator measurableSet_Icc]
  have hae_sum : ((Set.Icc (-r) r).indicator fun t ↦ ENNReal.ofReal ((θ / 2) * |t| ^ (θ - 1)))
      =ᵐ[volume] fun t ↦ g t + g (-t) := by
    filter_upwards [hae_ne] with t ht
    rcases lt_or_gt_of_ne ht with hlt | hgt
    · have hnot : t ∉ Set.Ioc 0 r := fun h ↦ hlt.not_ge h.1.le
      by_cases hle : -r ≤ t
      · simp [g, show t ∈ Set.Icc (-r) r from ⟨hle, hlt.le.trans hr.le⟩, hnot,
          show -t ∈ Set.Ioc 0 r from ⟨neg_pos.mpr hlt, neg_le.mp hle⟩]
      · simp [g, show t ∉ Set.Icc (-r) r from fun h ↦ hle h.1, hnot,
          show -t ∉ Set.Ioc 0 r from fun h ↦ hle (neg_le.mp h.2)]
    · have hnot_neg : -t ∉ Set.Ioc 0 r := fun h ↦ (neg_pos.mp h.1).not_gt hgt
      by_cases hle : t ≤ r
      · simp [g, show t ∈ Set.Icc (-r) r from ⟨(neg_lt_zero.mpr hr).le.trans hgt.le, hle⟩,
          show t ∈ Set.Ioc 0 r from ⟨hgt, hle⟩, hnot_neg]
      · simp [g, show t ∉ Set.Icc (-r) r from fun h ↦ hle h.2,
          show t ∉ Set.Ioc 0 r from fun h ↦ hle h.2, hnot_neg]
  have hneg_eq := (Measure.measurePreserving_neg (volume : Measure ℝ)).lintegral_comp hg_meas
  have hpos_g : (∫⁻ t, g t ∂volume) = ENNReal.ofReal (r ^ θ / 2) := by
    dsimp [g]; rw [lintegral_indicator measurableSet_Ioc, hpos_half]
  rw [lintegral_congr_ae hae_sum, lintegral_add_left hg_meas, hneg_eq, hpos_g,
    ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

private lemma lintegral_Ioo_abs_rpow_le {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (c : ℝ)
    {r : ℝ} (hr : 0 < r) :
    ∫⁻ t in Set.Ioo (c - r) (c + r), ENNReal.ofReal ((θ / 2) * |t| ^ (θ - 1)) ∂volume ≤
      ENNReal.ofReal (2 * r ^ θ) := by
  let f₁ : ℝ → ℝ≥0∞ := (Set.Icc (-r) r).indicator fun t ↦ ENNReal.ofReal ((θ / 2) * |t| ^ (θ - 1))
  let f₂ : ℝ → ℝ≥0∞ := (Set.Ioo (c - r) (c + r)).indicator fun _ ↦
    ENNReal.ofReal ((θ / 2) * r ^ (θ - 1))
  have hf₁_meas : Measurable f₁ := (ENNReal.measurable_ofReal.comp
    (measurable_const.mul (continuous_abs.measurable.pow_const _))).indicator measurableSet_Icc
  rw [← lintegral_indicator measurableSet_Ioo]
  have hpt : ∀ t : ℝ, (Set.Ioo (c - r) (c + r)).indicator
      (fun t ↦ ENNReal.ofReal ((θ / 2) * |t| ^ (θ - 1))) t ≤ f₁ t + f₂ t := fun t ↦ by
    by_cases ht : t ∈ Set.Ioo (c - r) (c + r)
    · rw [Set.indicator_of_mem ht]
      by_cases habs : |t| ≤ r
      · exact le_self_add.trans' (by simp [f₁, abs_le.mp habs])
      · push Not at habs
        have hrpow_le := Real.rpow_le_rpow_of_nonpos hr habs.le (by linarith : θ - 1 ≤ 0)
        refine (?_ : ENNReal.ofReal ((θ / 2) * |t| ^ (θ - 1)) ≤ f₂ t).trans le_add_self
        dsimp only [f₂]; rw [Set.indicator_of_mem ht]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hrpow_le (by positivity))
    · simp [ht]
  have hvol_Ioo : volume (Set.Ioo (c - r) (c + r)) = ENNReal.ofReal (2 * r) := by
    rw [Real.volume_Ioo]; congr 1; ring
  have hrpow_mul : (θ / 2) * r ^ (θ - 1) * (2 * r) = θ * r ^ θ := by
    have hr1 : r ^ (θ - 1) * r = r ^ θ := by
      conv_rhs => rw [show θ = (θ - 1) + 1 by ring, Real.rpow_add hr, Real.rpow_one]
    linear_combination θ * hr1
  calc ∫⁻ t, (Set.Ioo (c - r) (c + r)).indicator
        (fun t ↦ ENNReal.ofReal ((θ / 2) * |t| ^ (θ - 1))) t ∂volume
      ≤ (∫⁻ t, f₁ t ∂volume) + ∫⁻ t, f₂ t ∂volume :=
        (lintegral_mono hpt).trans_eq (lintegral_add_left hf₁_meas _)
    _ = ENNReal.ofReal (r ^ θ) + ENNReal.ofReal (θ * r ^ θ) := by
        dsimp [f₁, f₂]; rw [lintegral_indicator measurableSet_Icc, lintegral_Icc_abs_rpow hθ hr,
          lintegral_indicator measurableSet_Ioo, setLIntegral_const, hvol_Ioo,
          ← ENNReal.ofReal_mul (by positivity), hrpow_mul]
    _ ≤ ENNReal.ofReal (2 * r ^ θ) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [Real.rpow_pos_of_pos hr θ])

private lemma sharpRegMeasure_pi_eq {d : ℕ} [NeZero d] {θ : ℝ} (hθ : 0 ≤ θ)
    {A : Fin d → Set ℝ} (hA : ∀ i, MeasurableSet (A i)) :
    sharpRegMeasure d θ {x : Euc d | ∀ i, x i ∈ A i} =
      (∫⁻ t in A 0 ∩ Set.Icc (-1) 1, ENNReal.ofReal ((θ / 2) * |t| ^ (θ - 1)) ∂volume) *
        ∏ i ∈ Finset.univ.erase (0 : Fin d),
          (ENNReal.ofReal (1 / 2) * volume (A i ∩ Set.Icc (-1) 1)) := by
  let C : Set (Euc d) := {x | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1}
  let B : Set (Euc d) := {x | ∀ i, x i ∈ A i}
  have hC_meas : MeasurableSet C := measurableSet_pi_box fun _ ↦ measurableSet_Icc
  have hB_meas : MeasurableSet B := measurableSet_pi_box hA
  change sharpRegMeasure d θ B = _; rw [sharpRegMeasure_def]
  change (volume.restrict C).withDensity
      (fun x ↦ ENNReal.ofReal ((θ / 2 ^ d) * |x 0| ^ (θ - 1))) B = _
  rw [withDensity_apply _ hB_meas, Measure.restrict_restrict hB_meas,
    ← lintegral_indicator (hB_meas.inter hC_meas),
    ← (PiLp.volume_preserving_toLp (ι := Fin d)).lintegral_comp_emb
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  let f : Fin d → ℝ → ℝ≥0∞ := fun i t ↦ (A i ∩ Set.Icc (-1) 1).indicator (fun t ↦
    if i = 0 then ENNReal.ofReal ((θ / 2) * |t| ^ (θ - 1)) else ENNReal.ofReal (1 / 2)) t
  have hf_meas : ∀ i, Measurable (f i) := fun i ↦ by
    refine Measurable.indicator ?_ ((hA i).inter measurableSet_Icc)
    by_cases hi : i = 0 <;> simp only [hi, ↓reduceIte]
    exacts [ENNReal.measurable_ofReal.comp
      (measurable_const.mul (continuous_abs.measurable.pow_const _)), measurable_const]
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hfn_eq : ∀ y : Fin d → ℝ,
      (B ∩ C).indicator (fun x : Euc d ↦ ENNReal.ofReal ((θ / 2 ^ d) * |x 0| ^ (θ - 1)))
        (WithLp.toLp 2 y) = ∏ i : Fin d, f i (y i) := fun y ↦ by
    by_cases hy : ∀ i, y i ∈ A i ∩ Set.Icc (-1) 1
    · have hmem : WithLp.toLp 2 y ∈ B ∩ C := ⟨fun i ↦ (hy i).1, fun i ↦ (hy i).2⟩
      rw [Set.indicator_of_mem hmem, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ 0)]
      have hf0 : f 0 (y 0) = ENNReal.ofReal ((θ / 2) * |y 0| ^ (θ - 1)) := by simp [f, hy 0]
      have hprod_rest : ∏ i ∈ Finset.univ.erase (0 : Fin d), f i (y i) =
          ENNReal.ofReal ((1 / 2 : ℝ) ^ (d - 1)) := by
        rw [Finset.prod_congr (g := fun _ ↦ ENNReal.ofReal (1 / 2)) rfl (fun i hi ↦ by
          simp only [f, Set.indicator_of_mem (hy i), Finset.ne_of_mem_erase hi, ↓reduceIte]),
          Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_fin,
          ENNReal.ofReal_pow (by positivity)]
      rw [hf0, hprod_rest, ← ENNReal.ofReal_mul (by positivity)]; congr 1
      have h2d : (2 : ℝ) * (2 : ℝ) ^ (d - 1) = (2 : ℝ) ^ d := by
        conv_rhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
      rw [one_div_pow]; field_simp; rw [← h2d]; ring
    · push Not at hy; rcases hy with ⟨i₀, hi₀⟩
      rw [Set.indicator_of_notMem (s := B ∩ C) (fun h ↦ hi₀ ⟨h.1 i₀, h.2 i₀⟩), eq_comm]
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)
  simp_rw [hfn_eq]
  change (∫⁻ y : Fin d → ℝ, ∏ i : Fin d, f i (y i) ∂Measure.pi fun _ ↦ volume) = _
  rw [TauCeti.lintegral_fintype_prod_eq_prod _ hf_meas,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin d))]
  congr 1
  · dsimp [f]; simp [lintegral_indicator ((hA 0).inter measurableSet_Icc)]
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    dsimp [f]; simp only [Finset.ne_of_mem_erase hi, ↓reduceIte,
      lintegral_indicator ((hA i).inter measurableSet_Icc), setLIntegral_const]

/-- `sharpRegMeasure d θ` ($\theta > 0$) is a probability measure supported on $[-1, 1]^d$. -/
theorem isSupportedProbOn_sharpRegMeasure {d : ℕ} [NeZero d] {θ : ℝ} (hθ : 0 < θ) :
    IsSupportedProbOn {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1}
      (sharpRegMeasure d θ) := by
  let C : Set (Euc d) := {x | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1}
  have hC_meas : MeasurableSet C := measurableSet_pi_box fun _ ↦ measurableSet_Icc
  have huniv : sharpRegMeasure d θ Set.univ = 1 := by
    rw [show (Set.univ : Set (Euc d)) = {x | ∀ i : Fin d, x i ∈ Set.univ} by ext x; simp,
      sharpRegMeasure_pi_eq hθ.le (fun _ ↦ MeasurableSet.univ)]
    simp only [Set.univ_inter]
    rw [lintegral_Icc_abs_rpow hθ zero_lt_one, Real.one_rpow, ENNReal.ofReal_one, one_mul]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity),
      show (1 / 2 : ℝ) * (1 - -1) = 1 by norm_num, ENNReal.ofReal_one]
  rw [isSupportedProbOn_iff]; refine ⟨⟨huniv⟩, ?_⟩
  change (volume.restrict C).withDensity
      (fun x ↦ ENNReal.ofReal ((θ / 2 ^ d) * |x 0| ^ (θ - 1))) Cᶜ = 0
  rw [withDensity_apply _ hC_meas.compl, Measure.restrict_restrict hC_meas.compl,
    Set.compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]

/-- `sharpRegMeasure d θ` ($\theta \in (0, 1]$) satisfies the upper Ahlfors condition
`IsUpperAhlforsMeasure 2 θ`. -/
theorem isUpperAhlforsMeasure_sharpRegMeasure {d : ℕ} [NeZero d] {θ : ℝ}
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    IsUpperAhlforsMeasure 2 θ (sharpRegMeasure d θ) := by
  have hsupp := isSupportedProbOn_sharpRegMeasure (d := d) hθ
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (NeZero.ne d)
  rw [isUpperAhlforsMeasure_iff]
  refine ⟨hsupp.isProbabilityMeasure, hsupp.hasFiniteMoment (isBounded_sharpCube d) 2,
    by positivity, hθ, hθ1, fun x η hη ↦ ?_⟩
  let A : Fin d → Set ℝ := fun i ↦ Set.Ioo (x i - η) (x i + η)
  have hsub : Metric.ball x η ⊆ {z : Euc d | ∀ i, z i ∈ A i} := fun z hz i ↦ by
    have hi := (PiLp.norm_apply_le (z - x) i).trans_lt
      (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
    rw [Real.norm_eq_abs, PiLp.sub_apply] at hi
    exact ⟨by linarith [(abs_lt.mp hi).1], by linarith [(abs_lt.mp hi).2]⟩
  calc sharpRegMeasure d θ (Metric.ball x η)
      ≤ (∫⁻ t in A 0 ∩ Set.Icc (-1) 1, ENNReal.ofReal ((θ / 2) * |t| ^ (θ - 1)) ∂volume) *
          ∏ i ∈ Finset.univ.erase (0 : Fin d),
            (ENNReal.ofReal (1 / 2) * volume (A i ∩ Set.Icc (-1) 1)) :=
        (measure_mono hsub).trans_eq (sharpRegMeasure_pi_eq hθ.le fun _ ↦ measurableSet_Ioo)
    _ ≤ ENNReal.ofReal (2 * η ^ θ) * ∏ _ ∈ Finset.univ.erase (0 : Fin d), ENNReal.ofReal η := by
        refine mul_le_mul' ((lintegral_mono_set Set.inter_subset_left).trans
          (lintegral_Ioo_abs_rpow_le hθ hθ1 (x 0) hη)) (Finset.prod_le_prod fun i _ ↦ ?_)
        refine (mul_le_mul_of_nonneg_left (measure_mono Set.inter_subset_left) zero_le).trans_eq ?_
        dsimp [A]; rw [Real.volume_Ioo, show x i + η - (x i - η) = 2 * η by ring,
          ← ENNReal.ofReal_mul (by positivity), show (1 / 2 : ℝ) * (2 * η) = η by ring]
    _ = ENNReal.ofReal (2 * η ^ ((d : ℝ) - 1 + θ)) := by
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_fin,
          ← ENNReal.ofReal_pow hη.le, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; rw [Real.rpow_add hη, show (d : ℝ) - 1 = ((d - 1 : ℕ) : ℝ) by
          rw [Nat.cast_sub hd1]; simp, Real.rpow_natCast]; ring

/-- **Exact local subgradient oscillation of `sharpRegPotential` (`body.tex:314-317`).**
For $\phi(x) = |x_1|$ and $\eta \ge 0$, $D_\eta\phi(x) = 2$ if $|x_1| \le \eta$ and $0$
otherwise. -/
theorem subgradOsc_sharpRegPotential {d : ℕ} [NeZero d] {η : ℝ} (hη : 0 ≤ η)
    (x : EuclideanSpace ℝ (Fin d)) :
    subgradOsc (sharpRegPotential d) η x = if |x 0| ≤ η then 2 else 0 := by
  let e₀ : Euc d := EuclideanSpace.single 0 1; have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_inner : ∀ v : Euc d, ⟪v, e₀⟫ = v 0 := fun v ↦ by simp [e₀, PiLp.inner_apply]
  have hsub_char : ∀ z y : Euc d,
      y ∈ TauCeti.subdifferential (innerₗ (Euc d)) (fun u ↦ (sharpRegPotential d u : EReal)) z →
      y = (y 0) • e₀ ∧ |y 0| ≤ 1 ∧ (0 < z 0 → y = e₀) ∧ (z 0 < 0 → y = -e₀) := fun z y hy ↦ by
    rw [TauCeti.mem_subdifferential_coe_iff (innerₗ (Euc d))] at hy
    have hy_all : ∀ u : Euc d, |z 0| + ⟪u - z, y⟫ ≤ |u 0| := fun u ↦ by
      simpa only [sharpRegPotential_apply, innerₗ_apply_apply] using hy u
    let w : Euc d := y - (y 0) • e₀; have hw0 : w 0 = 0 := by simp [w, e₀]
    have hzw : ‖w‖ ^ 2 ≤ 0 := by
      have htest := hy_all (z + w)
      rw [show (z + w) 0 = z 0 by simp [hw0], add_sub_cancel_left] at htest
      have hw_e0 : ⟪w, (y 0) • e₀⟫ = 0 := by rw [real_inner_smul_right, he₀_inner, hw0, mul_zero]
      have hwy : ⟪w, y⟫ = ‖w‖ ^ 2 := by
        conv_lhs => rw [show y = w + (y 0) • e₀ by simp [w]]
        rw [inner_add_right, real_inner_self_eq_norm_sq, hw_e0, add_zero]
      linarith
    have hy_eq : y = (y 0) • e₀ :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hzw (sq_nonneg ‖w‖))))
    have ht_ineq : ∀ t : ℝ, |z 0| + t * y 0 ≤ |z 0 + t| := fun t ↦ by
      have h := hy_all (z + t • e₀)
      rwa [show (z + t • e₀) 0 = z 0 + t by simp [e₀], add_sub_cancel_left, hy_eq,
        real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, he₀_norm,
        one_pow, mul_one] at h
    have hy0_abs : |y 0| ≤ 1 := by
      have hp := (ht_ineq 1).trans (abs_add_le (z 0) 1)
      have hm := (ht_ineq (-1)).trans (abs_add_le (z 0) (-1))
      norm_num at hp hm; exact abs_le.mpr ⟨by linarith, by linarith⟩
    refine ⟨hy_eq, hy0_abs, fun hz_pos ↦ ?_, fun hz_neg ↦ ?_⟩
    · have h0 := ht_ineq (-z 0); rw [add_neg_cancel, abs_zero, abs_of_pos hz_pos] at h0
      rw [hy_eq, le_antisymm (abs_le.mp hy0_abs).2 (by nlinarith), one_smul]
    · have h0 := ht_ineq (-z 0); rw [add_neg_cancel, abs_zero, abs_of_neg hz_neg] at h0
      rw [hy_eq, le_antisymm (by nlinarith) (abs_le.mp hy0_abs).1, neg_one_smul]
  have hmem_zero : ∀ {z : Euc d} (hz0 : z 0 = 0) {s : ℝ} (hs : |s| ≤ 1),
      s • e₀ ∈ TauCeti.subdifferential (innerₗ (Euc d))
        (fun u ↦ (sharpRegPotential d u : EReal)) z := fun {z} hz0 {s} hs ↦ by
    rw [TauCeti.mem_subdifferential_coe_iff (innerₗ (Euc d))]; intro u
    simp only [sharpRegPotential_apply, hz0, abs_zero, zero_add, innerₗ_apply_apply,
      real_inner_smul_right, inner_sub_left, he₀_inner, mul_zero, sub_zero]
    exact (le_abs_self _).trans ((abs_mul s (u 0)).trans_le
      ((mul_le_mul_of_nonneg_right hs (abs_nonneg _)).trans_eq (one_mul _)))
  rw [subgradOsc_def]
  by_cases hx0 : |x 0| ≤ η
  · simp only [hx0, ↓reduceIte]; refine le_antisymm ?_ ?_
    · refine Metric.diam_le_of_forall_dist_le (by positivity) fun y₁ h₁ y₂ h₂ ↦ ?_
      obtain ⟨z₁, -, hy₁⟩ := (TauCeti.mem_subgradientImage_iff (innerₗ (Euc d))).mp h₁
      obtain ⟨z₂, -, hy₂⟩ := (TauCeti.mem_subgradientImage_iff (innerₗ (Euc d))).mp h₂
      rcases hsub_char z₁ y₁ hy₁ with ⟨hy₁_eq, hy₁_le, -, -⟩
      rcases hsub_char z₂ y₂ hy₂ with ⟨hy₂_eq, hy₂_le, -, -⟩
      have hn₁ : ‖y₁‖ = |y₁ 0| := by
        conv_lhs => rw [hy₁_eq]
        rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs]
      have hn₂ : ‖y₂‖ = |y₂ 0| := by
        conv_lhs => rw [hy₂_eq]
        rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs]
      exact (dist_eq_norm y₁ y₂ ▸ norm_sub_le y₁ y₂).trans (by linarith)
    · let z : Euc d := x - (x 0) • e₀; have hz0 : z 0 = 0 := by simp [z, e₀]
      have hz_ball : z ∈ Metric.closedBall x η := by
        rw [Metric.mem_closedBall, dist_eq_norm]; simpa [z, norm_smul, he₀_norm] using hx0
      have hp : e₀ ∈ TauCeti.subgradientImage (innerₗ (Euc d))
          (fun u ↦ (sharpRegPotential d u : EReal)) (Metric.closedBall x η) :=
        (TauCeti.mem_subgradientImage_iff (innerₗ (Euc d))).mpr
          ⟨z, hz_ball, by simpa using hmem_zero hz0 (s := 1) (by norm_num)⟩
      have hm : -e₀ ∈ TauCeti.subgradientImage (innerₗ (Euc d))
          (fun u ↦ (sharpRegPotential d u : EReal)) (Metric.closedBall x η) :=
        (TauCeti.mem_subgradientImage_iff (innerₗ (Euc d))).mpr
          ⟨z, hz_ball, by simpa using hmem_zero hz0 (s := -1) (by norm_num)⟩
      have hbdd := (TauCeti.isCompact_subgradientImage
        (convex_epigraph_coe (convexOn_sharpRegPotential d)) (fun _ ↦ EReal.coe_ne_bot _)
        (isCompact_closedBall x η) (by simp)).isBounded
      have hdist : dist e₀ (-e₀) = 2 := by
        rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ e₀, norm_smul, he₀_norm]; norm_num
      exact hdist ▸ Metric.dist_le_diam_of_mem hbdd hp hm
  · simp only [hx0, ↓reduceIte]; push Not at hx0
    refine le_antisymm (Metric.diam_le_of_forall_dist_le le_rfl fun y₁ h₁ y₂ h₂ ↦ ?_)
      Metric.diam_nonneg
    obtain ⟨z₁, hz₁, hy₁⟩ := (TauCeti.mem_subgradientImage_iff (innerₗ (Euc d))).mp h₁
    obtain ⟨z₂, hz₂, hy₂⟩ := (TauCeti.mem_subgradientImage_iff (innerₗ (Euc d))).mp h₂
    have hz₁_d : |z₁ 0 - x 0| ≤ η := (PiLp.norm_apply_le (z₁ - x) 0).trans
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz₁)
    have hz₂_d : |z₂ 0 - x 0| ≤ η := (PiLp.norm_apply_le (z₂ - x) 0).trans
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz₂)
    rcases lt_or_gt_of_ne (fun h : x 0 = 0 ↦ by simp [h] at hx0; linarith) with hx_neg | hx_pos
    · have hx_lt : x 0 < -η := by rw [abs_of_neg hx_neg] at hx0; linarith
      rw [(hsub_char z₁ y₁ hy₁).2.2.2 (by linarith [(abs_le.mp hz₁_d).2]),
        (hsub_char z₂ y₂ hy₂).2.2.2 (by linarith [(abs_le.mp hz₂_d).2])]; simp
    · have hx_gt : η < x 0 := by rwa [abs_of_pos hx_pos] at hx0
      rw [(hsub_char z₁ y₁ hy₁).2.2.1 (by linarith [(abs_le.mp hz₁_d).1]),
        (hsub_char z₂ y₂ hy₂).2.2.1 (by linarith [(abs_le.mp hz₂_d).1])]; simp

/-- **Sharpness of the $\eta^\theta$ exponent (`body.tex:321`, Remark 2.3).**
For $\theta > 0$, $q \ge 1$, and $\eta \in (0, 1]$,
$\int D_\eta\phi(x)^q\,d\rho(x) = 2^q \eta^\theta$. -/
theorem integral_subgradOsc_sharpRegPotential {d : ℕ} [NeZero d] {θ : ℝ} (hθ : 0 < θ)
    {q : ℝ} (hq : 1 ≤ q) {η : ℝ} (hη : η ∈ Set.Ioc 0 1) :
    ∫ x, subgradOsc (sharpRegPotential d) η x ^ q ∂(sharpRegMeasure d θ) =
      (2 : ℝ) ^ q * η ^ θ := by
  have _ := (isSupportedProbOn_sharpRegMeasure (d := d) hθ).isProbabilityMeasure
  rcases hη with ⟨hη0, hη1⟩; have hq_pos : 0 < q := zero_lt_one.trans_le hq
  let A : Fin d → Set ℝ := fun i ↦ if i = 0 then Set.Icc (-η) η else Set.univ
  have hA_meas : ∀ i, MeasurableSet (A i) := fun i ↦ by
    dsimp [A]; split_ifs <;> [exact measurableSet_Icc; exact MeasurableSet.univ]
  let S : Set (Euc d) := {x | ∀ i, x i ∈ A i}
  have hfn : (fun x : Euc d ↦ subgradOsc (sharpRegPotential d) η x ^ q) =
      S.indicator fun _ ↦ (2 : ℝ) ^ q := by
    ext x
    have hmem_iff : x ∈ S ↔ |x 0| ≤ η := by
      simp only [S, A, Set.mem_ofPred_eq]
      refine ⟨fun h ↦ abs_le.mpr (by simpa using h 0), fun hx i ↦ ?_⟩
      by_cases hi : i = 0; · subst hi; simpa using abs_le.mp hx
      · simp [hi]
    rw [subgradOsc_sharpRegPotential hη0.le x]
    by_cases hx : |x 0| ≤ η <;> simp [hx, hmem_iff, Real.zero_rpow hq_pos.ne']
  have hmeas_S : sharpRegMeasure d θ S = ENNReal.ofReal (η ^ θ) := by
    rw [sharpRegMeasure_pi_eq hθ.le hA_meas,
      show A 0 ∩ Set.Icc (-1) 1 = Set.Icc (-η) η from
        Set.inter_eq_left.mpr (Set.Icc_subset_Icc (by linarith) hη1),
      lintegral_Icc_abs_rpow hθ hη0]
    suffices h1 : ∏ i ∈ Finset.univ.erase (0 : Fin d),
        (ENNReal.ofReal (1 / 2) * volume (A i ∩ Set.Icc (-1) 1)) = 1 by rw [h1, mul_one]
    refine Finset.prod_eq_one fun i hi ↦ ?_
    simp only [A, Finset.ne_of_mem_erase hi, ↓reduceIte, Set.univ_inter]
    rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity),
      show (1 / 2 : ℝ) * (1 - -1) = 1 by norm_num, ENNReal.ofReal_one]
  rw [hfn, integral_indicator (measurableSet_pi_box hA_meas), setIntegral_const, smul_eq_mul,
    measureReal_def, hmeas_S, ENNReal.toReal_ofReal (Real.rpow_nonneg hη0.le _), mul_comm]

end Papers.arxiv_2609_35574
