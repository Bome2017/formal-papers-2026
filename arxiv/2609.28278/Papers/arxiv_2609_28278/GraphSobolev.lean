module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Wu, "The Naito--Okuda--Ouyang Biconcave
   Red Blood Cell Profile as a Finite-Energy Unbranched Weak Immersion with Point-Force
   Residues", arXiv:2609.28278, https://arxiv.org/abs/2609.28278. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_28278.GraphHessian
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv

/-!
# Polar Integrability and Sobolev `W^{2,p}` Membership of the NOO Graph

Formalization of the Sobolev `W^{2,p}` membership in Section 3.1.1 (`\label{sec:regularity}`,
lines 390–395) of Hao Wu, *The Naito--Okuda--Ouyang Biconcave Red Blood Cell Profile as a
Finite-Energy Unbranched Weak Immersion with Point-Force Residues*
(`JCP_rev10b-3-2-2.tex`, `arXiv:2609.28278`).

## Main declarations

- **2D polar reduction and log-power integrability (`\eqref{eq:logintegrable}`)**:
  `integrableOn_and_integral_radial_ball`, `integrableOn_ball_one_add_abs_log_rpow`.
- **Weak second derivatives and `W^{2,p}(Ω)` membership (`1 ≤ p < ∞`)**:
  `memLp_hessian_nooCartesianHeight`, `hasWeakLineDerivOn_fderiv_nooCartesianHeight`,
  `exists_wkp_nooCartesianHeight`, `exists_wkp_nooGraphImmersion_coord`.

## Source correspondence

- Section 3.1.1 (`lines 390–395`): `\eqref{eq:logintegrable}` and `u, X ∈ W^{2,p}` for all
  finite `1 ≤ p < ∞`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_28278

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### 2D polar integration and log-power integrability -/

private noncomputable def prodToPlane2GR (p : ℝ × ℝ) : Plane2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![p.1, p.2]

private noncomputable def prodToPlane2ME_GR : ℝ × ℝ ≃ᵐ Plane2 :=
  (@MeasurableEquiv.finTwoArrow ℝ _).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private lemma prodToPlane2GR_eq_me (p : ℝ × ℝ) : prodToPlane2GR p = prodToPlane2ME_GR p := by
  ext i
  fin_cases i <;> rfl

private lemma volume_preserving_prodToPlane2GR :
    MeasurePreserving prodToPlane2ME_GR volume volume :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm

private lemma norm_prodToPlane2GR_sq (p : ℝ × ℝ) :
    ‖prodToPlane2GR p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  simp [prodToPlane2GR, sq]

private lemma norm_prodToPlane2GR_polarCoord_symm {r θ : ℝ} (hr : 0 < r) :
    ‖prodToPlane2GR (polarCoord.symm (r, θ))‖ = r := by
  have hsq : ‖prodToPlane2GR (polarCoord.symm (r, θ))‖ ^ 2 = r ^ 2 := by
    rw [norm_prodToPlane2GR_sq, polarCoord_symm_apply]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  nlinarith [norm_nonneg (prodToPlane2GR (polarCoord.symm (r, θ)))]

private lemma mem_ball_prodToPlane2GR_polarCoord_symm {r θ ε : ℝ} (hr : 0 < r) (_hε : 0 ≤ ε) :
    prodToPlane2GR (polarCoord.symm (r, θ)) ∈ Metric.ball (0 : Plane2) ε ↔ r < ε := by
  rw [Metric.mem_ball, dist_zero_right, norm_prodToPlane2GR_polarCoord_symm hr]

/-- Polar coordinate reduction on a planar disk: for a radial function `f : ℝ → ℝ` such that
`r ↦ r * f r` is interval integrable on `[0, ε]`, `x ↦ f ‖x‖` is integrable on `Metric.ball 0 ε`
and `∫ x in Metric.ball 0 ε, f ‖x‖ = 2π ∫₀^ε r f(r) dr`. -/
theorem integrableOn_and_integral_radial_ball {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable (fun x : Plane2 ↦ f ‖x‖) (volume.restrict (Metric.ball 0 ε)))
    (hf_int : IntervalIntegrable (fun r : ℝ ↦ r * f r) volume 0 ε) :
    IntegrableOn (fun x : Plane2 ↦ f ‖x‖) (Metric.ball (0 : Plane2) ε) ∧
      ∫ x in Metric.ball (0 : Plane2) ε, f ‖x‖ =
        2 * Real.pi * ∫ r in (0 : ℝ)..ε, r * f r := by
  classical
  let g : ℝ × ℝ → ℝ := fun p ↦
    if prodToPlane2GR p ∈ Metric.ball (0 : Plane2) ε then f ‖prodToPlane2GR p‖ else 0
  have hint_Ioo : IntegrableOn (fun r : ℝ ↦ r * f r) (Ioo 0 ε) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hε.le).mp hf_int
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioo (-Real.pi) Real.pi) :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hprod_int : IntegrableOn (fun q : ℝ × ℝ ↦ q.1 * f q.1) (Ioo 0 ε ×ˢ Ioo (-Real.pi) Real.pi) :=
    by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    simpa [mul_one] using (hint_Ioo.mul_prod hconst_int)
  have htarget_int : IntegrableOn (fun q : ℝ × ℝ ↦ q.1 • g (polarCoord.symm q))
      polarCoord.target := by
    rw [polarCoord_target]
    let H : ℝ × ℝ → ℝ := fun q ↦
      (Ioo 0 ε ×ˢ Ioo (-Real.pi) Real.pi).indicator (fun q ↦ q.1 * f q.1) q
    have hH_int : IntegrableOn H (Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi) :=
      ((integrable_indicator_iff (measurableSet_Ioo.prod measurableSet_Ioo)).mpr
        hprod_int).integrableOn
    refine hH_int.congr_fun (fun q hq ↦ ?_) (measurableSet_Ioi.prod measurableSet_Ioo)
    by_cases hqr : q.1 < ε
    · have hmem : q ∈ Ioo 0 ε ×ˢ Ioo (-Real.pi) Real.pi := ⟨⟨hq.1, hqr⟩, hq.2⟩
      have hmb : prodToPlane2GR (polarCoord.symm q) ∈ Metric.ball (0 : Plane2) ε :=
        (mem_ball_prodToPlane2GR_polarCoord_symm hq.1 hε.le).mpr hqr
      dsimp only [H, g]
      rw [Set.indicator_of_mem hmem]
      simp only [hmb, ↓reduceIte, norm_prodToPlane2GR_polarCoord_symm hq.1, smul_eq_mul]
    · have hnmem : q ∉ Ioo 0 ε ×ˢ Ioo (-Real.pi) Real.pi := fun hm ↦ hqr hm.1.2
      have hnmb : prodToPlane2GR (polarCoord.symm q) ∉ Metric.ball (0 : Plane2) ε := by
        rw [mem_ball_prodToPlane2GR_polarCoord_symm hq.1 hε.le]
        exact hqr
      dsimp only [H, g]
      rw [Set.indicator_of_notMem hnmem]
      simp only [hnmb, ↓reduceIte, smul_zero]
  have hg_meas : AEStronglyMeasurable g volume := by
    let F : Plane2 → ℝ := (Metric.ball (0 : Plane2) ε).indicator (fun x ↦ f ‖x‖)
    have hF : AEStronglyMeasurable F volume :=
      (aestronglyMeasurable_indicator_iff Metric.isOpen_ball.measurableSet).mpr hf_meas
    have heq_g : g = F ∘ prodToPlane2ME_GR := by
      ext p
      rw [Function.comp_apply, ← prodToPlane2GR_eq_me]
      dsimp only [g, F]
      by_cases hp : prodToPlane2GR p ∈ Metric.ball (0 : Plane2) ε
      · rw [Set.indicator_of_mem hp]; simp only [hp, ↓reduceIte]
      · rw [Set.indicator_of_notMem hp]; simp only [hp, ↓reduceIte]
    rw [heq_g]
    rw [← volume_preserving_prodToPlane2GR.map_eq] at hF
    exact hF.comp_measurable prodToPlane2ME_GR.measurable
  have hg_fin : HasFiniteIntegral g volume := by
    have hnorm_fin : HasFiniteIntegral (fun q : ℝ × ℝ ↦ q.1 • g (polarCoord.symm q))
        (volume.restrict polarCoord.target) := htarget_int.2
    rw [HasFiniteIntegral] at hnorm_fin ⊢
    rw [← lintegral_comp_polarCoord_symm (fun p ↦ ‖g p‖ₑ)]
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hnorm_fin
    filter_upwards [ae_restrict_mem polarCoord.open_target.measurableSet] with q hq
    rw [polarCoord_target] at hq
    simp only [smul_eq_mul, eNorm_mul, Real.eNorm_of_nonneg hq.1.le, le_refl]
  have hg_int : Integrable g volume := ⟨hg_meas, hg_fin⟩
  have hF_int : IntegrableOn (fun x : Plane2 ↦ f ‖x‖) (Metric.ball (0 : Plane2) ε) := by
    rw [← integrable_indicator_iff Metric.isOpen_ball.measurableSet]
    refine (volume_preserving_prodToPlane2GR.integrable_comp_emb
      prodToPlane2ME_GR.measurableEmbedding).mp ?_
    refine hg_int.congr (ae_of_all _ fun p ↦ ?_)
    dsimp [g]
    rw [← prodToPlane2GR_eq_me]
    by_cases hp : prodToPlane2GR p ∈ Metric.ball (0 : Plane2) ε <;> simp [hp]
  refine ⟨hF_int, ?_⟩
  have h1 : ∫ x in Metric.ball (0 : Plane2) ε, f ‖x‖ = ∫ p : ℝ × ℝ, g p := by
    rw [← integral_indicator Metric.isOpen_ball.measurableSet,
      ← volume_preserving_prodToPlane2GR.integral_comp']
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp [g]
    rw [← prodToPlane2GR_eq_me]
    by_cases hp : prodToPlane2GR p ∈ Metric.ball (0 : Plane2) ε <;> simp [hp]
  rw [h1, ← integral_comp_polarCoord_symm g, polarCoord_target]
  have hset : ∫ q in Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi, q.1 • g (polarCoord.symm q) =
      ∫ q in Ioo 0 ε ×ˢ Ioo (-Real.pi) Real.pi, q.1 * f q.1 := by
    let H : ℝ × ℝ → ℝ := fun q ↦
      (Ioo 0 ε ×ˢ Ioo (-Real.pi) Real.pi).indicator (fun q ↦ q.1 * f q.1) q
    calc ∫ q in Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi, q.1 • g (polarCoord.symm q)
        = ∫ q in Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi, H q := by
          refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun q hq ↦ ?_
          by_cases hqr : q.1 < ε
          · have hmem : q ∈ Ioo 0 ε ×ˢ Ioo (-Real.pi) Real.pi := ⟨⟨hq.1, hqr⟩, hq.2⟩
            have hmb : prodToPlane2GR (polarCoord.symm q) ∈ Metric.ball (0 : Plane2) ε :=
              (mem_ball_prodToPlane2GR_polarCoord_symm hq.1 hε.le).mpr hqr
            dsimp only [H, g]
            rw [Set.indicator_of_mem hmem]
            simp only [hmb, ↓reduceIte, norm_prodToPlane2GR_polarCoord_symm hq.1, smul_eq_mul]
          · have hnmem : q ∉ Ioo 0 ε ×ˢ Ioo (-Real.pi) Real.pi := fun hm ↦ hqr hm.1.2
            have hnmb : prodToPlane2GR (polarCoord.symm q) ∉ Metric.ball (0 : Plane2) ε := by
              rw [mem_ball_prodToPlane2GR_polarCoord_symm hq.1 hε.le]
              exact hqr
            dsimp only [H, g]
            rw [Set.indicator_of_notMem hnmem]
            simp only [hnmb, ↓reduceIte, smul_zero]
      _ = ∫ q, H q := by
          refine setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq ↦ ?_
          have hnm : q ∉ Ioo 0 ε ×ˢ Ioo (-Real.pi) Real.pi := fun hm ↦ hq ⟨hm.1.1, hm.2⟩
          simp [H, hnm]
      _ = ∫ q in Ioo 0 ε ×ˢ Ioo (-Real.pi) Real.pi, q.1 * f q.1 :=
          integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)
  rw [hset, Measure.volume_eq_prod, setIntegral_prod _ hprod_int]
  have hinner : ∀ r : ℝ,
      (∫ _θ in Ioo (-Real.pi) Real.pi, r * f r) = (2 * Real.pi) * (r * f r) := fun r ↦ by
    rw [setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
    ring
  simp_rw [hinner, integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hε.le]

/-- 2D logarithmic-power integrability on planar disks (`\eqref{eq:logintegrable}`, line 391):
`x ↦ (1 + |log ‖x‖|)^q` is integrable on `Metric.ball 0 r₀` for all `r₀ > 0` and `q ≥ 0`. -/
theorem integrableOn_ball_one_add_abs_log_rpow {r₀ q : ℝ} (hr₀ : 0 < r₀) (hq : 0 ≤ q) :
    IntegrableOn (fun x : Plane2 ↦ (1 + |Real.log ‖x‖|) ^ q) (Metric.ball (0 : Plane2) r₀) := by
  have hcont_meas : Measurable (fun x : Plane2 ↦ (1 + |Real.log ‖x‖|) ^ q) :=
    (measurable_const.add (continuous_abs.measurable.comp
      (Real.measurable_log.comp measurable_norm))).pow_const q
  exact (integrableOn_and_integral_radial_ball hr₀ hcont_meas.aestronglyMeasurable
    (intervalIntegrable_mul_one_add_abs_log_rpow hq hr₀)).1

/-! ### `L^p` Hessian integrability and `W^{2,p}` membership -/

/-- For every finite `p ≥ 1` and `0 < r₀ < R`, each second partial derivative of
`nooCartesianHeight c₀ ρB z₀` lies in `Lᵖ(Metric.ball 0 r₀)`. -/
theorem memLp_hessian_nooCartesianHeight {c₀ ρB z₀ R r₀ : ℝ} (hρB : 0 < ρB) (hr₀ : 0 < r₀)
    (hr₀R : r₀ < R) (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) {p : ℝ≥0} (hp : 1 ≤ p)
    (i j : Fin 2) :
    MemLp
      (fun x : Plane2 ↦
        if x = 0 then 0
        else fderiv ℝ (fun y : Plane2 ↦ fderiv ℝ (nooCartesianHeight c₀ ρB z₀) y (planeBasisVec j))
          x (planeBasisVec i))
      (p : ℝ≥0∞) (volume.restrict (Metric.ball (0 : Plane2) r₀)) := by
  obtain ⟨C, hC_nn, hC_bd⟩ := exists_bound_hessian_nooCartesianHeight (z₀ := z₀) hρB hr₀ hr₀R hq
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hp)
  have hlog_int := integrableOn_ball_one_add_abs_log_rpow hr₀ hp_pos.le
  have hdom : MemLp (fun x : Plane2 ↦ C * (1 + |Real.log ‖x‖|)) (p : ℝ≥0∞)
      (volume.restrict (Metric.ball (0 : Plane2) r₀)) := by
    have h1 : MemLp (fun x : Plane2 ↦ 1 + |Real.log ‖x‖|) (p : ℝ≥0∞)
        (volume.restrict (Metric.ball (0 : Plane2) r₀)) := by
      have hae : AEStronglyMeasurable (fun x : Plane2 ↦ 1 + |Real.log ‖x‖|)
          (volume.restrict (Metric.ball (0 : Plane2) r₀)) :=
        (measurable_const.add (continuous_abs.measurable.comp
          (Real.measurable_log.comp measurable_norm))).aestronglyMeasurable
      have hp0 : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hp).ne'
      rw [← integrable_norm_rpow_iff hae hp0 ENNReal.coe_ne_top]
      refine hlog_int.congr_fun (fun x _ ↦ ?_) Metric.isOpen_ball.measurableSet
      rw [Real.norm_of_nonneg (by positivity), ENNReal.coe_toReal]
    exact h1.const_mul C
  have hmeas : AEStronglyMeasurable
      (fun x : Plane2 ↦
        if x = 0 then 0
        else fderiv ℝ (fun y : Plane2 ↦ fderiv ℝ (nooCartesianHeight c₀ ρB z₀) y (planeBasisVec j))
          x (planeBasisVec i))
      (volume.restrict (Metric.ball (0 : Plane2) r₀)) := by
    have hcont_punc : ContinuousOn
        (fun x : Plane2 ↦
          fderiv ℝ (fun y : Plane2 ↦ fderiv ℝ (nooCartesianHeight c₀ ρB z₀) y (planeBasisVec j))
            x (planeBasisVec i))
        {y : Plane2 | 0 < ‖y‖ ∧ ‖y‖ < R} := by
      have hopen_p : IsOpen {y : Plane2 | 0 < ‖y‖ ∧ ‖y‖ < R} :=
        (isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)
      have hcd2 := contDiffOn_nooCartesianHeight (c₀ := c₀) (ρB := ρB) (z₀ := z₀) hρB hq 2
      intro y hy
      have h1 : ContDiffAt ℝ 1 (fderiv ℝ (nooCartesianHeight c₀ ρB z₀)) y :=
        (hcd2.contDiffAt (hopen_p.mem_nhds hy)).fderiv_right (by norm_num)
      have h2 : ContDiffAt ℝ 0
          (fderiv ℝ (fun z : Plane2 ↦
            fderiv ℝ (nooCartesianHeight c₀ ρB z₀) z (planeBasisVec j))) y :=
        (h1.clm_apply contDiffAt_const).fderiv_right (by norm_num)
      exact (h2.continuousAt.clm_apply continuousAt_const).continuousWithinAt
    have hopen_punc_ball : IsOpen (Metric.ball (0 : Plane2) r₀ \ {0}) :=
      Metric.isOpen_ball.sdiff isClosed_singleton
    have hcont_ball : ContinuousOn
        (fun x : Plane2 ↦
          if x = 0 then 0
          else fderiv ℝ
            (fun y : Plane2 ↦ fderiv ℝ (nooCartesianHeight c₀ ρB z₀) y (planeBasisVec j))
            x (planeBasisVec i))
        (Metric.ball (0 : Plane2) r₀ \ {0}) := by
      refine hcont_punc.mono (fun y hy ↦ ?_) |>.congr fun y hy ↦ ?_
      · rw [Set.mem_sdiff, Metric.mem_ball, dist_zero_right, mem_singleton_iff] at hy
        exact ⟨norm_pos_iff.mpr hy.2, hy.1.trans hr₀R⟩
      · have hy0 : y ≠ 0 := hy.2
        simp [hy0]
    have hm_diff : AEStronglyMeasurable
        (fun x : Plane2 ↦
          if x = 0 then 0
          else fderiv ℝ
            (fun y : Plane2 ↦ fderiv ℝ (nooCartesianHeight c₀ ρB z₀) y (planeBasisVec j))
            x (planeBasisVec i))
        (volume.restrict (Metric.ball (0 : Plane2) r₀ \ {0})) :=
      hcont_ball.aestronglyMeasurable hopen_punc_ball.measurableSet
    have hset_ae : Metric.ball (0 : Plane2) r₀ \ {0} =ᵐ[volume] Metric.ball (0 : Plane2) r₀ := by
      rw [ae_eq_set]
      refine ⟨by simp, measure_mono_null (fun x hx ↦ ?_) (measure_singleton 0)⟩
      simp only [Set.mem_sdiff, not_and, not_not] at hx
      exact hx.2 hx.1
    rwa [← Measure.restrict_congr_set hset_ae]
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  by_cases hx0 : x = 0
  · subst hx0
    simp only [↓reduceIte, norm_zero]
    positivity
  · simp only [hx0, ↓reduceIte, Real.norm_eq_abs]
    have hbd := hC_bd hx0 hx (planeBasisVec j) (planeBasisVec i)
    have hnorm_b : ∀ k : Fin 2, ‖planeBasisVec k‖ = 1 := fun k ↦ by
      simp [planeBasisVec_def]
    simpa [hnorm_b] using hbd

/-- Weak second partial derivative identity for `nooCartesianHeight`: on any open set
`Ω ⊆ Metric.ball 0 r₀`, `∂_j u` has weak line derivative `∂_i ∂_j u` along `planeBasisVec i`. -/
theorem hasWeakLineDerivOn_fderiv_nooCartesianHeight {c₀ ρB z₀ R r₀ : ℝ} (hρB : 0 < ρB)
    (hr₀ : 0 < r₀) (hr₀R : r₀ < R) (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1)
    {Ω : Opens Plane2} (hΩ : (Ω : Set Plane2) ⊆ Metric.ball (0 : Plane2) r₀) (i j : Fin 2) :
    TauCeti.HasWeakLineDerivOn volume Ω
      (fun x : Plane2 ↦ fderiv ℝ (nooCartesianHeight c₀ ρB z₀) x (planeBasisVec j))
      (fun x : Plane2 ↦
        if x = 0 then 0
        else fderiv ℝ (fun y : Plane2 ↦ fderiv ℝ (nooCartesianHeight c₀ ρB z₀) y (planeBasisVec j))
          x (planeBasisVec i))
      (planeBasisVec i) := by
  let u := nooCartesianHeight c₀ ρB z₀
  let g : Plane2 → ℝ := fun x ↦ fderiv ℝ u x (planeBasisVec j)
  let h : Plane2 → ℝ := fun x ↦
    if x = 0 then 0
    else fderiv ℝ (fun y : Plane2 ↦ fderiv ℝ u y (planeBasisVec j)) x (planeBasisVec i)
  have hg_cont : ContinuousOn g (Metric.ball (0 : Plane2) R) := by
    have hcd1 := contDiffOn_one_nooCartesianHeight (c₀ := c₀) (ρB := ρB) (z₀ := z₀) hρB hq
    intro x hx
    have h_at := hcd1.contDiffAt (Metric.isOpen_ball.mem_nhds hx)
    have hf := h_at.fderiv_right (m := 0) (by norm_num)
    exact (hf.continuousAt.clm_apply continuousAt_const).continuousWithinAt
  have hg_loc : LocallyIntegrableOn g (Ω : Set Plane2) volume :=
    (hg_cont.mono (hΩ.trans (Metric.ball_subset_ball hr₀R.le))).locallyIntegrableOn
      Ω.isOpen.measurableSet
  have hh_memLp : MemLp h 1 (volume.restrict (Metric.ball (0 : Plane2) r₀)) :=
    memLp_hessian_nooCartesianHeight hρB hr₀ hr₀R hq (p := 1) le_rfl i j
  have hh_int : IntegrableOn h (Ω : Set Plane2) volume :=
    memLp_one_iff_integrable.mp (hh_memLp.mono_measure (Measure.restrict_mono hΩ le_rfl))
  have hh_loc : LocallyIntegrableOn h (Ω : Set Plane2) volume := hh_int.locallyIntegrableOn
  rw [TauCeti.hasWeakLineDerivOn_iff hg_loc hh_loc]
  intro φ hφ_cd hφ_supp hφ_tsupp
  have hM_pos : 0 < r₀ + 1 := by linarith
  let M : ℝ := r₀ + 1
  have hleM : -M ≤ M := by linarith
  have hline_supp : ∀ x : Plane2, x ∉ Metric.ball (0 : Plane2) r₀ →
      lineDeriv ℝ φ x (planeBasisVec i) * g x + φ x * h x = 0 := by
    intro x hx
    have hnot : x ∉ tsupport φ := fun hm ↦ hx (hΩ (hφ_tsupp hm))
    have hev0 : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hld0 : lineDeriv ℝ φ x (planeBasisVec i) = 0 := by
      rw [(hφ_cd.differentiable (by norm_num) x).lineDeriv_eq_fderiv, hev0.fderiv_eq]
      simp
    simp [image_eq_zero_of_notMem_tsupport hnot, hld0]
  have hint_full : Integrable (fun x : Plane2 ↦ lineDeriv ℝ φ x (planeBasisVec i) * g x + φ x * h x)
      volume := by
    let φ_tf : TestFunction Ω ℝ ⊤ := ⟨φ, hφ_cd, hφ_supp, hφ_tsupp⟩
    have hi1 :=
      TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hg_loc φ_tf (planeBasisVec i)
    have hi2 := TestFunction.integrable_smul φ_tf hh_loc
    exact hi1.add hi2
  have hplane_eq :
      (∫ x : Plane2, lineDeriv ℝ φ x (planeBasisVec i) * g x + φ x * h x) =
        ∫ p : ℝ × ℝ,
          lineDeriv ℝ φ (prodToPlane2GR p) (planeBasisVec i) * g (prodToPlane2GR p) +
            φ (prodToPlane2GR p) * h (prodToPlane2GR p) := by
    rw [← volume_preserving_prodToPlane2GR.integral_comp']
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [prodToPlane2GR_eq_me]
  have hint_prod : Integrable
      (fun p : ℝ × ℝ ↦
        lineDeriv ℝ φ (prodToPlane2GR p) (planeBasisVec i) * g (prodToPlane2GR p) +
          φ (prodToPlane2GR p) * h (prodToPlane2GR p)) volume := by
    have heq : (fun p : ℝ × ℝ ↦
          lineDeriv ℝ φ (prodToPlane2GR p) (planeBasisVec i) * g (prodToPlane2GR p) +
            φ (prodToPlane2GR p) * h (prodToPlane2GR p)) =
        (fun x : Plane2 ↦ lineDeriv ℝ φ x (planeBasisVec i) * g x + φ x * h x) ∘
          prodToPlane2ME_GR := by
      ext p
      dsimp only [Function.comp_apply]
      rw [prodToPlane2GR_eq_me]
    rw [heq]
    exact (volume_preserving_prodToPlane2GR.integrable_comp_emb
      prodToPlane2ME_GR.measurableEmbedding).mpr hint_full
  have hslice_deriv : ∀ (s y : ℝ), y ≠ 0 →
      let pt : ℝ → Plane2 := fun t ↦ if i = 0 then prodToPlane2GR (t, y) else prodToPlane2GR (y, t)
      HasDerivAt (fun t ↦ φ (pt t) * g (pt t))
        (lineDeriv ℝ φ (pt s) (planeBasisVec i) * g (pt s) + φ (pt s) * h (pt s)) s := by
    intro s y hy pt
    have hpt_ne0 : ∀ t : ℝ, pt t ≠ 0 := fun t h0 ↦ by
      fin_cases i
      · exact hy (by simpa [pt, prodToPlane2GR] using congrArg (fun v : Plane2 ↦ v 1) h0)
      · exact hy (by simpa [pt, prodToPlane2GR] using congrArg (fun v : Plane2 ↦ v 0) h0)
    have hpt_deriv : ∀ t : ℝ, HasDerivAt pt (planeBasisVec i) t := fun t ↦ by
      fin_cases i
      · rw [hasDerivAt_iff_tendsto_slope]
        have hlin : ∀ t' : ℝ, pt t' = pt t + (t' - t) • planeBasisVec 0 := fun t' ↦ by
          ext c; fin_cases c <;> simp [pt, prodToPlane2GR, planeBasisVec_apply]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t' ht'
        have hne : t' - t ≠ 0 := sub_ne_zero.mpr ht'
        simp [slope_def_module, hlin t', hne]
      · rw [hasDerivAt_iff_tendsto_slope]
        have hlin : ∀ t' : ℝ, pt t' = pt t + (t' - t) • planeBasisVec 1 := fun t' ↦ by
          ext c; fin_cases c <;> simp [pt, prodToPlane2GR, planeBasisVec_apply]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t' ht'
        have hne : t' - t ≠ 0 := sub_ne_zero.mpr ht'
        simp [slope_def_module, hlin t', hne]
    have hφ_d : HasDerivAt (fun t ↦ φ (pt t)) (lineDeriv ℝ φ (pt s) (planeBasisVec i)) s := by
      have hd := (hφ_cd.differentiable (by norm_num) (pt s)).hasFDerivAt.comp_hasDerivAt s
        (hpt_deriv s)
      rwa [(hφ_cd.differentiable (by norm_num) (pt s)).lineDeriv_eq_fderiv]
    by_cases hmem : pt s ∈ Metric.ball (0 : Plane2) R
    · have hopen_p : IsOpen {z : Plane2 | 0 < ‖z‖ ∧ ‖z‖ < R} :=
        (isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)
      have hps_mem : pt s ∈ {z : Plane2 | 0 < ‖z‖ ∧ ‖z‖ < R} := by
        rw [Metric.mem_ball, dist_zero_right] at hmem
        exact ⟨norm_pos_iff.mpr (hpt_ne0 s), hmem⟩
      have hcd2 := contDiffOn_nooCartesianHeight (c₀ := c₀) (ρB := ρB) (z₀ := z₀) hρB hq 2
      have hfd1 : ContDiffAt ℝ 1 (fderiv ℝ u) (pt s) :=
        (hcd2.contDiffAt (hopen_p.mem_nhds hps_mem)).fderiv_right (by norm_num)
      have hg_diff : DifferentiableAt ℝ g (pt s) :=
        (hfd1.clm_apply contDiffAt_const).differentiableAt one_ne_zero
      have hg_d : HasDerivAt (fun t ↦ g (pt t)) (h (pt s)) s := by
        have hd : HasDerivAt (fun t ↦ g (pt t)) (fderiv ℝ g (pt s) (planeBasisVec i)) s :=
          hg_diff.hasFDerivAt.comp_hasDerivAt s (hpt_deriv s)
        have heq_d : fderiv ℝ g (pt s) (planeBasisVec i) = h (pt s) := by
          dsimp only [g, h]
          simp only [hpt_ne0 s, ↓reduceIte]
        exact hd.congr_deriv heq_d
      exact hφ_d.mul hg_d
    · have hnot_ball : pt s ∉ Metric.ball (0 : Plane2) r₀ := fun hm ↦
        hmem (Metric.ball_subset_ball hr₀R.le hm)
      have hnot_supp : pt s ∉ tsupport φ := fun hm ↦ hnot_ball (hΩ (hφ_tsupp hm))
      have hev0 : φ =ᶠ[𝓝 (pt s)] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot_supp
      have hprod0 : (fun t ↦ φ (pt t) * g (pt t)) =ᶠ[𝓝 s] 0 := by
        filter_upwards [(hpt_deriv s).continuousAt.tendsto.eventually hev0] with t ht
        simp [ht]
      have hld0 : lineDeriv ℝ φ (pt s) (planeBasisVec i) = 0 := by
        rw [(hφ_cd.differentiable (by norm_num) (pt s)).lineDeriv_eq_fderiv, hev0.fderiv_eq]
        simp
      have hφ0 : φ (pt s) = 0 := image_eq_zero_of_notMem_tsupport hnot_supp
      simpa [hld0, hφ0] using (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hprod0
  have hslice_zero : ∀ y : ℝ, y ≠ 0 →
      let pt : ℝ → Plane2 := fun t ↦ if i = 0 then prodToPlane2GR (t, y) else prodToPlane2GR (y, t)
      ∫ t : ℝ, lineDeriv ℝ φ (pt t) (planeBasisVec i) * g (pt t) + φ (pt t) * h (pt t) = 0 := by
    intro y hy pt
    have hvanish : ∀ t : ℝ, t ∉ Icc (-M) M →
        lineDeriv ℝ φ (pt t) (planeBasisVec i) * g (pt t) + φ (pt t) * h (pt t) = 0 := by
      intro t ht
      refine hline_supp (pt t) fun hball ↦ ht ?_
      rw [Metric.mem_ball, dist_zero_right] at hball
      have hle_t : |t| ≤ r₀ := by
        fin_cases i
        · have hnorm : |t| ≤ ‖prodToPlane2GR (t, y)‖ := by
            have := PiLp.norm_apply_le (prodToPlane2GR (t, y)) 0
            simpa [prodToPlane2GR, Real.norm_eq_abs] using this
          exact hnorm.trans hball.le
        · have hnorm : |t| ≤ ‖prodToPlane2GR (y, t)‖ := by
            have := PiLp.norm_apply_le (prodToPlane2GR (y, t)) 1
            simpa [prodToPlane2GR, Real.norm_eq_abs] using this
          exact hnorm.trans hball.le
      exact abs_le.mp (hle_t.trans (by dsimp [M]; linarith))
    have hbdry : ∀ t : ℝ, M ≤ |t| → φ (pt t) * g (pt t) = 0 := fun t ht ↦ by
      have hnot_ball : pt t ∉ Metric.ball (0 : Plane2) r₀ := by
        rw [Metric.mem_ball, dist_zero_right]
        intro hlt
        have hle_t : |t| ≤ r₀ := by
          fin_cases i
          · have hnorm : |t| ≤ ‖prodToPlane2GR (t, y)‖ := by
              have := PiLp.norm_apply_le (prodToPlane2GR (t, y)) 0
              simpa [prodToPlane2GR, Real.norm_eq_abs] using this
            exact hnorm.trans hlt.le
          · have hnorm : |t| ≤ ‖prodToPlane2GR (y, t)‖ := by
              have := PiLp.norm_apply_le (prodToPlane2GR (y, t)) 1
              simpa [prodToPlane2GR, Real.norm_eq_abs] using this
            exact hnorm.trans hlt.le
        dsimp [M] at ht
        linarith
      have hnot_supp : pt t ∉ tsupport φ := fun hm ↦ hnot_ball (hΩ (hφ_tsupp hm))
      simp [image_eq_zero_of_notMem_tsupport hnot_supp]
    have hint_t : IntervalIntegrable
        (fun t : ℝ ↦ lineDeriv ℝ φ (pt t) (planeBasisVec i) * g (pt t) + φ (pt t) * h (pt t))
        volume (-M) M := by
      have hcont_t : Continuous
          (fun t : ℝ ↦
            lineDeriv ℝ φ (pt t) (planeBasisVec i) * g (pt t) + φ (pt t) * h (pt t)) := by
        rw [continuous_iff_continuousAt]
        intro t
        have hpt_ne0 : pt t ≠ 0 := fun h0 ↦ by
          fin_cases i
          · exact hy (by simpa [pt, prodToPlane2GR] using congrArg (fun v : Plane2 ↦ v 1) h0)
          · exact hy (by simpa [pt, prodToPlane2GR] using congrArg (fun v : Plane2 ↦ v 0) h0)
        have hpt_cont : Continuous pt := by
          fin_cases i <;>
            refine continuous_iff_continuousAt.mpr fun s ↦ ?_
          · exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.continuousAt.comp
              (Continuous.matrixVecCons continuous_id (Continuous.matrixVecCons continuous_const
                continuous_const) |>.continuousAt)
          · exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.continuousAt.comp
              (Continuous.matrixVecCons continuous_const (Continuous.matrixVecCons continuous_id
                continuous_const) |>.continuousAt)
        have hld_cont : Continuous (fun s ↦ lineDeriv ℝ φ (pt s) (planeBasisVec i)) := by
          have hfd_c : Continuous (fun z : Plane2 ↦ fderiv ℝ φ z (planeBasisVec i)) :=
            (hφ_cd.continuous_fderiv (by norm_num)).clm_apply continuous_const
          refine (hfd_c.comp hpt_cont).congr fun s ↦ ?_
          exact ((hφ_cd.differentiable (by norm_num) (pt s)).lineDeriv_eq_fderiv).symm
        have hφ_c : Continuous (fun s ↦ φ (pt s)) := hφ_cd.continuous.comp hpt_cont
        by_cases hmem : pt t ∈ Metric.ball (0 : Plane2) R
        · have hopen_p : IsOpen {z : Plane2 | 0 < ‖z‖ ∧ ‖z‖ < R} :=
            (isOpen_lt continuous_const continuous_norm).inter
              (isOpen_lt continuous_norm continuous_const)
          have hps_mem : pt t ∈ {z : Plane2 | 0 < ‖z‖ ∧ ‖z‖ < R} := by
            rw [Metric.mem_ball, dist_zero_right] at hmem
            exact ⟨norm_pos_iff.mpr hpt_ne0, hmem⟩
          have hcd2 := contDiffOn_nooCartesianHeight (c₀ := c₀) (ρB := ρB) (z₀ := z₀) hρB hq 2
          have hfd1 : ContDiffAt ℝ 1 (fderiv ℝ u) (pt t) :=
            (hcd2.contDiffAt (hopen_p.mem_nhds hps_mem)).fderiv_right (by norm_num)
          have hfd0 : ContDiffAt ℝ 0
              (fderiv ℝ (fun z : Plane2 ↦ fderiv ℝ u z (planeBasisVec j))) (pt t) :=
            (hfd1.clm_apply contDiffAt_const).fderiv_right (by norm_num)
          have hg_c : ContinuousAt (fun s ↦ g (pt s)) t :=
            (hfd1.continuousAt.clm_apply continuousAt_const).comp (hpt_cont.continuousAt)
          have hh_c : ContinuousAt (fun s ↦ h (pt s)) t := by
            have hh0 := (hfd0.continuousAt.clm_apply
              (continuousAt_const (y := planeBasisVec i))).comp hpt_cont.continuousAt
            refine hh0.congr_of_eventuallyEq ?_
            filter_upwards [(hpt_cont.continuousAt.eventually_ne hpt_ne0)] with s hs
            simp [h, hs]
          exact ((hld_cont.continuousAt.mul hg_c).add (hφ_c.continuousAt.mul hh_c))
        · have hnot_ball : pt t ∉ Metric.ball (0 : Plane2) r₀ := fun hm ↦
            hmem (Metric.ball_subset_ball hr₀R.le hm)
          have hnot_supp : pt t ∉ tsupport φ := fun hm ↦ hnot_ball (hΩ (hφ_tsupp hm))
          have hev_t : ∀ᶠ s in 𝓝 t, pt s ∉ tsupport φ :=
            hpt_cont.continuousAt.eventually
              ((isClosed_tsupport φ).isOpen_compl.mem_nhds hnot_supp)
          have hev0 : (fun s ↦ lineDeriv ℝ φ (pt s) (planeBasisVec i) * g (pt s) +
              φ (pt s) * h (pt s)) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
            filter_upwards [hev_t] with s hs
            have h0 : φ =ᶠ[𝓝 (pt s)] 0 := notMem_tsupport_iff_eventuallyEq.mp hs
            have hld0 : lineDeriv ℝ φ (pt s) (planeBasisVec i) = 0 := by
              rw [(hφ_cd.differentiable (by norm_num) (pt s)).lineDeriv_eq_fderiv, h0.fderiv_eq]
              simp
            simp [image_eq_zero_of_notMem_tsupport hs, hld0]
          exact (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq hev0
      exact hcont_t.intervalIntegrable (-M) M
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hslice_deriv t y hy) hint_t
    rw [hbdry M (le_of_eq (abs_of_pos hM_pos).symm),
      hbdry (-M) (by rw [abs_neg, abs_of_pos hM_pos]), sub_zero] at hftc
    have hset : ∫ t : ℝ, lineDeriv ℝ φ (pt t) (planeBasisVec i) * g (pt t) + φ (pt t) * h (pt t) =
        ∫ t in Icc (-M) M,
          lineDeriv ℝ φ (pt t) (planeBasisVec i) * g (pt t) + φ (pt t) * h (pt t) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hvanish).symm
    rw [hset, ← setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume)),
      ← intervalIntegral.integral_of_le hleM, hftc]
  have hae_y : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := by
    rw [ae_iff]
    simp
  have hzero_res :
      (∫ x : Plane2, lineDeriv ℝ φ x (planeBasisVec i) * g x + φ x * h x) = 0 := by
    rw [hplane_eq]
    fin_cases i
    · rw [Measure.volume_eq_prod, integral_prod_symm _ hint_prod]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae_y] with y hy
      exact hslice_zero y hy
    · rw [Measure.volume_eq_prod, integral_prod _ hint_prod]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae_y] with y hy
      exact hslice_zero y hy
  have hadd_eq : ∫ x : Plane2, lineDeriv ℝ φ x (planeBasisVec i) * g x + φ x * h x =
      (∫ x : Plane2, lineDeriv ℝ φ x (planeBasisVec i) * g x) + ∫ x : Plane2, φ x * h x := by
    let φ_tf : TestFunction Ω ℝ ⊤ := ⟨φ, hφ_cd, hφ_supp, hφ_tsupp⟩
    exact integral_add
      (TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hg_loc φ_tf (planeBasisVec i))
      (TestFunction.integrable_smul φ_tf hh_loc)
  rw [hadd_eq] at hzero_res
  exact eq_neg_of_add_eq_zero_left hzero_res

/-- Sobolev `W^{2,p}(Ω)` membership of `nooCartesianHeight` for every finite `1 ≤ p < ∞` and any
open `Ω ⊆ Metric.ball 0 r₀` (`0 < r₀ < R`, line 393). -/
theorem exists_wkp_nooCartesianHeight {c₀ ρB z₀ R r₀ : ℝ} (hρB : 0 < ρB) (hr₀ : 0 < r₀)
    (hr₀R : r₀ < R) (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1)
    {Ω : Opens Plane2} (hΩ : (Ω : Set Plane2) ⊆ Metric.ball (0 : Plane2) r₀)
    {p : ℝ≥0} (hp : 1 ≤ p) [Fact (1 ≤ (p : ℝ≥0∞))] :
    ∃ U : TauCeti.Wkp volume Ω (p : ℝ≥0∞) 2,
      TauCeti.Wkp.value 2 U =ᵐ[volume.restrict Ω] nooCartesianHeight c₀ ρB z₀ ∧
      TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 U) =ᵐ[volume.restrict Ω]
        gradient (nooCartesianHeight c₀ ρB z₀) := by
  let u := nooCartesianHeight c₀ ρB z₀
  have hcd1 : ContDiffOn ℝ 1 u (Metric.ball (0 : Plane2) R) :=
    contDiffOn_one_nooCartesianHeight hρB hq
  have hK : IsCompact (Metric.closedBall (0 : Plane2) r₀) := isCompact_closedBall 0 r₀
  have hΩK : (Ω : Set Plane2) ⊆ Metric.closedBall (0 : Plane2) r₀ :=
    hΩ.trans Metric.ball_subset_closedBall
  have hKR : Metric.closedBall (0 : Plane2) r₀ ⊆ Metric.ball (0 : Plane2) R :=
    Metric.closedBall_subset_ball hr₀R
  obtain ⟨u₁, hu₁_val, hu₁_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := Ω) (p := (p : ℝ≥0∞))
      Metric.isOpen_ball hcd1 hK hΩK hKR
  let b : OrthonormalBasis (Fin 2) ℝ Plane2 := EuclideanSpace.basisFun (Fin 2) ℝ
  have hb_eq : ∀ k : Fin 2, b k = planeBasisVec k := fun k ↦ by
    rw [EuclideanSpace.basisFun_apply, planeBasisVec_def]
  have hweak2 : ∀ i j : Fin 2, ∃ g : Lp ℝ (p : ℝ≥0∞) (volume.restrict Ω),
      TauCeti.HasWeakLineDerivOn volume Ω
        (fun x : Plane2 ↦ ⟪TauCeti.W1p.gradient u₁ x, b j⟫_ℝ) g (b i) := by
    intro i j
    let hij : Plane2 → ℝ := fun x ↦
      if x = 0 then 0 else fderiv ℝ (fun y : Plane2 ↦ fderiv ℝ u y (planeBasisVec j)) x
        (planeBasisVec i)
    have hmem : MemLp hij (p : ℝ≥0∞) (volume.restrict Ω) :=
      (memLp_hessian_nooCartesianHeight hρB hr₀ hr₀R hq hp i j).mono_measure
        (Measure.restrict_mono hΩ le_rfl)
    refine ⟨hmem.toLp hij, ?_⟩
    have hw := hasWeakLineDerivOn_fderiv_nooCartesianHeight (z₀ := z₀) hρB hr₀ hr₀R hq hΩ i j
    rw [hb_eq i]
    have hleft_ae : (fun x : Plane2 ↦ fderiv ℝ u x (planeBasisVec j)) =ᵐ[volume.restrict Ω]
        fun x : Plane2 ↦ ⟪TauCeti.W1p.gradient u₁ x, b j⟫_ℝ := by
      filter_upwards [hu₁_grad] with x hx
      rw [hx, hb_eq j, inner_gradient_left]
    exact (hw.congr_ae hleft_ae).congr_ae_deriv hmem.coeFn_toLp.symm
  obtain ⟨U, hU⟩ := TauCeti.W1p.exists_lowerOrder_eq_of_forall_hasWeakLineDerivOn u₁ b hweak2
  refine ⟨U, ?_, ?_⟩
  · rwa [← TauCeti.Wkp.value_lowerOrder_one U, hU]
  · rw [hU]; exact hu₁_grad

private noncomputable def planeProjGS (c : Fin 2) : Plane2 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) c).comp
    (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap

private lemma planeProjGS_apply (c : Fin 2) (x : Plane2) : planeProjGS c x = x c := by rfl

private lemma exists_wkp_planeProjGS {m : Fin 2} {r₀ : ℝ}
    {Ω : Opens Plane2} (hΩ : (Ω : Set Plane2) ⊆ Metric.ball (0 : Plane2) r₀)
    {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] :
    ∃ U : TauCeti.Wkp volume Ω (p : ℝ≥0∞) 2,
      TauCeti.Wkp.value 2 U =ᵐ[volume.restrict Ω] fun x : Plane2 ↦ x m := by
  have hK : IsCompact (Metric.closedBall (0 : Plane2) r₀) := isCompact_closedBall 0 r₀
  have hΩK : (Ω : Set Plane2) ⊆ Metric.closedBall (0 : Plane2) r₀ :=
    hΩ.trans Metric.ball_subset_closedBall
  obtain ⟨u₁, hu₁_val, hu₁_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := Ω) (p := (p : ℝ≥0∞))
      isOpen_univ (planeProjGS m).contDiff.contDiffOn hK hΩK (subset_univ _)
  let b : OrthonormalBasis (Fin 2) ℝ Plane2 := EuclideanSpace.basisFun (Fin 2) ℝ
  have hgrad_c : ∀ x : Plane2, gradient (planeProjGS m : Plane2 → ℝ) x = planeBasisVec m := by
    intro x
    have hdiff0 : ∀ w : Plane2,
        inner ℝ (gradient (planeProjGS m : Plane2 → ℝ) x - planeBasisVec m) w = 0 := by
      intro w
      rw [inner_sub_left, inner_gradient_left, ((planeProjGS m).hasFDerivAt (x := x)).fderiv,
        planeProjGS_apply]
      have hbm : inner ℝ (planeBasisVec m) w = w m := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        fin_cases m <;> simp [planeBasisVec_apply]
      rw [hbm, sub_self]
    have hsq := hdiff0 (gradient (planeProjGS m : Plane2 → ℝ) x - planeBasisVec m)
    rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hsq
    exact sub_eq_zero.mp hsq
  have hweak2 : ∀ i j : Fin 2, ∃ g : Lp ℝ (p : ℝ≥0∞) (volume.restrict (Ω : Set Plane2)),
      TauCeti.HasWeakLineDerivOn volume Ω
        (fun x : Plane2 ↦ ⟪TauCeti.W1p.gradient u₁ x, b j⟫_ℝ) g (b i) := by
    intro i j
    let z : Lp ℝ (p : ℝ≥0∞) (volume.restrict (Ω : Set Plane2)) := 0
    refine ⟨z, ?_⟩
    have hc := TauCeti.hasWeakLineDerivOn_const (μ := volume) (Ω := Ω)
      (c := inner ℝ (planeBasisVec m) (b j)) (v := b i)
    have hleft_ae : (fun _ : Plane2 ↦ inner ℝ (planeBasisVec m) (b j)) =ᵐ[volume.restrict Ω]
        fun x : Plane2 ↦ ⟪TauCeti.W1p.gradient u₁ x, b j⟫_ℝ := by
      filter_upwards [hu₁_grad] with x hx
      rw [hx, hgrad_c x]
    have hzero_ae : (fun _ : Plane2 ↦ (0 : ℝ)) =ᵐ[volume.restrict (Ω : Set Plane2)]
        (z : Plane2 → ℝ) :=
      (Lp.coeFn_zero ℝ (p : ℝ≥0∞) (volume.restrict (Ω : Set Plane2))).symm
    exact (hc.congr_ae hleft_ae).congr_ae_deriv hzero_ae
  obtain ⟨U, hU⟩ := TauCeti.W1p.exists_lowerOrder_eq_of_forall_hasWeakLineDerivOn u₁ b hweak2
  refine ⟨U, ?_⟩
  rw [← TauCeti.Wkp.value_lowerOrder_one U, hU]
  exact hu₁_val.mono fun x hx ↦ by simpa [planeProjGS_apply] using hx

/-- Each ambient coordinate `k : Fin 3` of `nooGraphImmersion c₀ ρB z₀` lies in `W^{2,p}(Ω)`
for every finite `1 ≤ p < ∞`. -/
theorem exists_wkp_nooGraphImmersion_coord {c₀ ρB z₀ R r₀ : ℝ} (hρB : 0 < ρB) (hr₀ : 0 < r₀)
    (hr₀R : r₀ < R) (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1)
    {Ω : Opens Plane2} (hΩ : (Ω : Set Plane2) ⊆ Metric.ball (0 : Plane2) r₀)
    {p : ℝ≥0} (hp : 1 ≤ p) [Fact (1 ≤ (p : ℝ≥0∞))] (k : Fin 3) :
    ∃ U : TauCeti.Wkp volume Ω (p : ℝ≥0∞) 2,
      TauCeti.Wkp.value 2 U =ᵐ[volume.restrict Ω]
        fun x : Plane2 ↦ nooGraphImmersion c₀ ρB z₀ x k := by
  fin_cases k
  · obtain ⟨U, hU⟩ := exists_wkp_planeProjGS (m := 0) (r₀ := r₀) hΩ (p := p)
    exact ⟨U, hU.mono fun x hx ↦ by simpa using hx⟩
  · obtain ⟨U, hU⟩ := exists_wkp_planeProjGS (m := 1) (r₀ := r₀) hΩ (p := p)
    exact ⟨U, hU.mono fun x hx ↦ by simpa using hx⟩
  · obtain ⟨U, hU, _⟩ := exists_wkp_nooCartesianHeight hρB hr₀ hr₀R hq hΩ hp
    exact ⟨U, hU.mono fun x hx ↦ by simpa [nooGraphImmersion_apply_two] using hx⟩

end Papers.arxiv_2609_28278
