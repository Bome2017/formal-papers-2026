module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raúl Fierro, Gastón Vergara-Hermosilla,
   "Remarks on a Liouville-type theorem by Chae and Wolf for stationary Navier-Stokes
   equations", arXiv:2609.06013v1, https://arxiv.org/abs/2609.06013. Original paper copyright
   (c) 2026 Raúl Fierro, Gaston Vergara-Hermosilla, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06013.WeakEnergyIdentity

import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Mollifier Convergence of Cutoff Viscous and Convective Integrals

This module proves the $n \to \infty$ strong convergence limits for the cutoff viscous and
convective integrals involving the smooth solenoidal mollifications $v_n = \rho_n * v$ of a
vector field $v \in \dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$:

1. $\int \zeta_R \langle D v, D v_n \rangle_{\mathrm{HS}}\,dx \to
   \int \zeta_R \langle D v, D v \rangle_{\mathrm{HS}}\,dx$.
2. $\int \langle D v, D\zeta_R \otimes v_n \rangle_{\mathrm{HS}}\,dx \to
   \int \langle D v, D\zeta_R \otimes v \rangle_{\mathrm{HS}}\,dx$.
3. $\int \zeta_R \langle D v_n(v), v \rangle\,dx \to \int \zeta_R \langle D v(v), v \rangle\,dx$.
4. $\int (D\zeta_R(v)) \langle v_n, v \rangle\,dx \to \int (D\zeta_R(v)) \|v\|^2\,dx$.

All declarations in this module rely solely on standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_06013.tendsto_integral_cutoff_hsInner`: convergence of the cutoff viscous
  energy pairing.
* `Papers.arxiv_2609_06013.tendsto_integral_fderiv_smulRight_mollifyVec3`: convergence of the
  cutoff-gradient viscous cross-term.
* `Papers.arxiv_2609_06013.tendsto_integral_cutoff_convection`: convergence of the cutoff
  convective trilinear integral.
* `Papers.arxiv_2609_06013.tendsto_integral_fderiv_convection_mollifyVec3`: convergence of the
  cutoff convective boundary integral.

## Source correspondence

* `v1.tex` (`arXiv:2609.06013v1`), Section 3 (lines 535–550):
  mollifier approximation limits used in the proof of `\eqref{estimate.base}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_06013

open ContinuousLinearMap Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

private lemma hsInner_zero_right (A : Vec3 →L[ℝ] Vec3) : hsInner A 0 = 0 := by
  rw [← zero_smul ℝ (0 : Vec3 →L[ℝ] Vec3), hsInner_smul_right, zero_mul]

private lemma smulRight_zero_left (w : Vec3) :
    ((0 : Vec3 →L[ℝ] ℝ).smulRight w) = 0 := by
  ext u i; simp

private lemma aestronglyMeasurable_fin3_sum {μ : Measure Vec3} {f : Fin 3 → Vec3 → ℝ}
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) :
    AEStronglyMeasurable (fun x ↦ ∑ i : Fin 3, f i x) μ := by
  simp only [Fin.sum_univ_three]
  exact ((hf 0).add (hf 1)).add (hf 2)

private lemma aestronglyMeasurable_hsInner {μ : Measure Vec3}
    {A B : Vec3 → (Vec3 →L[ℝ] Vec3)}
    (hA : AEStronglyMeasurable A μ) (hB : AEStronglyMeasurable B μ) :
    AEStronglyMeasurable (fun x ↦ hsInner (A x) (B x)) μ := by
  have heq : (fun x ↦ hsInner (A x) (B x)) = fun x ↦
      ∑ i : Fin 3, ∑ j : Fin 3,
        (A x (EuclideanSpace.single j 1) i) * (B x (EuclideanSpace.single j 1) i) := by
    ext x; exact hsInner_apply (A x) (B x)
  rw [heq]
  refine aestronglyMeasurable_fin3_sum fun i ↦ aestronglyMeasurable_fin3_sum fun j ↦ ?_
  have hproj : ∀ C : Vec3 → (Vec3 →L[ℝ] Vec3), AEStronglyMeasurable C μ →
      AEStronglyMeasurable (fun x ↦ C x (EuclideanSpace.single j 1) i) μ := fun C hC ↦
    ((EuclideanSpace.proj i).continuous.comp
      (ContinuousLinearMap.apply ℝ Vec3
        (EuclideanSpace.single j 1)).continuous).comp_aestronglyMeasurable hC
  exact (hproj A hA).mul (hproj B hB)

private lemma memLp_mollifyVec3_six {v : Vec3 → Vec3}
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v) (n : ℕ) :
    MemLp (mollifyVec3 n v) 6 volume := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ 6) := ⟨by norm_num⟩
  rw [MemLp, mollifyVec3_def]
  exact (TauCeti.eLpNorm_normed_convolution_le (by norm_num) (mollifierBump n)
    hv.memLp_six).trans_lt hv.memLp_six.eLpNorm_lt_top

private lemma memLp_fderiv_mollifyVec3_two {v : Vec3 → Vec3} {Dv : Vec3 → (Vec3 →L[ℝ] Vec3)}
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v)
    (hDv : TauCeti.HasWeakFDerivOn volume ⊤ v Dv) (n : ℕ) :
    MemLp (fderiv ℝ (mollifyVec3 n v)) 2 volume := by
  have hDv_lp : MemLp Dv 2 volume := hv.memLp_weakFDeriv hDv
  rw [MemLp, fderiv_mollifyVec3 hv hDv n]
  exact (TauCeti.eLpNorm_normed_convolution_le (by norm_num) (mollifierBump n)
    hDv_lp).trans_lt hDv_lp.eLpNorm_lt_top

private lemma memLp_mollifyVec3_two_restrict {v : Vec3 → Vec3}
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v)
    {S : Set Vec3} (hS_fin : volume S < ⊤) (n : ℕ) :
    MemLp (mollifyVec3 n v) 2 (volume.restrict S) := by
  have : IsFiniteMeasure (volume.restrict S) := ⟨by simp [hS_fin]⟩
  exact ((memLp_mollifyVec3_six hv n).restrict S).mono_exponent (by norm_num)

private lemma memLp_norm_sq_restrict_ball {v : Vec3 → Vec3}
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v) (R : ℝ) :
    MemLp (fun x ↦ ‖v x‖ ^ 2) 2 (volume.restrict (Metric.ball (0 : Vec3) R)) := by
  have hv4 : IntegrableOn (fun x ↦ ‖v x‖ ^ 4) (Metric.ball (0 : Vec3) R) volume :=
    ((hv.locallyIntegrable_norm_pow (by norm_num) (by norm_num)).integrableOn_isCompact
      (isCompact_closedBall (0 : Vec3) R)).mono_set Metric.ball_subset_closedBall
  have hmeas : AEStronglyMeasurable (fun x ↦ ‖v x‖ ^ 2)
      (volume.restrict (Metric.ball (0 : Vec3) R)) :=
    (continuous_pow 2).comp_aestronglyMeasurable hv.memLp_six.aestronglyMeasurable.norm.restrict
  refine (memLp_two_iff_integrable_sq hmeas).mpr ?_
  change Integrable _ (volume.restrict (Metric.ball (0 : Vec3) R)) at hv4
  simpa only [Real.norm_of_nonneg (sq_nonneg _),
    show ∀ x : Vec3, (‖v x‖ ^ 2) ^ 2 = ‖v x‖ ^ 4 from fun x ↦ by ring] using hv4

private lemma tendsto_setIntegral_norm_sq_mollifyVec3_sub {v : Vec3 → Vec3}
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v) {S : Set Vec3} (hS_fin : volume S < ⊤) :
    Tendsto (fun n ↦ ∫ x in S, ‖mollifyVec3 n v x - v x‖ ^ 2) atTop (𝓝 0) := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ 6) := ⟨by norm_num⟩
  have : IsFiniteMeasure (volume.restrict S) := ⟨by simp [hS_fin]⟩
  have hv2 : MemLp v 2 (volume.restrict S) := by
    simpa using hv.memLp_restrict_of_measure_lt_top hS_fin (by norm_num : (2 : ℝ) ≤ 6)
  have hd2 : ∀ n, MemLp (mollifyVec3 n v - v) 2 (volume.restrict S) := fun n ↦
    (memLp_mollifyVec3_two_restrict hv hS_fin n).sub hv2
  have h6_res : Tendsto (fun n ↦ eLpNorm (mollifyVec3 n v - v) 6 (volume.restrict S)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_eLpNorm_mollifyVec3_sub_six hv) (fun _ ↦ zero_le)
      (fun _ ↦ eLpNorm_mono_measure _ Measure.restrict_le_self)
  let c : ℝ≥0∞ := (volume.restrict S Set.univ) ^ (1 / (2 : ℝ≥0∞).toReal - 1 / (6 : ℝ≥0∞).toReal)
  have hexp : 0 ≤ 1 / (2 : ℝ≥0∞).toReal - 1 / (6 : ℝ≥0∞).toReal := by norm_num
  have hc_ne : c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hexp (by simpa using hS_fin.ne)
  have hmul : Tendsto (fun n ↦ eLpNorm (mollifyVec3 n v - v) 6 (volume.restrict S) * c)
      atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const h6_res (Or.inr hc_ne)
  have h2_res : Tendsto (fun n ↦ eLpNorm (mollifyVec3 n v - v) 2 (volume.restrict S)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul (fun _ ↦ zero_le)
      fun n ↦ eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos
        (p := 2) (q := 6) (by norm_num) (by norm_num)
  have hLp : Tendsto (fun n ↦ (hd2 n).toLp (mollifyVec3 n v - v))
      atTop (𝓝 (0 : Lp Vec3 2 (volume.restrict S))) := by
    rw [tendsto_iff_edist_tendsto_0]
    have hed : ∀ n, edist ((hd2 n).toLp (mollifyVec3 n v - v)) 0 =
        eLpNorm (mollifyVec3 n v - v) 2 (volume.restrict S) := fun _ ↦ by simp
    simpa only [hed] using h2_res
  have hpow : Tendsto (fun n ↦ ‖(hd2 n).toLp (mollifyVec3 n v - v)‖ ^ 2) atTop (𝓝 0) := by
    simpa using (hLp.norm).pow 2
  refine hpow.congr fun n ↦ ?_
  have h1 : ∫ x in S, ‖((hd2 n).toLp (mollifyVec3 n v - v) : Vec3 → Vec3) x‖ ^ 2 =
      ‖(hd2 n).toLp (mollifyVec3 n v - v)‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
      Lp.integral_norm_rpow_eq_norm_rpow (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)
        ((hd2 n).toLp (mollifyVec3 n v - v))
  exact h1.symm.trans (integral_congr_ae ((hd2 n).coeFn_toLp.mono fun x hx ↦ by
    dsimp only; rw [hx]; rfl))

private lemma integrable_cutoff_hsInner {v : Vec3 → Vec3} {Dv : Vec3 → (Vec3 →L[ℝ] Vec3)}
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v)
    (hDv : TauCeti.HasWeakFDerivOn volume ⊤ v Dv) {R : ℝ} (hR : 0 < R) (n : ℕ) :
    Integrable (fun x ↦ radialCutoff R x * hsInner (Dv x) (fderiv ℝ (mollifyVec3 n v) x))
      volume := by
  have hDv_lp : MemLp Dv 2 volume := hv.memLp_weakFDeriv hDv
  let K := Metric.closedBall (0 : Vec3) R
  have hK_cp : IsCompact K := isCompact_closedBall (0 : Vec3) R
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simp [hK_cp.measure_lt_top]⟩
  have hDvn_cont : Continuous (fderiv ℝ (mollifyVec3 n v)) :=
    (contDiff_mollifyVec3 hv n).continuous_fderiv (by simp)
  obtain ⟨M, hM⟩ := hK_cp.exists_bound_of_continuousOn hDvn_cont.continuousOn
  have hDv_int : IntegrableOn (fun x ↦ ‖Dv x‖) K volume :=
    (hDv_lp.restrict K).norm.integrable (by norm_num)
  have honK : IntegrableOn
      (fun x ↦ radialCutoff R x * hsInner (Dv x) (fderiv ℝ (mollifyVec3 n v) x)) K volume := by
    refine (hDv_int.const_mul (9 * max M 0)).mono' ?_ ?_
    · exact ((contDiff_radialCutoff hR).continuous.aestronglyMeasurable.mul
        (aestronglyMeasurable_hsInner hDv_lp.aestronglyMeasurable
          hDvn_cont.aestronglyMeasurable)).restrict
    · filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (radialCutoff_nonneg hR x)]
      calc radialCutoff R x * |hsInner (Dv x) (fderiv ℝ (mollifyVec3 n v) x)|
          ≤ 1 * (9 * ‖Dv x‖ * ‖fderiv ℝ (mollifyVec3 n v) x‖) :=
            mul_le_mul (radialCutoff_le_one hR x) (abs_hsInner_le _ _) (abs_nonneg _) zero_le_one
        _ ≤ 9 * ‖Dv x‖ * max M 0 := by
            rw [one_mul]; gcongr; exact (hM x hx).trans (le_max_left _ _)
        _ = 9 * max M 0 * ‖Dv x‖ := by ring
  refine (integrableOn_iff_integrable_of_support_subset fun x hx ↦ ?_).mp honK
  by_contra hxK
  have hx_not_ball : x ∉ Metric.ball (0 : Vec3) R := fun hm ↦ hxK (Metric.ball_subset_closedBall hm)
  exact hx (by simp [radialCutoff_eq_zero_of_notMem_ball hR hx_not_ball])

private lemma integrable_cutoff_hsInner_self {v : Vec3 → Vec3} {Dv : Vec3 → (Vec3 →L[ℝ] Vec3)}
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v)
    (hDv : TauCeti.HasWeakFDerivOn volume ⊤ v Dv) {R : ℝ} (hR : 0 < R) :
    Integrable (fun x ↦ radialCutoff R x * hsInner (Dv x) (Dv x)) volume := by
  have hDv_lp : MemLp Dv 2 volume := hv.memLp_weakFDeriv hDv
  have hDv_sq : Integrable (fun x ↦ ‖Dv x‖ ^ 2) volume := hDv_lp.integrable_norm_pow (by norm_num)
  refine (hDv_sq.const_mul 9).mono' ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
  · exact (contDiff_radialCutoff hR).continuous.aestronglyMeasurable.mul
      (aestronglyMeasurable_hsInner hDv_lp.aestronglyMeasurable hDv_lp.aestronglyMeasurable)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (radialCutoff_nonneg hR x)]
    calc radialCutoff R x * |hsInner (Dv x) (Dv x)|
        ≤ 1 * (9 * ‖Dv x‖ * ‖Dv x‖) :=
          mul_le_mul (radialCutoff_le_one hR x) (abs_hsInner_le _ _) (abs_nonneg _) zero_le_one
      _ = 9 * ‖Dv x‖ ^ 2 := by ring

/-- Strong convergence of the cutoff viscous energy pairing as $n \to \infty$. -/
theorem tendsto_integral_cutoff_hsInner
    {v : Vec3 → Vec3} {Dv : Vec3 → (Vec3 →L[ℝ] Vec3)}
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v)
    (hDv : TauCeti.HasWeakFDerivOn volume ⊤ v Dv) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun n ↦ ∫ x, radialCutoff R x * hsInner (Dv x) (fderiv ℝ (mollifyVec3 n v) x))
      atTop (𝓝 (∫ x, radialCutoff R x * hsInner (Dv x) (Dv x))) := by
  have hDv_lp : MemLp Dv 2 volume := hv.memLp_weakFDeriv hDv
  have hdiff_mem : ∀ n, MemLp (fun x ↦ fderiv ℝ (mollifyVec3 n v) x - Dv x) 2 volume := fun n ↦
    (memLp_fderiv_mollifyVec3_two hv hDv n).sub hDv_lp
  have hlim_zero : Tendsto (fun n ↦ 9 * Real.sqrt (∫ x, ‖Dv x‖ ^ 2) *
      Real.sqrt (∫ x, ‖fderiv ℝ (mollifyVec3 n v) x - Dv x‖ ^ 2)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun n ↦ Real.sqrt (∫ x, ‖fderiv ℝ (mollifyVec3 n v) x - Dv x‖ ^ 2))
        atTop (𝓝 0) := by
      simpa using (tendsto_integral_fderiv_mollifyVec3_sub_sq hv hDv).sqrt
    simpa using hsq.const_mul (9 * Real.sqrt (∫ x, ‖Dv x‖ ^ 2))
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim_zero
  have hint_sub :=
    (integrable_cutoff_hsInner hv hDv hR n).sub (integrable_cutoff_hsInner_self hv hDv hR)
  rw [← integral_sub (integrable_cutoff_hsInner hv hDv hR n)
    (integrable_cutoff_hsInner_self hv hDv hR)]
  have hpt : ∀ x : Vec3, ‖radialCutoff R x * hsInner (Dv x) (fderiv ℝ (mollifyVec3 n v) x) -
      radialCutoff R x * hsInner (Dv x) (Dv x)‖ ≤
      9 * (‖Dv x‖ * ‖fderiv ℝ (mollifyVec3 n v) x - Dv x‖) := fun x ↦ by
    rw [← mul_sub, ← hsInner_sub_right, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (radialCutoff_nonneg hR x)]
    calc radialCutoff R x * |hsInner (Dv x) (fderiv ℝ (mollifyVec3 n v) x - Dv x)|
        ≤ 1 * (9 * ‖Dv x‖ * ‖fderiv ℝ (mollifyVec3 n v) x - Dv x‖) :=
          mul_le_mul (radialCutoff_le_one hR x) (abs_hsInner_le _ _) (abs_nonneg _) zero_le_one
      _ = 9 * (‖Dv x‖ * ‖fderiv ℝ (mollifyVec3 n v) x - Dv x‖) := by ring
  have hint_rhs : Integrable (fun x ↦ 9 * (‖Dv x‖ * ‖fderiv ℝ (mollifyVec3 n v) x - Dv x‖))
      volume := by
    simpa only [Pi.mul_apply] using (hDv_lp.norm.integrable_mul (hdiff_mem n).norm).const_mul 9
  have hcs := abs_integral_mul_le_sqrt hDv_lp.norm (hdiff_mem n).norm
  have hnn_int : 0 ≤ ∫ x, ‖Dv x‖ * ‖fderiv ℝ (mollifyVec3 n v) x - Dv x‖ :=
    integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hbound : ∫ x, ‖radialCutoff R x * hsInner (Dv x) (fderiv ℝ (mollifyVec3 n v) x) -
      radialCutoff R x * hsInner (Dv x) (Dv x)‖ ≤
      9 * Real.sqrt (∫ x, ‖Dv x‖ ^ 2) *
        Real.sqrt (∫ x, ‖fderiv ℝ (mollifyVec3 n v) x - Dv x‖ ^ 2) := by
    calc ∫ x, ‖radialCutoff R x * hsInner (Dv x) (fderiv ℝ (mollifyVec3 n v) x) -
            radialCutoff R x * hsInner (Dv x) (Dv x)‖
        ≤ ∫ x, 9 * (‖Dv x‖ * ‖fderiv ℝ (mollifyVec3 n v) x - Dv x‖) :=
          integral_mono hint_sub.norm hint_rhs hpt
      _ = 9 * ∫ x, ‖Dv x‖ * ‖fderiv ℝ (mollifyVec3 n v) x - Dv x‖ := integral_const_mul _ _
      _ ≤ 9 * (Real.sqrt (∫ x, ‖Dv x‖ ^ 2) *
            Real.sqrt (∫ x, ‖fderiv ℝ (mollifyVec3 n v) x - Dv x‖ ^ 2)) := by
          gcongr; simpa only [abs_of_nonneg hnn_int] using hcs
      _ = 9 * Real.sqrt (∫ x, ‖Dv x‖ ^ 2) *
            Real.sqrt (∫ x, ‖fderiv ℝ (mollifyVec3 n v) x - Dv x‖ ^ 2) := by ring
  exact (norm_integral_le_integral_norm _).trans hbound

private lemma integrable_fderiv_smulRight_radialCutoff
    {v : Vec3 → Vec3} {Dv : Vec3 → (Vec3 →L[ℝ] Vec3)}
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v)
    (hDv : TauCeti.HasWeakFDerivOn volume ⊤ v Dv) {R : ℝ} (hR : 0 < R)
    {w : Vec3 → Vec3} (hw : MemLp w 2 (volume.restrict (annulusAR R))) :
    Integrable (fun x ↦ hsInner (Dv x) ((fderiv ℝ (radialCutoff R) x).smulRight (w x))) volume := by
  obtain ⟨Cζ, _, hCζ⟩ := exists_norm_fderiv_radialCutoff_le
  have hDv_lp : MemLp Dv 2 volume := hv.memLp_weakFDeriv hDv
  have hprod : Integrable (fun x ↦ ‖Dv x‖ * ‖w x‖) (volume.restrict (annulusAR R)) :=
    (hDv_lp.restrict (annulusAR R)).norm.integrable_mul hw.norm
  have hmeas : AEStronglyMeasurable
      (fun x ↦ hsInner (Dv x) ((fderiv ℝ (radialCutoff R) x).smulRight (w x)))
      (volume.restrict (annulusAR R)) := by
    have heq : (fun x ↦ hsInner (Dv x) ((fderiv ℝ (radialCutoff R) x).smulRight (w x))) = fun x ↦
        ∑ i : Fin 3, ∑ j : Fin 3,
          Dv x (EuclideanSpace.single j 1) i *
            (fderiv ℝ (radialCutoff R) x (EuclideanSpace.single j 1) * w x i) := by
      ext x; exact hsInner_smulRight _ _ _
    rw [heq]
    refine aestronglyMeasurable_fin3_sum fun i ↦ aestronglyMeasurable_fin3_sum fun j ↦ ?_
    have h1 : AEStronglyMeasurable (fun x ↦ Dv x (EuclideanSpace.single j 1) i)
        (volume.restrict (annulusAR R)) :=
      (((EuclideanSpace.proj i).continuous.comp
        (ContinuousLinearMap.apply ℝ Vec3
          (EuclideanSpace.single j 1)).continuous).comp_aestronglyMeasurable
        hDv_lp.aestronglyMeasurable).restrict
    have h2 : AEStronglyMeasurable
        (fun x ↦ fderiv ℝ (radialCutoff R) x (EuclideanSpace.single j 1) * w x i)
        (volume.restrict (annulusAR R)) :=
      (((contDiff_radialCutoff hR).continuous_fderiv (by simp)).clm_apply
        continuous_const).aestronglyMeasurable.restrict.mul
        ((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable hw.aestronglyMeasurable)
    exact h1.mul h2
  have honA : IntegrableOn
      (fun x ↦ hsInner (Dv x) ((fderiv ℝ (radialCutoff R) x).smulRight (w x)))
      (annulusAR R) volume := by
    refine (hprod.const_mul (9 * Cζ * R⁻¹)).mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
    have hsm : ‖(fderiv ℝ (radialCutoff R) x).smulRight (w x)‖ ≤ Cζ * R⁻¹ * ‖w x‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
      rw [smulRight_apply, norm_smul]
      calc ‖fderiv ℝ (radialCutoff R) x u‖ * ‖w x‖
          ≤ (‖fderiv ℝ (radialCutoff R) x‖ * ‖u‖) * ‖w x‖ :=
            mul_le_mul_of_nonneg_right ((fderiv ℝ (radialCutoff R) x).le_opNorm u) (norm_nonneg _)
        _ ≤ (Cζ * R⁻¹ * ‖u‖) * ‖w x‖ := by gcongr; exact hCζ hR x
        _ = Cζ * R⁻¹ * ‖w x‖ * ‖u‖ := by ring
    calc ‖hsInner (Dv x) ((fderiv ℝ (radialCutoff R) x).smulRight (w x))‖
        ≤ 9 * ‖Dv x‖ * ‖(fderiv ℝ (radialCutoff R) x).smulRight (w x)‖ := abs_hsInner_le _ _
      _ ≤ 9 * ‖Dv x‖ * (Cζ * R⁻¹ * ‖w x‖) := by gcongr
      _ = 9 * Cζ * R⁻¹ * (‖Dv x‖ * ‖w x‖) := by ring
  refine (integrableOn_iff_integrable_of_support_subset fun x hx ↦ ?_).mp honA
  by_contra hxA
  have hf0 : fderiv ℝ (radialCutoff R) x = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm ↦
      hxA (tsupport_fderiv_radialCutoff_subset_annulusAR hR hm)
  exact hx (by dsimp only; rw [hf0, smulRight_zero_left, hsInner_zero_right])

/-- Strong convergence of the cutoff-gradient viscous cross-term as $n \to \infty$. -/
theorem tendsto_integral_fderiv_smulRight_mollifyVec3
    {v : Vec3 → Vec3} {Dv : Vec3 → (Vec3 →L[ℝ] Vec3)}
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v)
    (hDv : TauCeti.HasWeakFDerivOn volume ⊤ v Dv) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun n ↦
        ∫ x, hsInner (Dv x) ((fderiv ℝ (radialCutoff R) x).smulRight (mollifyVec3 n v x)))
      atTop (𝓝 (∫ x, hsInner (Dv x) ((fderiv ℝ (radialCutoff R) x).smulRight (v x)))) := by
  obtain ⟨Cζ, _, hCζ⟩ := exists_norm_fderiv_radialCutoff_le
  have hDv_lp : MemLp Dv 2 volume := hv.memLp_weakFDeriv hDv
  have hA_fin : volume (annulusAR R) < ⊤ := volume_annulusAR_lt_top R
  have : IsFiniteMeasure (volume.restrict (annulusAR R)) := ⟨by simp [hA_fin]⟩
  have hv2_A : MemLp v 2 (volume.restrict (annulusAR R)) := by
    simpa using hv.memLp_restrict_of_measure_lt_top hA_fin (by norm_num : (2 : ℝ) ≤ 6)
  have hmn2_A : ∀ n, MemLp (mollifyVec3 n v) 2 (volume.restrict (annulusAR R)) := fun n ↦
    memLp_mollifyVec3_two_restrict hv hA_fin n
  have hlim_zero : Tendsto (fun n ↦ 9 * Cζ * R⁻¹ * Real.sqrt (∫ x in annulusAR R, ‖Dv x‖ ^ 2) *
      Real.sqrt (∫ x in annulusAR R, ‖mollifyVec3 n v x - v x‖ ^ 2)) atTop (𝓝 0) := by
    have hsq := (tendsto_setIntegral_norm_sq_mollifyVec3_sub hv hA_fin).sqrt
    simpa using hsq.const_mul (9 * Cζ * R⁻¹ * Real.sqrt (∫ x in annulusAR R, ‖Dv x‖ ^ 2))
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim_zero
  have hint_n := integrable_fderiv_smulRight_radialCutoff hv hDv hR (hmn2_A n)
  have hint_v := integrable_fderiv_smulRight_radialCutoff hv hDv hR hv2_A
  have hdiff := integrable_fderiv_smulRight_radialCutoff hv hDv hR ((hmn2_A n).sub hv2_A)
  have heq_sub :
      (∫ x, hsInner (Dv x) ((fderiv ℝ (radialCutoff R) x).smulRight (mollifyVec3 n v x))) -
      (∫ x, hsInner (Dv x) ((fderiv ℝ (radialCutoff R) x).smulRight (v x))) =
      ∫ x, hsInner (Dv x) ((fderiv ℝ (radialCutoff R) x).smulRight (mollifyVec3 n v x - v x)) := by
    rw [← integral_sub hint_n hint_v]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hsm : (fderiv ℝ (radialCutoff R) x).smulRight (mollifyVec3 n v x - v x) =
        (fderiv ℝ (radialCutoff R) x).smulRight (mollifyVec3 n v x) -
          (fderiv ℝ (radialCutoff R) x).smulRight (v x) := by
      ext u i; simp [smul_sub]
    dsimp only
    rw [hsm, hsInner_sub_right]
  rw [heq_sub]
  have hsupp_sub : Function.support
      (fun x ↦ hsInner (Dv x) ((fderiv ℝ (radialCutoff R) x).smulRight (mollifyVec3 n v x - v x))) ⊆
      annulusAR R := by
    intro x hx; by_contra hxA
    have hf0 : fderiv ℝ (radialCutoff R) x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦
        hxA (tsupport_fderiv_radialCutoff_subset_annulusAR hR hm)
    exact hx (by dsimp only; rw [hf0, smulRight_zero_left, hsInner_zero_right])
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
    by_contra fun hne ↦ hx (hsupp_sub hne)]
  have hpt : ∀ x : Vec3,
      ‖hsInner (Dv x) ((fderiv ℝ (radialCutoff R) x).smulRight (mollifyVec3 n v x - v x))‖ ≤
        9 * Cζ * R⁻¹ * (‖Dv x‖ * ‖mollifyVec3 n v x - v x‖) := fun x ↦ by
    have hsm : ‖(fderiv ℝ (radialCutoff R) x).smulRight (mollifyVec3 n v x - v x)‖ ≤
        Cζ * R⁻¹ * ‖mollifyVec3 n v x - v x‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
      rw [smulRight_apply, norm_smul]
      calc ‖fderiv ℝ (radialCutoff R) x u‖ * ‖mollifyVec3 n v x - v x‖
          ≤ (‖fderiv ℝ (radialCutoff R) x‖ * ‖u‖) * ‖mollifyVec3 n v x - v x‖ :=
            mul_le_mul_of_nonneg_right ((fderiv ℝ (radialCutoff R) x).le_opNorm u) (norm_nonneg _)
        _ ≤ (Cζ * R⁻¹ * ‖u‖) * ‖mollifyVec3 n v x - v x‖ := by gcongr; exact hCζ hR x
        _ = Cζ * R⁻¹ * ‖mollifyVec3 n v x - v x‖ * ‖u‖ := by ring
    calc ‖hsInner (Dv x) ((fderiv ℝ (radialCutoff R) x).smulRight (mollifyVec3 n v x - v x))‖
        ≤ 9 * ‖Dv x‖ * ‖(fderiv ℝ (radialCutoff R) x).smulRight (mollifyVec3 n v x - v x)‖ :=
          abs_hsInner_le _ _
      _ ≤ 9 * ‖Dv x‖ * (Cζ * R⁻¹ * ‖mollifyVec3 n v x - v x‖) := by gcongr
      _ = 9 * Cζ * R⁻¹ * (‖Dv x‖ * ‖mollifyVec3 n v x - v x‖) := by ring
  have hcs := abs_integral_mul_le_sqrt (hDv_lp.restrict (annulusAR R)).norm
    ((hmn2_A n).sub hv2_A).norm
  have hnn_int : 0 ≤ ∫ x in annulusAR R, ‖Dv x‖ * ‖mollifyVec3 n v x - v x‖ :=
    integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hprod_int : IntegrableOn (fun x ↦ 9 * Cζ * R⁻¹ * (‖Dv x‖ * ‖mollifyVec3 n v x - v x‖))
      (annulusAR R) volume := by
    change Integrable _ (volume.restrict (annulusAR R))
    simpa only [Pi.mul_apply, Pi.sub_apply] using
      ((hDv_lp.restrict (annulusAR R)).norm.integrable_mul
        ((hmn2_A n).sub hv2_A).norm).const_mul (9 * Cζ * R⁻¹)
  calc ‖∫ x in annulusAR R,
          hsInner (Dv x) ((fderiv ℝ (radialCutoff R) x).smulRight (mollifyVec3 n v x - v x))‖
      ≤ ∫ x in annulusAR R,
          ‖hsInner (Dv x) ((fderiv ℝ (radialCutoff R) x).smulRight (mollifyVec3 n v x - v x))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x in annulusAR R, 9 * Cζ * R⁻¹ * (‖Dv x‖ * ‖mollifyVec3 n v x - v x‖) :=
        integral_mono hdiff.integrableOn.norm hprod_int hpt
    _ = 9 * Cζ * R⁻¹ * ∫ x in annulusAR R, ‖Dv x‖ * ‖mollifyVec3 n v x - v x‖ :=
        integral_const_mul _ _
    _ ≤ 9 * Cζ * R⁻¹ * (Real.sqrt (∫ x in annulusAR R, ‖Dv x‖ ^ 2) *
          Real.sqrt (∫ x in annulusAR R, ‖mollifyVec3 n v x - v x‖ ^ 2)) := by
        gcongr
        simpa only [abs_of_nonneg hnn_int, Pi.sub_apply] using hcs
    _ = 9 * Cζ * R⁻¹ * Real.sqrt (∫ x in annulusAR R, ‖Dv x‖ ^ 2) *
          Real.sqrt (∫ x in annulusAR R, ‖mollifyVec3 n v x - v x‖ ^ 2) := by ring

/-- Strong convergence of the cutoff convective integral $\int \zeta_R \langle D v_n(v), v \rangle$
as $n \to \infty$. -/
theorem tendsto_integral_cutoff_convection
    {v : Vec3 → Vec3} {Dv : Vec3 → (Vec3 →L[ℝ] Vec3)}
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v)
    (hDv : TauCeti.HasWeakFDerivOn volume ⊤ v Dv) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun n ↦ ∫ x, radialCutoff R x * ⟪fderiv ℝ (mollifyVec3 n v) x (v x), v x⟫_ℝ)
      atTop (𝓝 (∫ x, radialCutoff R x * ⟪Dv x (v x), v x⟫_ℝ)) := by
  have hDv_lp : MemLp Dv 2 volume := hv.memLp_weakFDeriv hDv
  have hv2_lp : MemLp (fun x ↦ ‖v x‖ ^ 2) 2 (volume.restrict (Metric.ball (0 : Vec3) R)) :=
    memLp_norm_sq_restrict_ball hv R
  have hdiff_mem : ∀ n, MemLp (fun x ↦ fderiv ℝ (mollifyVec3 n v) x - Dv x) 2 volume := fun n ↦
    (memLp_fderiv_mollifyVec3_two hv hDv n).sub hDv_lp
  have hlim_zero : Tendsto (fun n ↦ Real.sqrt (∫ x, ‖fderiv ℝ (mollifyVec3 n v) x - Dv x‖ ^ 2) *
      Real.sqrt (∫ x in Metric.ball (0 : Vec3) R, (‖v x‖ ^ 2) ^ 2)) atTop (𝓝 0) := by
    have hsq := (tendsto_integral_fderiv_mollifyVec3_sub_sq hv hDv).sqrt
    simpa using hsq.mul_const (Real.sqrt (∫ x in Metric.ball (0 : Vec3) R, (‖v x‖ ^ 2) ^ 2))
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim_zero
  have hint_fn : ∀ (G : Vec3 → (Vec3 →L[ℝ] Vec3)),
      MemLp G 2 (volume.restrict (Metric.ball (0 : Vec3) R)) →
      Integrable (fun x ↦ radialCutoff R x * ⟪G x (v x), v x⟫_ℝ) volume := by
    intro G hG
    have hprod := hG.norm.integrable_mul hv2_lp
    have hmeas : AEStronglyMeasurable (fun x ↦ radialCutoff R x * ⟪G x (v x), v x⟫_ℝ)
        (volume.restrict (Metric.ball (0 : Vec3) R)) := by
      refine (contDiff_radialCutoff hR).continuous.aestronglyMeasurable.restrict.mul ?_
      have hv_m : AEStronglyMeasurable v (volume.restrict (Metric.ball (0 : Vec3) R)) :=
        hv.memLp_six.aestronglyMeasurable.restrict
      exact (((ContinuousLinearMap.apply ℝ Vec3).flip).continuous₂.comp_aestronglyMeasurable₂
        hG.aestronglyMeasurable hv_m).inner hv_m
    have honB : IntegrableOn (fun x ↦ radialCutoff R x * ⟪G x (v x), v x⟫_ℝ)
        (Metric.ball (0 : Vec3) R) volume := by
      refine hprod.mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only [Pi.mul_apply]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (radialCutoff_nonneg hR x)]
      calc radialCutoff R x * |⟪G x (v x), v x⟫_ℝ|
          ≤ 1 * (‖G x (v x)‖ * ‖v x‖) :=
            mul_le_mul (radialCutoff_le_one hR x) (abs_real_inner_le_norm _ _)
              (abs_nonneg _) zero_le_one
        _ ≤ (‖G x‖ * ‖v x‖) * ‖v x‖ := by rw [one_mul]; gcongr; exact (G x).le_opNorm (v x)
        _ = ‖G x‖ * ‖v x‖ ^ 2 := by ring
    refine (integrableOn_iff_integrable_of_support_subset fun x hx ↦ ?_).mp honB
    by_contra hxB
    exact hx (by simp [radialCutoff_eq_zero_of_notMem_ball hR hxB])
  have hint_n := hint_fn (fderiv ℝ (mollifyVec3 n v))
    ((memLp_fderiv_mollifyVec3_two hv hDv n).restrict (Metric.ball (0 : Vec3) R))
  have hint_v := hint_fn Dv (hDv_lp.restrict (Metric.ball (0 : Vec3) R))
  have hdiff_int := hint_fn (fun x ↦ fderiv ℝ (mollifyVec3 n v) x - Dv x)
    ((hdiff_mem n).restrict (Metric.ball (0 : Vec3) R))
  have heq_sub : (∫ x, radialCutoff R x * ⟪fderiv ℝ (mollifyVec3 n v) x (v x), v x⟫_ℝ) -
      (∫ x, radialCutoff R x * ⟪Dv x (v x), v x⟫_ℝ) =
      ∫ x, radialCutoff R x * ⟪(fderiv ℝ (mollifyVec3 n v) x - Dv x) (v x), v x⟫_ℝ := by
    rw [← integral_sub hint_n hint_v]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [← mul_sub, sub_apply, inner_sub_left]
  rw [heq_sub]
  have hsupp_sub : Function.support
      (fun x ↦ radialCutoff R x * ⟪(fderiv ℝ (mollifyVec3 n v) x - Dv x) (v x), v x⟫_ℝ) ⊆
      Metric.ball (0 : Vec3) R := by
    intro x hx; by_contra hxB
    exact hx (by simp [radialCutoff_eq_zero_of_notMem_ball hR hxB])
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
    by_contra fun hne ↦ hx (hsupp_sub hne)]
  have hpt : ∀ x : Vec3,
      ‖radialCutoff R x * ⟪(fderiv ℝ (mollifyVec3 n v) x - Dv x) (v x), v x⟫_ℝ‖ ≤
        ‖fderiv ℝ (mollifyVec3 n v) x - Dv x‖ * ‖v x‖ ^ 2 := fun x ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (radialCutoff_nonneg hR x)]
    calc radialCutoff R x * |⟪(fderiv ℝ (mollifyVec3 n v) x - Dv x) (v x), v x⟫_ℝ|
        ≤ 1 * (‖(fderiv ℝ (mollifyVec3 n v) x - Dv x) (v x)‖ * ‖v x‖) :=
          mul_le_mul (radialCutoff_le_one hR x) (abs_real_inner_le_norm _ _)
            (abs_nonneg _) zero_le_one
      _ ≤ (‖fderiv ℝ (mollifyVec3 n v) x - Dv x‖ * ‖v x‖) * ‖v x‖ := by
          rw [one_mul]; gcongr; exact (fderiv ℝ (mollifyVec3 n v) x - Dv x).le_opNorm (v x)
      _ = ‖fderiv ℝ (mollifyVec3 n v) x - Dv x‖ * ‖v x‖ ^ 2 := by ring
  have hcs := abs_integral_mul_le_sqrt ((hdiff_mem n).restrict (Metric.ball (0 : Vec3) R)).norm
    hv2_lp
  have hnn_int : 0 ≤ ∫ x in Metric.ball (0 : Vec3) R,
      ‖fderiv ℝ (mollifyVec3 n v) x - Dv x‖ * ‖v x‖ ^ 2 :=
    integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _)
  have hprod_int : IntegrableOn (fun x ↦ ‖fderiv ℝ (mollifyVec3 n v) x - Dv x‖ * ‖v x‖ ^ 2)
      (Metric.ball (0 : Vec3) R) volume := by
    change Integrable _ (volume.restrict (Metric.ball (0 : Vec3) R))
    have hm := ((hdiff_mem n).restrict (Metric.ball (0 : Vec3) R)).norm.integrable_mul hv2_lp
    exact hm.congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hmono_int : ∫ x in Metric.ball (0 : Vec3) R, ‖fderiv ℝ (mollifyVec3 n v) x - Dv x‖ ^ 2 ≤
      ∫ x, ‖fderiv ℝ (mollifyVec3 n v) x - Dv x‖ ^ 2 :=
    setIntegral_le_integral ((hdiff_mem n).integrable_norm_pow (by norm_num))
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
  calc ‖∫ x in Metric.ball (0 : Vec3) R,
          radialCutoff R x * ⟪(fderiv ℝ (mollifyVec3 n v) x - Dv x) (v x), v x⟫_ℝ‖
      ≤ ∫ x in Metric.ball (0 : Vec3) R,
          ‖radialCutoff R x * ⟪(fderiv ℝ (mollifyVec3 n v) x - Dv x) (v x), v x⟫_ℝ‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x in Metric.ball (0 : Vec3) R, ‖fderiv ℝ (mollifyVec3 n v) x - Dv x‖ * ‖v x‖ ^ 2 :=
        integral_mono hdiff_int.integrableOn.norm hprod_int hpt
    _ ≤ Real.sqrt (∫ x in Metric.ball (0 : Vec3) R, ‖fderiv ℝ (mollifyVec3 n v) x - Dv x‖ ^ 2) *
          Real.sqrt (∫ x in Metric.ball (0 : Vec3) R, (‖v x‖ ^ 2) ^ 2) := by
        simpa only [abs_of_nonneg hnn_int, Real.norm_of_nonneg (sq_nonneg _)] using hcs
    _ ≤ Real.sqrt (∫ x, ‖fderiv ℝ (mollifyVec3 n v) x - Dv x‖ ^ 2) *
          Real.sqrt (∫ x in Metric.ball (0 : Vec3) R, (‖v x‖ ^ 2) ^ 2) := by
        gcongr

private lemma integrable_fderiv_convection_cutoff
    {v : Vec3 → Vec3} (hv : IncompressibleNavierStokes.MemDotH1Vec3 v) {R : ℝ} (hR : 0 < R)
    {w : Vec3 → Vec3} (hw : MemLp w 2 (volume.restrict (annulusAR R))) :
    Integrable (fun x ↦ fderiv ℝ (radialCutoff R) x (v x) * ⟪w x, v x⟫_ℝ) volume := by
  obtain ⟨Cζ, _, hCζ⟩ := exists_norm_fderiv_radialCutoff_le
  have hv2_lp : MemLp (fun x ↦ ‖v x‖ ^ 2) 2 (volume.restrict (annulusAR R)) :=
    (memLp_norm_sq_restrict_ball hv R).mono_measure
      (Measure.restrict_mono (annulusAR_subset_ball R) le_rfl)
  have hprod := hv2_lp.integrable_mul hw.norm
  have hmeas : AEStronglyMeasurable (fun x ↦ fderiv ℝ (radialCutoff R) x (v x) * ⟪w x, v x⟫_ℝ)
      (volume.restrict (annulusAR R)) := by
    have hv_m : AEStronglyMeasurable v (volume.restrict (annulusAR R)) :=
      hv.memLp_six.aestronglyMeasurable.restrict
    have hD_m : AEStronglyMeasurable (fun x ↦ fderiv ℝ (radialCutoff R) x (v x))
        (volume.restrict (annulusAR R)) :=
      (ContinuousLinearMap.apply ℝ ℝ).flip.continuous₂.comp_aestronglyMeasurable₂
        ((contDiff_radialCutoff hR).continuous_fderiv (by simp)).aestronglyMeasurable.restrict
        hv_m
    exact hD_m.mul (hw.aestronglyMeasurable.inner hv_m)
  have honA : IntegrableOn (fun x ↦ fderiv ℝ (radialCutoff R) x (v x) * ⟪w x, v x⟫_ℝ)
      (annulusAR R) volume := by
    refine (hprod.const_mul (Cζ * R⁻¹)).mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.mul_apply]
    rw [Real.norm_eq_abs, abs_mul]
    calc |fderiv ℝ (radialCutoff R) x (v x)| * |⟪w x, v x⟫_ℝ|
        ≤ (‖fderiv ℝ (radialCutoff R) x‖ * ‖v x‖) * (‖w x‖ * ‖v x‖) :=
          mul_le_mul ((fderiv ℝ (radialCutoff R) x).le_opNorm (v x)) (abs_real_inner_le_norm _ _)
            (abs_nonneg _) (by positivity)
      _ ≤ (Cζ * R⁻¹ * ‖v x‖) * (‖w x‖ * ‖v x‖) := by gcongr; exact hCζ hR x
      _ = Cζ * R⁻¹ * (‖v x‖ ^ 2 * ‖w x‖) := by ring
  refine (integrableOn_iff_integrable_of_support_subset fun x hx ↦ ?_).mp honA
  by_contra hxA
  have hf0 : fderiv ℝ (radialCutoff R) x = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm ↦
      hxA (tsupport_fderiv_radialCutoff_subset_annulusAR hR hm)
  exact hx (by simp [hf0])

/-- Strong convergence of the cutoff convective boundary integral
$\int (D\zeta_R(v)) \langle v_n, v \rangle \to \int (D\zeta_R(v)) \|v\|^2$ as $n \to \infty$. -/
theorem tendsto_integral_fderiv_convection_mollifyVec3
    {v : Vec3 → Vec3} (hv : IncompressibleNavierStokes.MemDotH1Vec3 v)
    {R : ℝ} (hR : 0 < R) :
    Tendsto (fun n ↦ ∫ x, fderiv ℝ (radialCutoff R) x (v x) * ⟪mollifyVec3 n v x, v x⟫_ℝ)
      atTop (𝓝 (∫ x, fderiv ℝ (radialCutoff R) x (v x) * ‖v x‖ ^ 2)) := by
  obtain ⟨Cζ, _, hCζ⟩ := exists_norm_fderiv_radialCutoff_le
  have hA_fin : volume (annulusAR R) < ⊤ := volume_annulusAR_lt_top R
  have : IsFiniteMeasure (volume.restrict (annulusAR R)) := ⟨by simp [hA_fin]⟩
  have hv2_A : MemLp v 2 (volume.restrict (annulusAR R)) := by
    simpa using hv.memLp_restrict_of_measure_lt_top hA_fin (by norm_num : (2 : ℝ) ≤ 6)
  have hmn2_A : ∀ n, MemLp (mollifyVec3 n v) 2 (volume.restrict (annulusAR R)) := fun n ↦
    memLp_mollifyVec3_two_restrict hv hA_fin n
  have hv_sq_A : MemLp (fun x ↦ ‖v x‖ ^ 2) 2 (volume.restrict (annulusAR R)) :=
    (memLp_norm_sq_restrict_ball hv R).mono_measure
      (Measure.restrict_mono (annulusAR_subset_ball R) le_rfl)
  have hlim_zero : Tendsto (fun n ↦ Cζ * R⁻¹ *
      Real.sqrt (∫ x in annulusAR R, (‖v x‖ ^ 2) ^ 2) *
        Real.sqrt (∫ x in annulusAR R, ‖mollifyVec3 n v x - v x‖ ^ 2)) atTop (𝓝 0) := by
    have hsq := (tendsto_setIntegral_norm_sq_mollifyVec3_sub hv hA_fin).sqrt
    simpa using hsq.const_mul (Cζ * R⁻¹ * Real.sqrt (∫ x in annulusAR R, (‖v x‖ ^ 2) ^ 2))
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim_zero
  have hint_n := integrable_fderiv_convection_cutoff hv hR (hmn2_A n)
  have hint_v := integrable_fderiv_convection_cutoff hv hR hv2_A
  have hdiff := integrable_fderiv_convection_cutoff hv hR ((hmn2_A n).sub hv2_A)
  have heq_sub : (∫ x, fderiv ℝ (radialCutoff R) x (v x) * ⟪mollifyVec3 n v x, v x⟫_ℝ) -
      (∫ x, fderiv ℝ (radialCutoff R) x (v x) * ‖v x‖ ^ 2) =
      ∫ x, fderiv ℝ (radialCutoff R) x (v x) * ⟪mollifyVec3 n v x - v x, v x⟫_ℝ := by
    have heqv : (fun x ↦ fderiv ℝ (radialCutoff R) x (v x) * ‖v x‖ ^ 2) =
        fun x ↦ fderiv ℝ (radialCutoff R) x (v x) * ⟪v x, v x⟫_ℝ := by
      ext x; rw [real_inner_self_eq_norm_sq]
    rw [heqv, ← integral_sub hint_n hint_v]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [← mul_sub, inner_sub_left]
  rw [heq_sub]
  have hsupp_sub : Function.support
      (fun x ↦ fderiv ℝ (radialCutoff R) x (v x) * ⟪mollifyVec3 n v x - v x, v x⟫_ℝ) ⊆
      annulusAR R := by
    intro x hx; by_contra hxA
    have hf0 : fderiv ℝ (radialCutoff R) x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦
        hxA (tsupport_fderiv_radialCutoff_subset_annulusAR hR hm)
    exact hx (by simp [hf0])
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
    by_contra fun hne ↦ hx (hsupp_sub hne)]
  have hpt : ∀ x : Vec3,
      ‖fderiv ℝ (radialCutoff R) x (v x) * ⟪mollifyVec3 n v x - v x, v x⟫_ℝ‖ ≤
        Cζ * R⁻¹ * (‖v x‖ ^ 2 * ‖mollifyVec3 n v x - v x‖) := fun x ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    calc |fderiv ℝ (radialCutoff R) x (v x)| * |⟪mollifyVec3 n v x - v x, v x⟫_ℝ|
        ≤ (‖fderiv ℝ (radialCutoff R) x‖ * ‖v x‖) * (‖mollifyVec3 n v x - v x‖ * ‖v x‖) :=
          mul_le_mul ((fderiv ℝ (radialCutoff R) x).le_opNorm (v x)) (abs_real_inner_le_norm _ _)
            (abs_nonneg _) (by positivity)
      _ ≤ (Cζ * R⁻¹ * ‖v x‖) * (‖mollifyVec3 n v x - v x‖ * ‖v x‖) := by gcongr; exact hCζ hR x
      _ = Cζ * R⁻¹ * (‖v x‖ ^ 2 * ‖mollifyVec3 n v x - v x‖) := by ring
  have hcs := abs_integral_mul_le_sqrt hv_sq_A ((hmn2_A n).sub hv2_A).norm
  have hnn_int : 0 ≤ ∫ x in annulusAR R, ‖v x‖ ^ 2 * ‖mollifyVec3 n v x - v x‖ :=
    integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (norm_nonneg _)
  have hprod_int : IntegrableOn (fun x ↦ Cζ * R⁻¹ * (‖v x‖ ^ 2 * ‖mollifyVec3 n v x - v x‖))
      (annulusAR R) volume := by
    change Integrable _ (volume.restrict (annulusAR R))
    simpa only [Pi.mul_apply, Pi.sub_apply] using
      (hv_sq_A.integrable_mul ((hmn2_A n).sub hv2_A).norm).const_mul (Cζ * R⁻¹)
  calc ‖∫ x in annulusAR R,
          fderiv ℝ (radialCutoff R) x (v x) * ⟪mollifyVec3 n v x - v x, v x⟫_ℝ‖
      ≤ ∫ x in annulusAR R,
          ‖fderiv ℝ (radialCutoff R) x (v x) * ⟪mollifyVec3 n v x - v x, v x⟫_ℝ‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x in annulusAR R, Cζ * R⁻¹ * (‖v x‖ ^ 2 * ‖mollifyVec3 n v x - v x‖) :=
        integral_mono hdiff.integrableOn.norm hprod_int hpt
    _ = Cζ * R⁻¹ * ∫ x in annulusAR R, ‖v x‖ ^ 2 * ‖mollifyVec3 n v x - v x‖ :=
        integral_const_mul _ _
    _ ≤ Cζ * R⁻¹ * (Real.sqrt (∫ x in annulusAR R, (‖v x‖ ^ 2) ^ 2) *
          Real.sqrt (∫ x in annulusAR R, ‖mollifyVec3 n v x - v x‖ ^ 2)) := by
        gcongr
        simpa only [abs_of_nonneg hnn_int, Real.norm_of_nonneg (sq_nonneg _), Pi.sub_apply]
          using hcs
    _ = Cζ * R⁻¹ * Real.sqrt (∫ x in annulusAR R, (‖v x‖ ^ 2) ^ 2) *
          Real.sqrt (∫ x in annulusAR R, ‖mollifyVec3 n v x - v x‖ ^ 2) := by ring

end Papers.arxiv_2609_06013
