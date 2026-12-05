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

public import Papers.arxiv_2609_28278.TangentialNormalVariation

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Exact Additive First Variation, Free Non-Stationarity, Forced and Pinned Problems

Exact first variation `δ F_CH[V] = 4π κ c₀ ⟨V(0), n(0)⟩` of the Canham--Helfrich functional
along arbitrary compactly supported `C²` additive variations `X_t = X + t V` of the NOO graph
immersion, together with free non-stationarity, point-force stationarity, and pinned-point
stationarity for Hao Wu, *The Naito--Okuda--Ouyang Biconcave Red Blood Cell Profile as a
Finite-Energy Unbranched Weak Immersion with Point-Force Residues*
(`JCP_rev10b-3-2-2.tex`, `arXiv:2609.28278`).

## Main declarations

- **Exact additive first variation**: `hasDerivAt_helfrichEnergy_additiveVariation_noo`.
- **Free non-stationarity and point-force magnitude**:
  `nooGraphImmersion_not_free_critical_point`, `abs_pointForce_eq`.
- **Point-forced variational problem**:
  `hasDerivAt_forcedHelfrichEnergy_additiveVariation_noo`,
  `forcedHelfrichEnergy_stationary_of_normalForce`,
  `forcedHelfrichEnergy_normal_stationary_iff`.
- **Pinned-point variational problem**:
  `hasDerivAt_helfrichEnergy_pinned_additiveVariation_noo`.

## Source correspondence

- Section 2.4 (`\eqref{eq:variationresidue}`, `\eqref{eq:force}`, lines 285–294):
  `hasDerivAt_helfrichEnergy_additiveVariation_noo`,
  `nooGraphImmersion_not_free_critical_point`, `abs_pointForce_eq`.
- Section 2.5.1 (`\eqref{eq:pointpotential}`, `\eqref{eq:forcebalance}`, lines 297–306):
  `hasDerivAt_forcedHelfrichEnergy_additiveVariation_noo`,
  `forcedHelfrichEnergy_stationary_of_normalForce`,
  `forcedHelfrichEnergy_normal_stationary_iff`.
- Section 2.5.2 (lines 308–310):
  `hasDerivAt_helfrichEnergy_pinned_additiveVariation_noo`.
-/

public section

namespace Papers.arxiv_2609_28278

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

/-! ### Radial derivative bound for the NOO unit normal -/

private lemma exists_bound_deriv_nooUnitNormal_radial {c₀ ρB z₀ R r₁ : ℝ} (hρB : 0 < ρB)
    (hr₁ : 0 < r₁) (hr₁R : r₁ < R) (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Ioo 0 r₁, ∀ θ : ℝ,
      ‖deriv (fun ρ : ℝ ↦ unitNormal (nooGraphImmersion c₀ ρB z₀) (polarPlaneVec ρ θ)) ε‖ ≤
        C * (1 + |Real.log ε|) := by
  obtain ⟨m, hm_pos, hm_le⟩ := exists_cosPsi_pos_lowerBound hρB hr₁ hr₁R hq
  obtain ⟨M, hM_nn, hM_le⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ ε ∈ Ioo 0 r₁, |nooQ c₀ ρB ε| ≤ M :=
    ⟨1, zero_le_one, fun ε hε ↦ (hq ε ⟨hε.1, hε.2.trans hr₁R⟩).le⟩
  let Klog : ℝ := |Real.log ρB|
  let C : ℝ := 2 * |c₀| * (1 + Klog + 1) + |c₀| * M / m * (1 + Klog + 1)
  refine ⟨C, by positivity, fun ε hε θ ↦ ?_⟩
  have hεR : ε ∈ Ioo 0 R := ⟨hε.1, hε.2.trans hr₁R⟩
  have hcos_pos : 0 < nooCosPsi c₀ ρB ε := nooCosPsi_pos_of_abs_lt_one (hq ε hεR)
  have hcos_ge : m ≤ nooCosPsi c₀ ρB ε := hm_le ε ⟨hε.1.le, hε.2.le⟩
  have hev : (fun ρ : ℝ ↦ unitNormal (nooGraphImmersion c₀ ρB z₀) (polarPlaneVec ρ θ)) =ᶠ[𝓝 ε]
      fun ρ ↦ (-nooQ c₀ ρB ρ * Real.cos θ) • space3Vec 1 0 0 +
        (-nooQ c₀ ρB ρ * Real.sin θ) • space3Vec 0 1 0 +
        nooCosPsi c₀ ρB ρ • space3Vec 0 0 1 := by
    filter_upwards [Ioo_mem_nhds hε.1 (hε.2.trans hr₁R)] with ρ hρ
    have hnorm : ‖polarPlaneVec ρ θ‖ = ρ := norm_polarPlaneVec hρ.1.le θ
    rw [nooGraphImmersion_unitNormal_eq hρB hq (by rw [hnorm]; exact hρ)]
    ext k
    fin_cases k <;>
      simp [hnorm, polarPlaneVec_apply_zero, polarPlaneVec_apply_one, nooQ_def] <;>
      ring
  have hq_d : HasDerivAt (nooQ c₀ ρB) (c₀ * (nooLog ρB ε + 1)) ε :=
    hasDerivAt_nooQ c₀ hρB hε.1
  have hcos_d : HasDerivAt (nooCosPsi c₀ ρB)
      (-(nooQ c₀ ρB ε * (c₀ * (nooLog ρB ε + 1))) / nooCosPsi c₀ ρB ε) ε := by
    have h1 : HasDerivAt (fun ρ ↦ 1 - nooQ c₀ ρB ρ ^ 2)
        (-(2 * nooQ c₀ ρB ε * (c₀ * (nooLog ρB ε + 1)))) ε := by
      have := (hq_d.pow 2).const_sub 1
      refine this.congr_deriv ?_; rw [Nat.cast_ofNat]; ring
    have hne : 1 - nooQ c₀ ρB ε ^ 2 ≠ 0 := by
      have h := hq ε hεR; rw [abs_lt] at h; nlinarith
    have hsq := h1.sqrt hne
    have hfun : nooCosPsi c₀ ρB = fun ρ ↦ Real.sqrt (1 - nooQ c₀ ρB ρ ^ 2) :=
      funext (nooCosPsi_def c₀ ρB)
    rw [hfun]
    refine hsq.congr_deriv ?_
    have hsq_ne : Real.sqrt (1 - nooQ c₀ ρB ε ^ 2) ≠ 0 := by
      rw [← nooCosPsi_def]; exact hcos_pos.ne'
    dsimp only
    field_simp [hsq_ne]
  have h0 : HasDerivAt (fun ρ ↦ (-nooQ c₀ ρB ρ * Real.cos θ) • space3Vec 1 0 0)
      ((-(c₀ * (nooLog ρB ε + 1)) * Real.cos θ) • space3Vec 1 0 0) ε :=
    (hq_d.neg.mul_const (Real.cos θ)).smul_const _
  have h1 : HasDerivAt (fun ρ ↦ (-nooQ c₀ ρB ρ * Real.sin θ) • space3Vec 0 1 0)
      ((-(c₀ * (nooLog ρB ε + 1)) * Real.sin θ) • space3Vec 0 1 0) ε :=
    (hq_d.neg.mul_const (Real.sin θ)).smul_const _
  have h2 : HasDerivAt (fun ρ ↦ nooCosPsi c₀ ρB ρ • space3Vec 0 0 1)
      ((-(nooQ c₀ ρB ε * (c₀ * (nooLog ρB ε + 1))) / nooCosPsi c₀ ρB ε) • space3Vec 0 0 1) ε :=
    hcos_d.smul_const _
  have htot := ((h0.add h1).add h2).congr_of_eventuallyEq hev
  rw [htot.deriv]
  have hn100 : ‖space3Vec 1 0 0‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]
  have hn010 : ‖space3Vec 0 1 0‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]
  have hn001 : ‖space3Vec 0 0 1‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]
  have hlog : |nooLog ρB ε + 1| ≤ (1 + Klog + 1) * (1 + |Real.log ε|) := by
    have hL : |nooLog ρB ε| ≤ |Real.log ε| + Klog := by
      rw [nooLog_def, Real.log_div hε.1.ne' hρB.ne']
      exact abs_sub _ _
    calc |nooLog ρB ε + 1| ≤ |nooLog ρB ε| + |1| := abs_add_le (nooLog ρB ε) 1
      _ = |nooLog ρB ε| + 1 := by rw [abs_one]
      _ ≤ |Real.log ε| + Klog + 1 := by linarith
      _ ≤ (1 + Klog + 1) * (1 + |Real.log ε|) := by
          nlinarith [abs_nonneg (Real.log ε), abs_nonneg (Real.log ρB)]
  have hb0 : ‖(-(c₀ * (nooLog ρB ε + 1)) * Real.cos θ) • space3Vec 1 0 0‖ ≤
      |c₀| * (1 + Klog + 1) * (1 + |Real.log ε|) := by
    rw [norm_smul, hn100, mul_one, Real.norm_eq_abs, abs_mul, abs_neg, abs_mul]
    calc |c₀| * |nooLog ρB ε + 1| * |Real.cos θ|
        ≤ |c₀| * |nooLog ρB ε + 1| * 1 := by gcongr; exact Real.abs_cos_le_one θ
      _ ≤ |c₀| * ((1 + Klog + 1) * (1 + |Real.log ε|)) := by rw [mul_one]; gcongr
      _ = |c₀| * (1 + Klog + 1) * (1 + |Real.log ε|) := by ring
  have hb1 : ‖(-(c₀ * (nooLog ρB ε + 1)) * Real.sin θ) • space3Vec 0 1 0‖ ≤
      |c₀| * (1 + Klog + 1) * (1 + |Real.log ε|) := by
    rw [norm_smul, hn010, mul_one, Real.norm_eq_abs, abs_mul, abs_neg, abs_mul]
    calc |c₀| * |nooLog ρB ε + 1| * |Real.sin θ|
        ≤ |c₀| * |nooLog ρB ε + 1| * 1 := by gcongr; exact Real.abs_sin_le_one θ
      _ ≤ |c₀| * ((1 + Klog + 1) * (1 + |Real.log ε|)) := by rw [mul_one]; gcongr
      _ = |c₀| * (1 + Klog + 1) * (1 + |Real.log ε|) := by ring
  have hb2 : ‖(-(nooQ c₀ ρB ε * (c₀ * (nooLog ρB ε + 1))) / nooCosPsi c₀ ρB ε) • space3Vec 0 0 1‖ ≤
      (|c₀| * M / m * (1 + Klog + 1)) * (1 + |Real.log ε|) := by
    rw [norm_smul, hn001, mul_one, Real.norm_eq_abs, abs_div, abs_neg, abs_mul, abs_mul,
      abs_of_pos hcos_pos]
    have hq_le := hM_le ε hε
    have hnum : |nooQ c₀ ρB ε| * (|c₀| * |nooLog ρB ε + 1|) ≤
        M * (|c₀| * ((1 + Klog + 1) * (1 + |Real.log ε|))) := by
      gcongr
    have hdiv : |nooQ c₀ ρB ε| * (|c₀| * |nooLog ρB ε + 1|) / nooCosPsi c₀ ρB ε ≤
        M * (|c₀| * ((1 + Klog + 1) * (1 + |Real.log ε|))) / m :=
      div_le_div₀ (by positivity) hnum hm_pos hcos_ge
    exact hdiv.trans_eq (by ring)
  have htri : ‖((-(c₀ * (nooLog ρB ε + 1)) * Real.cos θ) • space3Vec 1 0 0 +
        (-(c₀ * (nooLog ρB ε + 1)) * Real.sin θ) • space3Vec 0 1 0) +
      (-(nooQ c₀ ρB ε * (c₀ * (nooLog ρB ε + 1))) / nooCosPsi c₀ ρB ε) • space3Vec 0 0 1‖ ≤
      ‖(-(c₀ * (nooLog ρB ε + 1)) * Real.cos θ) • space3Vec 1 0 0‖ +
      ‖(-(c₀ * (nooLog ρB ε + 1)) * Real.sin θ) • space3Vec 0 1 0‖ +
      ‖(-(nooQ c₀ ρB ε * (c₀ * (nooLog ρB ε + 1))) / nooCosPsi c₀ ρB ε) • space3Vec 0 0 1‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  dsimp only [C]
  linarith

/-! ### Exact additive first variation -/

/-- Exact first variation of the Canham--Helfrich functional along any compactly supported `C²`
additive variation `X_t = X + t V` of the NOO graph immersion (`\eqref{eq:variationresidue}`,
Section 2.4):
`(d/dt)|_{t=0} F_CH[X + t V] = 4π κ c₀ ⟨V(0), n(0)⟩`. -/
theorem hasDerivAt_helfrichEnergy_additiveVariation_noo {κ c₀ ρB z₀ R : ℝ}
    (hρB : 0 < ρB) (hR : 0 < R) (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1)
    {S : Set Plane2} (hS : MeasurableSet S) (hRS : Metric.ball (0 : Plane2) R ⊆ S)
    (hInt : IntegrableOn (fun x ↦
      (twoMeanCurvature (nooGraphImmersion c₀ ρB z₀) x - c₀) ^ 2 *
        areaDensity (nooGraphImmersion c₀ ρB z₀) x) S)
    {V : Plane2 → Space3} (hV : ContDiff ℝ 2 V) (hcV : HasCompactSupport V)
    (hsuppV : tsupport V ⊆ Metric.ball (0 : Plane2) R) :
    HasDerivAt
      (fun t ↦ helfrichEnergy κ c₀ S (additiveVariation (nooGraphImmersion c₀ ρB z₀) V t))
      (4 * Real.pi * κ * c₀ * inner ℝ (V 0) (unitNormal (nooGraphImmersion c₀ ρB z₀) 0)) 0 := by
  classical
  let X := nooGraphImmersion c₀ ρB z₀
  let U : Set Plane2 := {x : Plane2 | 0 < ‖x‖ ∧ ‖x‖ < R}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hX4 : ContDiffOn ℝ 4 X U := contDiffOn_nooGraphImmersion hρB hq 4
  have hX3 : ContDiffOn ℝ 3 X U := hX4.of_le (by norm_num)
  have hX2 : ContDiffOn ℝ 2 X U := hX4.of_le (by norm_num)
  have hX_sum : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) X U := by convert hX2; norm_num
  have hx_ne : ∀ x ∈ U, areaDensity X x ≠ 0 := fun x hx ↦
    nooGraphImmersion_areaDensity_ne_zero hρB hq hx.2
  refine hasDerivAt_helfrichEnergy_additiveVariation_of_tendsto hρB hR hq hS hRS hInt hV hcV
    hsuppV ?_
  obtain ⟨r₁, hr₁_pos, hr₁R, hK_sub⟩ :
      ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ < R ∧ tsupport V ⊆ Metric.ball (0 : Plane2) r₁ := by
    rcases (tsupport V).eq_empty_or_nonempty with hemp | hne
    · exact ⟨R / 2, by positivity, by linarith, by simp [hemp]⟩
    · obtain ⟨r₁, ⟨h1, h2⟩, hsub⟩ :=
        exists_ball_radius_of_compact_subset hcV.isCompact hsuppV hne
      exact ⟨r₁, h1, h2, hsub⟩
  let ξ : Plane2 → Plane2 := tangField X V
  let η : Plane2 → ℝ := fun y ↦ inner ℝ (V y) (unitNormal X y)
  let e : Plane2 → ℝ := fun y ↦ (twoMeanCurvature X y - c₀) ^ 2 * areaDensity X y
  let F : Fin 2 → Plane2 → ℝ := fun i y ↦
    if y ∈ U then
      e y * ξ y i +
      2 * (areaDensity X y * ∑ j : Fin 2, (immersionMetric X y)⁻¹ i j *
        ((twoMeanCurvature X y - c₀) * fderiv ℝ η y (planeBasisVec j) -
          η y * fderiv ℝ (twoMeanCurvature X) y (planeBasisVec j)))
    else 0
  have hF_cd : ∀ i : Fin 2, ContDiffOn ℝ 1 (F i) U := by
    intro i x hx
    have hxU := hU_open.mem_nhds hx
    have hev : F i =ᶠ[𝓝 x] fun y ↦
        e y * ξ y i +
        2 * (areaDensity X y * ∑ j : Fin 2, (immersionMetric X y)⁻¹ i j *
          ((twoMeanCurvature X y - c₀) * fderiv ℝ η y (planeBasisVec j) -
            η y * fderiv ℝ (twoMeanCurvature X) y (planeBasisVec j))) := by
      filter_upwards [hxU] with y hy; simp [F, hy]
    refine (ContDiffAt.congr_of_eventuallyEq ?_ hev).contDiffWithinAt
    have hρ_cd := (contDiffOn_areaDensity hU_open hX_sum hx_ne).contDiffAt hxU
    have h2H_cd := (contDiffOn_twoMeanCurvature hU_open hX4 hx_ne).contDiffAt hxU
    have he_cd : ContDiffAt ℝ 1 e x :=
      (((h2H_cd.of_le (by norm_num)).sub contDiffAt_const).pow 2).mul hρ_cd
    have hξ_cd : ContDiffAt ℝ 1 (fun y ↦ ξ y i) x := by
      let proj_i : Plane2 →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
          (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap
      exact proj_i.contDiff.contDiffAt.comp x
        ((contDiffAt_tangField hU_open hX3 hx_ne hV hx).of_le (by norm_num))
    have hη_cd := contDiffAt_normalTrace hU_open hX3 hx_ne hV hx
    have hginv := fun j ↦ (contDiffOn_inv_immersionMetric hU_open hX2 hx_ne i j).contDiffAt hxU
    exact (he_cd.mul hξ_cd).add (contDiffAt_const.mul (hρ_cd.mul (ContDiffAt.sum fun j _ ↦
      (hginv j).mul ((((h2H_cd.of_le (by norm_num)).sub contDiffAt_const).mul
        ((hη_cd.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const)).sub
        ((hη_cd.of_le (by norm_num)).mul
          ((h2H_cd.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const))))))
  have hF_vanish : ∀ x : Plane2, r₁ ≤ ‖x‖ → F 0 x = 0 ∧ F 1 x = 0 := by
    intro x hx_ge
    have hx_not_mem : x ∉ tsupport V := fun hm ↦
      not_lt_of_ge hx_ge (by simpa [Metric.mem_ball, dist_zero_right] using hK_sub hm)
    have hV_ev0 : V =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx_not_mem
    have hV0 : V x = 0 := hV_ev0.self_of_nhds
    have hη_ev0 : η =ᶠ[𝓝 x] 0 := hV_ev0.mono fun y hy ↦ by simp [η, hy]
    have hη0 : η x = 0 := hη_ev0.self_of_nhds
    have hdη0 : fderiv ℝ η x = 0 := by
      rw [hη_ev0.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
    constructor <;> (
      dsimp only [F]
      split_ifs
      · simp [ξ, tangField_apply, hV0, hη0, hdη0]
      · rfl)
  have hpt_div : ∀ x ∈ U,
      deriv (fun t ↦ (twoMeanCurvature (additiveVariation X V t) x - c₀) ^ 2 *
          areaDensity (additiveVariation X V t) x) 0 =
        fderiv ℝ (F 0) x (planeBasisVec 0) + fderiv ℝ (F 1) x (planeBasisVec 1) := by
    intro x hx
    have hxU := hU_open.mem_nhds hx
    have hraw := deriv_helfrichDensity_additiveVariation_noo_eq_div (c₀ := c₀) (z₀ := z₀)
      hρB hq hV hx
    have hev : ∀ i : Fin 2, F i =ᶠ[𝓝 x] fun y ↦
        e y * ξ y i +
        2 * (areaDensity X y * ∑ j : Fin 2, (immersionMetric X y)⁻¹ i j *
          ((twoMeanCurvature X y - c₀) * fderiv ℝ η y (planeBasisVec j) -
            η y * fderiv ℝ (twoMeanCurvature X) y (planeBasisVec j))) := fun i ↦ by
      filter_upwards [hxU] with y hy; simp [F, hy]
    rw [(hev 0).fderiv_eq, (hev 1).fderiv_eq]
    exact hraw
  -- Annulus boundary reduction for `0 < ε < r₁`
  have hAnn : ∀ ε ∈ Ioo 0 r₁,
      (κ / 2) * ∫ x in {x : Plane2 | ε < ‖x‖ ∧ ‖x‖ < R},
          deriv (fun t ↦ (twoMeanCurvature (additiveVariation X V t) x - c₀) ^ 2 *
            areaDensity (additiveVariation X V t) x) 0 =
        -(κ / 2) * (∫ θ in (-Real.pi)..Real.pi,
          e (polarPlaneVec ε θ) *
            (ξ (polarPlaneVec ε θ) 0 * Real.cos θ + ξ (polarPlaneVec ε θ) 1 * Real.sin θ) * ε) -
        κ * (∫ θ in (-Real.pi)..Real.pi,
          (twoMeanCurvature X (polarPlaneVec ε θ) - c₀) *
            (nooCosPsi c₀ ρB ε * deriv (fun ρ ↦ η (polarPlaneVec ρ θ)) ε) * ε) +
        κ * ∫ θ in (-Real.pi)..Real.pi,
          η (polarPlaneVec ε θ) * (nooCosPsi c₀ ρB ε * (2 * c₀)) := by
    intro ε hε
    have hεR : ε < R := hε.2.trans hr₁R
    have hA_meas : MeasurableSet {x : Plane2 | ε < ‖x‖ ∧ ‖x‖ < R} :=
      ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)).measurableSet
    have hdiv := integral_annulus_div_plane2 hε.1 hε.2 hr₁R (hF_cd 0) (hF_cd 1) hF_vanish
    have hcongr : ∫ x in {x : Plane2 | ε < ‖x‖ ∧ ‖x‖ < R},
        deriv (fun t ↦ (twoMeanCurvature (additiveVariation X V t) x - c₀) ^ 2 *
          areaDensity (additiveVariation X V t) x) 0 =
        ∫ x in {x : Plane2 | ε < ‖x‖ ∧ ‖x‖ < R},
          (fderiv ℝ (F 0) x (planeBasisVec 0) + fderiv ℝ (F 1) x (planeBasisVec 1)) :=
      setIntegral_congr_fun hA_meas fun x hx ↦ hpt_div x ⟨hε.1.trans hx.1, hx.2⟩
    rw [hcongr, hdiv]
    have hpt_bd : ∀ θ : ℝ,
        (F 0 (polarPlaneVec ε θ) * Real.cos θ + F 1 (polarPlaneVec ε θ) * Real.sin θ) * ε =
          e (polarPlaneVec ε θ) *
            (ξ (polarPlaneVec ε θ) 0 * Real.cos θ + ξ (polarPlaneVec ε θ) 1 * Real.sin θ) * ε +
          2 * ((twoMeanCurvature X (polarPlaneVec ε θ) - c₀) *
            (nooCosPsi c₀ ρB ε * deriv (fun ρ ↦ η (polarPlaneVec ρ θ)) ε) * ε) -
          2 * (η (polarPlaneVec ε θ) * (nooCosPsi c₀ ρB ε * (2 * c₀))) := by
      intro θ
      let x := polarPlaneVec ε θ
      have hx_norm : ‖x‖ = ε := norm_polarPlaneVec hε.1.le θ
      have hxU : x ∈ U := ⟨by rw [hx_norm]; exact hε.1, by rw [hx_norm]; exact hεR⟩
      have hwt := nooGraphImmersion_areaDensity_smul_inv_metric (z₀ := z₀) hρB hq hxU
      have hcos_pos : 0 < nooCosPsi c₀ ρB ε := nooCosPsi_pos_of_abs_lt_one (hq ε ⟨hε.1, hεR⟩)
      have hcos_sq : nooCosPsi c₀ ρB ε ^ 2 = 1 - (c₀ * ε * nooLog ρB ε) ^ 2 := by
        rw [nooCosPsi_def, Real.sq_sqrt (by nlinarith [abs_lt.mp (hq ε ⟨hε.1, hεR⟩)]), nooQ_def]
      have hradial : ∀ g : Fin 2 → ℝ,
          (areaDensity X x * ∑ j : Fin 2, (immersionMetric X x)⁻¹ 0 j * g j) * Real.cos θ +
          (areaDensity X x * ∑ j : Fin 2, (immersionMetric X x)⁻¹ 1 j * g j) * Real.sin θ =
            nooCosPsi c₀ ρB ε * (g 0 * Real.cos θ + g 1 * Real.sin θ) := by
        intro g
        have h00 := congrFun (congrFun hwt 0) 0
        have h01 := congrFun (congrFun hwt 0) 1
        have h10 := congrFun (congrFun hwt 1) 0
        have h11 := congrFun (congrFun hwt 1) 1
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, ↓reduceIte,
          zero_ne_one, one_ne_zero, hx_norm,
          polarPlaneVec_apply_zero, polarPlaneVec_apply_one, x] at h00 h01 h10 h11
        rw [Fin.sum_univ_two, Fin.sum_univ_two]
        have hlin :
            (areaDensity X x * ((immersionMetric X x)⁻¹ 0 0 * g 0 +
                (immersionMetric X x)⁻¹ 0 1 * g 1)) * Real.cos θ +
            (areaDensity X x * ((immersionMetric X x)⁻¹ 1 0 * g 0 +
                (immersionMetric X x)⁻¹ 1 1 * g 1)) * Real.sin θ =
            (areaDensity X x * (immersionMetric X x)⁻¹ 0 0) * g 0 * Real.cos θ +
            (areaDensity X x * (immersionMetric X x)⁻¹ 0 1) * g 1 * Real.cos θ +
            (areaDensity X x * (immersionMetric X x)⁻¹ 1 0) * g 0 * Real.sin θ +
            (areaDensity X x * (immersionMetric X x)⁻¹ 1 1) * g 1 * Real.sin θ := by ring
        rw [hlin, h00, h01, h10, h11]
        have hsc := Real.cos_sq_add_sin_sq θ
        field_simp [hcos_pos.ne']
        rw [hcos_sq]
        linear_combination -(c₀ ^ 2 * nooLog ρB ε ^ 2 * ε ^ 2 *
          (g 0 * Real.cos θ + g 1 * Real.sin θ)) * hsc
      have hdη_rad : fderiv ℝ η x (planeBasisVec 0) * Real.cos θ +
          fderiv ℝ η x (planeBasisVec 1) * Real.sin θ =
          deriv (fun ρ ↦ η (polarPlaneVec ρ θ)) ε := by
        have hη_at := contDiffAt_normalTrace hU_open hX3 hx_ne hV hxU
        have hcomp := hasDerivAt_polar_radial (hη_at.differentiableAt (by norm_num))
        rw [hcomp.deriv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        dsimp only [η, x]
        ring
      have hd2H_rad : fderiv ℝ (twoMeanCurvature X) x (planeBasisVec 0) * Real.cos θ +
          fderiv ℝ (twoMeanCurvature X) x (planeBasisVec 1) * Real.sin θ = 2 * c₀ / ε := by
        have h2H_at :=
          (contDiffOn_twoMeanCurvature hU_open hX4 hx_ne).contDiffAt (hU_open.mem_nhds hxU)
        have hcomp := hasDerivAt_polar_radial (h2H_at.differentiableAt (by norm_num))
        have hev2H : (fun ρ ↦ twoMeanCurvature X (polarPlaneVec ρ θ)) =ᶠ[𝓝 ε]
            fun ρ ↦ c₀ * (2 * nooLog ρB ρ + 1) := by
          filter_upwards [Ioo_mem_nhds hε.1 hεR] with ρ hρ
          have hn : ‖polarPlaneVec ρ θ‖ = ρ := norm_polarPlaneVec hρ.1.le θ
          rw [nooGraphImmersion_twoMeanCurvature_eq hρB hq (by rw [hn]; exact hρ), hn]
        have hder : HasDerivAt (fun ρ ↦ c₀ * (2 * nooLog ρB ρ + 1)) (2 * c₀ / ε) ε := by
          have h := (((hasDerivAt_nooLog hρB hε.1).const_mul 2).add_const 1).const_mul c₀
          refine h.congr_deriv ?_; ring
        have heq := hcomp.unique (hder.congr_of_eventuallyEq hev2H)
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at heq
        dsimp only [x]
        linarith
      have hxU' : polarPlaneVec ε θ ∈ U := hxU
      have hF0 : F 0 x = e x * ξ x 0 +
          2 * (areaDensity X x * ∑ j : Fin 2, (immersionMetric X x)⁻¹ 0 j *
            ((twoMeanCurvature X x - c₀) * fderiv ℝ η x (planeBasisVec j) -
              η x * fderiv ℝ (twoMeanCurvature X) x (planeBasisVec j))) := by
        dsimp only [F]; split_ifs; rfl
      have hF1 : F 1 x = e x * ξ x 1 +
          2 * (areaDensity X x * ∑ j : Fin 2, (immersionMetric X x)⁻¹ 1 j *
            ((twoMeanCurvature X x - c₀) * fderiv ℝ η x (planeBasisVec j) -
              η x * fderiv ℝ (twoMeanCurvature X) x (planeBasisVec j))) := by
        dsimp only [F]; split_ifs; rfl
      change (F 0 x * Real.cos θ + F 1 x * Real.sin θ) * ε = _
      rw [hF0, hF1]
      have hrad := hradial (fun j ↦ (twoMeanCurvature X x - c₀) * fderiv ℝ η x (planeBasisVec j) -
        η x * fderiv ℝ (twoMeanCurvature X) x (planeBasisVec j))
      have hcomb :
          ((twoMeanCurvature X x - c₀) * fderiv ℝ η x (planeBasisVec 0) -
            η x * fderiv ℝ (twoMeanCurvature X) x (planeBasisVec 0)) * Real.cos θ +
          ((twoMeanCurvature X x - c₀) * fderiv ℝ η x (planeBasisVec 1) -
            η x * fderiv ℝ (twoMeanCurvature X) x (planeBasisVec 1)) * Real.sin θ =
          (twoMeanCurvature X x - c₀) * deriv (fun ρ ↦ η (polarPlaneVec ρ θ)) ε -
            η x * (2 * c₀ / ε) := by
        calc _ = (twoMeanCurvature X x - c₀) *
              (fderiv ℝ η x (planeBasisVec 0) * Real.cos θ +
                fderiv ℝ η x (planeBasisVec 1) * Real.sin θ) -
            η x * (fderiv ℝ (twoMeanCurvature X) x (planeBasisVec 0) * Real.cos θ +
              fderiv ℝ (twoMeanCurvature X) x (planeBasisVec 1) * Real.sin θ) := by ring
          _ = _ := by rw [hdη_rad, hd2H_rad]
      have hsplit :
          ((e x * ξ x 0 + 2 * (areaDensity X x * ∑ j : Fin 2, (immersionMetric X x)⁻¹ 0 j *
              ((twoMeanCurvature X x - c₀) * fderiv ℝ η x (planeBasisVec j) -
                η x * fderiv ℝ (twoMeanCurvature X) x (planeBasisVec j)))) * Real.cos θ +
           (e x * ξ x 1 + 2 * (areaDensity X x * ∑ j : Fin 2, (immersionMetric X x)⁻¹ 1 j *
              ((twoMeanCurvature X x - c₀) * fderiv ℝ η x (planeBasisVec j) -
                η x * fderiv ℝ (twoMeanCurvature X) x (planeBasisVec j)))) * Real.sin θ) * ε =
          e x * (ξ x 0 * Real.cos θ + ξ x 1 * Real.sin θ) * ε +
          2 * (((areaDensity X x * ∑ j : Fin 2, (immersionMetric X x)⁻¹ 0 j *
              ((twoMeanCurvature X x - c₀) * fderiv ℝ η x (planeBasisVec j) -
                η x * fderiv ℝ (twoMeanCurvature X) x (planeBasisVec j))) * Real.cos θ +
            (areaDensity X x * ∑ j : Fin 2, (immersionMetric X x)⁻¹ 1 j *
              ((twoMeanCurvature X x - c₀) * fderiv ℝ η x (planeBasisVec j) -
                η x * fderiv ℝ (twoMeanCurvature X) x (planeBasisVec j))) * Real.sin θ) * ε) := by
        ring
      rw [hsplit, hrad, hcomb]
      dsimp only [x]
      have hε_ne : ε ≠ 0 := hε.1.ne'
      field_simp [hε_ne]
      ring
    have hpol_U : ∀ θ : ℝ, polarPlaneVec ε θ ∈ U := fun θ ↦
      ⟨by rw [norm_polarPlaneVec hε.1.le θ]; exact hε.1,
       by rw [norm_polarPlaneVec hε.1.le θ]; exact hεR⟩
    have hpol_cont : Continuous (fun θ : ℝ ↦ polarPlaneVec ε θ) :=
      continuous_polarPlaneVec_uncurry.comp (continuous_const.prodMk continuous_id)
    have h_int1 : IntervalIntegrable (fun θ ↦ e (polarPlaneVec ε θ) *
        (ξ (polarPlaneVec ε θ) 0 * Real.cos θ + ξ (polarPlaneVec ε θ) 1 * Real.sin θ) * ε)
        volume (-Real.pi) Real.pi := by
      refine Continuous.intervalIntegrable ?_ _ _
      have he_c : Continuous (fun θ ↦ e (polarPlaneVec ε θ)) := by
        have h2H_c := (contDiffOn_twoMeanCurvature hU_open hX4 hx_ne).continuousOn
        have hρ_c := (contDiffOn_areaDensity hU_open hX_sum hx_ne).continuousOn
        have he_contOn : ContinuousOn e U := ((h2H_c.sub continuousOn_const).pow 2).mul hρ_c
        exact he_contOn.comp_continuous hpol_cont hpol_U
      have hξ_c : ∀ i : Fin 2, Continuous (fun θ ↦ ξ (polarPlaneVec ε θ) i) := fun i ↦ by
        have hξ_contOn : ContinuousOn (fun y ↦ ξ y i) U := fun y hy ↦ by
          let proj_i : Plane2 →L[ℝ] ℝ :=
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
              (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap
          exact (proj_i.continuous.continuousAt.comp
            (contDiffAt_tangField hU_open hX3 hx_ne hV hy).continuousAt).continuousWithinAt
        exact hξ_contOn.comp_continuous hpol_cont hpol_U
      exact (he_c.mul
        (((hξ_c 0).mul Real.continuous_cos).add ((hξ_c 1).mul Real.continuous_sin))).mul
        continuous_const
    have h_int2 : IntervalIntegrable (fun θ ↦ 2 * ((twoMeanCurvature X (polarPlaneVec ε θ) - c₀) *
        (nooCosPsi c₀ ρB ε * deriv (fun ρ ↦ η (polarPlaneVec ρ θ)) ε) * ε))
        volume (-Real.pi) Real.pi := by
      refine Continuous.intervalIntegrable ?_ _ _
      have h2H_c : Continuous (fun θ ↦ twoMeanCurvature X (polarPlaneVec ε θ) - c₀) :=
        ((contDiffOn_twoMeanCurvature hU_open hX4 hx_ne).continuousOn.sub
          continuousOn_const).comp_continuous hpol_cont hpol_U
      have hdη_c : Continuous (fun θ ↦ deriv (fun ρ ↦ η (polarPlaneVec ρ θ)) ε) := by
        have hfun : (fun θ ↦ deriv (fun ρ ↦ η (polarPlaneVec ρ θ)) ε) = fun θ ↦
            fderiv ℝ η (polarPlaneVec ε θ) (planeBasisVec 0) * Real.cos θ +
              fderiv ℝ η (polarPlaneVec ε θ) (planeBasisVec 1) * Real.sin θ := by
          ext θ
          have hη_at := contDiffAt_normalTrace hU_open hX3 hx_ne hV (hpol_U θ)
          have hcomp := hasDerivAt_polar_radial (hη_at.differentiableAt (by norm_num))
          rw [hcomp.deriv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          dsimp only [η]
          ring
        rw [hfun]
        have hf_c : ∀ i : Fin 2,
            Continuous (fun θ ↦ fderiv ℝ η (polarPlaneVec ε θ) (planeBasisVec i)) := fun i ↦ by
          have hf_contOn : ContinuousOn (fun y ↦ fderiv ℝ η y (planeBasisVec i)) U := fun y hy ↦
            (((contDiffAt_normalTrace hU_open hX3 hx_ne hV hy).fderiv_right (m := 1)
              (by norm_num)).clm_apply contDiffAt_const).continuousAt.continuousWithinAt
          exact hf_contOn.comp_continuous hpol_cont hpol_U
        exact ((hf_c 0).mul Real.continuous_cos).add ((hf_c 1).mul Real.continuous_sin)
      exact continuous_const.mul ((h2H_c.mul (continuous_const.mul hdη_c)).mul continuous_const)
    have h_int3 : IntervalIntegrable (fun θ ↦ 2 * (η (polarPlaneVec ε θ) *
        (nooCosPsi c₀ ρB ε * (2 * c₀)))) volume (-Real.pi) Real.pi := by
      refine Continuous.intervalIntegrable ?_ _ _
      have hη_c : Continuous (fun θ ↦ η (polarPlaneVec ε θ)) := by
        have hη_contOn : ContinuousOn η U := fun y hy ↦
          (contDiffAt_normalTrace hU_open hX3 hx_ne hV hy).continuousAt.continuousWithinAt
        exact hη_contOn.comp_continuous hpol_cont hpol_U
      exact continuous_const.mul (hη_c.mul continuous_const)
    have hcongr_bd : ∫ θ in (-Real.pi)..Real.pi,
        (F 0 (polarPlaneVec ε θ) * Real.cos θ + F 1 (polarPlaneVec ε θ) * Real.sin θ) * ε =
        (∫ θ in (-Real.pi)..Real.pi,
          e (polarPlaneVec ε θ) *
            (ξ (polarPlaneVec ε θ) 0 * Real.cos θ + ξ (polarPlaneVec ε θ) 1 * Real.sin θ) * ε) +
        2 * (∫ θ in (-Real.pi)..Real.pi,
          (twoMeanCurvature X (polarPlaneVec ε θ) - c₀) *
            (nooCosPsi c₀ ρB ε * deriv (fun ρ ↦ η (polarPlaneVec ρ θ)) ε) * ε) -
        2 * (∫ θ in (-Real.pi)..Real.pi,
          η (polarPlaneVec ε θ) * (nooCosPsi c₀ ρB ε * (2 * c₀))) := by
      rw [intervalIntegral.integral_congr (fun θ _ ↦ hpt_bd θ),
        intervalIntegral.integral_sub (h_int1.add h_int2) h_int3,
        intervalIntegral.integral_add h_int1 h_int2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hcongr_bd]
    ring
  have hlog2_zero : Tendsto (fun ε : ℝ ↦ ε * (1 + |Real.log ε|) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ ↦ ε * (1 + |Real.log ε|) ^ (2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun ε : ℝ ↦ ε * (1 + |Real.log ε|) ^ (2 : ℝ)) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_mul_one_add_abs_log_rpow (p := (2 : ℝ)) (by norm_num)).tendsto 0
      exact h0.mono_left nhdsWithin_le_nhds
    refine h1.congr' (Eventually.of_forall fun ε ↦ ?_)
    rw [Real.rpow_two]
  obtain ⟨m_cos, hm_cos_pos, hm_cos_le⟩ := exists_cosPsi_pos_lowerBound hρB hr₁_pos hr₁R hq
  have hK1 : IsCompact (Metric.closedBall (0 : Plane2) r₁) := isCompact_closedBall 0 r₁
  have hK1_sub : Metric.closedBall (0 : Plane2) r₁ ⊆ Metric.ball (0 : Plane2) R :=
    Metric.closedBall_subset_ball hr₁R
  have hX1 : ContDiffOn ℝ 1 X (Metric.ball (0 : Plane2) R) :=
    contDiffOn_one_nooGraphImmersion hρB hq
  have hx_ne_B : ∀ x ∈ Metric.ball (0 : Plane2) R, areaDensity X x ≠ 0 := fun x hx ↦
    nooGraphImmersion_areaDensity_ne_zero hρB hq
      (by simpa [Metric.mem_ball, dist_zero_right] using hx)
  have hξ_cont_B : ContinuousOn ξ (Metric.closedBall (0 : Plane2) r₁) := by
    have hdX_c : ContinuousOn (fderiv ℝ X) (Metric.ball (0 : Plane2) R) :=
      hX1.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl
    have hginv_c : ∀ i j : Fin 2, ContinuousOn (fun y ↦ (immersionMetric X y)⁻¹ i j)
        (Metric.ball (0 : Plane2) R) := by
      intro i j
      have hmet_c : ∀ a b : Fin 2, ContinuousOn (fun y ↦ immersionMetric X y a b)
          (Metric.ball (0 : Plane2) R) := fun a b ↦ by
        have hfun : (fun y ↦ immersionMetric X y a b) = fun y ↦
            inner ℝ (fderiv ℝ X y (planeBasisVec a)) (fderiv ℝ X y (planeBasisVec b)) :=
          funext fun y ↦ immersionMetric_apply X y a b
        rw [hfun]
        exact (hdX_c.clm_apply continuousOn_const).inner
          (hdX_c.clm_apply continuousOn_const)
      have hdet_c :
          ContinuousOn (fun y ↦ (immersionMetric X y).det) (Metric.ball (0 : Plane2) R) := by
        have hfun : (fun y ↦ (immersionMetric X y).det) = fun y ↦
            immersionMetric X y 0 0 * immersionMetric X y 1 1 -
              immersionMetric X y 0 1 * immersionMetric X y 1 0 :=
          funext fun y ↦ Matrix.det_fin_two _
        rw [hfun]; exact ((hmet_c 0 0).mul (hmet_c 1 1)).sub ((hmet_c 0 1).mul (hmet_c 1 0))
      have hfun : (fun y ↦ (immersionMetric X y)⁻¹ i j) = fun y ↦
          ((immersionMetric X y).det)⁻¹ * Matrix.adjugate (immersionMetric X y) i j := by
        ext y; simp [Matrix.inv_def, Ring.inverse_eq_inv']
      rw [hfun]
      refine (hdet_c.inv₀ fun y hy ↦
        ((det_immersionMetric_pos_iff X y).mpr (hx_ne_B y hy)).ne').mul ?_
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.adjugate_fin_two, Matrix.of_apply]
      · exact hmet_c 1 1
      · exact (hmet_c 0 1).neg
      · exact (hmet_c 1 0).neg
      · exact hmet_c 0 0
    have hcomp : ∀ i : Fin 2,
        ContinuousOn (fun y ↦ ξ y i) (Metric.ball (0 : Plane2) R) := fun i ↦ by
      have hfun : (fun y ↦ ξ y i) = fun y ↦
          ∑ j : Fin 2,
            (immersionMetric X y)⁻¹ i j * inner ℝ (V y) (fderiv ℝ X y (planeBasisVec j)) :=
        funext fun y ↦ tangField_apply X V y i
      rw [hfun]
      simp_rw [Fin.sum_univ_two]
      exact ((hginv_c i 0).mul
          (hV.continuous.continuousOn.inner (hdX_c.clm_apply continuousOn_const))).add
        ((hginv_c i 1).mul
          (hV.continuous.continuousOn.inner (hdX_c.clm_apply continuousOn_const)))
    have hvec : ξ = fun y ↦ ξ y 0 • planeBasisVec 0 + ξ y 1 • planeBasisVec 1 := by
      ext y k; fin_cases k <;> simp [planeBasisVec_apply]
    rw [hvec]
    exact (((hcomp 0).smul continuousOn_const).add ((hcomp 1).smul continuousOn_const)).mono hK1_sub
  obtain ⟨Mξ, hMξ⟩ := hK1.exists_bound_of_continuousOn hξ_cont_B
  have hMξ_nn : 0 ≤ max Mξ 0 := le_max_right _ _
  have hlim1 : Tendsto (fun ε : ℝ ↦
      -(κ / 2) * ∫ θ in (-Real.pi)..Real.pi,
        e (polarPlaneVec ε θ) *
          (ξ (polarPlaneVec ε θ) 0 * Real.cos θ + ξ (polarPlaneVec ε θ) 1 * Real.sin θ) * ε)
      (𝓝[>] 0) (𝓝 0) := by
    let C1 : ℝ := (|κ / 2| * (2 * Real.pi)) *
      ((4 * c₀ ^ 2 * (1 + |Real.log ρB|) ^ 2 / m_cos) * (2 * max Mξ 0))
    have hbd_lim : Tendsto (fun ε : ℝ ↦ C1 * (ε * (1 + |Real.log ε|) ^ 2)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hlog2_zero.const_mul C1
    refine squeeze_zero_norm' ?_ hbd_lim
    filter_upwards [Ioo_mem_nhdsGT hr₁_pos] with ε hε
    have hεR : ε < R := hε.2.trans hr₁R
    have hcos_pos : 0 < nooCosPsi c₀ ρB ε := nooCosPsi_pos_of_abs_lt_one (hq ε ⟨hε.1, hεR⟩)
    have hcos_ge : m_cos ≤ nooCosPsi c₀ ρB ε := hm_cos_le ε ⟨hε.1.le, hε.2.le⟩
    have hpt_le : ∀ θ ∈ uIoc (-Real.pi) Real.pi,
        ‖e (polarPlaneVec ε θ) *
          (ξ (polarPlaneVec ε θ) 0 * Real.cos θ + ξ (polarPlaneVec ε θ) 1 * Real.sin θ) * ε‖ ≤
          ((4 * c₀ ^ 2 * (1 + |Real.log ρB|) ^ 2 / m_cos) * (2 * max Mξ 0)) *
            (ε * (1 + |Real.log ε|) ^ 2) := by
      intro θ _
      let x := polarPlaneVec ε θ
      have hx_norm : ‖x‖ = ε := norm_polarPlaneVec hε.1.le θ
      have hxU : 0 < ‖x‖ ∧ ‖x‖ < R := by rw [hx_norm]; exact ⟨hε.1, hεR⟩
      have hx_cb : x ∈ Metric.closedBall (0 : Plane2) r₁ := by
        rw [Metric.mem_closedBall, dist_zero_right, hx_norm]; exact hε.2.le
      have he_eq : e x = (2 * c₀ * nooLog ρB ε) ^ 2 / nooCosPsi c₀ ρB ε := by
        dsimp only [e]
        rw [nooGraphImmersion_twoMeanCurvature_eq hρB hq hxU,
          nooGraphImmersion_areaDensity_eq hρB hq hxU, hx_norm]
        ring
      have hL_le : |nooLog ρB ε| ≤ (1 + |Real.log ρB|) * (1 + |Real.log ε|) := by
        rw [nooLog_def, Real.log_div hε.1.ne' hρB.ne']
        have h1 : |Real.log ε - Real.log ρB| ≤ |Real.log ε| + |Real.log ρB| := abs_sub _ _
        nlinarith [abs_nonneg (Real.log ε), abs_nonneg (Real.log ρB)]
      have he_le :
          |e x| ≤ (4 * c₀ ^ 2 * (1 + |Real.log ρB|) ^ 2 / m_cos) * (1 + |Real.log ε|) ^ 2 := by
        rw [he_eq, abs_div, abs_of_pos hcos_pos, abs_pow, abs_mul, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have hsq : (2 * |c₀| * |nooLog ρB ε|) ^ 2 ≤
            (4 * c₀ ^ 2 * (1 + |Real.log ρB|) ^ 2) * (1 + |Real.log ε|) ^ 2 := by
          have h1 : 2 * |c₀| * |nooLog ρB ε| ≤
              2 * |c₀| * ((1 + |Real.log ρB|) * (1 + |Real.log ε|)) := by gcongr
          have h2 := pow_le_pow_left₀ (by positivity) h1 2
          calc (2 * |c₀| * |nooLog ρB ε|) ^ 2
              ≤ (2 * |c₀| * ((1 + |Real.log ρB|) * (1 + |Real.log ε|))) ^ 2 := h2
            _ = (4 * c₀ ^ 2 * (1 + |Real.log ρB|) ^ 2) * (1 + |Real.log ε|) ^ 2 := by
                rw [mul_pow, mul_pow, mul_pow, sq_abs]; ring
        exact (div_le_div₀ (by positivity) hsq hm_cos_pos hcos_ge).trans_eq (by ring)
      have hξ_le : |ξ x 0 * Real.cos θ + ξ x 1 * Real.sin θ| ≤ 2 * max Mξ 0 := by
        have h0 : |ξ x 0| ≤ max Mξ 0 :=
          (PiLp.norm_apply_le (ξ x) 0).trans ((hMξ x hx_cb).trans (le_max_left _ _))
        have h1 : |ξ x 1| ≤ max Mξ 0 :=
          (PiLp.norm_apply_le (ξ x) 1).trans ((hMξ x hx_cb).trans (le_max_left _ _))
        have hc0 : |ξ x 0 * Real.cos θ| ≤ max Mξ 0 := by
          rw [abs_mul]
          exact (mul_le_mul h0 (Real.abs_cos_le_one θ) (abs_nonneg _) hMξ_nn).trans_eq (mul_one _)
        have hc1 : |ξ x 1 * Real.sin θ| ≤ max Mξ 0 := by
          rw [abs_mul]
          exact (mul_le_mul h1 (Real.abs_sin_le_one θ) (abs_nonneg _) hMξ_nn).trans_eq (mul_one _)
        exact (abs_add_le _ _).trans (by linarith)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hε.1]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul he_le hξ_le (abs_nonneg _) (by positivity))
        hε.1.le).trans_eq (by ring)
    rw [norm_mul, Real.norm_eq_abs, abs_neg]
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hpt_le
    have hlen : |Real.pi - -Real.pi| = 2 * Real.pi := by
      rw [sub_neg_eq_add, abs_of_pos (by positivity)]; ring
    rw [hlen] at hint_le
    calc |κ / 2| * ‖∫ θ in (-Real.pi)..Real.pi, _‖
        ≤ |κ / 2| * (((4 * c₀ ^ 2 * (1 + |Real.log ρB|) ^ 2 / m_cos) * (2 * max Mξ 0)) *
            (ε * (1 + |Real.log ε|) ^ 2) * (2 * Real.pi)) := by gcongr
      _ = C1 * (ε * (1 + |Real.log ε|) ^ 2) := by dsimp only [C1]; ring
  obtain ⟨MV, hMV⟩ := hK1.exists_bound_of_continuousOn hV.continuous.continuousOn
  obtain ⟨MdV, hMdV⟩ := hK1.exists_bound_of_continuousOn
    ((hV.fderiv_right (m := 1) (by norm_num)).continuous.continuousOn)
  obtain ⟨Cn, hCn_nn, hCn⟩ := exists_bound_deriv_nooUnitNormal_radial (z₀ := z₀) hρB hr₁_pos hr₁R hq
  have hlim2 : Tendsto (fun ε : ℝ ↦
      κ * ∫ θ in (-Real.pi)..Real.pi,
        (twoMeanCurvature X (polarPlaneVec ε θ) - c₀) *
          (nooCosPsi c₀ ρB ε * deriv (fun ρ ↦ η (polarPlaneVec ρ θ)) ε) * ε)
      (𝓝[>] 0) (𝓝 0) := by
    let Bη : ℝ := max MdV 0 + max MV 0 * Cn
    let C2 : ℝ := |κ| * (2 * Real.pi) * (2 * |c₀| * (1 + |Real.log ρB|) * Bη)
    have hbd_lim : Tendsto (fun ε : ℝ ↦ C2 * (ε * (1 + |Real.log ε|) ^ 2)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hlog2_zero.const_mul C2
    refine squeeze_zero_norm' ?_ hbd_lim
    filter_upwards [Ioo_mem_nhdsGT hr₁_pos] with ε hε
    have hεR : ε < R := hε.2.trans hr₁R
    have hcos_pos : 0 < nooCosPsi c₀ ρB ε := nooCosPsi_pos_of_abs_lt_one (hq ε ⟨hε.1, hεR⟩)
    have hcos_le1 : nooCosPsi c₀ ρB ε ≤ 1 := by
      rw [nooCosPsi_def]; exact Real.sqrt_le_one.mpr (by linarith [sq_nonneg (nooQ c₀ ρB ε)])
    have hpt_le : ∀ θ ∈ uIoc (-Real.pi) Real.pi,
        ‖(twoMeanCurvature X (polarPlaneVec ε θ) - c₀) *
          (nooCosPsi c₀ ρB ε * deriv (fun ρ ↦ η (polarPlaneVec ρ θ)) ε) * ε‖ ≤
          (2 * |c₀| * (1 + |Real.log ρB|) * Bη) * (ε * (1 + |Real.log ε|) ^ 2) := by
      intro θ _
      let x := polarPlaneVec ε θ
      have hx_norm : ‖x‖ = ε := norm_polarPlaneVec hε.1.le θ
      have hxU : 0 < ‖x‖ ∧ ‖x‖ < R := by rw [hx_norm]; exact ⟨hε.1, hεR⟩
      have hx_cb : x ∈ Metric.closedBall (0 : Plane2) r₁ := by
        rw [Metric.mem_closedBall, dist_zero_right, hx_norm]; exact hε.2.le
      have h2H_le : |twoMeanCurvature X x - c₀| ≤
          2 * |c₀| * (1 + |Real.log ρB|) * (1 + |Real.log ε|) := by
        rw [nooGraphImmersion_twoMeanCurvature_eq hρB hq hxU, hx_norm]
        have h1 : c₀ * (2 * nooLog ρB ε + 1) - c₀ = 2 * c₀ * nooLog ρB ε := by ring
        rw [h1, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have hL : |nooLog ρB ε| ≤ (1 + |Real.log ρB|) * (1 + |Real.log ε|) := by
          rw [nooLog_def, Real.log_div hε.1.ne' hρB.ne']
          have := abs_sub (Real.log ε) (Real.log ρB)
          nlinarith [abs_nonneg (Real.log ε), abs_nonneg (Real.log ρB)]
        exact (mul_le_mul_of_nonneg_left hL (by positivity)).trans_eq (by ring)
      have hdη_le : |deriv (fun ρ ↦ η (polarPlaneVec ρ θ)) ε| ≤ Bη * (1 + |Real.log ε|) := by
        have hV_rad : HasDerivAt (fun ρ ↦ V (polarPlaneVec ρ θ))
            (fderiv ℝ V x (Real.cos θ • planeBasisVec 0 + Real.sin θ • planeBasisVec 1)) ε :=
          ((hV.differentiable (by norm_num) x).hasFDerivAt).comp_hasDerivAt ε
            (hasDerivAt_polarPlaneVec_fst ε θ)
        have hn_rad : DifferentiableAt ℝ (fun ρ ↦ unitNormal X (polarPlaneVec ρ θ)) ε := by
          have hX_s2 : ContDiffOn ℝ ((2 : WithTop ℕ∞) + 1) X U := by convert hX3; norm_num
          have hn_at :=
            (contDiffOn_unitNormal hU_open hX_s2 hx_ne).contDiffAt (hU_open.mem_nhds hxU)
          exact (hn_at.differentiableAt (by norm_num)).comp ε
            (hasDerivAt_polarPlaneVec_fst ε θ).differentiableAt
        have hη_d := hV_rad.inner ℝ hn_rad.hasDerivAt
        rw [hη_d.deriv]
        have hv_norm : ‖Real.cos θ • planeBasisVec 0 + Real.sin θ • planeBasisVec 1‖ = 1 := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planeBasisVec_apply,
            ↓reduceIte, zero_ne_one, one_ne_zero, mul_one, mul_zero, add_zero, zero_add,
            Real.norm_eq_abs, sq_abs]
          rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]
        have hn_norm : ‖unitNormal X x‖ = 1 := unitNormal_norm_eq_one (hx_ne x hxU)
        have ht1 : |inner ℝ
            (fderiv ℝ V x (Real.cos θ • planeBasisVec 0 + Real.sin θ • planeBasisVec 1))
            (unitNormal X x)| ≤ max MdV 0 := by
          calc _ ≤ ‖fderiv ℝ V x (Real.cos θ • planeBasisVec 0 + Real.sin θ • planeBasisVec 1)‖ *
                ‖unitNormal X x‖ := abs_real_inner_le_norm _ _
            _ ≤ (‖fderiv ℝ V x‖ * 1) * 1 := by
                rw [hn_norm]; gcongr
                exact (ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [hv_norm])
            _ ≤ max MdV 0 := by rw [mul_one, mul_one]; exact (hMdV x hx_cb).trans (le_max_left _ _)
        have ht2 : |inner ℝ (V x) (deriv (fun ρ ↦ unitNormal X (polarPlaneVec ρ θ)) ε)| ≤
            max MV 0 * Cn * (1 + |Real.log ε|) := by
          calc _ ≤ ‖V x‖ * ‖deriv (fun ρ ↦ unitNormal X (polarPlaneVec ρ θ)) ε‖ :=
                abs_real_inner_le_norm _ _
            _ ≤ max MV 0 * (Cn * (1 + |Real.log ε|)) :=
                mul_le_mul ((hMV x hx_cb).trans (le_max_left _ _)) (hCn ε hε θ) (norm_nonneg _)
                  (le_max_right _ _)
            _ = max MV 0 * Cn * (1 + |Real.log ε|) := by ring
        calc |inner ℝ _ _ + inner ℝ _ _|
            ≤ |inner ℝ (V x) (deriv (fun ρ ↦ unitNormal X (polarPlaneVec ρ θ)) ε)| +
              |inner ℝ (fderiv ℝ V x (Real.cos θ • planeBasisVec 0 + Real.sin θ • planeBasisVec 1))
                (unitNormal X x)| := abs_add_le _ _
          _ ≤ max MV 0 * Cn * (1 + |Real.log ε|) + max MdV 0 * (1 + |Real.log ε|) := by
              nlinarith [le_max_right MdV 0, abs_nonneg (Real.log ε)]
          _ = Bη * (1 + |Real.log ε|) := by dsimp only [Bη]; ring
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos hcos_pos, abs_of_pos hε.1]
      have h1 : nooCosPsi c₀ ρB ε * |deriv (fun ρ ↦ η (polarPlaneVec ρ θ)) ε| ≤
          Bη * (1 + |Real.log ε|) :=
        (mul_le_mul hcos_le1 hdη_le (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      exact (mul_le_mul_of_nonneg_right (mul_le_mul h2H_le h1 (by positivity) (by positivity))
        hε.1.le).trans_eq (by ring)
    rw [norm_mul, Real.norm_eq_abs]
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hpt_le
    have hlen : |Real.pi - -Real.pi| = 2 * Real.pi := by
      rw [sub_neg_eq_add, abs_of_pos (by positivity)]; ring
    rw [hlen] at hint_le
    calc |κ| * ‖∫ θ in (-Real.pi)..Real.pi, _‖
        ≤ |κ| * ((2 * |c₀| * (1 + |Real.log ρB|) * Bη) * (ε * (1 + |Real.log ε|) ^ 2) *
            (2 * Real.pi)) := by gcongr
      _ = C2 * (ε * (1 + |Real.log ε|) ^ 2) := by dsimp only [C2]; ring
  have hη_cont0 : ContinuousAt η (0 : Plane2) := by
    have hX1_0 : ContinuousAt (fderiv ℝ X) (0 : Plane2) :=
      (hX1.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).continuousAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR))
    have hcr_c : Continuous (fun p : Space3 × Space3 ↦ space3Cross p.1 p.2) := by
      have hfun : (fun p : Space3 × Space3 ↦ space3Cross p.1 p.2) = fun p ↦
          (p.1 1 * p.2 2 - p.1 2 * p.2 1) • space3Vec 1 0 0 +
          (p.1 2 * p.2 0 - p.1 0 * p.2 2) • space3Vec 0 1 0 +
          (p.1 0 * p.2 1 - p.1 1 * p.2 0) • space3Vec 0 0 1 := by
        ext p c; fin_cases c <;> simp [space3Cross_def]
      rw [hfun]
      have hc : ∀ (f : Space3 × Space3 → Space3) (_ : Continuous f) (c : Fin 3),
          Continuous (fun p ↦ f p c) := fun f hf c ↦
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) c).comp
          (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap).continuous.comp hf
      exact ((((hc _ continuous_fst 1).mul (hc _ continuous_snd 2)).sub
        ((hc _ continuous_fst 2).mul (hc _ continuous_snd 1))).smul continuous_const |>.add
        ((((hc _ continuous_fst 2).mul (hc _ continuous_snd 0)).sub
          ((hc _ continuous_fst 0).mul (hc _ continuous_snd 2))).smul continuous_const)).add
        ((((hc _ continuous_fst 0).mul (hc _ continuous_snd 1)).sub
          ((hc _ continuous_fst 1).mul (hc _ continuous_snd 0))).smul continuous_const)
    have hcr0 : ContinuousAt (fun y ↦ space3Cross (fderiv ℝ X y (planeBasisVec 0))
        (fderiv ℝ X y (planeBasisVec 1))) (0 : Plane2) :=
      hcr_c.continuousAt.comp ((hX1_0.clm_apply continuousAt_const).prodMk
        (hX1_0.clm_apply continuousAt_const))
    have hn0 : ContinuousAt (unitNormal X) (0 : Plane2) := by
      have hfun : unitNormal X = fun y ↦ (‖space3Cross (fderiv ℝ X y (planeBasisVec 0))
          (fderiv ℝ X y (planeBasisVec 1))‖)⁻¹ •
          space3Cross (fderiv ℝ X y (planeBasisVec 0)) (fderiv ℝ X y (planeBasisVec 1)) := by
        ext y; rw [unitNormal_def, areaDensity_def]
      rw [hfun]
      exact (hcr0.norm.inv₀
        (by rw [← areaDensity_def]; exact hx_ne_B 0 (Metric.mem_ball_self hR))).smul hcr0
    exact hV.continuous.continuousAt.inner hn0
  have hlim3 : Tendsto (fun ε : ℝ ↦
      κ * ∫ θ in (-Real.pi)..Real.pi, η (polarPlaneVec ε θ) * (nooCosPsi c₀ ρB ε * (2 * c₀)))
      (𝓝[>] 0) (𝓝 (4 * Real.pi * κ * c₀ * η 0)) := by
    have hcos_lim : Tendsto (nooCosPsi c₀ ρB) (𝓝[>] 0) (𝓝 1) := by
      have hc := (continuous_nooCosPsi c₀ hρB).tendsto 0
      rw [nooCosPsi_zero] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    have hint_lim : Tendsto (fun ε : ℝ ↦ ∫ θ in (-Real.pi)..Real.pi, η (polarPlaneVec ε θ))
        (𝓝[>] 0) (𝓝 (2 * Real.pi * η 0)) := by
      rw [Metric.tendsto_nhds]
      intro δ hδ
      have hδ' : 0 < δ / (4 * Real.pi) := by positivity
      obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.continuousAt_iff.mp hη_cont0 (δ / (4 * Real.pi)) hδ'
      filter_upwards [Ioo_mem_nhdsGT (lt_min hr₂_pos hR)] with ε hε
      have hεr₂ : ε < r₂ := lt_of_lt_of_le hε.2 (min_le_left _ _)
      have hεR' : ε < R := lt_of_lt_of_le hε.2 (min_le_right _ _)
      have hconst : 2 * Real.pi * η 0 = ∫ _ in (-Real.pi)..Real.pi, η 0 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [Real.dist_eq, hconst]
      have hη_c : Continuous (fun θ ↦ η (polarPlaneVec ε θ)) := by
        have hpol_c : Continuous (fun θ ↦ polarPlaneVec ε θ) :=
          continuous_polarPlaneVec_uncurry.comp (continuous_const.prodMk continuous_id)
        have hpol_U : ∀ θ, polarPlaneVec ε θ ∈ U := fun θ ↦
          ⟨by rw [norm_polarPlaneVec hε.1.le θ]; exact hε.1,
           by rw [norm_polarPlaneVec hε.1.le θ]; exact hεR'⟩
        have hη_contOn : ContinuousOn η U := fun y hy ↦
          (contDiffAt_normalTrace hU_open hX3 hx_ne hV hy).continuousAt.continuousWithinAt
        exact hη_contOn.comp_continuous hpol_c hpol_U
      rw [← intervalIntegral.integral_sub (hη_c.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _)]
      have hle : ∀ θ ∈ uIoc (-Real.pi) Real.pi,
          ‖η (polarPlaneVec ε θ) - η 0‖ ≤ δ / (4 * Real.pi) := fun θ _ ↦ by
        have hd : dist (polarPlaneVec ε θ) 0 < r₂ := by
          rw [dist_zero_right, norm_polarPlaneVec hε.1.le θ]; exact hεr₂
        exact (hr₂ hd).le
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const hle
      have hlen : |Real.pi - -Real.pi| = 2 * Real.pi := by
        rw [sub_neg_eq_add, abs_of_pos (by positivity)]; ring
      rw [hlen] at hbd
      have hstrict : ‖∫ θ in (-Real.pi)..Real.pi, (η (polarPlaneVec ε θ) - η 0)‖ < δ := by
        have hhalf : δ / (4 * Real.pi) * (2 * Real.pi) = δ / 2 := by
          field_simp [Real.pi_ne_zero]; ring
        linarith
      simpa [Real.norm_eq_abs] using hstrict
    have hmul := (hint_lim.mul (hcos_lim.mul (tendsto_const_nhds (x := 2 * c₀)))).const_mul κ
    have htarget : κ * (2 * Real.pi * η 0 * (1 * (2 * c₀))) = 4 * Real.pi * κ * c₀ * η 0 := by ring
    rw [htarget] at hmul
    refine hmul.congr' (Eventually.of_forall fun ε ↦ ?_)
    dsimp only
    rw [← intervalIntegral.integral_mul_const]
  have hcomb : Tendsto (fun ε : ℝ ↦
      -(κ / 2) * (∫ θ in (-Real.pi)..Real.pi,
        e (polarPlaneVec ε θ) *
          (ξ (polarPlaneVec ε θ) 0 * Real.cos θ + ξ (polarPlaneVec ε θ) 1 * Real.sin θ) * ε) -
      κ * (∫ θ in (-Real.pi)..Real.pi,
        (twoMeanCurvature X (polarPlaneVec ε θ) - c₀) *
          (nooCosPsi c₀ ρB ε * deriv (fun ρ ↦ η (polarPlaneVec ρ θ)) ε) * ε) +
      κ * ∫ θ in (-Real.pi)..Real.pi,
        η (polarPlaneVec ε θ) * (nooCosPsi c₀ ρB ε * (2 * c₀)))
      (𝓝[>] 0) (𝓝 (4 * Real.pi * κ * c₀ * η 0)) := by
    rw [show 4 * Real.pi * κ * c₀ * η 0 = 0 - 0 + 4 * Real.pi * κ * c₀ * η 0 by ring]
    exact (hlim1.sub hlim2).add hlim3
  exact hcomb.congr' (Eventually.mono (Ioo_mem_nhdsGT hr₁_pos) fun ε hε ↦ (hAnn ε hε).symm)

/-! ### Free non-stationarity, point-force potential, and pinned-point stationarity -/

/-- Free non-stationarity of the NOO graph immersion (Section 2.4, lines 289–293):
there exists a smooth compactly supported vertical test field `V₀ = χ • n(0)` with `χ = 1` near
`0`, `tsupport V₀ ⊆ B_R`, such that `X_t = X + t V₀` remains a nondegenerate `W^{2,p}` immersion
for small `t` and `(d/dt)|_{t=0} F_CH[X + t V₀] = 4π κ c₀` (nonzero whenever `κ ≠ 0` and
`c₀ ≠ 0`). -/
theorem nooGraphImmersion_not_free_critical_point {κ c₀ ρB z₀ R : ℝ}
    (hρB : 0 < ρB) (hR : 0 < R) (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1)
    {S : Set Plane2} (hS : MeasurableSet S) (hRS : Metric.ball (0 : Plane2) R ⊆ S)
    (hInt : IntegrableOn (fun x ↦
      (twoMeanCurvature (nooGraphImmersion c₀ ρB z₀) x - c₀) ^ 2 *
        areaDensity (nooGraphImmersion c₀ ρB z₀) x) S) :
    let X := nooGraphImmersion c₀ ρB z₀
    ∃ V₀ : Plane2 → Space3,
      ContDiff ℝ ∞ V₀ ∧ HasCompactSupport V₀ ∧ tsupport V₀ ⊆ Metric.ball (0 : Plane2) R ∧
      (∀ᶠ x in 𝓝 (0 : Plane2), V₀ x = unitNormal X 0) ∧
      inner ℝ (V₀ 0) (unitNormal X 0) = 1 ∧
      (∀ r₀ : ℝ, 0 < r₀ → r₀ < R →
        ∃ δ > 0, ∀ t ∈ Ioo (-δ) δ, ∀ x ∈ Metric.closedBall (0 : Plane2) r₀,
          0 < areaDensity (additiveVariation X V₀ t) x) ∧
      (∀ (r₀ : ℝ), 0 < r₀ → r₀ < R →
        ∀ (Ω : Opens Plane2), (Ω : Set Plane2) ⊆ Metric.ball (0 : Plane2) r₀ →
        ∀ (p : ℝ≥0), 1 ≤ p → [Fact (1 ≤ (p : ℝ≥0∞))] → ∀ (t : ℝ) (k : Fin 3),
          ∃ U : TauCeti.Wkp volume Ω (p : ℝ≥0∞) 2,
            TauCeti.Wkp.value 2 U =ᵐ[volume.restrict Ω]
              fun x ↦ additiveVariation X V₀ t x k) ∧
      HasDerivAt (fun t ↦ helfrichEnergy κ c₀ S (additiveVariation X V₀ t))
        (4 * Real.pi * κ * c₀) 0 := by
  intro X
  have hK : IsCompact (Metric.closedBall (0 : Plane2) (R / 4)) := isCompact_closedBall 0 (R / 4)
  have hK_sub : Metric.closedBall (0 : Plane2) (R / 4) ⊆ Metric.ball (0 : Plane2) (R / 2) :=
    Metric.closedBall_subset_ball (by linarith)
  obtain ⟨χ, hχ_cd, _, hχ_one, hχ_supp⟩ :=
    hK.exists_contDiff_cutoff Metric.isOpen_ball hK_sub
  let V₀ : Plane2 → Space3 := fun x ↦ χ x • unitNormal X 0
  have hV₀_cd : ContDiff ℝ ∞ V₀ := hχ_cd.smul contDiff_const
  have htsupp_χ : tsupport χ ⊆ Metric.closedBall (0 : Plane2) (R / 2) :=
    hχ_supp.2.trans Metric.ball_subset_closedBall
  have htsupp_V₀ : tsupport V₀ ⊆ Metric.closedBall (0 : Plane2) (R / 2) := by
    refine closure_minimal ?_ Metric.isClosed_closedBall
    intro x hx
    exact htsupp_χ (subset_closure (fun h0 ↦ hx (by simp [V₀, h0])))
  have hcV₀ : HasCompactSupport V₀ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R / 2))
      (subset_closure.trans htsupp_V₀)
  have hsuppV₀ : tsupport V₀ ⊆ Metric.ball (0 : Plane2) R :=
    htsupp_V₀.trans (Metric.closedBall_subset_ball (by linarith))
  have hV₀_ev : ∀ᶠ x in 𝓝 (0 : Plane2), V₀ x = unitNormal X 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : Plane2) (by positivity : 0 < R / 4)] with x hx
    have hχx : χ x = 1 := interior_subset (hχ_one (Metric.ball_subset_closedBall hx))
    simp [V₀, hχx]
  have hinner1 : inner ℝ (V₀ 0) (unitNormal X 0) = 1 := by
    rw [hV₀_ev.self_of_nhds,
      unitNormal_inner_self (nooGraphImmersion_areaDensity_ne_zero hρB hq (by simpa using hR))]
  refine ⟨V₀, hV₀_cd, hcV₀, hsuppV₀, hV₀_ev, hinner1, ?_, ?_, ?_⟩
  · intro r₀ hr₀ hr₀R
    obtain ⟨δ, hδ, m₀, hm₀, hbd⟩ := exists_pos_areaDensity_additiveVariation_nooGraphImmersion
      (z₀ := z₀) hρB hr₀ hr₀R hq (hV₀_cd.of_le (by norm_num))
    exact ⟨δ, hδ, fun t ht x hx ↦ hm₀.trans_le (hbd x hx t ht)⟩
  · intro r₀ hr₀ hr₀R Ω hΩ p hp _ t k
    exact exists_wkp_additiveVariation_nooGraphImmersion hρB hr₀ hr₀R hq
      (hV₀_cd.of_le (by norm_num)) hΩ hp k
  · have hderiv := hasDerivAt_helfrichEnergy_additiveVariation_noo (κ := κ) (z₀ := z₀)
      hρB hR hq hS hRS hInt (hV₀_cd.of_le (by norm_num)) hcV₀ hsuppV₀
    dsimp only [X] at hinner1 ⊢
    simpa [hinner1] using hderiv

/-- Magnitude of the required normal point force (`\eqref{eq:force}`, Section 2.4):
`‖(4π κ c₀) • n(0)‖ = 4π κ |c₀|` for `κ ≥ 0`. -/
theorem abs_pointForce_eq {κ c₀ ρB z₀ : ℝ} (hκ : 0 ≤ κ) (hρB : 0 < ρB) :
    ‖(4 * Real.pi * κ * c₀) • unitNormal (nooGraphImmersion c₀ ρB z₀) 0‖ =
      4 * Real.pi * κ * |c₀| := by
  have hdens : areaDensity (nooGraphImmersion c₀ ρB z₀) 0 ≠ 0 := by
    rw [nooGraphImmersion_areaDensity_zero c₀ hρB z₀]; exact one_ne_zero
  rw [norm_smul, unitNormal_norm_eq_one hdens, mul_one, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 4 * Real.pi * κ)]

/-- First variation of the point-forced Canham--Helfrich functional
`F_CH[X] - ⟨F, X(0)⟩` along any compactly supported `C²` additive variation `X_t = X + t V`
(Section 2.5.1, `\eqref{eq:pointpotential}`–`\eqref{eq:forcebalance}`). -/
theorem hasDerivAt_forcedHelfrichEnergy_additiveVariation_noo {κ c₀ ρB z₀ R : ℝ}
    (F : Space3) (hρB : 0 < ρB) (hR : 0 < R) (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1)
    {S : Set Plane2} (hS : MeasurableSet S) (hRS : Metric.ball (0 : Plane2) R ⊆ S)
    (hInt : IntegrableOn (fun x ↦
      (twoMeanCurvature (nooGraphImmersion c₀ ρB z₀) x - c₀) ^ 2 *
        areaDensity (nooGraphImmersion c₀ ρB z₀) x) S)
    {V : Plane2 → Space3} (hV : ContDiff ℝ 2 V) (hcV : HasCompactSupport V)
    (hsuppV : tsupport V ⊆ Metric.ball (0 : Plane2) R) :
    let X := nooGraphImmersion c₀ ρB z₀
    HasDerivAt
      (fun t ↦ forcedHelfrichEnergy κ c₀ F S (additiveVariation X V t))
      (inner ℝ ((4 * Real.pi * κ * c₀) • unitNormal X 0 - F) (V 0)) 0 := by
  intro X
  have h1 := hasDerivAt_helfrichEnergy_additiveVariation_noo (κ := κ) (z₀ := z₀)
    hρB hR hq hS hRS hInt hV hcV hsuppV
  have h2 : HasDerivAt (fun t : ℝ ↦ pointForcePotential F (additiveVariation X V t))
      (-inner ℝ F (V 0)) 0 := by
    have hfun : (fun t : ℝ ↦ pointForcePotential F (additiveVariation X V t)) =
        fun t ↦ -inner ℝ F (X 0) + t * (-inner ℝ F (V 0)) := by
      ext t
      rw [pointForcePotential_def, additiveVariation_def, inner_add_right, real_inner_smul_right]
      ring
    rw [hfun]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (-inner ℝ F (V 0))).const_add (-inner ℝ F (X 0))
  have hfun : (fun t ↦ forcedHelfrichEnergy κ c₀ F S (additiveVariation X V t)) =
      (fun t ↦ helfrichEnergy κ c₀ S (additiveVariation (nooGraphImmersion c₀ ρB z₀) V t)) +
        fun t ↦ pointForcePotential F (additiveVariation X V t) :=
    funext fun t ↦ forcedHelfrichEnergy_def κ c₀ F S (additiveVariation X V t)
  rw [hfun]
  refine (h1.add h2).congr_deriv ?_
  dsimp only [X]
  rw [inner_sub_left, real_inner_smul_left, real_inner_comm (unitNormal _ 0) (V 0)]
  ring

/-- Stationarity of the NOO graph immersion for the point-forced functional with normal point
force `F = (4π κ c₀) • n(0)` under all compactly supported `C²` additive variations
(Section 2.5.1, `\eqref{eq:forcebalance}`). -/
theorem forcedHelfrichEnergy_stationary_of_normalForce {κ c₀ ρB z₀ R : ℝ}
    (hρB : 0 < ρB) (hR : 0 < R) (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1)
    {S : Set Plane2} (hS : MeasurableSet S) (hRS : Metric.ball (0 : Plane2) R ⊆ S)
    (hInt : IntegrableOn (fun x ↦
      (twoMeanCurvature (nooGraphImmersion c₀ ρB z₀) x - c₀) ^ 2 *
        areaDensity (nooGraphImmersion c₀ ρB z₀) x) S)
    {V : Plane2 → Space3} (hV : ContDiff ℝ 2 V) (hcV : HasCompactSupport V)
    (hsuppV : tsupport V ⊆ Metric.ball (0 : Plane2) R) :
    let X := nooGraphImmersion c₀ ρB z₀
    let F := (4 * Real.pi * κ * c₀) • unitNormal X 0
    HasDerivAt (fun t ↦ forcedHelfrichEnergy κ c₀ F S (additiveVariation X V t)) 0 0 := by
  intro X F
  have h := hasDerivAt_forcedHelfrichEnergy_additiveVariation_noo (κ := κ) (z₀ := z₀) F
    hρB hR hq hS hRS hInt hV hcV hsuppV
  dsimp only [X, F] at h ⊢
  simpa using h

/-- Normal-variation force balance condition (`\eqref{eq:forcebalance}`, Section 2.5.1):
for a test field normal at the origin (`V 0 = η₀ • n(0)` with `η₀ ≠ 0`), the first variation of
the point-forced functional vanishes if and only if `⟨F, n(0)⟩ = 4π κ c₀`. -/
theorem forcedHelfrichEnergy_normal_stationary_iff {κ c₀ ρB z₀ R η₀ : ℝ}
    (F : Space3) (hη₀ : η₀ ≠ 0) (hρB : 0 < ρB) (hR : 0 < R)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1)
    {S : Set Plane2} (hS : MeasurableSet S) (hRS : Metric.ball (0 : Plane2) R ⊆ S)
    (hInt : IntegrableOn (fun x ↦
      (twoMeanCurvature (nooGraphImmersion c₀ ρB z₀) x - c₀) ^ 2 *
        areaDensity (nooGraphImmersion c₀ ρB z₀) x) S)
    {V : Plane2 → Space3} (hV : ContDiff ℝ 2 V) (hcV : HasCompactSupport V)
    (hsuppV : tsupport V ⊆ Metric.ball (0 : Plane2) R)
    (hV0 : V 0 = η₀ • unitNormal (nooGraphImmersion c₀ ρB z₀) 0) :
    let X := nooGraphImmersion c₀ ρB z₀
    deriv (fun t ↦ forcedHelfrichEnergy κ c₀ F S (additiveVariation X V t)) 0 = 0 ↔
      inner ℝ F (unitNormal X 0) = 4 * Real.pi * κ * c₀ := by
  intro X
  have h := hasDerivAt_forcedHelfrichEnergy_additiveVariation_noo (κ := κ) (z₀ := z₀) F
    hρB hR hq hS hRS hInt hV hcV hsuppV
  rw [h.deriv, hV0, inner_sub_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_right,
    unitNormal_inner_self (by rw [nooGraphImmersion_areaDensity_zero c₀ hρB z₀]; exact one_ne_zero)]
  have hfac : 4 * Real.pi * κ * c₀ * (η₀ * 1) - η₀ * inner ℝ F (unitNormal X 0) =
      η₀ * (4 * Real.pi * κ * c₀ - inner ℝ F (unitNormal X 0)) := by ring
  rw [hfac, mul_eq_zero, or_iff_right hη₀, sub_eq_zero, eq_comm]

/-- Pinned-point stationarity (Section 2.5.2, lines 308–310):
if an admissible compactly supported `C²` variation preserves the dimple center `X(0)` (so
`V(0) = 0`), then the first variation of `helfrichEnergy` at `t = 0` vanishes. -/
theorem hasDerivAt_helfrichEnergy_pinned_additiveVariation_noo {κ c₀ ρB z₀ R : ℝ}
    (hρB : 0 < ρB) (hR : 0 < R) (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1)
    {S : Set Plane2} (hS : MeasurableSet S) (hRS : Metric.ball (0 : Plane2) R ⊆ S)
    (hInt : IntegrableOn (fun x ↦
      (twoMeanCurvature (nooGraphImmersion c₀ ρB z₀) x - c₀) ^ 2 *
        areaDensity (nooGraphImmersion c₀ ρB z₀) x) S)
    {V : Plane2 → Space3} (hV : ContDiff ℝ 2 V) (hcV : HasCompactSupport V)
    (hsuppV : tsupport V ⊆ Metric.ball (0 : Plane2) R) (hpin : V 0 = 0) :
    HasDerivAt
      (fun t ↦ helfrichEnergy κ c₀ S (additiveVariation (nooGraphImmersion c₀ ρB z₀) V t)) 0 0 := by
  have h := hasDerivAt_helfrichEnergy_additiveVariation_noo (κ := κ) (z₀ := z₀)
    hρB hR hq hS hRS hInt hV hcV hsuppV
  simpa [hpin] using h

end Papers.arxiv_2609_28278
