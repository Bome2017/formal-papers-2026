module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raúl Fierro, Gastón Vergara-Hermosilla,
   "Remarks on a Liouville-type theorem by Chae and Wolf for stationary Navier-Stokes
   equations", arXiv:2609.06013v1, https://arxiv.org/abs/2609.06013. Original paper copyright
   (c) 2026 Raúl Fierro, Gastón Vergara-Hermosilla, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.StationaryNavierStokes
public import Papers.arxiv_2609_06013.AnnulusDecay
public import Papers.arxiv_2609_06013.BogovskiiShell
public import Papers.arxiv_2609_06013.MollifierLimits
public import Papers.arxiv_2609_06013.SolenoidalCutoff
public import Papers.arxiv_2609_06013.WeakEnergyIdentity

import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Local Caccioppoli Energy Inequality on Three-Dimensional Balls

This module proves the local gradient Caccioppoli estimate (Section 3 and Remark 1.4 of Fierro and
Vergara-Hermosilla, `arXiv:2609.06013v1`) directly from the weak solenoidal stationary
Navier–Stokes formulation under standard Lean axioms: for every weak stationary Navier–Stokes
solution $v \in \dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$ with weak Fréchet derivative $D v$, there
exists $C > 0$ (independent of $R$) such that for every $R \ge 1$,
$$
\int_{B_{R/2}} \|D v(x)\|^2\,dx
\le C\,\bigl(I_1(v, R) + I_2(v, R)\bigr)
= C \left( R^{-1}\int_{A_R} \|v\|^3\,dx + R^{-1/6} + R^{-7/6}\int_{B_{2R}} \|v\|^3\,dx \right).
$$
We test the weak solenoidal formulation against the smooth divergence-free compactly supported
test fields $\varphi_n = \zeta_R v_n - w_n$, where $\zeta_R$ is the rescaled radial cutoff from
`SolenoidalCutoff`, $v_n = \rho_n * v$ are the smooth solenoidal mollifications, and $w_n$ solves
$\mathrm{div}\,w_n = D\zeta_R(v_n)$ on $A_R$ via the scale-invariant Bogovskiĭ right-inverse from
`BogovskiiShell`. Passing to the limit $n \to \infty$ using `MollifierLimits` and applying
`integral_radialCutoff_convection_self_eq`, `integral_hsInner_fderiv_smulRight_radialCutoff`,
Jensen's $L^2$–$L^3$ shell bounds, and Young's inequality yields the local Caccioppoli estimate for
both weak and classical solutions.

All declarations in this module rely solely on standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_06013.exists_caccioppoli_annulusAR_bound`: local Caccioppoli inequality on
  $B_{R/2}$ for weakly stationary $\dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$ solutions.
* `Papers.arxiv_2609_06013.exists_caccioppoli_annulusAR_bound_classical`: specialization of the
  local Caccioppoli inequality to classical stationary Navier–Stokes solutions $(v, P)$.

## Source correspondence

* `v1.tex` (`arXiv:2609.06013v1`):
  * Section 1, Remark 1.4 and Section 3 (local Caccioppoli estimate):
    `exists_caccioppoli_annulusAR_bound`, `exists_caccioppoli_annulusAR_bound_classical`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_06013

open ContinuousLinearMap Filter Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Topology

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

private lemma integrable_hsInner_of_continuous_compactSupport
    {Dv : Vec3 → (Vec3 →L[ℝ] Vec3)} (hDv_lp : MemLp Dv 2 volume)
    {G : Vec3 → (Vec3 →L[ℝ] Vec3)} (hG_cont : Continuous G) (hG_cs : HasCompactSupport G) :
    Integrable (fun x ↦ hsInner (Dv x) (G x)) volume := by
  let K : Set Vec3 := tsupport G
  have hK_cp : IsCompact K := hG_cs.isCompact
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simp [hK_cp.measure_lt_top]⟩
  obtain ⟨M, hM⟩ := hG_cont.bounded_above_of_compact_support hG_cs
  have hDv_int : IntegrableOn (fun x ↦ ‖Dv x‖) K volume :=
    (hDv_lp.restrict K).norm.integrable (by norm_num)
  have honK : IntegrableOn (fun x ↦ hsInner (Dv x) (G x)) K volume := by
    refine (hDv_int.const_mul (9 * max M 0)).mono' ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
    · exact (aestronglyMeasurable_hsInner hDv_lp.aestronglyMeasurable
        hG_cont.aestronglyMeasurable).restrict
    · calc ‖hsInner (Dv x) (G x)‖
          ≤ 9 * ‖Dv x‖ * ‖G x‖ := abs_hsInner_le _ _
        _ ≤ 9 * ‖Dv x‖ * max M 0 := by gcongr; exact (hM x).trans (le_max_left _ _)
        _ = 9 * max M 0 * ‖Dv x‖ := by ring
  refine (integrableOn_iff_integrable_of_support_subset fun x hx ↦ ?_).mp honK
  by_contra hxK
  have hG0 : G x = 0 := image_eq_zero_of_notMem_tsupport hxK
  exact hx (by
    dsimp only; rw [hG0, ← zero_smul ℝ (0 : Vec3 →L[ℝ] Vec3), hsInner_smul_right, zero_mul])

private lemma integrable_inner_apply_of_continuous_compactSupport
    {v : Vec3 → Vec3} (hv : IncompressibleNavierStokes.MemDotH1Vec3 v)
    {F : Vec3 → (Vec3 →L[ℝ] Vec3)} (hF_cont : Continuous F) (hF_cs : HasCompactSupport F) :
    Integrable (fun x ↦ ⟪F x (v x), v x⟫_ℝ) volume := by
  let K : Set Vec3 := tsupport F
  have hK_cp : IsCompact K := hF_cs.isCompact
  obtain ⟨M, hM⟩ := hF_cont.bounded_above_of_compact_support hF_cs
  have hv2_loc : IntegrableOn (fun x ↦ ‖v x‖ ^ 2) K volume :=
    (hv.locallyIntegrable_norm_pow (by norm_num) (by norm_num)).integrableOn_isCompact hK_cp
  have hmeas : AEStronglyMeasurable (fun x ↦ ⟪F x (v x), v x⟫_ℝ) (volume.restrict K) := by
    have hv_m : AEStronglyMeasurable v (volume.restrict K) :=
      hv.memLp_six.aestronglyMeasurable.restrict
    exact (((ContinuousLinearMap.apply ℝ Vec3).flip.continuous₂.comp_aestronglyMeasurable₂
      hF_cont.aestronglyMeasurable.restrict hv_m).inner hv_m)
  have honK : IntegrableOn (fun x ↦ ⟪F x (v x), v x⟫_ℝ) K volume := by
    refine (hv2_loc.const_mul (max M 0)).mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
    calc ‖⟪F x (v x), v x⟫_ℝ‖
        ≤ ‖F x (v x)‖ * ‖v x‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖F x‖ * ‖v x‖) * ‖v x‖ := by gcongr; exact (F x).le_opNorm (v x)
      _ ≤ (max M 0 * ‖v x‖) * ‖v x‖ := by gcongr; exact (hM x).trans (le_max_left _ _)
      _ = max M 0 * ‖v x‖ ^ 2 := by ring
  refine (integrableOn_iff_integrable_of_support_subset fun x hx ↦ ?_).mp honK
  by_contra hxK
  have hF0 : F x = 0 := image_eq_zero_of_notMem_tsupport hxK
  exact hx (by simp [hF0])

private lemma integrable_cutoff_hsInner_self_loc
    {v : Vec3 → Vec3} {Dv : Vec3 → (Vec3 →L[ℝ] Vec3)}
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

private lemma integrable_laplacian_radialCutoff_norm_sq
    {v : Vec3 → Vec3} (hv : IncompressibleNavierStokes.MemDotH1Vec3 v) {R : ℝ} (hR : 0 < R) :
    Integrable (fun x ↦ Δ (radialCutoff R) x * ‖v x‖ ^ 2) volume := by
  let K : Set Vec3 := annulusAR R
  have hK_cp : IsCompact (Metric.closedBall (0 : Vec3) R) := isCompact_closedBall (0 : Vec3) R
  have hv2_A : IntegrableOn (fun x ↦ ‖v x‖ ^ 2) K volume :=
    ((hv.locallyIntegrable_norm_pow (by norm_num) (by norm_num)).integrableOn_isCompact
      hK_cp).mono_set ((annulusAR_subset_ball R).trans Metric.ball_subset_closedBall)
  obtain ⟨CΔ, _, hCΔ⟩ := exists_norm_laplacian_radialCutoff_le
  have hΔ_cont : Continuous (Δ (radialCutoff R)) :=
    continuousOn_univ.mp
      (((contDiff_radialCutoff hR).of_le (by simp)).contDiffOn.continuousOn_laplacian isOpen_univ)
  have hmeas : AEStronglyMeasurable (fun x ↦ Δ (radialCutoff R) x * ‖v x‖ ^ 2)
      (volume.restrict K) :=
    hΔ_cont.aestronglyMeasurable.restrict.mul
      (hv.memLp_six.aestronglyMeasurable.norm.pow 2).restrict
  have honA : IntegrableOn (fun x ↦ Δ (radialCutoff R) x * ‖v x‖ ^ 2) K volume := by
    refine (hv2_A.const_mul (CΔ * (R ^ 2)⁻¹)).mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖v x‖)]
    calc |Δ (radialCutoff R) x| * ‖v x‖ ^ 2
        ≤ (CΔ * (R ^ 2)⁻¹) * ‖v x‖ ^ 2 := by gcongr; exact hCΔ hR x
      _ = CΔ * (R ^ 2)⁻¹ * ‖v x‖ ^ 2 := by ring
  refine (integrableOn_iff_integrable_of_support_subset fun x hx ↦ ?_).mp honA
  by_contra hxA
  have h0 : Δ (radialCutoff R) x = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm ↦
      hxA (tsupport_laplacian_radialCutoff_subset_annulusAR hR hm)
  exact hx (by simp [h0])

private lemma integrable_fderiv_radialCutoff_norm_sq
    {v : Vec3 → Vec3} (hv : IncompressibleNavierStokes.MemDotH1Vec3 v) {R : ℝ} (hR : 0 < R) :
    Integrable (fun x ↦ fderiv ℝ (radialCutoff R) x (v x) * ‖v x‖ ^ 2) volume := by
  let K : Set Vec3 := annulusAR R
  have hK_cp : IsCompact (Metric.closedBall (0 : Vec3) R) := isCompact_closedBall (0 : Vec3) R
  have hv3_A : IntegrableOn (fun x ↦ ‖v x‖ ^ 3) K volume :=
    ((hv.locallyIntegrable_norm_pow (by norm_num) (by norm_num)).integrableOn_isCompact
      hK_cp).mono_set ((annulusAR_subset_ball R).trans Metric.ball_subset_closedBall)
  obtain ⟨Cζ, _, hCζ⟩ := exists_norm_fderiv_radialCutoff_le
  have hmeas : AEStronglyMeasurable (fun x ↦ fderiv ℝ (radialCutoff R) x (v x) * ‖v x‖ ^ 2)
      (volume.restrict K) := by
    have hv_m : AEStronglyMeasurable v (volume.restrict K) :=
      hv.memLp_six.aestronglyMeasurable.restrict
    have hD_m : AEStronglyMeasurable (fun x ↦ fderiv ℝ (radialCutoff R) x (v x))
        (volume.restrict K) :=
      (ContinuousLinearMap.apply ℝ ℝ).flip.continuous₂.comp_aestronglyMeasurable₂
        ((contDiff_radialCutoff hR).continuous_fderiv (by simp)).aestronglyMeasurable.restrict
        hv_m
    exact hD_m.mul (hv.memLp_six.aestronglyMeasurable.norm.pow 2).restrict
  have honA : IntegrableOn (fun x ↦ fderiv ℝ (radialCutoff R) x (v x) * ‖v x‖ ^ 2) K volume := by
    refine (hv3_A.const_mul (Cζ * R⁻¹)).mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖v x‖)]
    calc |fderiv ℝ (radialCutoff R) x (v x)| * ‖v x‖ ^ 2
        ≤ (‖fderiv ℝ (radialCutoff R) x‖ * ‖v x‖) * ‖v x‖ ^ 2 := by
          gcongr; exact (fderiv ℝ (radialCutoff R) x).le_opNorm (v x)
      _ ≤ (Cζ * R⁻¹ * ‖v x‖) * ‖v x‖ ^ 2 := by gcongr; exact hCζ hR x
      _ = Cζ * R⁻¹ * ‖v x‖ ^ 3 := by ring
  refine (integrableOn_iff_integrable_of_support_subset fun x hx ↦ ?_).mp honA
  by_contra hxA
  have hf0 : fderiv ℝ (radialCutoff R) x = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm ↦
      hxA (tsupport_fderiv_radialCutoff_subset_annulusAR hR hm)
  exact hx (by simp [hf0])

/-- **Local Caccioppoli energy inequality** (Section 3, Remark 1.4): for every weak stationary
Navier–Stokes solution $v \in \dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$ with weak Fréchet derivative
$D v$, there exists $C > 0$ independent of $R$ such that for every $R \ge 1$,
$$
\int_{B_{R/2}} \|D v(x)\|^2\,dx \le C\,\bigl(I_1(v, R) + I_2(v, R)\bigr).
$$ -/
theorem exists_caccioppoli_annulusAR_bound {v : Vec3 → Vec3}
    {Dv : Vec3 → (Vec3 →L[ℝ] Vec3)}
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v)
    (hDv : TauCeti.HasWeakFDerivOn volume ⊤ v Dv)
    (hweak : IncompressibleNavierStokes.IsWeakStationaryNavierStokes3D v) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ}, 1 ≤ R →
      ∫ x in Metric.ball (0 : Vec3) (R / 2), ‖Dv x‖ ^ 2 ≤ C * (termI1 v R + termI2 v R) := by
  rw [IncompressibleNavierStokes.isWeakStationaryNavierStokes3D_iff] at hweak
  obtain ⟨hdiv, _, Dv₀, hDv₀, _, htest⟩ := hweak
  have hae_D : Dv₀ =ᵐ[volume] Dv :=
    (show (volume : Measure Vec3).restrict (⊤ : Opens Vec3) = volume from
      Measure.restrict_univ) ▸ hDv₀.ae_eq hDv
  obtain ⟨Cζ, hCζ_pos, hCζ⟩ := exists_norm_fderiv_radialCutoff_le
  obtain ⟨CΔ, hCΔ_pos, hCΔ⟩ := exists_norm_laplacian_radialCutoff_le
  obtain ⟨CB, hCB_pos, hCB⟩ := exists_real_bogovskii_annulusAR
  have hDv_lp : MemLp Dv 2 volume := hv.memLp_weakFDeriv hDv
  have hDv_sq_nn : 0 ≤ ∫ x, ‖Dv x‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  let C : ℝ :=
    (1 / 2) * CΔ * annulusAvgConst ^ (-(1 / 3 : ℝ)) +
    (1 / 2) * Cζ +
    9 * Real.sqrt (∫ x, ‖Dv x‖ ^ 2) * Real.sqrt CB * Cζ * annulusAvgConst ^ (-(1 / 6 : ℝ)) +
    (1 / 3) * CB * Cζ ^ 3 +
    (2 / 3)
  have hC_pos : 0 < C := by
    have hAC_pos := annulusAvgConst_pos
    positivity
  refine ⟨C, hC_pos, fun {R} hR1 ↦ ?_⟩
  have hR : 0 < R := by linarith
  have hA_fin : volume (annulusAR R) < ⊤ := volume_annulusAR_lt_top R
  have hζ_cd : ContDiff ℝ ∞ (radialCutoff R) := contDiff_radialCutoff hR
  have hζ_cs : HasCompactSupport (radialCutoff R) := hasCompactSupport_radialCutoff hR
  have hDζ_cs : HasCompactSupport (fderiv ℝ (radialCutoff R)) := hζ_cs.fderiv (𝕜 := ℝ)
  have hstep : ∀ n : ℕ,
      (∫ x, radialCutoff R x * hsInner (Dv x) (fderiv ℝ (mollifyVec3 n v) x)) ≤
        -(∫ x, hsInner (Dv x)
            ((fderiv ℝ (radialCutoff R) x).smulRight (mollifyVec3 n v x))) +
        9 * Real.sqrt (∫ x, ‖Dv x‖ ^ 2) * Real.sqrt CB * Cζ *
          (R⁻¹ * Real.sqrt (∫ x in annulusAR R, ‖mollifyVec3 n v x‖ ^ 2)) +
        (∫ x, radialCutoff R x * ⟪fderiv ℝ (mollifyVec3 n v) x (v x), v x⟫_ℝ) +
        (∫ x, fderiv ℝ (radialCutoff R) x (v x) * ⟪mollifyVec3 n v x, v x⟫_ℝ) +
        (1 / 3) * CB * Cζ ^ 3 * (R⁻¹ * ∫ x in annulusAR R, ‖mollifyVec3 n v x‖ ^ 3) +
        (2 / 3) * termI1 v R := by
    intro n
    let vn := mollifyVec3 n v
    have hvn_cd : ContDiff ℝ ∞ vn := contDiff_mollifyVec3 hv n
    have hDvn_cont : Continuous (fderiv ℝ vn) := hvn_cd.continuous_fderiv (by simp)
    let hn : Vec3 → ℝ := fun x ↦ fderiv ℝ (radialCutoff R) x (vn x)
    have hhn_cd : ContDiff ℝ ∞ hn := (hζ_cd.fderiv_right (by simp)).clm_apply hvn_cd
    have hhn_supp : tsupport hn ⊆ annulusAR R := by
      refine (closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport _)).trans
        (tsupport_fderiv_radialCutoff_subset_annulusAR hR)
      rw [Function.mem_support] at hx
      exact subset_tsupport _ fun h0 ↦ hx (by simp [hn, h0])
    have hhn_int : ∫ x, hn x = 0 := integral_fderiv_radialCutoff_mollifyVec3_eq_zero hv hdiv hR n
    obtain ⟨wn, hwn_supp, hwn_div, hwn_L2, hwn_L3⟩ := hCB hR hhn_cd hhn_supp hhn_int
    let φn_fun : Vec3 → Vec3 := fun x ↦ radialCutoff R x • vn x - (wn : Vec3 → Vec3) x
    have hφn_cd : ContDiff ℝ ∞ φn_fun := (hζ_cd.smul hvn_cd).sub wn.contDiff
    have hφn_cs : HasCompactSupport φn_fun :=
      (hζ_cs.mono' fun x hx ↦ subset_tsupport _ fun h0 ↦ hx (by simp [h0])).sub
        wn.hasCompactSupport
    let φn : 𝓓((⊤ : Opens Vec3), Vec3) := ⟨φn_fun, hφn_cd, hφn_cs, subset_univ _⟩
    have hfderiv_φn : ∀ x : Vec3, fderiv ℝ (φn : Vec3 → Vec3) x =
        radialCutoff R x • fderiv ℝ vn x +
          (fderiv ℝ (radialCutoff R) x).smulRight (vn x) -
          fderiv ℝ (wn : Vec3 → Vec3) x := fun x ↦ by
      have hsm : HasFDerivAt (fun y ↦ radialCutoff R y • vn y)
          (radialCutoff R x • fderiv ℝ vn x +
            (fderiv ℝ (radialCutoff R) x).smulRight (vn x)) x :=
        ((hζ_cd.differentiable (by simp) x).hasFDerivAt.smul
          (hvn_cd.differentiable (by simp) x).hasFDerivAt)
      exact (hsm.sub (wn.contDiff.differentiable (by simp) x).hasFDerivAt).fderiv
    have hφn_div : TauCeti.PDE.IsClassicalDivergenceFreeOn Set.univ (φn : Vec3 → Vec3) := by
      refine ⟨(hφn_cd.differentiable (by simp)).differentiableOn, fun x _ ↦ ?_⟩
      rw [TauCeti.PDE.pointwiseDiv_apply, hfderiv_φn x]
      have hlin : ((radialCutoff R x • fderiv ℝ vn x +
          (fderiv ℝ (radialCutoff R) x).smulRight (vn x) -
          fderiv ℝ (wn : Vec3 → Vec3) x : Vec3 →L[ℝ] Vec3) : Vec3 →ₗ[ℝ] Vec3) =
          ((fderiv ℝ (fun y ↦ radialCutoff R y • vn y) x : Vec3 →L[ℝ] Vec3) : Vec3 →ₗ[ℝ] Vec3) -
            ((fderiv ℝ (wn : Vec3 → Vec3) x : Vec3 →L[ℝ] Vec3) : Vec3 →ₗ[ℝ] Vec3) := by
        have hsm : fderiv ℝ (fun y ↦ radialCutoff R y • vn y) x =
            radialCutoff R x • fderiv ℝ vn x +
              (fderiv ℝ (radialCutoff R) x).smulRight (vn x) :=
          ((hζ_cd.differentiable (by simp) x).hasFDerivAt.smul
            (hvn_cd.differentiable (by simp) x).hasFDerivAt).fderiv
        rw [hsm]; rfl
      rw [hlin, map_sub, ← TauCeti.PDE.pointwiseDiv_apply, ← TauCeti.PDE.pointwiseDiv_apply,
        pointwiseDiv_radialCutoff_smul_mollifyVec3 hv hdiv hR n x, hwn_div x, sub_self]
    have hweak_n := htest φn hφn_div
    have hweak_Dv :
        (∫ x, hsInner (Dv x) (fderiv ℝ (φn : Vec3 → Vec3) x)) =
          ∫ x, ⟪fderiv ℝ (φn : Vec3 → Vec3) x (v x), v x⟫_ℝ := by
      have hae_eq : (fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3,
          (Dv₀ x (EuclideanSpace.single j 1) i) *
            (fderiv ℝ (φn : Vec3 → Vec3) x (EuclideanSpace.single j 1) i)) =ᵐ[volume]
          fun x ↦ hsInner (Dv x) (fderiv ℝ (φn : Vec3 → Vec3) x) := by
        filter_upwards [hae_D] with x hx
        rw [hx, hsInner_apply]
      rw [integral_congr_ae hae_eq] at hweak_n
      exact sub_eq_zero.mp hweak_n
    let G₁ : Vec3 → (Vec3 →L[ℝ] Vec3) := fun x ↦ radialCutoff R x • fderiv ℝ vn x
    let G₂ : Vec3 → (Vec3 →L[ℝ] Vec3) :=
      fun x ↦ (fderiv ℝ (radialCutoff R) x).smulRight (vn x)
    let G₃ : Vec3 → (Vec3 →L[ℝ] Vec3) := fderiv ℝ (wn : Vec3 → Vec3)
    have hG₁_cont : Continuous G₁ := hζ_cd.continuous.smul hDvn_cont
    have hG₁_cs : HasCompactSupport G₁ :=
      hζ_cs.mono' fun x hx ↦ subset_tsupport _ fun h0 ↦ hx (by ext u; simp [G₁, h0])
    have hG₂_cont : Continuous G₂ :=
      (ContinuousLinearMap.smulRightL ℝ Vec3 Vec3).continuous₂.comp₂
        (hζ_cd.continuous_fderiv (by simp)) hvn_cd.continuous
    have hG₂_cs : HasCompactSupport G₂ :=
      hDζ_cs.mono' fun x hx ↦ subset_tsupport _ fun h0 ↦ hx (by ext u i; simp [G₂, h0])
    have hG₃_cont : Continuous G₃ := wn.contDiff.continuous_fderiv (by simp)
    have hG₃_cs : HasCompactSupport G₃ := wn.hasCompactSupport.fderiv (𝕜 := ℝ)
    have hT₁_int : Integrable (fun x ↦ hsInner (Dv x) (G₁ x)) volume :=
      integrable_hsInner_of_continuous_compactSupport hDv_lp hG₁_cont hG₁_cs
    have hT₂_int : Integrable (fun x ↦ hsInner (Dv x) (G₂ x)) volume :=
      integrable_hsInner_of_continuous_compactSupport hDv_lp hG₂_cont hG₂_cs
    have hT₃_int : Integrable (fun x ↦ hsInner (Dv x) (G₃ x)) volume :=
      integrable_hsInner_of_continuous_compactSupport hDv_lp hG₃_cont hG₃_cs
    have hS₁_int : Integrable (fun x ↦ ⟪G₁ x (v x), v x⟫_ℝ) volume :=
      integrable_inner_apply_of_continuous_compactSupport hv hG₁_cont hG₁_cs
    have hS₂_int : Integrable (fun x ↦ ⟪G₂ x (v x), v x⟫_ℝ) volume :=
      integrable_inner_apply_of_continuous_compactSupport hv hG₂_cont hG₂_cs
    have hS₃_int : Integrable (fun x ↦ ⟪G₃ x (v x), v x⟫_ℝ) volume :=
      integrable_inner_apply_of_continuous_compactSupport hv hG₃_cont hG₃_cs
    have hT_split :
        (∫ x, hsInner (Dv x) (fderiv ℝ (φn : Vec3 → Vec3) x)) =
          (∫ x, hsInner (Dv x) (G₁ x)) + (∫ x, hsInner (Dv x) (G₂ x)) -
            (∫ x, hsInner (Dv x) (G₃ x)) := by
      have hT₁₂ : Integrable (fun x ↦ hsInner (Dv x) (G₁ x) + hsInner (Dv x) (G₂ x)) volume :=
        hT₁_int.add hT₂_int
      have heq : (fun x ↦ hsInner (Dv x) (fderiv ℝ (φn : Vec3 → Vec3) x)) =
          fun x ↦ (hsInner (Dv x) (G₁ x) + hsInner (Dv x) (G₂ x)) - hsInner (Dv x) (G₃ x) := by
        ext x; rw [hfderiv_φn x, hsInner_sub_right, hsInner_add_right]
      rw [heq, integral_sub hT₁₂ hT₃_int, integral_add hT₁_int hT₂_int]
    have hS_split :
        (∫ x, ⟪fderiv ℝ (φn : Vec3 → Vec3) x (v x), v x⟫_ℝ) =
          (∫ x, ⟪G₁ x (v x), v x⟫_ℝ) + (∫ x, ⟪G₂ x (v x), v x⟫_ℝ) -
            (∫ x, ⟪G₃ x (v x), v x⟫_ℝ) := by
      have hS₁₂ : Integrable (fun x ↦ ⟪G₁ x (v x), v x⟫_ℝ + ⟪G₂ x (v x), v x⟫_ℝ) volume :=
        hS₁_int.add hS₂_int
      have heq : (fun x ↦ ⟪fderiv ℝ (φn : Vec3 → Vec3) x (v x), v x⟫_ℝ) =
          fun x ↦ (⟪G₁ x (v x), v x⟫_ℝ + ⟪G₂ x (v x), v x⟫_ℝ) - ⟪G₃ x (v x), v x⟫_ℝ := by
        ext x
        rw [hfderiv_φn x, sub_apply, add_apply, inner_sub_left, inner_add_left]
      rw [heq, integral_sub hS₁₂ hS₃_int, integral_add hS₁_int hS₂_int]
    have hT₁_eq : (∫ x, hsInner (Dv x) (G₁ x)) =
        ∫ x, radialCutoff R x * hsInner (Dv x) (fderiv ℝ vn x) :=
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ hsInner_smul_right _ _ _)
    have hS₁_eq : (∫ x, ⟪G₁ x (v x), v x⟫_ℝ) =
        ∫ x, radialCutoff R x * ⟪fderiv ℝ vn x (v x), v x⟫_ℝ :=
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        dsimp only [G₁]; rw [smul_apply, real_inner_smul_left])
    have hS₂_eq : (∫ x, ⟪G₂ x (v x), v x⟫_ℝ) =
        ∫ x, fderiv ℝ (radialCutoff R) x (v x) * ⟪vn x, v x⟫_ℝ :=
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        dsimp only [G₂]; rw [smulRight_apply, real_inner_smul_left])
    have hhn_cs_ball : ∀ (p : ℕ), p ≠ 0 →
        HasCompactSupport (fun x ↦ |hn x| ^ p) := fun p hp ↦
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Vec3) R)
        fun x hx ↦ Metric.ball_subset_closedBall
          (annulusAR_subset_ball R (hhn_supp (subset_tsupport _ fun h0 ↦
            hx (by simp [h0, zero_pow hp]))))
    have hwn_L2_bd : ∫ x, ‖G₃ x‖ ^ 2 ≤
        CB * (Cζ ^ 2 * (R ^ 2)⁻¹ * ∫ x in annulusAR R, ‖vn x‖ ^ 2) := by
      have hhn2_int : Integrable (fun x ↦ |hn x| ^ 2) volume :=
        (hhn_cd.continuous.abs.pow 2).integrable_of_hasCompactSupport
          (hhn_cs_ball 2 (by norm_num))
      have hvn2_int : IntegrableOn (fun x ↦ (Cζ * R⁻¹) ^ 2 * ‖vn x‖ ^ 2)
          (annulusAR R) volume :=
        (((hvn_cd.continuous.norm.pow 2).const_mul
          ((Cζ * R⁻¹) ^ 2)).locallyIntegrable.integrableOn_isCompact
          (isCompact_closedBall (0 : Vec3) R)).mono_set
          ((annulusAR_subset_ball R).trans Metric.ball_subset_closedBall)
      have hpt : ∀ x : Vec3, |hn x| ^ 2 ≤ (Cζ * R⁻¹) ^ 2 * ‖vn x‖ ^ 2 := fun x ↦ by
        have h1 : |hn x| ≤ Cζ * R⁻¹ * ‖vn x‖ :=
          ((fderiv ℝ (radialCutoff R) x).le_opNorm (vn x)).trans
            (mul_le_mul_of_nonneg_right (hCζ hR x) (norm_nonneg _))
        simpa only [mul_pow] using pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hle : ∫ x, |hn x| ^ 2 ≤ (Cζ * R⁻¹) ^ 2 * ∫ x in annulusAR R, ‖vn x‖ ^ 2 := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          have h0 : hn x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hhn_supp hm)
          simp [h0], ← integral_const_mul]
        exact integral_mono hhn2_int.integrableOn hvn2_int fun x ↦ hpt x
      refine hwn_L2.trans (mul_le_mul_of_nonneg_left ?_ hCB_pos.le)
      simpa only [mul_pow, inv_pow] using hle
    have hT₃_bd : |∫ x, hsInner (Dv x) (G₃ x)| ≤
        9 * Real.sqrt (∫ x, ‖Dv x‖ ^ 2) * Real.sqrt CB * Cζ *
          (R⁻¹ * Real.sqrt (∫ x in annulusAR R, ‖vn x‖ ^ 2)) := by
      have hG₃_lp : MemLp (fun x ↦ ‖G₃ x‖) 2 volume :=
        (hG₃_cont.norm.memLp_of_hasCompactSupport hG₃_cs.norm)
      have hprod_int : Integrable (fun x ↦ 9 * (‖Dv x‖ * ‖G₃ x‖)) volume := by
        simpa only [Pi.mul_apply] using (hDv_lp.norm.integrable_mul hG₃_lp).const_mul 9
      have hcs := abs_integral_mul_le_sqrt hDv_lp.norm hG₃_lp
      have hnn_int : 0 ≤ ∫ x, ‖Dv x‖ * ‖G₃ x‖ :=
        integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have hsqrt_G₃ : Real.sqrt (∫ x, ‖G₃ x‖ ^ 2) ≤
          Real.sqrt CB * Cζ * (R⁻¹ * Real.sqrt (∫ x in annulusAR R, ‖vn x‖ ^ 2)) := by
        have h1 : Real.sqrt (∫ x, ‖G₃ x‖ ^ 2) ≤
            Real.sqrt (CB * (Cζ ^ 2 * (R ^ 2)⁻¹ * ∫ x in annulusAR R, ‖vn x‖ ^ 2)) :=
          Real.sqrt_le_sqrt hwn_L2_bd
        rw [Real.sqrt_mul hCB_pos.le,
          Real.sqrt_mul (mul_nonneg (sq_nonneg Cζ) (inv_nonneg.mpr (sq_nonneg R))),
          Real.sqrt_mul (sq_nonneg Cζ), Real.sqrt_sq hCζ_pos.le,
          Real.sqrt_inv, Real.sqrt_sq hR.le] at h1
        linarith
      calc |∫ x, hsInner (Dv x) (G₃ x)|
          ≤ ∫ x, ‖hsInner (Dv x) (G₃ x)‖ := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun x ↦ hsInner (Dv x) (G₃ x))
        _ ≤ ∫ x, 9 * (‖Dv x‖ * ‖G₃ x‖) :=
            integral_mono hT₃_int.norm hprod_int fun x ↦ by
              simpa [Real.norm_eq_abs, mul_assoc] using abs_hsInner_le (Dv x) (G₃ x)
        _ = 9 * ∫ x, ‖Dv x‖ * ‖G₃ x‖ := integral_const_mul _ _
        _ ≤ 9 * (Real.sqrt (∫ x, ‖Dv x‖ ^ 2) * Real.sqrt (∫ x, ‖G₃ x‖ ^ 2)) := by
            gcongr; simpa only [abs_of_nonneg hnn_int] using hcs
        _ ≤ 9 * (Real.sqrt (∫ x, ‖Dv x‖ ^ 2) *
              (Real.sqrt CB * Cζ * (R⁻¹ * Real.sqrt (∫ x in annulusAR R, ‖vn x‖ ^ 2)))) := by
            gcongr
        _ = 9 * Real.sqrt (∫ x, ‖Dv x‖ ^ 2) * Real.sqrt CB * Cζ *
              (R⁻¹ * Real.sqrt (∫ x in annulusAR R, ‖vn x‖ ^ 2)) := by ring
    have hwn_L3_bd : R ^ 2 * ∫ x, ‖G₃ x‖ ^ 3 ≤
        CB * Cζ ^ 3 * (R⁻¹ * ∫ x in annulusAR R, ‖vn x‖ ^ 3) := by
      have hhn3_int : Integrable (fun x ↦ |hn x| ^ 3) volume :=
        (hhn_cd.continuous.abs.pow 3).integrable_of_hasCompactSupport
          (hhn_cs_ball 3 (by norm_num))
      have hvn3_int : IntegrableOn (fun x ↦ (Cζ * R⁻¹) ^ 3 * ‖vn x‖ ^ 3)
          (annulusAR R) volume :=
        (((hvn_cd.continuous.norm.pow 3).const_mul
          ((Cζ * R⁻¹) ^ 3)).locallyIntegrable.integrableOn_isCompact
          (isCompact_closedBall (0 : Vec3) R)).mono_set
          ((annulusAR_subset_ball R).trans Metric.ball_subset_closedBall)
      have hpt : ∀ x : Vec3, |hn x| ^ 3 ≤ (Cζ * R⁻¹) ^ 3 * ‖vn x‖ ^ 3 := fun x ↦ by
        have h1 : |hn x| ≤ Cζ * R⁻¹ * ‖vn x‖ :=
          ((fderiv ℝ (radialCutoff R) x).le_opNorm (vn x)).trans
            (mul_le_mul_of_nonneg_right (hCζ hR x) (norm_nonneg _))
        simpa only [mul_pow] using pow_le_pow_left₀ (abs_nonneg _) h1 3
      have hle : ∫ x, |hn x| ^ 3 ≤ (Cζ * R⁻¹) ^ 3 * ∫ x in annulusAR R, ‖vn x‖ ^ 3 := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          have h0 : hn x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hhn_supp hm)
          simp [h0], ← integral_const_mul]
        exact integral_mono hhn3_int.integrableOn hvn3_int fun x ↦ hpt x
      have hR_cub : R ^ 2 * (CB * ((Cζ * R⁻¹) ^ 3 * ∫ x in annulusAR R, ‖vn x‖ ^ 3)) =
          CB * Cζ ^ 3 * (R⁻¹ * ∫ x in annulusAR R, ‖vn x‖ ^ 3) := by
        field_simp [hR.ne']
      calc R ^ 2 * ∫ x, ‖G₃ x‖ ^ 3
          ≤ R ^ 2 * (CB * ∫ x, |hn x| ^ 3) :=
            mul_le_mul_of_nonneg_left hwn_L3 (sq_nonneg R)
        _ ≤ R ^ 2 * (CB * ((Cζ * R⁻¹) ^ 3 * ∫ x in annulusAR R, ‖vn x‖ ^ 3)) := by gcongr
        _ = CB * Cζ ^ 3 * (R⁻¹ * ∫ x in annulusAR R, ‖vn x‖ ^ 3) := hR_cub
    have hS₃_bd : |∫ x, ⟪G₃ x (v x), v x⟫_ℝ| ≤
        (1 / 3) * CB * Cζ ^ 3 * (R⁻¹ * ∫ x in annulusAR R, ‖vn x‖ ^ 3) +
          (2 / 3) * termI1 v R := by
      have hG₃_supp : tsupport G₃ ⊆ annulusAR R :=
        (tsupport_fderiv_subset ℝ (f := (wn : Vec3 → Vec3))).trans hwn_supp
      have hG₃_3_int : Integrable (fun x ↦ ‖G₃ x‖ ^ 3) volume :=
        (hG₃_cont.norm.pow 3).integrable_of_hasCompactSupport
          (hG₃_cs.norm.comp_left (zero_pow (by norm_num : 3 ≠ 0)))
      have hv3_A : IntegrableOn (fun x ↦ ‖v x‖ ^ 3) (annulusAR R) volume :=
        ((hv.locallyIntegrable_norm_pow (by norm_num) (by norm_num)).integrableOn_isCompact
          (isCompact_closedBall (0 : Vec3) R)).mono_set
          ((annulusAR_subset_ball R).trans Metric.ball_subset_closedBall)
      have hpt : ∀ x : Vec3, ‖⟪G₃ x (v x), v x⟫_ℝ‖ ≤
          (1 / 3) * R ^ 2 * ‖G₃ x‖ ^ 3 + (2 / 3) * R⁻¹ * ‖v x‖ ^ 3 := fun x ↦ by
        have hy := young_cube_three_halves
          (mul_nonneg hR.le (norm_nonneg (G₃ x))) (sq_nonneg ‖v x‖)
        have h32 : (‖v x‖ ^ 2) ^ (3 / 2 : ℝ) = ‖v x‖ ^ 3 := by
          rw [← Real.rpow_natCast ‖v x‖ 2, ← Real.rpow_mul (norm_nonneg (v x))]
          norm_num
        rw [h32] at hy
        have hy' := mul_le_mul_of_nonneg_left hy (inv_pos.mpr hR).le
        have hL_eq : R⁻¹ * ((R * ‖G₃ x‖) * ‖v x‖ ^ 2) = ‖G₃ x‖ * ‖v x‖ ^ 2 := by
          field_simp [hR.ne']
        have hR_eq : R⁻¹ * ((R * ‖G₃ x‖) ^ 3 / 3 + 2 / 3 * ‖v x‖ ^ 3) =
            (1 / 3) * R ^ 2 * ‖G₃ x‖ ^ 3 + (2 / 3) * R⁻¹ * ‖v x‖ ^ 3 := by
          field_simp [hR.ne']
        rw [hL_eq, hR_eq] at hy'
        calc ‖⟪G₃ x (v x), v x⟫_ℝ‖
            ≤ ‖G₃ x (v x)‖ * ‖v x‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖G₃ x‖ * ‖v x‖) * ‖v x‖ := by gcongr; exact (G₃ x).le_opNorm (v x)
          _ = ‖G₃ x‖ * ‖v x‖ ^ 2 := by ring
          _ ≤ (1 / 3) * R ^ 2 * ‖G₃ x‖ ^ 3 + (2 / 3) * R⁻¹ * ‖v x‖ ^ 3 := hy'
      have hset_eq : ∫ x, ‖⟪G₃ x (v x), v x⟫_ℝ‖ =
          ∫ x in annulusAR R, ‖⟪G₃ x (v x), v x⟫_ℝ‖ :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          have h0 : G₃ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hG₃_supp hm)
          simp [h0]).symm
      have hrhs_int : IntegrableOn
          (fun x ↦ (1 / 3) * R ^ 2 * ‖G₃ x‖ ^ 3 + (2 / 3) * R⁻¹ * ‖v x‖ ^ 3)
          (annulusAR R) volume :=
        (hG₃_3_int.integrableOn.const_mul ((1 / 3) * R ^ 2)).add
          (hv3_A.const_mul ((2 / 3) * R⁻¹))
      calc |∫ x, ⟪G₃ x (v x), v x⟫_ℝ|
          ≤ ∫ x, ‖⟪G₃ x (v x), v x⟫_ℝ‖ := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun x ↦ ⟪G₃ x (v x), v x⟫_ℝ)
        _ = ∫ x in annulusAR R, ‖⟪G₃ x (v x), v x⟫_ℝ‖ := hset_eq
        _ ≤ ∫ x in annulusAR R,
              ((1 / 3) * R ^ 2 * ‖G₃ x‖ ^ 3 + (2 / 3) * R⁻¹ * ‖v x‖ ^ 3) :=
            integral_mono hS₃_int.norm.integrableOn hrhs_int hpt
        _ = (1 / 3) * R ^ 2 * (∫ x in annulusAR R, ‖G₃ x‖ ^ 3) +
              (2 / 3) * (R⁻¹ * ∫ x in annulusAR R, ‖v x‖ ^ 3) := by
            rw [integral_add (hG₃_3_int.integrableOn.const_mul ((1 / 3) * R ^ 2))
              (hv3_A.const_mul ((2 / 3) * R⁻¹)),
              integral_const_mul, integral_const_mul]; ring
        _ ≤ (1 / 3) * R ^ 2 * (∫ x, ‖G₃ x‖ ^ 3) + (2 / 3) * termI1 v R := by
            refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
              (by rw [termI1_apply])
            exact setIntegral_le_integral hG₃_3_int
              (Filter.Eventually.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) 3)
        _ ≤ (1 / 3) * (CB * Cζ ^ 3 * (R⁻¹ * ∫ x in annulusAR R, ‖vn x‖ ^ 3)) +
              (2 / 3) * termI1 v R := by
            have heq : (1 / 3) * R ^ 2 * ∫ x, ‖G₃ x‖ ^ 3 =
                (1 / 3) * (R ^ 2 * ∫ x, ‖G₃ x‖ ^ 3) := by ring
            rw [heq]; gcongr
        _ = (1 / 3) * CB * Cζ ^ 3 * (R⁻¹ * ∫ x in annulusAR R, ‖vn x‖ ^ 3) +
              (2 / 3) * termI1 v R := by ring
    have hmain_eq : (∫ x, radialCutoff R x * hsInner (Dv x) (fderiv ℝ vn x)) =
        -(∫ x, hsInner (Dv x) (G₂ x)) + (∫ x, hsInner (Dv x) (G₃ x)) +
          (∫ x, radialCutoff R x * ⟪fderiv ℝ vn x (v x), v x⟫_ℝ) +
          (∫ x, fderiv ℝ (radialCutoff R) x (v x) * ⟪vn x, v x⟫_ℝ) -
          (∫ x, ⟪G₃ x (v x), v x⟫_ℝ) := by
      rw [← hT₁_eq, ← hS₁_eq, ← hS₂_eq]; linarith [hweak_Dv, hT_split, hS_split]
    have hT₃_le : (∫ x, hsInner (Dv x) (G₃ x)) ≤ |∫ x, hsInner (Dv x) (G₃ x)| := le_abs_self _
    have hS₃_le : -(∫ x, ⟪G₃ x (v x), v x⟫_ℝ) ≤ |∫ x, ⟪G₃ x (v x), v x⟫_ℝ| :=
      neg_le_abs _
    linarith [hmain_eq, hT₃_le, hS₃_le, hT₃_bd, hS₃_bd]
  have hlim_lhs : Tendsto (fun n ↦
      ∫ x, radialCutoff R x * hsInner (Dv x) (fderiv ℝ (mollifyVec3 n v) x))
      atTop (𝓝 (∫ x, radialCutoff R x * hsInner (Dv x) (Dv x))) :=
    tendsto_integral_cutoff_hsInner hv hDv hR
  have hlim_T₂ : Tendsto (fun n ↦
      -(∫ x, hsInner (Dv x)
        ((fderiv ℝ (radialCutoff R) x).smulRight (mollifyVec3 n v x))))
      atTop (𝓝 ((1 / 2 : ℝ) * ∫ x, Δ (radialCutoff R) x * ‖v x‖ ^ 2)) := by
    have h := (tendsto_integral_fderiv_smulRight_mollifyVec3 hv hDv hR).neg
    rwa [integral_hsInner_fderiv_smulRight_radialCutoff hv hDv hR,
      show -(-(1 / 2 : ℝ) * ∫ x, Δ (radialCutoff R) x * ‖v x‖ ^ 2) =
        (1 / 2 : ℝ) * ∫ x, Δ (radialCutoff R) x * ‖v x‖ ^ 2 by ring] at h
  have hlim_T₃ : Tendsto (fun n ↦
      9 * Real.sqrt (∫ x, ‖Dv x‖ ^ 2) * Real.sqrt CB * Cζ *
        (R⁻¹ * Real.sqrt (∫ x in annulusAR R, ‖mollifyVec3 n v x‖ ^ 2)))
      atTop (𝓝 (9 * Real.sqrt (∫ x, ‖Dv x‖ ^ 2) * Real.sqrt CB * Cζ *
        (R⁻¹ * Real.sqrt (∫ x in annulusAR R, ‖v x‖ ^ 2)))) := by
    have hsq := (tendsto_setIntegral_norm_sq_mollifyVec3 hv hA_fin).sqrt
    exact ((hsq.const_mul R⁻¹).const_mul
      (9 * Real.sqrt (∫ x, ‖Dv x‖ ^ 2) * Real.sqrt CB * Cζ))
  have hlim_S₁ : Tendsto (fun n ↦
      ∫ x, radialCutoff R x * ⟪fderiv ℝ (mollifyVec3 n v) x (v x), v x⟫_ℝ)
      atTop (𝓝 (-(1 / 2 : ℝ) * ∫ x, (fderiv ℝ (radialCutoff R) x (v x)) * ‖v x‖ ^ 2)) := by
    have h := tendsto_integral_cutoff_convection hv hDv hR
    rwa [integral_radialCutoff_convection_self_eq hv hdiv hDv hR] at h
  have hlim_S₂ : Tendsto (fun n ↦
      ∫ x, fderiv ℝ (radialCutoff R) x (v x) * ⟪mollifyVec3 n v x, v x⟫_ℝ)
      atTop (𝓝 (∫ x, fderiv ℝ (radialCutoff R) x (v x) * ‖v x‖ ^ 2)) :=
    tendsto_integral_fderiv_convection_mollifyVec3 hv hR
  have hlim_cube : Tendsto (fun n ↦
      (1 / 3 : ℝ) * CB * Cζ ^ 3 * (R⁻¹ * ∫ x in annulusAR R, ‖mollifyVec3 n v x‖ ^ 3))
      atTop (𝓝 ((1 / 3 : ℝ) * CB * Cζ ^ 3 * termI1 v R)) := by
    have h := ((tendsto_setIntegral_norm_cube_mollifyVec3 hv hA_fin).const_mul R⁻¹).const_mul
      ((1 / 3 : ℝ) * CB * Cζ ^ 3)
    rwa [← termI1_apply] at h
  have hlim_rhs := ((((hlim_T₂.add hlim_T₃).add hlim_S₁).add hlim_S₂).add hlim_cube).add
    (tendsto_const_nhds (x := (2 / 3 : ℝ) * termI1 v R))
  have hlimit_ineq : (∫ x, radialCutoff R x * hsInner (Dv x) (Dv x)) ≤
      (1 / 2 : ℝ) * (∫ x, Δ (radialCutoff R) x * ‖v x‖ ^ 2) +
        (1 / 2 : ℝ) * (∫ x, fderiv ℝ (radialCutoff R) x (v x) * ‖v x‖ ^ 2) +
        9 * Real.sqrt (∫ x, ‖Dv x‖ ^ 2) * Real.sqrt CB * Cζ *
          (R⁻¹ * Real.sqrt (∫ x in annulusAR R, ‖v x‖ ^ 2)) +
        ((1 / 3 : ℝ) * CB * Cζ ^ 3 + (2 / 3)) * termI1 v R := by
    have hle := le_of_tendsto_of_tendsto' hlim_lhs hlim_rhs hstep
    linarith
  have hlhs_lower : ∫ x in Metric.ball (0 : Vec3) (R / 2), ‖Dv x‖ ^ 2 ≤
      ∫ x, radialCutoff R x * hsInner (Dv x) (Dv x) := by
    have hpt_ball : ∀ x ∈ Metric.ball (0 : Vec3) (R / 2),
        ‖Dv x‖ ^ 2 ≤ radialCutoff R x * hsInner (Dv x) (Dv x) := by
      intro x hx
      rw [radialCutoff_eq_one_of_mem_ball hR hx, one_mul]
      exact norm_sq_le_hsInner_self (Dv x)
    have hcut_int := integrable_cutoff_hsInner_self_loc hv hDv hR
    have hball_int : IntegrableOn (fun x ↦ ‖Dv x‖ ^ 2) (Metric.ball (0 : Vec3) (R / 2)) volume :=
      (hDv_lp.integrable_norm_pow (by norm_num)).integrableOn
    calc ∫ x in Metric.ball (0 : Vec3) (R / 2), ‖Dv x‖ ^ 2
        ≤ ∫ x in Metric.ball (0 : Vec3) (R / 2),
            radialCutoff R x * hsInner (Dv x) (Dv x) :=
          setIntegral_mono_on hball_int hcut_int.integrableOn measurableSet_ball hpt_ball
      _ ≤ ∫ x, radialCutoff R x * hsInner (Dv x) (Dv x) :=
          setIntegral_le_integral hcut_int (Filter.Eventually.of_forall fun x ↦
            mul_nonneg (radialCutoff_nonneg hR x) (hsInner_self_nonneg (Dv x)))
  have hI1_nn : 0 ≤ termI1 v R := termI1_nonneg v hR.le
  have hI2_nn : 0 ≤ termI2 v R := termI2_nonneg v hR.le
  have hlap_bd : ∫ x, Δ (radialCutoff R) x * ‖v x‖ ^ 2 ≤
      CΔ * annulusAvgConst ^ (-(1 / 3 : ℝ)) * (termI1 v R + termI2 v R) := by
    have hΔ_int := integrable_laplacian_radialCutoff_norm_sq hv hR
    have hv2_A : IntegrableOn (fun x ↦ CΔ * (R ^ 2)⁻¹ * ‖v x‖ ^ 2) (annulusAR R) volume :=
      (((hv.locallyIntegrable_norm_pow (by norm_num) (by norm_num)).integrableOn_isCompact
        (isCompact_closedBall (0 : Vec3) R)).mono_set
        ((annulusAR_subset_ball R).trans Metric.ball_subset_closedBall)).const_mul _
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      have h0 : Δ (radialCutoff R) x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦
          hx (tsupport_laplacian_radialCutoff_subset_annulusAR hR hm)
      simp [h0]]
    calc ∫ x in annulusAR R, Δ (radialCutoff R) x * ‖v x‖ ^ 2
        ≤ ∫ x in annulusAR R, CΔ * (R ^ 2)⁻¹ * ‖v x‖ ^ 2 := by
          refine integral_mono hΔ_int.integrableOn hv2_A fun x ↦ ?_
          have h1 : Δ (radialCutoff R) x ≤ CΔ * (R ^ 2)⁻¹ :=
            (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hCΔ hR x)
          exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = CΔ * ((R ^ 2)⁻¹ * ∫ x in annulusAR R, ‖v x‖ ^ 2) := by
          rw [integral_const_mul]; ring
      _ ≤ CΔ * (annulusAvgConst ^ (-(1 / 3 : ℝ)) * (termI1 v R + termI2 v R)) :=
          mul_le_mul_of_nonneg_left (rpow_neg_two_mul_annulusAR_sq_le hv hR1) hCΔ_pos.le
      _ = CΔ * annulusAvgConst ^ (-(1 / 3 : ℝ)) * (termI1 v R + termI2 v R) := by ring
  have hconv_bd : ∫ x, fderiv ℝ (radialCutoff R) x (v x) * ‖v x‖ ^ 2 ≤ Cζ * termI1 v R := by
    have hf_int := integrable_fderiv_radialCutoff_norm_sq hv hR
    have hv3_A : IntegrableOn (fun x ↦ Cζ * R⁻¹ * ‖v x‖ ^ 3) (annulusAR R) volume :=
      (((hv.locallyIntegrable_norm_pow (by norm_num) (by norm_num)).integrableOn_isCompact
        (isCompact_closedBall (0 : Vec3) R)).mono_set
        ((annulusAR_subset_ball R).trans Metric.ball_subset_closedBall)).const_mul _
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      have hf0 : fderiv ℝ (radialCutoff R) x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦
          hx (tsupport_fderiv_radialCutoff_subset_annulusAR hR hm)
      simp [hf0]]
    calc ∫ x in annulusAR R, fderiv ℝ (radialCutoff R) x (v x) * ‖v x‖ ^ 2
        ≤ ∫ x in annulusAR R, Cζ * R⁻¹ * ‖v x‖ ^ 3 := by
          refine integral_mono hf_int.integrableOn hv3_A fun x ↦ ?_
          have h1 : fderiv ℝ (radialCutoff R) x (v x) ≤ Cζ * R⁻¹ * ‖v x‖ :=
            (le_abs_self _).trans (by
              simpa [Real.norm_eq_abs] using ((fderiv ℝ (radialCutoff R) x).le_opNorm (v x)).trans
                (mul_le_mul_of_nonneg_right (hCζ hR x) (norm_nonneg _)))
          calc fderiv ℝ (radialCutoff R) x (v x) * ‖v x‖ ^ 2
              ≤ (Cζ * R⁻¹ * ‖v x‖) * ‖v x‖ ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
            _ = Cζ * R⁻¹ * ‖v x‖ ^ 3 := by ring
      _ = Cζ * termI1 v R := by rw [integral_const_mul, termI1_apply]; ring
  have hsqrt_bd := rpow_neg_one_mul_sqrt_annulusAR_sq_le hv hR1
  have hcoeff1_nn : 0 ≤ 9 * Real.sqrt (∫ x, ‖Dv x‖ ^ 2) * Real.sqrt CB * Cζ := by positivity
  calc ∫ x in Metric.ball (0 : Vec3) (R / 2), ‖Dv x‖ ^ 2
      ≤ ∫ x, radialCutoff R x * hsInner (Dv x) (Dv x) := hlhs_lower
    _ ≤ (1 / 2 : ℝ) * (∫ x, Δ (radialCutoff R) x * ‖v x‖ ^ 2) +
          (1 / 2 : ℝ) * (∫ x, fderiv ℝ (radialCutoff R) x (v x) * ‖v x‖ ^ 2) +
          9 * Real.sqrt (∫ x, ‖Dv x‖ ^ 2) * Real.sqrt CB * Cζ *
            (R⁻¹ * Real.sqrt (∫ x in annulusAR R, ‖v x‖ ^ 2)) +
          ((1 / 3 : ℝ) * CB * Cζ ^ 3 + (2 / 3)) * termI1 v R := hlimit_ineq
    _ ≤ (1 / 2 : ℝ) * (CΔ * annulusAvgConst ^ (-(1 / 3 : ℝ)) * (termI1 v R + termI2 v R)) +
          (1 / 2 : ℝ) * (Cζ * termI1 v R) +
          9 * Real.sqrt (∫ x, ‖Dv x‖ ^ 2) * Real.sqrt CB * Cζ *
            (annulusAvgConst ^ (-(1 / 6 : ℝ)) * termI2 v R) +
          ((1 / 3 : ℝ) * CB * Cζ ^ 3 + (2 / 3)) * termI1 v R := by
        gcongr
    _ ≤ (1 / 2 : ℝ) * CΔ * annulusAvgConst ^ (-(1 / 3 : ℝ)) * (termI1 v R + termI2 v R) +
          (1 / 2 : ℝ) * Cζ * (termI1 v R + termI2 v R) +
          9 * Real.sqrt (∫ x, ‖Dv x‖ ^ 2) * Real.sqrt CB * Cζ *
            annulusAvgConst ^ (-(1 / 6 : ℝ)) * (termI1 v R + termI2 v R) +
          ((1 / 3 : ℝ) * CB * Cζ ^ 3 + (2 / 3)) * (termI1 v R + termI2 v R) := by
        have hI1_le : termI1 v R ≤ termI1 v R + termI2 v R := le_add_of_nonneg_right hI2_nn
        have hI2_le : termI2 v R ≤ termI1 v R + termI2 v R := le_add_of_nonneg_left hI1_nn
        have h1 : 0 ≤ (1 / 2 : ℝ) * Cζ := by positivity
        have h2 : 0 ≤ 9 * Real.sqrt (∫ x, ‖Dv x‖ ^ 2) * Real.sqrt CB * Cζ *
            annulusAvgConst ^ (-(1 / 6 : ℝ)) := by
          have := annulusAvgConst_pos; positivity
        have h3 : 0 ≤ (1 / 3 : ℝ) * CB * Cζ ^ 3 + (2 / 3 : ℝ) := by positivity
        nlinarith
    _ = C * (termI1 v R + termI2 v R) := by dsimp only [C]; ring

/-- Specialization of the local Caccioppoli estimate to classical stationary Navier–Stokes
solutions $(v, P)$ in $\dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$. -/
theorem exists_caccioppoli_annulusAR_bound_classical {v : Vec3 → Vec3} {P : Vec3 → ℝ}
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v)
    (hcl : IncompressibleNavierStokes.IsClassicalStationaryNavierStokes3D v P) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ}, 1 ≤ R →
      ∫ x in Metric.ball (0 : Vec3) (R / 2), ‖fderiv ℝ v x‖ ^ 2 ≤
        C * (termI1 v R + termI2 v R) := by
  have hcontOn := (IncompressibleNavierStokes.isClassicalStationaryNavierStokes3D_iff.mp hcl).1
  have hcd2 : ContDiff ℝ 2 v := contDiffOn_univ.mp hcontOn
  have hDv : TauCeti.HasWeakFDerivOn volume ⊤ v (fderiv ℝ v) :=
    TauCeti.hasWeakFDerivOn_of_differentiableOn
      ((hcd2.continuous_fderiv (by norm_num)).locallyIntegrable.locallyIntegrableOn
        (⊤ : Opens Vec3))
      fun x _ ↦ hcd2.differentiable (by norm_num) x
  exact exists_caccioppoli_annulusAR_bound hv hDv hcl.isWeakStationaryNavierStokes3D

end Papers.arxiv_2609_06013

end
