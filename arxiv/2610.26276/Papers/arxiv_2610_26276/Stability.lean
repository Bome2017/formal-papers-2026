module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommi Heikkilä, Tapio Helin, Sean Holman,
   Shubham R. Jathar, Jesse Railo, "Singular Stability Estimates for Passive Gamma Emission
   Tomography of Spent Nuclear Fuel", arXiv:2610.26276, https://arxiv.org/abs/2610.26276.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_26276.Uniqueness

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Set.Card

/-!
# Admissible Tangencies, Stability Seminorm, and Uniform Singular Stability Estimates

Formalizes Section 4 of `arXiv:2610.26276` under standard Lean axioms:
- Admissible tangencies (`\label{def:admissible}`, `\eqref{eq:clear_tangency}`:
  `RodGeometry.IsAdmissibleTangency`, `RodGeometry.admissibleTangencySet`).
- Stability assumptions `(A1)`–`(A5)` (`\label{ass:stability}`: row separation
  `RodGeometry.HasRowSeparation`, selected tangencies `RodGeometry.StabilitySelection`, angular
  measurement windows `RodGeometry.StabilitySelection.HasMeasurementWindows`, and bundled
  `StabilityAssumptions`).
- Proposition `\label{prop:existence_admissible_family}` (`exists_isAdmissibleTangency`,
  `tangentialTrace_and_nonCancelCoeff_of_isAdmissibleTangency`,
  `fMin_le_nonCancelCoeff_of_isAdmissibleTangency`).
- Stability seminorm on full and window-restricted data spaces (`\label{def:stab_seminorm}`,
  `\eqref{eq:data_stability_seminorm}`: `dataSeminorm`, `dataSeminormVal`, `measSeminorm`,
  `measSeminormVal`) and explicit $2K$-functional reconstruction formulas
  (`\label{remark:reconstruction-procedure}`: `reconstruct_of_isAdmissibleTangency`).
- Theorem `\label{tm:stability}` with explicit geometry/box constants $\mathscr{C}_a, \mathscr{C}_f$
  (`\eqref{eq:C_a_constant}`, `\eqref{eq:C_f_constant}`: `mathscrCa`, `mathscrCf`,
  `norm_atten_and_source_sub_le_dataSeminorm`, `norm_atten_and_source_sub_le_measSeminorm`,
  `eLpNorm_atten_and_source_sub_le_dataSeminorm`, and selection-independent existential statement
  `exists_stability_constants_independent_of_selection`), plus a 2-row, 4-rod non-vacuity witness.

## Main declarations

- `Papers.arxiv_2610_26276.RodGeometry.IsAdmissibleTangency`
- `Papers.arxiv_2610_26276.RodGeometry.HasRowSeparation`
- `Papers.arxiv_2610_26276.RodGeometry.StabilitySelection`
- `Papers.arxiv_2610_26276.StabilityAssumptions`
- `Papers.arxiv_2610_26276.RodGeometry.exists_isAdmissibleTangency`
- `Papers.arxiv_2610_26276.RodGeometry.StabilitySelection.dataSeminormVal`
- `Papers.arxiv_2610_26276.RodGeometry.StabilitySelection.measSeminormVal`
- `Papers.arxiv_2610_26276.RodGeometry.mathscrCa`
- `Papers.arxiv_2610_26276.RodGeometry.mathscrCf`
- `Papers.arxiv_2610_26276.RodGeometry.norm_atten_and_source_sub_le_dataSeminorm`
- `Papers.arxiv_2610_26276.RodGeometry.exists_stability_constants_independent_of_selection`
- `Papers.arxiv_2610_26276.sampleTwoRow_stability_witness`

## Source correspondence

- `Article.tex:1434-1440` (`\label{def:admissible}`, `\eqref{eq:clear_tangency}`):
  `IsAdmissibleTangency`, `admissibleTangencySet`, `crossedRods_empty_of_isAdmissibleTangency`.
- `Article.tex:1441-1460` (`\label{ass:stability}`, `\eqref{eq:row_separation}`,
  `\eqref{eq:measurement_windows}`): `HasRowSeparation`, `StabilitySelection`,
  `StabilitySelection.HasMeasurementWindows`, `StabilityAssumptions`.
- `Article.tex:1472-1548`:
  `exists_isAdmissibleTangency`, `admissibleTangencySet_nonempty`,
  `tangentialTrace_and_nonCancelCoeff_of_isAdmissibleTangency`,
  `fMin_le_nonCancelCoeff_of_isAdmissibleTangency`.
- `Article.tex:1580-1621` (`\eqref{eq:delta_star}`, `\eqref{eq:L_global_bounds}`,
  `\eqref{eq:data_stability_seminorm}`): `deltaStar_pos`, `Lmin_le_and_le_Lmax`,
  `dataSingularSubmodule`, `dataSeminorm`, `dataSeminormVal`, `measSingularSubmodule`,
  `measSeminorm`, `measSeminormVal`, `reconstruct_of_isAdmissibleTangency`.
- `Article.tex:1624-1734` (`\label{tm:stability}`, `\eqref{eq:a_stability}`,
  `\eqref{eq:A_delta}`, `\eqref{eq:beam_uniform_bound}`, `\eqref{eq:BD}`,
  `\eqref{eq:C_a_constant}`, `\eqref{eq:C_f_constant}`): `attenJumpBound`, `attenUpperBound`,
  `beamTransform_mem_Icc`, `abs_beamTransform_sub_le`, `phiDLowerBound`, `mathscrCa`, `mathscrCf`,
  `norm_atten_and_source_sub_le_dataSeminorm`, `norm_atten_and_source_sub_le_measSeminorm`,
  `eLpNorm_atten_and_source_sub_le_dataSeminorm`,
  `exists_stability_constants_independent_of_selection`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_26276

open Filter InnerProductSpace MeasureTheory Real Set Topology

local instance instFactTwoPiPosStab : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

section AdmissibleTangenciesAndRows

namespace RodGeometry
variable (G : RodGeometry)

/-- Admissible tangency condition (`\label{def:admissible}`, `\eqref{eq:clear_tangency}`):
$(\psi, \omega_0) \in \mathcal{S}_m$ and the backward ray $\mathcal{R}(y_\tau, \omega_0)$ is
disjoint from every closed rod $\overline{B_q}$ with $q \ne m$. -/
def IsAdmissibleTangency (m : Fin G.K) (ψ ω₀ : ℝ) : Prop :=
  ((ψ : AddCircle (2 * Real.pi)), (ω₀ : AddCircle (2 * Real.pi))) ∈ G.simpleTangencySet m ∧
    ∀ q : Fin G.K, q ≠ m →
      Disjoint (backwardRay (G.tangencyPoint m ψ ω₀) ω₀) (G.rodClosedBall q)

@[simp, grind =]
theorem isAdmissibleTangency_iff (m : Fin G.K) (ψ ω₀ : ℝ) :
    G.IsAdmissibleTangency m ψ ω₀ ↔
      ((ψ : AddCircle (2 * Real.pi)), (ω₀ : AddCircle (2 * Real.pi))) ∈ G.simpleTangencySet m ∧
        ∀ q : Fin G.K, q ≠ m →
          Disjoint (backwardRay (G.tangencyPoint m ψ ω₀) ω₀) (G.rodClosedBall q) := by rfl

/-- Torus set of admissible tangencies of rod $B_m$. -/
noncomputable def admissibleTangencySet (m : Fin G.K) :
    Set (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) :=
  {τ ∈ G.simpleTangencySet m | ∀ q : Fin G.K, q ≠ m →
    Disjoint {z | ∃ s : ℝ, 0 ≤ s ∧ z = G.circleTangencyPoint m τ.1 τ.2 - s • circleDir τ.2}
      (G.rodClosedBall q)}

@[simp, grind =]
theorem coe_mem_admissibleTangencySet_iff (m : Fin G.K) (ψ ω₀ : ℝ) :
    ((ψ : AddCircle (2 * Real.pi)), (ω₀ : AddCircle (2 * Real.pi))) ∈ G.admissibleTangencySet m ↔
      G.IsAdmissibleTangency m ψ ω₀ := by
  simp only [admissibleTangencySet, Set.mem_sep_iff, G.circleTangencyPoint_coe, circleDir_coe,
    ← backwardRay_def, isAdmissibleTangency_iff]

/-- At an admissible tangency $\tau = (\psi, \omega_0) \in \mathcal{S}_m$, the crossed-rod set
$\mathcal{C}(y_\tau, \omega_0)$ is empty (`Article.tex:1543`). -/
theorem crossedRods_empty_of_isAdmissibleTangency {m : Fin G.K} {ψ ω₀ : ℝ}
    (hτ : G.IsAdmissibleTangency m ψ ω₀) :
    G.crossedRods (G.tangencyPoint m ψ ω₀) ω₀ = ∅ ∧
      G.crossedRodsFinset (G.tangencyPoint m ψ ω₀) ω₀ = ∅ := by
  have hempty : G.crossedRods (G.tangencyPoint m ψ ω₀) ω₀ = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro q hq
    obtain ⟨hdist, hρ, hσ⟩ := (G.mem_crossedRods_iff _ _ q).mp hq
    by_cases hqm : q = m
    · subst hqm
      have hn : ‖G.centers q - G.tangencyPoint q ψ ω₀‖ = G.r := by
        rw [norm_sub_rev, G.norm_tangencyPoint_sub_center]
        exact ((G.coe_mem_tangencySet_iff q ψ ω₀).mp
          (G.simpleTangencySet_subset_tangencySet q hτ.1)).1
      exact hdist.ne hn.symm
    · obtain ⟨z, hzR, hzB⟩ := (G.backwardRay_inter_rodBall_nonempty_iff q hdist).mpr ⟨hρ, hσ⟩
      exact Set.disjoint_left.mp (hτ.2 q hqm) hzR (G.rodBall_subset_rodClosedBall q hzB)
  refine ⟨hempty, ?_⟩
  rw [Finset.eq_empty_iff_forall_notMem]
  intro q hq
  rw [G.mem_crossedRodsFinset_iff, hempty] at hq
  exact hq

/-- Row-separation condition `(A3)` (`\label{ass:stab:rows}`, `\eqref{eq:row_separation}`):
there exists a unit vector $n \in \mathbb{S}^1$ such that for every $p, q \in \{1, \dots, K\}$,
either $(c_q - c_p) \cdot n = 0$ or $|(c_q - c_p) \cdot n| > 2r$. -/
def HasRowSeparation : Prop :=
  ∃ n : EuclideanSpace ℝ (Fin 2), ‖n‖ = 1 ∧
    ∀ p q : Fin G.K,
      ⟪G.centers q - G.centers p, n⟫_ℝ = 0 ∨ 2 * G.r < |⟪G.centers q - G.centers p, n⟫_ℝ|

/-- Unfolding of `RodGeometry.HasRowSeparation`. -/
@[simp, grind =]
theorem hasRowSeparation_iff :
    G.HasRowSeparation ↔
      ∃ n : EuclideanSpace ℝ (Fin 2), ‖n‖ = 1 ∧
        ∀ p q : Fin G.K,
          ⟪G.centers q - G.centers p, n⟫_ℝ = 0 ∨
            2 * G.r < |⟪G.centers q - G.centers p, n⟫_ℝ| := by rfl

/-- Proposition `\label{prop:existence_admissible_family}` (existence part,
`Article.tex:1472-1542`): under the row-separation condition `HasRowSeparation`, every rod $B_m$
admits an admissible tangency. -/
theorem exists_isAdmissibleTangency (hrows : G.HasRowSeparation) (m : Fin G.K) :
    ∃ ψ ω₀ : ℝ, G.IsAdmissibleTangency m ψ ω₀ := by
  classical
  obtain ⟨n, hn_norm, hsep⟩ := hrows
  obtain ⟨β, hβ⟩ := exists_dirVec_eq_of_norm_eq_one hn_norm
  let θ₀ := β - Real.pi / 2
  have hn_eq : perpVec θ₀ = n := by
    have h1 := dirVec_add_pi_div_two θ₀
    dsimp [θ₀] at h1
    rw [sub_add_cancel] at h1
    exact h1.symm.trans hβ
  let e := dirVec θ₀
  have huniv_ne : (Finset.univ : Finset (Fin G.K × Fin G.K)).Nonempty :=
    let ⟨q₀⟩ := G.nonempty_fin_K
    ⟨(q₀, q₀), Finset.mem_univ _⟩
  let fsep : Fin G.K × Fin G.K → ℝ := fun pq ↦
    if ⟪G.centers pq.2 - G.centers pq.1, n⟫_ℝ = 0 then 2 * G.r + 1
    else |⟪G.centers pq.2 - G.centers pq.1, n⟫_ℝ|
  let d : ℝ := Finset.univ.inf' huniv_ne fsep
  have hd_gt : 2 * G.r < d := by
    rw [Finset.lt_inf'_iff]
    intro pq _
    dsimp [fsep]
    split_ifs with h0
    · linarith [G.r_pos]
    · exact (hsep pq.1 pq.2).resolve_left h0
  have hd_le : ∀ p q : Fin G.K, ⟪G.centers q - G.centers p, n⟫_ℝ ≠ 0 →
      d ≤ |⟪G.centers q - G.centers p, n⟫_ℝ| := by
    intro p q hne
    have h1 : d ≤ fsep (p, q) := Finset.inf'_le fsep (Finset.mem_univ (p, q))
    have h2 : fsep (p, q) = |⟪G.centers q - G.centers p, n⟫_ℝ| :=
      ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hne
    rwa [h2] at h1
  let we : ℝ := Finset.univ.sup' huniv_ne
    (fun pq : Fin G.K × Fin G.K ↦ |⟪G.centers pq.2 - G.centers pq.1, e⟫_ℝ|)
  have hwe_le : ∀ p q : Fin G.K, |⟪G.centers q - G.centers p, e⟫_ℝ| ≤ we := fun p q ↦
    Finset.le_sup' (fun pq : Fin G.K × Fin G.K ↦ |⟪G.centers pq.2 - G.centers pq.1, e⟫_ℝ|)
      (Finset.mem_univ (p, q))
  have hc1 : Continuous (fun α : ℝ ↦ d * Real.cos α - we * Real.sin α) :=
    (continuous_const.mul Real.continuous_cos).sub (continuous_const.mul Real.continuous_sin)
  have hc2 : Continuous (fun α : ℝ ↦ we * Real.sin α) :=
    continuous_const.mul Real.continuous_sin
  have hev1 : ∀ᶠ α in 𝓝 (0 : ℝ), 2 * G.r < d * Real.cos α - we * Real.sin α :=
    hc1.continuousAt.eventually (isOpen_Ioi.mem_nhds (by simpa using hd_gt))
  have hev2 : ∀ᶠ α in 𝓝 (0 : ℝ), we * Real.sin α < 2 * G.r :=
    hc2.continuousAt.eventually (isOpen_Iio.mem_nhds (by simpa using mul_pos two_pos G.r_pos))
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (hev1.and hev2)
  let α : ℝ := min (δ / 2) (Real.pi / 4)
  have hα_pos : 0 < α := lt_min (half_pos hδ_pos) (by positivity)
  have hα_lt_pi2 : α < Real.pi / 2 :=
    lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
  have hα_ball : α ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hα_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  obtain ⟨hd_cos, hwe_sin⟩ := hball hα_ball
  have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα_lt_pi2⟩
  let ϕ := θ₀ + α - Real.pi / 2
  let ψ := G.tangentPsiReal m ϕ
  let ω₀ := ϕ + Real.pi / 2
  have hω₀_eq : ω₀ = θ₀ + α := sub_add_cancel _ _
  have htan_m : ((ψ : AddCircle (2 * Real.pi)), (ω₀ : AddCircle (2 * Real.pi))) ∈
      G.tangencySet m := (G.coe_tangentParamReal_mem_and_singSide m ϕ).1
  have hy_eq : G.tangencyPoint m ψ ω₀ = G.tangentPt m ϕ := (G.tangencyPoint_tangentPsiReal m ϕ).1
  have hdir_ϕ : dirVec ϕ = Real.sin α • e - Real.cos α • n := by
    have hp : dirVec ϕ = -perpVec (θ₀ + α) := by
      rw [← hω₀_eq, perpVec_add_pi_div_two, neg_neg]
    rw [hp, ← hn_eq]
    ext i; fin_cases i <;>
      simp [e, perpVec_ofLp_zero, perpVec_ofLp_one, dirVec_ofLp_zero, dirVec_ofLp_one,
        Real.sin_add, Real.cos_add] <;> ring
  have hperp_ϕ : perpVec ϕ = Real.cos α • e + Real.sin α • n := by
    rw [← dirVec_add_pi_div_two ϕ, show ϕ + Real.pi / 2 = θ₀ + α from hω₀_eq, ← hn_eq]
    ext i; fin_cases i <;>
      simp [e, perpVec_ofLp_zero, perpVec_ofLp_one, dirVec_ofLp_zero, dirVec_ofLp_one,
        Real.sin_add, Real.cos_add] <;> ring
  have horth_decomp : ∀ v : EuclideanSpace ℝ (Fin 2),
      v = ⟪v, e⟫_ℝ • e + ⟪v, n⟫_ℝ • n := fun v ↦ by
    rw [← hn_eq, real_inner_comm e v, real_inner_comm (perpVec θ₀) v]
    exact eq_inner_dirVec_smul_add_inner_perpVec_smul θ₀ v
  have hq_prop : ∀ q : Fin G.K, q ≠ m →
      |G.nProjReal q ψ ω₀| ≠ G.r ∧
        Disjoint (backwardRay (G.tangencyPoint m ψ ω₀) ω₀) (G.rodClosedBall q) := by
    intro q hqm
    let v := G.centers q - G.centers m
    let ξ := ⟪v, e⟫_ℝ
    let η := ⟪v, n⟫_ℝ
    have hξ_le : |ξ| ≤ we := hwe_le m q
    have hρ_eq : G.rhoProj q (G.tangentPt m ϕ) ω₀ =
        G.r - ξ * Real.sin α + η * Real.cos α := by
      rw [(G.rhoProj_and_sigmaProj_tangentPt m q ϕ).1, hdir_ϕ, inner_sub_left, inner_smul_left,
        inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]
      dsimp [ξ, η, v]
      rw [real_inner_comm _ e, real_inner_comm _ n]
      ring
    have hσ_eq : G.sigmaProj q (G.tangentPt m ϕ) ω₀ =
        -(ξ * Real.cos α + η * Real.sin α) := by
      rw [(G.rhoProj_and_sigmaProj_tangentPt m q ϕ).2, hperp_ϕ, inner_add_left, inner_smul_left,
        inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]
      dsimp [ξ, η, v]
      rw [real_inner_comm _ e, real_inner_comm _ n]
      ring
    have hn_q : G.nProjReal q ψ ω₀ = G.rhoProj q (G.tangentPt m ϕ) ω₀ := by
      rw [← hy_eq, G.rhoProj_tangencyPoint_eq_nProjReal]
    have hmiss_of_gt (hgt : G.r < |G.rhoProj q (G.tangentPt m ϕ) ω₀|) :
        |G.nProjReal q ψ ω₀| ≠ G.r ∧
          Disjoint (backwardRay (G.tangencyPoint m ψ ω₀) ω₀) (G.rodClosedBall q) := by
      refine ⟨by rw [hn_q]; exact hgt.ne', Set.disjoint_left.mpr fun z hzR hzB ↦ ?_⟩
      rw [hy_eq, mem_backwardRay_iff] at hzR
      obtain ⟨s, _, rfl⟩ := hzR
      rw [G.mem_rodClosedBall_iff] at hzB
      have hsq := G.norm_sq_sub_smul_sub_center q (G.tangentPt m ϕ) ω₀ s
      have hle : ‖G.tangentPt m ϕ - s • dirVec ω₀ - G.centers q‖ ^ 2 ≤ G.r ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) G.r_pos.le).mpr hzB
      have hρ_sq : G.r ^ 2 < G.rhoProj q (G.tangentPt m ϕ) ω₀ ^ 2 := by
        rw [← sq_abs (G.rhoProj q (G.tangentPt m ϕ) ω₀)]
        exact (sq_lt_sq₀ G.r_pos.le (abs_nonneg _)).mpr hgt
      nlinarith [sq_nonneg (s - G.sigmaProj q (G.tangentPt m ϕ) ω₀)]
    by_cases hη0 : η = 0
    · have hv_ne : v ≠ 0 := sub_ne_zero.mpr fun h ↦ hqm (by
        have hdist := G.centers_pairwise_disjoint q m hqm
        rw [h, sub_self, norm_zero] at hdist; linarith [G.r_pos])
      have hξ_ne : ξ ≠ 0 := fun hξ0 ↦ hv_ne (by
        have hd0 := horth_decomp v
        dsimp [ξ, η] at hξ0 hη0
        rw [hξ0, hη0, zero_smul, zero_smul, add_zero] at hd0
        exact hd0)
      rcases lt_or_gt_of_ne hξ_ne with hξ_neg | hξ_pos
      · apply hmiss_of_gt
        rw [hρ_eq, hη0, zero_mul, add_zero]
        have hneg : ξ * Real.sin α < 0 := mul_neg_of_neg_of_pos hξ_neg hsin_pos
        rw [abs_of_pos (by linarith [G.r_pos])]
        linarith
      · have hξsin_pos : 0 < ξ * Real.sin α := mul_pos hξ_pos hsin_pos
        have hξsin_lt : ξ * Real.sin α < 2 * G.r :=
          lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_abs_self ξ |>.trans hξ_le) hsin_pos.le)
            hwe_sin
        have hρ_lt : |G.rhoProj q (G.tangentPt m ϕ) ω₀| < G.r := by
          rw [hρ_eq, hη0, zero_mul, add_zero, abs_lt]
          exact ⟨by linarith, by linarith⟩
        refine ⟨by rw [hn_q]; exact hρ_lt.ne, Set.disjoint_left.mpr fun z hzR hzB ↦ ?_⟩
        rw [hy_eq, mem_backwardRay_iff] at hzR
        obtain ⟨s, hs_nn, rfl⟩ := hzR
        rw [G.mem_rodClosedBall_iff] at hzB
        have hle : ‖G.tangentPt m ϕ - s • dirVec ω₀ - G.centers q‖ ^ 2 ≤ G.r ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) G.r_pos.le).mpr hzB
        have hdist_y : G.r < ‖G.centers q - G.tangentPt m ϕ‖ :=
          G.r_lt_norm_center_sub_of_mem_sphere hqm (G.tangentPt_mem_sphere m ϕ)
        have hdist_sq : G.r ^ 2 < ‖G.centers q - G.tangentPt m ϕ‖ ^ 2 :=
          (sq_lt_sq₀ G.r_pos.le (norm_nonneg _)).mpr hdist_y
        rw [← G.sq_sigmaProj_add_sq_rhoProj q (G.tangentPt m ϕ) ω₀] at hdist_sq
        have hσ_neg : G.sigmaProj q (G.tangentPt m ϕ) ω₀ < 0 := by
          rw [hσ_eq, hη0, zero_mul, add_zero]
          linarith [mul_pos hξ_pos hcos_pos]
        have hsq := G.norm_sq_sub_smul_sub_center q (G.tangentPt m ϕ) ω₀ s
        nlinarith
    · apply hmiss_of_gt
      have hd_le_η : d ≤ |η| := hd_le m q hη0
      have h1 : d * Real.cos α ≤ |η * Real.cos α| := by
        rw [abs_mul, abs_of_pos hcos_pos]
        exact mul_le_mul_of_nonneg_right hd_le_η hcos_pos.le
      have h2 : |G.r - ξ * Real.sin α| ≤ G.r + we * Real.sin α := by
        calc |G.r - ξ * Real.sin α|
            = |G.r + -(ξ * Real.sin α)| := by rw [sub_eq_add_neg]
          _ ≤ |G.r| + |-(ξ * Real.sin α)| := abs_add_le G.r (-(ξ * Real.sin α))
          _ = G.r + |ξ| * Real.sin α := by
              rw [abs_of_pos G.r_pos, abs_neg, abs_mul, abs_of_pos hsin_pos]
          _ ≤ G.r + we * Real.sin α :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_right hξ_le hsin_pos.le)
      have htri : |η * Real.cos α| ≤ |G.r - ξ * Real.sin α| +
          |G.r - ξ * Real.sin α + η * Real.cos α| := by
        have h := abs_add_le (-(G.r - ξ * Real.sin α))
          (G.r - ξ * Real.sin α + η * Real.cos α)
        rw [abs_neg, neg_add_cancel_left] at h
        exact h
      rw [hρ_eq]
      linarith
  refine ⟨ψ, ω₀, (G.coe_mem_simpleTangencySet_iff_not_tangent m ψ ω₀).mpr
    ⟨htan_m, fun q hqm ↦ (hq_prop q hqm).1⟩, fun q hqm ↦ (hq_prop q hqm).2⟩

/-- Torus nonemptiness `(G.admissibleTangencySet m).Nonempty` under `HasRowSeparation`. -/
theorem admissibleTangencySet_nonempty (hrows : G.HasRowSeparation) (m : Fin G.K) :
    (G.admissibleTangencySet m).Nonempty := by
  obtain ⟨ψ, ω₀, h⟩ := G.exists_isAdmissibleTangency hrows m
  exact ⟨((ψ : AddCircle (2 * Real.pi)), (ω₀ : AddCircle (2 * Real.pi))),
    (G.coe_mem_admissibleTangencySet_iff m ψ ω₀).mpr h⟩

/-- Proposition `\label{prop:existence_admissible_family}` (evaluation part,
`Article.tex:1475-1479`, `1543-1548`): at any admissible tangency $\tau = (\psi, \omega_0)$ of
rod $B_m$, the tangential trace vanishes and $F_m^{(a,f)}(\tau) = f_m$ for every $(a, f) \in X$. -/
theorem tangentialTrace_and_nonCancelCoeff_of_isAdmissibleTangency (X : ParameterBox G)
    {aVec fVec : Fin G.K → ℝ} (hp : (aVec, fVec) ∈ X.coeffSet) {m : Fin G.K} {ψ ω₀ : ℝ}
    (hτ : G.IsAdmissibleTangency m ψ ω₀) :
    G.tangentialTrace X.a₀ aVec fVec m ψ ω₀ = 0 ∧
      G.nonCancelCoeff X.a₀ aVec fVec m ψ ω₀ = fVec m := by
  have htan := G.simpleTangencySet_subset_tangencySet m hτ.1
  have hempty := (G.crossedRods_empty_of_isAdmissibleTangency hτ).1
  exact G.nonCancelCoeff_eq_of_no_emitting_crossed X hp htan fun q hq ↦ by
    rw [hempty] at hq; exact hq.elim

/-- Uniform non-cancellation lower bound $F_m^{(a,f)}(\tau) \ge f_{\min} > 0$ at any admissible
tangency under `(A2)` ($f_{\min} > 0$). -/
theorem fMin_le_nonCancelCoeff_of_isAdmissibleTangency (X : ParameterBox G) (hfMin : 0 < X.fMin)
    {aVec fVec : Fin G.K → ℝ} (hp : (aVec, fVec) ∈ X.coeffSet) {m : Fin G.K} {ψ ω₀ : ℝ}
    (hτ : G.IsAdmissibleTangency m ψ ω₀) :
    0 < X.fMin ∧ X.fMin ≤ G.nonCancelCoeff X.a₀ aVec fVec m ψ ω₀ := by
  rw [(G.tangentialTrace_and_nonCancelCoeff_of_isAdmissibleTangency X hp hτ).2]
  exact ⟨hfMin, ((X.mem_coeffSet_iff (aVec, fVec)).mp hp m).2.1⟩

end RodGeometry
end AdmissibleTangenciesAndRows

section StabilitySeminormAndReconstruction

namespace RodGeometry
variable (G : RodGeometry)

/-- Nonemptiness of `Finset.univ : Finset (Fin G.K)`. -/
theorem univ_fin_K_nonempty : (Finset.univ : Finset (Fin G.K)).Nonempty :=
  @Finset.univ_nonempty (Fin G.K) _ G.nonempty_fin_K

/-- Selected family of $K$ admissible tangencies $\tau_m = (\psi_m, \omega_m) \in \mathcal{S}_m$
(`(A4)`). -/
structure StabilitySelection where
  /-- Selected boundary entry angle $\psi_m \in \mathbb{R}$ for rod $B_m$. -/
  ψ : Fin G.K → ℝ
  /-- Selected ray direction angle $\omega_m \in \mathbb{R}$ for rod $B_m$. -/
  ω : Fin G.K → ℝ
  /-- Every $(\psi_m, \omega_m)$ is an admissible tangency of rod $B_m$. -/
  admissible : ∀ m : Fin G.K, G.IsAdmissibleTangency m (ψ m) (ω m)

/-- Existence of a `StabilitySelection` under `HasRowSeparation`. -/
theorem nonempty_stabilitySelection (hrows : G.HasRowSeparation) :
    Nonempty G.StabilitySelection := by
  have hex := G.exists_isAdmissibleTangency hrows
  exact ⟨⟨fun m ↦ Classical.choose (hex m),
    fun m ↦ Classical.choose (Classical.choose_spec (hex m)),
    fun m ↦ Classical.choose_spec (Classical.choose_spec (hex m))⟩⟩

namespace StabilitySelection
variable {G}
variable (sel : G.StabilitySelection)

/-- Every selected tangency lies in `G.simpleTangencySet m`. -/
theorem mem_simpleTangencySet (m : Fin G.K) :
    ((sel.ψ m : AddCircle (2 * Real.pi)), (sel.ω m : AddCircle (2 * Real.pi))) ∈
      G.simpleTangencySet m :=
  (sel.admissible m).1

/-- Every selected tangency lies in `G.tangencySet m`. -/
theorem mem_tangencySet (m : Fin G.K) :
    ((sel.ψ m : AddCircle (2 * Real.pi)), (sel.ω m : AddCircle (2 * Real.pi))) ∈
      G.tangencySet m :=
  G.simpleTangencySet_subset_tangencySet m (sel.mem_simpleTangencySet m)

/-- Minimum angular window $\delta_\star := \min_{1 \le m \le K} \delta_{\tau_m}$
(`\eqref{eq:delta_star}`). -/
noncomputable def deltaStar : ℝ :=
  Finset.univ.inf' G.univ_fin_K_nonempty fun m ↦ G.angularWindow m (sel.ψ m) (sel.ω m)

/-- Strict positivity $\min_{1 \le m \le K} \delta_{\tau_m} > 0$ (`\eqref{eq:delta_star}`). -/
theorem deltaStar_pos : 0 < sel.deltaStar := by
  rw [deltaStar, Finset.lt_inf'_iff]
  intro m _
  exact G.angularWindow_pos m (sel.ψ m) (sel.ω m)

/-- Global tangency-length bounds $0 < L_{\min} \le L_{\tau_m} \le L_{\max}$
(`\eqref{eq:L_global_bounds}`). -/
theorem Lmin_le_and_le_Lmax (m : Fin G.K) :
    0 < G.Lmin ∧ G.Lmin ≤ G.tProjReal m (sel.ψ m) (sel.ω m) ∧
      G.tProjReal m (sel.ψ m) (sel.ω m) ≤ G.Lmax :=
  ⟨G.Lmin_pos, G.Lmin_le_tProjReal m (sel.mem_tangencySet m),
    G.tProjReal_le_Lmax m (sel.mem_tangencySet m)⟩

/-- Measurement-window assumption `(A5)` (`\label{ass:stab:data}`,
`\eqref{eq:measurement_windows}`): $\mathcal{M} \subseteq (\mathbb{R}/2\pi\mathbb{Z})^2$ contains
$\{\psi_m\} \times (\omega_m - \delta_{\tau_m}, \omega_m + \delta_{\tau_m})$ modulo $2\pi$ for
every $m \in \{1, \dots, K\}$. -/
def HasMeasurementWindows (M : Set (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi))) : Prop :=
  ∀ (m : Fin G.K) (ω : ℝ),
    ω ∈ Set.Ioo (sel.ω m - G.angularWindow m (sel.ψ m) (sel.ω m))
      (sel.ω m + G.angularWindow m (sel.ψ m) (sel.ω m)) →
    ((sel.ψ m : AddCircle (2 * Real.pi)), (ω : AddCircle (2 * Real.pi))) ∈ M

/-- Unfolding of `StabilitySelection.HasMeasurementWindows`. -/
@[simp, grind =]
theorem hasMeasurementWindows_iff
    (M : Set (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi))) :
    sel.HasMeasurementWindows M ↔
      ∀ (m : Fin G.K) (ω : ℝ),
        ω ∈ Set.Ioo (sel.ω m - G.angularWindow m (sel.ψ m) (sel.ω m))
          (sel.ω m + G.angularWindow m (sel.ψ m) (sel.ω m)) →
        ((sel.ψ m : AddCircle (2 * Real.pi)), (ω : AddCircle (2 * Real.pi))) ∈ M := by rfl

/-- Canonical minimal measurement set $\bigcup_{m=1}^K \{\psi_m\} \times
(\omega_m - \delta_{\tau_m}, \omega_m + \delta_{\tau_m})$ modulo $2\pi$, using at most $K$
boundary positions (`Article.tex:1461`). -/
noncomputable def canonicalMeasurementSet :
    Set (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) :=
  ⋃ m : Fin G.K, {τ | τ.1 = (sel.ψ m : AddCircle (2 * Real.pi)) ∧
    ∃ ω ∈ Set.Ioo (sel.ω m - G.angularWindow m (sel.ψ m) (sel.ω m))
      (sel.ω m + G.angularWindow m (sel.ψ m) (sel.ω m)),
      τ.2 = (ω : AddCircle (2 * Real.pi))}

/-- `canonicalMeasurementSet` satisfies `(A5)` and uses at most $K$ boundary detector positions. -/
theorem canonicalMeasurementSet_hasWindows_and_ncard_le :
    sel.HasMeasurementWindows sel.canonicalMeasurementSet ∧
      (Prod.fst '' sel.canonicalMeasurementSet).ncard ≤ G.K := by
  refine ⟨fun m ω hω ↦ Set.mem_iUnion.mpr ⟨m, rfl, ω, hω, rfl⟩, ?_⟩
  have hsub : Prod.fst '' sel.canonicalMeasurementSet ⊆
      Set.range (fun m : Fin G.K ↦ (sel.ψ m : AddCircle (2 * Real.pi))) := by
    rintro x ⟨τ, hτ, rfl⟩
    obtain ⟨m, hm, _⟩ := Set.mem_iUnion.mp hτ
    exact ⟨m, hm.symm⟩
  calc (Prod.fst '' sel.canonicalMeasurementSet).ncard
      ≤ (Set.range (fun m : Fin G.K ↦ (sel.ψ m : AddCircle (2 * Real.pi)))).ncard :=
        Set.ncard_le_ncard hsub (Set.finite_range _)
    _ = ((fun m : Fin G.K ↦ (sel.ψ m : AddCircle (2 * Real.pi))) '' Set.univ).ncard := by
        rw [Set.image_univ]
    _ ≤ (Set.univ : Set (Fin G.K)).ncard := Set.ncard_image_le Set.finite_univ
    _ = G.K := by rw [Set.ncard_univ, Nat.card_fin]

/-- Membership of a 2-angle data function $H : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ in the
product singular space: $H(\psi_m, \cdot) \in \mathcal{V}_{\tau_m}$
for every $m \in \{1, \dots, K\}$. -/
def InDataSingularSpace (H : ℝ → ℝ → ℝ) : Prop :=
  ∀ m : Fin G.K, G.InSingularSpace m (sel.ψ m) (sel.ω m) (H (sel.ψ m))

/-- Unfolding of `StabilitySelection.InDataSingularSpace`. -/
@[simp, grind =]
theorem inDataSingularSpace_iff (H : ℝ → ℝ → ℝ) :
    sel.InDataSingularSpace H ↔
      ∀ m : Fin G.K, G.InSingularSpace m (sel.ψ m) (sel.ω m) (H (sel.ψ m)) := by rfl

/-- Vector subspace of 2-angle functions whose angular slices belong to $\mathcal{V}_{\tau_m}$. -/
noncomputable def dataSingularSubmodule : Submodule ℝ (ℝ → ℝ → ℝ) where
  carrier := {H | sel.InDataSingularSpace H}
  add_mem' h₁ h₂ m := (G.inSingularSpace_add (h₁ m) (h₂ m)).1
  zero_mem' m := G.inSingularSpace_zero m (sel.ψ m) (sel.ω m)
  smul_mem' c _ hH m := (G.inSingularSpace_smul c (hH m)).1

/-- Stability seminorm $\|H\|_\star := \max_{1 \le m \le K} \|H(\psi_m, \cdot)\|_{\tau_m}$
(`\label{def:stab_seminorm}`, `\eqref{eq:data_stability_seminorm}`). -/
noncomputable def dataSeminorm (H : ℝ → ℝ → ℝ) : ℝ :=
  Finset.univ.sup' G.univ_fin_K_nonempty fun m ↦ G.localSeminorm m (sel.ψ m) (sel.ω m) (H (sel.ψ m))

@[simp, grind =]
theorem dataSeminorm_apply (H : ℝ → ℝ → ℝ) :
    sel.dataSeminorm H = Finset.univ.sup' G.univ_fin_K_nonempty
      (fun m ↦ G.localSeminorm m (sel.ψ m) (sel.ω m) (H (sel.ψ m))) := by rfl

/-- Nonnegativity $0 \le \|H\|_\star$. -/
theorem dataSeminorm_nonneg (H : ℝ → ℝ → ℝ) : 0 ≤ sel.dataSeminorm H := by
  obtain ⟨m₀⟩ := G.nonempty_fin_K
  exact (G.localSeminorm_nonneg m₀ (sel.ψ m₀) (sel.ω m₀) (H (sel.ψ m₀))).trans
    (Finset.le_sup' (fun m ↦ G.localSeminorm m (sel.ψ m) (sel.ω m) (H (sel.ψ m)))
      (Finset.mem_univ m₀))

/-- Componentwise bound $\|H(\psi_m, \cdot)\|_{\tau_m} \le \|H\|_\star$. -/
theorem localSeminorm_le_dataSeminorm (H : ℝ → ℝ → ℝ) (m : Fin G.K) :
    G.localSeminorm m (sel.ψ m) (sel.ω m) (H (sel.ψ m)) ≤ sel.dataSeminorm H :=
  Finset.le_sup' (fun q ↦ G.localSeminorm q (sel.ψ q) (sel.ω q) (H (sel.ψ q)))
    (Finset.mem_univ m)

/-- Bundled `Seminorm ℝ sel.dataSingularSubmodule` realizing $\|\cdot\|_\star$
(`\label{def:stab_seminorm}`, `Article.tex:1599-1600`). -/
noncomputable def dataSeminormVal : Seminorm ℝ sel.dataSingularSubmodule :=
  Seminorm.of (fun H ↦ sel.dataSeminorm H.1)
    (fun H₁ H₂ ↦ by
      rw [dataSeminorm_apply, Finset.sup'_le_iff]
      intro m _
      exact (G.localSeminorm_add_le (H₁.2 m) (H₂.2 m)).trans
        (add_le_add (sel.localSeminorm_le_dataSeminorm H₁.1 m)
          (sel.localSeminorm_le_dataSeminorm H₂.1 m)))
    (fun c H ↦ by
      rw [Real.norm_eq_abs, dataSeminorm_apply]
      by_cases hc : c = 0
      · subst hc
        simp only [abs_zero, zero_mul]
        refine le_antisymm ?_ (sel.dataSeminorm_nonneg _)
        rw [Finset.sup'_le_iff]
        intro m _
        change G.localSeminorm m (sel.ψ m) (sel.ω m) ((0 : ℝ) • H.1 (sel.ψ m)) ≤ 0
        rw [G.localSeminorm_smul 0 (H.2 m), abs_zero, zero_mul]
      · have hpos : 0 < |c| := abs_pos.mpr hc
        apply le_antisymm
        · rw [Finset.sup'_le_iff]
          intro m _
          change G.localSeminorm m (sel.ψ m) (sel.ω m) (c • H.1 (sel.ψ m)) ≤ _
          rw [G.localSeminorm_smul c (H.2 m)]
          exact mul_le_mul_of_nonneg_left (sel.localSeminorm_le_dataSeminorm H.1 m) hpos.le
        · obtain ⟨m, _, hm⟩ := Finset.exists_mem_eq_sup' G.univ_fin_K_nonempty
            (fun q ↦ G.localSeminorm q (sel.ψ q) (sel.ω q) (H.1 (sel.ψ q)))
          rw [← dataSeminorm_apply] at hm
          rw [hm, ← G.localSeminorm_smul c (H.2 m)]
          exact sel.localSeminorm_le_dataSeminorm (c • H.1) m)

@[simp, grind =]
theorem dataSeminormVal_apply (H : sel.dataSingularSubmodule) :
    sel.dataSeminormVal H = sel.dataSeminorm H.1 := by rfl

/-- For any two pairs in $X$, the data difference $R_{a^{(1)}} f^{(1)} - R_{a^{(2)}} f^{(2)}$
belongs to `dataSingularSubmodule` (`Article.tex:1600-1601`). -/
theorem rayTransform_sub_mem_dataSingularSubmodule (X : ParameterBox G)
    {a₁ f₁ a₂ f₂ : Fin G.K → ℝ} (hp₁ : (a₁, f₁) ∈ X.coeffSet) (hp₂ : (a₂, f₂) ∈ X.coeffSet) :
    G.rayTransform X.a₀ a₁ f₁ - G.rayTransform X.a₀ a₂ f₂ ∈ sel.dataSingularSubmodule :=
  fun m ↦ G.inSingularSpace_sub (G.prop_HR X hp₁ (sel.mem_simpleTangencySet m)).1
    (G.prop_HR X hp₂ (sel.mem_simpleTangencySet m)).1

/-- Angular slice extracted purely from a function $D : \mathcal{M} \to \mathbb{R}$ defined on the
measurement set $\mathcal{M}$ under `(A5)`. -/
noncomputable def measSlice {M : Set (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi))}
    (hM : sel.HasMeasurementWindows M) (D : M → ℝ) (m : Fin G.K) (ω : ℝ) : ℝ := by
  classical
  let I := Set.Ioo (sel.ω m - G.angularWindow m (sel.ψ m) (sel.ω m))
    (sel.ω m + G.angularWindow m (sel.ψ m) (sel.ω m))
  exact if hω : ω ∈ I then
    D ⟨((sel.ψ m : AddCircle (2 * Real.pi)), (ω : AddCircle (2 * Real.pi))), hM m ω hω⟩
  else 0

/-- Vector subspace of functions $D : \mathcal{M} \to \mathbb{R}$ whose extracted slices belong to
$\mathcal{V}_{\tau_m}$ for every $m$. -/
noncomputable def measSingularSubmodule
    {M : Set (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi))}
    (hM : sel.HasMeasurementWindows M) : Submodule ℝ (M → ℝ) where
  carrier := {D | ∀ m : Fin G.K, G.InSingularSpace m (sel.ψ m) (sel.ω m) (sel.measSlice hM D m)}
  add_mem' {D₁ D₂} h₁ h₂ m := by
    refine (G.inSingularSpace_congr ?_).mpr (G.inSingularSpace_add (h₁ m) (h₂ m)).1
    intro ω hω
    obtain ⟨_, hlt⟩ := (G.mem_puncturedWindow_iff m (sel.ψ m) (sel.ω m) ω).mp hω
    have hIoo : ω ∈ Set.Ioo (sel.ω m - G.angularWindow m (sel.ψ m) (sel.ω m))
        (sel.ω m + G.angularWindow m (sel.ψ m) (sel.ω m)) :=
      ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
    simp [measSlice, hIoo]
  zero_mem' m := by
    refine (G.inSingularSpace_congr ?_).mpr (G.inSingularSpace_zero m (sel.ψ m) (sel.ω m))
    intro ω _
    simp [measSlice]
  smul_mem' c D hD m := by
    refine (G.inSingularSpace_congr ?_).mpr (G.inSingularSpace_smul c (hD m)).1
    intro ω hω
    obtain ⟨_, hlt⟩ := (G.mem_puncturedWindow_iff m (sel.ψ m) (sel.ω m) ω).mp hω
    have hIoo : ω ∈ Set.Ioo (sel.ω m - G.angularWindow m (sel.ψ m) (sel.ω m))
        (sel.ω m + G.angularWindow m (sel.ψ m) (sel.ω m)) :=
      ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
    simp [measSlice, hIoo]

/-- Stability seminorm $\|D\|_\star$ on functions $D : \mathcal{M} \to \mathbb{R}$ defined purely
on the partial measurement set $\mathcal{M}$. -/
noncomputable def measSeminorm {M : Set (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi))}
    (hM : sel.HasMeasurementWindows M) (D : M → ℝ) : ℝ :=
  Finset.univ.sup' G.univ_fin_K_nonempty fun m ↦
    G.localSeminorm m (sel.ψ m) (sel.ω m) (sel.measSlice hM D m)

/-- Bundled `Seminorm ℝ (sel.measSingularSubmodule hM)` on partial-data functions
$D : \mathcal{M} \to \mathbb{R}$. -/
noncomputable def measSeminormVal {M : Set (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi))}
    (hM : sel.HasMeasurementWindows M) : Seminorm ℝ (sel.measSingularSubmodule hM) := by
  have hadd_slice : ∀ (D₁ D₂ : M → ℝ) (m : Fin G.K),
      Set.EqOn (sel.measSlice hM (D₁ + D₂) m)
        (sel.measSlice hM D₁ m + sel.measSlice hM D₂ m)
        (Set.Ioo (sel.ω m - G.angularWindow m (sel.ψ m) (sel.ω m))
          (sel.ω m + G.angularWindow m (sel.ψ m) (sel.ω m)) \ {sel.ω m}) := by
    intro D₁ D₂ m ω hω
    simp [measSlice, hω.1]
  have hsmul_slice : ∀ (c : ℝ) (D : M → ℝ) (m : Fin G.K),
      Set.EqOn (sel.measSlice hM (c • D) m)
        (c • sel.measSlice hM D m)
        (Set.Ioo (sel.ω m - G.angularWindow m (sel.ψ m) (sel.ω m))
          (sel.ω m + G.angularWindow m (sel.ψ m) (sel.ω m)) \ {sel.ω m}) := by
    intro c D m ω hω
    simp [measSlice, hω.1]
  refine Seminorm.of (fun D ↦ sel.measSeminorm hM D.1)
    (fun D₁ D₂ ↦ by
      rw [measSeminorm, Finset.sup'_le_iff]
      intro m _
      have hw := G.angularWindow_pos m (sel.ψ m) (sel.ω m)
      have heq : G.localSeminorm m (sel.ψ m) (sel.ω m) (sel.measSlice hM (D₁.1 + D₂.1) m) =
          G.localSeminorm m (sel.ψ m) (sel.ω m)
            (sel.measSlice hM D₁.1 m + sel.measSlice hM D₂.1 m) := by
        simp only [G.localSeminorm_apply,
          G.phiD_congr_window hw (hadd_slice D₁.1 D₂.1 m),
          G.phiN_congr_window hw (hadd_slice D₁.1 D₂.1 m)]
      rw [Submodule.coe_add, heq]
      exact (G.localSeminorm_add_le (D₁.2 m) (D₂.2 m)).trans
        (add_le_add
          (Finset.le_sup' (fun q ↦ G.localSeminorm q (sel.ψ q) (sel.ω q) (sel.measSlice hM D₁.1 q))
            (Finset.mem_univ m))
          (Finset.le_sup' (fun q ↦ G.localSeminorm q (sel.ψ q) (sel.ω q) (sel.measSlice hM D₂.1 q))
            (Finset.mem_univ m))))
    (fun c D ↦ by
      rw [Real.norm_eq_abs]
      have hloc : ∀ m : Fin G.K,
          G.localSeminorm m (sel.ψ m) (sel.ω m) (sel.measSlice hM (c • D.1) m) =
            |c| * G.localSeminorm m (sel.ψ m) (sel.ω m) (sel.measSlice hM D.1 m) := fun m ↦ by
        have hw := G.angularWindow_pos m (sel.ψ m) (sel.ω m)
        rw [G.localSeminorm_apply,
          G.phiD_congr_window hw (hsmul_slice c D.1 m),
          G.phiN_congr_window hw (hsmul_slice c D.1 m),
          ← G.localSeminorm_apply, G.localSeminorm_smul c (D.2 m)]
      by_cases hc : c = 0
      · subst hc; simp only [abs_zero, zero_mul]
        rw [measSeminorm]
        refine le_antisymm (Finset.sup'_le _ _ fun m _ ↦ ?_) ?_
        · rw [Submodule.coe_smul, hloc m, abs_zero, zero_mul]
        · obtain ⟨m₀⟩ := G.nonempty_fin_K
          exact (G.localSeminorm_nonneg m₀ _ _ _).trans
            (Finset.le_sup'
              (fun q ↦ G.localSeminorm q (sel.ψ q) (sel.ω q) (sel.measSlice hM ((0 : ℝ) • D).1 q))
              (Finset.mem_univ m₀))
      · apply le_antisymm
        · rw [measSeminorm, Finset.sup'_le_iff]
          intro m _
          rw [Submodule.coe_smul, hloc m]
          exact mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun q ↦ G.localSeminorm q (sel.ψ q) (sel.ω q) (sel.measSlice hM D.1 q))
              (Finset.mem_univ m)) (abs_nonneg c)
        · obtain ⟨m, _, hm⟩ := Finset.exists_mem_eq_sup' G.univ_fin_K_nonempty
            (fun q ↦ G.localSeminorm q (sel.ψ q) (sel.ω q) (sel.measSlice hM D.1 q))
          change |c| * Finset.univ.sup' _ _ ≤ _
          rw [hm, ← hloc m, ← Submodule.coe_smul, measSeminorm]
          exact Finset.le_sup'
            (fun q ↦ G.localSeminorm q (sel.ψ q) (sel.ω q) (sel.measSlice hM (c • D).1 q))
            (Finset.mem_univ m))

/-- Agreement of `measSeminorm` on restricted torus measurements with `dataSeminorm` on
`rayTransform` differences. -/
theorem measSeminorm_circleRayTransform_sub_eq
    {M : Set (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi))}
    (hM : sel.HasMeasurementWindows M) (X : ParameterBox G)
    {a₁ f₁ a₂ f₂ : Fin G.K → ℝ} (hp₁ : (a₁, f₁) ∈ X.coeffSet) (hp₂ : (a₂, f₂) ∈ X.coeffSet) :
    let Ddiff : M → ℝ := fun τ ↦
      G.circleRayTransform X.a₀ a₁ f₁ τ.1 - G.circleRayTransform X.a₀ a₂ f₂ τ.1
    Ddiff ∈ sel.measSingularSubmodule hM ∧
      sel.measSeminorm hM Ddiff =
        sel.dataSeminorm (G.rayTransform X.a₀ a₁ f₁ - G.rayTransform X.a₀ a₂ f₂) := by
  intro Ddiff
  have heq_punc : ∀ m : Fin G.K,
      Set.EqOn (sel.measSlice hM Ddiff m)
        (G.rayTransform X.a₀ a₁ f₁ (sel.ψ m) - G.rayTransform X.a₀ a₂ f₂ (sel.ψ m))
        (G.puncturedWindow m (sel.ψ m) (sel.ω m)) := by
    intro m ω hω
    obtain ⟨_, hlt⟩ := (G.mem_puncturedWindow_iff m (sel.ψ m) (sel.ω m) ω).mp hω
    have hIoo : ω ∈ Set.Ioo (sel.ω m - G.angularWindow m (sel.ψ m) (sel.ω m))
        (sel.ω m + G.angularWindow m (sel.ψ m) (sel.ω m)) :=
      ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
    simp only [measSlice, hIoo, ↓reduceDIte, Ddiff, Pi.sub_apply, G.circleRayTransform_coe]
  have heq_win : ∀ m : Fin G.K,
      Set.EqOn (sel.measSlice hM Ddiff m)
        (G.rayTransform X.a₀ a₁ f₁ (sel.ψ m) - G.rayTransform X.a₀ a₂ f₂ (sel.ψ m))
        (Set.Ioo (sel.ω m - G.angularWindow m (sel.ψ m) (sel.ω m))
          (sel.ω m + G.angularWindow m (sel.ψ m) (sel.ω m)) \ {sel.ω m}) := by
    intro m ω hω
    have hp : ω ∈ G.puncturedWindow m (sel.ψ m) (sel.ω m) := by
      rw [G.mem_puncturedWindow_iff]
      refine ⟨abs_pos.mpr (sub_ne_zero.mpr hω.2), abs_lt.mpr ⟨by linarith [hω.1.1],
        by linarith [hω.1.2]⟩⟩
    exact heq_punc m hp
  refine ⟨fun m ↦ (G.inSingularSpace_congr (heq_punc m)).mpr
    (sel.rayTransform_sub_mem_dataSingularSubmodule X hp₁ hp₂ m), ?_⟩
  rw [measSeminorm, dataSeminorm_apply]
  refine Finset.sup'_congr G.univ_fin_K_nonempty rfl fun m _ ↦ ?_
  have hw := G.angularWindow_pos m (sel.ψ m) (sel.ω m)
  change G.localSeminorm m (sel.ψ m) (sel.ω m) (sel.measSlice hM Ddiff m) =
    G.localSeminorm m (sel.ψ m) (sel.ω m)
      (G.rayTransform X.a₀ a₁ f₁ (sel.ψ m) - G.rayTransform X.a₀ a₂ f₂ (sel.ψ m))
  rw [G.localSeminorm_apply, G.phiD_congr_window hw (heq_win m),
    G.phiN_congr_window hw (heq_win m), ← G.localSeminorm_apply]

end StabilitySelection

/-- Remark `\label{remark:reconstruction-procedure}` (`Article.tex:1602-1621`): at any admissible
tangency $\tau = (\psi, \omega_0)$ of rod $B_m$ under $f_{\min} > 0$, $\Phi_D[H_m] > 0$ and the
explicit $2K$-functional formulas recover both $a_m$ and $f_m$. -/
theorem reconstruct_of_isAdmissibleTangency (X : ParameterBox G) (hfMin : 0 < X.fMin)
    {aVec fVec : Fin G.K → ℝ} (hp : (aVec, fVec) ∈ X.coeffSet) {m : Fin G.K} {ψ ω₀ : ℝ}
    (hτ : G.IsAdmissibleTangency m ψ ω₀) :
    let H := G.rayTransform X.a₀ aVec fVec ψ
    0 < G.phiD m ψ ω₀ H ∧
      aVec m = X.a₀ + G.phiN m ψ ω₀ H /
        (Real.sqrt (2 * G.r * G.tProjReal m ψ ω₀) * G.phiD m ψ ω₀ H) ∧
      fVec m = (Real.exp (beamTransform (G.attenuationFn X.a₀ aVec)
        (G.tangencyPoint m ψ ω₀) (dirVec ω₀)) /
          Real.sqrt (2 * G.r * G.tProjReal m ψ ω₀)) * G.phiD m ψ ω₀ H := by
  dsimp only
  have ht_pos := ((G.coe_mem_tangencySet_iff m ψ ω₀).mp
    (G.simpleTangencySet_subset_tangencySet m hτ.1)).2
  obtain ⟨hut, hF⟩ := G.tangentialTrace_and_nonCancelCoeff_of_isAdmissibleTangency X hp hτ
  have hF_ge := (G.fMin_le_nonCancelCoeff_of_isAdmissibleTangency X hfMin hp hτ).2
  have hF_pos : 0 < G.nonCancelCoeff X.a₀ aVec fVec m ψ ω₀ := lt_of_lt_of_le hfMin hF_ge
  have hD_eq := (G.prop_HR X hp hτ.1).2.1
  have hD_pos : 0 < G.phiD m ψ ω₀ (G.rayTransform X.a₀ aVec fVec ψ) := by
    rw [hD_eq]
    exact mul_pos (mul_pos (Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos G.r_pos) ht_pos)) hF_pos)
      (Real.exp_pos _)
  have ha := (G.eq_a₀_add_phiN_div_of_phiD_ne_zero X hp hτ.1 hD_pos.ne').2
  have hf := G.eq_source_of_simpleTangency X hp hτ.1
  rw [hut, mul_zero, add_zero] at hf
  exact ⟨hD_pos, ha, hf⟩

end RodGeometry

/-- Bundled Assumptions `(A1)`–`(A5)` (`\label{ass:stability}`, `Article.tex:1441-1460`) for fixed
geometry $\mathcal{G}$, parameter box $X$, selected tangencies `sel`, and measurement set
$\mathcal{M} \subseteq (\mathbb{R}/2\pi\mathbb{Z})^2$. -/
structure StabilityAssumptions (G : RodGeometry) (X : ParameterBox G)
    (sel : G.StabilitySelection)
    (M : Set (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi))) : Prop where
  /-- `(A2)` Emitting rods: $f_{\min} > 0$. -/
  fMin_pos : 0 < X.fMin
  /-- `(A3)` Row separation (`\eqref{eq:row_separation}`). -/
  row_separation : G.HasRowSeparation
  /-- `(A5)` Measurement windows (`\eqref{eq:measurement_windows}`). -/
  measurement_windows : sel.HasMeasurementWindows M

end StabilitySeminormAndReconstruction

section MainStabilityTheorem

/-- Maximum attenuation jump $A_\Delta := \max\{|a_{\min} - a_0|, |a_{\max} - a_0|\}$
(`\eqref{eq:A_delta}`). -/
def ParameterBox.attenJumpBound {G : RodGeometry} (X : ParameterBox G) : ℝ :=
  max |X.aMin - X.a₀| |X.aMax - X.a₀|

/-- Unfolding of `ParameterBox.attenJumpBound`. -/
@[simp, grind =]
theorem ParameterBox.attenJumpBound_apply {G : RodGeometry} (X : ParameterBox G) :
    X.attenJumpBound = max |X.aMin - X.a₀| |X.aMax - X.a₀| := by rfl

/-- Global attenuation upper bound $A := \max\{a_0, a_{\max}\}$ (`\eqref{eq:A_delta}`). -/
def ParameterBox.attenUpperBound {G : RodGeometry} (X : ParameterBox G) : ℝ :=
  max X.a₀ X.aMax

/-- Unfolding of `ParameterBox.attenUpperBound`. -/
@[simp, grind =]
theorem ParameterBox.attenUpperBound_apply {G : RodGeometry} (X : ParameterBox G) :
    X.attenUpperBound = max X.a₀ X.aMax := by rfl

/-- Nonnegativity of `attenJumpBound` and positivity of `attenUpperBound`. -/
theorem ParameterBox.attenBounds_nonneg_pos {G : RodGeometry} (X : ParameterBox G) :
    0 ≤ X.attenJumpBound ∧ 0 < X.attenUpperBound :=
  ⟨le_trans (abs_nonneg _) (le_max_left _ _), lt_of_lt_of_le X.a₀_pos (le_max_left _ _)⟩

/-- Bound $|a_m - a_0| \le A_\Delta$ for every $(a, f) \in X$ (`Article.tex:1662`). -/
theorem ParameterBox.abs_aVec_sub_a₀_le {G : RodGeometry} (X : ParameterBox G)
    {aVec fVec : Fin G.K → ℝ} (hp : (aVec, fVec) ∈ X.coeffSet) (m : Fin G.K) :
    |aVec m - X.a₀| ≤ X.attenJumpBound := by
  have hm := ((X.mem_coeffSet_iff (aVec, fVec)).mp hp m).1
  rw [attenJumpBound, abs_le]
  refine ⟨?_, ?_⟩
  · have h := neg_abs_le (X.aMin - X.a₀)
    have hle := le_max_left |X.aMin - X.a₀| |X.aMax - X.a₀|
    linarith [hm.1]
  · have h := le_abs_self (X.aMax - X.a₀)
    have hle := le_max_right |X.aMin - X.a₀| |X.aMax - X.a₀|
    linarith [hm.2]

namespace RodGeometry
variable (G : RodGeometry)

/-- Pointwise bounds $0 \le a(x) \le A$ for $(a, f) \in X$. -/
theorem attenuationFn_nonneg_and_le_attenUpperBound (X : ParameterBox G) {aVec fVec : Fin G.K → ℝ}
    (hp : (aVec, fVec) ∈ X.coeffSet) (z : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ G.attenuationFn X.a₀ aVec z ∧ G.attenuationFn X.a₀ aVec z ≤ X.attenUpperBound := by
  by_cases hm : z ∈ G.moderatorRegion
  · rw [G.attenuationFn_of_mem_moderatorRegion X.a₀ aVec hm]
    exact ⟨X.a₀_pos.le, le_max_left X.a₀ X.aMax⟩
  · by_cases hex : ∃ j : Fin G.K, z ∈ G.rodBall j
    · obtain ⟨j, hj⟩ := hex
      rw [G.attenuationFn_of_mem_rodBall X.a₀ aVec hj]
      exact ⟨(X.aVec_pos hp j).le,
        (((X.mem_coeffSet_iff (aVec, fVec)).mp hp j).1.2).trans (le_max_right X.a₀ X.aMax)⟩
    · push Not at hex
      rw [attenuationFn_apply, Set.indicator_of_notMem hm, zero_add, ← G.sourceFn_apply,
        G.sourceFn_of_notMem_rodBall aVec hex]
      exact ⟨le_rfl, (X.attenBounds_nonneg_pos).2.le⟩

/-- Uniform beam-transform bound $0 \le Da(y, \theta) \le 2 r_{\mathrm{out}} A$
(`\eqref{eq:beam_uniform_bound}`) for any $y \in \overline{\Omega}$ and $\|\theta\| = 1$. -/
theorem beamTransform_mem_Icc (X : ParameterBox G) {aVec fVec : Fin G.K → ℝ}
    (hp : (aVec, fVec) ∈ X.coeffSet) {y θ : EuclideanSpace ℝ (Fin 2)}
    (hy : ‖y‖ ≤ G.rOut) (hθ : ‖θ‖ = 1) :
    0 ≤ beamTransform (G.attenuationFn X.a₀ aVec) y θ ∧
      beamTransform (G.attenuationFn X.a₀ aVec) y θ ≤ 2 * G.rOut * X.attenUpperBound := by
  refine ⟨beamTransform_nonneg fun ρ _ ↦
    (G.attenuationFn_nonneg_and_le_attenUpperBound X hp _).1, ?_⟩
  rw [beamTransform_apply]
  have hint_a := (G.integrable_attenuationFn_line X.a₀ aVec y hθ).integrableOn
    (s := Set.Ioi (0 : ℝ))
  let g : ℝ → ℝ := (Set.Ioc (0 : ℝ) (2 * G.rOut)).indicator fun _ ↦ X.attenUpperBound
  have hint_g : IntegrableOn g (Set.Ioi (0 : ℝ)) volume := by
    have hi : Integrable g volume :=
      (integrable_indicator_iff measurableSet_Ioc).mpr
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    exact hi.integrableOn
  have hle : ∀ ρ ∈ Set.Ioi (0 : ℝ), G.attenuationFn X.a₀ aVec (y + ρ • θ) ≤ g ρ := by
    intro ρ hρ
    rw [Set.mem_Ioi] at hρ
    dsimp only [g]
    by_cases hle2 : ρ ≤ 2 * G.rOut
    · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hρ, hle2⟩)]
      exact (G.attenuationFn_nonneg_and_le_attenUpperBound X hp _).2
    · push Not at hle2
      have hnot : y + ρ • θ ∉ G.omegaBall := fun hmem ↦ by
        rw [G.mem_omegaBall_iff] at hmem
        have htri : ‖ρ • θ‖ ≤ ‖y + ρ • θ‖ + ‖y‖ := by
          simpa [add_sub_cancel_left] using norm_sub_le (y + ρ • θ) y
        rw [norm_smul, hθ, mul_one, Real.norm_of_nonneg hρ.le] at htri
        linarith
      rw [G.attenuationFn_of_notMem_omegaBall X.a₀ aVec hnot,
        Set.indicator_of_notMem (fun h ↦ hle2.not_ge (Set.mem_Ioc.mp h).2)]
  have hmono := setIntegral_mono_on hint_a hint_g measurableSet_Ioi hle
  have hint_val : ∫ ρ in Set.Ioi (0 : ℝ), g ρ = 2 * G.rOut * X.attenUpperBound := by
    dsimp [g]
    rw [setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self, setIntegral_const, smul_eq_mul,
      Measure.real_def, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal (mul_pos two_pos G.rOut_pos).le]
  rwa [hint_val] at hmono

/-- Uniform Lipschitz bound $|Da^{(1)}(y, \theta) - Da^{(2)}(y, \theta)| \le
2 r_{\mathrm{out}} \|a^{(1)} - a^{(2)}\|_{\ell^\infty}$ (`Article.tex:1710-1722`) for any
$y \in \overline{\Omega}$ and $\|\theta\| = 1$. -/
theorem abs_beamTransform_sub_le (a₀ : ℝ) (a₁ a₂ : Fin G.K → ℝ)
    {y θ : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ ≤ G.rOut) (hθ : ‖θ‖ = 1) :
    |beamTransform (G.attenuationFn a₀ a₁) y θ - beamTransform (G.attenuationFn a₀ a₂) y θ| ≤
      2 * G.rOut * ‖a₁ - a₂‖ := by
  have hi₁ := (G.integrable_attenuationFn_line a₀ a₁ y hθ).integrableOn (s := Set.Ioi (0 : ℝ))
  have hi₂ := (G.integrable_attenuationFn_line a₀ a₂ y hθ).integrableOn (s := Set.Ioi (0 : ℝ))
  rw [← beamTransform_sub hi₁ hi₂, G.attenuationFn_sub_eq, beamTransform_apply]
  have hnorm_int : |∫ ρ in Set.Ioi (0 : ℝ), G.sourceFn (a₁ - a₂) (y + ρ • θ)| ≤
      ∫ ρ in Set.Ioi (0 : ℝ), ‖G.sourceFn (a₁ - a₂) (y + ρ • θ)‖ := by
    simpa [Real.norm_eq_abs] using
      norm_integral_le_integral_norm fun ρ : ℝ ↦ G.sourceFn (a₁ - a₂) (y + ρ • θ)
  have hint_src := (G.integrable_sourceFn_line (a₁ - a₂) y hθ).norm.integrableOn
    (s := Set.Ioi (0 : ℝ))
  let g : ℝ → ℝ := (Set.Ioc (0 : ℝ) (2 * G.rOut)).indicator fun _ ↦ ‖a₁ - a₂‖
  have hint_g : IntegrableOn g (Set.Ioi (0 : ℝ)) volume :=
    ((integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))).integrableOn
  have hle : ∀ ρ ∈ Set.Ioi (0 : ℝ), ‖G.sourceFn (a₁ - a₂) (y + ρ • θ)‖ ≤ g ρ := by
    intro ρ hρ
    rw [Set.mem_Ioi] at hρ
    dsimp only [g]
    by_cases hle2 : ρ ≤ 2 * G.rOut
    · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hρ, hle2⟩)]
      exact G.norm_sourceFn_le (a₁ - a₂) _
    · push Not at hle2
      have hnot : y + ρ • θ ∉ G.omegaBall := fun hmem ↦ by
        rw [G.mem_omegaBall_iff] at hmem
        have htri : ‖ρ • θ‖ ≤ ‖y + ρ • θ‖ + ‖y‖ := by
          simpa [add_sub_cancel_left] using norm_sub_le (y + ρ • θ) y
        rw [norm_smul, hθ, mul_one, Real.norm_of_nonneg hρ.le] at htri
        linarith
      rw [G.sourceFn_of_notMem_omegaBall (a₁ - a₂) hnot, norm_zero,
        Set.indicator_of_notMem (fun h ↦ hle2.not_ge (Set.mem_Ioc.mp h).2)]
  have hmono := setIntegral_mono_on hint_src hint_g measurableSet_Ioi hle
  have hint_val : ∫ ρ in Set.Ioi (0 : ℝ), g ρ = 2 * G.rOut * ‖a₁ - a₂‖ := by
    dsimp [g]
    rw [setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self, setIntegral_const, smul_eq_mul,
      Measure.real_def, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal (mul_pos two_pos G.rOut_pos).le]
  exact hnorm_int.trans (hint_val ▸ hmono)

/-- Lower bound $\mathcal{B}_D := \sqrt{2 r L_{\min}}\,f_{\min}\,e^{-2 r_{\mathrm{out}} A}$ on
$\Phi_D[H^{(i)}]$ (`\eqref{eq:BD}`). -/
noncomputable def phiDLowerBound (X : ParameterBox G) : ℝ :=
  Real.sqrt (2 * G.r * G.Lmin) * X.fMin * Real.exp (-2 * G.rOut * X.attenUpperBound)

/-- Unfolding of `RodGeometry.phiDLowerBound`. -/
@[simp, grind =]
theorem phiDLowerBound_apply (X : ParameterBox G) :
    G.phiDLowerBound X =
      Real.sqrt (2 * G.r * G.Lmin) * X.fMin * Real.exp (-2 * G.rOut * X.attenUpperBound) := by rfl

/-- Explicit attenuation stability constant
$\mathscr{C}_a := \frac{e^{2 r_{\mathrm{out}} A}}{2 r L_{\min} f_{\min}}
\max\{1, A_\Delta \sqrt{2 r L_{\max}}\}$ (`\eqref{eq:C_a_constant}`). -/
noncomputable def mathscrCa (X : ParameterBox G) : ℝ :=
  (Real.exp (2 * G.rOut * X.attenUpperBound) / (2 * G.r * G.Lmin * X.fMin)) *
    max 1 (X.attenJumpBound * Real.sqrt (2 * G.r * G.Lmax))

/-- Unfolding of `RodGeometry.mathscrCa`. -/
@[simp, grind =]
theorem mathscrCa_apply (X : ParameterBox G) :
    G.mathscrCa X =
      (Real.exp (2 * G.rOut * X.attenUpperBound) / (2 * G.r * G.Lmin * X.fMin)) *
        max 1 (X.attenJumpBound * Real.sqrt (2 * G.r * G.Lmax)) := by rfl

/-- Explicit source stability constant
$\mathscr{C}_f := \frac{e^{2 r_{\mathrm{out}} A}}{\sqrt{2 r L_{\min}}} +
2 r_{\mathrm{out}} f_{\max} \mathscr{C}_a$ (`\eqref{eq:C_f_constant}`). -/
noncomputable def mathscrCf (X : ParameterBox G) : ℝ :=
  Real.exp (2 * G.rOut * X.attenUpperBound) / Real.sqrt (2 * G.r * G.Lmin) +
    2 * G.rOut * X.fMax * G.mathscrCa X

/-- Unfolding of `RodGeometry.mathscrCf`. -/
@[simp, grind =]
theorem mathscrCf_apply (X : ParameterBox G) :
    G.mathscrCf X =
      Real.exp (2 * G.rOut * X.attenUpperBound) / Real.sqrt (2 * G.r * G.Lmin) +
        2 * G.rOut * X.fMax * G.mathscrCa X := by rfl

/-- Strict positivity of `phiDLowerBound`, `mathscrCa`, and `mathscrCf` when $f_{\min} > 0$. -/
theorem stability_constants_pos (X : ParameterBox G) (hfMin : 0 < X.fMin) :
    0 < G.phiDLowerBound X ∧ 0 < G.mathscrCa X ∧ 0 < G.mathscrCf X := by
  have hLmin := G.Lmin_pos
  have hr := G.r_pos
  have hrOut := G.rOut_pos
  have hfMax_pos : 0 < X.fMax := lt_of_lt_of_le hfMin X.fMin_le_fMax
  have hBD : 0 < G.phiDLowerBound X := by
    dsimp [phiDLowerBound]; positivity
  have hmax : 0 < max 1 (X.attenJumpBound * Real.sqrt (2 * G.r * G.Lmax)) :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hCa : 0 < G.mathscrCa X := by
    dsimp [mathscrCa]
    exact mul_pos (div_pos (Real.exp_pos _) (by positivity)) hmax
  have hCf : 0 < G.mathscrCf X := by
    dsimp [mathscrCf]
    exact add_pos (div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (by positivity))) (by positivity)
  exact ⟨hBD, hCa, hCf⟩

private lemma abs_source_sub_of_le {S Smin fMax B f₁ f₂ b₁ b₂ D : ℝ}
    (hSmin : 0 < Smin) (hS : Smin ≤ S) (hf₂_nn : 0 ≤ f₂) (hf₂_le : f₂ ≤ fMax)
    (hb₁_le : b₁ ≤ B) (hb₁₂ : b₁ ≤ b₂)
    (hD : D = S * f₁ * Real.exp (-b₁) - S * f₂ * Real.exp (-b₂)) :
    |f₁ - f₂| ≤ (Real.exp B / Smin) * |D| + fMax * (b₂ - b₁) := by
  have hS_pos : 0 < S := lt_of_lt_of_le hSmin hS
  have hexp_mul : Real.exp b₁ * Real.exp (-b₁) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hexp_diff : Real.exp b₁ * Real.exp (-b₂) = Real.exp (-(b₂ - b₁)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hid : f₁ - f₂ = (Real.exp b₁ / S) * D - f₂ * (1 - Real.exp (-(b₂ - b₁))) := by
    rw [hD, mul_sub]
    have h1 : (Real.exp b₁ / S) * (S * f₁ * Real.exp (-b₁)) = f₁ := by
      calc (Real.exp b₁ / S) * (S * f₁ * Real.exp (-b₁))
          = f₁ * (Real.exp b₁ * Real.exp (-b₁)) := by field_simp [hS_pos.ne']
        _ = f₁ := by rw [hexp_mul, mul_one]
    have h2 : (Real.exp b₁ / S) * (S * f₂ * Real.exp (-b₂)) = f₂ * Real.exp (-(b₂ - b₁)) := by
      calc (Real.exp b₁ / S) * (S * f₂ * Real.exp (-b₂))
          = f₂ * (Real.exp b₁ * Real.exp (-b₂)) := by field_simp [hS_pos.ne']
        _ = f₂ * Real.exp (-(b₂ - b₁)) := by rw [hexp_diff]
    rw [h1, h2]; ring
  have ht_nn : 0 ≤ b₂ - b₁ := sub_nonneg.mpr hb₁₂
  have h1_sub_nn : 0 ≤ 1 - Real.exp (-(b₂ - b₁)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have h1_sub_le : 1 - Real.exp (-(b₂ - b₁)) ≤ b₂ - b₁ := by
    linarith [Real.add_one_le_exp (-(b₂ - b₁))]
  have hquot_le : Real.exp b₁ / S ≤ Real.exp B / Smin :=
    div_le_div₀ (Real.exp_pos B).le (Real.exp_le_exp.mpr hb₁_le) hSmin hS
  calc |f₁ - f₂|
      = |(Real.exp b₁ / S) * D + -(f₂ * (1 - Real.exp (-(b₂ - b₁))))| := by
          rw [hid, sub_eq_add_neg]
    _ ≤ |(Real.exp b₁ / S) * D| + |-(f₂ * (1 - Real.exp (-(b₂ - b₁))))| := abs_add_le _ _
    _ = (Real.exp b₁ / S) * |D| + f₂ * (1 - Real.exp (-(b₂ - b₁))) := by
          rw [abs_mul, abs_of_pos (div_pos (Real.exp_pos _) hS_pos), abs_neg,
            abs_of_nonneg (mul_nonneg hf₂_nn h1_sub_nn)]
    _ ≤ (Real.exp B / Smin) * |D| + fMax * (b₂ - b₁) :=
          add_le_add (mul_le_mul_of_nonneg_right hquot_le (abs_nonneg D))
            (mul_le_mul hf₂_le h1_sub_le h1_sub_nn (hf₂_nn.trans hf₂_le))

/-- Theorem `\label{tm:stability}` with explicit constants $\mathscr{C}_a, \mathscr{C}_f$
(`Article.tex:1624-1734`, `\eqref{eq:a_stability}`, `\eqref{eq:C_a_constant}`,
`\eqref{eq:C_f_constant}`): for any selection `sel` of admissible tangencies, $f_{\min} > 0$, and
$(a^{(1)}, f^{(1)}), (a^{(2)}, f^{(2)}) \in X$,
$\|a^{(1)} - a^{(2)}\|_{\ell^\infty} \le \mathscr{C}_a \|R_{a^{(1)}} f^{(1)} -
R_{a^{(2)}} f^{(2)}\|_\star$ and $\|f^{(1)} - f^{(2)}\|_{\ell^\infty} \le \mathscr{C}_f
\|R_{a^{(1)}} f^{(1)} - R_{a^{(2)}} f^{(2)}\|_\star$. -/
theorem norm_atten_and_source_sub_le_dataSeminorm (X : ParameterBox G) (hfMin : 0 < X.fMin)
    (sel : G.StabilitySelection) {a₁ f₁ a₂ f₂ : Fin G.K → ℝ}
    (hp₁ : (a₁, f₁) ∈ X.coeffSet) (hp₂ : (a₂, f₂) ∈ X.coeffSet) :
    let Hdiff := G.rayTransform X.a₀ a₁ f₁ - G.rayTransform X.a₀ a₂ f₂
    ‖a₁ - a₂‖ ≤ G.mathscrCa X * sel.dataSeminorm Hdiff ∧
      ‖f₁ - f₂‖ ≤ G.mathscrCf X * sel.dataSeminorm Hdiff := by
  intro Hdiff
  obtain ⟨hBD_pos, hCa_pos, hCf_pos⟩ := G.stability_constants_pos X hfMin
  have hstar_nn : 0 ≤ sel.dataSeminorm Hdiff := sel.dataSeminorm_nonneg Hdiff
  have ha_bound : ‖a₁ - a₂‖ ≤ G.mathscrCa X * sel.dataSeminorm Hdiff := by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hCa_pos.le hstar_nn)]
    intro m
    rw [Pi.sub_apply, Real.norm_eq_abs]
    let ψm := sel.ψ m
    let ωm := sel.ω m
    let H₁ := G.rayTransform X.a₀ a₁ f₁ ψm
    let H₂ := G.rayTransform X.a₀ a₂ f₂ ψm
    let Hm := Hdiff ψm
    have hHm_eq : Hm = H₁ - H₂ := rfl
    obtain ⟨hIn₁, hD₁, hN₁, _⟩ := G.prop_HR X hp₁ (sel.mem_simpleTangencySet m)
    obtain ⟨hIn₂, hD₂, hN₂, _⟩ := G.prop_HR X hp₂ (sel.mem_simpleTangencySet m)
    obtain ⟨hLmin_pos, hL_lo, hL_hi⟩ := sel.Lmin_le_and_le_Lmax m
    have hy_in : ‖G.tangencyPoint m ψm ωm‖ ≤ G.rOut :=
      ((G.mem_omegaBall_iff _).mp
        (G.tangencyPoint_mem_omegaBall m
          ((G.coe_mem_tangencySet_iff m ψm ωm).mp (sel.mem_tangencySet m)).1)).le
    have hb₁ := G.beamTransform_mem_Icc X hp₁ hy_in (norm_dirVec ωm)
    have hF₁ := (G.tangentialTrace_and_nonCancelCoeff_of_isAdmissibleTangency X hp₁
      (sel.admissible m)).2
    have hf₁_lo : X.fMin ≤ f₁ m := ((X.mem_coeffSet_iff (a₁, f₁)).mp hp₁ m).2.1
    let S := Real.sqrt (2 * G.r * G.tProjReal m ψm ωm)
    let Smin := Real.sqrt (2 * G.r * G.Lmin)
    let Smax := Real.sqrt (2 * G.r * G.Lmax)
    have hSmin_pos : 0 < Smin := Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos G.r_pos) hLmin_pos)
    have hS_lo : Smin ≤ S :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hL_lo (mul_pos two_pos G.r_pos).le)
    have hS_hi : S ≤ Smax :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hL_hi (mul_pos two_pos G.r_pos).le)
    have hS_pos : 0 < S := lt_of_lt_of_le hSmin_pos hS_lo
    have hBD_le_D₁ : G.phiDLowerBound X ≤ G.phiD m ψm ωm H₁ := by
      rw [hD₁, hF₁]
      dsimp [phiDLowerBound]
      have hexp_le : Real.exp (-2 * G.rOut * X.attenUpperBound) ≤
          Real.exp (-beamTransform (G.attenuationFn X.a₀ a₁)
            (G.tangencyPoint m ψm ωm) (dirVec ωm)) :=
        Real.exp_le_exp.mpr (by linarith [hb₁.2])
      exact mul_le_mul (mul_le_mul hS_lo hf₁_lo hfMin.le hS_pos.le) hexp_le
        (Real.exp_pos _).le (mul_nonneg hS_pos.le (hfMin.le.trans hf₁_lo))
    have hD_sub : G.phiD m ψm ωm Hm = G.phiD m ψm ωm H₁ - G.phiD m ψm ωm H₂ := by
      rw [hHm_eq]; exact G.phiD_sub hIn₁ hIn₂
    have hN_sub : G.phiN m ψm ωm Hm = G.phiN m ψm ωm H₁ - G.phiN m ψm ωm H₂ := by
      rw [hHm_eq]; exact G.phiN_sub hIn₁ hIn₂
    have halg : (a₁ m - a₂ m) * (S * G.phiD m ψm ωm H₁) =
        G.phiN m ψm ωm Hm - (a₂ m - X.a₀) * S * G.phiD m ψm ωm Hm := by
      rw [hN_sub, hD_sub, hN₁, hN₂]
      dsimp [S]; ring
    have hdenom_pos : 0 < S * G.phiD m ψm ωm H₁ :=
      mul_pos hS_pos (lt_of_lt_of_le hBD_pos hBD_le_D₁)
    have hdenom_lo : 2 * G.r * G.Lmin * X.fMin *
        Real.exp (-2 * G.rOut * X.attenUpperBound) ≤ S * G.phiD m ψm ωm H₁ := by
      have hsq : Smin * Smin = 2 * G.r * G.Lmin :=
        Real.mul_self_sqrt (mul_pos (mul_pos two_pos G.r_pos) hLmin_pos).le
      calc 2 * G.r * G.Lmin * X.fMin * Real.exp (-2 * G.rOut * X.attenUpperBound)
          = Smin * G.phiDLowerBound X := by
            dsimp [phiDLowerBound]
            linear_combination X.fMin * Real.exp (-2 * G.rOut * X.attenUpperBound) * hsq.symm
        _ ≤ S * G.phiD m ψm ωm H₁ :=
            mul_le_mul hS_lo hBD_le_D₁ hBD_pos.le hS_pos.le
    let Mmax := max 1 (X.attenJumpBound * Smax)
    have hnum_hi : |G.phiN m ψm ωm Hm - (a₂ m - X.a₀) * S * G.phiD m ψm ωm Hm| ≤
        Mmax * G.localSeminorm m ψm ωm Hm := by
      have ha₂_jmp := X.abs_aVec_sub_a₀_le hp₂ m
      have hterm2 : |(a₂ m - X.a₀) * S * G.phiD m ψm ωm Hm| ≤
          (X.attenJumpBound * Smax) * |G.phiD m ψm ωm Hm| := by
        rw [abs_mul, abs_mul, abs_of_pos hS_pos]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul ha₂_jmp hS_hi hS_pos.le X.attenBounds_nonneg_pos.1) (abs_nonneg _)
      calc |G.phiN m ψm ωm Hm - (a₂ m - X.a₀) * S * G.phiD m ψm ωm Hm|
          = |G.phiN m ψm ωm Hm + -((a₂ m - X.a₀) * S * G.phiD m ψm ωm Hm)| := by
              rw [sub_eq_add_neg]
        _ ≤ |G.phiN m ψm ωm Hm| + |-((a₂ m - X.a₀) * S * G.phiD m ψm ωm Hm)| :=
              abs_add_le _ _
        _ = 1 * |G.phiN m ψm ωm Hm| + |(a₂ m - X.a₀) * S * G.phiD m ψm ωm Hm| := by
              rw [one_mul, abs_neg]
        _ ≤ Mmax * |G.phiN m ψm ωm Hm| + Mmax * |G.phiD m ψm ωm Hm| :=
              add_le_add
                (mul_le_mul_of_nonneg_right (le_max_left 1 _) (abs_nonneg _))
                (hterm2.trans (mul_le_mul_of_nonneg_right (le_max_right 1 _) (abs_nonneg _)))
        _ = Mmax * G.localSeminorm m ψm ωm Hm := by
              rw [G.localSeminorm_apply]; ring
    have habs_prod : |a₁ m - a₂ m| * (S * G.phiD m ψm ωm H₁) ≤
        Mmax * sel.dataSeminorm Hdiff := by
      have h1 : |a₁ m - a₂ m| * (S * G.phiD m ψm ωm H₁) =
          |(a₁ m - a₂ m) * (S * G.phiD m ψm ωm H₁)| := by
        rw [abs_mul, abs_of_pos hdenom_pos]
      rw [h1, halg]
      exact hnum_hi.trans (mul_le_mul_of_nonneg_left
        (sel.localSeminorm_le_dataSeminorm Hdiff m)
        (le_trans zero_le_one (le_max_left _ _)))
    have hc_pos : 0 < 2 * G.r * G.Lmin * X.fMin :=
      mul_pos (mul_pos (mul_pos two_pos G.r_pos) hLmin_pos) hfMin
    have hCa_eq : G.mathscrCa X *
        (2 * G.r * G.Lmin * X.fMin * Real.exp (-2 * G.rOut * X.attenUpperBound)) = Mmax := by
      dsimp [mathscrCa, Mmax, Smax]
      have hexp : Real.exp (2 * G.rOut * X.attenUpperBound) *
          Real.exp (-2 * G.rOut * X.attenUpperBound) = 1 := by
        rw [← Real.exp_add, show 2 * G.rOut * X.attenUpperBound +
          -2 * G.rOut * X.attenUpperBound = 0 by ring, Real.exp_zero]
      calc (Real.exp (2 * G.rOut * X.attenUpperBound) / (2 * G.r * G.Lmin * X.fMin)) *
            max 1 (X.attenJumpBound * Real.sqrt (2 * G.r * G.Lmax)) *
            (2 * G.r * G.Lmin * X.fMin * Real.exp (-2 * G.rOut * X.attenUpperBound))
          = max 1 (X.attenJumpBound * Real.sqrt (2 * G.r * G.Lmax)) *
              ((Real.exp (2 * G.rOut * X.attenUpperBound) / (2 * G.r * G.Lmin * X.fMin) *
                (2 * G.r * G.Lmin * X.fMin)) *
                Real.exp (-2 * G.rOut * X.attenUpperBound)) := by ring
        _ = max 1 (X.attenJumpBound * Real.sqrt (2 * G.r * G.Lmax)) *
              (Real.exp (2 * G.rOut * X.attenUpperBound) *
                Real.exp (-2 * G.rOut * X.attenUpperBound)) := by
              rw [div_mul_cancel₀ _ hc_pos.ne']
        _ = max 1 (X.attenJumpBound * Real.sqrt (2 * G.r * G.Lmax)) := by rw [hexp, mul_one]
    have hlow_pos : 0 < 2 * G.r * G.Lmin * X.fMin *
        Real.exp (-2 * G.rOut * X.attenUpperBound) :=
      mul_pos hc_pos (Real.exp_pos _)
    have hineq : |a₁ m - a₂ m| *
        (2 * G.r * G.Lmin * X.fMin * Real.exp (-2 * G.rOut * X.attenUpperBound)) ≤
        (G.mathscrCa X * sel.dataSeminorm Hdiff) *
          (2 * G.r * G.Lmin * X.fMin * Real.exp (-2 * G.rOut * X.attenUpperBound)) := by
      calc |a₁ m - a₂ m| *
            (2 * G.r * G.Lmin * X.fMin * Real.exp (-2 * G.rOut * X.attenUpperBound))
          ≤ |a₁ m - a₂ m| * (S * G.phiD m ψm ωm H₁) :=
              mul_le_mul_of_nonneg_left hdenom_lo (abs_nonneg _)
        _ ≤ Mmax * sel.dataSeminorm Hdiff := habs_prod
        _ = (G.mathscrCa X * sel.dataSeminorm Hdiff) *
              (2 * G.r * G.Lmin * X.fMin * Real.exp (-2 * G.rOut * X.attenUpperBound)) := by
              rw [← hCa_eq]; ring
    exact le_of_mul_le_mul_right hineq hlow_pos
  refine ⟨ha_bound, ?_⟩
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hCf_pos.le hstar_nn)]
  intro m
  rw [Pi.sub_apply, Real.norm_eq_abs]
  let ψm := sel.ψ m
  let ωm := sel.ω m
  let H₁ := G.rayTransform X.a₀ a₁ f₁ ψm
  let H₂ := G.rayTransform X.a₀ a₂ f₂ ψm
  let Hm := Hdiff ψm
  obtain ⟨hIn₁, hD₁, _, _⟩ := G.prop_HR X hp₁ (sel.mem_simpleTangencySet m)
  obtain ⟨hIn₂, hD₂, _, _⟩ := G.prop_HR X hp₂ (sel.mem_simpleTangencySet m)
  obtain ⟨hLmin_pos, hL_lo, _⟩ := sel.Lmin_le_and_le_Lmax m
  have hy_in : ‖G.tangencyPoint m ψm ωm‖ ≤ G.rOut :=
    ((G.mem_omegaBall_iff _).mp
      (G.tangencyPoint_mem_omegaBall m
        ((G.coe_mem_tangencySet_iff m ψm ωm).mp (sel.mem_tangencySet m)).1)).le
  let b₁ := beamTransform (G.attenuationFn X.a₀ a₁) (G.tangencyPoint m ψm ωm) (dirVec ωm)
  let b₂ := beamTransform (G.attenuationFn X.a₀ a₂) (G.tangencyPoint m ψm ωm) (dirVec ωm)
  let B := 2 * G.rOut * X.attenUpperBound
  have hb₁ := G.beamTransform_mem_Icc X hp₁ hy_in (norm_dirVec ωm)
  have hb₂ := G.beamTransform_mem_Icc X hp₂ hy_in (norm_dirVec ωm)
  have hb_diff : |b₁ - b₂| ≤ 2 * G.rOut * ‖a₁ - a₂‖ :=
    G.abs_beamTransform_sub_le X.a₀ a₁ a₂ hy_in (norm_dirVec ωm)
  have hF₁ := (G.tangentialTrace_and_nonCancelCoeff_of_isAdmissibleTangency X hp₁
    (sel.admissible m)).2
  have hF₂ := (G.tangentialTrace_and_nonCancelCoeff_of_isAdmissibleTangency X hp₂
    (sel.admissible m)).2
  let S := Real.sqrt (2 * G.r * G.tProjReal m ψm ωm)
  let Smin := Real.sqrt (2 * G.r * G.Lmin)
  have hSmin_pos : 0 < Smin := Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos G.r_pos) hLmin_pos)
  have hS_lo : Smin ≤ S :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hL_lo (mul_pos two_pos G.r_pos).le)
  have hD_eq : G.phiD m ψm ωm Hm = S * f₁ m * Real.exp (-b₁) - S * f₂ m * Real.exp (-b₂) := by
    change G.phiD m ψm ωm (H₁ - H₂) = _
    rw [G.phiD_sub hIn₁ hIn₂, hD₁, hD₂, hF₁, hF₂]
  have hf₁_mem : f₁ m ∈ Set.Icc X.fMin X.fMax := ((X.mem_coeffSet_iff (a₁, f₁)).mp hp₁ m).2
  have hf₂_mem : f₂ m ∈ Set.Icc X.fMin X.fMax := ((X.mem_coeffSet_iff (a₂, f₂)).mp hp₂ m).2
  have hfMax_nn : 0 ≤ X.fMax := X.fMin_nonneg.trans X.fMin_le_fMax
  have hstep1 : |f₁ m - f₂ m| ≤
      (Real.exp B / Smin) * |G.phiD m ψm ωm Hm| + X.fMax * |b₁ - b₂| := by
    rcases le_total b₁ b₂ with hle | hge
    · have h := abs_source_sub_of_le hSmin_pos hS_lo (X.fMin_nonneg.trans hf₂_mem.1) hf₂_mem.2
        hb₁.2 hle hD_eq
      rw [← abs_of_nonneg (sub_nonneg.mpr hle), abs_sub_comm b₂ b₁] at h
      exact h
    · have hD_neg : -G.phiD m ψm ωm Hm =
          S * f₂ m * Real.exp (-b₂) - S * f₁ m * Real.exp (-b₁) := by
        rw [hD_eq]; ring
      have h := abs_source_sub_of_le hSmin_pos hS_lo (X.fMin_nonneg.trans hf₁_mem.1) hf₁_mem.2
        hb₂.2 hge hD_neg
      rw [abs_sub_comm (f₂ m) (f₁ m), abs_neg, ← abs_of_nonneg (sub_nonneg.mpr hge)] at h
      exact h
  have hphiD_le : |G.phiD m ψm ωm Hm| ≤ sel.dataSeminorm Hdiff :=
    (G.abs_phiD_le_localSeminorm m ψm ωm Hm).trans (sel.localSeminorm_le_dataSeminorm Hdiff m)
  calc |f₁ m - f₂ m|
      ≤ (Real.exp B / Smin) * |G.phiD m ψm ωm Hm| + X.fMax * |b₁ - b₂| := hstep1
    _ ≤ (Real.exp B / Smin) * sel.dataSeminorm Hdiff +
          X.fMax * (2 * G.rOut * ‖a₁ - a₂‖) :=
        add_le_add
          (mul_le_mul_of_nonneg_left hphiD_le (div_nonneg (Real.exp_pos B).le hSmin_pos.le))
          (mul_le_mul_of_nonneg_left hb_diff hfMax_nn)
    _ ≤ (Real.exp B / Smin) * sel.dataSeminorm Hdiff +
          X.fMax * (2 * G.rOut * (G.mathscrCa X * sel.dataSeminorm Hdiff)) :=
        add_le_add le_rfl
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left ha_bound (mul_pos two_pos G.rOut_pos).le) hfMax_nn)
    _ = G.mathscrCf X * sel.dataSeminorm Hdiff := by
        dsimp [mathscrCf, B, Smin]; ring

/-- Partial-data version of Theorem `\label{tm:stability}` evaluated strictly on functions
$D : \mathcal{M} \to \mathbb{R}$ under `StabilityAssumptions G X sel M`. -/
theorem norm_atten_and_source_sub_le_measSeminorm {X : ParameterBox G}
    {sel : G.StabilitySelection}
    {M : Set (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi))}
    (hass : StabilityAssumptions G X sel M) {a₁ f₁ a₂ f₂ : Fin G.K → ℝ}
    (hp₁ : (a₁, f₁) ∈ X.coeffSet) (hp₂ : (a₂, f₂) ∈ X.coeffSet) :
    let Ddiff : M → ℝ := fun τ ↦
      G.circleRayTransform X.a₀ a₁ f₁ τ.1 - G.circleRayTransform X.a₀ a₂ f₂ τ.1
    ‖a₁ - a₂‖ ≤ G.mathscrCa X * sel.measSeminorm hass.measurement_windows Ddiff ∧
      ‖f₁ - f₂‖ ≤ G.mathscrCf X * sel.measSeminorm hass.measurement_windows Ddiff := by
  intro Ddiff
  rw [(sel.measSeminorm_circleRayTransform_sub_eq hass.measurement_windows X hp₁ hp₂).2]
  exact G.norm_atten_and_source_sub_le_dataSeminorm X hass.fMin_pos sel hp₁ hp₂

/-- $L^\infty(\Omega)$ function-space version of Theorem `\label{tm:stability}` via
`eLpNorm_attenuationFn_sub` and `eLpNorm_sourceFn_sub`. -/
theorem eLpNorm_atten_and_source_sub_le_dataSeminorm (X : ParameterBox G) (hfMin : 0 < X.fMin)
    (sel : G.StabilitySelection) {a₁ f₁ a₂ f₂ : Fin G.K → ℝ}
    (hp₁ : (a₁, f₁) ∈ X.coeffSet) (hp₂ : (a₂, f₂) ∈ X.coeffSet) :
    let Hdiff := G.rayTransform X.a₀ a₁ f₁ - G.rayTransform X.a₀ a₂ f₂
    (eLpNorm (G.attenuationFn X.a₀ a₁ - G.attenuationFn X.a₀ a₂) ⊤
        (volume.restrict G.omegaBall)).toReal ≤
      G.mathscrCa X * sel.dataSeminorm Hdiff ∧
    (eLpNorm (G.sourceFn f₁ - G.sourceFn f₂) ⊤
        (volume.restrict G.omegaBall)).toReal ≤
      G.mathscrCf X * sel.dataSeminorm Hdiff := by
  intro Hdiff
  rw [G.eLpNorm_attenuationFn_sub, G.eLpNorm_sourceFn_sub,
    ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_ofReal (norm_nonneg _)]
  exact G.norm_atten_and_source_sub_le_dataSeminorm X hfMin sel hp₁ hp₂

/-- Selection-independent existential statement of Theorem `\label{tm:stability}`
(`Article.tex:1624-1640`): for fixed $\mathcal{G}$ with `HasRowSeparation` and fixed $X$ with
$f_{\min} > 0$, there exist constants $\mathscr{C}_a, \mathscr{C}_f > 0$ depending only on $X$ and
$\mathcal{G}$ (quantified before `sel` and `M`) such that the stability estimates hold for every
admissible selection `sel`, every window-covering measurement set $\mathcal{M}$, and every pair of
configurations in $X$. -/
theorem exists_stability_constants_independent_of_selection (X : ParameterBox G)
    (hfMin : 0 < X.fMin) (hrows : G.HasRowSeparation) :
    Nonempty G.StabilitySelection ∧
      ∃ Ca > 0, ∃ Cf > 0,
        ∀ (sel : G.StabilitySelection)
          (M : Set (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)))
          (hM : sel.HasMeasurementWindows M)
          {a₁ f₁ a₂ f₂ : Fin G.K → ℝ},
          (a₁, f₁) ∈ X.coeffSet → (a₂, f₂) ∈ X.coeffSet →
          let Ddiff : M → ℝ := fun τ ↦
            G.circleRayTransform X.a₀ a₁ f₁ τ.1 - G.circleRayTransform X.a₀ a₂ f₂ τ.1
          ‖a₁ - a₂‖ ≤ Ca * sel.measSeminorm hM Ddiff ∧
            ‖f₁ - f₂‖ ≤ Cf * sel.measSeminorm hM Ddiff := by
  obtain ⟨_, hCa, hCf⟩ := G.stability_constants_pos X hfMin
  refine ⟨G.nonempty_stabilitySelection hrows, G.mathscrCa X, hCa, G.mathscrCf X, hCf,
    fun sel M hM a₁ f₁ a₂ f₂ hp₁ hp₂ ↦ ?_⟩
  exact G.norm_atten_and_source_sub_le_measSeminorm ⟨hfMin, hrows, hM⟩ hp₁ hp₂

end RodGeometry
end MainStabilityTheorem

section TwoRowNonVacuityWitness

/-- Concrete 2-row, 4-rod fuel-assembly geometry ($r_{\mathrm{out}} = 12, r = 1, K = 4$) with two
distinct parallel rows at $y = -2$ and $y = 2$ (row separation $4 > 2r = 2$). -/
noncomputable def sampleTwoRowGeometry : RodGeometry where
  rOut := 12
  r := 1
  K := 4
  centers := ![(-2 : ℝ) • dirVec 0 + (-2 : ℝ) • perpVec 0,
               (2 : ℝ) • dirVec 0 + (-2 : ℝ) • perpVec 0,
               (-2 : ℝ) • dirVec 0 + (2 : ℝ) • perpVec 0,
               (2 : ℝ) • dirVec 0 + (2 : ℝ) • perpVec 0]
  rOut_pos := by norm_num
  r_pos := by norm_num
  two_le_K := by decide
  centers_in_ball := fun q ↦ by
    have htri (a b : ℝ) : ‖a • dirVec 0 + b • perpVec 0‖ ≤ |a| + |b| := by
      calc ‖a • dirVec 0 + b • perpVec 0‖
          ≤ ‖a • dirVec 0‖ + ‖b • perpVec 0‖ := norm_add_le _ _
        _ = |a| + |b| := by
            rw [norm_smul, norm_smul, norm_dirVec, norm_perpVec, mul_one, mul_one,
              Real.norm_eq_abs, Real.norm_eq_abs]
    fin_cases q <;>
      (dsimp; linarith [htri (-2) (-2), htri 2 (-2), htri (-2) 2, htri 2 2,
        show |(-2 : ℝ)| = 2 by norm_num, show |(2 : ℝ)| = 2 by norm_num])
  centers_pairwise_disjoint := fun p q hpq ↦ by
    have hnorm_sq (a b : ℝ) : ‖a • dirVec 0 + b • perpVec 0‖ ^ 2 = a ^ 2 + b ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, norm_dirVec, norm_perpVec, mul_one, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
        inner_dirVec_perpVec, mul_zero, mul_zero]; ring
    have hgt (a b : ℝ) (hab : (2 * 1 : ℝ) ^ 2 < a ^ 2 + b ^ 2) :
        2 * (1 : ℝ) < ‖a • dirVec 0 + b • perpVec 0‖ :=
      (sq_lt_sq₀ (by norm_num) (norm_nonneg _)).mp (by rw [hnorm_sq]; exact hab)
    fin_cases p <;> fin_cases q <;> try exact (hpq rfl).elim
    all_goals
      dsimp
      rw [show ∀ (x₁ y₁ x₂ y₂ : ℝ),
        (x₁ • dirVec 0 + y₁ • perpVec 0) - (x₂ • dirVec 0 + y₂ • perpVec 0) =
          (x₁ - x₂) • dirVec 0 + (y₁ - y₂) • perpVec 0 from fun _ _ _ _ ↦ by module]
      exact hgt _ _ (by norm_num)

/-- Admissible emitting-rod parameter box on `sampleTwoRowGeometry` ($f_{\min} = 1 > 0$). -/
noncomputable def sampleEmittingBox : ParameterBox sampleTwoRowGeometry where
  a₀ := 1
  aMin := 1
  aMax := 3
  fMin := 1
  fMax := 3
  a₀_pos := by norm_num
  aMin_pos := by norm_num
  aMin_le_aMax := by norm_num
  fMin_nonneg := by norm_num
  fMin_le_fMax := by norm_num

/-- Non-vacuity witness for Section 4:
`sampleTwoRowGeometry` satisfies `HasRowSeparation` across two genuinely distinct rows, admits a
`StabilitySelection` and minimal window-covering measurement set $\mathcal{M}$ satisfying
`StabilityAssumptions`, and has two distinct pairs in `sampleEmittingBox.coeffSet` with strictly
positive parameter distance and strictly positive stability seminorm $\|D_1 - D_2\|_\star > 0$. -/
theorem sampleTwoRow_stability_witness :
    sampleTwoRowGeometry.HasRowSeparation ∧
      ∃ (sel : sampleTwoRowGeometry.StabilitySelection)
        (M : Set (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)))
        (hass : StabilityAssumptions sampleTwoRowGeometry sampleEmittingBox sel M)
        (af₁ af₂ : (Fin sampleTwoRowGeometry.K → ℝ) × (Fin sampleTwoRowGeometry.K → ℝ)),
        af₁ ∈ sampleEmittingBox.coeffSet ∧
        af₂ ∈ sampleEmittingBox.coeffSet ∧
        0 < ‖af₁.1 - af₂.1‖ ∧
        0 < ‖af₁.2 - af₂.2‖ ∧
        0 < sel.measSeminorm hass.measurement_windows (fun τ ↦
          sampleTwoRowGeometry.circleRayTransform sampleEmittingBox.a₀ af₁.1 af₁.2 τ.1 -
            sampleTwoRowGeometry.circleRayTransform sampleEmittingBox.a₀ af₂.1 af₂.2 τ.1) := by
  have hrows : sampleTwoRowGeometry.HasRowSeparation := by
    refine ⟨perpVec 0, norm_perpVec 0, fun p q ↦ ?_⟩
    have hin (x₁ y₁ x₂ y₂ : ℝ) :
        ⟪(x₂ • dirVec 0 + y₂ • perpVec 0) - (x₁ • dirVec 0 + y₁ • perpVec 0), perpVec 0⟫_ℝ =
          y₂ - y₁ := by
      rw [show (x₂ • dirVec 0 + y₂ • perpVec 0) - (x₁ • dirVec 0 + y₁ • perpVec 0) =
        (x₂ - x₁) • dirVec 0 + (y₂ - y₁) • perpVec 0 by module,
        inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        RCLike.conj_to_real, inner_dirVec_perpVec, real_inner_self_eq_norm_sq, norm_perpVec,
        one_pow, mul_zero, zero_add, mul_one]
    fin_cases p <;> fin_cases q <;>
      (dsimp [sampleTwoRowGeometry]; rw [hin]; norm_num)
  obtain ⟨sel⟩ := sampleTwoRowGeometry.nonempty_stabilitySelection hrows
  let M := sel.canonicalMeasurementSet
  have hM := (sel.canonicalMeasurementSet_hasWindows_and_ncard_le).1
  have hfMin : 0 < sampleEmittingBox.fMin := by dsimp [sampleEmittingBox]; norm_num
  let hass : StabilityAssumptions sampleTwoRowGeometry sampleEmittingBox sel M :=
    ⟨hfMin, hrows, hM⟩
  let af₁ : (Fin sampleTwoRowGeometry.K → ℝ) × (Fin sampleTwoRowGeometry.K → ℝ) :=
    (fun _ ↦ 1, fun _ ↦ 1)
  let af₂ : (Fin sampleTwoRowGeometry.K → ℝ) × (Fin sampleTwoRowGeometry.K → ℝ) :=
    (fun _ ↦ 2, fun _ ↦ 2)
  have hp₁ : af₁ ∈ sampleEmittingBox.coeffSet := by
    rw [ParameterBox.mem_coeffSet_iff]; intro j; dsimp [af₁, sampleEmittingBox]; norm_num
  have hp₂ : af₂ ∈ sampleEmittingBox.coeffSet := by
    rw [ParameterBox.mem_coeffSet_iff]; intro j; dsimp [af₂, sampleEmittingBox]; norm_num
  let j₀ : Fin sampleTwoRowGeometry.K := ⟨0, sampleTwoRowGeometry.K_pos⟩
  have hna : 0 < ‖af₁.1 - af₂.1‖ := by
    have h1 : (1 : ℝ) ≤ ‖(af₁.1 - af₂.1) j₀‖ := by dsimp [af₁, af₂]; norm_num
    exact lt_of_lt_of_le zero_lt_one (h1.trans (norm_le_pi_norm (af₁.1 - af₂.1) j₀))
  have hnf : 0 < ‖af₁.2 - af₂.2‖ := by
    have h1 : (1 : ℝ) ≤ ‖(af₁.2 - af₂.2) j₀‖ := by dsimp [af₁, af₂]; norm_num
    exact lt_of_lt_of_le zero_lt_one (h1.trans (norm_le_pi_norm (af₁.2 - af₂.2) j₀))
  have hstab := (sampleTwoRowGeometry.norm_atten_and_source_sub_le_measSeminorm hass hp₁ hp₂).1
  have hCa_pos := (sampleTwoRowGeometry.stability_constants_pos sampleEmittingBox hfMin).2.1
  have hsem_pos : 0 < sel.measSeminorm hass.measurement_windows (fun τ ↦
      sampleTwoRowGeometry.circleRayTransform sampleEmittingBox.a₀ af₁.1 af₁.2 τ.1 -
        sampleTwoRowGeometry.circleRayTransform sampleEmittingBox.a₀ af₂.1 af₂.2 τ.1) := by
    by_contra hle
    push Not at hle
    have hmul_le : sampleTwoRowGeometry.mathscrCa sampleEmittingBox *
        sel.measSeminorm hass.measurement_windows (fun τ ↦
          sampleTwoRowGeometry.circleRayTransform sampleEmittingBox.a₀ af₁.1 af₁.2 τ.1 -
            sampleTwoRowGeometry.circleRayTransform sampleEmittingBox.a₀ af₂.1 af₂.2 τ.1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hCa_pos.le hle
    linarith
  exact ⟨hrows, sel, M, hass, af₁, af₂, hp₁, hp₂, hna, hnf, hsem_pos⟩

end TwoRowNonVacuityWitness

end Papers.arxiv_2610_26276
