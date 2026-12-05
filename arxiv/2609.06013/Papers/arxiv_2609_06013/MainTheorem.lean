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

public import PaperLib.Analysis.PDE.HomogeneousNavierStokes
public import PaperLib.Analysis.PDE.StationaryNavierStokes
public import Papers.arxiv_2609_06013.AnnulusDecay
public import Papers.arxiv_2609_06013.BoundedAndDyadicExamples
public import Papers.arxiv_2609_06013.CaccioppoliEstimate
public import Papers.arxiv_2609_06013.Defs
public import Papers.arxiv_2609_06013.LogarithmicExamples
public import Papers.arxiv_2609_06013.Weights

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Main Weighted Liouville Theorem, Corollaries, and Sharpness Witnesses

This module proves the principal theorem (`Theorem \ref{thm:main1}`) of Fierro and
Vergara-Hermosilla (`arXiv:2609.06013v1`), along with its weak and continuous formulations,
Galdi's $L^{9/2}$ theorem, all concrete weight specializations from Remarks `1.1`–`1.3` and
Section 4 (power-logarithmic $\omega_\beta$, Chae–Wolf $\omega_1$, iterated logarithms
$\omega_k$, piecewise-affine dyadic $\omega_{\mathrm{dyadic}}$, and positive-right-limit
weights $\omega_{\mathrm{arctan}}, \omega_{\mathrm{rat}}, \omega_{\mathrm{exp}}$), the
conditional relation to `Problem \ref{Conjecture1}`, and joint non-vacuity and sharpness
witnesses.

All declarations in this module rely solely on standard Lean axioms.

## Main declarations

* Inside `Papers.arxiv_2609_06013`,
  `integral_weakFDeriv_norm_sq_eq_zero_of_isWeakStationaryNavierStokes3D_weighted_l92`:
  vanishing global Dirichlet energy `\eqref{LimiteSobolev}` for weighted $L^{9/2}$ weak solutions.
* `Papers.arxiv_2609_06013.ae_eq_zero_of_isWeakStationaryNavierStokes3D_weighted_l92`,
  `Papers.arxiv_2609_06013.eq_zero_of_isWeakStationaryNavierStokes3D_of_continuous_weighted_l92`,
  `Papers.arxiv_2609_06013.liouville_of_isClassicalStationaryNavierStokes3D_weighted_l92`:
  `Theorem \ref{thm:main1}` for weak, continuous weak, and classical stationary Navier–Stokes
  solutions in $\dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$.
* `Papers.arxiv_2609_06013.liouville_of_isClassicalStationaryNavierStokes3D_l92`: Galdi's
  unweighted $L^{9/2}(\mathbb{R}^3)$ Liouville theorem.
* `Papers.arxiv_2609_06013.liouville_of_isClassicalStationaryNavierStokes3D_omegaBeta`,
  `Papers.arxiv_2609_06013.liouville_of_isClassicalStationaryNavierStokes3D_chaeWolf`,
  `Papers.arxiv_2609_06013.liouville_of_isClassicalStationaryNavierStokes3D_omegaNestedLog`,
  `Papers.arxiv_2609_06013.liouville_of_isClassicalStationaryNavierStokes3D_omegaDyadic`,
  `Papers.arxiv_2609_06013.liouville_of_isClassicalStationaryNavierStokes3D_omegaArctan`,
  `Papers.arxiv_2609_06013.liouville_of_isClassicalStationaryNavierStokes3D_omegaRat`,
  `Papers.arxiv_2609_06013.liouville_of_isClassicalStationaryNavierStokes3D_omegaTruncExp`:
  weighted Liouville corollaries from Remarks `1.1`–`1.3` and Section 4.
* `Papers.arxiv_2609_06013.problem_1_1_conditional`,
  `Papers.arxiv_2609_06013.weighted_l92_chaeWolf_strictly_weaker_than_l92`,
  `Papers.arxiv_2609_06013.joint_nonvacuity_theorem1_1`,
  `Papers.arxiv_2609_06013.sharpness_pde_hypothesis`,
  `Papers.arxiv_2609_06013.sharpness_energy_hypothesis`: conjecture relation, strictness,
  joint non-vacuity, and sharpness witnesses.

## Source correspondence

* `v1.tex` (`arXiv:2609.06013v1`):
  * Section 1, `Problem \ref{Conjecture1}` (lines 237–246): `problem_1_1_conditional`.
  * Section 1, Galdi's condition & Chae–Wolf strictness (lines 248, 258–270):
    `ae_eq_zero_of_isWeakStationaryNavierStokes3D_l92`,
    `liouville_of_isClassicalStationaryNavierStokes3D_l92`,
    `weighted_l92_chaeWolf_strictly_weaker_than_l92`.
  * Section 1, `Theorem \ref{thm:main1}` (lines 290–300) and Section 3 (eq.
    `\eqref{LimiteSobolev}`, lines 758–763):
    `integral_weakFDeriv_norm_sq_eq_zero_of_isWeakStationaryNavierStokes3D_weighted_l92`,
    `ae_eq_zero_of_isWeakStationaryNavierStokes3D_weighted_l92`,
    `eq_zero_of_isWeakStationaryNavierStokes3D_of_continuous_weighted_l92`,
    `liouville_of_isClassicalStationaryNavierStokes3D_weighted_l92`.
  * Section 1, `Remark \ref{rmk11}` (lines 304–345):
    `liouville_of_isClassicalStationaryNavierStokes3D_omegaBeta`,
    `liouville_of_isClassicalStationaryNavierStokes3D_chaeWolf`,
    `liouville_of_isClassicalStationaryNavierStokes3D_omegaNestedLog`.
  * Section 1, `Remark \ref{rmk22}` (lines 348–382):
    `liouville_of_isClassicalStationaryNavierStokes3D_omegaDyadic`.
  * Section 1, `Remark \ref{rmk33}` (lines 385–432):
    `weighted_l92_integrable_iff_of_tendsto_pos_vec3`,
    `liouville_of_isClassicalStationaryNavierStokes3D_omegaArctan`,
    `liouville_of_isClassicalStationaryNavierStokes3D_omegaRat`,
    `liouville_of_isClassicalStationaryNavierStokes3D_omegaTruncExp`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_06013

open Filter MeasureTheory Metric Set
open scoped Topology

/-! ### Main Weighted Liouville Theorem in Weak, Continuous, and Classical Form -/

/-- Vanishing global Dirichlet energy: for every weak stationary Navier–Stokes solution
$v \in \dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$ with weak Fréchet derivative $D v$ and finite
weighted integral $\int_{\mathbb{R}^3} \|v\|^{9/2} \omega(\|v\|)\,dx < \infty$ for an
admissible weight $\omega$, $\int_{\mathbb{R}^3} \|D v(x)\|^2\,dx = 0$. -/
theorem
    integral_weakFDeriv_norm_sq_eq_zero_of_isWeakStationaryNavierStokes3D_weighted_l92
    {v : Vec3 → Vec3} {Dv : Vec3 → (Vec3 →L[ℝ] Vec3)} {ω : ℝ → ℝ}
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v)
    (hDv : TauCeti.HasWeakFDerivOn volume ⊤ v Dv)
    (hweak : IncompressibleNavierStokes.IsWeakStationaryNavierStokes3D v)
    (hω : IsAdmissibleWeight ω)
    (hw : Integrable (fun x ↦ ‖v x‖ ^ (9 / 2 : ℝ) * ω ‖v x‖) volume) :
    ∫ x, ‖Dv x‖ ^ 2 = 0 := by
  have hDv_lp : MemLp Dv 2 volume := hv.memLp_weakFDeriv hDv
  have hDv_sq_int : Integrable (fun x ↦ ‖Dv x‖ ^ 2) volume :=
    hDv_lp.integrable_norm_pow (by norm_num)
  obtain ⟨C, _, hCacc⟩ := exists_caccioppoli_annulusAR_bound hv hDv hweak
  obtain ⟨R, hR_gt, hR_top, hI1, hI2⟩ :=
    exists_seq_tendsto_atTop_termI1_and_termI2_zero hv hω hw
  have hball_le : ∀ n : ℕ,
      ∫ x in Metric.ball (0 : Vec3) (R n / 2), ‖Dv x‖ ^ 2 ≤
        C * (termI1 v (R n) + termI2 v (R n)) := fun n ↦
    hCacc (by linarith [hR_gt n, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  let F : ℕ → Vec3 → ℝ := fun n x ↦
    (Metric.ball (0 : Vec3) (R n / 2)).indicator (fun y ↦ ‖Dv y‖ ^ 2) x
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) volume := fun n ↦
    hDv_sq_int.aestronglyMeasurable.indicator measurableSet_ball
  have hF_bound : ∀ n : ℕ, ∀ᵐ x ∂volume, ‖F n x‖ ≤ ‖Dv x‖ ^ 2 := fun n ↦
    Filter.Eventually.of_forall fun x ↦ by
      exact (norm_indicator_le_norm_self _ _).trans_eq (Real.norm_of_nonneg (sq_nonneg ‖Dv x‖))
  have hF_lim : ∀ᵐ x ∂volume, Tendsto (fun n ↦ F n x) atTop (𝓝 (‖Dv x‖ ^ 2)) :=
    Filter.Eventually.of_forall fun x ↦ by
      have hev : (fun n ↦ F n x) =ᶠ[atTop] fun _ ↦ ‖Dv x‖ ^ 2 := by
        filter_upwards [hR_top.eventually_gt_atTop (2 * ‖x‖)] with n hn
        have hx_ball : x ∈ Metric.ball (0 : Vec3) (R n / 2) := by
          rw [Metric.mem_ball, dist_zero_right]
          linarith
        exact Set.indicator_of_mem hx_ball _
      exact tendsto_const_nhds.congr' hev.symm
  have hlim_ball : Tendsto
      (fun n ↦ ∫ x in Metric.ball (0 : Vec3) (R n / 2), ‖Dv x‖ ^ 2)
      atTop (𝓝 (∫ x, ‖Dv x‖ ^ 2)) := by
    have h_dct :=
      MeasureTheory.tendsto_integral_of_dominated_convergence (fun x ↦ ‖Dv x‖ ^ 2)
        hF_meas hDv_sq_int hF_bound hF_lim
    refine h_dct.congr fun n ↦ ?_
    rw [integral_indicator measurableSet_ball]
  have hlim_rhs : Tendsto (fun n ↦ C * (termI1 v (R n) + termI2 v (R n))) atTop (𝓝 0) := by
    simpa using (hI1.add hI2).const_mul C
  have hle_zero : ∫ x, ‖Dv x‖ ^ 2 ≤ 0 := le_of_tendsto_of_tendsto' hlim_ball hlim_rhs hball_le
  exact le_antisymm hle_zero (integral_nonneg fun _ ↦ sq_nonneg _)

/-- **Weak weighted Liouville theorem:** every weak stationary Navier–Stokes solution
$v \in \dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$ satisfying
$\int_{\mathbb{R}^3} \|v\|^{9/2} \omega(\|v\|)\,dx < +\infty$ for an admissible weight $\omega$
vanishes almost everywhere on $\mathbb{R}^3$. -/
theorem ae_eq_zero_of_isWeakStationaryNavierStokes3D_weighted_l92
    {v : Vec3 → Vec3} {ω : ℝ → ℝ}
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v)
    (hweak : IncompressibleNavierStokes.IsWeakStationaryNavierStokes3D v)
    (hω : IsAdmissibleWeight ω)
    (hw : Integrable (fun x ↦ ‖v x‖ ^ (9 / 2 : ℝ) * ω ‖v x‖) volume) :
    v =ᵐ[volume] 0 := by
  obtain ⟨Dv, hDv, _, _⟩ := hv.exists_hasWeakFDerivOn
  exact IncompressibleNavierStokes.ae_eq_zero_of_memDotH1Vec3_of_integral_norm_sq_eq_zero hv hDv
    (integral_weakFDeriv_norm_sq_eq_zero_of_isWeakStationaryNavierStokes3D_weighted_l92
      hv hDv hweak hω hw)

/-- **Continuous weak weighted Liouville theorem:** every continuous weak stationary
Navier–Stokes solution $v \in \dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$ satisfying
$\int_{\mathbb{R}^3} \|v\|^{9/2} \omega(\|v\|)\,dx < +\infty$ for an admissible weight $\omega$
vanishes identically on $\mathbb{R}^3$. -/
theorem eq_zero_of_isWeakStationaryNavierStokes3D_of_continuous_weighted_l92
    {v : Vec3 → Vec3} {ω : ℝ → ℝ}
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v)
    (hweak : IncompressibleNavierStokes.IsWeakStationaryNavierStokes3D v)
    (hcont : Continuous v)
    (hω : IsAdmissibleWeight ω)
    (hw : Integrable (fun x ↦ ‖v x‖ ^ (9 / 2 : ℝ) * ω ‖v x‖) volume) :
    v = 0 :=
  (Continuous.ae_eq_iff_eq volume hcont continuous_zero).mp
    (ae_eq_zero_of_isWeakStationaryNavierStokes3D_weighted_l92 hv hweak hω hw)

/-- **Classical weighted Liouville theorem:** let $(v, P)$ be a classical stationary
Navier–Stokes solution on $\mathbb{R}^3$ with $v \in \dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$ and
let $\omega$ satisfy `IsAdmissibleWeight ω`. If
$\int_{\mathbb{R}^3} \|v(x)\|^{9/2} \omega(\|v(x)\|)\,dx < +\infty$, then $v \equiv 0$. -/
theorem liouville_of_isClassicalStationaryNavierStokes3D_weighted_l92
    {v : Vec3 → Vec3} {P : Vec3 → ℝ} {ω : ℝ → ℝ}
    (hcl : IncompressibleNavierStokes.IsClassicalStationaryNavierStokes3D v P)
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v)
    (hω : IsAdmissibleWeight ω)
    (hw : Integrable (fun x ↦ ‖v x‖ ^ (9 / 2 : ℝ) * ω ‖v x‖) volume) :
    v = 0 := by
  have hcontOn := (IncompressibleNavierStokes.isClassicalStationaryNavierStokes3D_iff.mp hcl).1
  have hcont : Continuous v := (contDiffOn_univ.mp hcontOn).continuous
  exact eq_zero_of_isWeakStationaryNavierStokes3D_of_continuous_weighted_l92
    hv hcl.isWeakStationaryNavierStokes3D hcont hω hw

/-! ### Galdi's $L^{9/2}$ Theorem and Concrete Admissible-Weight Corollaries -/

/-- **Galdi's $L^{9/2}$ theorem (weak form):** any weak stationary Navier–Stokes solution
$v \in \dot{H}^1(\mathbb{R}^3; \mathbb{R}^3) \cap L^{9/2}(\mathbb{R}^3; \mathbb{R}^3)$
vanishes almost everywhere on $\mathbb{R}^3$. -/
theorem ae_eq_zero_of_isWeakStationaryNavierStokes3D_l92
    {v : Vec3 → Vec3}
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v)
    (hweak : IncompressibleNavierStokes.IsWeakStationaryNavierStokes3D v)
    (hl92 : Integrable (fun x ↦ ‖v x‖ ^ (9 / 2 : ℝ)) volume) :
    v =ᵐ[volume] 0 :=
  ae_eq_zero_of_isWeakStationaryNavierStokes3D_weighted_l92 hv hweak
    isAdmissibleWeight_const_one (by simpa only [mul_one] using hl92)

/-- **Galdi's $L^{9/2}$ theorem:** any classical stationary Navier–Stokes solution $(v, P)$ on
$\mathbb{R}^3$ with $v \in \dot{H}^1(\mathbb{R}^3; \mathbb{R}^3) \cap L^{9/2}(\mathbb{R}^3;
\mathbb{R}^3)$ satisfies $v \equiv 0$. -/
theorem liouville_of_isClassicalStationaryNavierStokes3D_l92
    {v : Vec3 → Vec3} {P : Vec3 → ℝ}
    (hcl : IncompressibleNavierStokes.IsClassicalStationaryNavierStokes3D v P)
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v)
    (hl92 : Integrable (fun x ↦ ‖v x‖ ^ (9 / 2 : ℝ)) volume) :
    v = 0 :=
  liouville_of_isClassicalStationaryNavierStokes3D_weighted_l92 hcl hv
    isAdmissibleWeight_const_one (by simpa only [mul_one] using hl92)

/-- **Power-logarithmic Liouville theorem:** for every $\beta \in (0, 1]$, any classical
stationary Navier–Stokes solution $(v, P)$ with $v \in \dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$ and
$\int_{\mathbb{R}^3} \|v\|^{9/2} [\log(2 + \|v\|^{-1})]^{-\beta}\,dx < +\infty$ vanishes
identically. -/
theorem liouville_of_isClassicalStationaryNavierStokes3D_omegaBeta
    {v : Vec3 → Vec3} {P : Vec3 → ℝ} {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    (hcl : IncompressibleNavierStokes.IsClassicalStationaryNavierStokes3D v P)
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v)
    (hw : Integrable (fun x ↦ ‖v x‖ ^ (9 / 2 : ℝ) * omegaBeta β ‖v x‖) volume) :
    v = 0 :=
  liouville_of_isClassicalStationaryNavierStokes3D_weighted_l92 hcl hv
    (isAdmissibleWeight_omegaBeta hβ₀ hβ₁) hw

/-- **Chae–Wolf logarithmic Liouville theorem:** any classical stationary Navier–Stokes solution
$(v, P)$ with $v \in \dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$ and
$\int_{\mathbb{R}^3} \|v\|^{9/2} [\log(2 + \|v\|^{-1})]^{-1}\,dx < +\infty$ vanishes
identically. -/
theorem liouville_of_isClassicalStationaryNavierStokes3D_chaeWolf
    {v : Vec3 → Vec3} {P : Vec3 → ℝ}
    (hcl : IncompressibleNavierStokes.IsClassicalStationaryNavierStokes3D v P)
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v)
    (hw : Integrable (fun x ↦ ‖v x‖ ^ (9 / 2 : ℝ) * chaeWolfWeight ‖v x‖) volume) :
    v = 0 :=
  liouville_of_isClassicalStationaryNavierStokes3D_weighted_l92 hcl hv
    isAdmissibleWeight_chaeWolfWeight hw

/-- **Iterated-logarithmic Liouville hierarchy:** for every integer $k \ge 1$, any classical
stationary Navier–Stokes solution $(v, P)$ with $v \in \dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$ and
$\int_{\mathbb{R}^3} \|v\|^{9/2} \omega_k(\|v\|)\,dx < +\infty$ vanishes identically. -/
theorem liouville_of_isClassicalStationaryNavierStokes3D_omegaNestedLog
    {v : Vec3 → Vec3} {P : Vec3 → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hcl : IncompressibleNavierStokes.IsClassicalStationaryNavierStokes3D v P)
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v)
    (hw : Integrable (fun x ↦ ‖v x‖ ^ (9 / 2 : ℝ) * omegaNestedLog k ‖v x‖) volume) :
    v = 0 :=
  liouville_of_isClassicalStationaryNavierStokes3D_weighted_l92 hcl hv
    (isAdmissibleWeight_omegaNestedLog hk) hw

/-- **Non-logarithmic dyadic Liouville theorem:** any classical stationary Navier–Stokes
solution $(v, P)$ with $v \in \dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$ and
$\int_{\mathbb{R}^3} \|v\|^{9/2} \omega_{\mathrm{dyadic}}(\|v\|)\,dx < +\infty$ vanishes
identically. -/
theorem liouville_of_isClassicalStationaryNavierStokes3D_omegaDyadic
    {v : Vec3 → Vec3} {P : Vec3 → ℝ}
    (hcl : IncompressibleNavierStokes.IsClassicalStationaryNavierStokes3D v P)
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v)
    (hw : Integrable (fun x ↦ ‖v x‖ ^ (9 / 2 : ℝ) * omegaDyadic ‖v x‖) volume) :
    v = 0 :=
  liouville_of_isClassicalStationaryNavierStokes3D_weighted_l92 hcl hv
    isAdmissibleWeight_omegaDyadic hw

/-- **Equivalence with Galdi's class under positive right limit:** whenever an admissible weight
$\omega$ satisfies $\lim_{t \to 0^+} \omega(t) = \ell > 0$, the weighted $L^{9/2}$ hypothesis for
$v \in \dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$ is equivalent to
$v \in L^{9/2}(\mathbb{R}^3; \mathbb{R}^3)$. -/
theorem weighted_l92_integrable_iff_of_tendsto_pos_vec3
    {v : Vec3 → Vec3} {ω : ℝ → ℝ}
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v)
    (hω : IsAdmissibleWeight ω) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (htend : Tendsto ω (𝓝[>] 0) (𝓝 ℓ)) :
    Integrable (fun x ↦ ‖v x‖ ^ (9 / 2 : ℝ) * ω ‖v x‖) volume ↔
      Integrable (fun x ↦ ‖v x‖ ^ (9 / 2 : ℝ)) volume :=
  weighted_l92_integrable_iff_of_tendsto_pos hω hℓ htend hv.memLp_six.aestronglyMeasurable

/-- Liouville corollary for the shifted arctangent weight $\omega_{\mathrm{arctan}}(t) =
2 + \arctan(t)$. -/
theorem liouville_of_isClassicalStationaryNavierStokes3D_omegaArctan
    {v : Vec3 → Vec3} {P : Vec3 → ℝ}
    (hcl : IncompressibleNavierStokes.IsClassicalStationaryNavierStokes3D v P)
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v)
    (hw : Integrable (fun x ↦ ‖v x‖ ^ (9 / 2 : ℝ) * omegaArctan ‖v x‖) volume) :
    v = 0 :=
  liouville_of_isClassicalStationaryNavierStokes3D_weighted_l92 hcl hv
    isAdmissibleWeight_omegaArctan hw

/-- Liouville corollary for the bounded rational weight $\omega_{\mathrm{rat}}(t) =
3 - (1 + t)^{-1}$. -/
theorem liouville_of_isClassicalStationaryNavierStokes3D_omegaRat
    {v : Vec3 → Vec3} {P : Vec3 → ℝ}
    (hcl : IncompressibleNavierStokes.IsClassicalStationaryNavierStokes3D v P)
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v)
    (hw : Integrable (fun x ↦ ‖v x‖ ^ (9 / 2 : ℝ) * omegaRat ‖v x‖) volume) :
    v = 0 :=
  liouville_of_isClassicalStationaryNavierStokes3D_weighted_l92 hcl hv
    isAdmissibleWeight_omegaRat hw

/-- Liouville corollary for the constant-tail truncated exponential weight
$\omega_{\mathrm{exp}}$. -/
theorem liouville_of_isClassicalStationaryNavierStokes3D_omegaTruncExp
    {v : Vec3 → Vec3} {P : Vec3 → ℝ}
    (hcl : IncompressibleNavierStokes.IsClassicalStationaryNavierStokes3D v P)
    (hv : IncompressibleNavierStokes.MemDotH1Vec3 v)
    (hw : Integrable (fun x ↦ ‖v x‖ ^ (9 / 2 : ℝ) * omegaTruncExp ‖v x‖) volume) :
    v = 0 :=
  liouville_of_isClassicalStationaryNavierStokes3D_weighted_l92 hcl hv
    isAdmissibleWeight_omegaTruncExp hw

/-! ### Conditional Stationary Liouville Problem, Strictness, Non-Vacuity, and Sharpness -/

/-- **Conditional stationary Liouville implication:** assuming the open three-dimensional
stationary Navier–Stokes Liouville conjecture `StationaryNavierStokesLiouvilleConjecture`, every
classical solution $(u, P)$ with $u \in \dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$ and
$u(x) \to 0$ as $\|x\| \to \infty$ vanishes identically. -/
theorem problem_1_1_conditional
    (hconj : IncompressibleNavierStokes.StationaryNavierStokesLiouvilleConjecture)
    {u : Vec3 → Vec3} {P : Vec3 → ℝ}
    (huP : IncompressibleNavierStokes.IsClassicalStationaryNavierStokes3D u P)
    (hH1 : IncompressibleNavierStokes.MemDotH1Vec3 u)
    (htend : Tendsto u (Filter.cocompact Vec3) (𝓝 0)) :
    u = 0 :=
  hconj.eq_zero huP hH1 htend

/-- **Strict inclusion of Galdi's class inside the Chae–Wolf weighted class:**
every unweighted $L^{9/2}(\mathbb{R}^3)$ field satisfies the Chae–Wolf weighted condition with an
explicit constant bound, whereas there exists a measurable vector field satisfying the Chae–Wolf
weighted condition whose unweighted $L^{9/2}$ integral diverges. -/
theorem weighted_l92_chaeWolf_strictly_weaker_than_l92 :
    (∀ {v : Vec3 → Vec3}, AEStronglyMeasurable v volume →
      Integrable (fun x ↦ ‖v x‖ ^ (9 / 2 : ℝ)) volume →
      Integrable (fun x ↦ ‖v x‖ ^ (9 / 2 : ℝ) * chaeWolfWeight ‖v x‖) volume ∧
        ∃ C : ℝ, 0 < C ∧
          ∫ x, ‖v x‖ ^ (9 / 2 : ℝ) * chaeWolfWeight ‖v x‖ ≤
            C * ∫ x, ‖v x‖ ^ (9 / 2 : ℝ)) ∧
    ∃ v : Vec3 → Vec3,
      AEStronglyMeasurable v volume ∧
      Integrable (fun x ↦ ‖v x‖ ^ (9 / 2 : ℝ) * chaeWolfWeight ‖v x‖) volume ∧
      ¬ Integrable (fun x ↦ ‖v x‖ ^ (9 / 2 : ℝ)) volume :=
  ⟨fun hv hint ↦ isAdmissibleWeight_chaeWolfWeight.integrable_weighted_of_integrable_rpow
      (by norm_num : (0 : ℝ) < 9 / 2) hv hint,
    exists_weighted_chaeWolf_integrable_not_l92⟩

/-- **Joint non-vacuity of the weighted Liouville hypotheses:** the trivial stationary
Navier–Stokes pair $(0, 0)$ and any admissible weight $\omega$ jointly satisfy all hypotheses of
`liouville_of_isClassicalStationaryNavierStokes3D_weighted_l92`. -/
theorem joint_nonvacuity_theorem1_1 {ω : ℝ → ℝ} (hω : IsAdmissibleWeight ω) :
    IncompressibleNavierStokes.IsClassicalStationaryNavierStokes3D 0 0 ∧
      IncompressibleNavierStokes.MemDotH1Vec3 0 ∧
      IsAdmissibleWeight ω ∧
      Integrable (fun x : Vec3 ↦ ‖(0 : Vec3 → Vec3) x‖ ^ (9 / 2 : ℝ) *
        ω ‖(0 : Vec3 → Vec3) x‖) volume := by
  refine ⟨IncompressibleNavierStokes.isClassicalStationaryNavierStokes3D_zero,
    IncompressibleNavierStokes.memDotH1Vec3_zero, hω, ?_⟩
  simp [Real.zero_rpow (by norm_num : (9 / 2 : ℝ) ≠ 0)]

/-- **Sharpness witness for the stationary Navier–Stokes PDE hypothesis:** the smooth compactly
supported nonzero divergence-free field `IncompressibleNavierStokes.solenoidalBump3D` lies in
$\dot{H}^1(\mathbb{R}^3; \mathbb{R}^3)$, vanishes at infinity, and satisfies the weighted
$L^{9/2}$ integrability hypothesis for every admissible weight $\omega$, yet is nonzero. -/
theorem sharpness_pde_hypothesis {ω : ℝ → ℝ} (hω : IsAdmissibleWeight ω) :
    IncompressibleNavierStokes.MemDotH1Vec3 IncompressibleNavierStokes.solenoidalBump3D ∧
      TauCeti.PDE.IsWeakDivergenceFreeOn volume ⊤ IncompressibleNavierStokes.solenoidalBump3D ∧
      Tendsto IncompressibleNavierStokes.solenoidalBump3D (Filter.cocompact Vec3) (𝓝 0) ∧
      Integrable (fun x ↦ ‖IncompressibleNavierStokes.solenoidalBump3D x‖ ^ (9 / 2 : ℝ) *
        ω ‖IncompressibleNavierStokes.solenoidalBump3D x‖) volume ∧
      IncompressibleNavierStokes.solenoidalBump3D ≠ 0 := by
  obtain ⟨hv, hne0, hw⟩ := integrable_solenoidalBump3D_weighted_l92 hω
  refine ⟨hv, IncompressibleNavierStokes.isWeakDivergenceFreeOn_solenoidalBump3D,
    IncompressibleNavierStokes.tendsto_solenoidalBump3D_cocompact, hw, fun h0 ↦ hne0 ?_⟩
  simp [h0]

/-- **Sharpness witness for the finite homogeneous energy hypothesis:** the linear planar Couette
shear flow `IncompressibleNavierStokes.shearFlow3D` is a nontrivial smooth classical stationary
Navier–Stokes solution on $\mathbb{R}^3$ that violates both $v \in \dot{H}^1(\mathbb{R}^3;
\mathbb{R}^3)$ and cocompact decay at infinity. -/
theorem sharpness_energy_hypothesis :
    IncompressibleNavierStokes.IsClassicalStationaryNavierStokes3D
        IncompressibleNavierStokes.shearFlow3D 0 ∧
      IncompressibleNavierStokes.shearFlow3D ≠ 0 ∧
      ¬ IncompressibleNavierStokes.MemDotH1Vec3 IncompressibleNavierStokes.shearFlow3D ∧
      ¬ Tendsto IncompressibleNavierStokes.shearFlow3D (Filter.cocompact Vec3) (𝓝 0) :=
  ⟨IncompressibleNavierStokes.isClassicalStationaryNavierStokes3D_shearFlow3D,
    IncompressibleNavierStokes.shearFlow3D_ne_zero,
    IncompressibleNavierStokes.not_memDotH1Vec3_shearFlow3D,
    IncompressibleNavierStokes.not_tendsto_shearFlow3D_cocompact⟩

end Papers.arxiv_2609_06013

end
