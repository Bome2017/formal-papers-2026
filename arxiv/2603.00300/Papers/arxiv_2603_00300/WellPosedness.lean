module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fei Cao, Xiaoqian Gong, Alexander Keimer,
   "Analysis of the long-term behavior of the "Bando--follow-the-leader'' car-following model",
   arXiv:2603.00300, https://arxiv.org/abs/2603.00300. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00300.Model
public import Papers.arxiv_2603_00300.FiniteHorizon

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Infinite-Horizon Well-Posedness and Equilibria of the Bando--FtL Model

This module formalizes Section 3 of the paper: uniform positive lower and finite upper bounds on
space headways over $[0, \infty)$ for two vehicles, uniform velocity and acceleration bounds,
inductive headway lower bounds for $N + 1$ vehicles (and the $N \to \infty$ extension), the
equivalent relative headway/velocity formulation, and existence and uniqueness of the equilibrium.

## Main declarations

* `quadMinHeadway` / `hMin`: explicit positive lower headway constants $\underline{h}(h_0)$ and
  $h_{\min}$ (Theorem 3.4, Remark 3.5).
* `twoVehicle_headway_ge_hMin_local` / `twoVehicle_headway_ge_hMin`: local and global-in-time
  uniform positive headway lower bounds (Theorem 3.4, Corollary 3.6).
* `quadMaxHeadway` / `hMax` / `twoVehicle_headway_le_hMax`: uniform upper headway bound on
  $[0, \infty)$ when $v_\ell(t) \in [v_{\min}, \bar{v}_{\max}]$ with $\bar{v}_{\max} < v_{\max}$
  (Theorem 3.7).
* `twoVehicle_vel_acc_bounds` / `twoVehicle_vel_ge_V_hMin`: uniform velocity and acceleration
  bounds on $[0, \infty)$ (Remark 3.8).
* `inductiveMinHeadway` / `bandoFtL_headway_ge_inductiveMinHeadway` /
  `infiniteVehicles_uniform_headway_bound`: $N + 1$-vehicle and infinite-vehicle uniform positive
  headway lower bounds (Assumption 3.9, Corollary 3.10, Remark 3.10a).
* `IsRelativeBandoFtLSol` / `isBandoFtLSol_iff_isRelativeBandoFtLSol`: relative headway/velocity
  system (Definition 3.12, Remark 3.12a).
* `IsRelativeEquilibrium` / `existsUnique_relativeEquilibrium` /
  `infiniteVehicles_relativeEquilibrium`: existence and uniqueness of the equilibrium
  $(h^*, 0) = (V^{-1}(v^*), 0)$ (Lemma 3.13, Remark 3.13a).

## Source correspondence

* `ex_article.tex`, `assum_initial_leading`, `assum_initial_following`, `theorem: h_min`,
  `rem_h_min`, `coro:cor1` (Section 3.1).
* `ex_article.tex`, `theorem: h_max`, `rem:uniform_bounds` (Section 3.1).
* `ex_article.tex`, `assum_N_cars_initial`, `cor_well_posed_N_cars`,
  `rem_well_posed_inifitely_cars` (Section 3.1).
* `ex_article.tex`, `assum_leading_const_v`, `system_dyn_new`, `def: equilibrium` (Section 3.2).

## Formalization notes

* In `theorem: h_min` / `coro:cor1` (`ex_article.tex:290-403`), the bound $h(t) \ge h_{\min}$
  holds globally when $h_0 \le V^{-1}(v_{\min})$; for general $h_0 > V^{-1}(v_{\min})$, the
  global lower bound is $\min\{h_{\min}, \underline{h}(V^{-1}(v_{\min}))\}$
  (`twoVehicle_headway_ge_hMin`).
* In `theorem: h_max` (`ex_article.tex:455-465`), when $h_0 < V^{-1}(\bar{v}_{\max})$, $h(t)$
  can exceed $h_{\max}$ (`twoVehicle_hMax_counterexample` in `Counterexamples.lean`), while
  $\max\{h_{\max}, \overline{h}(V^{-1}(\bar{v}_{\max}))\}$ holds globally
  (`twoVehicle_headway_le_hMax`).
* In `assum_N_cars_initial` / `cor_well_posed_N_cars` (`ex_article.tex:567-590`), Eq. (3.13)
  writes $A_{i,0}$ in place of $A_{i+1,0}$, and without the initial-headway chain condition
  $h_{i+1,0} \le h_{i,\min}$ ($h_{2,0} \le V^{-1}(v_{\min})$) a follower can drop below
  $h_{i,\min}$ (`bandoFtL_hMin_counterexample` in `Counterexamples.lean`);
  `bandoFtL_headway_ge_inductiveMinHeadway` proves both a general positive sequence $d_k > 0$
  and the exact formula $h_{k+2,\min}$ under the chain condition.
* In `rem_well_posed_inifitely_cars` (`ex_article.tex:591-602`), Eq. (3.16) omits `\min` before
  $\{\dots\}$, and `infiniteVehicles_uniform_headway_bound` proves the algebraic lower bound on
  `inductiveMinHeadway` (the chain hypothesis $h_{k+1,0} \le h_{k,\min}$ cannot hold for all
  $k$ when $h_{k,0} \ge \underline{h}_0 > 0$).
-/

public section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2603_00300

/-! ### Quadratic headway bounds and two-vehicle minimum headway (Theorem 3.4, Remark 3.5) -/

/-- Auxiliary coefficient $A_0(h_0) = -v_{\max} + \alpha h_0 - \beta / h_0$ from Eq. (3.4). -/
@[expose] noncomputable def headwayQuadCoeffMin (α β vMax h₀ : ℝ) : ℝ :=
  -vMax + α * h₀ - β / h₀

lemma headwayQuadCoeffMin_def (α β vMax h₀ : ℝ) :
    headwayQuadCoeffMin α β vMax h₀ = -vMax + α * h₀ - β / h₀ := rfl

/-- Positive root $\underline{h}(h_0) = \frac{A_0 + \sqrt{A_0^2 + 4\alpha\beta}}{2\alpha}$ of
$-\alpha h^2 + A_0 h + \beta = 0$ from Eq. (3.8). -/
@[expose] noncomputable def quadMinHeadway (α β vMax h₀ : ℝ) : ℝ :=
  let A₀ := headwayQuadCoeffMin α β vMax h₀
  (A₀ + Real.sqrt (A₀ ^ 2 + 4 * α * β)) / (2 * α)

lemma quadMinHeadway_def (α β vMax h₀ : ℝ) :
    quadMinHeadway α β vMax h₀ =
      (headwayQuadCoeffMin α β vMax h₀ +
        Real.sqrt (headwayQuadCoeffMin α β vMax h₀ ^ 2 + 4 * α * β)) / (2 * α) := rfl

/-- Uniform minimum headway constant
$h_{\min} = \min\left\{\frac{A_0 + \sqrt{A_0^2 + 4\alpha\beta}}{2\alpha}, h_0, h^*_{\min}\right\}$
from Eq. (3.4), where $h^*_{\min} = V^{-1}(v_{\min})$. -/
@[expose] noncomputable def hMin (α β vMax h₀ hStarMin : ℝ) : ℝ :=
  min (quadMinHeadway α β vMax h₀) (min h₀ hStarMin)

lemma hMin_def (α β vMax h₀ hStarMin : ℝ) :
    hMin α β vMax h₀ hStarMin = min (quadMinHeadway α β vMax h₀) (min h₀ hStarMin) := rfl

private lemma quad_root_pos {α β A : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    0 < (A + Real.sqrt (A ^ 2 + 4 * α * β)) / (2 * α) := by
  have hdisc : A ^ 2 < A ^ 2 + 4 * α * β := by nlinarith
  have hlt : |A| < Real.sqrt (A ^ 2 + 4 * α * β) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg A) hdisc
  have hnum : 0 < A + Real.sqrt (A ^ 2 + 4 * α * β) := by linarith [neg_le_abs A]
  exact div_pos hnum (by positivity)

private lemma quad_root_monotone {α β Ax Ay : ℝ} (hα : 0 < α) (hβ : 0 < β) (hA : Ax ≤ Ay) :
    (Ax + Real.sqrt (Ax ^ 2 + 4 * α * β)) / (2 * α) ≤
      (Ay + Real.sqrt (Ay ^ 2 + 4 * α * β)) / (2 * α) := by
  set Dx := Real.sqrt (Ax ^ 2 + 4 * α * β)
  set Dy := Real.sqrt (Ay ^ 2 + 4 * α * β)
  have hDx_pos : 0 < Dx := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg Ax])
  have hDy_pos : 0 < Dy := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg Ay])
  have hsum_x : 0 < Ax + Dx := by
    have := quad_root_pos (A := Ax) hα hβ
    rw [div_pos_iff] at this
    rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1
    · linarith
  have hsum_y : 0 < Ay + Dy := by
    have := quad_root_pos (A := Ay) hα hβ
    rw [div_pos_iff] at this
    rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1
    · linarith
  have hsq : Dy ^ 2 - Dx ^ 2 = (Ay - Ax) * (Ay + Ax) := by
    rw [Real.sq_sqrt (by nlinarith [sq_nonneg Ax]), Real.sq_sqrt (by nlinarith [sq_nonneg Ay])]
    ring
  have hnum_id : ((Ay + Dy) - (Ax + Dx)) * (Dy + Dx) =
      (Ay - Ax) * ((Ay + Dy) + (Ax + Dx)) := by
    calc ((Ay + Dy) - (Ax + Dx)) * (Dy + Dx)
        = (Ay - Ax) * (Dy + Dx) + (Dy ^ 2 - Dx ^ 2) := by ring
      _ = (Ay - Ax) * (Dy + Dx) + (Ay - Ax) * (Ay + Ax) := by rw [hsq]
      _ = (Ay - Ax) * ((Ay + Dy) + (Ax + Dx)) := by ring
  have hprod_nn : 0 ≤ ((Ay + Dy) - (Ax + Dx)) * (Dy + Dx) := by
    rw [hnum_id]
    exact mul_nonneg (sub_nonneg.mpr hA) (by linarith)
  have hnum_le : Ax + Dx ≤ Ay + Dy := by
    have : 0 ≤ (Ay + Dy) - (Ax + Dx) :=
      nonneg_of_mul_nonneg_left hprod_nn (add_pos hDy_pos hDx_pos)
    linarith
  exact div_le_div_of_nonneg_right hnum_le (by positivity)

lemma quadMinHeadway_pos {α β vMax h₀ : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    0 < quadMinHeadway α β vMax h₀ :=
  quad_root_pos hα hβ

/-- Algebraic bound $\underline{h}(h_0) \le h_0$ (Remark 3.5). -/
lemma quadMinHeadway_le_h0 {α β vMax h₀ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hvMax : 0 ≤ vMax)
    (hh₀ : 0 < h₀) :
    quadMinHeadway α β vMax h₀ ≤ h₀ := by
  dsimp [quadMinHeadway, headwayQuadCoeffMin]
  set A₀ := -vMax + α * h₀ - β / h₀
  have hsq_id : A₀ ^ 2 + 4 * α * β ≤ (vMax + α * h₀ + β / h₀) ^ 2 := by
    have hh₀_ne : h₀ ≠ 0 := hh₀.ne'
    have hdiff : (vMax + α * h₀ + β / h₀) ^ 2 - (A₀ ^ 2 + 4 * α * β) =
        4 * α * vMax * h₀ := by
      dsimp [A₀]
      field_simp
      ring
    have : 0 ≤ 4 * α * vMax * h₀ := by positivity
    linarith
  have hsqrt : Real.sqrt (A₀ ^ 2 + 4 * α * β) ≤ vMax + α * h₀ + β / h₀ := by
    calc Real.sqrt (A₀ ^ 2 + 4 * α * β)
        ≤ Real.sqrt ((vMax + α * h₀ + β / h₀) ^ 2) := Real.sqrt_le_sqrt hsq_id
      _ = vMax + α * h₀ + β / h₀ := Real.sqrt_sq (by positivity)
  rw [div_le_iff₀ (by positivity)]
  dsimp [A₀] at hsqrt ⊢
  linarith

/-- Monotonicity of $h_0 \mapsto \underline{h}(h_0)$ on $(0, \infty)$ (Remark 3.10a). -/
lemma quadMinHeadway_monotoneOn {α β vMax : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    MonotoneOn (quadMinHeadway α β vMax) (Ioi 0) := by
  intro x hx y hy hxy
  dsimp [quadMinHeadway]
  refine quad_root_monotone hα hβ ?_
  dsimp [headwayQuadCoeffMin]
  have hdiv : β / y ≤ β / x := div_le_div_of_nonneg_left hβ.le hx hxy
  nlinarith

/-- Nonnegativity of $-\alpha h^2 + A_0 h + \beta$ for $0 \le h \le \underline{h}(h_0)$. -/
lemma quadMinHeadway_quad_nonneg {α β vMax h₀ h : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hh0 : 0 ≤ h) (hh_le : h ≤ quadMinHeadway α β vMax h₀) :
    0 ≤ -α * h ^ 2 + headwayQuadCoeffMin α β vMax h₀ * h + β := by
  set A₀ := headwayQuadCoeffMin α β vMax h₀
  set D := Real.sqrt (A₀ ^ 2 + 4 * α * β)
  have hD_sq : D ^ 2 = A₀ ^ 2 + 4 * α * β := Real.sq_sqrt (by nlinarith [sq_nonneg A₀])
  have h1 : 2 * α * h - A₀ ≤ D := by
    have : h ≤ (A₀ + D) / (2 * α) := hh_le
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have h2 : -D ≤ 2 * α * h - A₀ := by
    have hA_le_D : A₀ ≤ D := by
      have hsq : A₀ ^ 2 ≤ A₀ ^ 2 + 4 * α * β := by nlinarith
      calc A₀ ≤ |A₀| := le_abs_self A₀
        _ = Real.sqrt (A₀ ^ 2) := (Real.sqrt_sq_eq_abs A₀).symm
        _ ≤ D := Real.sqrt_le_sqrt hsq
    have h2_nn : 0 ≤ 2 * α * h := by positivity
    linarith
  have habs : |2 * α * h - A₀| ≤ D := abs_le.mpr ⟨h2, h1⟩
  have hsq : (2 * α * h - A₀) ^ 2 ≤ D ^ 2 := by
    refine sq_le_sq.mpr ?_
    rwa [abs_of_nonneg (Real.sqrt_nonneg _)]
  nlinarith

lemma hMin_pos {α β vMax h₀ hStarMin : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hh₀ : 0 < h₀) (hhStar : 0 < hStarMin) :
    0 < hMin α β vMax h₀ hStarMin :=
  lt_min (quadMinHeadway_pos hα hβ) (lt_min hh₀ hhStar)

/-- Simplification $h_{\min} = \min\{\underline{h}(h_0), V^{-1}(v_{\min})\} \le h_0$
(Remark 3.5). -/
lemma hMin_eq_min_two {α β vMax h₀ hStarMin : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hvMax : 0 ≤ vMax) (hh₀ : 0 < h₀) :
    hMin α β vMax h₀ hStarMin = min (quadMinHeadway α β vMax h₀) hStarMin := by
  have hle := quadMinHeadway_le_h0 hα hβ hvMax hh₀
  dsimp [hMin]
  rw [← min_assoc, min_eq_left hle]

lemma hMin_le_h0 {α β vMax h₀ hStarMin : ℝ} :
    hMin α β vMax h₀ hStarMin ≤ h₀ :=
  le_trans (min_le_right _ _) (min_le_left _ _)

/-! ### Conservation-dissipation headway comparison identity (Eqs. 3.7 and 3.12) -/

private lemma hasDerivAt_vel_add_beta_div_sub_alpha_headway
    {α β l : ℝ} {V : OptimalVelocityFn} {vLead : ℝ → ℝ} {xLead₀ x₀ v₀ : ℝ}
    {xLead x v : ℝ → ℝ} (hsol : IsTwoVehicleSol α β l V vLead xLead₀ x₀ v₀ xLead x v)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ v s + β / headway l xLead x s - α * headway l xLead x s)
      (α * (V (headway l xLead x t) - vLead t)) t := by
  have h1 := (hasDerivAt_vel_add_beta_div_headway hsol ht).sub
    ((hsol.hasDerivAt_headway ht).const_mul α)
  convert h1 using 1
  ring

private lemma headway_integral_lower_ineq
    {α β l a b vMin : ℝ} {V : OptimalVelocityFn} {vLead : ℝ → ℝ} {xLead₀ x₀ v₀ : ℝ}
    {xLead x v : ℝ → ℝ} (hα : 0 < α) (ha : 0 ≤ a) (hab : a ≤ b)
    (hvLead : ∀ t : ℝ, 0 ≤ t → vLead t ∈ Icc vMin V.vMax)
    (hv_le_vMax : ∀ t : ℝ, 0 ≤ t → v t ≤ V.vMax)
    (hsol : IsTwoVehicleSol α β l V vLead xLead₀ x₀ v₀ xLead x v)
    (hh_le_star : ∀ s ∈ Icc a b, V (headway l xLead x s) ≤ vMin) :
    ∀ t ∈ Icc a b,
      -α * headway l xLead x t ^ 2 +
        headwayQuadCoeffMin α β V.vMax (headway l xLead x a) * headway l xLead x t + β ≤
      headway l xLead x t * (vLead t - v t) := by
  let ψ : ℝ → ℝ := fun s ↦ v s + β / headway l xLead x s - α * headway l xLead x s
  have hψ_deriv : ∀ s ∈ Icc a b,
      HasDerivAt ψ (α * (V (headway l xLead x s) - vLead s)) s :=
    fun s hs ↦ hasDerivAt_vel_add_beta_div_sub_alpha_headway hsol (le_trans ha hs.1)
  have hψ_anti : AntitoneOn ψ (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun s hs ↦ (hψ_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hψ_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ ?_)
    have hs_mem := interior_subset hs
    rw [(hψ_deriv s hs_mem).deriv]
    have h1 := hh_le_star s hs_mem
    have h2 := (hvLead s (le_trans ha hs_mem.1)).1
    nlinarith
  intro t ht
  have hψ_le : ψ t ≤ ψ a := hψ_anti ⟨le_rfl, hab⟩ ht ht.1
  dsimp [ψ] at hψ_le
  set ha_val := headway l xLead x a
  set ht_val := headway l xLead x t
  have hha_pos : 0 < ha_val := by
    simpa [ha_val, headway_apply] using hsol.headway_pos ha
  have hht_pos : 0 < ht_val := by
    simpa [ht_val, headway_apply] using hsol.headway_pos (le_trans ha ht.1)
  have hva_le : v a ≤ V.vMax := hv_le_vMax a ha
  have hvL_nonneg : 0 ≤ ht_val * vLead t := by
    have hv0_nn : 0 ≤ V 0 := V.nonneg le_rfl
    have hvL_min : vMin ≤ vLead t := (hvLead t (le_trans ha ht.1)).1
    have hV_a : V ha_val ≤ vMin := hh_le_star a ⟨le_rfl, hab⟩
    have hV_a_nn : 0 ≤ V ha_val := V.nonneg hha_pos.le
    exact mul_nonneg hht_pos.le (by linarith)
  have hvt_bound : v t + β / ht_val - α * ht_val ≤ V.vMax + β / ha_val - α * ha_val := by
    dsimp [ha_val, ht_val, headway_apply] at hψ_le ⊢
    linarith
  have hmul := mul_le_mul_of_nonneg_left hvt_bound hht_pos.le
  have hdiv_ht : ht_val * (β / ht_val) = β := mul_div_cancel₀ β hht_pos.ne'
  have h_lhs : ht_val * (v t + β / ht_val - α * ht_val) = ht_val * v t + β - α * ht_val ^ 2 := by
    linear_combination hdiv_ht
  have h_rhs : ht_val * (V.vMax + β / ha_val - α * ha_val) =
      -headwayQuadCoeffMin α β V.vMax ha_val * ht_val := by
    dsimp [headwayQuadCoeffMin]
    ring
  have h_expand : ht_val * (vLead t - v t) = ht_val * vLead t - ht_val * v t := by ring
  linarith

private lemma le_of_continuousOn_Ici_Ioc {f : ℝ → ℝ} {a τ c : ℝ}
    (hf : ContinuousOn f (Ici 0)) (ha0 : 0 ≤ a) (haτ : a < τ)
    (h_ioc : ∀ s ∈ Ioc a τ, f s ≤ c) :
    f a ≤ c := by
  have hlim : Tendsto f (𝓝[Ioo a τ] a) (𝓝 (f a)) :=
    (hf a ha0).tendsto.mono_left (nhdsWithin_mono a fun _ hs ↦ le_trans ha0 hs.1.le)
  have hne : NeBot (𝓝[Ioo a τ] a) :=
    mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ioo haτ.ne]; exact ⟨le_rfl, haτ.le⟩)
  exact le_of_tendsto hlim
    (eventually_nhdsWithin_of_forall fun u hu ↦ h_ioc u ⟨hu.1, hu.2.le⟩)

/-- Uniform positive headway lower bound on a small interval $[0, T]$ (Theorem 3.4), and on
$[0, \infty)$ whenever $h_0 \le V^{-1}(v_{\min})$. -/
theorem twoVehicle_headway_ge_hMin_local
    {α β l vMin : ℝ} {V : OptimalVelocityFn} {vLead : ℝ → ℝ} {xLead₀ x₀ v₀ : ℝ}
    {xLead x v : ℝ → ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hvMin_gt : V 0 < vMin) (hvMin_lt : vMin < V.vMax)
    (hvLead : ∀ t : ℝ, 0 ≤ t → vLead t ∈ Icc vMin V.vMax)
    (hv₀ : v₀ ∈ Icc 0 V.vMax) (hh₀ : 0 < xLead₀ - x₀ - l)
    (hsol : IsTwoVehicleSol α β l V vLead xLead₀ x₀ v₀ xLead x v) :
    (∃ T : ℝ, 0 < T ∧ ∀ t ∈ Icc (0 : ℝ) T,
      hMin α β V.vMax (xLead₀ - x₀ - l) (V.invVel vMin) ≤ headway l xLead x t) ∧
    (xLead₀ - x₀ - l ≤ V.invVel vMin → ∀ t : ℝ, 0 ≤ t →
      hMin α β V.vMax (xLead₀ - x₀ - l) (V.invVel vMin) ≤ headway l xLead x t) := by
  have hvMin_ico : vMin ∈ Ico (V 0) V.vMax := ⟨hvMin_gt.le, hvMin_lt⟩
  have hhStar_pos : 0 < V.invVel vMin := V.invVel_pos ⟨hvMin_gt, hvMin_lt⟩
  set h₀ := xLead₀ - x₀ - l
  set hStar := V.invVel vMin
  set h_min := hMin α β V.vMax h₀ hStar
  have hh_cont : ContinuousOn (headway l xLead x) (Ici 0) :=
    fun t ht ↦ (hsol.hasDerivAt_headway ht).continuousAt.continuousWithinAt
  have hh_zero : headway l xLead x 0 = h₀ := by
    simp [headway_apply, hsol.xLead_zero, hsol.x_zero, h₀]
  have hv_bound_all : ∀ t : ℝ, 0 ≤ t → v t ∈ Icc 0 V.vMax := by
    intro t ht
    have hvLead_icc : ∀ s ∈ Icc (0 : ℝ) (t + 1), vLead s ∈ Icc 0 V.vMax := by
      intro s hs
      have h1 := hvLead s hs.1
      exact ⟨le_trans (V.nonneg le_rfl) (le_trans hvMin_gt.le h1.1), h1.2⟩
    have h1 := (twoVehicle_apriori_bounds_on_Icc hα hβ le_rfl hvLead_icc hv₀.1 hh₀ hsol
      t ⟨ht, by linarith⟩).1
    rwa [max_eq_left hv₀.2] at h1
  have h_case_le : h₀ ≤ hStar → ∀ t : ℝ, 0 ≤ t → h_min ≤ headway l xLead x t := by
    intro hh₀_le τ hτ
    by_contra hlt
    push Not at hlt
    have hh_min_le_star : h_min ≤ hStar :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have hh_min_le_quad : h_min ≤ quadMinHeadway α β V.vMax h₀ := min_le_left _ _
    let S := {s ∈ Icc (0 : ℝ) τ | hStar ≤ headway l xLead x s}
    have h_from_start : ∀ a ∈ Icc (0 : ℝ) τ, h₀ ≤ headway l xLead x a →
        (∀ s ∈ Icc a τ, headway l xLead x s ≤ hStar) → False := by
      intro a ha hha_ge hs_le
      have hV_le : ∀ s ∈ Icc a τ, V (headway l xLead x s) ≤ vMin := by
        intro s hs
        have hpos : 0 < headway l xLead x s := by
          simpa [headway_apply] using hsol.headway_pos (le_trans ha.1 hs.1)
        calc V (headway l xLead x s) ≤ V hStar :=
              V.monotoneOn hpos.le hhStar_pos.le (hs_le s hs)
          _ = vMin := V.apply_invVel hvMin_ico
      have hbar : ∀ t ∈ Icc a τ, h_min ≤ headway l xLead x t := by
        refine barrier_ge_of_derivWithin_nonneg
          (f' := fun s ↦ vLead s - v s)
          (hh_cont.mono ((Icc_subset_Icc_left ha.1).trans Icc_subset_Ici_self))
          (le_trans hMin_le_h0 hha_ge) ?_
        intro s hs hlt_s
        have hs0 : 0 ≤ s := le_trans ha.1 hs.1.le
        refine ⟨(hsol.hasDerivAt_headway hs0).hasDerivWithinAt, ?_⟩
        have hht_pos : 0 < headway l xLead x s := by
          simpa [headway_apply] using hsol.headway_pos hs0
        have h_ineq := headway_integral_lower_ineq hα ha.1 ha.2 hvLead
          (fun u hu ↦ (hv_bound_all u hu).2) hsol hV_le s ⟨hs.1.le, hs.2⟩
        have hmono_A : headwayQuadCoeffMin α β V.vMax h₀ ≤
            headwayQuadCoeffMin α β V.vMax (headway l xLead x a) := by
          dsimp [headwayQuadCoeffMin, headway_apply]
          have hdiv : β / (xLead a - x a - l) ≤ β / h₀ :=
            div_le_div_of_nonneg_left hβ.le hh₀ hha_ge
          have hmul_a : α * h₀ ≤ α * (xLead a - x a - l) := mul_le_mul_of_nonneg_left hha_ge hα.le
          linarith
        have hquad := quadMinHeadway_quad_nonneg hα hβ hht_pos.le
          (le_trans hlt_s.le hh_min_le_quad)
        dsimp [headwayQuadCoeffMin, headway_apply] at h_ineq hmono_A hquad
        have hmul_M :
            (-V.vMax + α * h₀ - β / h₀) * (xLead s - x s - l) ≤
              (-V.vMax + α * (xLead a - x a - l) - β / (xLead a - x a - l)) *
                (xLead s - x s - l) :=
          mul_le_mul_of_nonneg_right hmono_A hht_pos.le
        have hprod_nn : 0 ≤ (xLead s - x s - l) * (vLead s - v s) := by linarith
        exact nonneg_of_mul_nonneg_right hprod_nn hht_pos
      linarith [hbar τ ⟨ha.2, le_rfl⟩]
    by_cases hS_empty : S = ∅
    · refine h_from_start 0 ⟨le_rfl, hτ⟩ (by rw [hh_zero]) fun s hs ↦ ?_
      by_contra hgt_s
      push Not at hgt_s
      have : s ∈ S := ⟨hs, hgt_s.le⟩
      rw [hS_empty] at this
      exact this
    · obtain ⟨w, hw⟩ := Set.nonempty_iff_ne_empty.mpr hS_empty
      have hS_ne : S.Nonempty := ⟨w, hw⟩
      have hS_bdd : BddAbove S := ⟨τ, fun _ hs ↦ hs.1.2⟩
      have hS_closed : IsClosed S := by
        have hS_eq : S = Icc 0 τ ∩ (Icc 0 τ ∩ headway l xLead x ⁻¹' Ici hStar) := by
          ext s; simp [S]
        rw [hS_eq]
        exact isClosed_Icc.inter
          ((hh_cont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc
            isClosed_Ici)
      let a := sSup S
      have ha_mem : a ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
      have ha_lt : a < τ := lt_of_le_of_ne ha_mem.1.2 fun h_eq ↦ by
        linarith [h_eq ▸ ha_mem.2, hh_min_le_star]
      have hs_lt : ∀ s ∈ Ioc a τ, headway l xLead x s < hStar := by
        intro s hs
        by_contra hge_s
        push Not at hge_s
        have : s ≤ a := le_csSup hS_bdd ⟨⟨le_trans ha_mem.1.1 hs.1.le, hs.2⟩, hge_s⟩
        linarith [hs.1]
      refine h_from_start a ha_mem.1 (le_trans hh₀_le ha_mem.2) fun s hs ↦ ?_
      rcases eq_or_lt_of_le hs.1 with rfl | hlt_a
      · exact le_of_continuousOn_Ici_Ioc hh_cont ha_mem.1.1 ha_lt
          fun u hu ↦ (hs_lt u hu).le
      · exact (hs_lt s ⟨hlt_a, hs.2⟩).le
  refine ⟨?_, h_case_le⟩
  rcases le_or_gt h₀ hStar with hh₀_le | hh₀_gt
  · exact ⟨1, zero_lt_one, fun t ht ↦ h_case_le hh₀_le t ht.1⟩
  · have hlim : Tendsto (headway l xLead x) (𝓝[Ici 0] 0) (𝓝 h₀) := by
      rw [← hh_zero]
      exact hh_cont 0 le_rfl
    have hev : ∀ᶠ t in 𝓝[Ici 0] 0, hStar < headway l xLead x t :=
      hlim.eventually (Ioi_mem_nhds hh₀_gt)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hball⟩ := hev
    refine ⟨δ / 2, half_pos hδ, fun t ht ↦ ?_⟩
    have hdist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      linarith [ht.2]
    have hgt := hball hdist ht.1
    exact le_trans (le_trans (min_le_right _ _) (min_le_right _ _)) hgt.le

/-- Global-in-time uniform positive lower bound on the follower's space headway over $[0, \infty)$
(Corollary 3.6). When $h_0 \le V^{-1}(v_{\min})$, the bound is $h_{\min}$; in general it is
$\min\{h_{\min}, \underline{h}(V^{-1}(v_{\min}))\} > 0$. -/
theorem twoVehicle_headway_ge_hMin
    {α β l vMin : ℝ} {V : OptimalVelocityFn} {vLead : ℝ → ℝ} {xLead₀ x₀ v₀ : ℝ}
    {xLead x v : ℝ → ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hvMin_gt : V 0 < vMin) (hvMin_lt : vMin < V.vMax)
    (hvLead : ∀ t : ℝ, 0 ≤ t → vLead t ∈ Icc vMin V.vMax)
    (hv₀ : v₀ ∈ Icc 0 V.vMax) (hh₀ : 0 < xLead₀ - x₀ - l)
    (hsol : IsTwoVehicleSol α β l V vLead xLead₀ x₀ v₀ xLead x v) :
    ∃ dMin : ℝ, 0 < dMin ∧
      dMin = min (hMin α β V.vMax (xLead₀ - x₀ - l) (V.invVel vMin))
        (quadMinHeadway α β V.vMax (V.invVel vMin)) ∧
      (xLead₀ - x₀ - l ≤ V.invVel vMin →
        dMin = hMin α β V.vMax (xLead₀ - x₀ - l) (V.invVel vMin)) ∧
      ∀ t : ℝ, 0 ≤ t → dMin ≤ headway l xLead x t := by
  set h₀ := xLead₀ - x₀ - l
  set hStar := V.invVel vMin
  have hhStar_pos : 0 < hStar := V.invVel_pos ⟨hvMin_gt, hvMin_lt⟩
  set dMin := min (hMin α β V.vMax h₀ hStar) (quadMinHeadway α β V.vMax hStar)
  have hdMin_pos : 0 < dMin :=
    lt_min (hMin_pos hα hβ hh₀ hhStar_pos) (quadMinHeadway_pos hα hβ)
  have hdMin_le_case : h₀ ≤ hStar → dMin = hMin α β V.vMax h₀ hStar := by
    intro hle
    dsimp [dMin]
    refine min_eq_left ?_
    exact le_trans (min_le_left _ _) (quadMinHeadway_monotoneOn hα hβ hh₀ hhStar_pos hle)
  refine ⟨dMin, hdMin_pos, rfl, hdMin_le_case, ?_⟩
  rcases le_or_gt h₀ hStar with hle | hgt
  · rw [hdMin_le_case hle]
    exact (twoVehicle_headway_ge_hMin_local hα hβ hvMin_gt hvMin_lt hvLead
      hv₀ hh₀ hsol).2 hle
  · intro τ hτ
    have hh_cont : ContinuousOn (headway l xLead x) (Ici 0) :=
      fun t ht ↦ (hsol.hasDerivAt_headway ht).continuousAt.continuousWithinAt
    have hh_zero : headway l xLead x 0 = h₀ := by
      simp [headway_apply, hsol.xLead_zero, hsol.x_zero, h₀]
    rcases le_or_gt hStar (headway l xLead x τ) with hτ_ge | hτ_lt
    · have hd_le_star : dMin ≤ hStar :=
        le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
      exact le_trans hd_le_star hτ_ge
    · let S := {s ∈ Icc (0 : ℝ) τ | hStar ≤ headway l xLead x s}
      have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, hτ⟩, by rw [hh_zero]; exact hgt.le⟩
      have hS_bdd : BddAbove S := ⟨τ, fun _ hs ↦ hs.1.2⟩
      have hS_closed : IsClosed S := by
        have hS_eq : S = Icc 0 τ ∩ (Icc 0 τ ∩ headway l xLead x ⁻¹' Ici hStar) := by
          ext s; simp [S]
        rw [hS_eq]
        exact isClosed_Icc.inter
          ((hh_cont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc
            isClosed_Ici)
      let a := sSup S
      have ha_mem : a ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
      have ha_lt : a < τ := lt_of_le_of_ne ha_mem.1.2 fun h_eq ↦ by
        linarith [h_eq ▸ ha_mem.2, hτ_lt]
      have hs_lt : ∀ s ∈ Ioc a τ, headway l xLead x s < hStar := by
        intro s hs
        by_contra hge_s
        push Not at hge_s
        have : s ≤ a := le_csSup hS_bdd ⟨⟨le_trans ha_mem.1.1 hs.1.le, hs.2⟩, hge_s⟩
        linarith [hs.1]
      have hha_eq : headway l xLead x a = hStar :=
        le_antisymm
          (le_of_continuousOn_Ici_Ioc hh_cont ha_mem.1.1 ha_lt fun u hu ↦ (hs_lt u hu).le)
          ha_mem.2
      have hv_bound_all : ∀ t : ℝ, 0 ≤ t → v t ≤ V.vMax := by
        intro t ht
        have hvLead_icc : ∀ s ∈ Icc (0 : ℝ) (t + 1), vLead s ∈ Icc 0 V.vMax := by
          intro s hs
          have h1 := hvLead s hs.1
          exact ⟨le_trans (V.nonneg le_rfl) (le_trans hvMin_gt.le h1.1), h1.2⟩
        have h1 := (twoVehicle_apriori_bounds_on_Icc hα hβ le_rfl hvLead_icc hv₀.1
          hh₀ hsol t ⟨ht, by linarith⟩).1.2
        rwa [max_eq_left hv₀.2] at h1
      have hV_le : ∀ s ∈ Icc a τ, V (headway l xLead x s) ≤ vMin := by
        intro s hs
        have hpos : 0 < headway l xLead x s := by
          simpa [headway_apply] using hsol.headway_pos (le_trans ha_mem.1.1 hs.1)
        have hs_le : headway l xLead x s ≤ hStar := by
          rcases eq_or_lt_of_le hs.1 with rfl | hlt_a
          · exact hha_eq.le
          · exact (hs_lt s ⟨hlt_a, hs.2⟩).le
        calc V (headway l xLead x s) ≤ V hStar := V.monotoneOn hpos.le hhStar_pos.le hs_le
          _ = vMin := V.apply_invVel ⟨hvMin_gt.le, hvMin_lt⟩
      have hdMin_le_a : dMin ≤ headway l xLead x a := by
        rw [hha_eq]
        exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
      have hbar : ∀ t ∈ Icc a τ, dMin ≤ headway l xLead x t := by
        refine barrier_ge_of_derivWithin_nonneg
          (f' := fun s ↦ vLead s - v s)
          (hh_cont.mono ((Icc_subset_Icc_left ha_mem.1.1).trans Icc_subset_Ici_self))
          hdMin_le_a ?_
        intro s hs hlt_s
        have hs0 : 0 ≤ s := le_trans ha_mem.1.1 hs.1.le
        refine ⟨(hsol.hasDerivAt_headway hs0).hasDerivWithinAt, ?_⟩
        have hht_pos : 0 < headway l xLead x s := by
          simpa [headway_apply] using hsol.headway_pos hs0
        have h_ineq := headway_integral_lower_ineq hα ha_mem.1.1 ha_mem.1.2 hvLead
          hv_bound_all hsol hV_le s ⟨hs.1.le, hs.2⟩
        rw [hha_eq] at h_ineq
        have hquad := quadMinHeadway_quad_nonneg hα hβ hht_pos.le
          (le_trans hlt_s.le (min_le_right _ _))
        have hprod_nn : 0 ≤ headway l xLead x s * (vLead s - v s) := by nlinarith
        exact nonneg_of_mul_nonneg_right hprod_nn hht_pos
      exact hbar τ ⟨ha_mem.1.2, le_rfl⟩

/-! ### Uniform upper headway bound (Theorem 3.7) -/

/-- Auxiliary coefficient $B_0(h_0) = \bar{v}_{\max} + \alpha h_0 - \beta / h_0$ from Eq. (3.10). -/
@[expose] noncomputable def headwayQuadCoeffMax (α β vBarMax h₀ : ℝ) : ℝ :=
  vBarMax + α * h₀ - β / h₀

lemma headwayQuadCoeffMax_def (α β vBarMax h₀ : ℝ) :
    headwayQuadCoeffMax α β vBarMax h₀ = vBarMax + α * h₀ - β / h₀ := rfl

/-- Positive root $\overline{h}(h_0) = \frac{B_0 + \sqrt{B_0^2 + 4\alpha\beta}}{2\alpha}$ of
$-\alpha h^2 + B_0 h + \beta = 0$ from Eq. (3.12a). -/
@[expose] noncomputable def quadMaxHeadway (α β vBarMax h₀ : ℝ) : ℝ :=
  let B₀ := headwayQuadCoeffMax α β vBarMax h₀
  (B₀ + Real.sqrt (B₀ ^ 2 + 4 * α * β)) / (2 * α)

lemma quadMaxHeadway_def (α β vBarMax h₀ : ℝ) :
    quadMaxHeadway α β vBarMax h₀ =
      (headwayQuadCoeffMax α β vBarMax h₀ +
        Real.sqrt (headwayQuadCoeffMax α β vBarMax h₀ ^ 2 + 4 * α * β)) / (2 * α) := rfl

/-- Uniform maximum headway constant
$h_{\max} = \max\left\{\frac{B_0 + \sqrt{B_0^2 + 4\alpha\beta}}{2\alpha}, h_0, h^*_{\max}\right\}$
from Eq. (3.9), where $h^*_{\max} = V^{-1}(\bar{v}_{\max})$. -/
@[expose] noncomputable def hMax (α β vBarMax h₀ hStarMax : ℝ) : ℝ :=
  max (quadMaxHeadway α β vBarMax h₀) (max h₀ hStarMax)

lemma hMax_def (α β vBarMax h₀ hStarMax : ℝ) :
    hMax α β vBarMax h₀ hStarMax = max (quadMaxHeadway α β vBarMax h₀) (max h₀ hStarMax) := rfl

lemma quadMaxHeadway_pos {α β vBarMax h₀ : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    0 < quadMaxHeadway α β vBarMax h₀ :=
  quad_root_pos hα hβ

/-- Algebraic bound $h_0 \le \overline{h}(h_0)$ (dual to Remark 3.5). -/
lemma h0_le_quadMaxHeadway {α β vBarMax h₀ : ℝ} (hα : 0 < α) (hvBar : 0 ≤ vBarMax)
    (hh₀ : 0 < h₀) :
    h₀ ≤ quadMaxHeadway α β vBarMax h₀ := by
  dsimp [quadMaxHeadway, headwayQuadCoeffMax]
  set B₀ := vBarMax + α * h₀ - β / h₀
  have hsq_id : (2 * α * h₀ - B₀) ^ 2 ≤ B₀ ^ 2 + 4 * α * β := by
    have hh₀_ne : h₀ ≠ 0 := hh₀.ne'
    have hdiff : (B₀ ^ 2 + 4 * α * β) - (2 * α * h₀ - B₀) ^ 2 = 4 * α * vBarMax * h₀ := by
      dsimp [B₀]
      field_simp
      ring
    have : 0 ≤ 4 * α * vBarMax * h₀ := by positivity
    linarith
  have hsqrt : 2 * α * h₀ - B₀ ≤ Real.sqrt (B₀ ^ 2 + 4 * α * β) := by
    calc 2 * α * h₀ - B₀ ≤ |2 * α * h₀ - B₀| := le_abs_self _
      _ = Real.sqrt ((2 * α * h₀ - B₀) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (B₀ ^ 2 + 4 * α * β) := Real.sqrt_le_sqrt hsq_id
  rw [le_div_iff₀ (by positivity)]
  linarith

lemma quadMaxHeadway_monotoneOn {α β vBarMax : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    MonotoneOn (quadMaxHeadway α β vBarMax) (Ioi 0) := by
  intro x hx y hy hxy
  dsimp [quadMaxHeadway]
  refine quad_root_monotone hα hβ ?_
  dsimp [headwayQuadCoeffMax]
  have hdiv : β / y ≤ β / x := div_le_div_of_nonneg_left hβ.le hx hxy
  nlinarith

/-- Nonpositivity of $-\alpha h^2 + B_0 h + \beta$ for $h \ge \overline{h}(h_0)$. -/
lemma quadMaxHeadway_quad_nonpos {α β vBarMax h₀ h : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hh_ge : quadMaxHeadway α β vBarMax h₀ ≤ h) :
    -α * h ^ 2 + headwayQuadCoeffMax α β vBarMax h₀ * h + β ≤ 0 := by
  set B₀ := headwayQuadCoeffMax α β vBarMax h₀
  set D := Real.sqrt (B₀ ^ 2 + 4 * α * β)
  have hD_sq : D ^ 2 = B₀ ^ 2 + 4 * α * β := Real.sq_sqrt (by nlinarith [sq_nonneg B₀])
  have h1 : D ≤ 2 * α * h - B₀ := by
    have : (B₀ + D) / (2 * α) ≤ h := hh_ge
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have hD_nn : 0 ≤ D := Real.sqrt_nonneg _
  have hsq : D ^ 2 ≤ (2 * α * h - B₀) ^ 2 := by nlinarith
  nlinarith

lemma hMax_pos {α β vBarMax h₀ hStarMax : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    0 < hMax α β vBarMax h₀ hStarMax :=
  lt_of_lt_of_le (quadMaxHeadway_pos hα hβ) (le_max_left _ _)

lemma h0_le_hMax {α β vBarMax h₀ hStarMax : ℝ} :
    h₀ ≤ hMax α β vBarMax h₀ hStarMax :=
  le_trans (le_max_left _ _) (le_max_right _ _)

private lemma headway_integral_upper_ineq
    {α β l a b vBarMax : ℝ} {V : OptimalVelocityFn} {vLead : ℝ → ℝ} {xLead₀ x₀ v₀ : ℝ}
    {xLead x v : ℝ → ℝ} (hα : 0 < α) (ha : 0 ≤ a) (hab : a ≤ b)
    (hvLead : ∀ t : ℝ, 0 ≤ t → vLead t ≤ vBarMax)
    (hsol : IsTwoVehicleSol α β l V vLead xLead₀ x₀ v₀ xLead x v)
    (hh_ge_star : ∀ s ∈ Icc a b, vBarMax ≤ V (headway l xLead x s)) :
    ∀ t ∈ Icc a b,
      headway l xLead x t * (vLead t - v t) ≤
      -α * headway l xLead x t ^ 2 +
        headwayQuadCoeffMax α β vBarMax (headway l xLead x a) * headway l xLead x t + β := by
  let ψ : ℝ → ℝ := fun s ↦ v s + β / headway l xLead x s - α * headway l xLead x s
  have hψ_deriv : ∀ s ∈ Icc a b,
      HasDerivAt ψ (α * (V (headway l xLead x s) - vLead s)) s :=
    fun s hs ↦ hasDerivAt_vel_add_beta_div_sub_alpha_headway hsol (le_trans ha hs.1)
  have hψ_mono : MonotoneOn ψ (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun s hs ↦ (hψ_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hψ_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ ?_)
    have hs_mem := interior_subset hs
    rw [(hψ_deriv s hs_mem).deriv]
    have h1 := hh_ge_star s hs_mem
    have h2 := hvLead s (le_trans ha hs_mem.1)
    nlinarith
  intro t ht
  have hψ_ge : ψ a ≤ ψ t := hψ_mono ⟨le_rfl, hab⟩ ht ht.1
  dsimp [ψ] at hψ_ge
  set ha_val := headway l xLead x a
  set ht_val := headway l xLead x t
  have hht_pos : 0 < ht_val := by
    simpa [ht_val, headway_apply] using hsol.headway_pos (le_trans ha ht.1)
  have hva_nn : 0 ≤ v a := hsol.vel_nonneg ha
  have hvL_le : vLead t ≤ vBarMax := hvLead t (le_trans ha ht.1)
  have hvL_mul : ht_val * vLead t ≤ vBarMax * ht_val := by
    have := mul_le_mul_of_nonneg_left hvL_le hht_pos.le
    linarith
  have hvt_bound : β / ha_val - α * ha_val ≤ v t + β / ht_val - α * ht_val := by
    dsimp [ha_val, ht_val, headway_apply] at hψ_ge ⊢
    linarith
  have hmul := mul_le_mul_of_nonneg_left hvt_bound hht_pos.le
  have hdiv_ht : ht_val * (β / ht_val) = β := mul_div_cancel₀ β hht_pos.ne'
  have h_rhs : ht_val * (v t + β / ht_val - α * ht_val) = ht_val * v t + β - α * ht_val ^ 2 := by
    linear_combination hdiv_ht
  have h_lhs : ht_val * (β / ha_val - α * ha_val) =
      (vBarMax - headwayQuadCoeffMax α β vBarMax ha_val) * ht_val := by
    dsimp [headwayQuadCoeffMax]
    ring
  have h_expand : ht_val * (vLead t - v t) = ht_val * vLead t - ht_val * v t := by ring
  linarith

/-- Uniform upper bound on the follower's space headway over $[0, \infty)$ (Theorem 3.7).
When $h_0 \ge V^{-1}(\bar{v}_{\max})$, the bound is $h_{\max}$ from Eq. (3.9); in general it is
$\max\{h_{\max}, \overline{h}(V^{-1}(\bar{v}_{\max}))\} < \infty$. -/
theorem twoVehicle_headway_le_hMax
    {α β l vMin vBarMax : ℝ} {V : OptimalVelocityFn} {vLead : ℝ → ℝ} {xLead₀ x₀ v₀ : ℝ}
    {xLead x v : ℝ → ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hvMin_gt : V 0 < vMin) (hvBar_ge : vMin ≤ vBarMax) (hvBar_lt : vBarMax < V.vMax)
    (hvLead : ∀ t : ℝ, 0 ≤ t → vLead t ∈ Icc vMin vBarMax)
    (hh₀ : 0 < xLead₀ - x₀ - l)
    (hsol : IsTwoVehicleSol α β l V vLead xLead₀ x₀ v₀ xLead x v) :
    ∃ dMax : ℝ, 0 < dMax ∧
      dMax = max (hMax α β vBarMax (xLead₀ - x₀ - l) (V.invVel vBarMax))
        (quadMaxHeadway α β vBarMax (V.invVel vBarMax)) ∧
      (V.invVel vBarMax ≤ xLead₀ - x₀ - l →
        dMax = hMax α β vBarMax (xLead₀ - x₀ - l) (V.invVel vBarMax)) ∧
      ∀ t : ℝ, 0 ≤ t → headway l xLead x t ≤ dMax := by
  have hvBar_ico : vBarMax ∈ Ico (V 0) V.vMax := ⟨le_trans hvMin_gt.le hvBar_ge, hvBar_lt⟩
  have hhStar_pos : 0 < V.invVel vBarMax :=
    V.invVel_pos ⟨lt_of_lt_of_le hvMin_gt hvBar_ge, hvBar_lt⟩
  set h₀ := xLead₀ - x₀ - l
  set hStar := V.invVel vBarMax
  set dMax := max (hMax α β vBarMax h₀ hStar) (quadMaxHeadway α β vBarMax hStar)
  have hdMax_pos : 0 < dMax := lt_of_lt_of_le (hMax_pos hα hβ) (le_max_left _ _)
  have hdMax_ge_case : hStar ≤ h₀ → dMax = hMax α β vBarMax h₀ hStar := by
    intro hge
    dsimp [dMax]
    refine max_eq_left ?_
    exact le_trans (quadMaxHeadway_monotoneOn hα hβ hhStar_pos hh₀ hge) (le_max_left _ _)
  refine ⟨dMax, hdMax_pos, rfl, hdMax_ge_case, ?_⟩
  have hh_cont : ContinuousOn (headway l xLead x) (Ici 0) :=
    fun t ht ↦ (hsol.hasDerivAt_headway ht).continuousAt.continuousWithinAt
  have hh_zero : headway l xLead x 0 = h₀ := by
    simp [headway_apply, hsol.xLead_zero, hsol.x_zero, h₀]
  have h_from_start : ∀ a τ : ℝ, 0 ≤ a → a ≤ τ → hStar ≤ headway l xLead x a →
      headway l xLead x a ≤ dMax →
      (headway l xLead x a = h₀ ∨ headway l xLead x a = hStar) →
      (∀ s ∈ Icc a τ, hStar ≤ headway l xLead x s) →
      headway l xLead x τ ≤ dMax := by
    intro a τ ha haτ hha_ge hha_le h_case hs_ge
    have hV_ge : ∀ s ∈ Icc a τ, vBarMax ≤ V (headway l xLead x s) := by
      intro s hs
      calc vBarMax = V hStar := (V.apply_invVel hvBar_ico).symm
        _ ≤ V (headway l xLead x s) := V.monotoneOn hhStar_pos.le
            (le_trans hhStar_pos.le (hs_ge s hs)) (hs_ge s hs)
    refine barrier_le_of_derivWithin_nonpos
      (f' := fun s ↦ vLead s - v s)
      (hh_cont.mono ((Icc_subset_Icc_left ha).trans Icc_subset_Ici_self))
      hha_le ?_ τ ⟨haτ, le_rfl⟩
    intro s hs hgt_s
    have hs0 : 0 ≤ s := le_trans ha hs.1.le
    refine ⟨(hsol.hasDerivAt_headway hs0).hasDerivWithinAt, ?_⟩
    have hht_pos : 0 < headway l xLead x s := by
      simpa [headway_apply] using hsol.headway_pos hs0
    have h_ineq := headway_integral_upper_ineq hα ha haτ
      (fun u hu ↦ (hvLead u hu).2) hsol hV_ge s ⟨hs.1.le, hs.2⟩
    have hquad_bound : quadMaxHeadway α β vBarMax (headway l xLead x a) ≤ headway l xLead x s := by
      have h_le_dMax : quadMaxHeadway α β vBarMax (headway l xLead x a) ≤ dMax := by
        rcases h_case with h_eq | h_eq
        · rw [h_eq]
          exact le_trans (le_max_left _ _) (le_max_left _ _)
        · rw [h_eq]
          exact le_max_right _ _
      exact le_trans h_le_dMax hgt_s.le
    have hquad := quadMaxHeadway_quad_nonpos hα hβ hquad_bound
    have hprod_np : headway l xLead x s * (vLead s - v s) ≤ 0 := by nlinarith
    exact nonpos_of_mul_nonpos_right hprod_np hht_pos
  intro τ hτ
  rcases le_or_gt (headway l xLead x τ) hStar with hτ_le | hτ_gt
  · have hstar_le_dMax : hStar ≤ dMax :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
    exact le_trans hτ_le hstar_le_dMax
  · let S := {s ∈ Icc (0 : ℝ) τ | headway l xLead x s ≤ hStar}
    by_cases hS_empty : S = ∅
    · refine h_from_start 0 τ le_rfl hτ ?_ ?_ (Or.inl hh_zero) fun s hs ↦ ?_
      · by_contra hlt_0
        push Not at hlt_0
        have : (0 : ℝ) ∈ S := ⟨⟨le_rfl, hτ⟩, hlt_0.le⟩
        rw [hS_empty] at this
        exact this
      · rw [hh_zero]
        exact le_trans h0_le_hMax (le_max_left _ _)
      · by_contra hlt_s
        push Not at hlt_s
        have : s ∈ S := ⟨hs, hlt_s.le⟩
        rw [hS_empty] at this
        exact this
    · obtain ⟨w, hw⟩ := Set.nonempty_iff_ne_empty.mpr hS_empty
      have hS_ne : S.Nonempty := ⟨w, hw⟩
      have hS_bdd : BddAbove S := ⟨τ, fun _ hs ↦ hs.1.2⟩
      have hS_closed : IsClosed S := by
        have hS_eq : S = Icc 0 τ ∩ (Icc 0 τ ∩ headway l xLead x ⁻¹' Iic hStar) := by
          ext s; simp [S]
        rw [hS_eq]
        exact isClosed_Icc.inter
          ((hh_cont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc
            isClosed_Iic)
      let a := sSup S
      have ha_mem : a ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
      have ha_lt : a < τ := lt_of_le_of_ne ha_mem.1.2 fun h_eq ↦ by
        linarith [h_eq ▸ ha_mem.2, hτ_gt]
      have hs_gt : ∀ s ∈ Ioc a τ, hStar < headway l xLead x s := by
        intro s hs
        by_contra hle_s
        push Not at hle_s
        have : s ≤ a := le_csSup hS_bdd ⟨⟨le_trans ha_mem.1.1 hs.1.le, hs.2⟩, hle_s⟩
        linarith [hs.1]
      have hha_eq : headway l xLead x a = hStar :=
        le_antisymm ha_mem.2
          (neg_le_neg_iff.mp (le_of_continuousOn_Ici_Ioc (f := fun s ↦ -headway l xLead x s)
            (c := -hStar) hh_cont.neg ha_mem.1.1 ha_lt fun u hu ↦ neg_le_neg (hs_gt u hu).le))
      have hstar_le_dMax : hStar ≤ dMax :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
      refine h_from_start a τ ha_mem.1.1 ha_mem.1.2 hha_eq.ge (hha_eq ▸ hstar_le_dMax)
        (Or.inr hha_eq) fun s hs ↦ ?_
      rcases eq_or_lt_of_le hs.1 with rfl | hlt_a
      · exact hha_eq.ge
      · exact (hs_gt s ⟨hlt_a, hs.2⟩).le

/-! ### Uniform velocity and acceleration bounds (Remark 3.8) -/

/-- Uniform velocity and acceleration bounds on $[0, \infty)$ (Remark 3.8, first display). -/
theorem twoVehicle_vel_acc_bounds
    {α β l dMin : ℝ} {V : OptimalVelocityFn} {vLead : ℝ → ℝ} {xLead₀ x₀ v₀ : ℝ}
    {xLead x v : ℝ → ℝ} (hα : 0 < α) (hβ : 0 < β) (hdMin : 0 < dMin)
    (hvLead : ∀ t : ℝ, 0 ≤ t → vLead t ∈ Icc 0 V.vMax)
    (hv₀ : v₀ ∈ Icc 0 V.vMax) (hh₀ : 0 < xLead₀ - x₀ - l)
    (hh_ge : ∀ t : ℝ, 0 ≤ t → dMin ≤ headway l xLead x t)
    (hsol : IsTwoVehicleSol α β l V vLead xLead₀ x₀ v₀ xLead x v) :
    ∀ t : ℝ, 0 ≤ t →
      v t ∈ Icc 0 V.vMax ∧
      |bandoAcc α β V (headway l xLead x t) (v t) (vLead t)| ≤
        α * V.vMax + β * V.vMax / dMin ^ 2 := by
  intro t ht
  have hv_icc : v t ∈ Icc 0 V.vMax := by
    have h1 := (twoVehicle_apriori_bounds_on_Icc hα hβ le_rfl
      (fun s hs ↦ hvLead s hs.1) hv₀.1 hh₀ hsol t ⟨ht, by linarith⟩).1
    rwa [max_eq_left hv₀.2] at h1
  refine ⟨hv_icc, ?_⟩
  have hht : dMin ≤ headway l xLead x t := hh_ge t ht
  have hht_pos : 0 < headway l xLead x t := lt_of_lt_of_le hdMin hht
  have hvL := hvLead t ht
  have hV0 := V.nonneg hht_pos.le
  have hV := V.le_vMax hht_pos.le
  simp only [bandoAcc_apply]
  have ha1 : |α * (V (headway l xLead x t) - v t)| ≤ α * V.vMax := by
    rw [abs_mul, abs_of_pos hα]
    exact mul_le_mul_of_nonneg_left
      (abs_le.mpr ⟨by linarith [hV0, hv_icc.2], by linarith [hV, hv_icc.1]⟩) hα.le
  have ha2 : |β * ((vLead t - v t) / headway l xLead x t ^ 2)| ≤ β * V.vMax / dMin ^ 2 := by
    rw [abs_mul, abs_of_pos hβ, abs_div, abs_of_pos (sq_pos_of_pos hht_pos)]
    have hnum : |vLead t - v t| ≤ V.vMax :=
      abs_le.mpr ⟨by linarith [hvL.1, hv_icc.2], by linarith [hvL.2, hv_icc.1]⟩
    have hden : dMin ^ 2 ≤ headway l xLead x t ^ 2 := by nlinarith
    have hdiv : |vLead t - v t| / headway l xLead x t ^ 2 ≤ V.vMax / dMin ^ 2 :=
      div_le_div₀ V.vMax_pos.le hnum (sq_pos_of_pos hdMin) hden
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hdiv hβ.le
  exact (abs_add_le _ _).trans (add_le_add ha1 ha2)

/-- Lower velocity invariance $v(t) \ge V(d_{\min})$ whenever $v(0) \ge V(d_{\min})$ and
$V(d_{\min}) \le v_{\min} \le v_\ell(t)$ (Remark 3.8, Eq. (3.11)). -/
theorem twoVehicle_vel_ge_V_hMin
    {α β l vMin dMin : ℝ} {V : OptimalVelocityFn} {vLead : ℝ → ℝ} {xLead₀ x₀ v₀ : ℝ}
    {xLead x v : ℝ → ℝ} (hα : 0 < α) (hβ : 0 < β) (hdMin : 0 < dMin)
    (hvMin_le : V dMin ≤ vMin)
    (hvLead : ∀ t : ℝ, 0 ≤ t → vMin ≤ vLead t)
    (hv₀ : V dMin ≤ v₀)
    (hh_ge : ∀ t : ℝ, 0 ≤ t → dMin ≤ headway l xLead x t)
    (hsol : IsTwoVehicleSol α β l V vLead xLead₀ x₀ v₀ xLead x v) :
    ∀ t : ℝ, 0 ≤ t → V dMin ≤ v t := by
  refine barrier_ge_of_hasDerivAt_nonneg
    (f' := fun s ↦ bandoAcc α β V (xLead s - x s - l) (v s) (vLead s))
    (fun s hs ↦ (hsol.hasDerivAt_v hs).continuousAt.continuousWithinAt)
    (by rw [hsol.v_zero]; exact hv₀) ?_
  intro s hs hlt
  refine ⟨hsol.hasDerivAt_v hs.le, ?_⟩
  simp only [bandoAcc_apply]
  have hht : dMin ≤ xLead s - x s - l := by
    simpa [headway_apply] using hh_ge s hs.le
  have hht_pos : 0 < xLead s - x s - l := lt_of_lt_of_le hdMin hht
  have hV_mono : V dMin ≤ V (xLead s - x s - l) := V.monotoneOn hdMin.le hht_pos.le hht
  have hvL := hvLead s hs.le
  have h1 : 0 ≤ α * (V (xLead s - x s - l) - v s) := by nlinarith
  have h2 : 0 ≤ β * ((vLead s - v s) / (xLead s - x s - l) ^ 2) := by
    have : 0 ≤ (vLead s - v s) / (xLead s - x s - l) ^ 2 :=
      div_nonneg (by linarith) (sq_nonneg _)
    nlinarith
  linarith

/-! ### $N + 1$-vehicle and infinite-vehicle uniform headway bounds (Assumption 3.9,
Corollary 3.10, Remark 3.10a) -/

/-- Recursive sequence of positive headway lower bounds $\{h_{k+2,\min}\}_{0 \le k < N}$
from Assumption 3.9, Eq. (3.13), indexed by follower index $k \in \mathbb{N}$ (corresponding
to vehicle $i = k + 2$). -/
@[expose] noncomputable def inductiveMinHeadway (α β vMax hStarMin : ℝ) (h₀ : ℕ → ℝ) : ℕ → ℝ
  | 0 => hMin α β vMax (h₀ 0) hStarMin
  | k + 1 => min (quadMinHeadway α β vMax (h₀ (k + 1))) (inductiveMinHeadway α β vMax hStarMin h₀ k)

lemma inductiveMinHeadway_zero (α β vMax hStarMin : ℝ) (h₀ : ℕ → ℝ) :
    inductiveMinHeadway α β vMax hStarMin h₀ 0 = hMin α β vMax (h₀ 0) hStarMin := rfl

lemma inductiveMinHeadway_succ (α β vMax hStarMin : ℝ) (h₀ : ℕ → ℝ) (k : ℕ) :
    inductiveMinHeadway α β vMax hStarMin h₀ (k + 1) =
      min (quadMinHeadway α β vMax (h₀ (k + 1)))
        (inductiveMinHeadway α β vMax hStarMin h₀ k) := rfl

lemma inductiveMinHeadway_pos {α β vMax hStarMin : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hhStar : 0 < hStarMin) {h₀ : ℕ → ℝ} (hh₀ : ∀ k : ℕ, 0 < h₀ k) (k : ℕ) :
    0 < inductiveMinHeadway α β vMax hStarMin h₀ k := by
  induction k with
  | zero => exact hMin_pos hα hβ (hh₀ 0) hhStar
  | succ k ih => exact lt_min (quadMinHeadway_pos hα hβ) ih

lemma inductiveMinHeadway_antitone {α β vMax hStarMin : ℝ} {h₀ : ℕ → ℝ} :
    Antitone (inductiveMinHeadway α β vMax hStarMin h₀) :=
  antitone_nat_of_succ_le fun _ ↦ min_le_right _ _

lemma inductiveMinHeadway_le_hStarMin {α β vMax hStarMin : ℝ} {h₀ : ℕ → ℝ} (k : ℕ) :
    inductiveMinHeadway α β vMax hStarMin h₀ k ≤ hStarMin := by
  induction k with
  | zero => exact le_trans (min_le_right _ _) (min_le_right _ _)
  | succ k ih => exact le_trans (min_le_right _ _) ih

private noncomputable def extendRayLin (f : ℝ → ℝ) (y₀ dy₀ : ℝ) (t : ℝ) : ℝ :=
  if t < 0 then y₀ + dy₀ * t else f t

private lemma extendRayLin_hasDerivAt {f f' : ℝ → ℝ} {y₀ : ℝ}
    (hf_zero : f 0 = y₀)
    (hf_deriv : ∀ {t : ℝ}, 0 ≤ t → HasDerivWithinAt f (f' t) (Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (extendRayLin f y₀ (f' 0)) (f' t) t := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · have h_right : HasDerivWithinAt (extendRayLin f y₀ (f' 0)) (f' 0) (Ici 0) 0 := by
      refine (hf_deriv le_rfl).congr (fun s hs ↦ ?_) ?_
      · dsimp [extendRayLin]
        split_ifs with hlt
        · exact absurd hs (not_le.mpr hlt)
        · rfl
      · dsimp [extendRayLin]
        split_ifs with hlt
        · linarith
        · rfl
    have h_left : HasDerivWithinAt (extendRayLin f y₀ (f' 0)) (f' 0) (Iic 0) 0 := by
      have hlin : HasDerivAt (fun s : ℝ ↦ y₀ + f' 0 * s) (f' 0) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (f' 0)).const_add y₀
      refine hlin.hasDerivWithinAt.congr (fun s hs ↦ ?_) ?_
      · dsimp [extendRayLin]
        split_ifs with hlt
        · rfl
        · have hs0 : s = 0 := le_antisymm hs (not_lt.mp hlt)
          rw [hs0, hf_zero, mul_zero, add_zero]
      · dsimp [extendRayLin]
        split_ifs with hlt
        · linarith
        · rw [hf_zero, mul_zero, add_zero]
    have hunion := h_left.union h_right
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
  · have hev : extendRayLin f y₀ (f' 0) =ᶠ[𝓝 t] f := by
      filter_upwards [Ioi_mem_nhds hpos] with s hs
      dsimp [extendRayLin]
      split_ifs with hlt
      · linarith [show (0 : ℝ) < s from hs]
      · rfl
    have hwd : HasDerivWithinAt f (f' t) (Ici 0) t := hf_deriv ht
    have hda : HasDerivAt f (f' t) t := hwd.hasDerivAt (Ici_mem_nhds hpos)
    exact hda.congr_of_eventuallyEq hev

private lemma isBandoFtLSol_pair_to_twoVehicleSol
    {N : ℕ} {α β l : ℝ} {V : OptimalVelocityFn} {vLead : ℝ → ℝ}
    {x₀ v₀ : Fin (N + 1) → ℝ} {x v : Fin (N + 1) → ℝ → ℝ}
    (hvLead_cont : ContinuousOn vLead (Ici 0))
    (hsol_all : ∀ T : ℝ, 0 < T → IsBandoFtLSol α β l V T vLead x₀ v₀ x v)
    (k : ℕ) (hk : k < N) :
    let i : Fin (N + 1) := ⟨k, Nat.lt_succ_of_lt hk⟩
    let j : Fin (N + 1) := ⟨k + 1, Nat.succ_lt_succ hk⟩
    let vLeadEff := extendRayLin (v i) (v i 0) 0
    let xLeadEff := extendRayLin (x i) (x₀ i) (v i 0)
    let xEff := extendRayLin (x j) (x₀ j) (v j 0)
    let vEff := extendRayLin (v j) (v₀ j)
      (bandoAcc α β V (x i 0 - x j 0 - l) (v j 0) (v i 0))
    IsTwoVehicleSol α β l V vLeadEff (x₀ i) (x₀ j) (v₀ j) xLeadEff xEff vEff := by
  intro i j vLeadEff xLeadEff xEff vEff
  have hv_cont_all : ∀ (m : Fin (N + 1)) (T : ℝ), 0 < T → ContinuousOn (v m) (Icc 0 T) := by
    intro m T hT
    have hsol := hsol_all T hT
    refine Fin.cases ?_ (fun r ↦ ?_) m
    · refine (hvLead_cont.mono Icc_subset_Ici_self).congr fun s hs ↦ ?_
      exact hsol.leader_vel s hs
    · have hprim := intervalIntegral.continuousOn_primitive_interval'
        (a := (0 : ℝ)) (b₁ := 0) (b₂ := T) (hsol.acc_integrable r.1 r.2) left_mem_uIcc
      rw [uIcc_of_le hT.le] at hprim
      refine ((continuousOn_const (c := v₀ r.succ)).add hprim).congr fun s hs ↦ ?_
      exact hsol.vel_eq r.1 r.2 s hs
  have hx_zero : ∀ m : Fin (N + 1), x m 0 = x₀ m := by
    intro m
    have := (hsol_all 1 zero_lt_one).pos_eq m 0 ⟨le_rfl, zero_le_one⟩
    simpa using this
  have hv_zero_follower : ∀ (r : ℕ) (hr : r < N),
      v ⟨r + 1, Nat.succ_lt_succ hr⟩ 0 = v₀ ⟨r + 1, Nat.succ_lt_succ hr⟩ := by
    intro r hr
    have := (hsol_all 1 zero_lt_one).vel_eq r hr 0 ⟨le_rfl, zero_le_one⟩
    simpa using this
  have hx_within : ∀ (m : Fin (N + 1)) {t : ℝ}, 0 ≤ t →
      HasDerivWithinAt (x m) (v m t) (Ici 0) t := by
    intro m t ht
    have hT : 0 < t + 2 := by linarith
    have hsol := hsol_all (t + 2) hT
    have hcont := hv_cont_all m (t + 2) hT
    let vExt : ℝ → ℝ := fun s ↦ v m (max 0 (min (t + 2) s))
    have hvExt_cont : Continuous vExt := by
      refine hcont.comp_continuous (continuous_const.sup (continuous_const.inf continuous_id))
        fun s ↦ ⟨le_max_left _ _, max_le hT.le (min_le_left _ _)⟩
    have hvExt_eq : ∀ s ∈ Icc (0 : ℝ) (t + 2), vExt s = v m s := by
      intro s hs
      dsimp [vExt]
      rw [min_eq_right hs.2, max_eq_right hs.1]
    have hftc := intervalIntegral.integral_hasDerivAt_right
      (hvExt_cont.intervalIntegrable 0 t)
      (hvExt_cont.stronglyMeasurableAtFilter volume (𝓝 t))
      hvExt_cont.continuousAt
    have hcongr : EqOn (x m) (fun u ↦ x₀ m + ∫ s in (0 : ℝ)..u, vExt s) (Icc 0 (t + 2)) := by
      intro u hu
      rw [hsol.pos_eq m u hu]
      congr 1
      exact intervalIntegral.integral_congr fun s hs ↦
        (hvExt_eq s (uIcc_subset_Icc ⟨le_rfl, hT.le⟩ hu hs)).symm
    have hwd := ((hftc.const_add (x₀ m)).hasDerivWithinAt (s := Icc 0 (t + 2))).congr
      hcongr (hcongr ⟨ht, by linarith⟩)
    rw [hvExt_eq t ⟨ht, by linarith⟩] at hwd
    have hmem_nhds : Icc (0 : ℝ) (t + 2) ∈ 𝓝[Ici (0 : ℝ)] t :=
      mem_nhdsWithin.mpr ⟨Iio (t + 2), isOpen_Iio, lt_add_of_pos_right t zero_lt_two,
        fun z hz ↦ ⟨hz.2, hz.1.le⟩⟩
    exact hwd.mono_of_mem_nhdsWithin hmem_nhds
  have hv_within : ∀ (r : ℕ) (hr : r < N) {t : ℝ}, 0 ≤ t →
      HasDerivWithinAt (v ⟨r + 1, Nat.succ_lt_succ hr⟩)
        (bandoAcc α β V
          (x ⟨r, Nat.lt_succ_of_lt hr⟩ t - x ⟨r + 1, Nat.succ_lt_succ hr⟩ t - l)
          (v ⟨r + 1, Nat.succ_lt_succ hr⟩ t) (v ⟨r, Nat.lt_succ_of_lt hr⟩ t)) (Ici 0) t := by
    intro r hr t ht
    have hT : 0 < t + 2 := by linarith
    have hsol := hsol_all (t + 2) hT
    let acc : ℝ → ℝ := fun s ↦ bandoAcc α β V
      (x ⟨r, Nat.lt_succ_of_lt hr⟩ s - x ⟨r + 1, Nat.succ_lt_succ hr⟩ s - l)
      (v ⟨r + 1, Nat.succ_lt_succ hr⟩ s) (v ⟨r, Nat.lt_succ_of_lt hr⟩ s)
    have hacc_cont : ContinuousOn acc (Icc 0 (t + 2)) := by
      simp only [acc, bandoAcc_apply]
      have hx1 : ContinuousOn (x ⟨r, Nat.lt_succ_of_lt hr⟩) (Icc 0 (t + 2)) :=
        fun s hs ↦ ((hx_within ⟨r, Nat.lt_succ_of_lt hr⟩ hs.1).mono
          Icc_subset_Ici_self).continuousWithinAt
      have hx2 : ContinuousOn (x ⟨r + 1, Nat.succ_lt_succ hr⟩) (Icc 0 (t + 2)) :=
        fun s hs ↦ ((hx_within ⟨r + 1, Nat.succ_lt_succ hr⟩ hs.1).mono
          Icc_subset_Ici_self).continuousWithinAt
      have hh_c : ContinuousOn (fun s ↦
          x ⟨r, Nat.lt_succ_of_lt hr⟩ s - x ⟨r + 1, Nat.succ_lt_succ hr⟩ s - l) (Icc 0 (t + 2)) :=
        (hx1.sub hx2).sub continuousOn_const
      have hV_c : ContinuousOn (fun s ↦
          V (x ⟨r, Nat.lt_succ_of_lt hr⟩ s - x ⟨r + 1, Nat.succ_lt_succ hr⟩ s - l))
          (Icc 0 (t + 2)) :=
        V.continuousOn.comp hh_c fun s hs ↦ (hsol.headway_pos r hr s hs).le
      have hden_ne : ∀ s ∈ Icc (0 : ℝ) (t + 2),
          (x ⟨r, Nat.lt_succ_of_lt hr⟩ s - x ⟨r + 1, Nat.succ_lt_succ hr⟩ s - l) ^ 2 ≠ 0 :=
        fun s hs ↦ pow_ne_zero 2 (hsol.headway_pos r hr s hs).ne'
      exact (continuousOn_const.mul (hV_c.sub (hv_cont_all _ (t + 2) hT))).add
        (continuousOn_const.mul (((hv_cont_all _ (t + 2) hT).sub
          (hv_cont_all _ (t + 2) hT)).div (hh_c.pow 2) hden_ne))
    let accExt : ℝ → ℝ := fun s ↦ acc (max 0 (min (t + 2) s))
    have haccExt_cont : Continuous accExt := by
      refine hacc_cont.comp_continuous (continuous_const.sup (continuous_const.inf continuous_id))
        fun s ↦ ⟨le_max_left _ _, max_le hT.le (min_le_left _ _)⟩
    have haccExt_eq : ∀ s ∈ Icc (0 : ℝ) (t + 2), accExt s = acc s := by
      intro s hs
      dsimp [accExt]
      rw [min_eq_right hs.2, max_eq_right hs.1]
    have hftc := intervalIntegral.integral_hasDerivAt_right
      (haccExt_cont.intervalIntegrable 0 t)
      (haccExt_cont.stronglyMeasurableAtFilter volume (𝓝 t))
      haccExt_cont.continuousAt
    have hcongr : EqOn (v ⟨r + 1, Nat.succ_lt_succ hr⟩)
        (fun u ↦ v₀ ⟨r + 1, Nat.succ_lt_succ hr⟩ + ∫ s in (0 : ℝ)..u, accExt s)
        (Icc 0 (t + 2)) := by
      intro u hu
      rw [hsol.vel_eq r hr u hu]
      congr 1
      exact intervalIntegral.integral_congr fun s hs ↦
        (haccExt_eq s (uIcc_subset_Icc ⟨le_rfl, hT.le⟩ hu hs)).symm
    have hwd := ((hftc.const_add (v₀ ⟨r + 1, Nat.succ_lt_succ hr⟩)).hasDerivWithinAt
      (s := Icc 0 (t + 2))).congr hcongr (hcongr ⟨ht, by linarith⟩)
    rw [haccExt_eq t ⟨ht, by linarith⟩] at hwd
    have hmem_nhds : Icc (0 : ℝ) (t + 2) ∈ 𝓝[Ici (0 : ℝ)] t :=
      mem_nhdsWithin.mpr ⟨Iio (t + 2), isOpen_Iio, lt_add_of_pos_right t zero_lt_two,
        fun z hz ↦ ⟨hz.2, hz.1.le⟩⟩
    exact hwd.mono_of_mem_nhdsWithin hmem_nhds
  have h_ext_eq : ∀ (g : ℝ → ℝ) (y₀ dy₀ : ℝ) {s : ℝ}, 0 ≤ s → extendRayLin g y₀ dy₀ s = g s := by
    intro g y₀ dy₀ s hs
    dsimp [extendRayLin]
    split_ifs with hlt
    · linarith
    · rfl
  refine
    { xLead_zero := by
        dsimp [xLeadEff]
        rw [h_ext_eq _ _ _ le_rfl, hx_zero i]
      hasDerivAt_xLead := fun {t} ht ↦ by
        dsimp [xLeadEff, vLeadEff]
        have hda := extendRayLin_hasDerivAt (hx_zero i) (fun {s} hs ↦ hx_within i hs) ht
        rwa [h_ext_eq _ _ _ ht]
      x_zero := by
        dsimp [xEff]
        rw [h_ext_eq _ _ _ le_rfl, hx_zero j]
      v_zero := by
        dsimp [vEff]
        rw [h_ext_eq _ _ _ le_rfl, hv_zero_follower k hk]
      vel_nonneg := fun {t} ht ↦ by
        dsimp [vEff]
        rw [h_ext_eq _ _ _ ht]
        exact (hsol_all (t + 1) (by linarith)).vel_nonneg j t ⟨ht, by linarith⟩
      headway_pos := fun {t} ht ↦ by
        dsimp [xLeadEff, xEff]
        rw [h_ext_eq _ _ _ ht, h_ext_eq _ _ _ ht]
        exact (hsol_all (t + 1) (by linarith)).headway_pos k hk t ⟨ht, by linarith⟩
      hasDerivAt_x := fun {t} ht ↦ by
        dsimp [xEff, vEff]
        have hda := extendRayLin_hasDerivAt (hx_zero j) (fun {s} hs ↦ hx_within j hs) ht
        rwa [h_ext_eq _ _ _ ht]
      hasDerivAt_v := fun {t} ht ↦ by
        dsimp [vEff, xLeadEff, xEff, vLeadEff]
        have hda := extendRayLin_hasDerivAt (hv_zero_follower k hk)
          (fun {s} hs ↦ hv_within k hk hs) ht
        simp only [h_ext_eq _ _ _ ht]
        exact hda }

/-- Global-in-time existence of a classical two-vehicle Bando--FtL solution `IsTwoVehicleSol` on
$[0, \infty)$ for any continuous leader velocity $v_\ell : [0, \infty) \to [0, v_{\max}]$ and
admissible initial datum $(x_{\ell,0}, x_0, v_0)$. -/
theorem exists_global_twoVehicleSol
    {α β l : ℝ} {V : OptimalVelocityFn} {vLead : ℝ → ℝ} {xLead₀ x₀ v₀ : ℝ}
    (hα : 0 < α) (hβ : 0 < β)
    (hvLead_cont : ContinuousOn vLead (Ici 0))
    (hvLead : ∀ t : ℝ, 0 ≤ t → vLead t ∈ Icc 0 V.vMax)
    (hv₀ : 0 ≤ v₀) (hh₀ : 0 < xLead₀ - x₀ - l) :
    ∃ xLead x v : ℝ → ℝ, IsTwoVehicleSol α β l V vLead xLead₀ x₀ v₀ xLead x v := by
  let xInit : Fin 2 → ℝ := ![xLead₀, x₀]
  let vInit : Fin 2 → ℝ := ![vLead 0, v₀]
  have hvInit : ∀ i : Fin 2, 0 ≤ vInit i := fun i ↦ by
    fin_cases i
    · exact (hvLead 0 le_rfl).1
    · exact hv₀
  have hhInit : ∀ (k : ℕ) (hk : k < 1),
      0 < xInit ⟨k, Nat.lt_succ_of_lt hk⟩ - xInit ⟨k + 1, Nat.succ_lt_succ hk⟩ - l := by
    intro k hk
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    exact hh₀
  obtain ⟨x, v, hsol_all⟩ :=
    exists_global_bandoFtLSol (N := 1) hα hβ hvLead_cont hvLead hvInit hhInit
  have htw := isBandoFtLSol_pair_to_twoVehicleSol hvLead_cont hsol_all 0 zero_lt_one
  have hvLead_eq : ∀ {t : ℝ}, 0 ≤ t → extendRayLin (v 0) (v 0 0) 0 t = vLead t := by
    intro t ht
    have hext : extendRayLin (v 0) (v 0 0) 0 t = v 0 t := by
      dsimp [extendRayLin]
      split_ifs with hlt
      · linarith
      · rfl
    rw [hext]
    exact (hsol_all (t + 1) (by linarith)).leader_vel t ⟨ht, by linarith⟩
  exact ⟨_, _, _,
    { xLead_zero := htw.xLead_zero
      hasDerivAt_xLead := fun {t} ht ↦ by rw [← hvLead_eq ht]; exact htw.hasDerivAt_xLead ht
      x_zero := htw.x_zero
      v_zero := htw.v_zero
      vel_nonneg := htw.vel_nonneg
      headway_pos := htw.headway_pos
      hasDerivAt_x := htw.hasDerivAt_x
      hasDerivAt_v := fun {t} ht ↦ by rw [← hvLead_eq ht]; exact htw.hasDerivAt_v ht }⟩

/-- Uniform positive headway lower bound for all $N$ followers in the $N + 1$-vehicle Bando-FtL
system over $[0, \infty)$ (Corollary 3.10). When each initial headway does not exceed the
preceding equilibrium headway, the exact recursive lower bound $h_{k+2,\min}$ from Eq. (3.13)
persists for all $t \ge 0$; for general positive initial headways, a uniform positive lower
bound $d_{k+2,\min} > 0$ persists for all $t \ge 0$. -/
theorem bandoFtL_headway_ge_inductiveMinHeadway
    {N : ℕ} {α β l vMin : ℝ} {V : OptimalVelocityFn} {vLead : ℝ → ℝ}
    {x₀ v₀ : Fin (N + 1) → ℝ} {x v : Fin (N + 1) → ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hvMin_gt : V 0 < vMin) (hvMin_lt : vMin < V.vMax)
    (hvLead_cont : ContinuousOn vLead (Ici 0))
    (hvLead : ∀ t : ℝ, 0 ≤ t → vLead t ∈ Icc vMin V.vMax)
    (hh₀_pos : ∀ (k : ℕ) (hk : k < N),
      0 < x₀ ⟨k, Nat.lt_succ_of_lt hk⟩ - x₀ ⟨k + 1, Nat.succ_lt_succ hk⟩ - l)
    (hsol_all : ∀ T : ℝ, 0 < T → IsBandoFtLSol α β l V T vLead x₀ v₀ x v)
    (hInit : ∀ (k : ℕ) (hk : k < N),
      let hSeq : ℕ → ℝ := fun j ↦
        if hj : j < N then x₀ ⟨j, Nat.lt_succ_of_lt hj⟩ - x₀ ⟨j + 1, Nat.succ_lt_succ hj⟩ - l
        else 1
      v₀ ⟨k + 1, Nat.succ_lt_succ hk⟩ ∈
        Icc (V (inductiveMinHeadway α β V.vMax (V.invVel vMin) hSeq k)) V.vMax) :
    let hSeq : ℕ → ℝ := fun j ↦
      if hj : j < N then x₀ ⟨j, Nat.lt_succ_of_lt hj⟩ - x₀ ⟨j + 1, Nat.succ_lt_succ hj⟩ - l
      else 1
    (∃ dSeq : ℕ → ℝ, ∀ (k : ℕ) (hk : k < N), 0 < dSeq k ∧
      dSeq k ≤ inductiveMinHeadway α β V.vMax (V.invVel vMin) hSeq k ∧
      (∀ t : ℝ, 0 ≤ t →
        dSeq k ≤ x ⟨k, Nat.lt_succ_of_lt hk⟩ t - x ⟨k + 1, Nat.succ_lt_succ hk⟩ t - l ∧
        v ⟨k + 1, Nat.succ_lt_succ hk⟩ t ∈ Icc (V (dSeq k)) V.vMax)) ∧
    ((∀ (k : ℕ), k < N →
        hSeq k ≤ Nat.rec (V.invVel vMin)
          (fun j _ ↦ inductiveMinHeadway α β V.vMax (V.invVel vMin) hSeq j) k) →
      ∀ (k : ℕ) (hk : k < N) (t : ℝ), 0 ≤ t →
        inductiveMinHeadway α β V.vMax (V.invVel vMin) hSeq k ≤
          x ⟨k, Nat.lt_succ_of_lt hk⟩ t - x ⟨k + 1, Nat.succ_lt_succ hk⟩ t - l ∧
        v ⟨k + 1, Nat.succ_lt_succ hk⟩ t ∈
          Icc (V (inductiveMinHeadway α β V.vMax (V.invVel vMin) hSeq k)) V.vMax) := by
  intro hSeq
  have hhStar_pos : 0 < V.invVel vMin := V.invVel_pos ⟨hvMin_gt, hvMin_lt⟩
  have hSeq_pos : ∀ k : ℕ, 0 < hSeq k := by
    intro k
    dsimp [hSeq]
    split_ifs
    · exact hh₀_pos k ‹k < N›
    · exact zero_lt_one
  let dSeq : ℕ → ℝ := Nat.rec
    (min (hMin α β V.vMax (hSeq 0) (V.invVel vMin))
      (quadMinHeadway α β V.vMax (V.invVel vMin)))
    (fun k dPrev ↦ min (hMin α β V.vMax (hSeq (k + 1)) dPrev) (quadMinHeadway α β V.vMax dPrev))
  have hdSeq_pos : ∀ k : ℕ, 0 < dSeq k := by
    intro k
    induction k with
    | zero => exact lt_min (hMin_pos hα hβ (hSeq_pos 0) hhStar_pos) (quadMinHeadway_pos hα hβ)
    | succ k ih => exact lt_min (hMin_pos hα hβ (hSeq_pos (k + 1)) ih) (quadMinHeadway_pos hα hβ)
  have hdSeq_le_ind : ∀ k : ℕ, dSeq k ≤ inductiveMinHeadway α β V.vMax (V.invVel vMin) hSeq k := by
    intro k
    induction k with
    | zero => exact min_le_left _ _
    | succ k ih =>
      dsimp [dSeq, inductiveMinHeadway, hMin]
      have h1 : min (quadMinHeadway α β V.vMax (hSeq (k + 1))) (min (hSeq (k + 1)) (dSeq k)) ≤
          min (quadMinHeadway α β V.vMax (hSeq (k + 1)))
            (inductiveMinHeadway α β V.vMax (V.invVel vMin) hSeq k) :=
        min_le_min le_rfl (le_trans (min_le_right _ _) ih)
      exact le_trans (min_le_left _ _) h1
  have hdSeq_le_star : ∀ k : ℕ, dSeq k ≤ V.invVel vMin :=
    fun k ↦ le_trans (hdSeq_le_ind k) (inductiveMinHeadway_le_hStarMin k)
  have hdSeq_anti : ∀ k : ℕ, dSeq (k + 1) ≤ dSeq k := by
    intro k
    change min (hMin α β V.vMax (hSeq (k + 1)) (dSeq k)) (quadMinHeadway α β V.vMax (dSeq k)) ≤
      dSeq k
    dsimp [hMin]
    exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have h_ext_eq : ∀ (g : ℝ → ℝ) (y₀ dy₀ : ℝ) {s : ℝ}, 0 ≤ s → extendRayLin g y₀ dy₀ s = g s := by
    intro g y₀ dy₀ s hs
    dsimp [extendRayLin]
    split_ifs with hlt
    · linarith
    · rfl
  have h_step : ∀ (k : ℕ) (hk : k < N),
      dSeq k ≤ x ⟨k, Nat.lt_succ_of_lt hk⟩ 0 - x ⟨k + 1, Nat.succ_lt_succ hk⟩ 0 - l ∧
      ∀ t : ℝ, 0 ≤ t →
        dSeq k ≤ x ⟨k, Nat.lt_succ_of_lt hk⟩ t - x ⟨k + 1, Nat.succ_lt_succ hk⟩ t - l ∧
        v ⟨k + 1, Nat.succ_lt_succ hk⟩ t ∈ Icc (V (dSeq k)) V.vMax := by
    intro k
    induction k with
    | zero =>
      intro hk
      have htw := isBandoFtLSol_pair_to_twoVehicleSol hvLead_cont hsol_all 0 hk
      have hv0_mem : v₀ ⟨1, Nat.succ_lt_succ hk⟩ ∈ Icc 0 V.vMax := by
        have h1 := hInit 0 hk
        have hV0 : 0 ≤ V (inductiveMinHeadway α β V.vMax (V.invVel vMin) hSeq 0) :=
          V.nonneg (inductiveMinHeadway_pos hα hβ hhStar_pos hSeq_pos 0).le
        exact ⟨le_trans hV0 h1.1, h1.2⟩
      have hvLead_eff : ∀ t : ℝ, 0 ≤ t → extendRayLin (v 0) (v 0 0) 0 t ∈ Icc vMin V.vMax := by
        intro t ht
        rw [h_ext_eq _ _ _ ht,
          (hsol_all (t + 1) (by linarith)).leader_vel t ⟨ht, by linarith⟩]
        exact hvLead t ht
      obtain ⟨dMin, _, hdMin_eq, _, hh_ge⟩ :=
        twoVehicle_headway_ge_hMin hα hβ hvMin_gt hvMin_lt hvLead_eff
          hv0_mem (hh₀_pos 0 hk) htw
      have hd0_eq : dSeq 0 = dMin := by
        rw [hdMin_eq]
        dsimp [dSeq, hSeq]
        split_ifs
        rfl
      have hh_ge' : ∀ t : ℝ, 0 ≤ t →
          dSeq 0 ≤ x ⟨0, Nat.lt_succ_of_lt hk⟩ t - x ⟨1, Nat.succ_lt_succ hk⟩ t - l := by
        intro t ht
        have := hh_ge t ht
        rw [← hd0_eq, headway_apply, h_ext_eq _ _ _ ht, h_ext_eq _ _ _ ht] at this
        exact this
      have hv_ge' : ∀ t : ℝ, 0 ≤ t → V (dSeq 0) ≤ v ⟨1, Nat.succ_lt_succ hk⟩ t := by
        have hv0_ge : V (dSeq 0) ≤ v₀ ⟨1, Nat.succ_lt_succ hk⟩ := by
          have h1 := (hInit 0 hk).1
          have hmono := V.monotoneOn (hdSeq_pos 0).le
            (inductiveMinHeadway_pos hα hβ hhStar_pos hSeq_pos 0).le (hdSeq_le_ind 0)
          exact le_trans hmono h1
        have hvMin_le : V (dSeq 0) ≤ vMin := by
          calc V (dSeq 0) ≤ V (V.invVel vMin) :=
                V.monotoneOn (hdSeq_pos 0).le hhStar_pos.le (hdSeq_le_star 0)
            _ = vMin := V.apply_invVel ⟨hvMin_gt.le, hvMin_lt⟩
        have hvg := twoVehicle_vel_ge_V_hMin hα hβ (hdSeq_pos 0) hvMin_le
          (fun t ht ↦ (hvLead_eff t ht).1) hv0_ge
          (fun t ht ↦ by
            rw [headway_apply, h_ext_eq _ _ _ ht, h_ext_eq _ _ _ ht]
            exact hh_ge' t ht) htw
        intro t ht
        simpa [h_ext_eq _ _ _ ht] using hvg t ht
      have hv_le' : ∀ t : ℝ, 0 ≤ t → v ⟨1, Nat.succ_lt_succ hk⟩ t ≤ V.vMax := by
        intro t ht
        have hvb := (twoVehicle_vel_acc_bounds hα hβ (hdSeq_pos 0)
          (fun s hs ↦ ⟨le_trans (V.nonneg le_rfl) (le_trans hvMin_gt.le (hvLead_eff s hs).1),
            (hvLead_eff s hs).2⟩) hv0_mem (hh₀_pos 0 hk)
          (fun s hs ↦ by
            rw [headway_apply, h_ext_eq _ _ _ hs, h_ext_eq _ _ _ hs]
            exact hh_ge' s hs) htw t ht).1.2
        simpa [h_ext_eq _ _ _ ht] using hvb
      exact ⟨hh_ge' 0 le_rfl, fun t ht ↦ ⟨hh_ge' t ht, ⟨hv_ge' t ht, hv_le' t ht⟩⟩⟩
    | succ k ih =>
      intro hk
      have hk_prev : k < N := Nat.lt_of_succ_lt hk
      obtain ⟨_, h_prev⟩ := ih hk_prev
      have htw_prev := isBandoFtLSol_pair_to_twoVehicleSol hvLead_cont hsol_all k hk_prev
      have htw := isBandoFtLSol_pair_to_twoVehicleSol hvLead_cont hsol_all (k + 1) hk
      let vMin' := V (dSeq k)
      have hvMin'_gt : V 0 < vMin' := V.strictMonoOn le_rfl (hdSeq_pos k).le (hdSeq_pos k)
      have hvMin'_lt : vMin' < V.vMax := by
        calc V (dSeq k) ≤ V (V.invVel vMin) :=
              V.monotoneOn (hdSeq_pos k).le hhStar_pos.le (hdSeq_le_star k)
          _ = vMin := V.apply_invVel ⟨hvMin_gt.le, hvMin_lt⟩
          _ < V.vMax := hvMin_lt
      have hvLead'_mem : ∀ t : ℝ, 0 ≤ t →
          extendRayLin (v ⟨k + 1, Nat.succ_lt_succ hk_prev⟩)
            (v ⟨k + 1, Nat.succ_lt_succ hk_prev⟩ 0) 0 t ∈ Icc vMin' V.vMax := by
        intro t ht
        rw [h_ext_eq _ _ _ ht]
        exact (h_prev t ht).2
      have hv0_mem : v₀ ⟨k + 2, Nat.succ_lt_succ hk⟩ ∈ Icc 0 V.vMax := by
        have h1 := hInit (k + 1) hk
        have hV0 : 0 ≤ V (inductiveMinHeadway α β V.vMax (V.invVel vMin) hSeq (k + 1)) :=
          V.nonneg (inductiveMinHeadway_pos hα hβ hhStar_pos hSeq_pos (k + 1)).le
        exact ⟨le_trans hV0 h1.1, h1.2⟩
      obtain ⟨dMin', _, hdMin'_eq, _, hh_ge⟩ :=
        twoVehicle_headway_ge_hMin hα hβ hvMin'_gt hvMin'_lt hvLead'_mem
          hv0_mem (hh₀_pos (k + 1) hk) htw
      have hinv'_eq : V.invVel vMin' = dSeq k :=
        V.invVel_apply (hdSeq_pos k).le hvMin'_lt
      have hd_succ_eq : dSeq (k + 1) = dMin' := by
        rw [hdMin'_eq, hinv'_eq]
        dsimp [dSeq, hSeq]
        split_ifs
        all_goals rfl
      have hh_ge' : ∀ t : ℝ, 0 ≤ t →
          dSeq (k + 1) ≤
            x ⟨k + 1, Nat.lt_succ_of_lt hk⟩ t - x ⟨k + 2, Nat.succ_lt_succ hk⟩ t - l := by
        intro t ht
        have := hh_ge t ht
        rw [← hd_succ_eq, headway_apply, h_ext_eq _ _ _ ht, h_ext_eq _ _ _ ht] at this
        exact this
      have hv_ge' : ∀ t : ℝ, 0 ≤ t →
          V (dSeq (k + 1)) ≤ v ⟨k + 2, Nat.succ_lt_succ hk⟩ t := by
        have hv0_ge : V (dSeq (k + 1)) ≤ v₀ ⟨k + 2, Nat.succ_lt_succ hk⟩ := by
          have h1 := (hInit (k + 1) hk).1
          have hmono := V.monotoneOn (hdSeq_pos (k + 1)).le
            (inductiveMinHeadway_pos hα hβ hhStar_pos hSeq_pos (k + 1)).le (hdSeq_le_ind (k + 1))
          exact le_trans hmono h1
        have hvMin'_le : V (dSeq (k + 1)) ≤ vMin' :=
          V.monotoneOn (hdSeq_pos (k + 1)).le (hdSeq_pos k).le (hdSeq_anti k)
        have hvg := twoVehicle_vel_ge_V_hMin hα hβ (hdSeq_pos (k + 1)) hvMin'_le
          (fun t ht ↦ (hvLead'_mem t ht).1) hv0_ge
          (fun t ht ↦ by
            rw [headway_apply, h_ext_eq _ _ _ ht, h_ext_eq _ _ _ ht]
            exact hh_ge' t ht) htw
        intro t ht
        simpa [h_ext_eq _ _ _ ht] using hvg t ht
      have hv_le' : ∀ t : ℝ, 0 ≤ t → v ⟨k + 2, Nat.succ_lt_succ hk⟩ t ≤ V.vMax := by
        intro t ht
        have hvb := (twoVehicle_vel_acc_bounds hα hβ (hdSeq_pos (k + 1))
          (fun s hs ↦ ⟨le_trans (V.nonneg le_rfl) (le_trans hvMin'_gt.le (hvLead'_mem s hs).1),
            (hvLead'_mem s hs).2⟩) hv0_mem (hh₀_pos (k + 1) hk)
          (fun s hs ↦ by
            rw [headway_apply, h_ext_eq _ _ _ hs, h_ext_eq _ _ _ hs]
            exact hh_ge' s hs) htw t ht).1.2
        simpa [h_ext_eq _ _ _ ht] using hvb
      exact ⟨hh_ge' 0 le_rfl, fun t ht ↦ ⟨hh_ge' t ht, ⟨hv_ge' t ht, hv_le' t ht⟩⟩⟩
  refine ⟨⟨dSeq, fun k hk ↦ ⟨hdSeq_pos k, hdSeq_le_ind k, (h_step k hk).2⟩⟩, ?_⟩
  intro h_le_chain
  have hd_eq_ind : ∀ (k : ℕ) (hk : k < N),
      dSeq k = inductiveMinHeadway α β V.vMax (V.invVel vMin) hSeq k := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 := h_le_chain 0 hk
      dsimp [dSeq, inductiveMinHeadway]
      exact min_eq_left (le_trans (min_le_left _ _)
        (quadMinHeadway_monotoneOn hα hβ (hSeq_pos 0) hhStar_pos h0))
    | succ k ih =>
      intro hk
      have hk_prev : k < N := Nat.lt_of_succ_lt hk
      have h_ih := ih hk_prev
      have h_sk := h_le_chain (k + 1) hk
      change min (hMin α β V.vMax (hSeq (k + 1)) (dSeq k)) (quadMinHeadway α β V.vMax (dSeq k)) =
        min (quadMinHeadway α β V.vMax (hSeq (k + 1)))
          (inductiveMinHeadway α β V.vMax (V.invVel vMin) hSeq k)
      rw [h_ih]
      dsimp [hMin]
      have hk_pos := inductiveMinHeadway_pos (vMax := V.vMax) hα hβ hhStar_pos hSeq_pos k
      have hq_le := quadMinHeadway_monotoneOn (vMax := V.vMax) hα hβ (hSeq_pos (k + 1))
        hk_pos h_sk
      have hq_le_hsk := quadMinHeadway_le_h0 hα hβ V.vMax_pos.le (hSeq_pos (k + 1))
      refine le_antisymm ?_ ?_
      · exact le_min (le_trans (min_le_left _ _) (min_le_left _ _))
          (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
      · refine le_min (le_min (min_le_left _ _) ?_) (le_trans (min_le_left _ _) hq_le)
        exact le_min (le_trans (min_le_left _ _) hq_le_hsk) (min_le_right _ _)
  intro k hk t ht
  rw [← hd_eq_ind k hk]
  exact (h_step k hk).2 t ht

/-- Uniform positive headway lower bound for infinitely many vehicles when initial space headways
satisfy $h_{i,0} \ge \underline{h}_0 > 0$ uniformly in $i$ (Remark 3.10a, Eqs. (3.15)–(3.16)). -/
theorem infiniteVehicles_uniform_headway_bound
    {α β vMax hStarMin hBar₀ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hvMax : 0 ≤ vMax)
    (hhStar : 0 < hStarMin) (hhBar₀ : 0 < hBar₀)
    {h₀ : ℕ → ℝ} (hh₀_ge : ∀ k : ℕ, hBar₀ ≤ h₀ k) (k : ℕ) :
    0 < min (quadMinHeadway α β vMax hBar₀) hStarMin ∧
    min (quadMinHeadway α β vMax hBar₀) hStarMin ≤
      inductiveMinHeadway α β vMax hStarMin h₀ k := by
  refine ⟨lt_min (quadMinHeadway_pos hα hβ) hhStar, ?_⟩
  induction k with
  | zero =>
    dsimp [inductiveMinHeadway]
    rw [hMin_eq_min_two hα hβ hvMax (lt_of_lt_of_le hhBar₀ (hh₀_ge 0))]
    exact min_le_min (quadMinHeadway_monotoneOn hα hβ hhBar₀
      (lt_of_lt_of_le hhBar₀ (hh₀_ge 0)) (hh₀_ge 0)) le_rfl
  | succ k ih =>
    dsimp [inductiveMinHeadway]
    refine le_min ?_ ih
    exact le_trans (min_le_left _ _)
      (quadMinHeadway_monotoneOn hα hβ hhBar₀ (lt_of_lt_of_le hhBar₀ (hh₀_ge (k + 1)))
        (hh₀_ge (k + 1)))

end Papers.arxiv_2603_00300


