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

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2603_00300.Model

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Finite-Horizon Well-Posedness of the Bando--Follow-the-Leader System

This module formalizes the explicit positive minimum space headway bound $d_{i,\min}(t) > 0$
on $[0, T]$, a priori velocity and headway bounds on finite intervals, and Picard--Lindelöf
existence and uniqueness for both the two-vehicle and $N + 1$-vehicle Bando--Follow-the-Leader
systems over any finite time horizon $[0, T]$.

## Main declarations

* `finiteHorizonHeadwayBound`: explicit positive minimum headway $d_{i,\min}(t) > 0$ on $[0, T]$.
* `hasDerivAt_vel_add_beta_div_headway`: conservation-dissipation identity for $v + \beta / h$.
* `twoVehicle_apriori_bounds_on_Icc`: a priori velocity and headway bounds on $[0, T]$.
* `existsUnique_finiteHorizon_twoVehicle`: finite-horizon existence, uniqueness, and headway
  bounds for the two-vehicle Bando-FtL system.
* `existsUnique_finiteHorizon`: finite-horizon well-posedness and bounds for the $N + 1$-vehicle
  Bando-FtL system (Theorem 2.6).
* `exists_global_bandoFtLSol`: global-in-time existence on every finite horizon $[0, T]$.

## Source correspondence

* `ex_article.tex`, `theo:existence_uniqueness_non_delayed`, `eq:d_min` (Section 2).
* `ex_article.tex`, `eqn: leading`, `dyn_2_vehicle` (Section 3.1).

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2603_00300

/-! ### Finite-horizon minimum headway and Picard--Lindelöf well-posedness (Theorem 2.6) -/

/-- Explicit finite-horizon minimum space headway bound
$d_{\min}(t) = \frac{\beta}{v_0 + \beta / h_0 + \alpha v_{\max} t} > 0$ on $[0, T]$. -/
noncomputable def finiteHorizonHeadwayBound
    (α β vMax h₀ v₀ t : ℝ) : ℝ :=
  β / (v₀ + β / h₀ + α * vMax * t)

lemma finiteHorizonHeadwayBound_pos
    {α β vMax h₀ v₀ t : ℝ} (hα : 0 < α) (hβ : 0 < β) (hvMax : 0 < vMax)
    (hh₀ : 0 < h₀) (hv₀ : 0 ≤ v₀) (ht : 0 ≤ t) :
    0 < finiteHorizonHeadwayBound α β vMax h₀ v₀ t := by
  unfold finiteHorizonHeadwayBound
  have h1 : 0 < β / h₀ := div_pos hβ hh₀
  have h2 : 0 ≤ α * vMax * t := by positivity
  positivity

lemma finiteHorizonHeadwayBound_antitone
    {α β vMax h₀ v₀ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hvMax : 0 ≤ vMax)
    (hh₀ : 0 < h₀) (hv₀ : 0 ≤ v₀) :
    AntitoneOn (finiteHorizonHeadwayBound α β vMax h₀ v₀) (Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hle
  unfold finiteHorizonHeadwayBound
  have hd1 : 0 < v₀ + β / h₀ + α * vMax * t₁ := by
    have : 0 < β / h₀ := div_pos hβ hh₀
    have : 0 ≤ α * vMax * t₁ := mul_nonneg (mul_nonneg hα hvMax) ht₁
    linarith
  exact div_le_div_of_nonneg_left hβ.le hd1 (by gcongr)

/-- Conservation-dissipation identity along any differentiable two-vehicle trajectory:
$\frac{d}{dt}\left(v(t) + \frac{\beta}{h(t)}\right) = \alpha(V(h(t)) - v(t))$. -/
lemma hasDerivAt_vel_add_beta_div_headway
    {α β l : ℝ} {V : OptimalVelocityFn} {vLead : ℝ → ℝ} {xLead₀ x₀ v₀ : ℝ}
    {xLead x v : ℝ → ℝ} (hsol : IsTwoVehicleSol α β l V vLead xLead₀ x₀ v₀ xLead x v)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ v s + β / headway l xLead x s)
      (α * (V (headway l xLead x t) - v t)) t := by
  have hh_pos := hsol.headway_pos ht
  have hh_ne : headway l xLead x t ≠ 0 := hh_pos.ne'
  have hdiv : HasDerivAt (fun s ↦ β / headway l xLead x s)
      (β * (-(vLead t - v t) / headway l xLead x t ^ 2)) t := by
    simpa [div_eq_mul_inv] using ((hsol.hasDerivAt_headway ht).inv hh_ne).const_mul β
  convert (hsol.hasDerivAt_v ht).add hdiv using 1
  simp only [bandoAcc_apply, headway_apply]
  ring

/-- A priori velocity and headway bounds on $[0, T]$ for any two-vehicle solution when
$0 \le v_\ell(t) \le v_{\mathrm{bound}}$ (with $v_{\max} \le v_{\mathrm{bound}}$) and
$0 \le v_0$. -/
lemma twoVehicle_apriori_bounds_on_Icc
    {α β l T vBound : ℝ} {V : OptimalVelocityFn} {vLead : ℝ → ℝ} {xLead₀ x₀ v₀ : ℝ}
    {xLead x v : ℝ → ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hvBound : V.vMax ≤ vBound)
    (hvLead : ∀ t ∈ Icc (0 : ℝ) T, vLead t ∈ Icc (0 : ℝ) vBound)
    (hv₀ : 0 ≤ v₀) (hh₀ : 0 < xLead₀ - x₀ - l)
    (hsol : IsTwoVehicleSol α β l V vLead xLead₀ x₀ v₀ xLead x v) :
    ∀ t ∈ Icc (0 : ℝ) T,
      v t ∈ Icc (0 : ℝ) (max vBound v₀) ∧
      finiteHorizonHeadwayBound α β V.vMax (xLead₀ - x₀ - l) v₀ t ≤ headway l xLead x t := by
  have hv_le : ∀ t ∈ Icc (0 : ℝ) T, v t ≤ max vBound v₀ := by
    refine barrier_le_of_derivWithin_nonpos
      (f' := fun s ↦ bandoAcc α β V (xLead s - x s - l) (v s) (vLead s))
      (fun s hs ↦ (hsol.hasDerivAt_v hs.1).continuousAt.continuousWithinAt)
      (by rw [hsol.v_zero]; exact le_max_right _ _) ?_
    intro s hs hgt
    have hs0 : 0 ≤ s := hs.1.le
    refine ⟨(hsol.hasDerivAt_v hs0).hasDerivWithinAt, ?_⟩
    simp only [bandoAcc_apply]
    have hh_pos := hsol.headway_pos hs0
    have hV_le : V (xLead s - x s - l) ≤ max vBound v₀ :=
      le_trans (le_trans (V.le_vMax hh_pos.le) hvBound) (le_max_left _ _)
    have hvL_le : vLead s ≤ max vBound v₀ :=
      le_trans (hvLead s ⟨hs0, hs.2⟩).2 (le_max_left _ _)
    have h1 : α * (V (xLead s - x s - l) - v s) ≤ 0 := by nlinarith
    have h2 : β * ((vLead s - v s) / (xLead s - x s - l) ^ 2) ≤ 0 := by
      have : (vLead s - v s) / (xLead s - x s - l) ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        (by linarith) (sq_nonneg _)
      nlinarith
    linarith
  intro t ht
  refine ⟨⟨hsol.vel_nonneg ht.1, hv_le t ht⟩, ?_⟩
  let φ : ℝ → ℝ := fun s ↦ v s + β / headway l xLead x s - α * V.vMax * s
  have hφ_deriv : ∀ s ∈ Icc (0 : ℝ) t,
      HasDerivAt φ (α * (V (headway l xLead x s) - v s) - α * V.vMax) s := by
    intro s hs
    have h1 := (hasDerivAt_vel_add_beta_div_headway hsol hs.1).sub
      ((hasDerivAt_id s).const_mul (α * V.vMax))
    convert h1 using 1
    · ext u; dsimp [φ]
    · ring
  have hφ_nonpos : ∀ s ∈ Icc (0 : ℝ) t, α * (V (headway l xLead x s) - v s) - α * V.vMax ≤ 0 := by
    intro s hs
    have hh_pos := hsol.headway_pos hs.1
    have hV_le := V.le_vMax hh_pos.le
    have hv_nn := hsol.vel_nonneg hs.1
    simp only [headway_apply]
    nlinarith
  have hφ_le := antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
    (fun s hs ↦ (hφ_deriv s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hφ_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by
      rw [(hφ_deriv s (interior_subset hs)).deriv]
      exact hφ_nonpos s (interior_subset hs))
    ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
  have hφ0 : φ 0 = v₀ + β / (xLead₀ - x₀ - l) := by
    simp only [φ, hsol.v_zero, headway_apply, hsol.xLead_zero, hsol.x_zero]
    ring
  rw [hφ0] at hφ_le
  have hsum_le : v t + β / (xLead t - x t - l) ≤ v₀ + β / (xLead₀ - x₀ - l) + α * V.vMax * t := by
    simp only [φ, headway_apply] at hφ_le
    linarith
  have hbeta_div : β / (xLead t - x t - l) ≤ v₀ + β / (xLead₀ - x₀ - l) + α * V.vMax * t := by
    linarith [hsol.vel_nonneg ht.1]
  have hh_pos := hsol.headway_pos ht.1
  have hden_pos : 0 < v₀ + β / (xLead₀ - x₀ - l) + α * V.vMax * t := by
    have : 0 < β / (xLead₀ - x₀ - l) := div_pos hβ hh₀
    have : 0 ≤ α * V.vMax * t := mul_nonneg (mul_nonneg hα.le V.vMax_pos.le) ht.1
    linarith
  unfold finiteHorizonHeadwayBound
  simp only [headway_apply]
  rw [div_le_iff₀ hden_pos]
  have hmul := (div_le_iff₀ hh_pos).mp hbeta_div
  nlinarith

/-! ### Finite-horizon Picard--Lindelöf existence and uniqueness (Theorem 2.6) -/

private noncomputable def clampVel (vMax u : ℝ) : ℝ :=
  max 0 (min vMax u)

private lemma clampVel_mem_Icc {vMax u : ℝ} (hvMax : 0 ≤ vMax) :
    clampVel vMax u ∈ Icc 0 vMax :=
  ⟨le_max_left _ _, max_le hvMax (min_le_left _ _)⟩

private lemma clampVel_eq_self {vMax u : ℝ} (hu : u ∈ Icc 0 vMax) :
    clampVel vMax u = u := by
  unfold clampVel
  rw [min_eq_right hu.2, max_eq_right hu.1]

private lemma lipschitzWith_clampVel (vMax : ℝ) : LipschitzWith 1 (clampVel vMax) := by
  refine LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, clampVel]
  have h1 : |min vMax u₁ - min vMax u₂| ≤ |u₁ - u₂| := by
    rcases le_total vMax u₁ with h1 | h1 <;> rcases le_total vMax u₂ with h2 | h2
    · simp [min_eq_left h1, min_eq_left h2, abs_nonneg]
    · rw [min_eq_left h1, min_eq_right h2, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rw [min_eq_right h1, min_eq_left h2, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · simp [min_eq_right h1, min_eq_right h2]
  rcases le_total 0 (min vMax u₁) with a1 | a1 <;> rcases le_total 0 (min vMax u₂) with a2 | a2
  · rw [max_eq_right a1, max_eq_right a2]; exact h1
  · rw [max_eq_right a1, max_eq_left a2, sub_zero, abs_of_nonneg a1]
    exact le_trans (by linarith [le_abs_self (min vMax u₁ - min vMax u₂)]) h1
  · rw [max_eq_left a1, max_eq_right a2, zero_sub, abs_neg, abs_of_nonneg a2]
    exact le_trans (by linarith [neg_le_abs (min vMax u₁ - min vMax u₂)]) h1
  · simp [max_eq_left a1, max_eq_left a2, abs_nonneg]

private noncomputable def clampedTwoVehicleRHS
    (α β l dMin vCap : ℝ) (V : OptimalVelocityFn) (xLead vLead : ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) :
    ℝ × ℝ :=
  let vClamped := clampVel vCap p.2
  let hClamped := max dMin (xLead t - p.1 - l)
  (vClamped, bandoAcc α β V hClamped vClamped (vLead t))

private lemma clampedTwoVehicleRHS_lipschitz
    {α β l dMin vCap T : ℝ} (hα : 0 < α) (hβ : 0 < β) (hdMin : 0 < dMin)
    (V : OptimalVelocityFn) (hvCap : V.vMax ≤ vCap) (xLead vLead : ℝ → ℝ)
    (hvLead : ∀ t ∈ Icc (0 : ℝ) T, vLead t ∈ Icc (0 : ℝ) vCap) :
    ∃ K : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) T,
      LipschitzWith K (clampedTwoVehicleRHS α β l dMin vCap V xLead vLead t) := by
  have hvCap_pos : 0 < vCap := lt_of_lt_of_le V.vMax_pos hvCap
  let K₂ : ℝ := α * V.lipBound + 2 * β * vCap / dMin ^ 3 + α + β / dMin ^ 2
  have hK₂_nonneg : 0 ≤ K₂ := by
    have := V.lipBound_pos; positivity
  let K : ℝ≥0 := ⟨1 + K₂, by linarith⟩
  refine ⟨K, fun t ht ↦ LipschitzWith.of_dist_le_mul fun p q ↦ ?_⟩
  have hvL_bound : |vLead t - clampVel vCap p.2| ≤ vCap := by
    have h1 := hvLead t ht
    have h2 := clampVel_mem_Icc (u := p.2) hvCap_pos.le
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  set vp := clampVel vCap p.2
  set vq := clampVel vCap q.2
  set hp := max dMin (xLead t - p.1 - l)
  set hq := max dMin (xLead t - q.1 - l)
  have hvp_dist : |vp - vq| ≤ dist p q := by
    have := (lipschitzWith_clampVel vCap).dist_le_mul p.2 q.2
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at this
    exact this.trans (le_max_right _ _)
  have hhp_dist : |hp - hq| ≤ dist p q := by
    have hmax : |hp - hq| ≤ |(xLead t - p.1 - l) - (xLead t - q.1 - l)| := by
      rcases le_total dMin (xLead t - p.1 - l) with a1 | a1 <;>
        rcases le_total dMin (xLead t - q.1 - l) with a2 | a2
      · simp [hp, hq, max_eq_right a1, max_eq_right a2]
      · simp only [hp, hq, max_eq_right a1, max_eq_left a2]
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · simp only [hp, hq, max_eq_left a1, max_eq_right a2]
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      · simp [hp, hq, max_eq_left a1, max_eq_left a2, abs_nonneg]
    have hlin : |(xLead t - p.1 - l) - (xLead t - q.1 - l)| = dist p.1 q.1 := by
      rw [Real.dist_eq, abs_sub_comm]; congr 1; ring
    exact hmax.trans (hlin.symm ▸ le_max_left _ _)
  have hhp_ge : dMin ≤ hp := le_max_left _ _
  have hhq_ge : dMin ≤ hq := le_max_left _ _
  have hV_diff : |V hp - V hq| ≤ V.lipBound * |hp - hq| := by
    have := V.lipschitzOnWith.dist_le_mul (x := hp) (y := hq)
      (Set.mem_Ici.mpr (le_trans hdMin.le hhp_ge)) (Set.mem_Ici.mpr (le_trans hdMin.le hhq_ge))
    rw [Real.dist_eq, Real.dist_eq] at this
    exact this
  have hinv_diff : |1 / hp ^ 2 - 1 / hq ^ 2| ≤ 2 / dMin ^ 3 * |hp - hq| := by
    have hhp_pos : 0 < hp := lt_of_lt_of_le hdMin hhp_ge
    have hhq_pos : 0 < hq := lt_of_lt_of_le hdMin hhq_ge
    have hid : 1 / hp ^ 2 - 1 / hq ^ 2 = (hq - hp) * (hq + hp) / (hp ^ 2 * hq ^ 2) := by
      field_simp; ring
    rw [hid, abs_div, abs_mul, abs_sub_comm, abs_of_pos (add_pos hhq_pos hhp_pos),
      abs_of_pos (mul_pos (sq_pos_of_pos hhp_pos) (sq_pos_of_pos hhq_pos))]
    have hnum : |hp - hq| * (hq + hp) / (hp ^ 2 * hq ^ 2) ≤ 2 / dMin ^ 3 * |hp - hq| := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : dMin ^ 3 * (hq + hp) ≤ 2 * (hp ^ 2 * hq ^ 2) := by
        have hpa : dMin ^ 3 * hq ≤ hp ^ 2 * hq ^ 2 := by
          have : dMin ^ 3 ≤ hp ^ 2 * hq := by
            calc dMin ^ 3 = dMin ^ 2 * dMin := by ring
              _ ≤ hp ^ 2 * hq :=
                mul_le_mul (sq_le_sq' (by linarith) hhp_ge) hhq_ge hdMin.le (sq_nonneg hp)
          nlinarith
        have hpb : dMin ^ 3 * hp ≤ hp ^ 2 * hq ^ 2 := by
          have : dMin ^ 3 ≤ hp * hq ^ 2 := by
            calc dMin ^ 3 = dMin * dMin ^ 2 := by ring
              _ ≤ hp * hq ^ 2 :=
                mul_le_mul hhp_ge (sq_le_sq' (by linarith) hhq_ge) (sq_nonneg dMin) hhp_pos.le
          nlinarith
        linarith
      calc |hp - hq| * (hq + hp)
          ≤ |hp - hq| * (2 * (hp ^ 2 * hq ^ 2) / dMin ^ 3) := by
            gcongr; rw [le_div_iff₀ (by positivity)]; linarith
        _ = 2 / dMin ^ 3 * |hp - hq| * (hp ^ 2 * hq ^ 2) := by ring
    exact hnum
  have hhq_pos : 0 < hq := lt_of_lt_of_le hdMin hhq_ge
  have hacc_split : bandoAcc α β V hp vp (vLead t) - bandoAcc α β V hq vq (vLead t) =
      α * (V hp - V hq) - α * (vp - vq) +
      β * (vLead t - vp) * (1 / hp ^ 2 - 1 / hq ^ 2) +
      β * (vq - vp) * (1 / hq ^ 2) := by
    simp only [bandoAcc_apply]; ring
  have hacc_bound : |bandoAcc α β V hp vp (vLead t) - bandoAcc α β V hq vq (vLead t)| ≤
      K₂ * dist p q := by
    rw [hacc_split]
    have htri1 := abs_add_le (α * (V hp - V hq) - α * (vp - vq) +
      β * (vLead t - vp) * (1 / hp ^ 2 - 1 / hq ^ 2)) (β * (vq - vp) * (1 / hq ^ 2))
    have htri2 := abs_add_le (α * (V hp - V hq) - α * (vp - vq))
      (β * (vLead t - vp) * (1 / hp ^ 2 - 1 / hq ^ 2))
    have htri3 := abs_sub_le (α * (V hp - V hq)) 0 (α * (vp - vq))
    rw [sub_zero, zero_sub, abs_neg] at htri3
    have ha1 : |α * (V hp - V hq)| ≤ α * V.lipBound * dist p q := by
      rw [abs_mul, abs_of_pos hα]
      calc α * |V hp - V hq| ≤ α * (V.lipBound * |hp - hq|) :=
            mul_le_mul_of_nonneg_left hV_diff hα.le
        _ ≤ α * (V.lipBound * dist p q) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhp_dist V.lipBound_pos.le) hα.le
        _ = α * V.lipBound * dist p q := by ring
    have ha2 : |α * (vp - vq)| ≤ α * dist p q := by
      rw [abs_mul, abs_of_pos hα]
      exact mul_le_mul_of_nonneg_left hvp_dist hα.le
    have ha3 : |β * (vLead t - vp) * (1 / hp ^ 2 - 1 / hq ^ 2)| ≤
        2 * β * vCap / dMin ^ 3 * dist p q := by
      rw [abs_mul, abs_mul, abs_of_pos hβ]
      have hnonneg_c : 0 ≤ 2 * β * vCap / dMin ^ 3 :=
        div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hβ.le) hvCap_pos.le)
          (pow_nonneg hdMin.le 3)
      have hprod : β * |vLead t - vp| * |1 / hp ^ 2 - 1 / hq ^ 2| ≤
          β * vCap * (2 / dMin ^ 3 * |hp - hq|) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hvL_bound hβ.le) hinv_diff
          (abs_nonneg _) (mul_nonneg hβ.le hvCap_pos.le)
      calc β * |vLead t - vp| * |1 / hp ^ 2 - 1 / hq ^ 2|
          ≤ β * vCap * (2 / dMin ^ 3 * |hp - hq|) := hprod
        _ = (2 * β * vCap / dMin ^ 3) * |hp - hq| := by ring
        _ ≤ (2 * β * vCap / dMin ^ 3) * dist p q :=
            mul_le_mul_of_nonneg_left hhp_dist hnonneg_c
    have ha4 : |β * (vq - vp) * (1 / hq ^ 2)| ≤ β / dMin ^ 2 * dist p q := by
      rw [abs_mul, abs_mul, abs_of_pos hβ, abs_sub_comm,
        abs_of_pos (one_div_pos.mpr (sq_pos_of_pos hhq_pos))]
      have hsq : dMin ^ 2 ≤ hq ^ 2 := by nlinarith
      have hinv2 : 1 / hq ^ 2 ≤ 1 / dMin ^ 2 := one_div_le_one_div_of_le (by positivity) hsq
      calc β * |vp - vq| * (1 / hq ^ 2)
          ≤ β * dist p q * (1 / dMin ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hvp_dist hβ.le) hinv2
              (one_div_nonneg.mpr (sq_nonneg hq)) (by positivity)
        _ = β / dMin ^ 2 * dist p q := by ring
    have hK₂_eq : K₂ = α * V.lipBound + 2 * β * vCap / dMin ^ 3 + α + β / dMin ^ 2 := rfl
    rw [hK₂_eq]
    linarith
  rw [Prod.dist_eq, max_le_iff]
  refine ⟨?_, ?_⟩
  · simpa [clampedTwoVehicleRHS, K, Real.dist_eq] using
      hvp_dist.trans (le_mul_of_one_le_left dist_nonneg
        (by exact_mod_cast (by linarith : (1 : ℝ) ≤ 1 + K₂)))
  · simpa [clampedTwoVehicleRHS, K, Real.dist_eq] using
      hacc_bound.trans (by gcongr; exact_mod_cast (by linarith : K₂ ≤ 1 + K₂))

private lemma clampedTwoVehicleRHS_norm_le
    {α β l dMin vCap T : ℝ} (hα : 0 < α) (hβ : 0 < β) (hdMin : 0 < dMin)
    (V : OptimalVelocityFn) (hvCap : V.vMax ≤ vCap) (xLead vLead : ℝ → ℝ)
    (hvLead : ∀ t ∈ Icc (0 : ℝ) T, vLead t ∈ Icc (0 : ℝ) vCap) :
    ∃ L : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) T, ∀ p : ℝ × ℝ,
      ‖clampedTwoVehicleRHS α β l dMin vCap V xLead vLead t p‖ ≤ L := by
  have hvCap_pos : 0 < vCap := lt_of_lt_of_le V.vMax_pos hvCap
  let L₀ : ℝ := max vCap (α * vCap + β * vCap / dMin ^ 2)
  have hL₀ : 0 ≤ L₀ := le_max_of_le_left hvCap_pos.le
  refine ⟨⟨L₀, hL₀⟩, fun t ht p ↦ ?_⟩
  rw [Prod.norm_def, max_le_iff]
  have hvp := clampVel_mem_Icc (u := p.2) hvCap_pos.le
  have hhp : dMin ≤ max dMin (xLead t - p.1 - l) := le_max_left _ _
  have hhp_pos : 0 < max dMin (xLead t - p.1 - l) := lt_of_lt_of_le hdMin hhp
  have hV := le_trans (V.le_vMax hhp_pos.le) hvCap
  have hV0 := V.nonneg hhp_pos.le
  have hvL := hvLead t ht
  refine ⟨?_, ?_⟩
  · dsimp [clampedTwoVehicleRHS]
    rw [abs_of_nonneg hvp.1]
    exact hvp.2.trans (le_max_left _ _)
  · simp only [clampedTwoVehicleRHS, bandoAcc_apply, Real.norm_eq_abs]
    have h1 : |α * (V (max dMin (xLead t - p.1 - l)) - clampVel vCap p.2)| ≤ α * vCap := by
      rw [abs_mul, abs_of_pos hα]
      exact mul_le_mul_of_nonneg_left
        (abs_le.mpr ⟨by linarith [hV0, hvp.2], by linarith [hV, hvp.1]⟩) hα.le
    have h2 : |β * ((vLead t - clampVel vCap p.2) / max dMin (xLead t - p.1 - l) ^ 2)| ≤
        β * vCap / dMin ^ 2 := by
      rw [abs_mul, abs_of_pos hβ, abs_div, abs_of_pos (sq_pos_of_pos hhp_pos)]
      have hnum : |vLead t - clampVel vCap p.2| ≤ vCap :=
        abs_le.mpr ⟨by linarith [hvL.1, hvp.2], by linarith [hvL.2, hvp.1]⟩
      have hden : dMin ^ 2 ≤ max dMin (xLead t - p.1 - l) ^ 2 := by nlinarith
      have hdiv : |vLead t - clampVel vCap p.2| / max dMin (xLead t - p.1 - l) ^ 2 ≤
          vCap / dMin ^ 2 :=
        div_le_div₀ hvCap_pos.le hnum (sq_pos_of_pos hdMin) hden
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hdiv hβ.le
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans (le_max_right _ _))

/-- Finite-horizon existence, uniqueness, and uniform positive headway lower bound for the
two-vehicle Bando--Follow-the-Leader system on $[0, T]$ (Theorem 2.6, two-vehicle case). -/
theorem existsUnique_finiteHorizon_twoVehicle
    {α β l T vBound : ℝ} {V : OptimalVelocityFn} {vLead : ℝ → ℝ} {xLead₀ x₀ v₀ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hT : 0 < T)
    (hvLead_cont : ContinuousOn vLead (Icc 0 T))
    (hvBound : V.vMax ≤ vBound)
    (hvLead : ∀ t ∈ Icc (0 : ℝ) T, vLead t ∈ Icc (0 : ℝ) vBound)
    (hv₀ : 0 ≤ v₀) (hh₀ : 0 < xLead₀ - x₀ - l) :
    ∃! xv : (ℝ → ℝ) × (ℝ → ℝ),
      let xLead := fun t ↦ xLead₀ + ∫ s in (0 : ℝ)..t, vLead s
      (∀ t : ℝ, xv.1 t = if t ≤ 0 then x₀ else if T ≤ t then xv.1 T else xv.1 t) ∧
      (∀ t : ℝ, xv.2 t = if t ≤ 0 then v₀ else if T ≤ t then xv.2 T else xv.2 t) ∧
      xv.1 0 = x₀ ∧ xv.2 0 = v₀ ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        xv.2 t ∈ Icc (0 : ℝ) (max vBound v₀) ∧
        finiteHorizonHeadwayBound α β V.vMax (xLead₀ - x₀ - l) v₀ t ≤
          xLead t - xv.1 t - l ∧
        HasDerivWithinAt xv.1 (xv.2 t) (Icc 0 T) t ∧
        HasDerivWithinAt xv.2
          (bandoAcc α β V (xLead t - xv.1 t - l) (xv.2 t) (vLead t)) (Icc 0 T) t) ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        xv.1 t = x₀ + ∫ s in (0 : ℝ)..t, xv.2 s ∧
        xv.2 t = v₀ + ∫ s in (0 : ℝ)..t,
          bandoAcc α β V (xLead s - xv.1 s - l) (xv.2 s) (vLead s)) := by
  let xLead : ℝ → ℝ := fun t ↦ xLead₀ + ∫ s in (0 : ℝ)..t, vLead s
  let vLeadExt : ℝ → ℝ := fun s ↦ vLead (max 0 (min T s))
  have hvLeadExt_cont : Continuous vLeadExt := by
    refine hvLead_cont.comp_continuous
      (continuous_const.sup (continuous_const.inf continuous_id)) fun s ↦ ?_
    exact ⟨le_max_left _ _, max_le hT.le (min_le_left _ _)⟩
  have hvLeadExt_eq : ∀ s ∈ Icc (0 : ℝ) T, vLeadExt s = vLead s := by
    intro s hs
    dsimp [vLeadExt]
    rw [min_eq_right hs.2, max_eq_right hs.1]
  have hxLead_deriv : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt xLead (vLead t) (Icc 0 T) t := by
    intro t ht
    have hftc := intervalIntegral.integral_hasDerivAt_right
      (hvLeadExt_cont.intervalIntegrable 0 t)
      (hvLeadExt_cont.stronglyMeasurableAtFilter volume (𝓝 t))
      hvLeadExt_cont.continuousAt
    have hcongr : EqOn xLead (fun u ↦ xLead₀ + ∫ s in (0 : ℝ)..u, vLeadExt s) (Icc 0 T) := by
      intro u hu
      dsimp [xLead]
      congr 1
      exact intervalIntegral.integral_congr fun s hs ↦
        (hvLeadExt_eq s (uIcc_subset_Icc ⟨le_rfl, hT.le⟩ hu hs)).symm
    have hderiv' := ((hftc.const_add xLead₀).hasDerivWithinAt (s := Icc 0 T)).congr hcongr
      (hcongr ht)
    rwa [hvLeadExt_eq t ht] at hderiv'
  have hxLead_cont : ContinuousOn xLead (Icc 0 T) :=
    fun t ht ↦ (hxLead_deriv t ht).continuousWithinAt
  let vCap : ℝ := max vBound v₀
  have hvCap_ge_vMax : V.vMax ≤ vCap := le_trans hvBound (le_max_left _ _)
  have hvCap_pos : 0 < vCap := lt_of_lt_of_le V.vMax_pos hvCap_ge_vMax
  have hvLead_cap : ∀ t ∈ Icc (0 : ℝ) T, vLead t ∈ Icc (0 : ℝ) vCap := fun t ht ↦
    ⟨(hvLead t ht).1, (hvLead t ht).2.trans (le_max_left _ _)⟩
  let dMin := finiteHorizonHeadwayBound α β V.vMax (xLead₀ - x₀ - l) v₀ T
  have hdMin : 0 < dMin :=
    finiteHorizonHeadwayBound_pos hα hβ V.vMax_pos hh₀ hv₀ hT.le
  let F := clampedTwoVehicleRHS α β l dMin vCap V xLead vLead
  obtain ⟨K, hK⟩ :=
    clampedTwoVehicleRHS_lipschitz hα hβ hdMin V hvCap_ge_vMax xLead vLead hvLead_cap
  obtain ⟨L, hL⟩ := clampedTwoVehicleRHS_norm_le hα hβ hdMin V hvCap_ge_vMax xLead vLead hvLead_cap
  have hF_cont : ∀ p : ℝ × ℝ, ContinuousOn (F · p) (Icc 0 T) := by
    intro p
    refine ContinuousOn.prodMk continuousOn_const ?_
    simp only [bandoAcc_apply]
    have hh_cont : ContinuousOn (fun t ↦ max dMin (xLead t - p.1 - l)) (Icc 0 T) :=
      continuousOn_const.sup ((hxLead_cont.sub continuousOn_const).sub continuousOn_const)
    have hV_cont : ContinuousOn (fun t ↦ V (max dMin (xLead t - p.1 - l))) (Icc 0 T) :=
      V.continuousOn.comp hh_cont fun t _ ↦ le_trans hdMin.le (le_max_left _ _)
    have hden_ne : ∀ t ∈ Icc (0 : ℝ) T, max dMin (xLead t - p.1 - l) ^ 2 ≠ 0 := by
      intro t _
      exact pow_ne_zero 2 (lt_of_lt_of_le hdMin (le_max_left _ _)).ne'
    exact (continuousOn_const.mul (hV_cont.sub continuousOn_const)).add
      (continuousOn_const.mul ((hvLead_cont.sub continuousOn_const).div
        (hh_cont.pow 2) hden_ne))
  let t₀ : Icc (0 : ℝ) T := ⟨0, le_rfl, hT.le⟩
  have hPL : IsPicardLindelof F t₀ (x₀, v₀) (L * ⟨T, hT.le⟩) 0 L K :=
    { lipschitzOnWith := fun t ht ↦ (hK t ht).lipschitzOnWith
      continuousOn := fun p _ ↦ hF_cont p
      norm_le := fun t ht p _ ↦ hL t ht p
      mul_max_le := by
        simp only [t₀, sub_zero, max_eq_left hT.le, NNReal.coe_zero]
        exact le_rfl }
  obtain ⟨p, hp0, hp_deriv⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  let x : ℝ → ℝ := fun t ↦ if t ≤ 0 then x₀ else if T ≤ t then (p T).1 else (p t).1
  let v : ℝ → ℝ := fun t ↦ if t ≤ 0 then v₀ else if T ≤ t then (p T).2 else (p t).2
  have hx_eq_p : ∀ t ∈ Icc (0 : ℝ) T, x t = (p t).1 := by
    intro t ht
    dsimp [x]
    split_ifs with h1 h2
    · have : t = 0 := le_antisymm h1 ht.1; subst this; exact congrArg Prod.fst hp0.symm
    · have : t = T := le_antisymm ht.2 h2; subst this; rfl
    · rfl
  have hv_eq_p : ∀ t ∈ Icc (0 : ℝ) T, v t = (p t).2 := by
    intro t ht
    dsimp [v]
    split_ifs with h1 h2
    · have : t = 0 := le_antisymm h1 ht.1; subst this; exact congrArg Prod.snd hp0.symm
    · have : t = T := le_antisymm ht.2 h2; subst this; rfl
    · rfl
  have hx0 : x 0 = x₀ := by simp [x]
  have hv0 : v 0 = v₀ := by simp [v]
  have hx_deriv_clamped : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt x (clampVel vCap (v t)) (Icc 0 T) t := by
    intro t ht
    rw [hv_eq_p t ht]
    exact HasDerivWithinAt.congr (hp_deriv t ht).fst (fun s hs ↦ hx_eq_p s hs) (hx_eq_p t ht)
  have hv_deriv_clamped : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt v (bandoAcc α β V (max dMin (xLead t - x t - l))
        (clampVel vCap (v t)) (vLead t)) (Icc 0 T) t := by
    intro t ht
    rw [hx_eq_p t ht, hv_eq_p t ht]
    exact HasDerivWithinAt.congr (hp_deriv t ht).snd (fun s hs ↦ hv_eq_p s hs) (hv_eq_p t ht)
  have hv_nonneg : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ v t := by
    refine barrier_ge_of_derivWithin_nonneg
      (f' := fun s ↦ bandoAcc α β V (max dMin (xLead s - x s - l))
        (clampVel vCap (v s)) (vLead s))
      (fun s hs ↦ (hv_deriv_clamped s hs).continuousWithinAt)
      (by rw [hv0]; exact hv₀) ?_
    intro s hs hlt
    have hs_mem : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2⟩
    refine ⟨hv_deriv_clamped s hs_mem, ?_⟩
    have hcl : clampVel vCap (v s) = 0 := by
      unfold clampVel
      rw [min_eq_right (le_trans hlt.le hvCap_pos.le), max_eq_left hlt.le]
    simp only [bandoAcc_apply, hcl, sub_zero]
    have hh_pos : 0 < max dMin (xLead s - x s - l) := lt_of_lt_of_le hdMin (le_max_left _ _)
    have hV0 := V.nonneg hh_pos.le
    have hvL0 := (hvLead_cap s hs_mem).1
    positivity
  have hv_le_vCap : ∀ t ∈ Icc (0 : ℝ) T, v t ≤ vCap := by
    refine barrier_le_of_derivWithin_nonpos
      (f' := fun s ↦ bandoAcc α β V (max dMin (xLead s - x s - l))
        (clampVel vCap (v s)) (vLead s))
      (fun s hs ↦ (hv_deriv_clamped s hs).continuousWithinAt)
      (by rw [hv0]; exact le_max_right _ _) ?_
    intro s hs hgt
    have hs_mem : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2⟩
    refine ⟨hv_deriv_clamped s hs_mem, ?_⟩
    have hcl : clampVel vCap (v s) = vCap := by
      unfold clampVel
      rw [min_eq_left hgt.le, max_eq_right hvCap_pos.le]
    simp only [bandoAcc_apply, hcl]
    have hh_pos : 0 < max dMin (xLead s - x s - l) := lt_of_lt_of_le hdMin (le_max_left _ _)
    have hV_le := le_trans (V.le_vMax hh_pos.le) hvCap_ge_vMax
    have hvL_le := (hvLead_cap s hs_mem).2
    have h1 : α * (V (max dMin (xLead s - x s - l)) - vCap) ≤ 0 := by nlinarith
    have h2 : β * ((vLead s - vCap) / max dMin (xLead s - x s - l) ^ 2) ≤ 0 := by
      have : (vLead s - vCap) / max dMin (xLead s - x s - l) ^ 2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
      nlinarith
    linarith
  have hx_deriv : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt x (v t) (Icc 0 T) t := by
    intro t ht
    simpa [clampVel_eq_self ⟨hv_nonneg t ht, hv_le_vCap t ht⟩] using hx_deriv_clamped t ht
  have hx_cont : ContinuousOn x (Icc 0 T) := fun t ht ↦ (hx_deriv t ht).continuousWithinAt
  have hv_cont : ContinuousOn v (Icc 0 T) := fun t ht ↦ (hv_deriv_clamped t ht).continuousWithinAt
  let h : ℝ → ℝ := fun t ↦ xLead t - x t - l
  have hh_deriv : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt h (vLead t - v t) (Icc 0 T) t := by
    intro t ht
    exact ((hxLead_deriv t ht).sub (hx_deriv t ht)).sub_const l
  have hh_cont : ContinuousOn h (Icc 0 T) := fun t ht ↦ (hh_deriv t ht).continuousWithinAt
  have hh0_eq : h 0 = xLead₀ - x₀ - l := by simp [h, xLead, hx0]
  have hdMin_le_h0 : dMin ≤ h 0 := by
    rw [hh0_eq]
    calc dMin ≤ finiteHorizonHeadwayBound α β V.vMax (xLead₀ - x₀ - l) v₀ 0 :=
          finiteHorizonHeadwayBound_antitone hα.le hβ V.vMax_pos.le hh₀ hv₀
            le_rfl hT.le hT.le
      _ ≤ xLead₀ - x₀ - l := by
          unfold finiteHorizonHeadwayBound
          have hden : 0 < v₀ + β / (xLead₀ - x₀ - l) + α * V.vMax * 0 := by
            have : 0 < β / (xLead₀ - x₀ - l) := div_pos hβ hh₀
            linarith
          rw [div_le_iff₀ hden]
          have hmul : (β / (xLead₀ - x₀ - l)) * (xLead₀ - x₀ - l) = β :=
            div_mul_cancel₀ β hh₀.ne'
          nlinarith
  -- Monotone auxiliary Lyapunov function ψ(s)
  let ψ : ℝ → ℝ :=
    fun s ↦ v s + β / max dMin (h s) - (β / dMin ^ 2) * min dMin (h s) - α * V.vMax * s
  have hψ_cont : ContinuousOn ψ (Icc 0 T) := by
    have hmax_cont : ContinuousOn (fun s ↦ max dMin (h s)) (Icc 0 T) :=
      continuousOn_const.sup hh_cont
    have hmin_cont : ContinuousOn (fun s ↦ min dMin (h s)) (Icc 0 T) :=
      continuousOn_const.inf hh_cont
    have hden_ne : ∀ s ∈ Icc (0 : ℝ) T, max dMin (h s) ≠ 0 :=
      fun s _ ↦ (lt_of_lt_of_le hdMin (le_max_left _ _)).ne'
    exact ((hv_cont.add (continuousOn_const.div hmax_cont hden_ne)).sub
      (continuousOn_const.mul hmin_cont)).sub (continuousOn_const.mul continuousOn_id)
  have hψ_deriv : ∀ s ∈ Ioo (0 : ℝ) T,
      HasDerivAt ψ (α * (V (max dMin (h s)) - v s) - α * V.vMax) s := by
    intro s hs
    have hs_mem : s ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self hs
    have hv_at : HasDerivAt v (bandoAcc α β V (max dMin (h s)) (v s) (vLead s)) s := by
      have := hv_deriv_clamped s hs_mem
      rw [clampVel_eq_self ⟨hv_nonneg s hs_mem, hv_le_vCap s hs_mem⟩] at this
      exact this.hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    have hh_at : HasDerivAt h (vLead s - v s) s :=
      (hh_deriv s hs_mem).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    rcases lt_trichotomy (h s) dMin with hlt | heq | hgt
    · have hev : ∀ᶠ u in 𝓝 s, h u < dMin := hh_at.continuousAt.eventually (Iio_mem_nhds hlt)
      have hmax_eq : (fun u ↦ β / max dMin (h u)) =ᶠ[𝓝 s] fun _ ↦ β / dMin :=
        hev.mono fun u hu ↦ by simp only [max_eq_left hu.le]
      have hmin_eq : (fun u ↦ (β / dMin ^ 2) * min dMin (h u)) =ᶠ[𝓝 s]
          fun u ↦ (β / dMin ^ 2) * h u :=
        hev.mono fun u hu ↦ by simp only [min_eq_right hu.le]
      have hd1 : HasDerivAt (fun u ↦ β / max dMin (h u)) 0 s :=
        (hasDerivAt_const s (β / dMin)).congr_of_eventuallyEq hmax_eq
      have hd2 : HasDerivAt (fun u ↦ (β / dMin ^ 2) * min dMin (h u))
          ((β / dMin ^ 2) * (vLead s - v s)) s := by
        convert (((hasDerivAt_const s (β / dMin ^ 2)).mul hh_at).congr_of_eventuallyEq
          hmin_eq) using 1
        ring
      have hd3 : HasDerivAt (fun u ↦ α * V.vMax * u) (α * V.vMax) s := by
        simpa using (hasDerivAt_id s).const_mul (α * V.vMax)
      convert ((hv_at.add hd1).sub hd2).sub hd3 using 1
      rw [max_eq_left hlt.le]
      simp only [bandoAcc_apply]
      ring
    · -- At h s = dMin, both one-sided limits of the slope equal -(β / dMin ^ 2) * (vLead s - v s)
      have hslope : HasDerivAt (fun u ↦ β / max dMin (h u) - (β / dMin ^ 2) * min dMin (h u))
          (-(β / dMin ^ 2) * (vLead s - v s)) s := by
        have h_id : (fun u ↦ β / max dMin (h u) - (β / dMin ^ 2) * min dMin (h u) -
            (β / max dMin (h s) - (β / dMin ^ 2) * min dMin (h s))) =
            fun u ↦ -(β / (dMin * max dMin (h u))) * (h u - h s) := by
          ext u
          simp only [heq, max_self, min_self]
          have hdMin_ne : dMin ≠ 0 := hdMin.ne'
          rcases le_total dMin (h u) with hle | hge
          · have hhu_ne : h u ≠ 0 := (lt_of_lt_of_le hdMin hle).ne'
            rw [max_eq_right hle, min_eq_left hle]
            calc β / h u - (β / dMin ^ 2) * dMin - (β / dMin - (β / dMin ^ 2) * dMin)
                = β / h u - β / dMin := by ring
              _ = -(β / (dMin * h u)) * (h u - dMin) := by
                field_simp [hdMin_ne, hhu_ne]; ring
          · rw [max_eq_left hge, min_eq_right hge]
            calc β / dMin - (β / dMin ^ 2) * h u - (β / dMin - (β / dMin ^ 2) * dMin)
                = -(β / dMin ^ 2) * (h u - dMin) := by ring
              _ = -(β / (dMin * dMin)) * (h u - dMin) := by rw [sq]
        have h1 : Tendsto (fun u ↦ -(β / (dMin * max dMin (h u)))) (𝓝[≠] s)
            (𝓝 (-(β / dMin ^ 2))) := by
          have hc : ContinuousAt (fun u ↦ -(β / (dMin * max dMin (h u)))) s := by
            refine ContinuousAt.neg (ContinuousAt.div continuousAt_const
              (continuousAt_const.mul (continuousAt_const.max hh_at.continuousAt)) ?_)
            simp [heq, hdMin.ne']
          convert hc.tendsto.mono_left nhdsWithin_le_nhds using 2
          simp [heq, sq]
        have h2 : Tendsto (fun u ↦ (u - s)⁻¹ * (h u - h s)) (𝓝[≠] s) (𝓝 (vLead s - v s)) := by
          have h2_raw := hasDerivAt_iff_tendsto_slope.mp hh_at
          have h2_eq : slope h s = fun u ↦ (u - s)⁻¹ * (h u - h s) :=
            funext fun u ↦ (slope_def_field h s u).trans (div_eq_inv_mul _ _)
          rwa [h2_eq] at h2_raw
        rw [hasDerivAt_iff_tendsto_slope]
        have hslope_eq : slope (fun u ↦ β / max dMin (h u) - (β / dMin ^ 2) * min dMin (h u)) s =
            fun u ↦ -(β / (dMin * max dMin (h u))) * ((u - s)⁻¹ * (h u - h s)) := by
          ext u
          simp only [slope_def_field]
          rw [congrFun h_id u]
          ring
        rw [hslope_eq]
        exact h1.mul h2
      have hd3 : HasDerivAt (fun u ↦ α * V.vMax * u) (α * V.vMax) s := by
        simpa using (hasDerivAt_id s).const_mul (α * V.vMax)
      refine (((hv_at.add hslope).sub hd3).congr_of_eventuallyEq
        (Eventually.of_forall fun u ↦ by dsimp [ψ]; ring)).congr_deriv ?_
      rw [heq, max_self]
      simp only [bandoAcc_apply]
      ring
    · have hev : ∀ᶠ u in 𝓝 s, dMin < h u := hh_at.continuousAt.eventually (Ioi_mem_nhds hgt)
      have hmax_eq : (fun u ↦ β / max dMin (h u)) =ᶠ[𝓝 s] fun u ↦ β / h u :=
        hev.mono fun u hu ↦ by simp only [max_eq_right hu.le]
      have hmin_eq : (fun u ↦ (β / dMin ^ 2) * min dMin (h u)) =ᶠ[𝓝 s]
          fun _ ↦ (β / dMin ^ 2) * dMin :=
        hev.mono fun u hu ↦ by simp only [min_eq_left hu.le]
      have hd1 : HasDerivAt (fun u ↦ β / max dMin (h u))
          (-(β * (vLead s - v s)) / h s ^ 2) s := by
        convert (((hasDerivAt_const s β).div hh_at (lt_trans hdMin hgt).ne').congr_of_eventuallyEq
          hmax_eq) using 1
        ring
      have hd2 : HasDerivAt (fun u ↦ (β / dMin ^ 2) * min dMin (h u)) 0 s :=
        (hasDerivAt_const s ((β / dMin ^ 2) * dMin)).congr_of_eventuallyEq hmin_eq
      have hd3 : HasDerivAt (fun u ↦ α * V.vMax * u) (α * V.vMax) s := by
        simpa using (hasDerivAt_id s).const_mul (α * V.vMax)
      refine ((((hv_at.add hd1).sub hd2).sub hd3).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      rw [max_eq_right hgt.le]
      simp only [bandoAcc_apply]
      ring
  have hψ_anti : AntitoneOn ψ (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hψ_cont
      (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · have hs' : s ∈ Ioo 0 T := by simpa [interior_Icc] using hs
      exact (hψ_deriv s hs').differentiableAt.differentiableWithinAt
    · have hs' : s ∈ Ioo 0 T := by simpa [interior_Icc] using hs
      rw [(hψ_deriv s hs').deriv]
      have hs_mem : s ∈ Icc 0 T := Ioo_subset_Icc_self hs'
      have hV_le := V.le_vMax (le_trans hdMin.le (le_max_left dMin (h s)))
      have hv_nn := hv_nonneg s hs_mem
      nlinarith
  have hdMin_le_h : ∀ t ∈ Icc (0 : ℝ) T, dMin ≤ h t := by
    intro t ht
    by_contra hlt
    push Not at hlt
    have hψ_le := hψ_anti (⟨le_rfl, hT.le⟩ : (0 : ℝ) ∈ Icc 0 T) ht ht.1
    have hψ0 : ψ 0 = v₀ + β / (xLead₀ - x₀ - l) - (β / dMin ^ 2) * dMin := by
      dsimp [ψ]
      rw [max_eq_right hdMin_le_h0, min_eq_left hdMin_le_h0, hv0, hh0_eq]
      ring
    have hψt : ψ t = v t + β / dMin - (β / dMin ^ 2) * h t - α * V.vMax * t := by
      change v t + β / max dMin (h t) - (β / dMin ^ 2) * min dMin (h t) - α * V.vMax * t = _
      rw [max_eq_left hlt.le, min_eq_right hlt.le]
    rw [hψ0, hψt] at hψ_le
    have hterm1 : (β / dMin ^ 2) * dMin = β / dMin := by field_simp
    have hstrict : (β / dMin ^ 2) * h t < β / dMin := by
      calc (β / dMin ^ 2) * h t < (β / dMin ^ 2) * dMin := by
            exact mul_lt_mul_of_pos_left hlt (by positivity)
        _ = β / dMin := hterm1
    have hden : 0 < v₀ + β / (xLead₀ - x₀ - l) + α * V.vMax * T := by
      have : 0 < β / (xLead₀ - x₀ - l) := div_pos hβ hh₀
      have : 0 ≤ α * V.vMax * T := mul_nonneg (mul_nonneg hα.le V.vMax_pos.le) hT.le
      linarith
    have hdef : β / dMin = v₀ + β / (xLead₀ - x₀ - l) + α * V.vMax * T := by
      dsimp [dMin, finiteHorizonHeadwayBound]
      rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hβ.ne']
    have hvt_nonneg := hv_nonneg t ht
    have hαt : α * V.vMax * t ≤ α * V.vMax * T :=
      mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hα.le V.vMax_pos.le)
    linarith
  have hv_deriv : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt v (bandoAcc α β V (xLead t - x t - l) (v t) (vLead t)) (Icc 0 T) t := by
    intro t ht
    have := hv_deriv_clamped t ht
    rw [clampVel_eq_self ⟨hv_nonneg t ht, hv_le_vCap t ht⟩,
      max_eq_right (hdMin_le_h t ht)] at this
    exact this
  have hbound_t : ∀ t ∈ Icc (0 : ℝ) T,
      finiteHorizonHeadwayBound α β V.vMax (xLead₀ - x₀ - l) v₀ t ≤ xLead t - x t - l := by
    intro t ht
    let φ : ℝ → ℝ := fun s ↦ v s + β / h s - α * V.vMax * s
    have hφ_cont : ContinuousOn φ (Icc 0 t) := by
      have hden_ne : ∀ s ∈ Icc (0 : ℝ) t, h s ≠ 0 :=
        fun s hs ↦ (lt_of_lt_of_le hdMin (hdMin_le_h s (Icc_subset_Icc_right ht.2 hs))).ne'
      exact ((hv_cont.mono (Icc_subset_Icc_right ht.2)).add
        (continuousOn_const.div (hh_cont.mono (Icc_subset_Icc_right ht.2)) hden_ne)).sub
        (continuousOn_const.mul continuousOn_id)
    have hφ_deriv : ∀ s ∈ Ioo (0 : ℝ) t,
        HasDerivAt φ (α * (V (h s) - v s) - α * V.vMax) s := by
      intro s hs
      have hs_mem : s ∈ Icc (0 : ℝ) T := Icc_subset_Icc_right ht.2 (Ioo_subset_Icc_self hs)
      have hv_at := (hv_deriv s hs_mem).hasDerivAt
        (Icc_mem_nhds hs.1 (lt_of_lt_of_le hs.2 ht.2))
      have hh_at := (hh_deriv s hs_mem).hasDerivAt
        (Icc_mem_nhds hs.1 (lt_of_lt_of_le hs.2 ht.2))
      have hh_pos := lt_of_lt_of_le hdMin (hdMin_le_h s hs_mem)
      have hdiv := (hasDerivAt_const s β).div hh_at hh_pos.ne'
      have hd3 : HasDerivAt (fun u ↦ α * V.vMax * u) (α * V.vMax) s := by
        simpa using (hasDerivAt_id s).const_mul (α * V.vMax)
      convert (hv_at.add hdiv).sub hd3 using 1
      simp only [bandoAcc_apply, h]
      ring
    have hφ_anti : AntitoneOn φ (Icc 0 t) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hφ_cont
        (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · have hs' : s ∈ Ioo 0 t := by simpa [interior_Icc] using hs
        exact (hφ_deriv s hs').differentiableAt.differentiableWithinAt
      · have hs' : s ∈ Ioo 0 t := by simpa [interior_Icc] using hs
        rw [(hφ_deriv s hs').deriv]
        have hs_mem : s ∈ Icc (0 : ℝ) T := Icc_subset_Icc_right ht.2 (Ioo_subset_Icc_self hs')
        have hh_pos := lt_of_lt_of_le hdMin (hdMin_le_h s hs_mem)
        have hV_le := V.le_vMax hh_pos.le
        have hv_nn := hv_nonneg s hs_mem
        nlinarith
    have hφ_le := hφ_anti (⟨le_rfl, ht.1⟩ : (0 : ℝ) ∈ Icc 0 t) (⟨ht.1, le_rfl⟩ : t ∈ Icc 0 t) ht.1
    have hφ0 : φ 0 = v₀ + β / (xLead₀ - x₀ - l) := by
      change v 0 + β / h 0 - α * V.vMax * 0 = _
      rw [hv0, hh0_eq, mul_zero, sub_zero]
    rw [hφ0] at hφ_le
    have hbeta_div : β / h t ≤ v₀ + β / (xLead₀ - x₀ - l) + α * V.vMax * t := by
      dsimp [φ] at hφ_le
      linarith [hv_nonneg t ht]
    have hh_pos := lt_of_lt_of_le hdMin (hdMin_le_h t ht)
    have hden_pos : 0 < v₀ + β / (xLead₀ - x₀ - l) + α * V.vMax * t := by
      have : 0 < β / (xLead₀ - x₀ - l) := div_pos hβ hh₀
      have : 0 ≤ α * V.vMax * t := mul_nonneg (mul_nonneg hα.le V.vMax_pos.le) ht.1
      linarith
    change finiteHorizonHeadwayBound α β V.vMax (xLead₀ - x₀ - l) v₀ t ≤ h t
    unfold finiteHorizonHeadwayBound
    rw [div_le_iff₀ hden_pos]
    have hmul := (div_le_iff₀ hh_pos).mp hbeta_div
    nlinarith
  have hint_eq : ∀ t ∈ Icc (0 : ℝ) T,
      x t = x₀ + ∫ s in (0 : ℝ)..t, v s ∧
      v t = v₀ + ∫ s in (0 : ℝ)..t,
        bandoAcc α β V (xLead s - x s - l) (v s) (vLead s) := by
    intro t ht
    refine ⟨?_, ?_⟩
    · have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
        (hx_cont.mono (Icc_subset_Icc_right ht.2))
        (fun s hs ↦ (hx_deriv s (Icc_subset_Icc_right ht.2 (Ioo_subset_Icc_self hs))).hasDerivAt
          (Icc_mem_nhds hs.1 (lt_of_lt_of_le hs.2 ht.2)))
        ((hv_cont.mono (uIcc_subset_Icc ⟨le_rfl, hT.le⟩ ht)).intervalIntegrable)
      linarith [hx0]
    · have hacc_cont : ContinuousOn (fun s ↦ bandoAcc α β V (xLead s - x s - l) (v s) (vLead s))
          (Icc 0 T) := by
        simp only [bandoAcc_apply]
        have hV_c : ContinuousOn (fun s ↦ V (xLead s - x s - l)) (Icc 0 T) :=
          V.continuousOn.comp hh_cont fun s hs ↦ le_trans hdMin.le (hdMin_le_h s hs)
        have hden_ne : ∀ s ∈ Icc (0 : ℝ) T, (xLead s - x s - l) ^ 2 ≠ 0 :=
          fun s hs ↦ pow_ne_zero 2 (lt_of_lt_of_le hdMin (hdMin_le_h s hs)).ne'
        exact (continuousOn_const.mul (hV_c.sub hv_cont)).add
          (continuousOn_const.mul ((hvLead_cont.sub hv_cont).div (hh_cont.pow 2) hden_ne))
      have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
        (hv_cont.mono (Icc_subset_Icc_right ht.2))
        (fun s hs ↦ (hv_deriv s (Icc_subset_Icc_right ht.2 (Ioo_subset_Icc_self hs))).hasDerivAt
          (Icc_mem_nhds hs.1 (lt_of_lt_of_le hs.2 ht.2)))
        ((hacc_cont.mono (uIcc_subset_Icc ⟨le_rfl, hT.le⟩ ht)).intervalIntegrable)
      linarith [hv0]
  refine ⟨(x, v), ⟨?_, ?_, hx0, hv0, fun t ht ↦
      ⟨⟨hv_nonneg t ht, hv_le_vCap t ht⟩, hbound_t t ht,
        hx_deriv t ht, hv_deriv t ht⟩, hint_eq⟩, ?_⟩
  · intro t; dsimp [x]; split_ifs <;> first | rfl | linarith
  · intro t; dsimp [v]; split_ifs <;> first | rfl | linarith
  · rintro ⟨y, w⟩ ⟨hy_ext, hw_ext, hy0, hw0, hyw_prop, _⟩
    dsimp only at hy_ext hw_ext hy0 hw0 hyw_prop
    have h_eq_Icc : ∀ t ∈ Icc (0 : ℝ) T, (y t, w t) = (x t, v t) := by
      have huniq := ODE_solution_unique_of_mem_Icc_right (v := F) (s := fun _ ↦ univ) (K := K)
        (fun t ht ↦ (hK t (Ico_subset_Icc_self ht)).lipschitzOnWith)
        (ContinuousOn.prodMk (fun t ht ↦ (hyw_prop t ht).2.2.1.continuousWithinAt)
          (fun t ht ↦ (hyw_prop t ht).2.2.2.continuousWithinAt))
        (fun t ht ↦ by
          have hs := hyw_prop t (Ico_subset_Icc_self ht)
          have hmem_nhds : Icc 0 T ∈ 𝓝[Ici t] t :=
            Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)
          have h1 := hs.2.2.1.mono_of_mem_nhdsWithin hmem_nhds
          have h2 := hs.2.2.2.mono_of_mem_nhdsWithin hmem_nhds
          have hcl : F t (y t, w t) =
              (w t, bandoAcc α β V (xLead t - y t - l) (w t) (vLead t)) := by
            unfold F clampedTwoVehicleRHS
            rw [clampVel_eq_self hs.1, max_eq_right (le_trans
              (finiteHorizonHeadwayBound_antitone hα.le hβ V.vMax_pos.le hh₀ hv₀
                (a := t) (b := T) ht.1 hT.le ht.2.le) hs.2.1)]
          rw [hcl]
          exact h1.prodMk h2)
        (fun _ _ ↦ trivial)
        (hx_cont.prodMk hv_cont)
        (fun t ht ↦ by
          have hmem_nhds : Icc 0 T ∈ 𝓝[Ici t] t :=
            Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)
          have h1 := (hx_deriv t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin hmem_nhds
          have h2 := (hv_deriv t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin hmem_nhds
          have hcl : F t (x t, v t) =
              (v t, bandoAcc α β V (xLead t - x t - l) (v t) (vLead t)) := by
            unfold F clampedTwoVehicleRHS
            rw [clampVel_eq_self ⟨hv_nonneg t (Ico_subset_Icc_self ht),
              hv_le_vCap t (Ico_subset_Icc_self ht)⟩,
              max_eq_right (hdMin_le_h t (Ico_subset_Icc_self ht))]
          rw [hcl]
          exact h1.prodMk h2)
        (fun _ _ ↦ trivial)
        (Prod.ext (hy0.trans hx0.symm) (hw0.trans hv0.symm))
      exact fun t ht ↦ huniq ht
    ext t
    · dsimp
      rw [hy_ext t]
      split_ifs with h1 h2
      · simp [x, h1]
      · have hT_eq : y T = (p T).1 :=
          (congrArg Prod.fst (h_eq_Icc T ⟨hT.le, le_rfl⟩)).trans (hx_eq_p T ⟨hT.le, le_rfl⟩)
        simp [x, h1, h2, hT_eq]
      · push Not at h1 h2
        exact congrArg Prod.fst (h_eq_Icc t ⟨h1.le, h2.le⟩)
    · dsimp
      rw [hw_ext t]
      split_ifs with h1 h2
      · simp [v, h1]
      · have hT_eq : w T = (p T).2 :=
          (congrArg Prod.snd (h_eq_Icc T ⟨hT.le, le_rfl⟩)).trans (hv_eq_p T ⟨hT.le, le_rfl⟩)
        simp [v, h1, h2, hT_eq]
      · push Not at h1 h2
        exact congrArg Prod.snd (h_eq_Icc t ⟨h1.le, h2.le⟩)

private lemma isBandoFtLSol_continuousOn
    {N : ℕ} {α β l T : ℝ} {V : OptimalVelocityFn} {vLead : ℝ → ℝ}
    {x₀ v₀ : Fin (N + 1) → ℝ} {x v : Fin (N + 1) → ℝ → ℝ}
    (hT : 0 < T) (hvLead_cont : ContinuousOn vLead (Icc 0 T))
    (hsol : IsBandoFtLSol α β l V T vLead x₀ v₀ x v) :
    (∀ i : Fin (N + 1), ContinuousOn (v i) (Icc 0 T)) ∧
    (∀ i : Fin (N + 1), ContinuousOn (x i) (Icc 0 T)) := by
  have hv : ∀ i : Fin (N + 1), ContinuousOn (v i) (Icc 0 T) := by
    intro i
    refine Fin.cases ?_ (fun r ↦ ?_) i
    · exact hvLead_cont.congr fun s hs ↦ hsol.leader_vel s hs
    · have hprim := intervalIntegral.continuousOn_primitive_interval'
        (a := (0 : ℝ)) (b₁ := 0) (b₂ := T) (hsol.acc_integrable r.1 r.2) left_mem_uIcc
      rw [uIcc_of_le hT.le] at hprim
      exact ((continuousOn_const (c := v₀ r.succ)).add hprim).congr fun s hs ↦
        hsol.vel_eq r.1 r.2 s hs
  have hx : ∀ i : Fin (N + 1), ContinuousOn (x i) (Icc 0 T) := by
    intro i
    have hprim := intervalIntegral.continuousOn_primitive_interval'
      (a := (0 : ℝ)) (b₁ := 0) (b₂ := T) (hsol.vel_integrable i) left_mem_uIcc
    rw [uIcc_of_le hT.le] at hprim
    exact ((continuousOn_const (c := x₀ i)).add hprim).congr fun s hs ↦ hsol.pos_eq i s hs
  exact ⟨hv, hx⟩

private lemma isBandoFtLSol_hasDerivWithinAt
    {N : ℕ} {α β l T : ℝ} {V : OptimalVelocityFn} {vLead : ℝ → ℝ}
    {x₀ v₀ : Fin (N + 1) → ℝ} {x v : Fin (N + 1) → ℝ → ℝ}
    (hT : 0 < T) (hvLead_cont : ContinuousOn vLead (Icc 0 T))
    (hsol : IsBandoFtLSol α β l V T vLead x₀ v₀ x v) :
    (∀ i : Fin (N + 1), ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt (x i) (v i t) (Icc 0 T) t) ∧
    (∀ (k : ℕ) (hk : k < N), ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (v ⟨k + 1, Nat.succ_lt_succ hk⟩)
        (bandoAcc α β V
          (x ⟨k, Nat.lt_succ_of_lt hk⟩ t - x ⟨k + 1, Nat.succ_lt_succ hk⟩ t - l)
          (v ⟨k + 1, Nat.succ_lt_succ hk⟩ t) (v ⟨k, Nat.lt_succ_of_lt hk⟩ t))
        (Icc 0 T) t) := by
  obtain ⟨hv_cont, hx_cont⟩ := isBandoFtLSol_continuousOn hT hvLead_cont hsol
  have h0_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  refine ⟨fun i t ht ↦ ?_, fun k hk t ht ↦ ?_⟩
  · let vExt : ℝ → ℝ := fun s ↦ v i (max 0 (min T s))
    have hvExt_cont : Continuous vExt :=
      (hv_cont i).comp_continuous (continuous_const.sup (continuous_const.inf continuous_id))
        fun s ↦ ⟨le_max_left _ _, max_le hT.le (min_le_left _ _)⟩
    have hvExt_eq : ∀ s ∈ Icc (0 : ℝ) T, vExt s = v i s := fun s hs ↦ by
      dsimp [vExt]; rw [min_eq_right hs.2, max_eq_right hs.1]
    have hftc := intervalIntegral.integral_hasDerivAt_right
      (hvExt_cont.intervalIntegrable 0 t)
      (hvExt_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hvExt_cont.continuousAt
    have hcongr : EqOn (x i) (fun u ↦ x₀ i + ∫ s in (0 : ℝ)..u, vExt s) (Icc 0 T) := by
      intro u hu
      rw [hsol.pos_eq i u hu]
      congr 1
      exact intervalIntegral.integral_congr fun s hs ↦
        (hvExt_eq s (uIcc_subset_Icc h0_mem hu hs)).symm
    have hwd := ((hftc.const_add (x₀ i)).hasDerivWithinAt (s := Icc 0 T)).congr hcongr (hcongr ht)
    rwa [hvExt_eq t ht] at hwd
  · let xi := x ⟨k, Nat.lt_succ_of_lt hk⟩
    let xj := x ⟨k + 1, Nat.succ_lt_succ hk⟩
    let vi := v ⟨k, Nat.lt_succ_of_lt hk⟩
    let vj := v ⟨k + 1, Nat.succ_lt_succ hk⟩
    let acc : ℝ → ℝ := fun s ↦ bandoAcc α β V (xi s - xj s - l) (vj s) (vi s)
    have hacc_cont : ContinuousOn acc (Icc 0 T) := by
      simp only [acc, bandoAcc_apply]
      have hh_c : ContinuousOn (fun s ↦ xi s - xj s - l) (Icc 0 T) :=
        ((hx_cont _).sub (hx_cont _)).sub continuousOn_const
      have hV_c : ContinuousOn (fun s ↦ V (xi s - xj s - l)) (Icc 0 T) :=
        V.continuousOn.comp hh_c fun s hs ↦ (hsol.headway_pos k hk s hs).le
      have hden_ne : ∀ s ∈ Icc (0 : ℝ) T, (xi s - xj s - l) ^ 2 ≠ 0 :=
        fun s hs ↦ pow_ne_zero 2 (hsol.headway_pos k hk s hs).ne'
      exact (continuousOn_const.mul (hV_c.sub (hv_cont _))).add
        (continuousOn_const.mul (((hv_cont _).sub (hv_cont _)).div (hh_c.pow 2) hden_ne))
    let accExt : ℝ → ℝ := fun s ↦ acc (max 0 (min T s))
    have haccExt_cont : Continuous accExt :=
      hacc_cont.comp_continuous (continuous_const.sup (continuous_const.inf continuous_id))
        fun s ↦ ⟨le_max_left _ _, max_le hT.le (min_le_left _ _)⟩
    have haccExt_eq : ∀ s ∈ Icc (0 : ℝ) T, accExt s = acc s := fun s hs ↦ by
      dsimp [accExt]; rw [min_eq_right hs.2, max_eq_right hs.1]
    have hftc := intervalIntegral.integral_hasDerivAt_right
      (haccExt_cont.intervalIntegrable 0 t)
      (haccExt_cont.stronglyMeasurableAtFilter volume (𝓝 t)) haccExt_cont.continuousAt
    have hcongr : EqOn vj (fun u ↦ v₀ ⟨k + 1, Nat.succ_lt_succ hk⟩ +
        ∫ s in (0 : ℝ)..u, accExt s) (Icc 0 T) := by
      intro u hu
      dsimp only [vj]; rw [hsol.vel_eq k hk u hu]
      congr 1
      exact intervalIntegral.integral_congr fun s hs ↦
        (haccExt_eq s (uIcc_subset_Icc h0_mem hu hs)).symm
    have hwd := ((hftc.const_add (v₀ ⟨k + 1, Nat.succ_lt_succ hk⟩)).hasDerivWithinAt
      (s := Icc 0 T)).congr hcongr (hcongr ht)
    rwa [haccExt_eq t ht] at hwd

private lemma isBandoFtLSol_unique_on_Icc
    {N : ℕ} {α β l T vBound : ℝ} {V : OptimalVelocityFn} {vLead : ℝ → ℝ}
    {x₀ v₀ : Fin (N + 1) → ℝ} {x v x' v' : Fin (N + 1) → ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hT : 0 < T)
    (hvLead_cont : ContinuousOn vLead (Icc 0 T))
    (hvBound : V.vMax ≤ vBound)
    (hv₀ : ∀ i : Fin (N + 1), v₀ i ∈ Icc (0 : ℝ) vBound)
    (hsol : IsBandoFtLSol α β l V T vLead x₀ v₀ x v)
    (hsol' : IsBandoFtLSol α β l V T vLead x₀ v₀ x' v')
    (hh_bound : ∀ (k : ℕ) (hk : k < N), ∀ t ∈ Icc (0 : ℝ) T,
      finiteHorizonHeadwayBound α β V.vMax
        (x₀ ⟨k, Nat.lt_succ_of_lt hk⟩ - x₀ ⟨k + 1, Nat.succ_lt_succ hk⟩ - l)
        (v₀ ⟨k + 1, Nat.succ_lt_succ hk⟩) t ≤
        x ⟨k, Nat.lt_succ_of_lt hk⟩ t - x ⟨k + 1, Nat.succ_lt_succ hk⟩ t - l)
    (hv_bound : ∀ i : Fin (N + 1), ∀ t ∈ Icc (0 : ℝ) T, v i t ∈ Icc (0 : ℝ) vBound) :
    ∀ i : Fin (N + 1), ∀ t ∈ Icc (0 : ℝ) T, x' i t = x i t ∧ v' i t = v i t := by
  obtain ⟨hv_cont, hx_cont⟩ := isBandoFtLSol_continuousOn hT hvLead_cont hsol
  obtain ⟨hv'_cont, hx'_cont⟩ := isBandoFtLSol_continuousOn hT hvLead_cont hsol'
  obtain ⟨hx_deriv, hv_deriv⟩ := isBandoFtLSol_hasDerivWithinAt hT hvLead_cont hsol
  obtain ⟨hx'_deriv, hv'_deriv⟩ := isBandoFtLSol_hasDerivWithinAt hT hvLead_cont hsol'
  have h0_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have h_ind : ∀ (m : ℕ) (hm : m ≤ N), ∀ t ∈ Icc (0 : ℝ) T,
      x' ⟨m, Nat.lt_succ_of_le hm⟩ t = x ⟨m, Nat.lt_succ_of_le hm⟩ t ∧
      v' ⟨m, Nat.lt_succ_of_le hm⟩ t = v ⟨m, Nat.lt_succ_of_le hm⟩ t := by
    intro m
    induction m with
    | zero =>
      intro _ t ht
      have hv0 : v' 0 t = v 0 t :=
        (hsol'.leader_vel t ht).trans (hsol.leader_vel t ht).symm
      have hx0 : x' 0 t = x 0 t := by
        rw [hsol'.pos_eq 0 t ht, hsol.pos_eq 0 t ht]
        congr 1
        exact intervalIntegral.integral_congr fun s hs ↦ by
          have hs_mem := uIcc_subset_Icc h0_mem ht hs
          exact (hsol'.leader_vel s hs_mem).trans (hsol.leader_vel s hs_mem).symm
      exact ⟨hx0, hv0⟩
    | succ k ih =>
      intro hk
      have hk_lt : k < N := hk
      have h_prev := ih hk_lt.le
      let i : Fin (N + 1) := ⟨k, Nat.lt_succ_of_lt hk_lt⟩
      let j : Fin (N + 1) := ⟨k + 1, Nat.succ_lt_succ hk_lt⟩
      have hv'_le : ∀ t ∈ Icc (0 : ℝ) T, v' j t ≤ vBound := by
        refine barrier_le_of_derivWithin_nonpos
          (f' := fun s ↦ bandoAcc α β V (x' i s - x' j s - l) (v' j s) (v' i s))
          (hv'_cont j) ?_ ?_
        · have hvj0 := hsol'.vel_eq k hk_lt 0 h0_mem
          simp only [intervalIntegral.integral_same, add_zero] at hvj0
          rw [hvj0]
          exact (hv₀ j).2
        · intro s hs hgt
          have hs_mem : s ∈ Icc 0 T := ⟨hs.1.le, hs.2⟩
          refine ⟨hv'_deriv k hk_lt s hs_mem, ?_⟩
          simp only [bandoAcc_apply]
          have hh_pos := hsol'.headway_pos k hk_lt s hs_mem
          have hV_le := le_trans (V.le_vMax hh_pos.le) hvBound
          have hvi_le : v' i s ≤ vBound := by
            rw [(h_prev s hs_mem).2]
            exact (hv_bound i s hs_mem).2
          have h1 : α * (V (x' i s - x' j s - l) - v' j s) ≤ 0 := by nlinarith
          have h2 : β * ((v' i s - v' j s) / (x' i s - x' j s - l) ^ 2) ≤ 0 := by
            have : (v' i s - v' j s) / (x' i s - x' j s - l) ^ 2 ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
            nlinarith
          linarith
      have hh'_cont : ContinuousOn (fun t ↦ x' i t - x' j t - l) (Icc 0 T) :=
        ((hx'_cont i).sub (hx'_cont j)).sub continuousOn_const
      obtain ⟨tMin, htMin_mem, htMin_min⟩ :=
        isCompact_Icc.exists_isMinOn ⟨0, h0_mem⟩ hh'_cont
      have htMin_pos : 0 < x' i tMin - x' j tMin - l :=
        hsol'.headway_pos k hk_lt tMin htMin_mem
      let h₀j := x₀ i - x₀ j - l
      have hh₀j_pos : 0 < h₀j := by
        have hpos0 := hsol.headway_pos k hk_lt 0 h0_mem
        have hpi0 := hsol.pos_eq i 0 h0_mem
        have hpj0 := hsol.pos_eq j 0 h0_mem
        simp only [intervalIntegral.integral_same, add_zero] at hpi0 hpj0
        simpa [h₀j, i, j, hpi0, hpj0] using hpos0
      let dMinSol := finiteHorizonHeadwayBound α β V.vMax h₀j (v₀ j) T
      have hdMinSol_pos : 0 < dMinSol :=
        finiteHorizonHeadwayBound_pos hα hβ V.vMax_pos hh₀j_pos (hv₀ j).1 hT.le
      let dMin := min (x' i tMin - x' j tMin - l) dMinSol
      have hdMin_pos : 0 < dMin := lt_min htMin_pos hdMinSol_pos
      have hdMin_le_h' : ∀ t ∈ Icc (0 : ℝ) T, dMin ≤ x' i t - x' j t - l :=
        fun t ht ↦ le_trans (min_le_left _ _) (htMin_min ht)
      have hdMin_le_h : ∀ t ∈ Icc (0 : ℝ) T, dMin ≤ x i t - x j t - l := by
        intro t ht
        have h1 : dMinSol ≤ finiteHorizonHeadwayBound α β V.vMax h₀j (v₀ j) t :=
          finiteHorizonHeadwayBound_antitone hα.le hβ V.vMax_pos.le hh₀j_pos (hv₀ j).1
            ht.1 hT.le ht.2
        exact le_trans (min_le_right _ _) (le_trans h1 (hh_bound k hk_lt t ht))
      let F := clampedTwoVehicleRHS α β l dMin vBound V (x i) (v i)
      obtain ⟨K, hK⟩ := clampedTwoVehicleRHS_lipschitz hα hβ hdMin_pos V hvBound (x i) (v i)
        (hv_bound i)
      have huniq := ODE_solution_unique_of_mem_Icc_right (v := F) (s := fun _ ↦ univ) (K := K)
        (fun t ht ↦ (hK t (Ico_subset_Icc_self ht)).lipschitzOnWith)
        ((hx'_cont j).prodMk (hv'_cont j))
        (fun t ht ↦ by
          have ht_mem : t ∈ Icc 0 T := Ico_subset_Icc_self ht
          have hmem_nhds : Icc 0 T ∈ 𝓝[Ici t] t :=
            Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)
          have h1 := (hx'_deriv j t ht_mem).mono_of_mem_nhdsWithin hmem_nhds
          have h2 := (hv'_deriv k hk_lt t ht_mem).mono_of_mem_nhdsWithin hmem_nhds
          have hcl : F t (x' j t, v' j t) =
              (v' j t, bandoAcc α β V (x' i t - x' j t - l) (v' j t) (v' i t)) := by
            unfold F clampedTwoVehicleRHS
            rw [clampVel_eq_self ⟨hsol'.vel_nonneg j t ht_mem, hv'_le t ht_mem⟩,
              ← (h_prev t ht_mem).1, ← (h_prev t ht_mem).2,
              max_eq_right (hdMin_le_h' t ht_mem)]
          rw [hcl]
          exact h1.prodMk h2)
        (fun _ _ ↦ trivial)
        ((hx_cont j).prodMk (hv_cont j))
        (fun t ht ↦ by
          have ht_mem : t ∈ Icc 0 T := Ico_subset_Icc_self ht
          have hmem_nhds : Icc 0 T ∈ 𝓝[Ici t] t :=
            Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)
          have h1 := (hx_deriv j t ht_mem).mono_of_mem_nhdsWithin hmem_nhds
          have h2 := (hv_deriv k hk_lt t ht_mem).mono_of_mem_nhdsWithin hmem_nhds
          have hcl : F t (x j t, v j t) =
              (v j t, bandoAcc α β V (x i t - x j t - l) (v j t) (v i t)) := by
            unfold F clampedTwoVehicleRHS
            rw [clampVel_eq_self (hv_bound j t ht_mem), max_eq_right (hdMin_le_h t ht_mem)]
          rw [hcl]
          exact h1.prodMk h2)
        (fun _ _ ↦ trivial)
        (by
          have hpx'0 := hsol'.pos_eq j 0 h0_mem
          have hpx0 := hsol.pos_eq j 0 h0_mem
          have hvx'0 := hsol'.vel_eq k hk_lt 0 h0_mem
          have hvx0 := hsol.vel_eq k hk_lt 0 h0_mem
          simp only [intervalIntegral.integral_same, add_zero] at hpx'0 hpx0 hvx'0 hvx0
          exact Prod.ext (hpx'0.trans hpx0.symm) (hvx'0.trans hvx0.symm))
      intro t ht
      have hpair := huniq ht
      exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
  intro i t ht
  exact h_ind i.1 (Nat.lt_succ_iff.mp i.2) t ht

/-- Finite-horizon well-posedness for the $N + 1$-vehicle Bando--Follow-the-Leader system on
$[0, T]$ (Theorem 2.6): existence and uniqueness on $[0, T]$ of a solution $(x, v)$ satisfying
`IsBandoFtLSol` together with explicit positive space headway lower bounds
$h_{k+1}(t) \ge d_{k+1,\min}(t) > 0$, bounded velocities
$0 \le v_i(t) \le \max\{v_{\max}, \max_j v_{0,j}\}$, and bounded accelerations on $[0, T]$. -/
theorem existsUnique_finiteHorizon
    {N : ℕ} {α β l T : ℝ} {V : OptimalVelocityFn} {vLead : ℝ → ℝ} {x₀ v₀ : Fin (N + 1) → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hT : 0 < T)
    (hvLead_cont : ContinuousOn vLead (Icc 0 T))
    (hvLead : ∀ t ∈ Icc (0 : ℝ) T, vLead t ∈ Icc (0 : ℝ) V.vMax)
    (hv₀ : ∀ i : Fin (N + 1), 0 ≤ v₀ i)
    (hh₀ : ∀ (k : ℕ) (hk : k < N),
      0 < x₀ ⟨k, Nat.lt_succ_of_lt hk⟩ - x₀ ⟨k + 1, Nat.succ_lt_succ hk⟩ - l) :
    ∃ (x v : Fin (N + 1) → ℝ → ℝ),
      IsBandoFtLSol α β l V T vLead x₀ v₀ x v ∧
      (∀ i : Fin (N + 1), ContinuousOn (v i) (Icc 0 T)) ∧
      (∀ (k : ℕ) (hk : k < N), ∀ t ∈ Icc (0 : ℝ) T,
        finiteHorizonHeadwayBound α β V.vMax
          (x₀ ⟨k, Nat.lt_succ_of_lt hk⟩ - x₀ ⟨k + 1, Nat.succ_lt_succ hk⟩ - l)
          (v₀ ⟨k + 1, Nat.succ_lt_succ hk⟩) t ≤
          x ⟨k, Nat.lt_succ_of_lt hk⟩ t - x ⟨k + 1, Nat.succ_lt_succ hk⟩ t - l) ∧
      (∀ i : Fin (N + 1), ∀ t ∈ Icc (0 : ℝ) T,
        v i t ∈ Icc (0 : ℝ) (max V.vMax (Finset.univ.sup' Finset.univ_nonempty v₀))) ∧
      (∃ M : ℝ, 0 ≤ M ∧ ∀ (k : ℕ) (hk : k < N), ∀ t ∈ Icc (0 : ℝ) T,
        |bandoAcc α β V
          (x ⟨k, Nat.lt_succ_of_lt hk⟩ t - x ⟨k + 1, Nat.succ_lt_succ hk⟩ t - l)
          (v ⟨k + 1, Nat.succ_lt_succ hk⟩ t) (v ⟨k, Nat.lt_succ_of_lt hk⟩ t)| ≤ M) ∧
      (∀ (x' v' : Fin (N + 1) → ℝ → ℝ),
        IsBandoFtLSol α β l V T vLead x₀ v₀ x' v' →
        ∀ i : Fin (N + 1), ∀ t ∈ Icc (0 : ℝ) T, x' i t = x i t ∧ v' i t = v i t) := by
  have h_ind : ∀ (N : ℕ) (vBound : ℝ), V.vMax ≤ vBound →
      ∀ (x₀ v₀ : Fin (N + 1) → ℝ),
      (∀ i : Fin (N + 1), v₀ i ∈ Icc (0 : ℝ) vBound) →
      (∀ (k : ℕ) (hk : k < N),
        0 < x₀ ⟨k, Nat.lt_succ_of_lt hk⟩ - x₀ ⟨k + 1, Nat.succ_lt_succ hk⟩ - l) →
      ∃ (x v : Fin (N + 1) → ℝ → ℝ),
        IsBandoFtLSol α β l V T vLead x₀ v₀ x v ∧
        (∀ i : Fin (N + 1), ContinuousOn (x i) (Icc 0 T)) ∧
        (∀ i : Fin (N + 1), ContinuousOn (v i) (Icc 0 T)) ∧
        (∀ (k : ℕ) (hk : k < N), ∀ t ∈ Icc (0 : ℝ) T,
          finiteHorizonHeadwayBound α β V.vMax
            (x₀ ⟨k, Nat.lt_succ_of_lt hk⟩ - x₀ ⟨k + 1, Nat.succ_lt_succ hk⟩ - l)
            (v₀ ⟨k + 1, Nat.succ_lt_succ hk⟩) t ≤
            x ⟨k, Nat.lt_succ_of_lt hk⟩ t - x ⟨k + 1, Nat.succ_lt_succ hk⟩ t - l) ∧
        (∀ i : Fin (N + 1), ∀ t ∈ Icc (0 : ℝ) T, v i t ∈ Icc (0 : ℝ) vBound) ∧
        (∃ M : ℝ, 0 ≤ M ∧ ∀ (k : ℕ) (hk : k < N), ∀ t ∈ Icc (0 : ℝ) T,
          |bandoAcc α β V
            (x ⟨k, Nat.lt_succ_of_lt hk⟩ t - x ⟨k + 1, Nat.succ_lt_succ hk⟩ t - l)
            (v ⟨k + 1, Nat.succ_lt_succ hk⟩ t) (v ⟨k, Nat.lt_succ_of_lt hk⟩ t)| ≤ M) := by
    intro N
    induction N with
    | zero =>
      intro vBound hvBound x₀ v₀ _ _
      let x : Fin 1 → ℝ → ℝ := fun _ t ↦ x₀ 0 + ∫ s in (0 : ℝ)..t, vLead s
      let v : Fin 1 → ℝ → ℝ := fun _ ↦ vLead
      have hint : ∀ a ∈ Icc (0 : ℝ) T, ∀ b ∈ Icc (0 : ℝ) T,
          IntervalIntegrable vLead volume a b :=
        fun a ha b hb ↦ (hvLead_cont.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
      have hx0_cont : ContinuousOn (fun t ↦ x₀ 0 + ∫ s in (0 : ℝ)..t, vLead s) (Icc 0 T) := by
        let vLeadExt : ℝ → ℝ := fun s ↦ vLead (max 0 (min T s))
        have hvLeadExt_cont : Continuous vLeadExt :=
          hvLead_cont.comp_continuous (continuous_const.sup (continuous_const.inf continuous_id))
            fun s ↦ ⟨le_max_left _ _, max_le hT.le (min_le_left _ _)⟩
        have hvLeadExt_eq : ∀ s ∈ Icc (0 : ℝ) T, vLeadExt s = vLead s := fun s hs ↦ by
          dsimp [vLeadExt]; rw [min_eq_right hs.2, max_eq_right hs.1]
        have hcont : ContinuousOn (fun t ↦ x₀ 0 + ∫ s in (0 : ℝ)..t, vLeadExt s) (Icc 0 T) := by
          refine continuousOn_const.add fun t _ ↦ ?_
          exact (intervalIntegral.integral_hasDerivAt_right
            (hvLeadExt_cont.intervalIntegrable 0 t)
            (hvLeadExt_cont.stronglyMeasurableAtFilter volume (𝓝 t))
            hvLeadExt_cont.continuousAt).continuousAt.continuousWithinAt
        exact hcont.congr fun t ht ↦ by
          congr 1
          exact intervalIntegral.integral_congr fun s hs ↦
            (hvLeadExt_eq s (uIcc_subset_Icc ⟨le_rfl, hT.le⟩ ht hs)).symm
      refine ⟨x, v, ?_, fun i ↦ by fin_cases i; exact hx0_cont,
        fun i ↦ by fin_cases i; exact hvLead_cont,
        fun k hk ↦ (Nat.not_lt_zero k hk).elim,
        fun i t ht ↦ by fin_cases i; exact ⟨(hvLead t ht).1, (hvLead t ht).2.trans hvBound⟩,
        ⟨0, le_rfl, fun k hk ↦ (Nat.not_lt_zero k hk).elim⟩⟩
      exact
        { leader_vel := fun _ _ ↦ rfl
          vel_nonneg := fun i t ht ↦ by fin_cases i; exact (hvLead t ht).1
          headway_pos := fun k hk ↦ (Nat.not_lt_zero k hk).elim
          vel_integrable := fun i ↦ by
            fin_cases i
            exact hint 0 ⟨le_rfl, hT.le⟩ T ⟨hT.le, le_rfl⟩
          pos_eq := fun i t ht ↦ by fin_cases i; rfl
          acc_integrable := fun k hk ↦ (Nat.not_lt_zero k hk).elim
          vel_eq := fun k hk ↦ (Nat.not_lt_zero k hk).elim }
    | succ n ih =>
      intro vBound hvBound x₀ v₀ hv₀ hh₀
      let x₀' : Fin (n + 1) → ℝ := fun i ↦ x₀ i.castSucc
      let v₀' : Fin (n + 1) → ℝ := fun i ↦ v₀ i.castSucc
      obtain ⟨x', v', hsol', hx'_cont, hv'_cont, hh_bound', hv_bound', ⟨M', hM', hacc_bound'⟩⟩ :=
        ih vBound hvBound x₀' v₀' (fun i ↦ hv₀ i.castSucc)
          (fun k hk ↦ hh₀ k (Nat.lt_succ_of_lt hk))
      have hh_last₀ : 0 < x₀' (Fin.last n) - x₀ (Fin.last (n + 1)) - l :=
        hh₀ n (Nat.lt_succ_self n)
      obtain ⟨⟨xNew, vNew⟩, ⟨_, _, _, _, hNew_prop, hNew_int⟩, _⟩ :=
        existsUnique_finiteHorizon_twoVehicle hα hβ hT (hv'_cont (Fin.last n))
          hvBound (hv_bound' (Fin.last n)) (hv₀ (Fin.last (n + 1))).1 hh_last₀
      have hvNew_bound : ∀ t ∈ Icc (0 : ℝ) T, vNew t ∈ Icc (0 : ℝ) vBound := by
        intro t ht
        have h1 := (hNew_prop t ht).1
        rwa [max_eq_left (hv₀ (Fin.last (n + 1))).2] at h1
      have hxLead_eq : ∀ t ∈ Icc (0 : ℝ) T,
          x₀' (Fin.last n) + ∫ s in (0 : ℝ)..t, v' (Fin.last n) s = x' (Fin.last n) t :=
        fun t ht ↦ (hsol'.pos_eq (Fin.last n) t ht).symm
      let x : Fin (n + 2) → ℝ → ℝ := Fin.snoc x' xNew
      let v : Fin (n + 2) → ℝ → ℝ := Fin.snoc v' vNew
      have hx_cast : ∀ i : Fin (n + 1), x i.castSucc = x' i := fun i ↦ by simp [x]
      have hv_cast : ∀ i : Fin (n + 1), v i.castSucc = v' i := fun i ↦ by simp [v]
      have hx_last : x (Fin.last (n + 1)) = xNew := by simp [x]
      have hv_last : v (Fin.last (n + 1)) = vNew := by simp [v]
      have hxNew_cont : ContinuousOn xNew (Icc 0 T) :=
        fun t ht ↦ (hNew_prop t ht).2.2.1.continuousWithinAt
      have hvNew_cont : ContinuousOn vNew (Icc 0 T) :=
        fun t ht ↦ (hNew_prop t ht).2.2.2.continuousWithinAt
      have hhn : 0 < x₀ ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩ -
          x₀ (Fin.last (n + 1)) - l :=
        hh₀ n (Nat.lt_succ_self n)
      have h_step_bound : ∀ t ∈ Icc (0 : ℝ) T,
          finiteHorizonHeadwayBound α β V.vMax
            (x₀ ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩ - x₀ (Fin.last (n + 1)) - l)
            (v₀ (Fin.last (n + 1))) t ≤
            x' (Fin.last n) t - xNew t - l := by
        intro t ht
        have h1 := (hNew_prop t ht).2.1
        dsimp only [x₀'] at h1
        rw [hxLead_eq t ht] at h1
        exact h1
      have h_step_pos : ∀ t ∈ Icc (0 : ℝ) T, 0 < x' (Fin.last n) t - xNew t - l := by
        intro t ht
        exact lt_of_lt_of_le (finiteHorizonHeadwayBound_pos hα hβ V.vMax_pos hhn
          (hv₀ (Fin.last (n + 1))).1 ht.1) (h_step_bound t ht)
      have hacc_last_cont : ContinuousOn (fun s ↦ bandoAcc α β V
          (x' (Fin.last n) s - xNew s - l) (vNew s) (v' (Fin.last n) s)) (Icc 0 T) := by
        simp only [bandoAcc_apply]
        have hh_c : ContinuousOn (fun s ↦ x' (Fin.last n) s - xNew s - l) (Icc 0 T) :=
          ((hx'_cont (Fin.last n)).sub hxNew_cont).sub continuousOn_const
        have hV_c : ContinuousOn (fun s ↦ V (x' (Fin.last n) s - xNew s - l)) (Icc 0 T) :=
          V.continuousOn.comp hh_c fun s hs ↦ (h_step_pos s hs).le
        have hden_ne : ∀ s ∈ Icc (0 : ℝ) T, (x' (Fin.last n) s - xNew s - l) ^ 2 ≠ 0 :=
          fun s hs ↦ pow_ne_zero 2 (h_step_pos s hs).ne'
        exact (continuousOn_const.mul (hV_c.sub hvNew_cont)).add
          (continuousOn_const.mul (((hv'_cont (Fin.last n)).sub hvNew_cont).div
            (hh_c.pow 2) hden_ne))
      let dLast := finiteHorizonHeadwayBound α β V.vMax
        (x₀ ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩ - x₀ (Fin.last (n + 1)) - l)
        (v₀ (Fin.last (n + 1))) T
      have hdLast : 0 < dLast := finiteHorizonHeadwayBound_pos hα hβ V.vMax_pos
        hhn (hv₀ (Fin.last (n + 1))).1 hT.le
      have hvBound_pos : 0 < vBound := lt_of_lt_of_le V.vMax_pos hvBound
      have hx_lt : ∀ (k : ℕ) (hk : k < n + 1) (hlt : k < n),
          x ⟨k, Nat.lt_succ_of_lt hk⟩ = x' ⟨k, Nat.lt_succ_of_lt hlt⟩ :=
        fun k _ hlt ↦ hx_cast ⟨k, Nat.lt_succ_of_lt hlt⟩
      have hv_lt : ∀ (k : ℕ) (hk : k < n + 1) (hlt : k < n),
          v ⟨k, Nat.lt_succ_of_lt hk⟩ = v' ⟨k, Nat.lt_succ_of_lt hlt⟩ :=
        fun k _ hlt ↦ hv_cast ⟨k, Nat.lt_succ_of_lt hlt⟩
      have hx_succ_lt : ∀ (k : ℕ) (hk : k < n + 1) (hlt : k < n),
          x ⟨k + 1, Nat.succ_lt_succ hk⟩ = x' ⟨k + 1, Nat.succ_lt_succ hlt⟩ :=
        fun k _ hlt ↦ hx_cast ⟨k + 1, Nat.succ_lt_succ hlt⟩
      have hv_succ_lt : ∀ (k : ℕ) (hk : k < n + 1) (hlt : k < n),
          v ⟨k + 1, Nat.succ_lt_succ hk⟩ = v' ⟨k + 1, Nat.succ_lt_succ hlt⟩ :=
        fun k _ hlt ↦ hv_cast ⟨k + 1, Nat.succ_lt_succ hlt⟩
      have hx_eq : ∀ (hk : n < n + 1),
          x ⟨n, Nat.lt_succ_of_lt hk⟩ = x' (Fin.last n) := fun _ ↦ hx_cast (Fin.last n)
      have hv_eq : ∀ (hk : n < n + 1),
          v ⟨n, Nat.lt_succ_of_lt hk⟩ = v' (Fin.last n) := fun _ ↦ hv_cast (Fin.last n)
      have hx_succ_eq : ∀ (hk : n < n + 1),
          x ⟨n + 1, Nat.succ_lt_succ hk⟩ = xNew := fun _ ↦ hx_last
      have hv_succ_eq : ∀ (hk : n < n + 1),
          v ⟨n + 1, Nat.succ_lt_succ hk⟩ = vNew := fun _ ↦ hv_last
      refine ⟨x, v, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine
          { leader_vel := fun t ht ↦ by
              have : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
              rw [this, hv_cast]; exact hsol'.leader_vel t ht
            vel_nonneg := fun i t ht ↦ Fin.lastCases
              (by simpa [hv_last] using fun t ht ↦ (hNew_prop t ht).1.1)
              (by simpa [hv_cast] using fun j t ht ↦ hsol'.vel_nonneg j t ht) i t ht
            headway_pos := fun k hk t ht ↦ ?_
            vel_integrable := fun i ↦ Fin.lastCases
              (by
                simpa [hv_last] using
                  (hvNew_cont.mono
                    (uIcc_subset_Icc ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩)).intervalIntegrable)
              (by simpa [hv_cast] using fun j ↦ hsol'.vel_integrable j) i
            pos_eq := fun i t ht ↦ Fin.lastCases
              (by simpa [hx_last, hv_last] using fun t ht ↦ (hNew_int t ht).1)
              (by simpa [hx_cast, hv_cast, x₀'] using fun j t ht ↦ hsol'.pos_eq j t ht) i t ht
            acc_integrable := fun k hk ↦ ?_
            vel_eq := fun k hk t ht ↦ ?_ }
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
          · simp only [hx_lt k hk hlt, hx_succ_lt k hk hlt]; exact hsol'.headway_pos k hlt t ht
          · simp only [hx_eq hk, hx_succ_eq hk]; exact h_step_pos t ht
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
          · simp only [hx_lt k hk hlt, hx_succ_lt k hk hlt, hv_lt k hk hlt, hv_succ_lt k hk hlt]
            exact hsol'.acc_integrable k hlt
          · simp only [hx_eq hk, hx_succ_eq hk, hv_eq hk, hv_succ_eq hk]
            exact (hacc_last_cont.mono
              (uIcc_subset_Icc ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩)).intervalIntegrable
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
          · simp only [hx_lt k hk hlt, hx_succ_lt k hk hlt, hv_lt k hk hlt, hv_succ_lt k hk hlt]
            exact hsol'.vel_eq k hlt t ht
          · simp only [hx_eq hk, hx_succ_eq hk, hv_eq hk, hv_succ_eq hk]
            have h2 := (hNew_int t ht).2
            dsimp only at h2
            rw [h2]
            congr 1
            refine intervalIntegral.integral_congr fun s hs ↦ ?_
            rw [hxLead_eq s (uIcc_subset_Icc ⟨le_rfl, hT.le⟩ ht hs)]
      · intro i
        exact Fin.lastCases (by simpa [hx_last] using hxNew_cont)
          (by simpa [hx_cast] using fun j ↦ hx'_cont j) i
      · intro i
        exact Fin.lastCases (by simpa [hv_last] using hvNew_cont)
          (by simpa [hv_cast] using fun j ↦ hv'_cont j) i
      · intro k hk t ht
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · simp only [hx_lt k hk hlt, hx_succ_lt k hk hlt]; exact hh_bound' k hlt t ht
        · simp only [hx_eq hk, hx_succ_eq hk]; exact h_step_bound t ht
      · intro i t ht
        exact Fin.lastCases (by simpa [hv_last] using hvNew_bound)
          (by simpa [hv_cast] using fun j t ht ↦ hv_bound' j t ht) i t ht
      · refine ⟨max M' (α * vBound + β * vBound / dLast ^ 2), le_max_of_le_left hM', ?_⟩
        intro k hk t ht
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · simp only [hx_lt k hk hlt, hx_succ_lt k hk hlt, hv_lt k hk hlt, hv_succ_lt k hk hlt]
          exact (hacc_bound' k hlt t ht).trans (le_max_left _ _)
        · simp only [hx_eq hk, hx_succ_eq hk, hv_eq hk, hv_succ_eq hk]
          have hh_ge : dLast ≤ x' (Fin.last k) t - xNew t - l :=
            le_trans (finiteHorizonHeadwayBound_antitone hα.le hβ V.vMax_pos.le
              hhn (hv₀ (Fin.last (k + 1))).1 ht.1 hT.le ht.2) (h_step_bound t ht)
          have hh_pos := lt_of_lt_of_le hdLast hh_ge
          have hv1 := hv_bound' (Fin.last k) t ht
          have hv2 : vNew t ∈ Icc 0 vBound := hvNew_bound t ht
          have hV1 := le_trans (V.le_vMax hh_pos.le) hvBound
          have hV0 := V.nonneg hh_pos.le
          simp only [bandoAcc_apply]
          have ha1 : |α * (V (x' (Fin.last k) t - xNew t - l) - vNew t)| ≤ α * vBound := by
            rw [abs_mul, abs_of_pos hα]
            exact mul_le_mul_of_nonneg_left
              (abs_le.mpr ⟨by linarith [hV0, hv2.2], by linarith [hV1, hv2.1]⟩) hα.le
          have ha2 : |β * ((v' (Fin.last k) t - vNew t) /
              (x' (Fin.last k) t - xNew t - l) ^ 2)| ≤ β * vBound / dLast ^ 2 := by
            rw [abs_mul, abs_of_pos hβ, abs_div, abs_of_pos (sq_pos_of_pos hh_pos)]
            have hnum : |v' (Fin.last k) t - vNew t| ≤ vBound :=
              abs_le.mpr ⟨by linarith [hv1.1, hv2.2], by linarith [hv1.2, hv2.1]⟩
            have hden : dLast ^ 2 ≤ (x' (Fin.last k) t - xNew t - l) ^ 2 := by nlinarith
            have hdiv : |v' (Fin.last k) t - vNew t| / (x' (Fin.last k) t - xNew t - l) ^ 2 ≤
                vBound / dLast ^ 2 :=
              div_le_div₀ hvBound_pos.le hnum (sq_pos_of_pos hdLast) hden
            rw [mul_div_assoc]
            exact mul_le_mul_of_nonneg_left hdiv hβ.le
          exact (abs_add_le _ _).trans ((add_le_add ha1 ha2).trans (le_max_right _ _))
  let vBound := max V.vMax (Finset.univ.sup' Finset.univ_nonempty v₀)
  have hvBound : V.vMax ≤ vBound := le_max_left _ _
  have hv₀_bdd : ∀ i : Fin (N + 1), v₀ i ∈ Icc (0 : ℝ) vBound := fun i ↦
    ⟨hv₀ i, le_trans (Finset.le_sup' v₀ (Finset.mem_univ i)) (le_max_right _ _)⟩
  obtain ⟨x, v, hsol, _, hv_cont, hh_bound, hv_bound, hacc_bound⟩ :=
    h_ind N vBound hvBound x₀ v₀ hv₀_bdd hh₀
  exact ⟨x, v, hsol, hv_cont, hh_bound, hv_bound, hacc_bound,
    fun x' v' hsol' ↦
      isBandoFtLSol_unique_on_Icc hα hβ hT hvLead_cont hvBound hv₀_bdd hsol hsol' hh_bound
        hv_bound⟩

private lemma isBandoFtLSol_mono
    {N : ℕ} {α β l T₁ T₂ : ℝ} {V : OptimalVelocityFn} {vLead : ℝ → ℝ}
    {x₀ v₀ : Fin (N + 1) → ℝ} {x v : Fin (N + 1) → ℝ → ℝ}
    (hT₁ : 0 ≤ T₁) (hT : T₁ ≤ T₂)
    (hsol : IsBandoFtLSol α β l V T₂ vLead x₀ v₀ x v) :
    IsBandoFtLSol α β l V T₁ vLead x₀ v₀ x v :=
  have hsub : Icc (0 : ℝ) T₁ ⊆ Icc 0 T₂ := Icc_subset_Icc_right hT
  have hu : uIcc (0 : ℝ) T₁ ⊆ uIcc 0 T₂ := by
    rw [uIcc_of_le hT₁, uIcc_of_le (le_trans hT₁ hT)]; exact hsub
  { leader_vel := fun t ht ↦ hsol.leader_vel t (hsub ht)
    vel_nonneg := fun i t ht ↦ hsol.vel_nonneg i t (hsub ht)
    headway_pos := fun k hk t ht ↦ hsol.headway_pos k hk t (hsub ht)
    vel_integrable := fun i ↦ (hsol.vel_integrable i).mono_set hu
    pos_eq := fun i t ht ↦ hsol.pos_eq i t (hsub ht)
    acc_integrable := fun k hk ↦ (hsol.acc_integrable k hk).mono_set hu
    vel_eq := fun k hk t ht ↦ hsol.vel_eq k hk t (hsub ht) }

/-- Global-in-time existence of an $N + 1$-vehicle solution $(x, v)$ satisfying `IsBandoFtLSol` on
every finite horizon $[0, T]$, constructed by gluing finite-horizon unique solutions. -/
theorem exists_global_bandoFtLSol
    {N : ℕ} {α β l : ℝ} {V : OptimalVelocityFn} {vLead : ℝ → ℝ} {x₀ v₀ : Fin (N + 1) → ℝ}
    (hα : 0 < α) (hβ : 0 < β)
    (hvLead_cont : ContinuousOn vLead (Ici 0))
    (hvLead : ∀ t : ℝ, 0 ≤ t → vLead t ∈ Icc (0 : ℝ) V.vMax)
    (hv₀ : ∀ i : Fin (N + 1), 0 ≤ v₀ i)
    (hh₀ : ∀ (k : ℕ) (hk : k < N),
      0 < x₀ ⟨k, Nat.lt_succ_of_lt hk⟩ - x₀ ⟨k + 1, Nat.succ_lt_succ hk⟩ - l) :
    ∃ x v : Fin (N + 1) → ℝ → ℝ,
      ∀ T : ℝ, 0 < T → IsBandoFtLSol α β l V T vLead x₀ v₀ x v := by
  let T : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hT_pos : ∀ n : ℕ, 0 < T n := fun n ↦ by dsimp [T]; positivity
  have hEx : ∀ n : ℕ, ∃ x v : Fin (N + 1) → ℝ → ℝ,
      IsBandoFtLSol α β l V (T n) vLead x₀ v₀ x v ∧
      (∀ (x' v' : Fin (N + 1) → ℝ → ℝ),
        IsBandoFtLSol α β l V (T n) vLead x₀ v₀ x' v' →
        ∀ i : Fin (N + 1), ∀ t ∈ Icc (0 : ℝ) (T n), x' i t = x i t ∧ v' i t = v i t) := by
    intro n
    obtain ⟨xn, vn, hsoln, _, _, _, _, huniqn⟩ := existsUnique_finiteHorizon hα hβ (hT_pos n)
      (hvLead_cont.mono Icc_subset_Ici_self) (fun t ht ↦ hvLead t ht.1) hv₀ hh₀
    exact ⟨xn, vn, hsoln, huniqn⟩
  let solX : ℕ → Fin (N + 1) → ℝ → ℝ := fun n ↦ Classical.choose (hEx n)
  let solV : ℕ → Fin (N + 1) → ℝ → ℝ := fun n ↦ Classical.choose (Classical.choose_spec (hEx n))
  have hsol : ∀ n : ℕ, IsBandoFtLSol α β l V (T n) vLead x₀ v₀ (solX n) (solV n) ∧
      (∀ (x' v' : Fin (N + 1) → ℝ → ℝ),
        IsBandoFtLSol α β l V (T n) vLead x₀ v₀ x' v' →
        ∀ i : Fin (N + 1), ∀ t ∈ Icc (0 : ℝ) (T n),
          x' i t = solX n i t ∧ v' i t = solV n i t) :=
    fun n ↦ Classical.choose_spec (Classical.choose_spec (hEx n))
  have hcompat : ∀ m n : ℕ, m ≤ n → ∀ i : Fin (N + 1), ∀ t ∈ Icc (0 : ℝ) (T m),
      solX n i t = solX m i t ∧ solV n i t = solV m i t := by
    intro m n hmn i t ht
    have hTm_le : T m ≤ T n := by dsimp [T]; gcongr
    exact (hsol m).2 (solX n) (solV n)
      (isBandoFtLSol_mono (hT_pos m).le hTm_le (hsol n).1) i t ht
  let idx : ℝ → ℕ := fun t ↦ ⌊max 0 t⌋₊
  have hidx_mem : ∀ {t : ℝ}, 0 ≤ t → t ∈ Icc (0 : ℝ) (T (idx t)) := by
    intro t ht
    refine ⟨ht, ?_⟩
    dsimp [T, idx]; rw [max_eq_right ht]; exact (Nat.lt_floor_add_one t).le
  have hidx_le : ∀ {n : ℕ} {s : ℝ}, s ∈ Icc (0 : ℝ) (T n) → idx s ≤ n + 1 := by
    intro n s hs
    dsimp [idx]; rw [max_eq_right hs.1]
    have hle : s ≤ ((n + 1 : ℕ) : ℝ) := by dsimp [T] at hs; push_cast; exact hs.2
    exact Nat.floor_le_of_le hle
  let x : Fin (N + 1) → ℝ → ℝ := fun i t ↦ solX (idx t) i t
  let v : Fin (N + 1) → ℝ → ℝ := fun i t ↦ solV (idx t) i t
  have hx_eq : ∀ (n : ℕ) (i : Fin (N + 1)) {s : ℝ}, s ∈ Icc (0 : ℝ) (T n) →
      x i s = solX (n + 1) i s := fun n i s hs ↦
    (hcompat (idx s) (n + 1) (hidx_le hs) i s (hidx_mem hs.1)).1.symm
  have hv_eq : ∀ (n : ℕ) (i : Fin (N + 1)) {s : ℝ}, s ∈ Icc (0 : ℝ) (T n) →
      v i s = solV (n + 1) i s := fun n i s hs ↦
    (hcompat (idx s) (n + 1) (hidx_le hs) i s (hidx_mem hs.1)).2.symm
  refine ⟨x, v, fun T₀ hT₀ ↦ ?_⟩
  let M : ℕ := ⌊T₀⌋₊
  have hT₀_le : T₀ ≤ T M := by dsimp [T, M]; exact (Nat.lt_floor_add_one T₀).le
  have hTM_le : T M ≤ T (M + 1) := by dsimp [T]; push_cast; linarith
  have hsub1 : Icc (0 : ℝ) T₀ ⊆ Icc 0 (T M) := Icc_subset_Icc_right hT₀_le
  have hsub2 : Icc (0 : ℝ) (T M) ⊆ Icc 0 (T (M + 1)) := Icc_subset_Icc_right hTM_le
  have hsolM := isBandoFtLSol_mono hT₀.le (le_trans hT₀_le hTM_le) (hsol (M + 1)).1
  have h0_mem : (0 : ℝ) ∈ Icc 0 T₀ := ⟨le_rfl, hT₀.le⟩
  refine
    { leader_vel := fun t ht ↦ by rw [hv_eq M 0 (hsub1 ht)]; exact hsolM.leader_vel t ht
      vel_nonneg := fun i t ht ↦ by rw [hv_eq M i (hsub1 ht)]; exact hsolM.vel_nonneg i t ht
      headway_pos := fun k hk t ht ↦ by
        rw [hx_eq M _ (hsub1 ht), hx_eq M _ (hsub1 ht)]
        exact hsolM.headway_pos k hk t ht
      vel_integrable := fun i ↦ by
        refine (hsolM.vel_integrable i).congr fun s hs ↦ ?_
        rw [uIoc_of_le hT₀.le] at hs
        exact (hv_eq M i (hsub1 (Ioc_subset_Icc_self hs))).symm
      pos_eq := fun i t ht ↦ by
        rw [hx_eq M i (hsub1 ht), hsolM.pos_eq i t ht]
        congr 1
        exact intervalIntegral.integral_congr fun s hs ↦
          (hv_eq M i (hsub1 (uIcc_subset_Icc h0_mem ht hs))).symm
      acc_integrable := fun k hk ↦ by
        refine (hsolM.acc_integrable k hk).congr fun s hs ↦ ?_
        rw [uIoc_of_le hT₀.le] at hs
        have hs' := hsub1 (Ioc_subset_Icc_self hs)
        rw [hx_eq M _ hs', hx_eq M _ hs', hv_eq M _ hs', hv_eq M _ hs']
      vel_eq := fun k hk t ht ↦ by
        rw [hv_eq M _ (hsub1 ht), hsolM.vel_eq k hk t ht]
        congr 1
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        have hs' := hsub1 (uIcc_subset_Icc h0_mem ht hs)
        rw [hx_eq M _ hs', hx_eq M _ hs', hv_eq M _ hs', hv_eq M _ hs'] }

end Papers.arxiv_2603_00300
