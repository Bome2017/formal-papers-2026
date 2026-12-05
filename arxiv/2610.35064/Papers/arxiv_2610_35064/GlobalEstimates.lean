/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ze-Yu Ye, Xiao-Liu Wang, "Type-II
   Singularities of Immersed Locally Convex Curves Evolving under Generalized Anisotropic Gage
   Area-Preserving Flows with Slow Curvature Speeds", arXiv:2610.35064,
   https://arxiv.org/abs/2610.35064. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_35064.GlobalBounds
public import Papers.arxiv_2610_35064.ParabolicBounds
public import PaperLib.Analysis.NonlinearParabolicRegularity.QuasilinearC2Beta

import Papers.arxiv_2610_35064.ParabolicCalculus
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Global Uniform Regularity Estimates for Anisotropic Gage Flows

Uniform global a priori bounds on `∫ v dθ`, `v`, `v_θ`, `λ(t)`, `λ'(t)`, `v_t`, `v_{θθ}`, `𝒟'(t)`,
and foundational spatial-derivative regularity and parabolic Hölder composition estimates for powers
`v^q` along global smooth locally convex solutions of the generalized anisotropic Gage
area-preserving flow on `ℝ × [0, ∞)` (`Section 5.1`, `\label{prop:global}` of Ye–Wang,
`arXiv:2610.35064`).

## Main declarations

* `Papers.«arxiv-2610.35064».GlobalAnisotropicGageFlow.exists_integral_v_bound`: uniform global
  bound on `F(t) = ∫_0^{2mπ} v(θ, t) dθ` (`\eqref{eq:F-global}`).
* `Papers.«arxiv-2610.35064».GlobalAnisotropicGageFlow.exists_v_bounds`: uniform positive lower
  and upper bounds `0 < c_v ≤ v(θ, t) ≤ C_v` and gradient bound `|v_θ(θ, t)| ≤ C_dv`
  (`\eqref{eq:v-upper-global}`, `\eqref{eq:v-lower-global}`).
* `Papers.«arxiv-2610.35064».GlobalAnisotropicGageFlow.exists_lam_bounds`,
  `Papers.«arxiv-2610.35064».GlobalAnisotropicGageFlow.exists_deriv_lam_bound`: uniform bounds on
  `λ(t)` and `|λ'(t)|` (`\eqref{eq:Jjprime}`).
* `Papers.«arxiv-2610.35064».GlobalAnisotropicGageFlow.exists_vt_and_vxx_bounds`,
  `Papers.«arxiv-2610.35064».GlobalAnisotropicGageFlow.exists_deriv_dissipation_bound`: uniform
  bounds on `|v_t|`, `|v_{θθ}|`, and `|𝒟'(t)|` via `interior_time_deriv_bound`.
* `Papers.«arxiv-2610.35064».GlobalAnisotropicGageFlow.iteratedDeriv_space_contDiffOn_Ici`,
  `Papers.«arxiv-2610.35064».GlobalAnisotropicGageFlow.iteratedDeriv_space_deriv_time`,
  `Papers.«arxiv-2610.35064».GlobalAnisotropicGageFlow.exists_iteratedDeriv_inv_φ_bound`,
  `Papers.«arxiv-2610.35064».GlobalAnisotropicGageFlow.holderBoundOn_v_rpow_of_bounds`: higher-order
  spatial smoothness, mixed derivative commutation, inverse anisotropy bounds, and parabolic
  Hölder stability for derivatives of `v^q`.

## Source correspondence

* Source: `Type-II_Singularitiy_under_Anisotropic_Gage_flow.tex`
  (`arXiv:2610.35064`), Section 5.1 (`Proposition 5.1`, `\label{prop:global}`, lines 944–1021).
-/

public section

noncomputable section

namespace Papers.arxiv_2610_35064

open Filter Function MeasureTheory Set Topology
open scoped ContDiff Interval NNReal Real

namespace GlobalAnisotropicGageFlow

variable {m : ℕ} {a : Anisotropy m} {α : ℝ} (gflow : GlobalAnisotropicGageFlow m a α)

/-! ### 1. Global bounds on `∫ v dθ`, `v`, and `v_θ`
(`\eqref{eq:F-global}`–`\eqref{eq:v-lower-global}`) -/

/-- Uniform global bound on `F(t) = ∫_0^{2mπ} v(θ, t) dθ`. -/
lemma exists_integral_v_bound (hLs_lim : 0 < gflow.anisotropicLengthLimit) :
    ∃ F_max : ℝ, 0 < F_max ∧
      ∀ t ∈ Ici 0, ∫ θ in (0 : ℝ)..period m, gflow.v θ t ≤ F_max := by
  obtain ⟨_, _, Λ, _, hΛ_pos, hL_lam⟩ := gflow.exists_L_and_lam_bounds hLs_lim
  obtain ⟨φ_min, _, hφ_min_pos, hφ_bounds⟩ := a.exists_φ_bounds gflow.hm
  obtain ⟨C_F, hCF_pos, hF_ode⟩ := gflow.exists_integral_v_ode_ineq
  let F : ℝ → ℝ := fun t ↦ ∫ θ in (0 : ℝ)..period m, gflow.v θ t
  have hF_cont : ContinuousOn F (Ici 0) :=
    continuousOn_intervalIntegral_Ici gflow.v_swap_continuousOn
  have hF_le_D : ∀ t ∈ Ici 0,
      F t ≤ (gflow.dissipation t + Λ * a.totalAnisotropicCurvature) / φ_min :=
    fun t ht ↦ by
      rw [le_div_iff₀ hφ_min_pos, mul_comm]
      have h1 : φ_min * F t ≤ ∫ θ in (0 : ℝ)..period m, a.φ θ * gflow.v θ t := by
        dsimp only [F]; rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on (period_nonneg m)
          ((continuous_const.mul (gflow.v_slice_smooth ht).continuous).intervalIntegrable _ _)
          ((a.φ_smooth.continuous.mul (gflow.v_slice_smooth ht).continuous).intervalIntegrable _ _)
          fun θ _ ↦ mul_le_mul_of_nonneg_right (hφ_bounds θ).1 (gflow.v_pos θ t ht).le
      have h2 := gflow.dissipation_eq_integral_sub ht
      have h3 : gflow.lam t * a.totalAnisotropicCurvature ≤ Λ * a.totalAnisotropicCurvature :=
        mul_le_mul_of_nonneg_right (hL_lam t ht).2.2 (a.totalAnisotropicCurvature_pos gflow.hm).le
      linarith
  set B : ℝ := (1 + Λ * a.totalAnisotropicCurvature) / φ_min
  have hB_pos : 0 < B := by have := a.totalAnisotropicCurvature_pos gflow.hm; positivity
  have hp_pos : 0 < gflow.p := by linarith [gflow.two_le_p]
  set δ₀ : ℝ := 1 / (2 * C_F * gflow.p * B ^ gflow.p)
  have hδ₀_pos : 0 < δ₀ := by positivity
  set d₀ : ℝ := δ₀ / 2
  have hd₀_pos : 0 < d₀ := half_pos hδ₀_pos
  set B₁ : ℝ := B * (1 / 2 : ℝ) ^ (-1 / gflow.p)
  have hB₁_pos : 0 < B₁ := mul_pos hB_pos (Real.rpow_pos_of_pos (by norm_num) _)
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (gflow.Ls 0 / d₀)
  have hEventual_good : ∃ J₀ : ℕ, ∀ j : ℕ, J₀ ≤ j →
      ∃ t_j ∈ Icc ((j : ℝ) * d₀) (((j + 1 : ℕ) : ℝ) * d₀), gflow.dissipation t_j ≤ 1 := by
    by_contra hno; push Not at hno
    have hbad : ∀ J₀ : ℕ, ∃ j : ℕ, J₀ ≤ j ∧
        d₀ ≤ ∫ t in ((↑j : ℝ) * d₀)..((↑(j + 1) : ℝ) * d₀), gflow.dissipation t := by
      intro J₀; obtain ⟨j, hJj, hgt1⟩ := hno J₀; refine ⟨j, hJj, ?_⟩
      have hab : (↑j : ℝ) * d₀ ≤ (↑(j + 1) : ℝ) * d₀ := by push_cast; linarith
      have hconst : d₀ = ∫ _ in ((↑j : ℝ) * d₀)..((↑(j + 1) : ℝ) * d₀), (1 : ℝ) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
      conv_lhs => rw [hconst]
      have hsub : Icc ((↑j : ℝ) * d₀) ((↑(j + 1) : ℝ) * d₀) ⊆ Ici 0 := fun _ ht ↦
        le_trans (mul_nonneg (Nat.cast_nonneg _) hd₀_pos.le) ht.1
      refine intervalIntegral.integral_mono_on hab
        (continuous_const.intervalIntegrable ((↑j : ℝ) * d₀) ((↑(j + 1) : ℝ) * d₀))
        ((gflow.continuousOn_dissipation.mono hsub).intervalIntegrable_of_Icc hab)
        fun t ht ↦ (hgt1 t ht).le
    choose next_j hnext_ge hnext_int using hbad
    let idx : ℕ → ℕ := Nat.rec (next_j 0) (fun _ prev ↦ next_j (prev + 1))
    have hidx_step : ∀ r : ℕ, idx r + 1 ≤ idx (r + 1) := fun r ↦ hnext_ge (idx r + 1)
    have hidx_int : ∀ r : ℕ,
        d₀ ≤ ∫ t in ((Nat.cast (idx r) : ℝ) * d₀)..((Nat.cast (idx r + 1) : ℝ) * d₀),
          gflow.dissipation t := by
      intro r; dsimp only [idx]
      cases r with
      | zero => exact hnext_int 0
      | succ r => exact hnext_int (Nat.rec (next_j 0) (fun _ prev ↦ next_j (prev + 1)) r + 1)
    have hsum_le : ∀ r : ℕ,
        (∑ i ∈ Finset.range (r + 1),
          ∫ t in ((Nat.cast (idx i) : ℝ) * d₀)..((Nat.cast (idx i + 1) : ℝ) * d₀),
            gflow.dissipation t) ≤
        ∫ t in (0 : ℝ)..((Nat.cast (idx r + 1) : ℝ) * d₀), gflow.dissipation t := by
      intro r; induction r with
      | zero =>
        simp only [zero_add, Finset.range_one, Finset.sum_singleton]
        exact intervalIntegral.integral_mono_interval (mul_nonneg (Nat.cast_nonneg _) hd₀_pos.le)
          (by push_cast; nlinarith) le_rfl
          ((ae_restrict_iff' measurableSet_Ioc).mpr
            (Filter.Eventually.of_forall fun t ht ↦ gflow.dissipation_nonneg ht.1.le))
          ((gflow.continuousOn_dissipation.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc
            (by positivity))
      | succ r ih =>
        rw [Finset.sum_range_succ]
        have hstep_le : (Nat.cast (idx r + 1) : ℝ) * d₀ ≤ (Nat.cast (idx (r + 1)) : ℝ) * d₀ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hidx_step r) hd₀_pos.le
        have hsub_r : Icc ((Nat.cast (idx r + 1) : ℝ) * d₀)
            ((Nat.cast (idx (r + 1) + 1) : ℝ) * d₀) ⊆ Ici 0 :=
          fun _ ht ↦ le_trans (by positivity) ht.1
        have hgap : (∫ t in ((Nat.cast (idx (r + 1)) : ℝ) * d₀)..
            ((Nat.cast (idx (r + 1) + 1) : ℝ) * d₀), gflow.dissipation t) ≤
            ∫ t in ((Nat.cast (idx r + 1) : ℝ) * d₀)..
              ((Nat.cast (idx (r + 1) + 1) : ℝ) * d₀), gflow.dissipation t :=
          intervalIntegral.integral_mono_interval hstep_le (by push_cast; nlinarith) le_rfl
            ((ae_restrict_iff' measurableSet_Ioc).mpr
              (Filter.Eventually.of_forall fun t ht ↦
                gflow.dissipation_nonneg (le_trans (by positivity) ht.1.le)))
            ((gflow.continuousOn_dissipation.mono hsub_r).intervalIntegrable_of_Icc
              (mul_le_mul_of_nonneg_right
                (by exact_mod_cast (hidx_step r).trans (Nat.le_succ _)) hd₀_pos.le))
        have hcomb := add_le_add ih hgap
        rw [intervalIntegral.integral_add_adjacent_intervals
          ((gflow.continuousOn_dissipation.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc
            (by positivity))
          ((gflow.continuousOn_dissipation.mono hsub_r).intervalIntegrable_of_Icc
            (mul_le_mul_of_nonneg_right
              (by exact_mod_cast (hidx_step r).trans (Nat.le_succ _)) hd₀_pos.le))] at hcomb
        exact hcomb
    have htot : ((N + 1 : ℕ) : ℝ) * d₀ ≤ gflow.Ls 0 := by
      have hs := Finset.sum_le_sum fun r (_ : r ∈ Finset.range (N + 1)) ↦ hidx_int r
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
      have hT_pos : 0 < (Nat.cast (idx N + 1) : ℝ) * d₀ := by positivity
      calc ((N + 1 : ℕ) : ℝ) * d₀
          ≤ ∫ t in (0 : ℝ)..((Nat.cast (idx N + 1) : ℝ) * d₀), gflow.dissipation t :=
            hs.trans (hsum_le N)
        _ = gflow.Ls 0 - gflow.Ls ((Nat.cast (idx N + 1) : ℝ) * d₀) :=
            gflow.integral_dissipation_eq hT_pos
        _ ≤ gflow.Ls 0 := by
            linarith [gflow.Ls_pos (show 0 ≤ (Nat.cast (idx N + 1) : ℝ) * d₀ by positivity)]
    have hcontra : gflow.Ls 0 < ((N + 1 : ℕ) : ℝ) * d₀ := by
      have h1 : gflow.Ls 0 / d₀ < ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact (div_lt_iff₀ hd₀_pos).mp h1
    linarith
  obtain ⟨J₀, hJ₀⟩ := hEventual_good
  set T_init : ℝ := ((J₀ + 1 : ℕ) : ℝ) * d₀
  have hTinit_pos : 0 < T_init := by positivity
  obtain ⟨t_m, _, hmax_init⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hTinit_pos.le)
    (hF_cont.mono Icc_subset_Ici_self)
  refine ⟨max 1 (max (F t_m) B₁), by positivity, fun t ht ↦ ?_⟩
  rcases le_or_gt t T_init with hle | hgt
  · exact ((hmax_init ⟨ht, hle⟩).trans (le_max_left _ _)).trans (le_max_right _ _)
  · set n : ℕ := ⌊t / d₀⌋₊
    have hn_ge : J₀ + 1 ≤ n := by
      rw [Nat.le_floor_iff (div_nonneg ht hd₀_pos.le)]
      exact (le_div_iff₀ hd₀_pos).mpr (by dsimp [T_init] at hgt; linarith)
    set j : ℕ := n - 1
    obtain ⟨t_j, htj_mem, htj_diss⟩ := hJ₀ j (by omega)
    have htj_nn : 0 ≤ t_j := le_trans (mul_nonneg (Nat.cast_nonneg _) hd₀_pos.le) htj_mem.1
    have hFtj : F t_j ≤ B := by
      calc F t_j ≤ (gflow.dissipation t_j + Λ * a.totalAnisotropicCurvature) / φ_min :=
            hF_le_D t_j htj_nn
        _ ≤ B := div_le_div_of_nonneg_right (by linarith) hφ_min_pos.le
    have ht_in : t ∈ Icc t_j (t_j + δ₀) := by
      have hj1_eq : j + 1 = n := by omega
      have htj_le_t : t_j ≤ t := by
        have h1 : ((j + 1 : ℕ) : ℝ) * d₀ ≤ (n : ℝ) * d₀ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hj1_eq.le) hd₀_pos.le
        have h2 : (n : ℝ) * d₀ ≤ t :=
          (le_div_iff₀ hd₀_pos).mp (Nat.floor_le (div_nonneg ht hd₀_pos.le))
        linarith [htj_mem.2]
      have ht_le_tj : t ≤ t_j + δ₀ := by
        have hn_lt : t < ((n + 1 : ℕ) : ℝ) * d₀ := by
          have := Nat.lt_floor_add_one (t / d₀)
          push_cast; exact (div_lt_iff₀ hd₀_pos).mp this
        have h1 : ((n + 1 : ℕ) : ℝ) * d₀ = (j : ℝ) * d₀ + δ₀ := by
          have hn_eq : (n : ℝ) = (j : ℝ) + 1 := by exact_mod_cast hj1_eq.symm
          push_cast; rw [hn_eq]; dsimp [d₀]; ring
        linarith [htj_mem.1]
      exact ⟨htj_le_t, ht_le_tj⟩
    exact ((ode_superlinear_interval_bound gflow.two_le_p hCF_pos hB_pos hF_cont hF_ode
      htj_nn hFtj t ht_in).trans (le_max_right _ _)).trans (le_max_right _ _)

/-- Uniform positive lower and upper bounds on `v(θ, t)` and uniform bound on `|v_θ(θ, t)|`. -/
lemma exists_v_bounds (hLs_lim : 0 < gflow.anisotropicLengthLimit) :
    ∃ c_v C_v C_dv : ℝ, 0 < c_v ∧ 0 < C_v ∧ 0 ≤ C_dv ∧
      ∀ θ : ℝ, ∀ t ∈ Ici 0,
        c_v ≤ gflow.v θ t ∧ gflow.v θ t ≤ C_v ∧ |deriv (fun θ' ↦ gflow.v θ' t) θ| ≤ C_dv := by
  obtain ⟨F_max, hFmax_pos, hF_bd⟩ := gflow.exists_integral_v_bound hLs_lim
  obtain ⟨φ_min, φ_max, hφ_min_pos, hφ_bounds⟩ := a.exists_φ_bounds gflow.hm
  obtain ⟨σ_min, _, hσ_min_pos, hσ_bounds⟩ := a.exists_σ_bounds gflow.hm
  obtain ⟨M_dφ, hMdφ_nn, hMdφ⟩ := a.exists_deriv_φ_bound gflow.hm
  have hP_pos : 0 < period m := period_pos gflow.hm
  have hv0_s := gflow.v_slice_smooth (show (0 : ℝ) ∈ Ici 0 from le_rfl)
  have hge0_cont :
      Continuous (fun θ ↦ (gflow.v θ 0) ^ 2 + (deriv (fun θ' ↦ gflow.v θ' 0) θ) ^ 2) :=
    (hv0_s.continuous.pow 2).add ((hv0_s.iterate_deriv 1).continuous.pow 2)
  obtain ⟨θ_init, _, hmax_init⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hP_pos.le) hge0_cont.continuousOn
  set C_I : ℝ := max 0 ((gflow.v θ_init 0) ^ 2 + (deriv (fun θ' ↦ gflow.v θ' 0) θ_init) ^ 2)
  have hCI_nn : 0 ≤ C_I := le_max_left _ _
  have hCI_all : ∀ θ, (gflow.v θ 0) ^ 2 + (deriv (fun θ' ↦ gflow.v θ' 0) θ) ^ 2 ≤ C_I :=
    fun θ ↦ by
      have hper : Periodic (fun x ↦ (gflow.v x 0) ^ 2 + (deriv (fun θ' ↦ gflow.v θ' 0) x) ^ 2)
          (period m) := fun x ↦ by
        have hd := periodic_deriv_global (hv0_s.differentiable (by simp))
          (gflow.v_periodic 0 le_rfl)
        have hvx : gflow.v (x + period m) 0 = gflow.v x 0 := gflow.v_periodic 0 le_rfl x
        have hdx : deriv (fun θ' ↦ gflow.v θ' 0) (x + period m) =
            deriv (fun θ' ↦ gflow.v θ' 0) x := hd x
        dsimp only; rw [hvx, hdx]
      obtain ⟨y, hy, hy_eq⟩ := hper.exists_mem_Ico hP_pos θ 0
      rw [zero_add] at hy; rw [hy_eq]
      exact (hmax_init (Ico_subset_Icc_self hy)).trans (le_max_right _ _)
  set C_φ : ℝ := 1 + M_dφ ^ 2 / (4 * φ_min ^ 2)
  have hCφ_pos : 0 < C_φ := by dsimp [C_φ]; positivity
  set δ : ℝ := min (period m) (1 / (4 * (Real.sqrt C_φ + 1)))
  have hδ_pos : 0 < δ := by positivity
  set C_v : ℝ := max 1 ((4 / 3 : ℝ) * (F_max / δ + Real.sqrt C_I * δ))
  have hCv_pos : 0 < C_v := by positivity
  have hv_upper : ∀ θ : ℝ, ∀ t ∈ Ici 0, gflow.v θ t ≤ C_v := by
    intro θ_q t_q ht_q
    have ht_q0 : 0 ≤ t_q := ht_q
    obtain ⟨⟨θ₀, s₀⟩, hmem₀, hmax₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
      ((nonempty_Icc.mpr hP_pos.le).prod (nonempty_Icc.mpr ht_q0))
      (gflow.v_smooth.continuousOn.mono (prod_mono (subset_univ _) Icc_subset_Ici_self))
    set M_v : ℝ := gflow.v θ₀ s₀
    have hMv_pos : 0 < M_v := gflow.v_pos θ₀ s₀ hmem₀.2.1
    have hv_le_Mv : ∀ θ, ∀ s ∈ Icc 0 t_q, gflow.v θ s ≤ M_v := fun θ s hs ↦ by
      obtain ⟨y, hy, hy_eq⟩ := (gflow.v_periodic s hs.1).exists_mem_Ico hP_pos θ 0
      rw [zero_add] at hy; rw [hy_eq]
      exact hmax₀ (Set.mk_mem_prod (Ico_subset_Icc_self hy) hs)
    let flow := gflow.toFiniteHorizon (s₀ + 1) (by linarith [hmem₀.2.1])
    have hs₀_ico : s₀ ∈ Ico 0 (s₀ + 1) := ⟨hmem₀.2.1, by linarith⟩
    have hgrad := flow.gradient_estimate hφ_min_pos (fun x ↦ (hφ_bounds x).1)
      hMdφ_nn hMdφ hs₀_ico hMv_pos.le
      (fun x s hs ↦ hv_le_Mv x s ⟨hs.1, hs.2.trans hmem₀.2.2⟩) hCI_nn
      (fun x ↦ by
        rw [gradientEnergy_def]
        change (gflow.v x 0) ^ 2 + (deriv (fun θ' ↦ gflow.v θ' 0) x) ^ 2 ≤ C_I
        exact hCI_all x)
    have hdv_le : ∀ x : ℝ, |deriv (fun θ' ↦ gflow.v θ' s₀) x| ≤
        Real.sqrt C_φ * M_v + Real.sqrt C_I := fun x ↦ by
      have hx := hgrad x s₀ ⟨hmem₀.2.1, le_rfl⟩
      rw [gradientEnergy_def] at hx
      change (gflow.v x s₀) ^ 2 + (deriv (fun θ' ↦ gflow.v θ' s₀) x) ^ 2 ≤
        max (C_φ * M_v ^ 2) C_I at hx
      have hsq : |deriv (fun θ' ↦ gflow.v θ' s₀) x| ^ 2 ≤
          (Real.sqrt C_φ * M_v + Real.sqrt C_I) ^ 2 := by
        rw [sq_abs]
        have heq : (Real.sqrt C_φ * M_v + Real.sqrt C_I) ^ 2 =
            C_φ * M_v ^ 2 + C_I + 2 * Real.sqrt C_φ * M_v * Real.sqrt C_I := by
          calc (Real.sqrt C_φ * M_v + Real.sqrt C_I) ^ 2
              = (Real.sqrt C_φ) ^ 2 * M_v ^ 2 + (Real.sqrt C_I) ^ 2 +
                  2 * Real.sqrt C_φ * M_v * Real.sqrt C_I := by ring
            _ = _ := by rw [Real.sq_sqrt hCφ_pos.le, Real.sq_sqrt hCI_nn]
        have hcross : 0 ≤ 2 * Real.sqrt C_φ * M_v * Real.sqrt C_I := by positivity
        have hmax_le : max (C_φ * M_v ^ 2) C_I ≤ C_φ * M_v ^ 2 + C_I :=
          max_le (le_add_of_nonneg_right hCI_nn) (le_add_of_nonneg_left (by positivity))
        nlinarith [sq_nonneg (gflow.v x s₀)]
      nlinarith [abs_nonneg (deriv (fun θ' ↦ gflow.v θ' s₀) x),
        show 0 ≤ Real.sqrt C_φ * M_v + Real.sqrt C_I by positivity]
    have hvs₀_diff := (gflow.v_slice_smooth hmem₀.2.1).differentiable (by simp)
    have hnear : ∀ x ∈ Icc θ₀ (θ₀ + δ),
        (3 / 4 : ℝ) * M_v - Real.sqrt C_I * δ ≤ gflow.v x s₀ := fun x hx ↦ by
      rcases eq_or_lt_of_le hx.1 with rfl | hlt
      · have : 0 ≤ Real.sqrt C_I * δ := by positivity
        linarith
      · obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope (fun z ↦ gflow.v z s₀)
          (deriv (fun z ↦ gflow.v z s₀)) hlt hvs₀_diff.continuous.continuousOn
          fun z _ ↦ (hvs₀_diff z).hasDerivAt
        have hdx_pos : 0 < x - θ₀ := sub_pos.mpr hlt
        have hdx_le : x - θ₀ ≤ δ := by linarith [hx.2]
        have hdiff : M_v - gflow.v x s₀ ≤ (Real.sqrt C_φ * M_v + Real.sqrt C_I) * δ := by
          have heq : M_v - gflow.v x s₀ = -deriv (fun z ↦ gflow.v z s₀) ξ * (x - θ₀) := by
            dsimp [M_v]; rw [hslope]; field_simp [hdx_pos.ne']; ring
          rw [heq]
          calc -deriv (fun z ↦ gflow.v z s₀) ξ * (x - θ₀)
              ≤ |deriv (fun z ↦ gflow.v z s₀) ξ| * (x - θ₀) :=
                mul_le_mul_of_nonneg_right (neg_le_abs _) hdx_pos.le
            _ ≤ (Real.sqrt C_φ * M_v + Real.sqrt C_I) * δ :=
                mul_le_mul (hdv_le ξ) hdx_le hdx_pos.le (by positivity)
        have hsqrt_prod : Real.sqrt C_φ * δ ≤ 1 / 4 := by
          have h1 : δ ≤ 1 / (4 * (Real.sqrt C_φ + 1)) := min_le_right _ _
          have h2 : Real.sqrt C_φ * δ ≤ Real.sqrt C_φ * (1 / (4 * (Real.sqrt C_φ + 1))) :=
            mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
          have h3 : Real.sqrt C_φ * (1 / (4 * (Real.sqrt C_φ + 1))) ≤ 1 / 4 := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith [Real.sqrt_nonneg C_φ]
          linarith
        nlinarith
    have hint_low : δ * ((3 / 4 : ℝ) * M_v - Real.sqrt C_I * δ) ≤
        ∫ x in θ₀..(θ₀ + δ), gflow.v x s₀ := by
      have hconst : δ * ((3 / 4 : ℝ) * M_v - Real.sqrt C_I * δ) =
          ∫ _ in θ₀..(θ₀ + δ), ((3 / 4 : ℝ) * M_v - Real.sqrt C_I * δ) := by
        rw [intervalIntegral.integral_const]; simp [smul_eq_mul, mul_comm]
      rw [hconst]
      exact intervalIntegral.integral_mono_on (by linarith)
        (continuous_const.intervalIntegrable _ _)
        ((gflow.v_slice_smooth hmem₀.2.1).continuous.intervalIntegrable _ _) hnear
    have hint_up : (∫ x in θ₀..(θ₀ + δ), gflow.v x s₀) ≤ F_max := by
      calc (∫ x in θ₀..(θ₀ + δ), gflow.v x s₀)
          ≤ ∫ x in θ₀..(θ₀ + period m), gflow.v x s₀ :=
            intervalIntegral.integral_mono_interval le_rfl (by linarith)
              (by linarith [min_le_left (period m) (1 / (4 * (Real.sqrt C_φ + 1)))])
              (Filter.Eventually.of_forall fun x ↦ (gflow.v_pos x s₀ hmem₀.2.1).le)
              ((gflow.v_slice_smooth hmem₀.2.1).continuous.intervalIntegrable _ _)
        _ = ∫ x in (0 : ℝ)..period m, gflow.v x s₀ := by
            simpa using (gflow.v_periodic s₀ hmem₀.2.1).intervalIntegral_add_eq θ₀ 0
        _ ≤ F_max := hF_bd s₀ hmem₀.2.1
    have hMv_le_Cv : M_v ≤ C_v := by
      have h1 : (3 / 4 : ℝ) * M_v - Real.sqrt C_I * δ ≤ F_max / δ :=
        (le_div_iff₀ hδ_pos).mpr (by linarith)
      have h2 : M_v ≤ (4 / 3 : ℝ) * (F_max / δ + Real.sqrt C_I * δ) := by linarith
      exact h2.trans (le_max_right _ _)
    calc gflow.v θ_q t_q ≤ M_v := hv_le_Mv θ_q t_q ⟨ht_q0, le_rfl⟩
      _ ≤ C_v := hMv_le_Cv
  set C_dv : ℝ := Real.sqrt (C_φ * C_v ^ 2 + C_I)
  have hdv_global : ∀ θ : ℝ, ∀ t ∈ Ici 0, |deriv (fun θ' ↦ gflow.v θ' t) θ| ≤ C_dv := by
    intro θ t ht
    have ht0 : 0 ≤ t := ht
    let flow := gflow.toFiniteHorizon (t + 1) (by linarith)
    have hgrad := flow.gradient_estimate hφ_min_pos (fun x ↦ (hφ_bounds x).1)
      hMdφ_nn hMdφ ⟨ht0, by linarith⟩ hCv_pos.le (fun x s hs ↦ hv_upper x s hs.1) hCI_nn
      (fun x ↦ hCI_all x) θ t ⟨ht0, le_rfl⟩
    change (gflow.v θ t) ^ 2 + (deriv (fun θ' ↦ gflow.v θ' t) θ) ^ 2 ≤
      max (C_φ * C_v ^ 2) C_I at hgrad
    have hsum_le : (gflow.v θ t) ^ 2 + (deriv (fun θ' ↦ gflow.v θ' t) θ) ^ 2 ≤
        C_φ * C_v ^ 2 + C_I := by
      have h1nn : 0 ≤ C_φ * C_v ^ 2 := by positivity
      rcases le_max_iff.mp hgrad with h1 | h2
      · linarith [hCI_nn]
      · linarith
    have hsq : |deriv (fun θ' ↦ gflow.v θ' t) θ| ^ 2 ≤ C_dv ^ 2 := by
      rw [sq_abs, Real.sq_sqrt (by positivity)]
      nlinarith [sq_nonneg (gflow.v θ t)]
    nlinarith [abs_nonneg (deriv (fun θ' ↦ gflow.v θ' t) θ),
      Real.sqrt_nonneg (C_φ * C_v ^ 2 + C_I)]
  set q : ℝ := 1 / α
  have hq_ge1 : 1 ≤ q := (one_le_div gflow.hα_pos).mpr gflow.hα_le
  have hq_pos : 0 < q := one_div_pos.mpr gflow.hα_pos
  set δ₁ : ℝ := min 1 (period m)
  have hδ₁_pos : 0 < δ₁ := lt_min zero_lt_one hP_pos
  set c_0 : ℝ := σ_min * φ_min / (C_v + C_dv + 1) ^ (q - 1)
  have hc0_pos : 0 < c_0 := by positivity
  set c_v : ℝ := min 1 (min (c_0 * δ₁ / (gflow.Ls 0 + 1))
    ((C_dv + 1) * δ₁ / Real.exp ((C_dv + 1) * gflow.Ls 0 / c_0)))
  have hcv_pos : 0 < c_v := by
    have := (gflow.Ls_pos (show (0 : ℝ) ∈ Ici 0 from le_rfl)).le
    positivity
  refine ⟨c_v, C_v, C_dv, hcv_pos, hCv_pos, Real.sqrt_nonneg _, fun θ₀ t ht ↦ ?_⟩
  refine ⟨?_, hv_upper θ₀ t ht, hdv_global θ₀ t ht⟩
  set e : ℝ := gflow.v θ₀ t
  have he_pos : 0 < e := gflow.v_pos θ₀ t ht
  have hCdv_nn : 0 ≤ C_dv := Real.sqrt_nonneg _
  rcases le_or_gt 1 e with he_ge1 | he_lt1
  · exact (min_le_left _ _).trans he_ge1
  · have hv_diff := (gflow.v_slice_smooth ht).differentiable (by simp)
    have hlip : ∀ r ∈ Icc (0 : ℝ) δ₁, gflow.v (θ₀ + r) t ≤ e + C_dv * r := fun r hr ↦ by
      rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
      · simp [e]
      · obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope (fun z ↦ gflow.v z t)
          (deriv (fun z ↦ gflow.v z t)) (by linarith : θ₀ < θ₀ + r)
          hv_diff.continuous.continuousOn fun z _ ↦ (hv_diff z).hasDerivAt
        have heq : gflow.v (θ₀ + r) t - e = deriv (fun z ↦ gflow.v z t) ξ * r := by
          dsimp [e]; rw [hslope]; field_simp [hr_pos.ne']; ring
        have h1 : deriv (fun z ↦ gflow.v z t) ξ * r ≤ C_dv * r :=
          mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hdv_global ξ t ht)) hr.1
        linarith
    have hpt_low : ∀ r ∈ Icc (0 : ℝ) δ₁,
        c_0 * (e + (C_dv + 1) * r)⁻¹ ≤
          a.σ (θ₀ + r) * a.φ (θ₀ + r) / (gflow.v (θ₀ + r) t) ^ q := fun r hr ↦ by
      have hv_r_pos : 0 < gflow.v (θ₀ + r) t := gflow.v_pos (θ₀ + r) t ht
      have hr1 : r ≤ 1 := hr.2.trans (min_le_left _ _)
      have he_r_pos : 0 < e + (C_dv + 1) * r :=
        add_pos_of_pos_of_nonneg he_pos (mul_nonneg (by linarith) hr.1)
      have hbase_le : gflow.v (θ₀ + r) t ≤ e + (C_dv + 1) * r := by
        have : C_dv * r ≤ (C_dv + 1) * r := mul_le_mul_of_nonneg_right (by linarith) hr.1
        linarith [hlip r hr]
      have hbase_up : e + (C_dv + 1) * r ≤ C_v + C_dv + 1 := by
        have hmul : (C_dv + 1) * r ≤ C_dv + 1 := mul_le_of_le_one_right (by linarith) hr1
        have h1_Cv : 1 ≤ C_v := le_max_left _ _
        linarith [he_lt1, h1_Cv, hmul]
      have hden_le : (gflow.v (θ₀ + r) t) ^ q ≤
          (C_v + C_dv + 1) ^ (q - 1) * (e + (C_dv + 1) * r) := by
        have h1 : (gflow.v (θ₀ + r) t) ^ q ≤ (e + (C_dv + 1) * r) ^ q :=
          Real.rpow_le_rpow hv_r_pos.le hbase_le hq_pos.le
        have h2 : (e + (C_dv + 1) * r) ^ q =
            (e + (C_dv + 1) * r) ^ (q - 1) * (e + (C_dv + 1) * r) := by
          have : q = (q - 1) + 1 := by ring
          conv_lhs => rw [this, Real.rpow_add he_r_pos, Real.rpow_one]
        have h3 : (e + (C_dv + 1) * r) ^ (q - 1) ≤ (C_v + C_dv + 1) ^ (q - 1) :=
          Real.rpow_le_rpow he_r_pos.le hbase_up (sub_nonneg.mpr hq_ge1)
        nlinarith [he_r_pos]
      have hden1_pos : 0 < (C_v + C_dv + 1) ^ (q - 1) * (e + (C_dv + 1) * r) := by positivity
      calc c_0 * (e + (C_dv + 1) * r)⁻¹
          = (σ_min * φ_min) / ((C_v + C_dv + 1) ^ (q - 1) * (e + (C_dv + 1) * r)) := by
            dsimp only [c_0]; field_simp [hden1_pos.ne']
        _ ≤ (a.σ (θ₀ + r) * a.φ (θ₀ + r)) / (gflow.v (θ₀ + r) t) ^ q :=
            div_le_div₀ (mul_nonneg (a.pos _).le (a.φ_pos _).le)
              (mul_le_mul (hσ_bounds _).1 (hφ_bounds _).1 hφ_min_pos.le
                (hσ_min_pos.trans_le (hσ_bounds _).1).le)
              (Real.rpow_pos_of_pos hv_r_pos _) hden_le
    have hLs_ge : c_0 * (∫ r in (0 : ℝ)..δ₁, (e + (C_dv + 1) * r)⁻¹) ≤ gflow.Ls 0 := by
      have hint_low : IntervalIntegrable (fun r ↦ c_0 * (e + (C_dv + 1) * r)⁻¹) volume 0 δ₁ :=
        (continuousOn_const.mul ((continuousOn_const.add
          (continuousOn_const.mul continuousOn_id)).inv₀
          fun (r : ℝ) (hr : r ∈ Icc 0 δ₁) ↦ (add_pos_of_pos_of_nonneg he_pos
            (mul_nonneg (by linarith) hr.1)).ne')).intervalIntegrable_of_Icc hδ₁_pos.le
      have hint_hi : IntervalIntegrable
          (fun r ↦ a.σ (θ₀ + r) * a.φ (θ₀ + r) / (gflow.v (θ₀ + r) t) ^ q) volume 0 δ₁ :=
        (((a.smooth.continuous.comp (continuous_const.add continuous_id)).mul
          (a.φ_smooth.continuous.comp (continuous_const.add continuous_id))).div
          (((gflow.v_slice_smooth ht).continuous.comp
            (continuous_const.add continuous_id)).rpow_const
            fun r ↦ Or.inl (gflow.v_pos (θ₀ + r) t ht).ne')
          fun r ↦ (Real.rpow_pos_of_pos (gflow.v_pos (θ₀ + r) t ht) _).ne').intervalIntegrable
          0 δ₁
      have h1 := intervalIntegral.integral_mono_on hδ₁_pos.le hint_low hint_hi hpt_low
      rw [intervalIntegral.integral_const_mul] at h1
      have hshift : (∫ r in (0 : ℝ)..δ₁,
          a.σ (θ₀ + r) * a.φ (θ₀ + r) / (gflow.v (θ₀ + r) t) ^ q) ≤ gflow.Ls t := by
        have hint_per : IntervalIntegrable
            (fun r ↦ a.σ (θ₀ + r) * a.φ (θ₀ + r) / (gflow.v (θ₀ + r) t) ^ q)
            volume 0 (period m) :=
          (((a.smooth.continuous.comp (continuous_const.add continuous_id)).mul
            (a.φ_smooth.continuous.comp (continuous_const.add continuous_id))).div
            (((gflow.v_slice_smooth ht).continuous.comp
              (continuous_const.add continuous_id)).rpow_const
              fun r ↦ Or.inl (gflow.v_pos (θ₀ + r) t ht).ne')
            fun r ↦ (Real.rpow_pos_of_pos (gflow.v_pos (θ₀ + r) t ht) _).ne').intervalIntegrable
            0 (period m)
        calc (∫ r in (0 : ℝ)..δ₁, a.σ (θ₀ + r) * a.φ (θ₀ + r) / (gflow.v (θ₀ + r) t) ^ q)
            ≤ ∫ r in (0 : ℝ)..period m,
                a.σ (θ₀ + r) * a.φ (θ₀ + r) / (gflow.v (θ₀ + r) t) ^ q :=
              intervalIntegral.integral_mono_interval le_rfl hδ₁_pos.le (min_le_right _ _)
                (Filter.Eventually.of_forall fun r ↦ div_nonneg
                  (mul_nonneg (a.pos _).le (a.φ_pos _).le)
                  (Real.rpow_nonneg (gflow.v_pos (θ₀ + r) t ht).le _)) hint_per
          _ = gflow.Ls t := by
              have hper : Periodic (fun x ↦ a.σ x * a.φ x / (gflow.v x t) ^ q) (period m) :=
                fun x ↦ by
                  dsimp only
                  have hvper : gflow.v (x + period m) t = gflow.v x t := gflow.v_periodic t ht x
                  rw [a.periodic x, a.φ_periodic x, hvper]
              have hc := hper.intervalIntegral_add_eq θ₀ 0
              rw [zero_add] at hc
              have heq : (∫ x in θ₀..(θ₀ + period m), a.σ x * a.φ x / (gflow.v x t) ^ q) =
                  ∫ r in (0 : ℝ)..period m,
                    a.σ (θ₀ + r) * a.φ (θ₀ + r) / (gflow.v (θ₀ + r) t) ^ q := by
                have := intervalIntegral.integral_comp_add_left
                  (fun x ↦ a.σ x * a.φ x / (gflow.v x t) ^ q) θ₀ (a := 0) (b := period m)
                simpa using this.symm
              rw [← heq, hc]; rfl
      linarith [gflow.antitoneOn_Ls (show (0 : ℝ) ∈ Ici 0 from le_rfl) ht ht]
    have hCdv1_pos : 0 < C_dv + 1 := by linarith
    have hint_val : (∫ r in (0 : ℝ)..δ₁, (e + (C_dv + 1) * r)⁻¹) =
        (C_dv + 1)⁻¹ * Real.log ((e + (C_dv + 1) * δ₁) / e) := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := (0 : ℝ)) (b := δ₁)
        (f := fun r ↦ (C_dv + 1)⁻¹ * Real.log (e + (C_dv + 1) * r))
        (f' := fun r ↦ (e + (C_dv + 1) * r)⁻¹)
        (fun r hr ↦ by
          have hr0 : 0 ≤ r := (uIcc_of_le hδ₁_pos.le ▸ hr).1
          have hb_pos : 0 < e + (C_dv + 1) * r :=
            add_pos_of_pos_of_nonneg he_pos (mul_nonneg (by linarith) hr0)
          have hd_lin : HasDerivAt (fun z ↦ e + (C_dv + 1) * z) (C_dv + 1) r := by
            simpa using ((hasDerivAt_id r).const_mul (C_dv + 1)).const_add e
          have hd := ((Real.hasDerivAt_log hb_pos.ne').comp r hd_lin).const_mul (C_dv + 1)⁻¹
          refine hd.congr_deriv ?_
          field_simp [hCdv1_pos.ne', hb_pos.ne'])
        (((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).inv₀
          fun (r : ℝ) (hr : r ∈ Icc 0 δ₁) ↦ (add_pos_of_pos_of_nonneg he_pos
            (mul_nonneg (by linarith) hr.1)).ne').intervalIntegrable_of_Icc hδ₁_pos.le)
      rw [hftc, mul_zero, add_zero, ← mul_sub, ← Real.log_div (by positivity) he_pos.ne']
    rw [hint_val] at hLs_ge
    have harg_pos : 0 < (C_dv + 1) * δ₁ / e := by positivity
    have hlog_le : Real.log ((C_dv + 1) * δ₁ / e) ≤ (C_dv + 1) * gflow.Ls 0 / c_0 := by
      have h1 : Real.log ((C_dv + 1) * δ₁ / e) ≤ Real.log ((e + (C_dv + 1) * δ₁) / e) :=
        Real.log_le_log harg_pos (div_le_div_of_nonneg_right (by linarith) he_pos.le)
      have h2 :
          c_0 * ((C_dv + 1)⁻¹ * Real.log ((e + (C_dv + 1) * δ₁) / e)) ≤ gflow.Ls 0 := hLs_ge
      have h3 : (C_dv + 1)⁻¹ * Real.log ((e + (C_dv + 1) * δ₁) / e) ≤ gflow.Ls 0 / c_0 :=
        (le_div_iff₀ hc0_pos).mpr (by linarith)
      have h4 : Real.log ((e + (C_dv + 1) * δ₁) / e) ≤ (C_dv + 1) * (gflow.Ls 0 / c_0) := by
        have := mul_le_mul_of_nonneg_left h3 hCdv1_pos.le
        have hcancel : (C_dv + 1) * ((C_dv + 1)⁻¹ * Real.log ((e + (C_dv + 1) * δ₁) / e)) =
            Real.log ((e + (C_dv + 1) * δ₁) / e) := by field_simp [hCdv1_pos.ne']
        linarith
      calc Real.log ((C_dv + 1) * δ₁ / e)
          ≤ Real.log ((e + (C_dv + 1) * δ₁) / e) := h1
        _ ≤ (C_dv + 1) * (gflow.Ls 0 / c_0) := h4
        _ = (C_dv + 1) * gflow.Ls 0 / c_0 := by ring
    have hexp_le : (C_dv + 1) * δ₁ / e ≤ Real.exp ((C_dv + 1) * gflow.Ls 0 / c_0) := by
      rw [← Real.log_le_iff_le_exp harg_pos]
      exact hlog_le
    have he_ge : (C_dv + 1) * δ₁ / Real.exp ((C_dv + 1) * gflow.Ls 0 / c_0) ≤ e := by
      rw [div_le_iff₀ (Real.exp_pos _)]
      rw [div_le_iff₀ he_pos] at hexp_le
      linarith
    exact ((min_le_right _ _).trans (min_le_right _ _)).trans he_ge

/-! ### 2. Smoothness and bounds for `λ(t)`, `λ'(t)`, `v_t`, `v_{θθ}`, and `𝒟'(t)` -/

/-- Smoothness of `λ(t)` on `(0, ∞)`. -/
lemma contDiffOn_lam_Ioi : ContDiffOn ℝ ∞ gflow.lam (Ioi 0) := by
  have hv_open : ContDiffOn ℝ ∞ (uncurry gflow.v) (univ ×ˢ Ioi 0) :=
    gflow.v_smooth.mono (prod_mono Subset.rfl Ioi_subset_Ici_self)
  have hvs : ContDiffOn ℝ ∞ (uncurry fun s θ ↦ gflow.v θ s)
      (Ioi (0 : ℝ) ×ˢ [[(0 : ℝ), period m]]) :=
    hv_open.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn
      fun p (hp : p ∈ Ioi (0 : ℝ) ×ˢ [[(0 : ℝ), period m]]) ↦
        Set.mk_mem_prod (mem_univ p.2) hp.1
  have hφ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ a.φ p.2)
      (Ioi (0 : ℝ) ×ˢ [[(0 : ℝ), period m]]) :=
    (a.φ_smooth.comp contDiff_snd).contDiffOn
  have hopen_swap : IsOpen ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) := isOpen_univ.prod isOpen_Ioi
  have hv_rpow : ∀ q : ℝ, ContDiffOn ℝ ∞ (uncurry fun s θ ↦ (gflow.v θ s) ^ q)
      (Ioi (0 : ℝ) ×ˢ [[(0 : ℝ), period m]]) := fun q p hp ↦ by
    have hpos : gflow.v p.2 p.1 ≠ 0 := (gflow.v_pos p.2 p.1 hp.1.le).ne'
    have hv_at := hv_open.contDiffAt (hopen_swap.mem_nhds (Set.mk_mem_prod (mem_univ p.2) hp.1))
    have hswap : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ ↦ gflow.v x.2 x.1) p :=
      hv_at.comp p (contDiffAt_snd.prodMk contDiffAt_fst)
    exact (contDiffAt_rpow_of_ne hswap hpos).contDiffWithinAt
  have hJ : ContDiffOn ℝ ∞ (fun s ↦ nonlocalNumerator m a α (fun θ ↦ gflow.v θ s)) (Ioi 0) :=
    (hφ.mul (hv_rpow (1 - 1 / α))).parametric_intervalIntegral isOpen_Ioi
  have hL : ContDiffOn ℝ ∞ gflow.L (Ioi 0) := by
    have hL_raw : ContDiffOn ℝ ∞
        (fun s ↦ ∫ θ in (0 : ℝ)..period m, a.φ θ * (gflow.v θ s) ^ (-1 / α)) (Ioi 0) :=
      (hφ.mul (hv_rpow (-1 / α))).parametric_intervalIntegral isOpen_Ioi
    refine hL_raw.congr fun s hs ↦ ?_
    rw [gflow.L_def, angleLength_def]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [neg_div, Real.rpow_neg (gflow.v_pos θ s hs.le).le, div_eq_mul_inv]
  exact hJ.div hL fun s hs ↦ (gflow.L_pos hs.le).ne'

/-- Two-sided uniform positive bounds `0 < lam_min ≤ λ(t) ≤ Λ`. -/
lemma exists_lam_bounds (hLs_lim : 0 < gflow.anisotropicLengthLimit) :
    ∃ lam_min Λ : ℝ, 0 < lam_min ∧ 0 < Λ ∧
      ∀ t ∈ Ici 0, lam_min ≤ gflow.lam t ∧ gflow.lam t ≤ Λ := by
  obtain ⟨c_v, _, _, hcv_pos, _, _, hv_bd⟩ := gflow.exists_v_bounds hLs_lim
  obtain ⟨_, _, Λ, _, hΛ_pos, hL_lam⟩ := gflow.exists_L_and_lam_bounds hLs_lim
  refine ⟨c_v, Λ, hcv_pos, hΛ_pos, fun t ht ↦ ⟨?_, (hL_lam t ht).2.2⟩⟩
  rw [gflow.lam_def, nonlocalTerm_def, ← gflow.L_def t, le_div_iff₀ (gflow.L_pos ht),
    gflow.L_def, angleLength_def, nonlocalNumerator_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (period_nonneg m)
    ((continuous_const.mul (a.φ_smooth.continuous.div
      ((gflow.v_slice_smooth ht).continuous.rpow_const fun θ ↦
        Or.inl (gflow.v_pos θ t ht).ne')
      fun θ ↦ (Real.rpow_pos_of_pos (gflow.v_pos θ t ht) _).ne')).intervalIntegrable _ _)
    ((a.φ_smooth.continuous.mul ((gflow.v_slice_smooth ht).continuous.rpow_const fun θ ↦
      Or.inl (gflow.v_pos θ t ht).ne')).intervalIntegrable _ _)
    fun θ _ ↦ ?_
  have hv0 := gflow.v_pos θ t ht
  have hsplit : a.φ θ * (gflow.v θ t) ^ (1 - 1 / α) =
      gflow.v θ t * (a.φ θ / (gflow.v θ t) ^ (1 / α)) := by
    rw [sub_eq_add_neg, Real.rpow_add hv0, Real.rpow_one, Real.rpow_neg hv0.le, div_eq_mul_inv]
    ring
  rw [hsplit]
  exact mul_le_mul_of_nonneg_right (hv_bd θ t ht).1
    (div_nonneg (a.φ_pos θ).le (Real.rpow_nonneg hv0.le _))

/-- Time derivative of `J(t) = ∫_0^{2mπ} φ(θ) v(θ, t)^{1 - 1/α} dθ`. -/
lemma hasDerivAt_J {t : ℝ} (ht : t ∈ Ioi 0) :
    HasDerivAt (fun s ↦ nonlocalNumerator m a α (fun θ ↦ gflow.v θ s))
      ((α - 1) * ∫ θ in (0 : ℝ)..period m,
        (-(deriv (fun θ' ↦ gflow.v θ' t) θ) ^ 2 + (gflow.v θ t) ^ 2 -
          gflow.lam t * gflow.v θ t)) t := by
  have hP_pos : 0 < period m := period_pos gflow.hm
  set r : ℝ := t / 2
  have hr : 0 < r := half_pos ht
  have ht0 : 0 < t := ht
  have hK_sub : Icc (t - r) (t + r) ⊆ Ioi 0 := fun s hs ↦ by
    change 0 < s; dsimp [r] at hs; linarith [hs.1, ht0]
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) := isOpen_univ.prod isOpen_Ioi
  have hv_open : ContDiffOn ℝ ∞ (uncurry gflow.v) (univ ×ˢ Ioi 0) :=
    gflow.v_smooth.mono (prod_mono Subset.rfl Ioi_subset_Ici_self)
  let q : ℝ := 1 - 1 / α
  let dJ : ℝ → ℝ → ℝ := fun s θ ↦
    a.φ θ * (q * (gflow.v θ s) ^ (q - 1) * deriv (gflow.v θ) s)
  have hdJ_c : ContinuousOn (uncurry dJ) (Icc (t - r) (t + r) ×ˢ Icc 0 (period m)) := by
    have hvt_c : ContinuousOn (uncurry fun s θ ↦ deriv (gflow.v θ) s)
        (Icc (t - r) (t + r) ×ˢ Icc 0 (period m)) := by
      have hclm : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ fderiv ℝ (uncurry gflow.v) p (0, 1))
          (univ ×ˢ Ioi 0) :=
        ((hv_open.fderivWithin hopen.uniqueDiffOn (n := ∞) le_rfl).clm_apply
          contDiffOn_const).congr fun p hp ↦ by rw [fderivWithin_of_isOpen hopen hp]
      have hswap : ContinuousOn (fun p : ℝ × ℝ ↦ (p.2, p.1))
          (Icc (t - r) (t + r) ×ˢ Icc 0 (period m)) :=
        ((continuous_snd (X := ℝ) (Y := ℝ)).prodMk
          (continuous_fst (X := ℝ) (Y := ℝ))).continuousOn
      refine (hclm.continuousOn.comp hswap fun p hp ↦ ⟨mem_univ p.2, hK_sub hp.1⟩).congr
        fun p hp ↦ ?_
      have hv_at := hv_open.contDiffAt
        (hopen.mem_nhds (Set.mk_mem_prod (mem_univ p.2) (hK_sub hp.1)))
      have hline : HasDerivAt (fun s : ℝ ↦ (p.2, s)) (0, 1) p.1 :=
        (hasDerivAt_const p.1 p.2).prodMk (hasDerivAt_id p.1)
      have hd := (hv_at.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt p.1 hline
      simpa [Function.comp_def, uncurry] using hd.deriv
    have hvs_c : ContinuousOn (uncurry fun s θ ↦ gflow.v θ s)
        (Icc (t - r) (t + r) ×ˢ Icc 0 (period m)) :=
      gflow.v_swap_continuousOn.mono fun p hp ↦ ⟨(hK_sub hp.1).le, mem_univ _⟩
    have hφ_c : ContinuousOn (fun p : ℝ × ℝ ↦ a.φ p.2)
        (Icc (t - r) (t + r) ×ˢ Icc 0 (period m)) :=
      (a.φ_smooth.continuous.comp continuous_snd).continuousOn
    exact hφ_c.mul ((continuousOn_const.mul (hvs_c.rpow_const fun p hp ↦
      Or.inl (gflow.v_pos p.2 p.1 (hK_sub hp.1).le).ne')).mul hvt_c)
  obtain ⟨⟨s_m, θ_m⟩, _, hmax_dJ⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
      ((nonempty_Icc (a := t - r) (b := t + r).mpr (by linarith)).prod
        (nonempty_Icc (a := (0 : ℝ)) (b := period m).mpr hP_pos.le)) hdJ_c.norm
  have hF_meas : ∀ᶠ s in 𝓝 t,
      AEStronglyMeasurable (fun θ ↦ a.φ θ * (gflow.v θ s) ^ q)
        (volume.restrict (Ι 0 (period m))) := by
    filter_upwards [Icc_mem_nhds (a := t - r) (b := t + r) (by linarith) (by linarith)] with
      s hs
    rw [uIoc_of_le hP_pos.le]
    have hs0 : s ∈ Ici 0 := (hK_sub hs).le
    exact ((a.φ_smooth.continuous.mul ((gflow.v_slice_smooth hs0).continuous.rpow_const
      fun θ ↦ Or.inl (gflow.v_pos θ s hs0).ne')).continuousOn.mono
      Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hbound : ∀ᵐ θ ∂volume, θ ∈ Ι 0 (period m) → ∀ s ∈ Icc (t - r) (t + r),
      ‖dJ s θ‖ ≤ ‖dJ s_m θ_m‖ :=
    Filter.Eventually.of_forall fun θ hθ s hs ↦ by
      rw [uIoc_of_le hP_pos.le] at hθ
      have hm := hmax_dJ (Set.mk_mem_prod hs (Ioc_subset_Icc_self hθ))
      simpa [uncurry] using hm
  have hdiff_pt : ∀ᵐ θ ∂volume, θ ∈ Ι 0 (period m) → ∀ s ∈ Icc (t - r) (t + r),
      HasDerivAt (fun u ↦ a.φ θ * (gflow.v θ u) ^ q) (dJ s θ) s :=
    Filter.Eventually.of_forall fun θ _ s hs ↦ by
      have hv_at := hv_open.contDiffAt
        (hopen.mem_nhds (Set.mk_mem_prod (mem_univ θ) (hK_sub hs)))
      have hvd : HasDerivAt (gflow.v θ) (deriv (gflow.v θ) s) s :=
        ((hv_at.comp s (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
          (by simp)).hasDerivAt
      exact ((hvd.rpow_const (p := q)
        (Or.inl (gflow.v_pos θ s (hK_sub hs).le).ne')).const_mul (a.φ θ)).congr_deriv
        (by dsimp only [dJ]; ring)
  have hslice_c : ContinuousOn (fun θ ↦ dJ t θ) (Icc 0 (period m)) :=
    hdJ_c.comp ((continuous_const (y := t)).prodMk continuous_id).continuousOn
      fun θ hθ ↦ Set.mk_mem_prod ⟨by linarith, by linarith⟩ hθ
  have hslice_meas :
      AEStronglyMeasurable (fun θ ↦ dJ t θ) (volume.restrict (Ι 0 (period m))) := by
    rw [uIoc_of_le hP_pos.le]
    exact (hslice_c.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hd_J := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Icc_mem_nhds (a := t - r) (b := t + r) (by linarith) (by linarith)) hF_meas
    ((a.φ_smooth.continuous.mul ((gflow.v_slice_smooth ht.le).continuous.rpow_const
      fun θ ↦ Or.inl (gflow.v_pos θ t ht.le).ne')).intervalIntegrable _ _)
    hslice_meas
    hbound intervalIntegrable_const hdiff_pt).2
  have hv_s := gflow.v_slice_smooth ht.le
  have hv1_s : ContDiff ℝ ∞ (deriv (fun θ' ↦ gflow.v θ' t)) := by simpa using hv_s.iterate_deriv 1
  have hv2_s : ContDiff ℝ ∞ (deriv (deriv (fun θ' ↦ gflow.v θ' t))) := by
    simpa using hv1_s.iterate_deriv 1
  have hibp : (∫ θ in (0 : ℝ)..period m,
      gflow.v θ t * deriv (deriv (fun θ' ↦ gflow.v θ' t)) θ) =
      -∫ θ in (0 : ℝ)..period m, (deriv (fun θ' ↦ gflow.v θ' t) θ) ^ 2 := by
    rw [integral_mul_deriv_eq_neg_global hv_s hv1_s (gflow.v_periodic t ht.le)
      (periodic_deriv_global (hv_s.differentiable (by simp)) (gflow.v_periodic t ht.le))]
    refine congrArg Neg.neg (intervalIntegral.integral_congr fun θ _ ↦ ?_)
    ring
  have heval : (∫ θ in (0 : ℝ)..period m, dJ t θ) =
      (α - 1) * ∫ θ in (0 : ℝ)..period m,
        (-(deriv (fun θ' ↦ gflow.v θ' t) θ) ^ 2 + (gflow.v θ t) ^ 2 -
          gflow.lam t * gflow.v θ t) := by
    have hcongr : (∫ θ in (0 : ℝ)..period m, dJ t θ) =
        (α - 1) * ∫ θ in (0 : ℝ)..period m,
          (gflow.v θ t * deriv (deriv (fun θ' ↦ gflow.v θ' t)) θ +
            (gflow.v θ t) ^ 2 - gflow.lam t * gflow.v θ t) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      dsimp only [dJ, q]
      rw [gflow.v_evol θ t ht, ← gflow.lam_def t]
      have hv0 := gflow.v_pos θ t ht.le
      have hφ_ne : a.φ θ ≠ 0 := (a.φ_pos θ).ne'
      have hα_ne : α ≠ 0 := gflow.hα_pos.ne'
      have hrp : (gflow.v θ t) ^ (1 - 1 / α - 1) * (gflow.v θ t) ^ (1 + 1 / α) = gflow.v θ t := by
        rw [← Real.rpow_add hv0, show 1 - 1 / α - 1 + (1 + 1 / α) = 1 by ring, Real.rpow_one]
      calc a.φ θ * ((1 - 1 / α) * (gflow.v θ t) ^ (1 - 1 / α - 1) *
            ((α / a.φ θ) * (gflow.v θ t) ^ (1 + 1 / α) *
              (deriv (deriv (fun θ' ↦ gflow.v θ' t)) θ + gflow.v θ t - gflow.lam t)))
          = (a.φ θ / a.φ θ) * ((1 - 1 / α) * α) *
              ((gflow.v θ t) ^ (1 - 1 / α - 1) * (gflow.v θ t) ^ (1 + 1 / α)) *
              (deriv (deriv (fun θ' ↦ gflow.v θ' t)) θ + gflow.v θ t - gflow.lam t) := by ring
        _ = 1 * (α - 1) * gflow.v θ t *
              (deriv (deriv (fun θ' ↦ gflow.v θ' t)) θ + gflow.v θ t - gflow.lam t) := by
            rw [div_self hφ_ne, hrp]; field_simp [hα_ne]
        _ = (α - 1) * (gflow.v θ t * deriv (deriv (fun θ' ↦ gflow.v θ' t)) θ +
              (gflow.v θ t) ^ 2 - gflow.lam t * gflow.v θ t) := by ring
    rw [hcongr]
    congr 1
    have hi1 : IntervalIntegrable
        (fun θ ↦ gflow.v θ t * deriv (deriv (fun θ' ↦ gflow.v θ' t)) θ) volume 0 (period m) :=
      (hv_s.continuous.mul hv2_s.continuous).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun θ ↦ (gflow.v θ t) ^ 2) volume 0 (period m) :=
      (hv_s.continuous.pow 2).intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun θ ↦ gflow.lam t * gflow.v θ t) volume 0 (period m) :=
      (continuous_const.mul hv_s.continuous).intervalIntegrable _ _
    have hi4 : IntervalIntegrable (fun θ ↦ -(deriv (fun θ' ↦ gflow.v θ' t) θ) ^ 2)
        volume 0 (period m) := ((hv1_s.continuous.pow 2).neg).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_sub (hi4.add hi2) hi3, intervalIntegral.integral_add hi4 hi2,
      intervalIntegral.integral_neg, hibp]
  have heq_fn : (fun s ↦ nonlocalNumerator m a α (fun θ ↦ gflow.v θ s)) =
      fun s ↦ ∫ θ in (0 : ℝ)..period m, a.φ θ * (gflow.v θ s) ^ q := rfl
  rw [heq_fn, ← heval]
  exact hd_J

/-- Uniform global bound on `|λ'(t)|` for `t > 0`. -/
lemma exists_deriv_lam_bound (hLs_lim : 0 < gflow.anisotropicLengthLimit) :
    ∃ M_lam' : ℝ, 0 ≤ M_lam' ∧ ∀ t ∈ Ioi 0, |deriv gflow.lam t| ≤ M_lam' := by
  obtain ⟨_, C_v, C_dv, _, hCv_pos, hCdv_nn, hv_bd⟩ := gflow.exists_v_bounds hLs_lim
  obtain ⟨l_min, _, Λ, hl_min_pos, hΛ_pos, hL_lam⟩ := gflow.exists_L_and_lam_bounds hLs_lim
  have hP_nn : 0 ≤ period m := period_nonneg m
  set C_L' : ℝ := period m * (C_v + Λ)
  set C_J' : ℝ := |α - 1| * (period m * (C_dv ^ 2 + C_v ^ 2 + Λ * C_v))
  set M_lam' : ℝ := (C_J' + Λ * C_L') / l_min
  refine ⟨M_lam', by positivity, fun t ht ↦ ?_⟩
  have hdJ := gflow.hasDerivAt_J ht
  have hdL := gflow.hasDerivAt_L ht
  have hL_ne : gflow.L t ≠ 0 := (gflow.L_pos ht.le).ne'
  have hdlam : HasDerivAt gflow.lam
      ((((α - 1) * ∫ θ in (0 : ℝ)..period m,
          (-(deriv (fun θ' ↦ gflow.v θ' t) θ) ^ 2 + (gflow.v θ t) ^ 2 -
            gflow.lam t * gflow.v θ t)) * gflow.L t -
        nonlocalNumerator m a α (fun θ ↦ gflow.v θ t) *
          (-∫ θ in (0 : ℝ)..period m, (gflow.v θ t - gflow.lam t))) /
      (gflow.L t) ^ 2) t :=
    hdJ.div hdL hL_ne
  rw [hdlam.deriv]
  have hv_s := gflow.v_slice_smooth ht.le
  have hv1_s : ContDiff ℝ ∞ (deriv (fun θ' ↦ gflow.v θ' t)) := by simpa using hv_s.iterate_deriv 1
  have hL'_abs : |∫ θ in (0 : ℝ)..period m, (gflow.v θ t - gflow.lam t)| ≤ C_L' := by
    calc |∫ θ in (0 : ℝ)..period m, (gflow.v θ t - gflow.lam t)|
        ≤ ∫ θ in (0 : ℝ)..period m, |gflow.v θ t - gflow.lam t| := by
          rw [← Real.norm_eq_abs]
          exact intervalIntegral.norm_integral_le_integral_norm hP_nn
      _ ≤ ∫ _ in (0 : ℝ)..period m, (C_v + Λ) := by
          refine intervalIntegral.integral_mono_on hP_nn
            ((hv_s.continuous.sub continuous_const).abs.intervalIntegrable _ _)
            (continuous_const.intervalIntegrable _ _) fun θ _ ↦ ?_
          have hv0 := (hv_bd θ t ht.le).1
          have hlam0 := (gflow.lam_pos ht.le).le
          calc |gflow.v θ t - gflow.lam t|
              ≤ |gflow.v θ t| + |gflow.lam t| := abs_sub _ _
            _ = gflow.v θ t + gflow.lam t := by
                rw [abs_of_nonneg (by linarith), abs_of_nonneg hlam0]
            _ ≤ C_v + Λ := add_le_add (hv_bd θ t ht.le).2.1 (hL_lam t ht.le).2.2
      _ = C_L' := by rw [intervalIntegral.integral_const]; simp [smul_eq_mul, C_L']
  have hJ'_abs : |(α - 1) * ∫ θ in (0 : ℝ)..period m,
      (-(deriv (fun θ' ↦ gflow.v θ' t) θ) ^ 2 + (gflow.v θ t) ^ 2 -
        gflow.lam t * gflow.v θ t)| ≤ C_J' := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc |∫ θ in (0 : ℝ)..period m,
            (-(deriv (fun θ' ↦ gflow.v θ' t) θ) ^ 2 + (gflow.v θ t) ^ 2 -
              gflow.lam t * gflow.v θ t)|
        ≤ ∫ θ in (0 : ℝ)..period m,
            |-(deriv (fun θ' ↦ gflow.v θ' t) θ) ^ 2 + (gflow.v θ t) ^ 2 -
              gflow.lam t * gflow.v θ t| := by
          rw [← Real.norm_eq_abs]
          exact intervalIntegral.norm_integral_le_integral_norm hP_nn
      _ ≤ ∫ _ in (0 : ℝ)..period m, (C_dv ^ 2 + C_v ^ 2 + Λ * C_v) := by
          refine intervalIntegral.integral_mono_on hP_nn
            ((((hv1_s.continuous.pow 2).neg.add (hv_s.continuous.pow 2)).sub
              (continuous_const.mul hv_s.continuous)).abs.intervalIntegrable _ _)
            (continuous_const.intervalIntegrable _ _) fun θ _ ↦ ?_
          have hv0 := (hv_bd θ t ht.le).1
          have hlam0 := (gflow.lam_pos ht.le).le
          have h1 : (deriv (fun θ' ↦ gflow.v θ' t) θ) ^ 2 ≤ C_dv ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hv_bd θ t ht.le).2.2 2
          have h2 : (gflow.v θ t) ^ 2 ≤ C_v ^ 2 :=
            pow_le_pow_left₀ (by linarith) (hv_bd θ t ht.le).2.1 2
          have h3 : gflow.lam t * gflow.v θ t ≤ Λ * C_v :=
            mul_le_mul (hL_lam t ht.le).2.2 (hv_bd θ t ht.le).2.1 (by linarith) hΛ_pos.le
          calc |-(deriv (fun θ' ↦ gflow.v θ' t) θ) ^ 2 + (gflow.v θ t) ^ 2 -
                gflow.lam t * gflow.v θ t|
              ≤ |-(deriv (fun θ' ↦ gflow.v θ' t) θ) ^ 2 + (gflow.v θ t) ^ 2| +
                  |gflow.lam t * gflow.v θ t| := abs_sub _ _
            _ ≤ |-(deriv (fun θ' ↦ gflow.v θ' t) θ) ^ 2| + |(gflow.v θ t) ^ 2| +
                  |gflow.lam t * gflow.v θ t| := by
                have habs1 := abs_add_le
                  (-(deriv (fun θ' ↦ gflow.v θ' t) θ) ^ 2) ((gflow.v θ t) ^ 2)
                linarith [habs1]
            _ = (deriv (fun θ' ↦ gflow.v θ' t) θ) ^ 2 + (gflow.v θ t) ^ 2 +
                  gflow.lam t * gflow.v θ t := by
                rw [abs_neg, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _),
                  abs_of_nonneg (mul_nonneg hlam0 (by linarith))]
            _ ≤ C_dv ^ 2 + C_v ^ 2 + Λ * C_v := by linarith [h1, h2, h3]
      _ = period m * (C_dv ^ 2 + C_v ^ 2 + Λ * C_v) := by
          rw [intervalIntegral.integral_const]; simp [smul_eq_mul]
  have hJ_eq : nonlocalNumerator m a α (fun θ ↦ gflow.v θ t) = gflow.lam t * gflow.L t := by
    rw [gflow.lam_def, nonlocalTerm_def, ← gflow.L_def t, div_mul_cancel₀ _ hL_ne]
  have hL_pos := gflow.L_pos ht.le
  have hnum_abs : |((α - 1) * ∫ θ in (0 : ℝ)..period m,
      (-(deriv (fun θ' ↦ gflow.v θ' t) θ) ^ 2 + (gflow.v θ t) ^ 2 -
        gflow.lam t * gflow.v θ t)) * gflow.L t -
      nonlocalNumerator m a α (fun θ ↦ gflow.v θ t) *
        (-∫ θ in (0 : ℝ)..period m, (gflow.v θ t - gflow.lam t))| ≤
      (C_J' + Λ * C_L') * gflow.L t := by
    rw [hJ_eq]
    calc |((α - 1) * ∫ θ in (0 : ℝ)..period m,
            (-(deriv (fun θ' ↦ gflow.v θ' t) θ) ^ 2 + (gflow.v θ t) ^ 2 -
              gflow.lam t * gflow.v θ t)) * gflow.L t -
          gflow.lam t * gflow.L t *
            (-∫ θ in (0 : ℝ)..period m, (gflow.v θ t - gflow.lam t))|
        ≤ |((α - 1) * ∫ θ in (0 : ℝ)..period m,
              (-(deriv (fun θ' ↦ gflow.v θ' t) θ) ^ 2 + (gflow.v θ t) ^ 2 -
                gflow.lam t * gflow.v θ t)) * gflow.L t| +
            |gflow.lam t * gflow.L t *
              (-∫ θ in (0 : ℝ)..period m, (gflow.v θ t - gflow.lam t))| := abs_sub _ _
      _ = |(α - 1) * ∫ θ in (0 : ℝ)..period m,
              (-(deriv (fun θ' ↦ gflow.v θ' t) θ) ^ 2 + (gflow.v θ t) ^ 2 -
                gflow.lam t * gflow.v θ t)| * gflow.L t +
            gflow.lam t * gflow.L t *
              |∫ θ in (0 : ℝ)..period m, (gflow.v θ t - gflow.lam t)| := by
          simp only [abs_mul, abs_neg, abs_of_pos hL_pos, abs_of_pos (gflow.lam_pos ht.le)]
      _ ≤ C_J' * gflow.L t + Λ * gflow.L t * C_L' := by
          refine add_le_add (mul_le_mul_of_nonneg_right hJ'_abs hL_pos.le) ?_
          have h1 := mul_le_mul_of_nonneg_right (hL_lam t ht.le).2.2 hL_pos.le
          exact mul_le_mul h1 hL'_abs (abs_nonneg _) (by positivity)
      _ = (C_J' + Λ * C_L') * gflow.L t := by ring
  rw [abs_div, abs_of_pos (sq_pos_of_pos hL_pos)]
  calc |((α - 1) * ∫ θ in (0 : ℝ)..period m,
          (-(deriv (fun θ' ↦ gflow.v θ' t) θ) ^ 2 + (gflow.v θ t) ^ 2 -
            gflow.lam t * gflow.v θ t)) * gflow.L t -
        nonlocalNumerator m a α (fun θ ↦ gflow.v θ t) *
          (-∫ θ in (0 : ℝ)..period m, (gflow.v θ t - gflow.lam t))| / (gflow.L t) ^ 2
      ≤ ((C_J' + Λ * C_L') * gflow.L t) / (gflow.L t) ^ 2 :=
        div_le_div_of_nonneg_right hnum_abs (sq_nonneg _)
    _ = (C_J' + Λ * C_L') / gflow.L t := by field_simp [hL_ne]
    _ ≤ M_lam' := div_le_div_of_nonneg_left (by positivity) hl_min_pos (hL_lam t ht.le).1

/-- Uniform global bounds on `|v_t(θ, t)|` and `|v_{θθ}(θ, t)|` via `interior_time_deriv_bound`. -/
lemma exists_vt_and_vxx_bounds (hLs_lim : 0 < gflow.anisotropicLengthLimit) :
    ∃ M_vt M_v2 : ℝ, 0 ≤ M_vt ∧ 0 ≤ M_v2 ∧
      ∀ θ : ℝ, ∀ t ∈ Ici 0,
        |deriv (gflow.v θ) t| ≤ M_vt ∧ |deriv (deriv (fun θ' ↦ gflow.v θ' t)) θ| ≤ M_v2 := by
  obtain ⟨c_v, C_v, C_dv, hcv_pos, hCv_pos, hCdv_nn, hv_bd⟩ := gflow.exists_v_bounds hLs_lim
  obtain ⟨_, _, Λ, _, hΛ_pos, hL_lam⟩ := gflow.exists_L_and_lam_bounds hLs_lim
  obtain ⟨M_lam', hMlam'_nn, hlam'_bd⟩ := gflow.exists_deriv_lam_bound hLs_lim
  obtain ⟨φ_min, φ_max, hφ_min_pos, hφ_bounds⟩ := a.exists_φ_bounds gflow.hm
  obtain ⟨M_dφ, hMdφ_nn, hMdφ⟩ := a.exists_deriv_φ_bound gflow.hm
  have hφ_max_pos : 0 < φ_max :=
    lt_of_lt_of_le (lt_of_lt_of_le hφ_min_pos (hφ_bounds 0).1) (hφ_bounds 0).2
  have hα_pos := gflow.hα_pos
  set a_min : ℝ := α / φ_max
  set a_max : ℝ := α / φ_min
  have ha_min_pos : 0 < a_min := div_pos gflow.hα_pos hφ_max_pos
  have ha_max_ge : a_min ≤ a_max :=
    div_le_div_of_nonneg_left gflow.hα_pos.le hφ_min_pos
      ((hφ_bounds 0).1.trans (hφ_bounds 0).2)
  set M_a : ℝ := α * M_dφ / φ_min ^ 2
  have hMa_nn : 0 ≤ M_a := by dsimp only [M_a]; positivity
  obtain ⟨M_t, hMt_nn, hbern⟩ := interior_time_deriv_bound (M_a := M_a)
    (x₁ := -1) (x₂ := 1) (t₁ := -1) (t₂ := 0) (x₁' := -1 / 2) (x₂' := 1 / 2) (t₁' := -1 / 2)
    (by norm_num) (by norm_num) (by constructor <;> norm_num) (by constructor <;> norm_num)
    (by constructor <;> norm_num) gflow.two_le_p hcv_pos ha_min_pos hCv_pos.le hCdv_nn
    ha_max_ge hMa_nn hΛ_pos.le hMlam'_nn
  have hP_pos : 0 < period m := period_pos gflow.hm
  have hv_open : ContDiffOn ℝ ∞ (uncurry gflow.v) (univ ×ˢ Ioi 0) :=
    gflow.v_smooth.mono (prod_mono Subset.rfl Ioi_subset_Ici_self)
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) := isOpen_univ.prod isOpen_Ioi
  have hvt_far : ∀ θ₀ : ℝ, ∀ t₀ : ℝ, 2 ≤ t₀ → |deriv (gflow.v θ₀) t₀| ≤ M_t := by
    intro θ₀ t₀ ht₀
    let u : ℝ → ℝ → ℝ := fun x s ↦ gflow.v (θ₀ + x) (t₀ + s)
    let b : ℝ → ℝ := fun x ↦ α / a.φ (θ₀ + x)
    let η : ℝ → ℝ := fun s ↦ gflow.lam (t₀ + s)
    have hshift_pos : ∀ s ∈ Icc (-1 : ℝ) 0, t₀ + s ∈ Ioi 0 := fun s hs ↦ by
      change 0 < t₀ + s; linarith [hs.1]
    have hres := hbern u b η
      (fun z hz ↦ by
        have hmem : (θ₀ + z.1, t₀ + z.2) ∈ (univ : Set ℝ) ×ˢ Ioi (0 : ℝ) :=
          Set.mk_mem_prod (mem_univ _) (hshift_pos z.2 hz.2)
        exact (hv_open.contDiffAt (hopen.mem_nhds hmem)).comp z
          ((contDiffAt_const.add contDiffAt_fst).prodMk (contDiffAt_const.add contDiffAt_snd)))
      (fun x _ ↦ ((contDiff_const.div (a.φ_smooth.comp (contDiff_const.add contDiff_id))
        fun y ↦ (a.φ_pos _).ne').contDiffAt))
      (fun s hs ↦ (gflow.contDiffOn_lam_Ioi.contDiffAt
        (Ioi_mem_nhds (hshift_pos s hs))).comp s (contDiffAt_const.add contDiffAt_id))
      (fun x _ s hs ↦ by
        have hbd := hv_bd (θ₀ + x) (t₀ + s) (hshift_pos s hs).le
        refine ⟨hbd.1, hbd.2.1, ?_⟩
        have hd : deriv (fun y ↦ u y s) x = deriv (fun θ' ↦ gflow.v θ' (t₀ + s)) (θ₀ + x) := by
          have h1 := ((gflow.v_slice_smooth (hshift_pos s hs).le).differentiable (by simp)
            (θ₀ + x)).hasDerivAt.comp x (by simpa using (hasDerivAt_id x).const_add θ₀)
          simpa [u, Function.comp_def] using h1.deriv
        rw [hd]; exact hbd.2.2)
      (fun x _ ↦ ⟨div_le_div_of_nonneg_left gflow.hα_pos.le (a.φ_pos _) (hφ_bounds _).2,
        div_le_div_of_nonneg_left gflow.hα_pos.le hφ_min_pos (hφ_bounds _).1, ?_⟩)
      (fun s hs ↦ by
        refine ⟨?_, ?_⟩
        · change |gflow.lam (t₀ + s)| ≤ Λ
          rw [abs_of_pos (gflow.lam_pos (hshift_pos s hs).le)]
          exact (hL_lam (t₀ + s) (hshift_pos s hs).le).2.2
        · have hd_η : HasDerivAt η (deriv gflow.lam (t₀ + s)) s := by
            have h1 := ((gflow.contDiffOn_lam_Ioi.contDiffAt
              (Ioi_mem_nhds (hshift_pos s hs))).differentiableAt (by simp)).hasDerivAt.comp s
                (by simpa using (hasDerivAt_id s).const_add t₀)
            simpa [η, Function.comp_def] using h1
          rw [hd_η.deriv]; exact hlam'_bd (t₀ + s) (hshift_pos s hs))
      (fun x _ s hs ↦ ?_)
      0 ⟨by norm_num, by norm_num⟩ 0 ⟨by norm_num, le_rfl⟩
    · have ht₀_pos : 0 < t₀ := by linarith
      have h1 : DifferentiableAt ℝ (gflow.v θ₀) t₀ :=
        ((hv_open.contDiffAt (hopen.mem_nhds
          (Set.mk_mem_prod (mem_univ θ₀) (ht₀_pos : t₀ ∈ Ioi 0)))).comp t₀
          (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
      have h1' : HasDerivAt (gflow.v θ₀) (deriv (gflow.v θ₀) t₀) (t₀ + 0) := by
        simpa [add_zero] using h1.hasDerivAt
      have h2 : HasDerivAt (fun s : ℝ ↦ t₀ + s) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add t₀
      have hc := h1'.comp (0 : ℝ) h2
      have heq : deriv (fun s ↦ gflow.v θ₀ (t₀ + s)) 0 = deriv (gflow.v θ₀) t₀ := by
        simpa [Function.comp_def] using hc.deriv
      rw [← heq]
      simpa [u] using hres
    · have hd_b : HasDerivAt b (-(α * deriv a.φ (θ₀ + x)) / (a.φ (θ₀ + x)) ^ 2) x := by
        have h1 : HasDerivAt (fun y ↦ a.φ (θ₀ + y)) (deriv a.φ (θ₀ + x) * 1) x :=
          ((a.φ_smooth.differentiable (by simp) (θ₀ + x)).hasDerivAt).comp x
            (by simpa using (hasDerivAt_id x).const_add θ₀)
        convert (h1.inv (a.φ_pos (θ₀ + x)).ne').const_mul α using 1
        · funext y; dsimp [b]; rw [div_eq_mul_inv]
        · ring
      rw [hd_b.deriv, abs_div, abs_neg, abs_mul, abs_of_pos gflow.hα_pos,
        abs_of_pos (sq_pos_of_pos (show 0 < a.φ (θ₀ + x) from a.φ_pos (θ₀ + x)))]
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (hMdφ _) gflow.hα_pos.le)
        (sq_pos_of_pos hφ_min_pos) (pow_le_pow_left₀ hφ_min_pos.le (hφ_bounds _).1 2)
    · have hs_pos : 0 < t₀ + s := hshift_pos s (Ioc_subset_Icc_self hs)
      have hdt : deriv (u x) s = deriv (gflow.v (θ₀ + x)) (t₀ + s) := by
        have hv_at :=
          hv_open.contDiffAt (hopen.mem_nhds (Set.mk_mem_prod (mem_univ (θ₀ + x)) hs_pos))
        have h1 := ((hv_at.comp (t₀ + s) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
          (by simp)).hasDerivAt.comp s (by simpa using (hasDerivAt_id s).const_add t₀)
        simpa [u, Function.comp_def] using h1.deriv
      have hdx2 : deriv (deriv (fun y ↦ u y s)) x =
          deriv (deriv (fun θ' ↦ gflow.v θ' (t₀ + s))) (θ₀ + x) := by
        have hvs := gflow.v_slice_smooth hs_pos.le
        have h1 : deriv (fun y ↦ u y s) =
            fun y ↦ deriv (fun θ' ↦ gflow.v θ' (t₀ + s)) (θ₀ + y) := by
          funext y
          have hd := ((hvs.differentiable (by simp) (θ₀ + y)).hasDerivAt).comp y
            (by simpa using (hasDerivAt_id y).const_add θ₀)
          simpa [u, Function.comp_def] using hd.deriv
        rw [h1]
        have hvs1 : ContDiff ℝ ∞ (deriv (fun θ' ↦ gflow.v θ' (t₀ + s))) := by
          simpa only [Function.iterate_one] using hvs.iterate_deriv 1
        have hd2 := ((hvs1.differentiable (by simp) (θ₀ + x)).hasDerivAt).comp x
          (by simpa using (hasDerivAt_id x).const_add θ₀)
        simpa [Function.comp_def] using hd2.deriv
      rw [hdt, hdx2, gflow.v_evol (θ₀ + x) (t₀ + s) hs_pos, ← gflow.lam_def]
      dsimp only [b, u, η]
      rw [gflow.p_def]
  have hud_dom : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ Ici (0 : ℝ)) :=
    uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)
  have hclm_c : ContinuousOn (fun p : ℝ × ℝ ↦
      fderivWithin ℝ (uncurry gflow.v) (univ ×ˢ Ici 0) p (0, 1)) (Icc 0 (period m) ×ˢ Icc 0 2) := by
    have hfd := (gflow.v_smooth.fderivWithin hud_dom (m := ∞) (n := ∞) le_rfl).clm_apply
      (contDiffOn_const (c := ((0 : ℝ), (1 : ℝ))))
    exact hfd.continuousOn.mono (prod_mono (subset_univ _) Icc_subset_Ici_self)
  obtain ⟨⟨θ_c, t_c⟩, _, hmax_c⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ((nonempty_Icc (a := (0 : ℝ)) (b := period m).mpr hP_pos.le).prod
      (nonempty_Icc (a := (0 : ℝ)) (b := 2).mpr (by norm_num))) hclm_c.norm
  set M_t0 : ℝ := ‖fderivWithin ℝ (uncurry gflow.v) (univ ×ˢ Ici 0) (θ_c, t_c) (0, 1)‖
  set M_vt : ℝ := max M_t M_t0
  have hvt_all : ∀ θ : ℝ, ∀ t ∈ Ici 0, |deriv (gflow.v θ) t| ≤ M_vt := by
    intro θ t ht
    by_cases hdiff : DifferentiableAt ℝ (gflow.v θ) t
    · rcases le_or_gt 2 t with ht2 | ht2
      · exact (hvt_far θ t ht2).trans (le_max_left _ _)
      · obtain ⟨n_per, hy⟩ := (existsUnique_add_zsmul_mem_Ico hP_pos θ 0).exists
        rw [zero_add] at hy
        set y : ℝ := θ + n_per • period m
        have heq_on : Set.EqOn (gflow.v θ) (gflow.v y) (Ici 0) := fun s hs ↦
          ((gflow.v_periodic s hs).zsmul n_per θ).symm
        have hd_θ : HasDerivWithinAt (gflow.v θ) (deriv (gflow.v θ) t) (Ici 0) t :=
          hdiff.hasDerivAt.hasDerivWithinAt
        have hd_y1 : HasDerivWithinAt (gflow.v y) (deriv (gflow.v θ) t) (Ici 0) t :=
          hd_θ.congr heq_on.symm (heq_on ht).symm
        have hline0 : HasDerivAt (fun s : ℝ ↦ (y, s)) (0, 1) t :=
          (hasDerivAt_const t y).prodMk (hasDerivAt_id t)
        have hline : HasDerivWithinAt (fun s : ℝ ↦ (y, s)) (0, 1) (Ici 0) t :=
          hline0.hasDerivWithinAt
        have hd_y2 : HasDerivWithinAt (gflow.v y)
            (fderivWithin ℝ (uncurry gflow.v) (univ ×ˢ Ici 0) (y, t) (0, 1)) (Ici 0) t := by
          have hfd := ((gflow.v_smooth (y, t) ⟨mem_univ y, ht⟩).differentiableWithinAt
            (by simp)).hasFDerivWithinAt
          have hc := HasFDerivWithinAt.comp_hasDerivWithinAt_of_eq t hfd hline
            (fun s hs ↦ ⟨mem_univ y, hs⟩) rfl
          convert hc
          rfl
        have hderiv_eq : deriv (gflow.v θ) t =
            fderivWithin ℝ (uncurry gflow.v) (univ ×ˢ Ici 0) (y, t) (0, 1) := by
          rw [← hd_y1.derivWithin (uniqueDiffOn_Ici 0 t ht),
            hd_y2.derivWithin (uniqueDiffOn_Ici 0 t ht)]
        rw [hderiv_eq, ← Real.norm_eq_abs]
        exact (hmax_c (Set.mk_mem_prod (Ico_subset_Icc_self hy) ⟨ht, ht2.le⟩)).trans
          (le_max_right _ _)
    · rw [deriv_zero_of_not_differentiableAt hdiff, abs_zero]; positivity
  set c_par : ℝ := a_min * c_v ^ (1 + 1 / α)
  have hcpar_pos : 0 < c_par := mul_pos ha_min_pos (Real.rpow_pos_of_pos hcv_pos _)
  set M_v2_pos : ℝ := M_vt / c_par + C_v + Λ
  have hv0_s := gflow.v_slice_smooth (show (0 : ℝ) ∈ Ici 0 from le_rfl)
  have hv0_2c : Continuous (fun θ ↦ |deriv (deriv (fun θ' ↦ gflow.v θ' 0)) θ|) := by
    have h2 : ContDiff ℝ ∞ (deriv (deriv (fun θ' ↦ gflow.v θ' 0))) := by
      simpa using (hv0_s.iterate_deriv 1).iterate_deriv 1
    exact h2.continuous.abs
  obtain ⟨θ₂, _, hmax_v20⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hP_pos.le) hv0_2c.continuousOn
  set M_v2 : ℝ := max M_v2_pos |deriv (deriv (fun θ' ↦ gflow.v θ' 0)) θ₂|
  refine ⟨M_vt, M_v2, by positivity, by positivity, fun θ t ht ↦ ⟨hvt_all θ t ht, ?_⟩⟩
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hper2 : Periodic (fun x ↦ |deriv (deriv (fun θ' ↦ gflow.v θ' 0)) x|) (period m) := by
      intro x
      have h := periodic_iteratedDeriv_global (gflow.v_periodic 0 le_rfl) 2 x
      simp only [iteratedDeriv_succ, iteratedDeriv_zero] at h
      dsimp only; rw [h]
    obtain ⟨y, hy, hy_eq⟩ := hper2.exists_mem_Ico hP_pos θ 0
    rw [zero_add] at hy; rw [hy_eq]
    exact (hmax_v20 (Ico_subset_Icc_self hy)).trans (le_max_right _ _)
  · set coeff : ℝ := (α / a.φ θ) * (gflow.v θ t) ^ (1 + 1 / α)
    have hcoeff_ge : c_par ≤ coeff := by
      have ha_ge : a_min ≤ α / a.φ θ :=
        div_le_div_of_nonneg_left gflow.hα_pos.le (a.φ_pos θ) (hφ_bounds θ).2
      have hvp_ge : c_v ^ (1 + 1 / α) ≤ (gflow.v θ t) ^ (1 + 1 / α) :=
        Real.rpow_le_rpow hcv_pos.le (hv_bd θ t ht).1 (by linarith [gflow.two_le_p, gflow.p_def])
      exact mul_le_mul ha_ge hvp_ge (Real.rpow_nonneg hcv_pos.le _)
        (div_nonneg gflow.hα_pos.le (a.φ_pos θ).le)
    have hcoeff_pos : 0 < coeff := lt_of_lt_of_le hcpar_pos hcoeff_ge
    have hevol := gflow.v_evol θ t ht_pos
    rw [← gflow.lam_def t] at hevol
    have hvxx_eq : deriv (deriv (fun θ' ↦ gflow.v θ' t)) θ =
        deriv (gflow.v θ) t / coeff - gflow.v θ t + gflow.lam t := by
      have h1 : deriv (gflow.v θ) t / coeff =
          deriv (deriv (fun θ' ↦ gflow.v θ' t)) θ + gflow.v θ t - gflow.lam t := by
        rw [hevol]
        change (coeff * (deriv (deriv (fun θ' ↦ gflow.v θ' t)) θ + gflow.v θ t - gflow.lam t)) /
          coeff = _
        rw [mul_div_cancel_left₀ _ hcoeff_pos.ne']
      linarith
    have h1 : |deriv (gflow.v θ) t / coeff| ≤ M_vt / c_par := by
      rw [abs_div, abs_of_pos hcoeff_pos]
      exact div_le_div₀ (by positivity) (hvt_all θ t ht) hcpar_pos hcoeff_ge
    have h2 : |gflow.v θ t| ≤ C_v := by
      rw [abs_of_pos (gflow.v_pos θ t ht)]; exact (hv_bd θ t ht).2.1
    have h3 : |gflow.lam t| ≤ Λ := by
      rw [abs_of_pos (gflow.lam_pos ht)]; exact (hL_lam t ht).2.2
    have htri : |deriv (deriv (fun θ' ↦ gflow.v θ' t)) θ| ≤ M_v2_pos := by
      rw [hvxx_eq]
      calc |deriv (gflow.v θ) t / coeff - gflow.v θ t + gflow.lam t|
          ≤ |deriv (gflow.v θ) t / coeff - gflow.v θ t| + |gflow.lam t| := abs_add_le _ _
        _ ≤ |deriv (gflow.v θ) t / coeff| + |gflow.v θ t| + |gflow.lam t| := by
            linarith [abs_sub (deriv (gflow.v θ) t / coeff) (gflow.v θ t)]
        _ ≤ M_vt / c_par + C_v + Λ := by linarith
    exact htri.trans (le_max_left _ _)

/-- Uniform global bound on `|𝒟'(t)|` for `t > 0`. -/
lemma exists_deriv_dissipation_bound (hLs_lim : 0 < gflow.anisotropicLengthLimit) :
    ∃ C_D : ℝ, 0 ≤ C_D ∧ ∀ t ∈ Ioi 0, |deriv gflow.dissipation t| ≤ C_D := by
  obtain ⟨M_vt, _, hMvt_nn, _, hvt_bd⟩ := gflow.exists_vt_and_vxx_bounds hLs_lim
  obtain ⟨M_lam', hMlam'_nn, hlam'_bd⟩ := gflow.exists_deriv_lam_bound hLs_lim
  obtain ⟨φ_min, φ_max, hφ_min_pos, hφ_bounds⟩ := a.exists_φ_bounds gflow.hm
  have hφ_max_pos : 0 < φ_max :=
    lt_of_lt_of_le (lt_of_lt_of_le hφ_min_pos (hφ_bounds 0).1) (hφ_bounds 0).2
  have hP_pos : 0 < period m := period_pos gflow.hm
  have hv_open : ContDiffOn ℝ ∞ (uncurry gflow.v) (univ ×ˢ Ioi 0) :=
    gflow.v_smooth.mono (prod_mono Subset.rfl Ioi_subset_Ici_self)
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) := isOpen_univ.prod isOpen_Ioi
  set C_D : ℝ := period m * (φ_max * M_vt) + M_lam' * a.totalAnisotropicCurvature
  have hK_nn : 0 ≤ a.totalAnisotropicCurvature := (a.totalAnisotropicCurvature_pos gflow.hm).le
  refine ⟨C_D, by positivity, fun t ht ↦ ?_⟩
  set r : ℝ := t / 2
  have hr : 0 < r := half_pos ht
  have ht0 : 0 < t := ht
  have hK_sub : Icc (t - r) (t + r) ⊆ Ioi 0 := fun s hs ↦ by
    change 0 < s; dsimp [r] at hs; linarith [hs.1, ht0]
  let dF : ℝ → ℝ → ℝ := fun s θ ↦ a.φ θ * deriv (gflow.v θ) s
  have hdF_c : ContinuousOn (uncurry dF) (Icc (t - r) (t + r) ×ˢ Icc 0 (period m)) := by
    have hvt_c : ContinuousOn (uncurry fun s θ ↦ deriv (gflow.v θ) s)
        (Icc (t - r) (t + r) ×ˢ Icc 0 (period m)) := by
      have hclm : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ fderiv ℝ (uncurry gflow.v) p (0, 1))
          (univ ×ˢ Ioi 0) :=
        ((hv_open.fderivWithin hopen.uniqueDiffOn (n := ∞) le_rfl).clm_apply
          contDiffOn_const).congr fun p hp ↦ by rw [fderivWithin_of_isOpen hopen hp]
      have hswap : ContinuousOn (fun p : ℝ × ℝ ↦ (p.2, p.1))
          (Icc (t - r) (t + r) ×ˢ Icc 0 (period m)) :=
        ((continuous_snd (X := ℝ) (Y := ℝ)).prodMk
          (continuous_fst (X := ℝ) (Y := ℝ))).continuousOn
      refine (hclm.continuousOn.comp hswap fun p hp ↦ ⟨mem_univ p.2, hK_sub hp.1⟩).congr
        fun p hp ↦ ?_
      have hv_at := hv_open.contDiffAt
        (hopen.mem_nhds (Set.mk_mem_prod (mem_univ p.2) (hK_sub hp.1)))
      have hline : HasDerivAt (fun s : ℝ ↦ (p.2, s)) (0, 1) p.1 :=
        (hasDerivAt_const p.1 p.2).prodMk (hasDerivAt_id p.1)
      have hd := (hv_at.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt p.1 hline
      simpa [Function.comp_def, uncurry] using hd.deriv
    exact ((a.φ_smooth.continuous.comp continuous_snd).continuousOn).mul hvt_c
  have hF_meas : ∀ᶠ s in 𝓝 t,
      AEStronglyMeasurable (fun θ ↦ a.φ θ * gflow.v θ s) (volume.restrict (Ι 0 (period m))) := by
    filter_upwards [Icc_mem_nhds (a := t - r) (b := t + r) (by linarith) (by linarith)] with
      s hs
    rw [uIoc_of_le hP_pos.le]
    exact ((a.φ_smooth.continuous.mul
      (gflow.v_slice_smooth (hK_sub hs).le).continuous).continuousOn.mono
      Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hslice_c : ContinuousOn (fun θ ↦ dF t θ) (Icc 0 (period m)) :=
    hdF_c.comp ((continuous_const (y := t)).prodMk continuous_id).continuousOn
      fun θ hθ ↦ Set.mk_mem_prod ⟨by linarith, by linarith⟩ hθ
  have hslice_meas :
      AEStronglyMeasurable (fun θ ↦ dF t θ) (volume.restrict (Ι 0 (period m))) := by
    rw [uIoc_of_le hP_pos.le]
    exact (hslice_c.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hd_int := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Icc_mem_nhds (a := t - r) (b := t + r) (by linarith) (by linarith)) hF_meas
    ((a.φ_smooth.continuous.mul (gflow.v_slice_smooth ht.le).continuous).intervalIntegrable _ _)
    hslice_meas
    (Filter.Eventually.of_forall fun θ _ s hs ↦ by
      rw [Real.norm_eq_abs]
      change |a.φ θ * deriv (gflow.v θ) s| ≤ φ_max * M_vt
      rw [abs_mul, abs_of_pos (show 0 < a.φ θ from a.φ_pos θ)]
      exact mul_le_mul (hφ_bounds θ).2 (hvt_bd θ s (hK_sub hs).le).1
        (abs_nonneg _) hφ_max_pos.le)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun θ _ s hs ↦ by
      have hv_at := hv_open.contDiffAt
        (hopen.mem_nhds (Set.mk_mem_prod (mem_univ θ) (hK_sub hs)))
      have hvd : HasDerivAt (gflow.v θ) (deriv (gflow.v θ) s) s :=
        ((hv_at.comp s (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
          (by simp)).hasDerivAt
      exact hvd.const_mul (a.φ θ))).2
  have hd_lam : HasDerivAt (fun s ↦ gflow.lam s * a.totalAnisotropicCurvature)
      (deriv gflow.lam t * a.totalAnisotropicCurvature) t :=
    (((gflow.contDiffOn_lam_Ioi.contDiffAt (Ioi_mem_nhds ht)).differentiableAt
      (by simp)).hasDerivAt).mul_const _
  have hd_sub := hd_int.sub hd_lam
  have hev_eq : gflow.dissipation =ᶠ[𝓝 t]
      fun s ↦ (∫ θ in (0 : ℝ)..period m, a.φ θ * gflow.v θ s) -
        gflow.lam s * a.totalAnisotropicCurvature := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact gflow.dissipation_eq_integral_sub hs.le
  rw [(hd_sub.congr_of_eventuallyEq hev_eq).deriv]
  have hint_bd : |∫ θ in (0 : ℝ)..period m, dF t θ| ≤ period m * (φ_max * M_vt) := by
    calc |∫ θ in (0 : ℝ)..period m, dF t θ|
        ≤ ∫ θ in (0 : ℝ)..period m, |dF t θ| := by
          rw [← Real.norm_eq_abs]
          exact intervalIntegral.norm_integral_le_integral_norm hP_pos.le
      _ ≤ ∫ _ in (0 : ℝ)..period m, (φ_max * M_vt) := by
          refine intervalIntegral.integral_mono_on hP_pos.le
            ((hslice_c.abs).intervalIntegrable_of_Icc hP_pos.le)
            (continuous_const.intervalIntegrable _ _) fun θ _ ↦ ?_
          dsimp only [dF]; rw [abs_mul, abs_of_pos (show 0 < a.φ θ from a.φ_pos θ)]
          exact mul_le_mul (hφ_bounds θ).2 (hvt_bd θ t ht.le).1 (abs_nonneg _) hφ_max_pos.le
      _ = period m * (φ_max * M_vt) := by rw [intervalIntegral.integral_const]; simp [smul_eq_mul]
  calc |(∫ θ in (0 : ℝ)..period m, dF t θ) - deriv gflow.lam t * a.totalAnisotropicCurvature|
      ≤ |∫ θ in (0 : ℝ)..period m, dF t θ| + |deriv gflow.lam t * a.totalAnisotropicCurvature| :=
        abs_sub _ _
    _ = |∫ θ in (0 : ℝ)..period m, dF t θ| + |deriv gflow.lam t| * a.totalAnisotropicCurvature := by
        rw [abs_mul, abs_of_nonneg hK_nn]
    _ ≤ C_D := by
        linarith [mul_le_mul_of_nonneg_right (hlam'_bd t ht) hK_nn]

/-! ### 3. All-order spatial derivative bounds for `v` and time derivative bounds for `λ` -/

/-- Joint `C^∞` smoothness of `∂_θ^k v(θ, t)` on `ℝ × [0, ∞)`. -/
lemma iteratedDeriv_space_contDiffOn_Ici (k : ℕ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun θ' ↦ gflow.v θ' p.2) p.1)
      (univ ×ˢ Ici 0) := by
  have hud : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ Ici (0 : ℝ)) :=
    uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)
  induction k with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact gflow.v_smooth.congr fun _ _ ↦ rfl
  | succ k ih =>
    have hclm : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦
        fderivWithin ℝ (fun q : ℝ × ℝ ↦ iteratedDeriv k (fun θ' ↦ gflow.v θ' q.2) q.1)
          (univ ×ˢ Ici 0) p (1, 0)) (univ ×ˢ Ici 0) :=
      (ih.fderivWithin hud (n := ∞) le_rfl).clm_apply contDiffOn_const
    refine hclm.congr fun p hp ↦ ?_
    have hfd : HasFDerivWithinAt
        (fun q : ℝ × ℝ ↦ iteratedDeriv k (fun θ' ↦ gflow.v θ' q.2) q.1)
        (fderivWithin ℝ (fun q : ℝ × ℝ ↦ iteratedDeriv k (fun θ' ↦ gflow.v θ' q.2) q.1)
          (univ ×ˢ Ici 0) p) (univ ×ˢ Ici 0) p :=
      ((ih p hp).differentiableWithinAt (by simp)).hasFDerivWithinAt
    have hline : HasDerivAt (fun x : ℝ ↦ (x, p.2)) (1, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    have hc := HasFDerivWithinAt.comp_hasDerivAt_of_eq p.1 hfd hline
      (Filter.Eventually.of_forall fun x' ↦ Set.mk_mem_prod (mem_univ x') hp.2) rfl
    have hcomp_eq : (fun x : ℝ ↦ iteratedDeriv k (fun θ' ↦ gflow.v θ' p.2) x) =
        (fun q : ℝ × ℝ ↦ iteratedDeriv k (fun θ' ↦ gflow.v θ' q.2) q.1) ∘
          (fun x : ℝ ↦ (x, p.2)) := rfl
    rw [iteratedDeriv_succ]
    change deriv (fun x : ℝ ↦ iteratedDeriv k (fun θ' ↦ gflow.v θ' p.2) x) p.1 = _
    rw [hcomp_eq]
    convert hc.deriv

/-- Joint `C^∞` smoothness of `∂_θ^k v(θ, t)` on `ℝ × (0, ∞)`. -/
lemma iteratedDeriv_space_contDiffOn (k : ℕ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun θ' ↦ gflow.v θ' p.2) p.1)
      (univ ×ˢ Ioi 0) :=
  (gflow.iteratedDeriv_space_contDiffOn_Ici k).mono (prod_mono Subset.rfl Ioi_subset_Ici_self)

/-- Commutation `∂_θ^k ∂_t v(θ, t) = ∂_t ∂_θ^k v(θ, t)` for `t > 0`. -/
lemma iteratedDeriv_space_deriv_time (k : ℕ) (θ : ℝ) {t : ℝ} (ht : t ∈ Ioi 0) :
    iteratedDeriv k (fun y ↦ deriv (gflow.v y) t) θ =
      deriv (fun s ↦ iteratedDeriv k (fun y ↦ gflow.v y s) θ) t := by
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) := isOpen_univ.prod isOpen_Ioi
  have hv_open : ContDiffOn ℝ ∞ (uncurry gflow.v) (univ ×ˢ Ioi 0) :=
    gflow.v_smooth.mono (prod_mono Subset.rfl Ioi_subset_Ici_self)
  exact (deriv_time_iteratedDeriv_space_eq k fun y ↦
    hv_open.contDiffAt (hopen.mem_nhds (Set.mk_mem_prod (mem_univ y) ht))).symm

/-- Uniform global bound on `|∂_θ^k (α / φ(θ))|`. -/
lemma exists_iteratedDeriv_inv_φ_bound (hm : 0 < m) (k : ℕ) :
    ∃ M_φk : ℝ, 0 ≤ M_φk ∧ ∀ θ : ℝ, |iteratedDeriv k (fun y ↦ α / a.φ y) θ| ≤ M_φk := by
  have hP_pos : 0 < period m := period_pos hm
  have hsm : ContDiff ℝ ∞ (fun y ↦ α / a.φ y) :=
    contDiff_const.div a.φ_smooth fun y ↦ (a.φ_pos y).ne'
  have hper : Periodic (fun y ↦ α / a.φ y) (period m) := fun y ↦ by
    dsimp only; rw [a.φ_periodic y]
  have hk_sm : ContDiff ℝ ∞ (iteratedDeriv k (fun y ↦ α / a.φ y)) := by
    simp_rw [iteratedDeriv_eq_iterate]; exact hsm.iterate_deriv k
  have hk_c : Continuous (fun θ ↦ |iteratedDeriv k (fun y ↦ α / a.φ y) θ|) :=
    hk_sm.continuous.abs
  obtain ⟨θ₀, _, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hP_pos.le) hk_c.continuousOn
  refine ⟨|iteratedDeriv k (fun y ↦ α / a.φ y) θ₀|, abs_nonneg _, fun θ ↦ ?_⟩
  obtain ⟨y, hy, hy_eq⟩ := (periodic_iteratedDeriv_global hper k).exists_mem_Ico hP_pos θ 0
  rw [zero_add] at hy; rw [hy_eq]
  exact hmax (Ico_subset_Icc_self hy)

/-- Parabolic Hölder stability of `∂_θ^k (v^q)` on `parCyl r` from bounds on `v` and its
spatial derivatives up to order `k`. -/
lemma holderBoundOn_v_rpow_of_bounds {r β c_v C_v B : ℝ}
    (hcv : 0 < c_v) (hB : 0 ≤ B)
    (q : ℝ) (k : ℕ) :
    ∃ M_qr : ℝ, 0 ≤ M_qr ∧
      ∀ θ₀ t₀ : ℝ, r ^ 2 < t₀ →
        (∀ j ≤ k, TauCeti.PDE.HolderBoundOn β (TauCeti.PDE.parCyl r) B
          (fun x : EuclideanSpace ℝ (Fin 1) ↦ fun s : ℝ ↦
            iteratedDeriv j (fun y ↦ gflow.v y (t₀ + s)) (θ₀ + x 0))) →
        (∀ x : EuclideanSpace ℝ (Fin 1), ∀ s : ℝ, (x, s) ∈ TauCeti.PDE.parCyl r →
          c_v ≤ gflow.v (θ₀ + x 0) (t₀ + s) ∧ gflow.v (θ₀ + x 0) (t₀ + s) ≤ C_v) →
        TauCeti.PDE.HolderBoundOn β (TauCeti.PDE.parCyl r) M_qr
          (fun x : EuclideanSpace ℝ (Fin 1) ↦ fun s : ℝ ↦
            iteratedDeriv k (fun y ↦ (gflow.v y (t₀ + s)) ^ q) (θ₀ + x 0)) := by
  suffices hmain : ∀ m_ord : ℕ, ∀ q' : ℝ,
      ∃ M_qr : ℝ, 0 ≤ M_qr ∧
        ∀ θ₀ t₀ : ℝ, r ^ 2 < t₀ →
          (∀ j ≤ m_ord, TauCeti.PDE.HolderBoundOn β (TauCeti.PDE.parCyl r) B
            (fun x : EuclideanSpace ℝ (Fin 1) ↦ fun s : ℝ ↦
              iteratedDeriv j (fun y ↦ gflow.v y (t₀ + s)) (θ₀ + x 0))) →
          (∀ x : EuclideanSpace ℝ (Fin 1), ∀ s : ℝ, (x, s) ∈ TauCeti.PDE.parCyl r →
            c_v ≤ gflow.v (θ₀ + x 0) (t₀ + s) ∧ gflow.v (θ₀ + x 0) (t₀ + s) ≤ C_v) →
          TauCeti.PDE.HolderBoundOn β (TauCeti.PDE.parCyl r) M_qr
            (fun x : EuclideanSpace ℝ (Fin 1) ↦ fun s : ℝ ↦
              iteratedDeriv m_ord (fun y ↦ (gflow.v y (t₀ + s)) ^ q') (θ₀ + x 0)) from
    hmain k q
  intro m_ord
  induction m_ord using Nat.strong_induction_on with
  | ind m_ord ih =>
    intro q'
    cases m_ord with
    | zero =>
      set M0 : ℝ := max (c_v ^ q') (C_v ^ q')
      set L0 : ℝ := |q'| * max (c_v ^ (q' - 1)) (C_v ^ (q' - 1))
      have hM0_nn : 0 ≤ M0 := (Real.rpow_pos_of_pos hcv q').le.trans (le_max_left _ _)
      have hL0_nn : 0 ≤ L0 :=
        mul_nonneg (abs_nonneg q') ((Real.rpow_pos_of_pos hcv (q' - 1)).le.trans (le_max_left _ _))
      set M : ℝ := max M0 (L0 * B)
      refine ⟨M, hM0_nn.trans (le_max_left _ _), fun θ₀ t₀ _ hv_h hv_rng ↦ ?_⟩
      have hrpow_bd : ∀ z : ℝ, c_v ≤ z → z ≤ C_v → |z ^ q'| ≤ M0 := fun z hz1 hz2 ↦ by
        rw [abs_of_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le hcv hz1) _)]
        rcases le_or_gt 0 q' with hq | hq
        · exact (Real.rpow_le_rpow (lt_of_lt_of_le hcv hz1).le hz2 hq).trans (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_nonpos hcv hz1 hq.le).trans (le_max_left _ _)
      have hrpow_lip : ∀ z₁ z₂ : ℝ, c_v ≤ z₁ → z₁ ≤ C_v → c_v ≤ z₂ → z₂ ≤ C_v →
          |z₁ ^ q' - z₂ ^ q'| ≤ L0 * |z₁ - z₂| := by
        suffices hlt : ∀ z₁ z₂ : ℝ, c_v ≤ z₁ → z₁ < z₂ → z₂ ≤ C_v →
            |z₂ ^ q' - z₁ ^ q'| ≤ L0 * |z₂ - z₁| by
          intro z₁ z₂ h1a h1b h2a h2b
          rcases lt_trichotomy z₁ z₂ with h | rfl | h
          · rw [abs_sub_comm (z₁ ^ q'), abs_sub_comm z₁]; exact hlt z₁ z₂ h1a h h2b
          · simp
          · exact hlt z₂ z₁ h2a h h1b
        intro z₁ z₂ hz1 h12 hz2
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun z : ℝ ↦ z ^ q')
          (fun z : ℝ ↦ q' * z ^ (q' - 1)) h12
          (continuousOn_id.rpow_const fun z hz ↦
            Or.inl (lt_of_lt_of_le hcv (hz1.trans hz.1)).ne')
          fun z hz ↦ by
            simpa using Real.hasDerivAt_rpow_const (p := q')
              (Or.inl (lt_of_lt_of_le hcv (hz1.trans hz.1.le)).ne')
        have heq : z₂ ^ q' - z₁ ^ q' = q' * ξ ^ (q' - 1) * (z₂ - z₁) := by
          have hmul : (z₂ ^ q' - z₁ ^ q') / (z₂ - z₁) * (z₂ - z₁) =
              q' * ξ ^ (q' - 1) * (z₂ - z₁) := by rw [hslope]
          rwa [div_mul_cancel₀ _ (sub_pos.mpr h12).ne'] at hmul
        have hξ_bd : |q' * ξ ^ (q' - 1)| ≤ L0 := by
          rw [abs_mul, abs_of_pos
            (Real.rpow_pos_of_pos (lt_of_lt_of_le hcv (hz1.trans hξ.1.le)) _)]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg q')
          rcases le_or_gt 0 (q' - 1) with hq1 | hq1
          · exact (Real.rpow_le_rpow (lt_of_lt_of_le hcv (hz1.trans hξ.1.le)).le
              (hξ.2.le.trans hz2) hq1).trans (le_max_right _ _)
          · exact (Real.rpow_le_rpow_of_nonpos hcv (hz1.trans hξ.1.le) hq1.le).trans
              (le_max_left _ _)
        rw [heq, abs_mul]
        exact mul_le_mul_of_nonneg_right hξ_bd (abs_nonneg _)
      have hv0 := hv_h 0 (le_refl 0)
      refine ⟨hM0_nn.trans (le_max_left _ _), fun z hz ↦ ?_, fun z₁ h1 z₂ h2 ↦ ?_⟩
      · simp only [iteratedDeriv_zero]
        have hz_rng := hv_rng z.1 z.2 hz
        exact (hrpow_bd _ hz_rng.1 hz_rng.2).trans (le_max_left _ _)
      · simp only [iteratedDeriv_zero]
        have h1_rng := hv_rng z₁.1 z₁.2 h1
        have h2_rng := hv_rng z₂.1 z₂.2 h2
        have h_lip := hrpow_lip _ _ h1_rng.1 h1_rng.2 h2_rng.1 h2_rng.2
        have h_dist := hv0.2.2 z₁ h1 z₂ h2
        simp only [iteratedDeriv_zero] at h_dist
        calc |gflow.v (θ₀ + z₁.1 0) (t₀ + z₁.2) ^ q' -
                gflow.v (θ₀ + z₂.1 0) (t₀ + z₂.2) ^ q'|
            ≤ L0 * |gflow.v (θ₀ + z₁.1 0) (t₀ + z₁.2) -
                gflow.v (θ₀ + z₂.1 0) (t₀ + z₂.2)| := h_lip
          _ ≤ L0 * (B * TauCeti.PDE.parabolicDist z₁ z₂ ^ β) :=
              mul_le_mul_of_nonneg_left h_dist hL0_nn
          _ = (L0 * B) * TauCeti.PDE.parabolicDist z₁ z₂ ^ β := by ring
          _ ≤ M * TauCeti.PDE.parabolicDist z₁ z₂ ^ β :=
              mul_le_mul_of_nonneg_right (le_max_right _ _)
                (Real.rpow_nonneg (TauCeti.PDE.parabolicDist_nonneg _ _) _)
    | succ n =>
      choose M_arr hM_nn hM_bd using fun i : Fin (n + 1) ↦ ih i.1 i.2 (q' - 1)
      let C_term : Fin (n + 1) → ℝ := fun i ↦ 2 * (2 * (n.choose i.1 : ℝ) * M_arr i) * B
      let M : ℝ := 2 * |q'| * ∑ i : Fin (n + 1), C_term i
      have hC_nn : ∀ i : Fin (n + 1), 0 ≤ C_term i := fun i ↦ by
        dsimp only [C_term]
        have hmi := hM_nn i
        positivity
      have hM_nn_tot : 0 ≤ M := by
        dsimp only [M]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hC_nn i)
      refine ⟨M, hM_nn_tot, fun θ₀ t₀ ht₀ hv_h hv_rng ↦ ?_⟩
      have hsum_h : TauCeti.PDE.HolderBoundOn β (TauCeti.PDE.parCyl r)
          (∑ i : Fin (n + 1), C_term i)
          (fun x : EuclideanSpace ℝ (Fin 1) ↦ fun s : ℝ ↦
            ∑ i : Fin (n + 1), (n.choose i.1 : ℝ) *
              iteratedDeriv i.1 (fun y ↦ (gflow.v y (t₀ + s)) ^ (q' - 1)) (θ₀ + x 0) *
              iteratedDeriv (n - i.1 + 1) (fun y ↦ gflow.v y (t₀ + s)) (θ₀ + x 0)) := by
        refine TauCeti.PDE.HolderBoundOn.finset_sum Finset.univ C_term _ fun i _ ↦ ?_
        have hc_h : TauCeti.PDE.HolderBoundOn β (TauCeti.PDE.parCyl (n := 1) r)
            (n.choose i.1 : ℝ) (fun _ _ ↦ (n.choose i.1 : ℝ)) := by
          simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n.choose i.1))] using
            TauCeti.PDE.HolderBoundOn.const β (TauCeti.PDE.parCyl (n := 1) r)
              (n.choose i.1 : ℝ)
        have hp_h := hM_bd i θ₀ t₀ ht₀ (fun j hj ↦ hv_h j (by omega)) hv_rng
        have hd_h := hv_h (n - i.1 + 1) (by omega)
        exact (hc_h.mul hp_h).mul hd_h
      have hq_h : TauCeti.PDE.HolderBoundOn β (TauCeti.PDE.parCyl r) M
          (fun x : EuclideanSpace ℝ (Fin 1) ↦ fun s : ℝ ↦
            q' * ∑ i : Fin (n + 1), (n.choose i.1 : ℝ) *
              iteratedDeriv i.1 (fun y ↦ (gflow.v y (t₀ + s)) ^ (q' - 1)) (θ₀ + x 0) *
              iteratedDeriv (n - i.1 + 1) (fun y ↦ gflow.v y (t₀ + s)) (θ₀ + x 0)) :=
        (TauCeti.PDE.HolderBoundOn.const β (TauCeti.PDE.parCyl r) q').mul hsum_h
      refine hq_h.congr fun z hz ↦ ?_
      have hs_pos : 0 < t₀ + z.2 := by
        have hz2 : -(r ^ 2) ≤ z.2 := hz.2.1
        linarith
      have hs_nn : t₀ + z.2 ∈ Ici 0 := hs_pos.le
      have hvs := gflow.v_slice_smooth hs_nn
      let f₁ : ℝ → ℝ := fun y ↦ (gflow.v y (t₀ + z.2)) ^ (q' - 1)
      let f₂ : ℝ → ℝ := deriv (fun y ↦ gflow.v y (t₀ + z.2))
      have hf₁_at : ContDiffAt ℝ (↑n) f₁ (θ₀ + z.1 0) :=
        (contDiffAt_rpow_of_ne hvs.contDiffAt (gflow.v_pos _ _ hs_nn).ne').of_le (by simp)
      have hf₂_sm : ContDiff ℝ ∞ f₂ := by
        simpa only [f₂, Function.iterate_one] using hvs.iterate_deriv 1
      have hf₂_at : ContDiffAt ℝ (↑n) f₂ (θ₀ + z.1 0) := hf₂_sm.contDiffAt.of_le (by simp)
      have hderiv_eq : deriv (fun y ↦ (gflow.v y (t₀ + z.2)) ^ q') =
          fun y ↦ q' * (f₁ y * f₂ y) := by
        funext y
        have hvd := (hvs.differentiable (by simp) y).hasDerivAt
        have hrp := hvd.rpow_const (p := q') (Or.inl (gflow.v_pos y (t₀ + z.2) hs_nn).ne')
        rw [hrp.deriv]
        dsimp only [f₁, f₂]
        ring
      have hcalc : iteratedDeriv (n + 1) (fun y ↦ (gflow.v y (t₀ + z.2)) ^ q') (θ₀ + z.1 0) =
          q' * ∑ i : Fin (n + 1), (n.choose i.1 : ℝ) *
            iteratedDeriv i.1 f₁ (θ₀ + z.1 0) *
            iteratedDeriv (n - i.1 + 1) (fun y ↦ gflow.v y (t₀ + z.2)) (θ₀ + z.1 0) := by
        rw [iteratedDeriv_succ', hderiv_eq,
          iteratedDeriv_const_mul q' (hf₁_at.mul hf₂_at),
          iteratedDeriv_fun_mul hf₁_at hf₂_at, ← Fin.sum_univ_eq_sum_range]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hid : iteratedDeriv (n - (i : ℕ)) f₂ (θ₀ + z.1 0) =
            iteratedDeriv (n - (i : ℕ) + 1) (fun y ↦ gflow.v y (t₀ + z.2)) (θ₀ + z.1 0) :=
          (congr_fun (iteratedDeriv_succ' (n := n - (i : ℕ))
            (f := fun y ↦ gflow.v y (t₀ + z.2))) (θ₀ + z.1 0)).symm
        rw [hid]
      exact hcalc.symm

end GlobalAnisotropicGageFlow

end Papers.arxiv_2610_35064

end
