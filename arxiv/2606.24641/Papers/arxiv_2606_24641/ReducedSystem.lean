module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Di Gregorio, Guido Carnevale,
   Giuseppe Notarstefano, "Suboptimal and Reduced-Order MPC via Timescale Separation",
   arXiv:2606.24641, https://arxiv.org/abs/2606.24641. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24641.SamplingTime

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reduced-System Flow Existence and Discrete-Time Lyapunov Decrease for SMART-MPC

This module formalizes the reduced-order closed-loop subsystem analysis of `arXiv:2606.24641`
under standard Lean axioms: a uniform positive-radius sublevel margin in any Hilbert space
without compactness, Picard-Lindelöf existence of continuous-time reduced trajectories remaining
inside the feasible sublevel set, and the discrete-time Lyapunov decrease estimate for the
sampled reduced dynamics.

## Main declarations

- `Papers.arxiv_2606_24641.sublevelSet_ball_subset`
- `Papers.arxiv_2606_24641.exists_reducedFlow_of_mem_sublevelSet`
- `Papers.arxiv_2606_24641.lemma_rs`

## Source correspondence

- `1st_sbm_arxiv_subopt_mpc.tex` Section 4.3 and Appendix D:
  - Equation `(30)`: reduced closed-loop discrete-time system
  - Lemma 3: `exists_reducedFlow_of_mem_sublevelSet`, `lemma_rs`
-/

public section

open Filter Metric Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2606_24641

/-! ### 1. Sublevel-Set Margin Without Compactness -/

section SublevelMargin

private theorem W_xStar_eq_zero {E F U Z : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup U] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {P : PlantDynamics E F U} {M : MPCOptimizerSystem E U Z}
    {hFast : FastSubsystemAssumption P} {hMPC : MPCOptimizerAssumption P M}
    (hRed : ReducedStabilityAssumption P M hFast hMPC) :
    hRed.W hRed.xStar = 0 := by
  have hle : hRed.W hRed.xStar ≤ hRed.c₂ * ‖hRed.xStar - hRed.xStar‖ ^ 2 :=
    (hRed.W_bounds hRed.xStar_mem).2
  rw [sub_self, norm_zero] at hle
  have hle0 : hRed.W hRed.xStar ≤ 0 := by linarith
  exact le_antisymm hle0 (hRed.W_nonneg hRed.xStar)

private theorem norm_sub_xStar_le_sqrt_of_mem_sublevelSet {E F U Z : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [NormedAddCommGroup U] [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] {P : PlantDynamics E F U} {M : MPCOptimizerSystem E U Z}
    {hFast : FastSubsystemAssumption P} {hMPC : MPCOptimizerAssumption P M}
    (hRed : ReducedStabilityAssumption P M hFast hMPC) {γ : ℝ} {x : E}
    (hx_sub : x ∈ sublevelSet Set.univ hRed.W γ) (hx_feas : x ∈ feasSet M) :
    ‖x - hRed.xStar‖ ≤ Real.sqrt (γ / hRed.c₁) := by
  have hc₁ : 0 < hRed.c₁ := hRed.c₁_pos
  have hlow : hRed.c₁ * ‖x - hRed.xStar‖ ^ 2 ≤ γ :=
    (hRed.W_bounds hx_feas).1.trans (mem_sublevelSet_iff.mp hx_sub).2
  have hsq : ‖x - hRed.xStar‖ ^ 2 ≤ γ / hRed.c₁ := by
    rw [le_div_iff₀ hc₁]
    linarith
  calc ‖x - hRed.xStar‖
    _ = Real.sqrt (‖x - hRed.xStar‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (γ / hRed.c₁) := Real.sqrt_le_sqrt hsq

/-- Uniform positive-radius closed-ball margin between nested sublevel sets `Ω_W(γ)` and `Ω_W(γ')`
for `0 ≤ γ < γ'` with `Ω_W(γ') ⊆ feasSet M`, valid in arbitrary real inner product spaces. -/
theorem sublevelSet_ball_subset {E F U Z : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup U] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {P : PlantDynamics E F U} {M : MPCOptimizerSystem E U Z}
    {hFast : FastSubsystemAssumption P} {hMPC : MPCOptimizerAssumption P M}
    (hRed : ReducedStabilityAssumption P M hFast hMPC)
    {γ γ' : ℝ} (hγ_nn : 0 ≤ γ) (hγ_lt : γ < γ')
    (hsub : sublevelSet Set.univ hRed.W γ' ⊆ feasSet M) :
    ∃ ρ > (0 : ℝ), ∀ ⦃x : E⦄, x ∈ sublevelSet Set.univ hRed.W γ →
      ∀ ⦃y : E⦄, y ∈ Metric.closedBall x ρ → y ∈ sublevelSet Set.univ hRed.W γ' := by
  have hc₁ : 0 < hRed.c₁ := hRed.c₁_pos
  have hc₄ : 0 < hRed.c₄ := hRed.c₄_pos
  have hγ'_pos : 0 < γ' := lt_of_le_of_lt hγ_nn hγ_lt
  let R : ℝ := Real.sqrt (γ / hRed.c₁)
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hdenom_pos : 0 < hRed.c₄ * (R + 1) := mul_pos hc₄ (by linarith)
  let ρ : ℝ := min 1 ((γ' - γ) / (hRed.c₄ * (R + 1)))
  have hρ_pos : 0 < ρ := lt_min zero_lt_one (div_pos (by linarith [hγ'_pos]) hdenom_pos)
  have hρ_le_one : ρ ≤ 1 := min_le_left _ _
  have hρ_le_div : ρ ≤ (γ' - γ) / (hRed.c₄ * (R + 1)) := min_le_right _ _
  have hW0 : hRed.W hRed.xStar = 0 := W_xStar_eq_zero hRed
  refine ⟨ρ, hρ_pos, fun x hx y hy ↦ ?_⟩
  have hx_feas : x ∈ feasSet M := hsub (sublevelSet_mono Set.univ hRed.W hγ_lt.le hx)
  have hx_norm : ‖x - hRed.xStar‖ ≤ R :=
    norm_sub_xStar_le_sqrt_of_mem_sublevelSet hRed hx hx_feas
  have hyx : ‖y - x‖ ≤ ρ := mem_closedBall_iff_norm.mp hy
  have hy_norm : ‖y - hRed.xStar‖ ≤ ρ + R := by
    calc ‖y - hRed.xStar‖
      _ = ‖(y - x) + (x - hRed.xStar)‖ := by abel_nf
      _ ≤ ‖y - x‖ + ‖x - hRed.xStar‖ := norm_add_le _ _
      _ ≤ ρ + R := add_le_add hyx hx_norm
  have hdiff_abs := (abs_sub_le_of_fderiv_lipschitz_min hc₄.le hRed.W_nonneg hW0
    hRed.W_hasDeriv hRed.W_grad_lip y x).2
  have hdiff : hRed.W y - hRed.W x ≤ (hRed.c₄ / 2) * ‖y - x‖ *
      (‖y - hRed.xStar‖ + ‖x - hRed.xStar‖) := (abs_le.mp hdiff_abs).2
  have hsum_le : ‖y - hRed.xStar‖ + ‖x - hRed.xStar‖ ≤ 2 * (R + 1) := by linarith
  have hprod_le : (hRed.c₄ / 2) * ‖y - x‖ * (‖y - hRed.xStar‖ + ‖x - hRed.xStar‖) ≤
      γ' - γ := by
    have hmul_ρ : hRed.c₄ * ρ * (R + 1) ≤ γ' - γ := by
      have h := (le_div_iff₀ hdenom_pos).mp hρ_le_div
      linarith
    calc (hRed.c₄ / 2) * ‖y - x‖ * (‖y - hRed.xStar‖ + ‖x - hRed.xStar‖)
      _ ≤ (hRed.c₄ / 2) * ρ * (‖y - hRed.xStar‖ + ‖x - hRed.xStar‖) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hyx (by positivity)) (by positivity)
      _ ≤ (hRed.c₄ / 2) * ρ * (2 * (R + 1)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = hRed.c₄ * ρ * (R + 1) := by ring
      _ ≤ γ' - γ := hmul_ρ
  have hWx : hRed.W x ≤ γ := (mem_sublevelSet_iff.mp hx).2
  refine mem_sublevelSet_iff.mpr ⟨Set.mem_univ y, ?_⟩
  linarith

end SublevelMargin

/-! ### 2. Picard-Lindelöf Existence of Reduced Trajectories -/

section ReducedExistence

/-- Local Picard-Lindelöf existence of a continuous-time reduced trajectory `xR` on `[0, δ]`
starting at any `x ∈ Ω_W(γ)` and remaining in an intermediate feasible sublevel set
`Ω_W(γ') ⊆ feasSet M` for every sampling period `0 < δ < δ_exist`. -/
theorem exists_reducedFlow_of_mem_sublevelSet {E F U Z : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup U] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {P : PlantDynamics E F U} {M : MPCOptimizerSystem E U Z}
    (hLip : PlantSlowness P) (hFast : FastSubsystemAssumption P)
    (hMPC : MPCOptimizerAssumption P M) (hRed : ReducedStabilityAssumption P M hFast hMPC)
    {γ : ℝ} (hγ_pos : 0 < γ) (hγ_lt : ENNReal.ofReal γ < gammaMax hRed.W (feasSet M)) :
    ∃ δ_exist > (0 : ℝ), ∃ γ' : ℝ, γ < γ' ∧ sublevelSet Set.univ hRed.W γ' ⊆ feasSet M ∧
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ_exist → ∀ ⦃x : E⦄, x ∈ sublevelSet Set.univ hRed.W γ →
        ∃ xR : ℝ → E, IsReducedFlow P hFast.xiEq x (M.proj (hMPC.zStar x)) δ xR ∧
          ∀ s ∈ Set.Icc (0 : ℝ) δ, xR s ∈ sublevelSet Set.univ hRed.W γ' := by
  obtain ⟨γ', hγ_lt', hsub⟩ := exists_gt_sublevelSet_subset_of_lt_gammaMax hγ_lt
  obtain ⟨ρ, hρ_pos, hball⟩ := sublevelSet_ball_subset hRed hγ_pos.le hγ_lt' hsub
  let L_red : ℝ := hLip.L_fc * Real.sqrt (1 + hFast.L_xi ^ 2)
  have hL_red_pos : 0 < L_red := mul_pos hLip.L_fc_pos (Real.sqrt_pos.mpr (by positivity))
  let R : ℝ := Real.sqrt (γ / hRed.c₁)
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  let K_u : ℝ := hMPC.L_proj * hMPC.L_zStar
  have hKu_pos : 0 < K_u := mul_pos hMPC.L_proj_pos hMPC.L_zStar_pos
  let M_bd : ℝ := L_red * (ρ + (1 + K_u) * R)
  have hM_bd_pos : 0 < M_bd := by
    dsimp [M_bd]
    exact mul_pos hL_red_pos (by nlinarith)
  let δ_exist : ℝ := ρ / (M_bd + 1)
  have hδ_exist_pos : 0 < δ_exist := div_pos hρ_pos (by linarith)
  refine ⟨δ_exist, hδ_exist_pos, γ', hγ_lt', hsub, fun δ hδ_pos hδ_lt x hx ↦ ?_⟩
  have hx_feas : x ∈ feasSet M := hsub (sublevelSet_mono Set.univ hRed.W hγ_lt'.le hx)
  have hx_norm : ‖x - hRed.xStar‖ ≤ R :=
    norm_sub_xStar_le_sqrt_of_mem_sublevelSet hRed hx hx_feas
  have hxStar_dom : hRed.xStar ∈ P.domX := hMPC.stateSet_subset hRed.xStar_mem.1
  have hu : M.proj (hMPC.zStar x) ∈ P.domU := hMPC.proj_mem (hMPC.zStar_mem hx_feas)
  have huStar : M.proj (hMPC.zStar hRed.xStar) ∈ P.domU :=
    hMPC.proj_mem (hMPC.zStar_mem hRed.xStar_mem)
  have hu_diff : ‖M.proj (hMPC.zStar x) - M.proj (hMPC.zStar hRed.xStar)‖ ≤ K_u * R := by
    calc ‖M.proj (hMPC.zStar x) - M.proj (hMPC.zStar hRed.xStar)‖
      _ ≤ hMPC.L_proj * ‖hMPC.zStar x - hMPC.zStar hRed.xStar‖ :=
          hMPC.proj_lipschitz (hMPC.zStar_mem hx_feas) (hMPC.zStar_mem hRed.xStar_mem)
      _ ≤ hMPC.L_proj * (hMPC.L_zStar * ‖x - hRed.xStar‖) :=
          mul_le_mul_of_nonneg_left (hMPC.zStar_lipschitz hx_feas hRed.xStar_mem)
            hMPC.L_proj_pos.le
      _ = K_u * ‖x - hRed.xStar‖ := by ring
      _ ≤ K_u * R := mul_le_mul_of_nonneg_left hx_norm hKu_pos.le
  have hball_dom : Metric.closedBall x ρ ⊆ P.domX := fun y hy ↦
    hMPC.stateSet_subset (mem_feasSet_iff.mp (hsub (hball hx hy))).1
  let a_nn : ℝ≥0 := ⟨ρ, hρ_pos.le⟩
  let L_nn : ℝ≥0 := ⟨M_bd, hM_bd_pos.le⟩
  let K_nn : ℝ≥0 := ⟨L_red, hL_red_pos.le⟩
  let t₀ : Set.Icc (0 : ℝ) δ := ⟨0, ⟨le_rfl, hδ_pos.le⟩⟩
  have hb : ∀ y ∈ Metric.closedBall x a_nn,
      ‖reducedField P hFast.xiEq y (M.proj (hMPC.zStar x))‖ ≤ L_nn := by
    intro y hy
    have hy_dom : y ∈ P.domX := hball_dom hy
    have hyx : ‖y - x‖ ≤ ρ := mem_closedBall_iff_norm.mp hy
    have hy_star : ‖y - hRed.xStar‖ ≤ ρ + R := by
      calc ‖y - hRed.xStar‖
        _ = ‖(y - x) + (x - hRed.xStar)‖ := by abel_nf
        _ ≤ ‖y - x‖ + ‖x - hRed.xStar‖ := norm_add_le _ _
        _ ≤ ρ + R := add_le_add hyx hx_norm
    have hlip := reducedField_lipschitz hLip hFast hy_dom hxStar_dom hu huStar
    rw [hRed.xStar_eq, sub_zero] at hlip
    have htri := norm_toLp_two_le_add (y - hRed.xStar)
      (M.proj (hMPC.zStar x) - M.proj (hMPC.zStar hRed.xStar))
    change ‖reducedField P hFast.xiEq y (M.proj (hMPC.zStar x))‖ ≤ M_bd
    calc ‖reducedField P hFast.xiEq y (M.proj (hMPC.zStar x))‖
      _ ≤ L_red * (‖y - hRed.xStar‖ +
            ‖M.proj (hMPC.zStar x) - M.proj (hMPC.zStar hRed.xStar)‖) :=
          hlip.trans (mul_le_mul_of_nonneg_left htri hL_red_pos.le)
      _ ≤ L_red * ((ρ + R) + K_u * R) :=
          mul_le_mul_of_nonneg_left (add_le_add hy_star hu_diff) hL_red_pos.le
      _ = M_bd := by dsimp [M_bd]; ring
  have hl : LipschitzOnWith K_nn
      (fun y ↦ reducedField P hFast.xiEq y (M.proj (hMPC.zStar x)))
      (Metric.closedBall x a_nn) :=
    (reducedField_lipschitzOnWith hLip hFast hu).mono hball_dom
  have hm : (L_nn : ℝ) * max (δ - (t₀ : ℝ)) ((t₀ : ℝ) - 0) ≤ (a_nn : ℝ) - (0 : ℝ≥0) := by
    change M_bd * max (δ - 0) (0 - 0) ≤ ρ - 0
    rw [sub_zero, sub_self, sub_zero, max_eq_left hδ_pos.le]
    have hδ_mul : δ * (M_bd + 1) < ρ := (lt_div_iff₀ (by linarith)).mp hδ_lt
    nlinarith
  have hf : IsPicardLindelof
      (fun _ y ↦ reducedField P hFast.xiEq y (M.proj (hMPC.zStar x)))
      t₀ x a_nn 0 L_nn K_nn :=
    IsPicardLindelof.of_time_independent hb hl hm
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hf (Metric.mem_closedBall_self le_rfl)
  refine ⟨α.compProj, ?_, ?_⟩
  · refine isReducedFlow_iff.mpr ⟨?_, α.continuous_compProj.continuousOn, ?_, ?_⟩
    · change α.compProj (t₀ : ℝ) = x
      rw [ODE.FunSpace.compProj_val, ← hα, ODE.FunSpace.next_apply₀]
    · intro s hs
      exact hball_dom (α.compProj_mem_closedBall hf.mul_max_le)
    · intro s hs
      have hderiv_Icc : HasDerivWithinAt α.compProj
          (reducedField P hFast.xiEq (α.compProj s) (M.proj (hMPC.zStar x)))
          (Set.Icc 0 δ) s := by
        refine (ODE.hasDerivWithinAt_picard_Icc t₀.2 hf.continuousOn_uncurry
          α.continuous_compProj.continuousOn
          (fun _ _ ↦ α.compProj_mem_closedBall hf.mul_max_le) x ⟨hs.1, hs.2.le⟩).congr_of_mem ?_
          ⟨hs.1, hs.2.le⟩
        intro t' ht'
        nth_rw 1 [← hα]
        rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]
      have hnhds : Set.Icc 0 δ ∈ 𝓝[≥] s := by
        have hIic : Set.Iic δ ∈ 𝓝[≥] s := mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hs.2)
        have hsub_s : Set.Ici s ∩ Set.Iic δ ⊆ Set.Icc 0 δ :=
          fun r hr ↦ ⟨hs.1.trans (Set.mem_Ici.mp hr.1), Set.mem_Iic.mp hr.2⟩
        exact Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin hIic) hsub_s
      exact hderiv_Icc.mono_of_mem_nhdsWithin hnhds
  · intro s _
    exact hball hx (α.compProj_mem_closedBall hf.mul_max_le)

end ReducedExistence

/-! ### 3. Discrete-Time Lyapunov Decrease of the Reduced System (Lemma 3) -/

section ReducedLyapunovDecrease

/-- For every `γ ∈ (0, γ_max)` and `c̃₃ ∈ (0, c₃)`, there exists a sampling-time threshold
`δ̄₃ > 0` such that for all `δ ∈ (0, δ̄₃)` and `x ∈ Ω_W(γ)`, the continuous-time reduced flow `xR`
exists on `[0, δ]` and every reduced flow satisfies the discrete-time Lyapunov decrease
`W(f_R(x, Π(z⋆(x)), δ)) - W(x) ≤ -δ c̃₃ ‖x - x⋆‖²`. -/
theorem lemma_rs {E F U Z : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup U] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {P : PlantDynamics E F U} {M : MPCOptimizerSystem E U Z}
    (hLip : PlantSlowness P) (hFast : FastSubsystemAssumption P)
    (hMPC : MPCOptimizerAssumption P M) (hRed : ReducedStabilityAssumption P M hFast hMPC)
    {γ c₃_tilde : ℝ} (hγ_pos : 0 < γ) (hγ_lt : ENNReal.ofReal γ < gammaMax hRed.W (feasSet M))
    (hc₃_pos : 0 < c₃_tilde) (hc₃_lt : c₃_tilde < hRed.c₃) :
    ∃ δ_bar₃ > (0 : ℝ), ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ_bar₃ →
      ∀ ⦃x : E⦄, x ∈ sublevelSet Set.univ hRed.W γ →
        (∃ xR : ℝ → E, IsReducedFlow P hFast.xiEq x (M.proj (hMPC.zStar x)) δ xR) ∧
        ∀ ⦃xR : ℝ → E⦄, IsReducedFlow P hFast.xiEq x (M.proj (hMPC.zStar x)) δ xR →
          hRed.W (sampledReduced P hFast.xiEq x (M.proj (hMPC.zStar x)) δ xR) - hRed.W x ≤
            -δ * c₃_tilde * ‖x - hRed.xStar‖ ^ 2 := by
  obtain ⟨δ_exist, hδ_exist_pos, γ', _, hsub, hexist⟩ :=
    exists_reducedFlow_of_mem_sublevelSet hLip hFast hMPC hRed hγ_pos hγ_lt
  let L_red : ℝ := hLip.L_fc * Real.sqrt (1 + hFast.L_xi ^ 2)
  have hL_red_pos : 0 < L_red := mul_pos hLip.L_fc_pos (Real.sqrt_pos.mpr (by positivity))
  let c_B : ℝ := L_red * hMPC.L_proj * hMPC.L_zStar
  have hc_B_pos : 0 < c_B :=
    mul_pos (mul_pos hL_red_pos hMPC.L_proj_pos) hMPC.L_zStar_pos
  let L₁ : ℝ := L_red * (1 + hMPC.L_proj * hMPC.L_zStar) * Real.exp (L_red * 1)
  have hL₁_pos : 0 < L₁ := by
    have hp : 0 < hMPC.L_proj := hMPC.L_proj_pos
    have hz : 0 < hMPC.L_zStar := hMPC.L_zStar_pos
    dsimp [L₁]
    positivity
  have hc₃_pos' : 0 < hRed.c₃ := hRed.c₃_pos
  have hc₄_pos : 0 < hRed.c₄ := hRed.c₄_pos
  let D_coef : ℝ := 2 * hRed.c₃ * L₁ + hRed.c₄ * c_B * (1 + L₁) * L₁ + 1
  have hD_pos : 0 < D_coef := by dsimp [D_coef]; positivity
  let δ_bar₃ : ℝ :=
    min δ_exist (min 1 (min (1 / (2 * L₁)) ((hRed.c₃ - c₃_tilde) / D_coef)))
  have hδ_bar₃_pos : 0 < δ_bar₃ := by
    refine lt_min hδ_exist_pos (lt_min zero_lt_one (lt_min (by positivity) ?_))
    exact div_pos (sub_pos.mpr hc₃_lt) hD_pos
  have hW0 : hRed.W hRed.xStar = 0 := W_xStar_eq_zero hRed
  have hW_grad0 : hRed.W_grad hRed.xStar = 0 :=
    (abs_sub_le_of_fderiv_lipschitz_min hc₄_pos.le hRed.W_nonneg hW0 hRed.W_hasDeriv
      hRed.W_grad_lip hRed.xStar hRed.xStar).1
  have hW_cont : Continuous hRed.W :=
    continuous_iff_continuousAt.mpr fun y ↦ (hRed.W_hasDeriv y).continuousAt
  refine ⟨δ_bar₃, hδ_bar₃_pos, fun δ hδ_pos hδ_lt x hx ↦ ?_⟩
  have hδ_lt_exist : δ < δ_exist := lt_of_lt_of_le hδ_lt (min_le_left _ _)
  have hδ_le_one : δ ≤ 1 :=
    (lt_of_lt_of_le hδ_lt ((min_le_right _ _).trans (min_le_left _ _))).le
  have hδ_le_half : δ ≤ 1 / (2 * L₁) :=
    (lt_of_lt_of_le hδ_lt
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))).le
  have hδ_lt_rate : δ < (hRed.c₃ - c₃_tilde) / D_coef :=
    lt_of_lt_of_le hδ_lt
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨xR₀, hxR₀, hxR₀_mem⟩ := hexist hδ_pos hδ_lt_exist hx
  refine ⟨⟨xR₀, hxR₀⟩, fun xR hxR ↦ ?_⟩
  have hx_feas : x ∈ feasSet M := hsub (hxR₀_mem 0 ⟨le_rfl, hδ_pos.le⟩ |> fun h0 ↦ by
    rwa [(isReducedFlow_iff.mp hxR₀).1] at h0)
  have hu : M.proj (hMPC.zStar x) ∈ P.domU := hMPC.proj_mem (hMPC.zStar_mem hx_feas)
  have heq_flow : Set.EqOn xR xR₀ (Set.Icc 0 δ) :=
    reducedFlow_unique hLip hFast hu hxR hxR₀
  have hxR_feas : ∀ s ∈ Set.Icc (0 : ℝ) δ, xR s ∈ feasSet M := fun s hs ↦ by
    rw [heq_flow hs]
    exact hsub (hxR₀_mem s hs)
  have hxR_props := isReducedFlow_iff.mp hxR
  let φ : ℝ → ℝ := fun s ↦ hRed.W (xR s) + s * (c₃_tilde * ‖x - hRed.xStar‖ ^ 2)
  let φ' : ℝ → ℝ := fun s ↦
    ⟪hRed.W_grad (xR s), reducedField P hFast.xiEq (xR s) (M.proj (hMPC.zStar x))⟫_ℝ +
      c₃_tilde * ‖x - hRed.xStar‖ ^ 2
  have hφ_cont : ContinuousOn φ (Set.Icc 0 δ) :=
    (hW_cont.comp_continuousOn hxR_props.2.1).add
      ((continuousOn_id' (Set.Icc 0 δ)).mul continuousOn_const)
  have hφ_deriv : ∀ s ∈ Set.Ico (0 : ℝ) δ, HasDerivWithinAt φ (φ' s) (Set.Ici s) s := by
    intro s hs
    have hdW : HasDerivWithinAt (fun t ↦ hRed.W (xR t))
        ⟪hRed.W_grad (xR s), reducedField P hFast.xiEq (xR s) (M.proj (hMPC.zStar x))⟫_ℝ
        (Set.Ici s) s := by
      have hc := (hRed.W_hasDeriv (xR s)).comp_hasDerivWithinAt s (hxR_props.2.2.2 s hs)
      simpa only [Function.comp_def, innerSL_apply_apply] using hc
    have hdLin : HasDerivWithinAt (fun t : ℝ ↦ t * (c₃_tilde * ‖x - hRed.xStar‖ ^ 2))
        (c₃_tilde * ‖x - hRed.xStar‖ ^ 2) (Set.Ici s) s := by
      have h1 : HasDerivWithinAt (fun t : ℝ ↦ t • (c₃_tilde * ‖x - hRed.xStar‖ ^ 2))
          ((1 : ℝ) • (c₃_tilde * ‖x - hRed.xStar‖ ^ 2)) (Set.Ici s) s :=
        (hasDerivWithinAt_id s (Set.Ici s)).smul_const (c₃_tilde * ‖x - hRed.xStar‖ ^ 2)
      simpa only [smul_eq_mul, one_mul] using h1
    exact hdW.add hdLin
  have hφ'_nonpos : ∀ s ∈ Set.Ico (0 : ℝ) δ, φ' s ≤ 0 := by
    intro s hs
    have hs_icc : s ∈ Set.Icc (0 : ℝ) δ := ⟨hs.1, hs.2.le⟩
    have hxs_feas : xR s ∈ feasSet M := hxR_feas s hs_icc
    have hxs_dom : xR s ∈ P.domX := hMPC.stateSet_subset hxs_feas.1
    have hus : M.proj (hMPC.zStar (xR s)) ∈ P.domU :=
      hMPC.proj_mem (hMPC.zStar_mem hxs_feas)
    have hdev : ‖xR s - x‖ ≤ δ * L₁ * ‖x - hRed.xStar‖ := by
      have hdev0 := reducedFlow_sub_init_le hLip hFast hMPC hRed hδ_le_one hx_feas hxR hs_icc
      calc ‖xR s - x‖
        _ ≤ s * L₁ * ‖x - hRed.xStar‖ := hdev0
        _ ≤ δ * L₁ * ‖x - hRed.xStar‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hs.2.le hL₁_pos.le) (norm_nonneg _)
    have hxs_upper : ‖xR s - hRed.xStar‖ ≤ (1 + L₁) * ‖x - hRed.xStar‖ := by
      have h1 : ‖xR s - hRed.xStar‖ ≤ ‖xR s - x‖ + ‖x - hRed.xStar‖ := by
        calc ‖xR s - hRed.xStar‖
          _ = ‖(xR s - x) + (x - hRed.xStar)‖ := by abel_nf
          _ ≤ ‖xR s - x‖ + ‖x - hRed.xStar‖ := norm_add_le _ _
      have h2 : δ * L₁ * ‖x - hRed.xStar‖ ≤ L₁ * ‖x - hRed.xStar‖ := by
        have hδL₁ : δ * L₁ ≤ L₁ := by nlinarith [hδ_le_one, hL₁_pos]
        exact mul_le_mul_of_nonneg_right hδL₁ (norm_nonneg _)
      linarith
    have hxs_lower_sq : (1 - 2 * δ * L₁) * ‖x - hRed.xStar‖ ^ 2 ≤ ‖xR s - hRed.xStar‖ ^ 2 := by
      have h1_nn : 0 ≤ 1 - δ * L₁ := by
        have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * L₁)).mp hδ_le_half
        linarith
      have hlow : (1 - δ * L₁) * ‖x - hRed.xStar‖ ≤ ‖xR s - hRed.xStar‖ := by
        have htri : ‖x - hRed.xStar‖ ≤ ‖xR s - hRed.xStar‖ + ‖xR s - x‖ := by
          calc ‖x - hRed.xStar‖
            _ = ‖(xR s - hRed.xStar) - (xR s - x)‖ := by abel_nf
            _ ≤ ‖xR s - hRed.xStar‖ + ‖xR s - x‖ := norm_sub_le _ _
        linarith
      have hsq : ((1 - δ * L₁) * ‖x - hRed.xStar‖) ^ 2 ≤ ‖xR s - hRed.xStar‖ ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg h1_nn (norm_nonneg _)) hlow 2
      have hpoly : 1 - 2 * δ * L₁ ≤ (1 - δ * L₁) ^ 2 := by nlinarith [sq_nonneg (δ * L₁)]
      calc (1 - 2 * δ * L₁) * ‖x - hRed.xStar‖ ^ 2
        _ ≤ (1 - δ * L₁) ^ 2 * ‖x - hRed.xStar‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hpoly (sq_nonneg _)
        _ = ((1 - δ * L₁) * ‖x - hRed.xStar‖) ^ 2 := by ring
        _ ≤ ‖xR s - hRed.xStar‖ ^ 2 := hsq
    have hdesc : ⟪hRed.W_grad (xR s),
        reducedField P hFast.xiEq (xR s) (M.proj (hMPC.zStar (xR s)))⟫_ℝ ≤
        -hRed.c₃ * (1 - 2 * δ * L₁) * ‖x - hRed.xStar‖ ^ 2 := by
      have hd0 := hRed.W_descent hxs_feas
      nlinarith [hc₃_pos']
    have hgrad_norm : ‖hRed.W_grad (xR s)‖ ≤ hRed.c₄ * (1 + L₁) * ‖x - hRed.xStar‖ := by
      calc ‖hRed.W_grad (xR s)‖
        _ = ‖hRed.W_grad (xR s) - hRed.W_grad hRed.xStar‖ := by rw [hW_grad0, sub_zero]
        _ ≤ hRed.c₄ * ‖xR s - hRed.xStar‖ := hRed.W_grad_lip _ _
        _ ≤ hRed.c₄ * ((1 + L₁) * ‖x - hRed.xStar‖) :=
            mul_le_mul_of_nonneg_left hxs_upper hc₄_pos.le
        _ = hRed.c₄ * (1 + L₁) * ‖x - hRed.xStar‖ := by ring
    have hfield_diff : ‖reducedField P hFast.xiEq (xR s) (M.proj (hMPC.zStar x)) -
        reducedField P hFast.xiEq (xR s) (M.proj (hMPC.zStar (xR s)))‖ ≤
        c_B * δ * L₁ * ‖x - hRed.xStar‖ := by
      have hlip := reducedField_lipschitz hLip hFast hxs_dom hxs_dom hu hus
      have hnorm_u : ‖WithLp.toLp 2 (xR s - xR s,
          M.proj (hMPC.zStar x) - M.proj (hMPC.zStar (xR s)))‖ ≤
          ‖M.proj (hMPC.zStar x) - M.proj (hMPC.zStar (xR s))‖ := by
        have htri := norm_toLp_two_le_add (xR s - xR s)
          (M.proj (hMPC.zStar x) - M.proj (hMPC.zStar (xR s)))
        simp [sub_self] at htri ⊢
      have hu_lip : ‖M.proj (hMPC.zStar x) - M.proj (hMPC.zStar (xR s))‖ ≤
          hMPC.L_proj * hMPC.L_zStar * ‖xR s - x‖ := by
        calc ‖M.proj (hMPC.zStar x) - M.proj (hMPC.zStar (xR s))‖
          _ ≤ hMPC.L_proj * ‖hMPC.zStar x - hMPC.zStar (xR s)‖ :=
              hMPC.proj_lipschitz (hMPC.zStar_mem hx_feas) (hMPC.zStar_mem hxs_feas)
          _ ≤ hMPC.L_proj * (hMPC.L_zStar * ‖x - xR s‖) :=
              mul_le_mul_of_nonneg_left (hMPC.zStar_lipschitz hx_feas hxs_feas)
                hMPC.L_proj_pos.le
          _ = hMPC.L_proj * hMPC.L_zStar * ‖xR s - x‖ := by rw [norm_sub_rev]; ring
      calc ‖reducedField P hFast.xiEq (xR s) (M.proj (hMPC.zStar x)) -
              reducedField P hFast.xiEq (xR s) (M.proj (hMPC.zStar (xR s)))‖
        _ ≤ L_red * ‖M.proj (hMPC.zStar x) - M.proj (hMPC.zStar (xR s))‖ :=
            hlip.trans (mul_le_mul_of_nonneg_left hnorm_u hL_red_pos.le)
        _ ≤ L_red * (hMPC.L_proj * hMPC.L_zStar * ‖xR s - x‖) :=
            mul_le_mul_of_nonneg_left hu_lip hL_red_pos.le
        _ = c_B * ‖xR s - x‖ := by dsimp [c_B]; ring
        _ ≤ c_B * (δ * L₁ * ‖x - hRed.xStar‖) :=
            mul_le_mul_of_nonneg_left hdev hc_B_pos.le
        _ = c_B * δ * L₁ * ‖x - hRed.xStar‖ := by ring
    have herr_inner : ⟪hRed.W_grad (xR s),
        reducedField P hFast.xiEq (xR s) (M.proj (hMPC.zStar x)) -
          reducedField P hFast.xiEq (xR s) (M.proj (hMPC.zStar (xR s)))⟫_ℝ ≤
        hRed.c₄ * c_B * (1 + L₁) * L₁ * δ * ‖x - hRed.xStar‖ ^ 2 := by
      calc ⟪hRed.W_grad (xR s),
            reducedField P hFast.xiEq (xR s) (M.proj (hMPC.zStar x)) -
              reducedField P hFast.xiEq (xR s) (M.proj (hMPC.zStar (xR s)))⟫_ℝ
        _ ≤ ‖hRed.W_grad (xR s)‖ *
              ‖reducedField P hFast.xiEq (xR s) (M.proj (hMPC.zStar x)) -
                reducedField P hFast.xiEq (xR s) (M.proj (hMPC.zStar (xR s)))‖ :=
            real_inner_le_norm _ _
        _ ≤ (hRed.c₄ * (1 + L₁) * ‖x - hRed.xStar‖) * (c_B * δ * L₁ * ‖x - hRed.xStar‖) :=
            mul_le_mul hgrad_norm hfield_diff (norm_nonneg _) (by positivity)
        _ = hRed.c₄ * c_B * (1 + L₁) * L₁ * δ * ‖x - hRed.xStar‖ ^ 2 := by ring
    have hsplit : ⟪hRed.W_grad (xR s),
        reducedField P hFast.xiEq (xR s) (M.proj (hMPC.zStar x))⟫_ℝ =
        ⟪hRed.W_grad (xR s),
          reducedField P hFast.xiEq (xR s) (M.proj (hMPC.zStar (xR s)))⟫_ℝ +
        ⟪hRed.W_grad (xR s),
          reducedField P hFast.xiEq (xR s) (M.proj (hMPC.zStar x)) -
            reducedField P hFast.xiEq (xR s) (M.proj (hMPC.zStar (xR s)))⟫_ℝ := by
      rw [← inner_add_right, add_sub_cancel]
    have hrate : δ * D_coef < hRed.c₃ - c₃_tilde := (lt_div_iff₀ hD_pos).mp hδ_lt_rate
    have hcoef_nonpos :
        -hRed.c₃ * (1 - 2 * δ * L₁) + hRed.c₄ * c_B * (1 + L₁) * L₁ * δ + c₃_tilde ≤ 0 := by
      dsimp [D_coef] at hrate
      linarith
    have hsum : φ' s ≤
        (-hRed.c₃ * (1 - 2 * δ * L₁) + hRed.c₄ * c_B * (1 + L₁) * L₁ * δ + c₃_tilde) *
          ‖x - hRed.xStar‖ ^ 2 := by
      change ⟪hRed.W_grad (xR s),
          reducedField P hFast.xiEq (xR s) (M.proj (hMPC.zStar x))⟫_ℝ +
        c₃_tilde * ‖x - hRed.xStar‖ ^ 2 ≤ _
      linarith
    exact hsum.trans (mul_nonpos_of_nonpos_of_nonneg hcoef_nonpos (sq_nonneg _))
  have hfencing : φ δ ≤ φ 0 :=
    image_le_of_deriv_right_le_deriv_boundary
      (B := fun _ ↦ φ 0) (B' := fun _ ↦ 0)
      hφ_cont hφ_deriv le_rfl continuousOn_const
      (fun s _ ↦ hasDerivWithinAt_const s (Set.Ici s) (φ 0))
      (fun s hs ↦ hφ'_nonpos s hs)
      (Set.right_mem_Icc.mpr hδ_pos.le)
  have hφ_zero : φ 0 = hRed.W x := by
    change hRed.W (xR 0) + 0 * (c₃_tilde * ‖x - hRed.xStar‖ ^ 2) = hRed.W x
    rw [hxR_props.1, zero_mul, add_zero]
  have hφ_delta : φ δ = hRed.W (xR δ) + δ * (c₃_tilde * ‖x - hRed.xStar‖ ^ 2) := rfl
  rw [sampledReduced_eq_flow hLip hFast hu hδ_pos.le hxR]
  rw [hφ_delta, hφ_zero] at hfencing
  linarith

end ReducedLyapunovDecrease

end Papers.arxiv_2606_24641
