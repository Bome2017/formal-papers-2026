module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengquan Xiang, Yu Xiao, Can Zhang,
   "Quantitative rapid boundary stabilization via modal decomposition and its application to the
   Allen-Cahn equation", arXiv:2607.03031, https://arxiv.org/abs/2607.03031. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03031.Defs
public import Papers.arxiv_2607_03031.LinearHeat
public import Papers.arxiv_2607_03031.WellPosednessL2
public import Papers.arxiv_2607_03031.WellPosednessH1

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Strong $H^1_0 \times \mathbb{R}$ Well-Posedness and Blow-Up Alternative

This module establishes local and maximal strong well-posedness in
$\mathcal{H}^1 = H^1_0(0, 1) \times \mathbb{R}$, strong-to-mild bridge, uniqueness, and the
$\mathcal{H}^1$ blow-up alternative for the boundary-shifted Allen–Cahn system under standard Lean
axioms:

1. **Strong-to-mild bridge (`IsControlledStrongSolOn.isShiftedMildSolOn`)** and **uniqueness
   (`eqOn_controlledStrongSolOn_of_lip`, `eqOn_controlledStrongSolOn`)**.
2. **Local strong well-posedness (`existsUnique_local_controlledStrongSolOn`)**: Picard fixed point
   in $C([s, s + T_0]; \mathcal{H}^1)$, $C^{1/2}$ time Hölder regularity, and analytic heat
   smoothing into $C^1((s, s + T_0); \mathcal{H})$ with $w(t) \in D(A)$.
3. **Maximal continuation and blow-up alternative (`existsUnique_maximal_controlledStrongSolOn`)**:
   existence of a unique maximal strong solution on $[s, s + T_{\mathrm{H}})$ with
   $\|(w(t), a(t))\|_{\mathcal{H}^1} \to +\infty$ as $t \to (s + T_{\mathrm{H}})^-$ whenever
   $T_{\mathrm{H}} < +\infty$ (specialized to `\eqref{controlled-eqs}` via `shiftedModalFeedbackLaw`
   in `ModalODEs.existsUnique_maximal_controlledStrongSolOn_shiftedModalFeedbackLaw`).

## Source correspondence

Corresponds to `quantitative-rapid-stabilization-s.tex`, Section 2:
- Lemma 2.1: `existsUnique_maximal_controlledStrongSolOn`
  (modal specialization in `ModalODEs.lean`).

## Formalization Notes

None.
-/

open MeasureTheory Set Filter TopologicalSpace
open scoped ContDiff ENNReal NNReal InnerProductSpace Topology

public section

noncomputable section

namespace Papers.arxiv_2607_03031

/-! ### Section 1: Local `StateSpaceH1` Mild Contraction -/

private noncomputable def localLipConst (G : StateSpaceH →L[ℝ] ℝ) (r : ℝ) : ℝ :=
  (1 + ‖G‖ + 24 * r ^ 2) + (|1 - Real.pi ^ 2 / 4| + ‖G‖)

private noncomputable def localStepHorizon (G : StateSpaceH →L[ℝ] ℝ) (r : ℝ) : ℝ :=
  min 1 (1 / (4 * (localLipConst G r + 1)) ^ 2)

private lemma localLipConst_nonneg (G : StateSpaceH →L[ℝ] ℝ) (r : ℝ) :
    0 ≤ localLipConst G r := by
  dsimp only [localLipConst]; positivity

private lemma localStepHorizon_pos (G : StateSpaceH →L[ℝ] ℝ) (r : ℝ) :
    0 < localStepHorizon G r := by
  have hC := localLipConst_nonneg G r
  dsimp only [localStepHorizon]; positivity

private lemma sqrt_localStepHorizon_le (G : StateSpaceH →L[ℝ] ℝ) (r : ℝ) :
    Real.sqrt (localStepHorizon G r) ≤ 1 / (4 * (localLipConst G r + 1)) := by
  have hC := localLipConst_nonneg G r
  refine (Real.sqrt_le_sqrt (min_le_right 1 _)).trans_eq ?_
  rw [one_div, ← inv_pow, Real.sqrt_sq (by positivity), one_div]

private lemma localStepHorizon_le_sqrt (G : StateSpaceH →L[ℝ] ℝ) (r : ℝ) :
    localStepHorizon G r ≤ Real.sqrt (localStepHorizon G r) := by
  have hsq : Real.sqrt (localStepHorizon G r) ≤ 1 :=
    (Real.sqrt_le_sqrt (min_le_left _ _)).trans_eq Real.sqrt_one
  nlinarith [Real.mul_self_sqrt (localStepHorizon_pos G r).le,
    Real.sqrt_nonneg (localStepHorizon G r)]

private noncomputable def odeRhs (G : StateSpaceH →L[ℝ] ℝ) (wa : StateSpaceH1) : ℝ :=
  (1 - Real.pi ^ 2 / 4) * wa.snd + G (stateSpaceH1ToH wa)

private lemma odeRhs_sub (G : StateSpaceH →L[ℝ] ℝ) (u v : StateSpaceH1) :
    odeRhs G u - odeRhs G v = odeRhs G (u - v) := by
  dsimp only [odeRhs]; rw [map_sub, map_sub]; change _ = (1 - Real.pi ^ 2 / 4) * (u.snd - v.snd) + _
  ring

private lemma abs_odeRhs_le (G : StateSpaceH →L[ℝ] ℝ) (wa : StateSpaceH1) :
    |odeRhs G wa| ≤ (|1 - Real.pi ^ 2 / 4| + ‖G‖) * ‖wa‖ := by
  dsimp only [odeRhs]
  have h1 : |wa.snd| ≤ ‖wa‖ := by
    rw [norm_stateSpaceH1]; exact le_add_of_nonneg_left (norm_nonneg _)
  have h2 : |G (stateSpaceH1ToH wa)| ≤ ‖G‖ * ‖wa‖ :=
    (Real.norm_eq_abs _ ▸ G.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_stateSpaceH1ToH_le _) (norm_nonneg G))
  refine (abs_add_le _ _).trans ?_; rw [abs_mul]; nlinarith [abs_nonneg (1 - Real.pi ^ 2 / 4)]

private lemma continuous_toLp_stateSpaceH1 :
    Continuous (WithLp.toLp 1 : UnitIntervalH10 × ℝ → StateSpaceH1) := by
  have h : (WithLp.toLp 1 : UnitIntervalH10 × ℝ → StateSpaceH1) =
      (WithLp.prodContinuousLinearEquiv 1 ℝ UnitIntervalH10 ℝ).symm := funext fun ⟨_, _⟩ ↦ rfl
  rw [h]; exact (WithLp.prodContinuousLinearEquiv 1 ℝ UnitIntervalH10 ℝ).symm.continuous

private lemma continuous_odeRhs (G : StateSpaceH →L[ℝ] ℝ) : Continuous (odeRhs G) :=
  (continuous_const.mul (continuous_snd.comp
    (WithLp.prodContinuousLinearEquiv 1 ℝ UnitIntervalH10 ℝ).continuous)).add
    (G.continuous.comp stateSpaceH1ToH.continuous)

private noncomputable def localPicardExt {s T₀ : ℝ} (hT₀ : 0 < T₀)
    (u : BoundedContinuousFunction (Icc s (s + T₀)) StateSpaceH1) (t : ℝ) : StateSpaceH1 :=
  u (projIcc s (s + T₀) (by linarith : s ≤ s + T₀) t)

private lemma continuous_localPicardExt {s T₀ : ℝ} (hT₀ : 0 < T₀)
    (u : BoundedContinuousFunction (Icc s (s + T₀)) StateSpaceH1) :
    Continuous (localPicardExt hT₀ u) := u.continuous.comp continuous_projIcc

private noncomputable def localPicardFun {s T₀ : ℝ} (hT₀ : 0 < T₀) (G : StateSpaceH →L[ℝ] ℝ)
    (wa₀ : StateSpaceH1) (u : BoundedContinuousFunction (Icc s (s + T₀)) StateSpaceH1) :
    BoundedContinuousFunction (Icc s (s + T₀)) StateSpaceH1 :=
  let uExt := localPicardExt hT₀ u
  let f : ℝ → UnitIntervalL2 := fun τ ↦ shiftedNonlin (fun z ↦ G z) (uExt τ)
  let g : ℝ → ℝ := fun τ ↦ odeRhs G (uExt τ)
  have hu_c : Continuous uExt := continuous_localPicardExt hT₀ u
  have hf_c : Continuous f := (continuous_shiftedNonlin G.continuous).comp hu_c
  have hg_c : Continuous g := (continuous_odeRhs G).comp hu_c
  have hw_c : Continuous (fun t : Icc s (s + T₀) ↦ mildHeatH10 s wa₀.fst f t) :=
    continuousOn_iff_continuous_domRestrict.mp
      (continuousOn_mildHeatH10 (by linarith : s ≤ s + T₀) wa₀.fst hf_c.continuousOn)
  have ha_c : Continuous (fun t : Icc s (s + T₀) ↦ wa₀.snd + ∫ τ in s..(t : ℝ), g τ) :=
    continuous_const.add
      ((intervalIntegral.continuous_primitive (fun a b ↦ hg_c.intervalIntegrable a b) s).comp
        continuous_subtype_val)
  BoundedContinuousFunction.mkOfCompact
    ⟨fun t ↦ WithLp.toLp 1 (mildHeatH10 s wa₀.fst f t, wa₀.snd + ∫ τ in s..(t : ℝ), g τ),
      continuous_toLp_stateSpaceH1.comp (hw_c.prodMk ha_c)⟩

private lemma localPicardFun_fst {s T₀ : ℝ} (hT₀ : 0 < T₀) (G : StateSpaceH →L[ℝ] ℝ)
    (wa₀ : StateSpaceH1) (u : BoundedContinuousFunction (Icc s (s + T₀)) StateSpaceH1)
    (t : Icc s (s + T₀)) : (localPicardFun hT₀ G wa₀ u t).fst = mildHeatH10 s wa₀.fst
      (fun τ ↦ shiftedNonlin (fun z ↦ G z) (localPicardExt hT₀ u τ)) t := rfl

private lemma localPicardFun_snd {s T₀ : ℝ} (hT₀ : 0 < T₀) (G : StateSpaceH →L[ℝ] ℝ)
    (wa₀ : StateSpaceH1) (u : BoundedContinuousFunction (Icc s (s + T₀)) StateSpaceH1)
    (t : Icc s (s + T₀)) : (localPicardFun hT₀ G wa₀ u t).snd =
      wa₀.snd + ∫ τ in s..(t : ℝ), odeRhs G (localPicardExt hT₀ u τ) := rfl

private lemma localPicardFun_norm_le_aux {s T₀ r : ℝ} (hr : 0 < r) (hT₀ : 0 < T₀)
    (hT₀_sqrt : T₀ ≤ Real.sqrt T₀) (G : StateSpaceH →L[ℝ] ℝ)
    (hsqrt_le : Real.sqrt T₀ ≤ 1 / (4 * (localLipConst G r + 1)))
    {wa₀ : StateSpaceH1} (hwa₀ : ‖wa₀‖ ≤ r)
    {u : BoundedContinuousFunction (Icc s (s + T₀)) StateSpaceH1} (hu : ‖u‖ ≤ 2 * r) :
    ‖localPicardFun hT₀ G wa₀ u‖ ≤ 2 * r := by
  let C := localLipConst G r; have hC := localLipConst_nonneg G r
  rw [BoundedContinuousFunction.norm_le (by positivity)]; intro t
  let uExt := localPicardExt hT₀ u
  let f : ℝ → UnitIntervalL2 := fun τ ↦ shiftedNonlin (fun z ↦ G z) (uExt τ)
  let g : ℝ → ℝ := fun τ ↦ odeRhs G (uExt τ)
  have huExt_bd : ∀ τ : ℝ, ‖uExt τ‖ ≤ 2 * r :=
    fun τ ↦ (BoundedContinuousFunction.norm_le (by positivity)).mp hu _
  have hf_c : ContinuousOn f (Icc s (s + T₀)) :=
    ((continuous_shiftedNonlin G.continuous).comp (continuous_localPicardExt hT₀ u)).continuousOn
  have hg_c : Continuous g := (continuous_odeRhs G).comp (continuous_localPicardExt hT₀ u)
  set M := (1 + ‖G‖ + 2 * (2 * r) ^ 2) * (2 * r); have hM : 0 ≤ M := by positivity
  have hf_bd : ∀ τ ∈ Icc s (s + T₀), ‖f τ‖ ≤ M := fun τ _ ↦
    (norm_shiftedNonlin_le G (huExt_bd τ)).trans
      (mul_le_mul_of_nonneg_left (huExt_bd τ) (by positivity))
  have ht_mem : (t : ℝ) ∈ Icc s (s + T₀) := t.2
  have hfst_le : ‖mildHeatH10 s wa₀.fst f t‖ ≤ ‖wa₀.fst‖ + Real.sqrt T₀ * M := by
    rw [mildHeatH10_split_eq wa₀.fst hf_c ht_mem]
    refine (norm_add_le _ _).trans (add_le_add (norm_mildHeatH10_zero_forcing_le wa₀.fst ht_mem.1)
      ((norm_mildHeatH10_zero_init_le hf_c hM hf_bd ht_mem).trans
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith [ht_mem.2])) hM)))
  set C_ode := (|1 - Real.pi ^ 2 / 4| + ‖G‖) * (2 * r); have hC_ode : 0 ≤ C_ode := by positivity
  have hsnd_le : |wa₀.snd + ∫ τ in s..(t : ℝ), g τ| ≤ |wa₀.snd| + T₀ * C_ode := by
    refine (abs_add_le _ _).trans (add_le_add le_rfl
      ((intervalIntegral.abs_integral_le_integral_abs ht_mem.1).trans ?_))
    have hmono := intervalIntegral.integral_mono_on ht_mem.1
      (hg_c.abs.intervalIntegrable (μ := volume) s (t : ℝ)) intervalIntegrable_const
      fun τ _ ↦ (abs_odeRhs_le G (uExt τ)).trans
        (mul_le_mul_of_nonneg_left (huExt_bd τ) (by positivity))
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_right (by linarith [ht_mem.2]) hC_ode)
  have hexcess : Real.sqrt T₀ * M + T₀ * C_ode ≤ r := by
    have hMC : M + C_ode ≤ 2 * r * C := by
      dsimp only [M, C_ode, C, localLipConst]; nlinarith [sq_nonneg r]
    calc Real.sqrt T₀ * M + T₀ * C_ode
        ≤ Real.sqrt T₀ * (M + C_ode) := by nlinarith [mul_le_mul_of_nonneg_right hT₀_sqrt hC_ode]
      _ ≤ (1 / (4 * (C + 1))) * (2 * r * C) :=
          mul_le_mul hsqrt_le hMC (by positivity) (by positivity)
      _ ≤ r := by rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]; nlinarith
  rw [norm_stateSpaceH1, localPicardFun_fst, localPicardFun_snd]
  have hwa₀_norm : ‖wa₀.fst‖ + |wa₀.snd| = ‖wa₀‖ := (norm_stateSpaceH1 wa₀).symm
  linarith [add_le_add hfst_le hsnd_le]

private lemma localPicardFun_lipschitz_aux {s T₀ r : ℝ} (hr : 0 < r) (hT₀ : 0 < T₀)
    (hT₀_sqrt : T₀ ≤ Real.sqrt T₀) (G : StateSpaceH →L[ℝ] ℝ)
    (hsqrt_le : Real.sqrt T₀ ≤ 1 / (4 * (localLipConst G r + 1))) (wa₀ : StateSpaceH1)
    {u₁ u₂ : BoundedContinuousFunction (Icc s (s + T₀)) StateSpaceH1}
    (hu₁ : ‖u₁‖ ≤ 2 * r) (hu₂ : ‖u₂‖ ≤ 2 * r) :
    dist (localPicardFun hT₀ G wa₀ u₁) (localPicardFun hT₀ G wa₀ u₂) ≤
      (1 / 2 : ℝ) * dist u₁ u₂ := by
  let C := localLipConst G r; have hC := localLipConst_nonneg G r
  set D : ℝ := dist u₁ u₂; have hD : 0 ≤ D := dist_nonneg
  rw [BoundedContinuousFunction.dist_le (by positivity)]; intro t
  let u₁Ext := localPicardExt hT₀ u₁; let u₂Ext := localPicardExt hT₀ u₂
  let f₁ : ℝ → UnitIntervalL2 := fun τ ↦ shiftedNonlin (fun z ↦ G z) (u₁Ext τ)
  let f₂ : ℝ → UnitIntervalL2 := fun τ ↦ shiftedNonlin (fun z ↦ G z) (u₂Ext τ)
  let g₁ : ℝ → ℝ := fun τ ↦ odeRhs G (u₁Ext τ); let g₂ : ℝ → ℝ := fun τ ↦ odeRhs G (u₂Ext τ)
  have hu₁_bd : ∀ τ, ‖u₁Ext τ‖ ≤ 2 * r := fun τ ↦
    (BoundedContinuousFunction.norm_le (by positivity)).mp hu₁ _
  have hu₂_bd : ∀ τ, ‖u₂Ext τ‖ ≤ 2 * r := fun τ ↦
    (BoundedContinuousFunction.norm_le (by positivity)).mp hu₂ _
  have hdiff_bd : ∀ τ, ‖u₁Ext τ - u₂Ext τ‖ ≤ D := fun τ ↦ by
    rw [← dist_eq_norm]; exact BoundedContinuousFunction.dist_coe_le_dist _
  have hf₁_c : ContinuousOn f₁ (Icc s (s + T₀)) :=
    ((continuous_shiftedNonlin G.continuous).comp (continuous_localPicardExt hT₀ u₁)).continuousOn
  have hf₂_c : ContinuousOn f₂ (Icc s (s + T₀)) :=
    ((continuous_shiftedNonlin G.continuous).comp (continuous_localPicardExt hT₀ u₂)).continuousOn
  set L_f : ℝ := 1 + ‖G‖ + 6 * (2 * r) ^ 2; have hLf_nn : 0 ≤ L_f := by positivity
  have hf_sub_bd : ∀ τ ∈ Icc s (s + T₀), ‖f₁ τ - f₂ τ‖ ≤ L_f * D := fun τ _ ↦
    (norm_shiftedNonlin_sub_le G (hu₁_bd τ) (hu₂_bd τ)).trans (mul_le_mul_of_nonneg_left
      (by rw [← map_sub]; exact (norm_stateSpaceH1ToH_le _).trans (hdiff_bd τ)) hLf_nn)
  have ht_mem : (t : ℝ) ∈ Icc s (s + T₀) := t.2
  have hfst_le : ‖mildHeatH10 s wa₀.fst f₁ t - mildHeatH10 s wa₀.fst f₂ t‖ ≤
      Real.sqrt T₀ * (L_f * D) :=
    (norm_mildHeatH10_sub_le wa₀.fst hf₁_c hf₂_c (mul_nonneg hLf_nn hD) hf_sub_bd ht_mem).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith [ht_mem.2]))
        (mul_nonneg hLf_nn hD))
  have hg₁_c : Continuous g₁ := (continuous_odeRhs G).comp (continuous_localPicardExt hT₀ u₁)
  have hg₂_c : Continuous g₂ := (continuous_odeRhs G).comp (continuous_localPicardExt hT₀ u₂)
  set L_a : ℝ := |1 - Real.pi ^ 2 / 4| + ‖G‖; have hLa_nn : 0 ≤ L_a := by positivity
  have hsnd_le : |(wa₀.snd + ∫ τ in s..(t : ℝ), g₁ τ) - (wa₀.snd + ∫ τ in s..(t : ℝ), g₂ τ)| ≤
      T₀ * (L_a * D) := by
    rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
      (hg₁_c.intervalIntegrable s (t : ℝ)) (hg₂_c.intervalIntegrable s (t : ℝ))]
    refine (intervalIntegral.abs_integral_le_integral_abs ht_mem.1).trans ?_
    have hmono := intervalIntegral.integral_mono_on ht_mem.1
      ((hg₁_c.sub hg₂_c).abs.intervalIntegrable (μ := volume) s (t : ℝ)) intervalIntegrable_const
      fun τ _ ↦ by
        rw [Pi.sub_apply]; dsimp only [g₁, g₂]; rw [odeRhs_sub]
        exact (abs_odeRhs_le G _).trans (mul_le_mul_of_nonneg_left (hdiff_bd τ) hLa_nn)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_right (by linarith [ht_mem.2]) (mul_nonneg hLa_nn hD))
  have hfst_diff : (localPicardFun hT₀ G wa₀ u₁ t - localPicardFun hT₀ G wa₀ u₂ t).fst =
      mildHeatH10 s wa₀.fst f₁ t - mildHeatH10 s wa₀.fst f₂ t := rfl
  have hsnd_diff : (localPicardFun hT₀ G wa₀ u₁ t - localPicardFun hT₀ G wa₀ u₂ t).snd =
      (wa₀.snd + ∫ τ in s..(t : ℝ), g₁ τ) - (wa₀.snd + ∫ τ in s..(t : ℝ), g₂ τ) := rfl
  rw [dist_eq_norm, norm_stateSpaceH1, hfst_diff, hsnd_diff]
  have hsum_le : Real.sqrt T₀ * (L_f * D) + T₀ * (L_a * D) ≤ (1 / 2 : ℝ) * D := by
    have hLC : L_f + L_a = C := by dsimp only [L_f, L_a, C, localLipConst]; ring
    calc Real.sqrt T₀ * (L_f * D) + T₀ * (L_a * D)
        ≤ Real.sqrt T₀ * (L_f * D) + Real.sqrt T₀ * (L_a * D) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hT₀_sqrt (mul_nonneg hLa_nn hD))
      _ = (Real.sqrt T₀ * (L_f + L_a)) * D := by ring
      _ ≤ ((1 / (4 * (C + 1))) * C) * D := by
          rw [hLC]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsqrt_le hC) hD
      _ ≤ (1 / 2 : ℝ) * D := by
          refine mul_le_mul_of_nonneg_right ?_ hD
          rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]; linarith
  exact (add_le_add hfst_le hsnd_le).trans hsum_le

private lemma exists_local_h1_mild_fixedPoint {r : ℝ} (hr : 0 < r) (G : StateSpaceH →L[ℝ] ℝ)
    (s : ℝ) {wa₀ : StateSpaceH1} (hwa₀ : ‖wa₀‖ ≤ r) :
    let T₀ := localStepHorizon G r
    ∃ wa₁ : ℝ → StateSpaceH1,
      Continuous wa₁ ∧ wa₁ s = wa₀ ∧ (∀ t ∈ Icc s (s + T₀), ‖wa₁ t‖ ≤ 2 * r) ∧
      (∀ t ∈ Icc s (s + T₀),
        (wa₁ t).fst = mildHeatH10 s wa₀.fst (fun τ ↦ shiftedNonlin (fun z ↦ G z) (wa₁ τ)) t) ∧
      (∀ t ∈ Icc s (s + T₀), (wa₁ t).snd = wa₀.snd +
        ∫ τ in s..t, ((1 - Real.pi ^ 2 / 4) * (wa₁ τ).snd + G (stateSpaceH1ToH (wa₁ τ)))) := by
  intro T₀; have hT₀ := localStepHorizon_pos G r
  have hT₀_sqrt := localStepHorizon_le_sqrt G r; have hsqrt_le := sqrt_localStepHorizon_le G r
  let BSet : Set (BoundedContinuousFunction (Icc s (s + T₀)) StateSpaceH1) := { u | ‖u‖ ≤ 2 * r }
  have : CompleteSpace BSet := (isClosed_le continuous_norm continuous_const).completeSpace_coe
  have : Nonempty BSet := ⟨⟨BoundedContinuousFunction.const _ wa₀,
    (BoundedContinuousFunction.norm_const_le wa₀).trans (by linarith)⟩⟩
  let Φ : BSet → BSet := fun u ↦ ⟨localPicardFun hT₀ G wa₀ u.1,
    localPicardFun_norm_le_aux hr hT₀ hT₀_sqrt G hsqrt_le hwa₀ u.2⟩
  have hΦ_contr : ContractingWith (1 / 2 : ℝ≥0) Φ := by
    refine ⟨by norm_num, fun u₁ u₂ ↦ ?_⟩
    rw [Subtype.edist_eq, Subtype.edist_eq, edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by
      simpa [Φ] using localPicardFun_lipschitz_aux hr hT₀ hT₀_sqrt G hsqrt_le wa₀ u₁.2 u₂.2)
  let uStar : BSet := ContractingWith.fixedPoint Φ hΦ_contr
  have hfix : Φ uStar = uStar := ContractingWith.fixedPoint_isFixedPt hΦ_contr
  let wa₁ : ℝ → StateSpaceH1 := localPicardExt hT₀ uStar.1
  have hfix_pt : ∀ t (ht : t ∈ Icc s (s + T₀)),
      wa₁ t = localPicardFun hT₀ G wa₀ uStar.1 ⟨t, ht⟩ := fun t ht ↦ by
    have heq : wa₁ t = uStar.1 ⟨t, ht⟩ := by
      dsimp only [wa₁, localPicardExt]; rw [projIcc_of_mem (by linarith : s ≤ s + T₀) ht]
    rw [heq]; exact congrArg (fun (v : BSet) ↦ v.1 ⟨t, ht⟩) hfix.symm
  have hfst : ∀ t ∈ Icc s (s + T₀), (wa₁ t).fst =
      mildHeatH10 s wa₀.fst (fun τ ↦ shiftedNonlin (fun z ↦ G z) (wa₁ τ)) t := fun t ht ↦ by
    have heq := congrArg (WithLp.fst (p := 1)) (hfix_pt t ht); rwa [localPicardFun_fst] at heq
  have hsnd : ∀ t ∈ Icc s (s + T₀), (wa₁ t).snd = wa₀.snd +
      ∫ τ in s..t, ((1 - Real.pi ^ 2 / 4) * (wa₁ τ).snd + G (stateSpaceH1ToH (wa₁ τ))) :=
    fun t ht ↦ by
      have heq := congrArg (WithLp.snd (p := 1)) (hfix_pt t ht); rwa [localPicardFun_snd] at heq
  have hinit : wa₁ s = wa₀ := by
    have hs_mem : s ∈ Icc s (s + T₀) := left_mem_Icc.mpr (by linarith)
    refine (WithLp.ofLp_injective 1) (Prod.ext ?_ ?_)
    · change (wa₁ s).fst = wa₀.fst; rw [hfst s hs_mem, mildHeatH10_init]
    · change (wa₁ s).snd = wa₀.snd; rw [hsnd s hs_mem, intervalIntegral.integral_same, add_zero]
  exact ⟨wa₁, continuous_localPicardExt hT₀ uStar.1, hinit,
    fun t _ ↦ (BoundedContinuousFunction.norm_le (by positivity)).mp uStar.2 _, hfst, hsnd⟩

/-! ### Section 2: Time $C^{1/2}$ Regularity -/

private lemma one_sub_exp_neg_sq_le {x : ℝ} (hx : 0 ≤ x) : (1 - Real.exp (-x)) ^ 2 ≤ x := by
  have hexp_le : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  have hexp_pos : 0 < Real.exp (-x) := Real.exp_pos (-x)
  rcases le_or_gt 1 x with h1 | h1
  · nlinarith
  · have hlin : 1 - Real.exp (-x) ≤ x := by linarith [Real.add_one_le_exp (-x)]
    nlinarith

private lemma summable_inner_dirichletSineL2_sq (u : UnitIntervalL2) :
    Summable (fun k : ℕ ↦ ⟪u, dirichletSineL2 k⟫_ℝ ^ 2) := by
  have hsum := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp
    (dirichletSineBasis.repr u).2
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hsum
  exact hsum.congr fun k ↦ by
    rw [dirichletSineBasis_repr_apply, real_inner_comm, Real.norm_eq_abs, sq_abs]

private lemma norm_sq_eq_tsum_inner_dirichletSineL2 (u : UnitIntervalL2) :
    ‖u‖ ^ 2 = ∑' k : ℕ, ⟪u, dirichletSineL2 k⟫_ℝ ^ 2 := by
  rw [← dirichletSineBasis.repr.norm_map u, ← Real.rpow_two, ← ENNReal.toReal_ofNat (n := 2),
    lp.norm_rpow_eq_tsum (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  exact tsum_congr fun k ↦ by
    rw [dirichletSineBasis_repr_apply, real_inner_comm, Real.norm_eq_abs, sq_abs]

private lemma norm_dirichletSemigroupL2_sub_self_le {h : ℝ} (hh : 0 ≤ h) (v : UnitIntervalH10) :
    ‖TauCeti.PDE.dirichletSemigroupL2 unitIntervalOpen h.toNNReal
        (TauCeti.W1p.value (v : UnitIntervalH1)) -
      TauCeti.W1p.value (v : UnitIntervalH1)‖ ≤ Real.sqrt h * ‖v‖ := by
  set y := TauCeti.W1p.value (v : UnitIntervalH1)
  set Sy := TauCeti.PDE.dirichletSemigroupL2 unitIntervalOpen h.toNNReal y
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg h) (norm_nonneg v)) ?_
  rw [norm_sq_eq_tsum_inner_dirichletSineL2 (Sy - y), mul_pow, Real.sq_sqrt hh]
  have hterm : ∀ k : ℕ, ⟪Sy - y, dirichletSineL2 k⟫_ℝ ^ 2 ≤
      h * (dirichletEigenvalue k * ⟪y, dirichletSineL2 k⟫_ℝ ^ 2) := fun k ↦ by
    rw [inner_sub_left, inner_unitIntervalSemigroup_dirichletSineL2, Real.coe_toNNReal h hh,
      show (Real.exp (-h * dirichletEigenvalue k) * ⟪y, dirichletSineL2 k⟫_ℝ -
        ⟪y, dirichletSineL2 k⟫_ℝ) ^ 2 =
        (1 - Real.exp (-(h * dirichletEigenvalue k))) ^ 2 * ⟪y, dirichletSineL2 k⟫_ℝ ^ 2 by
      rw [neg_mul]; ring]
    linarith [mul_le_mul_of_nonneg_right
      (one_sub_exp_neg_sq_le (mul_nonneg hh (dirichletEigenvalue_pos k).le))
      (sq_nonneg ⟪y, dirichletSineL2 k⟫_ℝ)]
  have htsum_le := Summable.tsum_le_tsum hterm (summable_inner_dirichletSineL2_sq (Sy - y))
    ((summable_eigenvalue_mul_inner_sq v).mul_left h)
  rw [tsum_mul_left, ← norm_gradient_sq_eq_tsum v] at htsum_le
  exact htsum_le.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_gradient_le_norm_unitIntervalH10 v) 2) hh)

private lemma holder_half_time_bounds {s T₀ R : ℝ} (_hT₀ : 0 < T₀) (hR : 0 ≤ R)
    (G : StateSpaceH →L[ℝ] ℝ) {wa₀ : StateSpaceH1} {wa₁ : ℝ → StateSpaceH1}
    (hwa₁_cont : ContinuousOn wa₁ (Icc s (s + T₀))) (hwa₁_bd : ∀ t ∈ Icc s (s + T₀), ‖wa₁ t‖ ≤ R)
    (hfst : ∀ t ∈ Icc s (s + T₀),
      (wa₁ t).fst = mildHeatH10 s wa₀.fst (fun τ ↦ shiftedNonlin (fun z ↦ G z) (wa₁ τ)) t)
    (hsnd : ∀ t ∈ Icc s (s + T₀), (wa₁ t).snd = wa₀.snd +
      ∫ τ in s..t, ((1 - Real.pi ^ 2 / 4) * (wa₁ τ).snd + G (stateSpaceH1ToH (wa₁ τ)))) :
    ∃ C_f : ℝ, 0 ≤ C_f ∧ ∀ t₁ ∈ Icc s (s + T₀), ∀ t₂ ∈ Icc s (s + T₀),
      ‖shiftedNonlin (fun z ↦ G z) (wa₁ t₁) - shiftedNonlin (fun z ↦ G z) (wa₁ t₂)‖ ≤
        C_f * Real.sqrt |t₁ - t₂| := by
  let f : ℝ → UnitIntervalL2 := fun τ ↦ shiftedNonlin (fun z ↦ G z) (wa₁ τ)
  let g : ℝ → ℝ := fun τ ↦ (1 - Real.pi ^ 2 / 4) * (wa₁ τ).snd + G (stateSpaceH1ToH (wa₁ τ))
  have hf_cont : ContinuousOn f (Icc s (s + T₀)) :=
    (continuous_shiftedNonlin G.continuous).comp_continuousOn hwa₁_cont
  have hf_int : IntegrableOn f (Ioo s (s + T₀)) :=
    (hf_cont.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self
  have hg_cont : ContinuousOn g (Icc s (s + T₀)) :=
    (continuous_odeRhs G).comp_continuousOn hwa₁_cont
  set M_f : ℝ := (1 + ‖G‖ + 2 * R ^ 2) * R; have hMf : 0 ≤ M_f := by positivity
  have hf_bd : ∀ τ ∈ Icc s (s + T₀), ‖f τ‖ ≤ M_f := fun τ hτ ↦
    (norm_shiftedNonlin_le G (hwa₁_bd τ hτ)).trans
      (mul_le_mul_of_nonneg_left (hwa₁_bd τ hτ) (by positivity))
  set M_g : ℝ := (|1 - Real.pi ^ 2 / 4| + ‖G‖) * R; have hMg : 0 ≤ M_g := by positivity
  have hg_bd : ∀ τ ∈ Icc s (s + T₀), |g τ| ≤ M_g := fun τ hτ ↦
    (abs_odeRhs_le G (wa₁ τ)).trans (mul_le_mul_of_nonneg_left (hwa₁_bd τ hτ) (by positivity))
  let C_H : ℝ := R + Real.sqrt T₀ * (M_f + M_g); have hCH : 0 ≤ C_H := by positivity
  have hle_half : ∀ {t₁ t₂ : ℝ}, t₁ ∈ Icc s (s + T₀) → t₂ ∈ Icc s (s + T₀) → t₁ ≤ t₂ →
      ‖stateSpaceH1ToH (wa₁ t₂) - stateSpaceH1ToH (wa₁ t₁)‖ ≤ C_H * Real.sqrt (t₂ - t₁) := by
    intro t₁ t₂ ht₁ ht₂ ht₁₂
    have hw_eq : ∀ t ∈ Icc s (s + T₀), (stateSpaceH1ToH (wa₁ t)).fst =
        mildHeatCurve s (TauCeti.W1p.value (wa₀.fst : UnitIntervalH1)) f t := fun t ht ↦ by
      rw [stateSpaceH1ToH_fst, hfst t ht, value_mildHeatH10 wa₀.fst hf_cont ht]
    have hcoc : (stateSpaceH1ToH (wa₁ t₂)).fst =
        mildHeatCurve t₁ (stateSpaceH1ToH (wa₁ t₁)).fst f t₂ := by
      rw [hw_eq t₂ ht₂, hw_eq t₁ ht₁]
      exact mildHeatCurve_cocycle ht₁.1 ht₁₂ _ (hf_cont.mono (Icc_subset_Icc_right ht₂.2))
    let S := TauCeti.PDE.dirichletSemigroupL2 unitIntervalOpen
    have hdiff_fst : (stateSpaceH1ToH (wa₁ t₂)).fst - (stateSpaceH1ToH (wa₁ t₁)).fst =
        (S (t₂ - t₁).toNNReal (TauCeti.W1p.value ((wa₁ t₁).fst : UnitIntervalH1)) -
            TauCeti.W1p.value ((wa₁ t₁).fst : UnitIntervalH1)) +
          ∫ τ in t₁..t₂, S (t₂ - τ).toNNReal (f τ) := by
      rw [hcoc, mildHeatCurve_def, stateSpaceH1ToH_fst]; abel
    have hterm1 : ‖S (t₂ - t₁).toNNReal (TauCeti.W1p.value ((wa₁ t₁).fst : UnitIntervalH1)) -
        TauCeti.W1p.value ((wa₁ t₁).fst : UnitIntervalH1)‖ ≤ R * Real.sqrt (t₂ - t₁) := by
      refine (norm_dirichletSemigroupL2_sub_self_le (sub_nonneg.mpr ht₁₂) (wa₁ t₁).fst).trans ?_
      rw [mul_comm]; refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      have := hwa₁_bd t₁ ht₁; rw [norm_stateSpaceH1] at this; linarith [abs_nonneg (wa₁ t₁).snd]
    have hsqrt_le : t₂ - t₁ ≤ Real.sqrt T₀ * Real.sqrt (t₂ - t₁) := by
      calc t₂ - t₁ = Real.sqrt (t₂ - t₁) * Real.sqrt (t₂ - t₁) :=
            (Real.mul_self_sqrt (sub_nonneg.mpr ht₁₂)).symm
        _ ≤ Real.sqrt T₀ * Real.sqrt (t₂ - t₁) := mul_le_mul_of_nonneg_right
            (Real.sqrt_le_sqrt (by linarith [ht₁.1, ht₂.2])) (Real.sqrt_nonneg _)
    have hterm2 : ‖∫ τ in t₁..t₂, S (t₂ - τ).toNNReal (f τ)‖ ≤
        Real.sqrt T₀ * M_f * Real.sqrt (t₂ - t₁) := by
      refine (intervalIntegral.norm_integral_le_integral_norm ht₁₂).trans ?_
      have hmono := intervalIntegral.integral_mono_on ht₁₂
        (intervalIntegrable_dirichletSemigroupL2_apply
          (hf_int.mono_set (Ioo_subset_Ioo ht₁.1 ht₂.2)) (right_mem_Icc.mpr ht₁₂)).norm
        intervalIntegrable_const fun τ hτ ↦ ((S (t₂ - τ).toNNReal).le_opNorm (f τ)).trans <|
          ((mul_le_mul_of_nonneg_right (S.contracting _) (norm_nonneg _)).trans_eq
            (one_mul _)).trans (hf_bd τ ⟨ht₁.1.trans hτ.1, hτ.2.trans ht₂.2⟩)
      simp only [intervalIntegral.integral_const, smul_eq_mul] at hmono
      exact hmono.trans ((mul_le_mul_of_nonneg_right hsqrt_le hMf).trans_eq (by ring))
    have hnorm_fst : ‖(stateSpaceH1ToH (wa₁ t₂) - stateSpaceH1ToH (wa₁ t₁)).fst‖ ≤
        (R + Real.sqrt T₀ * M_f) * Real.sqrt (t₂ - t₁) := by
      change ‖(stateSpaceH1ToH (wa₁ t₂)).fst - (stateSpaceH1ToH (wa₁ t₁)).fst‖ ≤ _
      rw [hdiff_fst]; linarith [norm_add_le
        (S (t₂ - t₁).toNNReal (TauCeti.W1p.value ((wa₁ t₁).fst : UnitIntervalH1)) -
          TauCeti.W1p.value ((wa₁ t₁).fst : UnitIntervalH1))
        (∫ τ in t₁..t₂, S (t₂ - τ).toNNReal (f τ))]
    have hnorm_snd : |(stateSpaceH1ToH (wa₁ t₂) - stateSpaceH1ToH (wa₁ t₁)).snd| ≤
        Real.sqrt T₀ * M_g * Real.sqrt (t₂ - t₁) := by
      have heq : (stateSpaceH1ToH (wa₁ t₂) - stateSpaceH1ToH (wa₁ t₁)).snd =
          (wa₁ t₂).snd - (wa₁ t₁).snd := by rw [← map_sub, stateSpaceH1ToH_snd]; rfl
      have hg1 := (hg_cont.mono (Icc_subset_Icc_right ht₁.2)).intervalIntegrable_of_Icc
        (μ := volume) ht₁.1
      have hg2 := (hg_cont.mono (Icc_subset_Icc ht₁.1 ht₂.2)).intervalIntegrable_of_Icc
        (μ := volume) ht₁₂
      have hsub_int : (wa₁ t₂).snd - (wa₁ t₁).snd = ∫ τ in t₁..t₂, g τ := by
        rw [hsnd t₂ ht₂, hsnd t₁ ht₁, add_sub_add_left_eq_sub,
          ← intervalIntegral.integral_add_adjacent_intervals hg1 hg2]; ring
      rw [heq, hsub_int]; refine (intervalIntegral.abs_integral_le_integral_abs ht₁₂).trans ?_
      have hmono := intervalIntegral.integral_mono_on ht₁₂ hg2.abs intervalIntegrable_const
        fun τ hτ ↦ hg_bd τ ⟨ht₁.1.trans hτ.1, hτ.2.trans ht₂.2⟩
      simp only [intervalIntegral.integral_const, smul_eq_mul] at hmono
      exact hmono.trans ((mul_le_mul_of_nonneg_right hsqrt_le hMg).trans_eq (by ring))
    rw [norm_stateSpaceH]; dsimp only [C_H]; linarith
  refine ⟨(1 + ‖G‖ + 6 * R ^ 2) * C_H, by positivity, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  refine (norm_shiftedNonlin_sub_le G (hwa₁_bd t₁ ht₁) (hwa₁_bd t₂ ht₂)).trans ?_
  rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases le_total t₁ t₂ with h12 | h21
  · rw [abs_of_nonpos (sub_nonpos.mpr h12), neg_sub, norm_sub_rev]; exact hle_half ht₁ ht₂ h12
  · rw [abs_of_nonneg (sub_nonneg.mpr h21)]; exact hle_half ht₂ ht₁ h21

/-! ### Section 3: Analytic Regularity into `D(A)` and `C^1` -/

private lemma x_mul_exp_neg_le_one {x : ℝ} (_hx : 0 ≤ x) : x * Real.exp (-x) ≤ 1 := by
  have hmul := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp x] : x ≤ Real.exp x)
    (Real.exp_pos (-x)).le
  rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul

private lemma x_sq_mul_exp_neg_le_four {x : ℝ} (hx : 0 ≤ x) : x ^ 2 * Real.exp (-x) ≤ 4 := by
  have h1 := pow_le_pow_left₀ (by linarith : 0 ≤ x / 2)
    (by linarith [Real.add_one_le_exp (x / 2)] : x / 2 ≤ Real.exp (x / 2)) 2
  rw [← Real.exp_nat_mul, show (2 : ℕ) * (x / 2) = x by push_cast; ring] at h1
  have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-x)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul; linarith

private lemma eig_mul_exp_neg_le_inv {h : ℝ} (hh : 0 < h) (k : ℕ) :
    dirichletEigenvalue k * Real.exp (-h * dirichletEigenvalue k) ≤ h⁻¹ := by
  have h1 := x_mul_exp_neg_le_one (mul_nonneg hh.le (dirichletEigenvalue_pos k).le)
  rw [← neg_mul, mul_assoc] at h1
  exact le_of_mul_le_mul_left (h1.trans_eq (mul_inv_cancel₀ hh.ne').symm) hh

private noncomputable def lapSemigroupSum (h : ℝ) (u : UnitIntervalL2) : UnitIntervalL2 :=
  ∑' k : ℕ, (dirichletEigenvalue k * Real.exp (-h * dirichletEigenvalue k) *
    ⟪u, dirichletSineL2 k⟫_ℝ) • dirichletSineL2 k

private lemma lapSemigroupCoeff_sq_le {h : ℝ} (hh : 0 < h) (u : UnitIntervalL2) (k : ℕ) :
    (dirichletEigenvalue k * Real.exp (-h * dirichletEigenvalue k) *
      ⟪u, dirichletSineL2 k⟫_ℝ) ^ 2 ≤ h⁻¹ ^ 2 * ⟪u, dirichletSineL2 k⟫_ℝ ^ 2 := by
  rw [mul_pow]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (mul_nonneg (dirichletEigenvalue_pos k).le (Real.exp_pos _).le)
    (eig_mul_exp_neg_le_inv hh k) 2) (sq_nonneg _)

private lemma summable_lapSemigroup_coeff_sq {h : ℝ} (hh : 0 < h) (u : UnitIntervalL2) :
    Summable (fun k : ℕ ↦ (dirichletEigenvalue k * Real.exp (-h * dirichletEigenvalue k) *
      ⟪u, dirichletSineL2 k⟫_ℝ) ^ 2) :=
  Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (lapSemigroupCoeff_sq_le hh u)
    ((summable_inner_dirichletSineL2_sq u).mul_left (h⁻¹ ^ 2))

private lemma summable_lapSemigroup {h : ℝ} (hh : 0 < h) (u : UnitIntervalL2) :
    Summable (fun k : ℕ ↦ (dirichletEigenvalue k * Real.exp (-h * dirichletEigenvalue k) *
      ⟪u, dirichletSineL2 k⟫_ℝ) • dirichletSineL2 k) :=
  summable_of_orthonormal_smul orthonormal_dirichletSineL2 (summable_lapSemigroup_coeff_sq hh u)

private lemma lapSemigroupSum_add {h : ℝ} (hh : 0 < h) (u v : UnitIntervalL2) :
    lapSemigroupSum h (u + v) = lapSemigroupSum h u + lapSemigroupSum h v := by
  dsimp only [lapSemigroupSum]
  rw [← (summable_lapSemigroup hh u).tsum_add (summable_lapSemigroup hh v)]
  exact tsum_congr fun k ↦ by rw [inner_add_left, mul_add, add_smul]

private lemma lapSemigroupSum_smul {h : ℝ} (hh : 0 < h) (c : ℝ) (u : UnitIntervalL2) :
    lapSemigroupSum h (c • u) = c • lapSemigroupSum h u := by
  dsimp only [lapSemigroupSum]; rw [← ((summable_lapSemigroup hh u).hasSum.const_smul c).tsum_eq]
  exact tsum_congr fun k ↦ by
    rw [inner_smul_left, starRingEnd_apply, star_trivial, smul_smul]; congr 1; ring

private lemma norm_lapSemigroupSum_le {h : ℝ} (hh : 0 < h) (u : UnitIntervalL2) :
    ‖lapSemigroupSum h u‖ ≤ h⁻¹ * ‖u‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (inv_nonneg.mpr hh.le) (norm_nonneg u)) ?_
  rw [lapSemigroupSum, norm_tsum_sq_of_orthonormal orthonormal_dirichletSineL2
    (summable_lapSemigroup_coeff_sq hh u), mul_pow, norm_sq_eq_tsum_inner_dirichletSineL2 u,
    ← tsum_mul_left]
  exact Summable.tsum_le_tsum (lapSemigroupCoeff_sq_le hh u) (summable_lapSemigroup_coeff_sq hh u)
    ((summable_inner_dirichletSineL2_sq u).mul_left (h⁻¹ ^ 2))

private noncomputable def lapSemigroupOp (h : ℝ) : UnitIntervalL2 →L[ℝ] UnitIntervalL2 :=
  if hh : 0 < h then LinearMap.mkContinuous
    { toFun := lapSemigroupSum h, map_add' := lapSemigroupSum_add hh,
      map_smul' := lapSemigroupSum_smul hh } h⁻¹ (norm_lapSemigroupSum_le hh)
  else 0

private lemma lapSemigroupOp_apply {h : ℝ} (hh : 0 < h) (u : UnitIntervalL2) :
    lapSemigroupOp h u = lapSemigroupSum h u := by dsimp only [lapSemigroupOp]; split_ifs; rfl

private lemma lapSemigroupOp_eq_zero_of_nonpos {h : ℝ} (hh : h ≤ 0) : lapSemigroupOp h = 0 := by
  dsimp only [lapSemigroupOp]; split_ifs with h
  · exact absurd h hh.not_gt
  · rfl

private lemma norm_lapSemigroupOp_le {h : ℝ} (hh : 0 < h) : ‖lapSemigroupOp h‖ ≤ h⁻¹ := by
  dsimp only [lapSemigroupOp]; split_ifs
  exact LinearMap.mkContinuous_norm_le _ (inv_nonneg.mpr hh.le) _

private lemma inner_lapSemigroupOp_dirichletSineL2 {h : ℝ} (hh : 0 < h) (u : UnitIntervalL2)
    (k : ℕ) : ⟪lapSemigroupOp h u, dirichletSineL2 k⟫_ℝ =
      dirichletEigenvalue k * Real.exp (-h * dirichletEigenvalue k) * ⟪u, dirichletSineL2 k⟫_ℝ := by
  rw [lapSemigroupOp_apply hh, lapSemigroupSum]
  have h1 := (((summable_lapSemigroup hh u).hasSum.map (innerSL ℝ (dirichletSineL2 k))
    (ContinuousLinearMap.continuous _)).congr_fun fun j ↦ by
      dsimp only [Function.comp_apply]
      rw [innerSL_apply_apply ℝ, inner_smul_right, inner_dirichletSineL2]
      by_cases hjk : j = k <;> simp [hjk, Ne.symm]).unique
    (hasSum_ite_eq k (dirichletEigenvalue k * Real.exp (-h * dirichletEigenvalue k) *
      ⟪u, dirichletSineL2 k⟫_ℝ))
  simpa [real_inner_comm] using h1

private lemma norm_lapSemigroupOp_sub_le {δ h₁ h₂ : ℝ} (hδ : 0 < δ) (hh₁ : δ ≤ h₁) (hh₂ : δ ≤ h₂) :
    ‖lapSemigroupOp h₁ - lapSemigroupOp h₂‖ ≤ (4 / δ ^ 2) * |h₁ - h₂| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  have h1pos : 0 < h₁ := hδ.trans_le hh₁; have h2pos : 0 < h₂ := hδ.trans_le hh₂
  have hsub_eq : (lapSemigroupOp h₁ - lapSemigroupOp h₂) u = ∑' k : ℕ, (dirichletEigenvalue k *
      (Real.exp (-h₁ * dirichletEigenvalue k) - Real.exp (-h₂ * dirichletEigenvalue k)) *
      ⟪u, dirichletSineL2 k⟫_ℝ) • dirichletSineL2 k := by
    rw [sub_apply, lapSemigroupOp_apply h1pos, lapSemigroupOp_apply h2pos, lapSemigroupSum,
      lapSemigroupSum, ← (summable_lapSemigroup h1pos u).tsum_sub (summable_lapSemigroup h2pos u)]
    exact tsum_congr fun k ↦ by rw [← sub_smul]; congr 1; ring
  have hcoeff_bd : ∀ k : ℕ, |dirichletEigenvalue k *
        (Real.exp (-h₁ * dirichletEigenvalue k) - Real.exp (-h₂ * dirichletEigenvalue k))| ≤
      (4 / δ ^ 2) * |h₁ - h₂| := fun k ↦ by
    set lam := dirichletEigenvalue k; let g : ℝ → ℝ := fun h ↦ lam * Real.exp (-h * lam)
    have hg_deriv : ∀ h : ℝ, HasDerivAt g (-lam ^ 2 * Real.exp (-h * lam)) h := fun h ↦
      ((((hasDerivAt_id' h).neg.mul_const lam).exp).const_mul lam).congr_deriv
        (by simp only [Pi.neg_apply]; ring)
    have hbound : ∀ h ∈ Ici δ, ‖deriv g h‖ ≤ 4 / δ ^ 2 := fun h hh ↦ by
      rw [(hg_deriv h).deriv, Real.norm_eq_abs, abs_mul, abs_neg, abs_pow,
        abs_of_pos (dirichletEigenvalue_pos k), abs_of_pos (Real.exp_pos _)]
      have h1 : lam ^ 2 * Real.exp (-h * lam) ≤ lam ^ 2 * Real.exp (-δ * lam) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (by nlinarith [mem_Ici.mp hh, (dirichletEigenvalue_pos k).le])) (sq_nonneg _)
      have h2 := x_sq_mul_exp_neg_le_four (mul_nonneg hδ.le (dirichletEigenvalue_pos k).le)
      rw [mul_pow, mul_assoc, ← neg_mul, ← le_div_iff₀' (sq_pos_of_pos hδ)] at h2
      exact h1.trans (by simpa only [neg_mul] using h2)
    simpa only [g, Real.norm_eq_abs, ← mul_sub] using
      Convex.norm_image_sub_le_of_norm_deriv_le (fun h _ ↦ (hg_deriv h).differentiableAt)
        hbound (convex_Ici δ) hh₂ hh₁
  have hterm_bd : ∀ k : ℕ, (dirichletEigenvalue k *
      (Real.exp (-h₁ * dirichletEigenvalue k) - Real.exp (-h₂ * dirichletEigenvalue k)) *
      ⟪u, dirichletSineL2 k⟫_ℝ) ^ 2 ≤
      ((4 / δ ^ 2) * |h₁ - h₂|) ^ 2 * ⟪u, dirichletSineL2 k⟫_ℝ ^ 2 := fun k ↦ by
    rw [mul_pow, ← sq_abs (dirichletEigenvalue k * _)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hcoeff_bd k) 2) (sq_nonneg _)
  have hsq_sum : Summable (fun k : ℕ ↦ (dirichletEigenvalue k *
      (Real.exp (-h₁ * dirichletEigenvalue k) - Real.exp (-h₂ * dirichletEigenvalue k)) *
      ⟪u, dirichletSineL2 k⟫_ℝ) ^ 2) := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hterm_bd
    ((summable_inner_dirichletSineL2_sq u).mul_left (((4 / δ ^ 2) * |h₁ - h₂|) ^ 2))
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [hsub_eq, norm_tsum_sq_of_orthonormal orthonormal_dirichletSineL2 hsq_sum, mul_pow,
    norm_sq_eq_tsum_inner_dirichletSineL2 u, ← tsum_mul_left]
  exact Summable.tsum_le_tsum hterm_bd hsq_sum
    ((summable_inner_dirichletSineL2_sq u).mul_left (((4 / δ ^ 2) * |h₁ - h₂|) ^ 2))

private lemma continuousOn_lapSemigroupOp : ContinuousOn lapSemigroupOp (Ioi 0) := by
  rw [isOpen_Ioi.continuousOn_iff]; intro h₀ hh₀; rw [Metric.continuousAt_iff]; intro ε hε
  set δ := h₀ / 2; have hδ : 0 < δ := half_pos (mem_Ioi.mp hh₀)
  set C := 4 / δ ^ 2 + 1; have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨min δ (ε / C), lt_min hδ (div_pos hε hC), fun {h} hh ↦ ?_⟩
  rw [Real.dist_eq] at hh; obtain ⟨hl, _⟩ := abs_lt.mp (hh.trans_le (min_le_left _ _))
  rw [dist_eq_norm]
  refine (norm_lapSemigroupOp_sub_le hδ (by dsimp only [δ] at *; linarith)
    (by dsimp only [δ]; linarith [mem_Ioi.mp hh₀])).trans_lt ?_
  calc (4 / δ ^ 2) * |h - h₀| ≤ C * |h - h₀| :=
        mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (abs_nonneg _)
    _ < C * (ε / C) := mul_lt_mul_of_pos_left (hh.trans_le (min_le_right _ _)) hC
    _ = ε := mul_div_cancel₀ ε hC.ne'

private lemma rpow_neg_half_eq_inv_sqrt {x : ℝ} (hx : 0 < x) :
    x ^ (-(1 / 2 : ℝ)) = (Real.sqrt x)⁻¹ := by rw [Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]

private lemma inv_mul_sqrt_eq_rpow_neg_half {x : ℝ} (hx : 0 < x) :
    x⁻¹ * Real.sqrt x = x ^ (-(1 / 2 : ℝ)) := by
  rw [rpow_neg_half_eq_inv_sqrt hx]; nth_rw 1 [← Real.mul_self_sqrt hx.le]
  rw [mul_inv, mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hx).ne', mul_one]

private lemma intervalIntegrable_sub_rpow_neg_half (a t : ℝ) :
    IntervalIntegrable (fun τ ↦ (t - τ) ^ (-(1 / 2 : ℝ))) volume a t := by
  have h0 : IntervalIntegrable (fun x ↦ x ^ (-(1 / 2 : ℝ))) volume (t - t) (t - a) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  simpa only [sub_self, sub_zero, sub_sub_cancel] using (h0.comp_sub_left t).symm

private lemma integral_sub_rpow_neg_half {a t : ℝ} (hat : a ≤ t) :
    ∫ τ in a..t, (t - τ) ^ (-(1 / 2 : ℝ)) = 2 * Real.sqrt (t - a) := by
  rcases eq_or_lt_of_le hat with rfl | hlt
  · simp
  have hcont : ContinuousOn (fun τ ↦ -2 * Real.sqrt (t - τ)) (Icc a t) := by fun_prop
  have hderiv : ∀ τ ∈ Ioo a t,
      HasDerivAt (fun τ ↦ -2 * Real.sqrt (t - τ)) ((t - τ) ^ (-(1 / 2 : ℝ))) τ := fun τ hτ ↦ by
    have hpos : 0 < t - τ := sub_pos.mpr hτ.2
    refine ((((hasDerivAt_id' τ).const_sub t).sqrt hpos.ne').const_mul (-2)).congr_deriv ?_
    rw [rpow_neg_half_eq_inv_sqrt hpos]; field_simp [(Real.sqrt_pos.mpr hpos).ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hat hcont hderiv
    (intervalIntegrable_sub_rpow_neg_half a t)]; simp

private lemma lapSemigroup_integrand_integrable {s t C_f : ℝ} (hst : s < t)
    {f : ℝ → UnitIntervalL2} (hf_cont : ContinuousOn f (Icc s t))
    (hf_bd : ∀ τ ∈ Icc s t, ‖f τ - f t‖ ≤ C_f * Real.sqrt (t - τ)) :
    IntervalIntegrable (fun τ ↦ lapSemigroupOp (t - τ) (f τ - f t)) volume s t := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hst.le]
  have hop_cont : ContinuousOn (fun τ ↦ lapSemigroupOp (t - τ)) (Ioo s t) :=
    continuousOn_lapSemigroupOp.comp (continuousOn_const.sub continuousOn_id)
      fun τ hτ ↦ sub_pos.mpr hτ.2
  have hcont : ContinuousOn (fun τ ↦ lapSemigroupOp (t - τ) (f τ - f t)) (Ioo s t) :=
    isBoundedBilinearMap_apply.continuous.comp_continuousOn
      (hop_cont.prodMk ((hf_cont.mono Ioo_subset_Icc_self).sub continuousOn_const))
  have hint_dom : IntegrableOn (fun τ ↦ C_f * (t - τ) ^ (-(1 / 2 : ℝ))) (Ioo s t) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hst.le).mp
      ((intervalIntegrable_sub_rpow_neg_half s t).const_mul C_f)
  refine hint_dom.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
  have hpos : 0 < t - τ := sub_pos.mpr hτ.2
  refine ((lapSemigroupOp (t - τ)).le_opNorm _).trans ?_
  calc ‖lapSemigroupOp (t - τ)‖ * ‖f τ - f t‖
      ≤ (t - τ)⁻¹ * (C_f * Real.sqrt (t - τ)) :=
        mul_le_mul (norm_lapSemigroupOp_le hpos) (hf_bd τ (Ioo_subset_Icc_self hτ))
          (norm_nonneg _) (inv_nonneg.mpr hpos.le)
    _ = C_f * (t - τ) ^ (-(1 / 2 : ℝ)) := by rw [← inv_mul_sqrt_eq_rpow_neg_half hpos]; ring

private lemma contDiffOn_one_Ioo_of_hasDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} {f f' : ℝ → E}
    (hf' : ContinuousOn f' (Ioo a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t) :
    ContDiffOn ℝ 1 f (Ioo a b) := by
  rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt,
    fun h ↦ by simp at h, contDiffOn_zero.mpr (hf'.congr fun t ht ↦ (hd t ht).deriv)⟩

private lemma continuousOn_lapSemigroup_duhamel {s T₀ C_f : ℝ} (_hT₀ : 0 < T₀) (hCf : 0 ≤ C_f)
    {f : ℝ → UnitIntervalL2} (hf_cont : ContinuousOn f (Icc s (s + T₀)))
    (hf_holder : ∀ t₁ ∈ Icc s (s + T₀), ∀ t₂ ∈ Icc s (s + T₀),
      ‖f t₁ - f t₂‖ ≤ C_f * Real.sqrt |t₁ - t₂|) :
    ContinuousOn (fun t ↦ ∫ τ in s..t, lapSemigroupOp (t - τ) (f τ - f t)) (Ioo s (s + T₀)) := by
  obtain ⟨M_f, hMf_bd⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont
  have hf_hbd : ∀ {t : ℝ}, t ∈ Ioo s (s + T₀) →
      ∀ τ ∈ Icc s t, ‖f τ - f t‖ ≤ C_f * Real.sqrt (t - τ) := fun {t} ht τ hτ ↦ by
    have h1 := hf_holder τ ⟨hτ.1, hτ.2.trans ht.2.le⟩ t (Ioo_subset_Icc_self ht)
    rwa [abs_of_nonpos (sub_nonpos.mpr hτ.2), neg_sub] at h1
  have hf_int_sub : ∀ {t : ℝ}, t ∈ Ioo s (s + T₀) →
      IntervalIntegrable (fun τ ↦ lapSemigroupOp (t - τ) (f τ - f t)) volume s t := fun {t} ht ↦
    lapSemigroup_integrand_integrable ht.1 (hf_cont.mono (Icc_subset_Icc_right ht.2.le))
      (hf_hbd ht)
  rw [isOpen_Ioo.continuousOn_iff]; intro t₀ ht₀; rw [Metric.continuousAt_iff]; intro ε hε
  set η₁ := min ((t₀ - s) / 4) ((s + T₀ - t₀) / 4)
  have hη₁ : 0 < η₁ := lt_min (by linarith [ht₀.1]) (by linarith [ht₀.2])
  set η := min η₁ ((ε / (16 * (C_f + 1))) ^ 2)
  have hη_pos : 0 < η := lt_min hη₁ (by positivity)
  have hη_le1 : η ≤ (t₀ - s) / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hη_le2 : η ≤ (s + T₀ - t₀) / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have htail_bd : 2 * C_f * Real.sqrt (2 * η) < ε / 4 := by
    have hsq : Real.sqrt η ≤ ε / (16 * (C_f + 1)) :=
      (Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq (Real.sqrt_sq (by positivity))
    have hsqrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; exact ⟨zero_le_two, by norm_num⟩
    have h2η : Real.sqrt (2 * η) ≤ 2 * (ε / (16 * (C_f + 1))) := by
      rw [Real.sqrt_mul zero_le_two]; exact mul_le_mul hsqrt2 hsq (Real.sqrt_nonneg _) zero_le_two
    calc 2 * C_f * Real.sqrt (2 * η) ≤ 2 * C_f * (2 * (ε / (16 * (C_f + 1)))) :=
          mul_le_mul_of_nonneg_left h2η (by positivity)
      _ = (C_f / (C_f + 1)) * (ε / 4) := by field_simp [show C_f + 1 ≠ 0 by positivity]; ring
      _ < 1 * (ε / 4) := mul_lt_mul_of_pos_right
          (by rw [div_lt_one (by positivity)]; linarith) (by positivity)
      _ = ε / 4 := one_mul _
  set c := t₀ - η; have hsc : s < c := by dsimp only [c]; linarith [ht₀.1, hη_le1]
  have hct₀ : c < t₀ := by dsimp only [c]; linarith
  let μ := volume.restrict (Ioc s c); have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  let F : ℝ → ℝ → UnitIntervalL2 := fun t τ ↦ lapSemigroupOp (t - τ) (f τ - f t)
  have hnhds : Ioo (t₀ - η / 2) (t₀ + η / 2) ∈ 𝓝 t₀ :=
    isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (F t) μ := by
    filter_upwards [hnhds] with t ht
    have hop : ContinuousOn (fun τ ↦ lapSemigroupOp (t - τ)) (Ioc s c) :=
      continuousOn_lapSemigroupOp.comp (continuousOn_const.sub continuousOn_id)
        fun τ hτ ↦ mem_Ioi.mpr (by dsimp only [c] at hτ; linarith [ht.1, hτ.2, hη_pos])
    have hfv : ContinuousOn (fun τ ↦ f τ - f t) (Ioc s c) :=
      ((hf_cont.mono (Icc_subset_Icc_right (by dsimp only [c]; linarith [ht₀.2, hη_pos]))).mono
        Ioc_subset_Icc_self).sub continuousOn_const
    exact (isBoundedBilinearMap_apply.continuous.comp_continuousOn
      (hop.prodMk hfv)).aestronglyMeasurable measurableSet_Ioc
  have hF_bd : ∀ᶠ t in 𝓝 t₀, ∀ᵐ τ ∂μ, ‖F t τ‖ ≤ (η / 2)⁻¹ * (2 * max M_f 0) := by
    filter_upwards [hnhds] with t ht
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    have hpos : η / 2 < t - τ := by dsimp only [c] at hτ; linarith [ht.1, hτ.2, hη_pos]
    have ht_icc : t ∈ Icc s (s + T₀) :=
      ⟨by linarith [ht.1, ht₀.1, hη_le1], by linarith [ht.2, ht₀.2, hη_le2]⟩
    have hτ_icc : τ ∈ Icc s (s + T₀) :=
      ⟨hτ.1.le, by dsimp only [c] at hτ; linarith [hτ.2, ht₀.2, hη_pos]⟩
    exact ((lapSemigroupOp (t - τ)).le_opNorm _).trans (mul_le_mul
      ((norm_lapSemigroupOp_le (by linarith)).trans (by gcongr))
      ((norm_sub_le _ _).trans ((add_le_add ((hMf_bd τ hτ_icc).trans (le_max_left M_f 0))
        ((hMf_bd t ht_icc).trans (le_max_left M_f 0))).trans_eq (two_mul _).symm))
      (norm_nonneg _) (by positivity))
  have hF_lim : ∀ᵐ τ ∂μ, Tendsto (fun t ↦ F t τ) (𝓝 t₀) (𝓝 (F t₀ τ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    have hop : ContinuousAt (fun t ↦ lapSemigroupOp (t - τ)) t₀ :=
      (continuousOn_lapSemigroupOp.continuousAt (isOpen_Ioi.mem_nhds
        (mem_Ioi.mpr (by dsimp only [c] at hτ; linarith [hτ.2, hη_pos])))).comp
        (continuous_id.sub continuous_const).continuousAt
    have hfv : ContinuousAt (fun t ↦ f τ - f t) t₀ := continuousAt_const.sub
      (hf_cont.continuousAt (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht₀) Ioo_subset_Icc_self))
    exact isBoundedBilinearMap_apply.continuous.continuousAt.tendsto.comp
      (hop.tendsto.prodMk_nhds hfv.tendsto)
  have htend' : Tendsto (fun t ↦ ∫ τ in s..c, F t τ) (𝓝 t₀) (𝓝 (∫ τ in s..c, F t₀ τ)) := by
    simpa only [intervalIntegral.integral_of_le hsc.le] using
      MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ (η / 2)⁻¹ * (2 * max M_f 0)) hF_meas hF_bd (integrable_const _) hF_lim
  obtain ⟨δ₁, hδ₁, hδ₁_lim⟩ :=
    Metric.mem_nhds_iff.mp (Metric.tendsto_nhds.mp htend' (ε / 2) (by positivity))
  refine ⟨min δ₁ (η / 2), lt_min hδ₁ (by positivity), fun {t} ht_dist ↦ ?_⟩
  rw [Real.dist_eq] at ht_dist
  have ht_mem : t ∈ Ioo (t₀ - η / 2) (t₀ + η / 2) :=
    (abs_lt.mp (ht_dist.trans_le (min_le_right _ _))).imp
      (fun h ↦ by linarith) (fun h ↦ by linarith)
  have ht_ioo : t ∈ Ioo s (s + T₀) :=
    ⟨by linarith [ht_mem.1, ht₀.1, hη_le1], by linarith [ht_mem.2, ht₀.2, hη_le2]⟩
  have hct : c < t := by dsimp only [c]; linarith [ht_mem.1]
  have hsplit : ∀ {r : ℝ}, r ∈ Ioo s (s + T₀) → c < r →
      (∫ τ in s..r, F r τ) = (∫ τ in s..c, F r τ) + ∫ τ in c..r, F r τ := fun {r} hr hcr ↦
    (intervalIntegral.integral_add_adjacent_intervals
      ((hf_int_sub hr).mono_set (by rw [uIcc_of_le hsc.le, uIcc_of_le hr.1.le]
                                    exact Icc_subset_Icc_right hcr.le))
      ((hf_int_sub hr).mono_set (by rw [uIcc_of_le hcr.le, uIcc_of_le hr.1.le]
                                    exact Icc_subset_Icc_left hsc.le))).symm
  have htail_est : ∀ {r : ℝ}, r ∈ Ioo s (s + T₀) → c < r → r - c ≤ 2 * η →
      ‖∫ τ in c..r, F r τ‖ < ε / 4 := fun {r} hr hcr hrc ↦ by
    have hint_cr : IntervalIntegrable (F r) volume c r := (hf_int_sub hr).mono_set
      (by rw [uIcc_of_le hcr.le, uIcc_of_le hr.1.le]; exact Icc_subset_Icc_left hsc.le)
    refine (intervalIntegral.norm_integral_le_integral_norm hcr.le).trans_lt ?_
    have hmono := intervalIntegral.integral_mono_ae_restrict hcr.le hint_cr.norm
      ((intervalIntegrable_sub_rpow_neg_half c r).const_mul C_f) ?_
    · rw [intervalIntegral.integral_const_mul C_f (fun τ ↦ (r - τ) ^ (-(1 / 2 : ℝ))),
        integral_sub_rpow_neg_half hcr.le] at hmono
      have hsq : Real.sqrt (r - c) ≤ Real.sqrt (2 * η) := Real.sqrt_le_sqrt hrc
      exact hmono.trans_lt ((by nlinarith : C_f * (2 * Real.sqrt (r - c)) ≤
        2 * C_f * Real.sqrt (2 * η)).trans_lt htail_bd)
    · rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      have hpos : 0 < r - τ := sub_pos.mpr hτ.2
      refine ((lapSemigroupOp (r - τ)).le_opNorm _).trans ?_
      calc ‖lapSemigroupOp (r - τ)‖ * ‖f τ - f r‖
          ≤ (r - τ)⁻¹ * (C_f * Real.sqrt (r - τ)) := mul_le_mul (norm_lapSemigroupOp_le hpos)
              (hf_hbd hr τ ⟨hsc.le.trans hτ.1.le, hτ.2.le⟩) (norm_nonneg _) (inv_nonneg.mpr hpos.le)
        _ = C_f * (r - τ) ^ (-(1 / 2 : ℝ)) := by rw [← inv_mul_sqrt_eq_rpow_neg_half hpos]; ring
  have h1 := htail_est ht_ioo hct (by dsimp only [c]; linarith [ht_mem.2, hη_pos])
  have h2 := htail_est ht₀ hct₀ (by dsimp only [c]; linarith [hη_pos])
  have h3 : dist (∫ τ in s..c, F t τ) (∫ τ in s..c, F t₀ τ) < ε / 2 :=
    hδ₁_lim (Metric.mem_ball.mpr (by rw [Real.dist_eq]; exact ht_dist.trans_le (min_le_left _ _)))
  rw [dist_eq_norm, hsplit ht_ioo hct, hsplit ht₀ hct₀]
  rw [show ((∫ τ in s..c, F t τ) + ∫ τ in c..t, F t τ) -
        ((∫ τ in s..c, F t₀ τ) + ∫ τ in c..t₀, F t₀ τ) =
      ((∫ τ in s..c, F t τ) - ∫ τ in s..c, F t₀ τ) +
        ((∫ τ in c..t, F t τ) - ∫ τ in c..t₀, F t₀ τ) by abel]
  rw [dist_eq_norm] at h3
  linarith [norm_add_le ((∫ τ in s..c, F t τ) - ∫ τ in s..c, F t₀ τ)
    ((∫ τ in c..t, F t τ) - ∫ τ in c..t₀, F t₀ τ),
    norm_sub_le (∫ τ in c..t, F t τ) (∫ τ in c..t₀, F t₀ τ)]

private lemma strongSol_of_local_fixedPoint {s T₀ C_f : ℝ} (hT₀ : 0 < T₀) (hCf : 0 ≤ C_f)
    (G : StateSpaceH →L[ℝ] ℝ) {wa₀ : StateSpaceH1} {wa₁ : ℝ → StateSpaceH1}
    (hwa₁_cont : ContinuousOn wa₁ (Icc s (s + T₀))) (hwa₁_init : wa₁ s = wa₀)
    (hfst : ∀ t ∈ Icc s (s + T₀),
      (wa₁ t).fst = mildHeatH10 s wa₀.fst (fun τ ↦ shiftedNonlin (fun z ↦ G z) (wa₁ τ)) t)
    (hsnd : ∀ t ∈ Icc s (s + T₀), (wa₁ t).snd = wa₀.snd +
      ∫ τ in s..t, ((1 - Real.pi ^ 2 / 4) * (wa₁ τ).snd + G (stateSpaceH1ToH (wa₁ τ))))
    (hf_holder : ∀ t₁ ∈ Icc s (s + T₀), ∀ t₂ ∈ Icc s (s + T₀),
      ‖shiftedNonlin (fun z ↦ G z) (wa₁ t₁) - shiftedNonlin (fun z ↦ G z) (wa₁ t₂)‖ ≤
        C_f * Real.sqrt |t₁ - t₂|) :
    IsControlledStrongSolOn s (ENNReal.ofReal T₀) wa₀ G wa₁ := by
  let S := TauCeti.PDE.dirichletSemigroupL2 unitIntervalOpen
  let f : ℝ → UnitIntervalL2 := fun τ ↦ shiftedNonlin (fun z ↦ G z) (wa₁ τ)
  let g_a : ℝ → ℝ := fun τ ↦ odeRhs G (wa₁ τ)
  let w : ℝ → UnitIntervalL2 := fun t ↦ (stateSpaceH1ToH (wa₁ t)).fst
  let w₀_val : UnitIntervalL2 := TauCeti.W1p.value (wa₀.fst : UnitIntervalH1)
  have hf_cont : ContinuousOn f (Icc s (s + T₀)) :=
    (continuous_shiftedNonlin G.continuous).comp_continuousOn hwa₁_cont
  have hga_cont : ContinuousOn g_a (Icc s (s + T₀)) :=
    (continuous_odeRhs G).comp_continuousOn hwa₁_cont
  have hf_int_sub : ∀ {t : ℝ}, t ∈ Ioo s (s + T₀) →
      IntervalIntegrable (fun τ ↦ lapSemigroupOp (t - τ) (f τ - f t)) volume s t := fun {t} ht ↦
    lapSemigroup_integrand_integrable ht.1 (hf_cont.mono (Icc_subset_Icc_right ht.2.le))
      fun τ hτ ↦ by
        have h1 := hf_holder τ ⟨hτ.1, hτ.2.trans ht.2.le⟩ t (Ioo_subset_Icc_self ht)
        rwa [abs_of_nonpos (sub_nonpos.mpr hτ.2), neg_sub] at h1
  let I_z : ℝ → UnitIntervalL2 := fun t ↦ ∫ τ in s..t, lapSemigroupOp (t - τ) (f τ - f t)
  let z : ℝ → UnitIntervalL2 := fun t ↦
    lapSemigroupOp (t - s) w₀_val + (f t - S (t - s).toNNReal (f t)) + I_z t
  have hIz_cont : ContinuousOn I_z (Ioo s (s + T₀)) :=
    continuousOn_lapSemigroup_duhamel hT₀ hCf hf_cont hf_holder
  have hz_cont : ContinuousOn z (Ioo s (s + T₀)) := by
    have h1 : ContinuousOn (fun t ↦ lapSemigroupOp (t - s) w₀_val) (Ioo s (s + T₀)) :=
      isBoundedBilinearMap_apply.continuous.comp_continuousOn
        ((continuousOn_lapSemigroupOp.comp (continuousOn_id.sub continuousOn_const)
          (fun t (ht : t ∈ Ioo s (s + T₀)) ↦ sub_pos.mpr ht.1)).prodMk continuousOn_const)
    have h2 : ContinuousOn (fun t ↦ f t - S (t - s).toNNReal (f t)) (Ioo s (s + T₀)) := by
      have hS : ContinuousOn (fun t ↦ S.realOperator (t - s) (f t)) (Ioo s (s + T₀)) :=
        continuous_uncurry_dirichletSemigroupL2.comp_continuousOn
          ((continuousOn_id.sub continuousOn_const).prodMk (hf_cont.mono Ioo_subset_Icc_self))
      exact (hf_cont.mono Ioo_subset_Icc_self).sub (hS.congr fun t _ ↦ by
        dsimp only; rw [S.realOperator_def, S.toStronglyContinuousSemigroup_apply])
    exact (h1.add h2).add hIz_cont
  have hz_inner : ∀ t ∈ Ioo s (s + T₀), ∀ k : ℕ,
      ⟪z t, dirichletSineL2 k⟫_ℝ = dirichletEigenvalue k * ⟪w t, dirichletSineL2 k⟫_ℝ := by
    intro t ht k; set φ := dirichletSineL2 k; set lam := dirichletEigenvalue k
    have ht_icc := Ioo_subset_Icc_self ht; have hts_pos : 0 < t - s := sub_pos.mpr ht.1
    have hcomm : ⟪I_z t, φ⟫_ℝ = ∫ τ in s..t, ⟪lapSemigroupOp (t - τ) (f τ - f t), φ⟫_ℝ := by
      rw [real_inner_comm, ← innerSL_apply_apply ℝ,
        ← ContinuousLinearMap.intervalIntegral_comp_comm (innerSL ℝ φ) (hf_int_sub ht)]
      exact intervalIntegral.integral_congr fun τ _ ↦ by rw [innerSL_apply_apply, real_inner_comm]
    have hintegrand_eq : ∀ τ ∈ uIcc s t, ⟪lapSemigroupOp (t - τ) (f τ - f t), φ⟫_ℝ =
        lam * Real.exp (-(t - τ) * lam) * ⟪f τ - f t, φ⟫_ℝ := fun τ hτ ↦ by
      rw [uIcc_of_le ht.1.le] at hτ
      rcases eq_or_lt_of_le hτ.2 with rfl | hτt
      · rw [sub_self, lapSemigroupOp_eq_zero_of_nonpos le_rfl, zero_apply,
          inner_zero_left, sub_self, inner_zero_left, mul_zero]
      · rw [inner_lapSemigroupOp_dirichletSineL2 (sub_pos.mpr hτt), neg_mul]
    have hterm1 : ⟪lapSemigroupOp (t - s) w₀_val, φ⟫_ℝ =
        lam * Real.exp (-(t - s) * lam) * ⟪w₀_val, φ⟫_ℝ := by
      rw [inner_lapSemigroupOp_dirichletSineL2 hts_pos, neg_mul]
    have hterm2 : ⟪f t - S (t - s).toNNReal (f t), φ⟫_ℝ =
        (1 - Real.exp (-(t - s) * lam)) * ⟪f t, φ⟫_ℝ := by
      rw [inner_sub_left, inner_unitIntervalSemigroup_dirichletSineL2,
        Real.coe_toNNReal _ hts_pos.le]; ring
    have hw_inner : ⟪w t, φ⟫_ℝ = Real.exp (-(t - s) * lam) * ⟪w₀_val, φ⟫_ℝ +
        ∫ τ in s..t, Real.exp (-(t - τ) * lam) * ⟪f τ, φ⟫_ℝ := by
      dsimp only [w]
      rw [stateSpaceH1ToH_fst, hfst t ht_icc, value_mildHeatH10 wa₀.fst hf_cont ht_icc,
        inner_mildHeatCurve_dirichletSineL2 w₀_val
          ((hf_cont.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self) ht_icc k]
    have hint_exp : ∫ τ in s..t, lam * Real.exp (-(t - τ) * lam) =
        1 - Real.exp (-(t - s) * lam) := by
      have hd : ∀ τ ∈ uIcc s t, HasDerivAt (fun τ ↦ Real.exp ((τ - t) * lam))
          (lam * Real.exp (-(t - τ) * lam)) τ := fun τ _ ↦
        ((((hasDerivAt_id' τ).sub_const t).mul_const lam).exp).congr_deriv
          (by rw [show (τ - t) * lam = -(t - τ) * lam by ring]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun τ ↦ lam * Real.exp (-(t - τ) * lam)).intervalIntegrable
          s t), sub_self, zero_mul, Real.exp_zero, show (s - t) * lam = -(t - s) * lam by ring]
    have hint_f_ft : IntervalIntegrable
        (fun τ ↦ lam * Real.exp (-(t - τ) * lam) * ⟪f τ, φ⟫_ℝ) volume s t :=
      ((Continuous.continuousOn (by fun_prop)).mul (continuousOn_inner_dirichletSineL2
        (hf_cont.mono (Icc_subset_Icc_right ht_icc.2)) k)).intervalIntegrable_of_Icc ht.1.le
    have hint_ft : IntervalIntegrable
        (fun τ ↦ lam * Real.exp (-(t - τ) * lam) * ⟪f t, φ⟫_ℝ) volume s t :=
      ((by fun_prop : Continuous fun τ ↦ lam * Real.exp (-(t - τ) * lam)).intervalIntegrable
        s t).mul_const _
    have hterm3 : ⟪I_z t, φ⟫_ℝ = lam * (∫ τ in s..t, Real.exp (-(t - τ) * lam) * ⟪f τ, φ⟫_ℝ) -
        (1 - Real.exp (-(t - s) * lam)) * ⟪f t, φ⟫_ℝ := by
      rw [hcomm, intervalIntegral.integral_congr hintegrand_eq]
      simp_rw [inner_sub_left, mul_sub]
      rw [intervalIntegral.integral_sub hint_f_ft hint_ft, intervalIntegral.integral_mul_const,
        hint_exp]
      simp_rw [mul_assoc lam]; rw [intervalIntegral.integral_const_mul lam _]
    dsimp only [z]; rw [inner_add_left, inner_add_left, hterm1, hterm2, hterm3, hw_inner]; ring
  have hwdom : ∀ t ∈ Ioo s (s + T₀),
      w t ∈ (TauCeti.PDE.dirichletLaplacianL2 unitIntervalOpen).domain := fun t ht ↦
    mem_dirichletLaplacianL2_domain_of_summable
      ((summable_inner_dirichletSineL2_sq (z t)).congr fun k ↦ by rw [hz_inner t ht k])
  have hlap_eq : ∀ t (ht : t ∈ Ioo s (s + T₀)),
      TauCeti.PDE.dirichletLaplacianL2 unitIntervalOpen ⟨w t, hwdom t ht⟩ = -z t := fun t ht ↦ by
    refine dirichletSineBasis.repr.injective (lp.ext (funext fun k ↦ ?_))
    rw [dirichletSineBasis_repr_apply, dirichletSineBasis_repr_apply, real_inner_comm,
      real_inner_comm (-z t), inner_dirichletLaplacianL2_dirichletSineL2, inner_neg_left,
      hz_inner t ht k, neg_mul]
  have hw_int_eq : ∀ {t₁ t₂ : ℝ}, t₁ ∈ Ioo s (s + T₀) → t₂ ∈ Ioo s (s + T₀) → t₁ ≤ t₂ →
      w t₂ - w t₁ = ∫ τ in t₁..t₂, (-z τ + f τ) := by
    intro t₁ t₂ ht₁ ht₂ ht₁₂
    have hv_cont : ContinuousOn (fun τ ↦ -z τ + f τ) (Icc t₁ t₂) :=
      (hz_cont.neg.add (hf_cont.mono Ioo_subset_Icc_self)).mono (Icc_subset_Ioo ht₁.1 ht₂.2)
    have hv_int := hv_cont.intervalIntegrable_of_Icc (μ := volume) ht₁₂
    refine dirichletSineBasis.repr.injective (lp.ext (funext fun k ↦ ?_))
    rw [dirichletSineBasis_repr_apply, dirichletSineBasis_repr_apply,
      real_inner_comm (w t₂ - w t₁), ← innerSL_apply_apply ℝ (dirichletSineL2 k),
      ← ContinuousLinearMap.intervalIntegral_comp_comm (innerSL ℝ (dirichletSineL2 k)) hv_int]
    set φ := dirichletSineL2 k; set lam := dirichletEigenvalue k
    have hfk_cont : ContinuousOn (fun τ ↦ Real.exp (τ * lam) * ⟪f τ, φ⟫_ℝ) (Icc s (s + T₀)) :=
      (Continuous.continuousOn (by fun_prop)).mul (continuousOn_inner_dirichletSineL2 hf_cont k)
    let E : ℝ → ℝ := fun t ↦ Real.exp (-t * lam)
    let G_k : ℝ → ℝ := fun t ↦ Real.exp (s * lam) * ⟪w₀_val, φ⟫_ℝ +
      ∫ τ in s..t, Real.exp (τ * lam) * ⟪f τ, φ⟫_ℝ
    have hwk_eq : ∀ t ∈ Icc s (s + T₀), ⟪w t, φ⟫_ℝ = E t * G_k t := fun t ht ↦ by
      dsimp only [w, E, G_k]
      rw [stateSpaceH1ToH_fst, hfst t ht, value_mildHeatH10 wa₀.fst hf_cont ht,
        inner_mildHeatCurve_dirichletSineL2 w₀_val
          ((hf_cont.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self) ht k]
      have hmul_int : ∫ τ in s..t, Real.exp (-(t - τ) * lam) * ⟪f τ, φ⟫_ℝ =
          Real.exp (-t * lam) * ∫ τ in s..t, Real.exp (τ * lam) * ⟪f τ, φ⟫_ℝ := by
        rw [← intervalIntegral.integral_const_mul (Real.exp (-t * lam)) _]
        exact intervalIntegral.integral_congr fun τ _ ↦ by
          rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [hmul_int, mul_add, ← mul_assoc, ← Real.exp_add,
        show -t * lam + s * lam = -(t - s) * lam by ring]
    have hEG_deriv : ∀ τ ∈ Ioo s (s + T₀),
        HasDerivAt (fun t ↦ E t * G_k t) (⟪-z τ + f τ, φ⟫_ℝ) τ := fun τ hτ ↦ by
      have hE_d : HasDerivAt E (-lam * E τ) τ :=
        (((hasDerivAt_id' τ).neg.mul_const lam).exp).congr_deriv
          (by simp only [E, Pi.neg_apply]; ring)
      have hG_d : HasDerivAt G_k (Real.exp (τ * lam) * ⟪f τ, φ⟫_ℝ) τ :=
        (intervalIntegral.integral_hasDerivAt_right
          ((hfk_cont.mono (Icc_subset_Icc_right hτ.2.le)).intervalIntegrable_of_Icc hτ.1.le)
          ((hfk_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo τ hτ)
          (hfk_cont.continuousAt
            (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hτ) Ioo_subset_Icc_self))).const_add _
      refine (hE_d.mul hG_d).congr_deriv ?_
      have h1 : E τ * (Real.exp (τ * lam) * ⟪f τ, φ⟫_ℝ) = ⟪f τ, φ⟫_ℝ := by
        dsimp only [E]; rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero,
          one_mul]
      have h2 : (-lam * E τ) * G_k τ = -lam * ⟪w τ, φ⟫_ℝ := by
        rw [hwk_eq τ (Ioo_subset_Icc_self hτ)]; ring
      rw [h1, h2, inner_add_left, inner_neg_left, hz_inner τ hτ k]; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ hτ ↦ hEG_deriv τ ((uIcc_of_le ht₁₂ ▸ Icc_subset_Ioo ht₁.1 ht₂.2) hτ))
      (ContinuousOn.intervalIntegrable_of_Icc ht₁₂ (continuousOn_inner_dirichletSineL2 hv_cont k))
    rw [← hwk_eq t₁ (Ioo_subset_Icc_self ht₁), ← hwk_eq t₂ (Ioo_subset_Icc_self ht₂),
      ← inner_sub_left] at hftc
    exact hftc.symm.trans (intervalIntegral.integral_congr fun τ _ ↦ by
      rw [innerSL_apply_apply, real_inner_comm])
  have hw_deriv : ∀ t ∈ Ioo s (s + T₀), HasDerivAt w (-z t + f t) t := fun t ht ↦ by
    have ht₁ : (s + t) / 2 ∈ Ioo s (s + T₀) := ⟨by linarith [ht.1], by linarith [ht.1, ht.2]⟩
    set t₁ := (s + t) / 2; have ht₁t : t₁ < t := by dsimp only [t₁]; linarith [ht.1]
    have hv_cont := hz_cont.neg.add (hf_cont.mono Ioo_subset_Icc_self)
    have hprim := (intervalIntegral.integral_hasDerivAt_right
      ((hv_cont.mono (Icc_subset_Ioo ht₁.1 ht.2)).intervalIntegrable_of_Icc ht₁t.le)
      (hv_cont.stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hv_cont.continuousAt (isOpen_Ioo.mem_nhds ht))).const_add (w t₁)
    refine hprim.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds (show t ∈ Ioo t₁ (s + T₀) from ⟨ht₁t, ht.2⟩)] with r hr
    simp only [Pi.add_apply, Pi.neg_apply]
    rw [← hw_int_eq ht₁ ⟨ht₁.1.trans hr.1, hr.2⟩ hr.1.le]; abel
  have ha_deriv : ∀ t ∈ Ioo s (s + T₀), HasDerivAt (fun τ ↦ (wa₁ τ).snd) (g_a t) t := fun t ht ↦ by
    have hprim := (intervalIntegral.integral_hasDerivAt_right
      ((hga_cont.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
      ((hga_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hga_cont.continuousAt
        (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self))).const_add wa₀.snd
    exact hprim.congr_of_eventuallyEq (Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht)
      fun r hr ↦ hsnd r (Ioo_subset_Icc_self hr))
  have hw_c1 := contDiffOn_one_Ioo_of_hasDerivAt
    (hz_cont.neg.add (hf_cont.mono Ioo_subset_Icc_self)) hw_deriv
  have ha_c1 := contDiffOn_one_Ioo_of_hasDerivAt (hga_cont.mono Ioo_subset_Icc_self) ha_deriv
  have hwa_c1 :
      ContDiffOn ℝ 1 (fun t ↦ stateSpaceH1ToH (wa₁ t)) (openHorizon s (ENNReal.ofReal T₀)) := by
    rw [openHorizon_ofReal s hT₀]
    let eqvH := WithLp.prodContinuousLinearEquiv 1 ℝ UnitIntervalL2 ℝ
    exact (eqvH.symm.contDiff.comp_contDiffOn (hw_c1.prodMk ha_c1)).congr fun t _ ↦ eqvH.injective
      (by dsimp only [Function.comp_apply]; rw [eqvH.apply_symm_apply]
          exact Prod.ext rfl (stateSpaceH1ToH_snd (wa₁ t)))
  refine (isControlledStrongSolOn_def s (ENNReal.ofReal T₀) wa₀ G wa₁).mpr
    ⟨hwa₁_init, hwa₁_cont.mono (by rw [halfOpenHorizon_ofReal s hT₀]; exact Ico_subset_Icc_self),
      hwa_c1, fun t ht ↦ hwdom t (by rwa [openHorizon_ofReal s hT₀] at ht), fun t ht ↦ ?_⟩
  have ht_ioo : t ∈ Ioo s (s + T₀) := by rwa [openHorizon_ofReal s hT₀] at ht
  refine ⟨?_, ?_⟩
  · rw [show (fun τ ↦ (stateSpaceH1ToH (wa₁ τ)).fst) = w from rfl, (hw_deriv t ht_ioo).deriv,
      hlap_eq t ht_ioo, sub_neg_eq_add, neg_add_cancel_comm]
    dsimp only [f]; rw [shiftedNonlin_def]
  · rw [(ha_deriv t ht_ioo).deriv]; dsimp only [g_a, odeRhs]; rw [stateSpaceH1ToH_snd]

/-! ### Section 4: Strong-to-Mild Bridge, Uniqueness, and Maximal Continuation (Lemma 2.1) -/

private lemma mem_halfOpenHorizon_iff {s : ℝ} {T : ℝ≥0∞} (hT : 0 < T) {t : ℝ} :
    t ∈ halfOpenHorizon s T ↔ s ≤ t ∧ ENNReal.ofReal (t - s) < T := by
  rcases eq_top_or_lt_top T with rfl | hT_lt
  · simp [halfOpenHorizon_top, ENNReal.ofReal_lt_top]
  · have hp : 0 < T.toReal := ENNReal.toReal_pos hT.ne' hT_lt.ne
    rw [← ENNReal.ofReal_toReal hT_lt.ne, halfOpenHorizon_ofReal s hp, mem_Ico,
      ENNReal.ofReal_lt_ofReal_iff hp]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma mem_openHorizon_iff {s : ℝ} {T : ℝ≥0∞} (hT : 0 < T) {t : ℝ} :
    t ∈ openHorizon s T ↔ s < t ∧ ENNReal.ofReal (t - s) < T := by
  rcases eq_top_or_lt_top T with rfl | hT_lt
  · simp [openHorizon_top, ENNReal.ofReal_lt_top]
  · have hp : 0 < T.toReal := ENNReal.toReal_pos hT.ne' hT_lt.ne
    rw [← ENNReal.ofReal_toReal hT_lt.ne, openHorizon_ofReal s hp, mem_Ioo,
      ENNReal.ofReal_lt_ofReal_iff hp]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma halfOpenHorizon_mono {s : ℝ} {T₁ T₂ : ℝ≥0∞} (hT₁ : 0 < T₁) (h₁₂ : T₁ ≤ T₂) :
    halfOpenHorizon s T₁ ⊆ halfOpenHorizon s T₂ := fun _ ht ↦
  (mem_halfOpenHorizon_iff (hT₁.trans_le h₁₂)).mpr
    ⟨((mem_halfOpenHorizon_iff hT₁).mp ht).1, ((mem_halfOpenHorizon_iff hT₁).mp ht).2.trans_le h₁₂⟩

private lemma openHorizon_mono {s : ℝ} {T₁ T₂ : ℝ≥0∞} (hT₁ : 0 < T₁) (h₁₂ : T₁ ≤ T₂) :
    openHorizon s T₁ ⊆ openHorizon s T₂ := fun _ ht ↦
  (mem_openHorizon_iff (hT₁.trans_le h₁₂)).mpr
    ⟨((mem_openHorizon_iff hT₁).mp ht).1, ((mem_openHorizon_iff hT₁).mp ht).2.trans_le h₁₂⟩

private lemma Icc_subset_halfOpenHorizon {s T : ℝ} {T_H : ℝ≥0∞} (_hsT : s ≤ T)
    (hT_lt : ENNReal.ofReal (T - s) < T_H) : Icc s T ⊆ halfOpenHorizon s T_H := fun _ ht ↦
  (mem_halfOpenHorizon_iff (lt_of_le_of_lt bot_le hT_lt)).mpr
    ⟨ht.1, (ENNReal.ofReal_le_ofReal (sub_le_sub_right ht.2 s)).trans_lt hT_lt⟩

private lemma Ioo_subset_openHorizon {s T : ℝ} {T_H : ℝ≥0∞}
    (hT_lt : ENNReal.ofReal (T - s) < T_H) : Ioo s T ⊆ openHorizon s T_H := fun _ ht ↦
  (mem_openHorizon_iff (lt_of_le_of_lt bot_le hT_lt)).mpr
    ⟨ht.1, (ENNReal.ofReal_le_ofReal (sub_le_sub_right ht.2.le s)).trans_lt hT_lt⟩

/-- Restriction of a strong solution `IsControlledStrongSolOn s T₂ wa₀ G wa₁` to a subhorizon
`0 < T₁ ≤ T₂`. -/
theorem IsControlledStrongSolOn.mono {s : ℝ} {T₁ T₂ : ℝ≥0∞} (hT₁ : 0 < T₁) (h₁₂ : T₁ ≤ T₂)
    {wa₀ : StateSpaceH1} {G : StateSpaceH → ℝ} {wa₁ : ℝ → StateSpaceH1}
    (hsol : IsControlledStrongSolOn s T₂ wa₀ G wa₁) :
    IsControlledStrongSolOn s T₁ wa₀ G wa₁ := by
  obtain ⟨hinit, hcont, hc1, hwdom, hpde⟩ := (isControlledStrongSolOn_def _ _ _ _ _).mp hsol
  exact (isControlledStrongSolOn_def _ _ _ _ _).mpr ⟨hinit,
    hcont.mono (halfOpenHorizon_mono hT₁ h₁₂), hc1.mono (openHorizon_mono hT₁ h₁₂),
    fun t ht ↦ hwdom t (openHorizon_mono hT₁ h₁₂ ht),
    fun t ht ↦ hpde t (openHorizon_mono hT₁ h₁₂ ht)⟩

/-- Every strong solution `IsControlledStrongSolOn s T_H wa₀ G wa₁` with continuous feedback `G`
is a shifted mild solution `IsShiftedMildSolOn` on `[s, T]` for every `s ≤ T` with
`ENNReal.ofReal (T - s) < T_H`. -/
theorem IsControlledStrongSolOn.isShiftedMildSolOn
    {s T : ℝ} {T_H : ℝ≥0∞} {wa₀ : StateSpaceH1} {G : StateSpaceH → ℝ}
    {wa₁ : ℝ → StateSpaceH1} (hG : Continuous G) (hsT : s ≤ T)
    (hT_lt : ENNReal.ofReal (T - s) < T_H)
    (hsol : IsControlledStrongSolOn s T_H wa₀ G wa₁) :
    IsShiftedMildSolOn s T (stateSpaceH1ToH wa₀)
      (fun τ ↦ G (stateSpaceH1ToH (wa₁ τ))) (fun t ↦ stateSpaceH1ToH (wa₁ t)) := by
  obtain ⟨hinit, hcont, hc1, hwdom, hpde⟩ := (isControlledStrongSolOn_def _ _ _ _ _).mp hsol
  have hsub_ioo : Ioo s T ⊆ openHorizon s T_H := Ioo_subset_openHorizon hT_lt
  have hcont_Icc : ContinuousOn wa₁ (Icc s T) := hcont.mono (Icc_subset_halfOpenHorizon hsT hT_lt)
  have hH_cont := stateSpaceH1ToH.continuous.comp_continuousOn hcont_Icc
  have hu_cont := hG.comp_continuousOn hH_cont
  have ha_cont : ContinuousOn (fun t ↦ (wa₁ t).snd) (Icc s T) := continuous_snd.comp_continuousOn
    ((WithLp.prodContinuousLinearEquiv 1 ℝ UnitIntervalH10 ℝ).continuous.comp_continuousOn
      hcont_Icc)
  have hga_cont : ContinuousOn (fun τ ↦ (1 - Real.pi ^ 2 / 4) * (wa₁ τ).snd +
      G (stateSpaceH1ToH (wa₁ τ))) (Icc s T) := (continuousOn_const.mul ha_cont).add hu_cont
  have hdiff_H : ∀ τ ∈ Ioo s T, DifferentiableAt ℝ (fun r ↦ stateSpaceH1ToH (wa₁ r)) τ :=
    fun τ hτ ↦ ((hc1.mono hsub_ioo).differentiableOn one_ne_zero).differentiableAt
      (isOpen_Ioo.mem_nhds hτ)
  let eqvH := WithLp.prodContinuousLinearEquiv 1 ℝ UnitIntervalL2 ℝ
  let projSnd : StateSpaceH →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ UnitIntervalL2 ℝ).comp eqvH.toContinuousLinearMap
  let projFst : StateSpaceH →L[ℝ] UnitIntervalL2 :=
    (ContinuousLinearMap.fst ℝ UnitIntervalL2 ℝ).comp eqvH.toContinuousLinearMap
  have ha_eq : ∀ t ∈ Icc s T, (stateSpaceH1ToH (wa₁ t)).snd = (stateSpaceH1ToH wa₀).snd +
      ∫ τ in s..t, ((1 - Real.pi ^ 2 / 4) * (stateSpaceH1ToH (wa₁ τ)).snd +
        G (stateSpaceH1ToH (wa₁ τ))) := by
    intro t ht; simp_rw [stateSpaceH1ToH_snd]
    have hderiv : ∀ τ ∈ Ioo s t, HasDerivAt (fun r ↦ (wa₁ r).snd)
        ((1 - Real.pi ^ 2 / 4) * (wa₁ τ).snd + G (stateSpaceH1ToH (wa₁ τ))) τ := fun τ hτ ↦ by
      have hτ_ioo : τ ∈ Ioo s T := ⟨hτ.1, hτ.2.trans_le ht.2⟩
      have hd_τ : DifferentiableAt ℝ (fun r ↦ (wa₁ r).snd) τ :=
        (projSnd.differentiableAt.comp τ (hdiff_H τ hτ_ioo)).congr_of_eventuallyEq
          (Eventually.of_forall fun r ↦ by dsimp only [projSnd, eqvH]; simp)
      have hode := (hpde τ (hsub_ioo hτ_ioo)).2
      rw [stateSpaceH1ToH_snd] at hode; exact hode ▸ hd_τ.hasDerivAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (ha_cont.mono (Icc_subset_Icc_right ht.2)) hderiv
      ((hga_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
    rw [hinit] at hftc; linarith
  let w : ℝ → UnitIntervalL2 := fun t ↦ (stateSpaceH1ToH (wa₁ t)).fst
  let fw : ℝ → UnitIntervalL2 := fun τ ↦ (stateSpaceH1ToH (wa₁ τ)).fst -
    boundaryLiftOp (G (stateSpaceH1ToH (wa₁ τ))) -
    cubicNemytskiiL2 (boundaryLiftOp (stateSpaceH1ToH (wa₁ τ)).snd + (stateSpaceH1ToH (wa₁ τ)).fst)
  have hw_cont : ContinuousOn w (Icc s T) :=
    continuous_fst.comp_continuousOn (eqvH.continuous.comp_continuousOn hH_cont)
  have hfw_cont : ContinuousOn fw (Icc s T) := by
    rw [show fw = fun τ ↦ shiftedNonlin G (wa₁ τ) from
      funext fun τ ↦ (shiftedNonlin_def G (wa₁ τ)).symm]
    exact (continuous_shiftedNonlin hG).comp_continuousOn hcont_Icc
  have hfw_int : IntegrableOn fw (Ioo s T) :=
    (hfw_cont.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self
  have hmild_eq : ∀ t ∈ Icc s T, w t = mildHeatCurve s (stateSpaceH1ToH wa₀).fst fw t := by
    intro t ht; refine dirichletSineBasis.repr.injective (lp.ext (funext fun k ↦ ?_))
    rw [dirichletSineBasis_repr_apply, dirichletSineBasis_repr_apply, real_inner_comm (w t),
      real_inner_comm (mildHeatCurve s _ fw t),
      inner_mildHeatCurve_dirichletSineL2 (stateSpaceH1ToH wa₀).fst hfw_int ht k]
    set φ := dirichletSineL2 k; set lam := dirichletEigenvalue k
    let ψ : ℝ → ℝ := fun τ ↦ Real.exp (τ * lam) * ⟪w τ, φ⟫_ℝ
    have hψ_cont : ContinuousOn ψ (Icc s t) := (Continuous.continuousOn (by fun_prop)).mul
      (continuousOn_inner_dirichletSineL2 (hw_cont.mono (Icc_subset_Icc_right ht.2)) k)
    have hψ_deriv : ∀ τ ∈ Ioo s t, HasDerivAt ψ (Real.exp (τ * lam) * ⟪fw τ, φ⟫_ℝ) τ :=
      fun τ hτ ↦ by
        have hτ_ioo : τ ∈ Ioo s T := ⟨hτ.1, hτ.2.trans_le ht.2⟩
        have hw_diff : DifferentiableAt ℝ w τ :=
          (projFst.differentiableAt.comp τ (hdiff_H τ hτ_ioo)).congr_of_eventuallyEq
            (Eventually.of_forall fun r ↦ by dsimp only [w, projFst, eqvH]; rfl)
        have hwk_deriv : HasDerivAt (fun r ↦ ⟪w r, φ⟫_ℝ) ⟪deriv w τ, φ⟫_ℝ τ := by
          rw [show (fun r ↦ ⟪w r, φ⟫_ℝ) = (innerSL ℝ φ) ∘ w from
            funext fun r ↦ by rw [Function.comp_apply, innerSL_apply_apply, real_inner_comm]]
          exact ((innerSL ℝ φ).hasFDerivAt.comp_hasDerivAt τ hw_diff.hasDerivAt).congr_deriv
            (by rw [innerSL_apply_apply, real_inner_comm])
        have hexp_deriv : HasDerivAt (fun r ↦ Real.exp (r * lam)) (lam * Real.exp (τ * lam)) τ :=
          (((hasDerivAt_id' τ).mul_const lam).exp).congr_deriv (by ring)
        refine (hexp_deriv.mul hwk_deriv).congr_deriv ?_
        have hlap := (hpde τ (hsub_ioo hτ_ioo)).1
        have hdw_eq : deriv w τ = fw τ + TauCeti.PDE.dirichletLaplacianL2 unitIntervalOpen
            ⟨w τ, hwdom τ (hsub_ioo hτ_ioo)⟩ := by
          dsimp only [w, fw] at *; exact eq_add_of_sub_eq hlap
        rw [hdw_eq, inner_add_left,
          inner_dirichletLaplacianL2_dirichletSineL2 (hwdom τ (hsub_ioo hτ_ioo)) k]; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hψ_cont hψ_deriv
      (((Continuous.continuousOn (by fun_prop)).mul
        (continuousOn_inner_dirichletSineL2 (hfw_cont.mono (Icc_subset_Icc_right ht.2))
          k)).intervalIntegrable_of_Icc ht.1)
    dsimp only [ψ] at hftc
    rw [show w s = (stateSpaceH1ToH wa₀).fst by dsimp only [w]; rw [hinit]] at hftc
    have hmul := congrArg (Real.exp (-t * lam) * ·) hftc
    have hint_mul : Real.exp (-t * lam) * ∫ τ in s..t, Real.exp (τ * lam) * ⟪fw τ, φ⟫_ℝ =
        ∫ τ in s..t, Real.exp (-(t - τ) * lam) * ⟪fw τ, φ⟫_ℝ := by
      rw [← intervalIntegral.integral_const_mul (Real.exp (-t * lam)) _]
      exact intervalIntegral.integral_congr fun τ _ ↦ by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hint_mul, mul_sub, ← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero,
      one_mul, ← mul_assoc, ← Real.exp_add, show -(t * lam) + s * lam = -(t - s) * lam by ring]
      at hmul
    linarith
  refine (isShiftedMildSolOn_def _ _ _ _ _).mpr ⟨hH_cont, hu_cont.intervalIntegrable_of_Icc hsT,
    ha_eq, (isDirichletHeatMildSolOn_def _ _ _ _ _).mpr
      ⟨hw_cont, fun t ht ↦ (hmild_eq t ht).trans (mildHeatCurve_def _ _ _ _), ?_⟩⟩
  have hfst_cont : ContinuousOn (fun t ↦ (wa₁ t).fst) (Icc s T) :=
    continuous_fst.comp_continuousOn
      ((WithLp.prodContinuousLinearEquiv 1 ℝ UnitIntervalH10 ℝ).continuous.comp_continuousOn
        hcont_Icc)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hfst_cont
  have : IsFiniteMeasure (volume.restrict (Ioo s T)) := ⟨by simp [Real.volume_Ioo]⟩
  exact ⟨fun t ↦ (wa₁ t).fst, MemLp.of_bound ((hfst_cont.aestronglyMeasurable
    measurableSet_Icc).mono_measure (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)) M
    (ae_restrict_of_forall_mem measurableSet_Ioo fun τ hτ ↦ hM τ (Ioo_subset_Icc_self hτ)),
    Eventually.of_forall fun t ↦ (stateSpaceH1ToH_fst _).symm⟩

/-- Uniqueness of strong solutions on `halfOpenHorizon s (min T₁ T₂)` under a Lipschitz feedback
`G : StateSpaceH → ℝ`. -/
theorem eqOn_controlledStrongSolOn_of_lip {s : ℝ} {T₁ T₂ : ℝ≥0∞}
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) {L : ℝ} (hL : 0 ≤ L) (G : StateSpaceH → ℝ)
    (hG_lip : ∀ x y : StateSpaceH, |G x - G y| ≤ L * ‖x - y‖)
    {wa₀ : StateSpaceH1} {wa₁ wa₂ : ℝ → StateSpaceH1}
    (hsol₁ : IsControlledStrongSolOn s T₁ wa₀ G wa₁)
    (hsol₂ : IsControlledStrongSolOn s T₂ wa₀ G wa₂) :
    Set.EqOn wa₁ wa₂ (halfOpenHorizon s (min T₁ T₂)) := by
  have hG_cont : Continuous G := (LipschitzWith.of_dist_le_mul (K := ⟨L, hL⟩) fun x y ↦ by
    rw [Real.dist_eq, dist_eq_norm]; exact hG_lip x y).continuous
  intro t ht; obtain ⟨hst, hlt⟩ := (mem_halfOpenHorizon_iff (lt_min hT₁ hT₂)).mp ht
  exact stateSpaceH1ToH_injective (eqOn_shiftedMildSolOn_lipschitzFeedback hst hL G hG_lip
    (hsol₁.isShiftedMildSolOn hG_cont hst (lt_of_lt_of_le hlt (min_le_left _ _)))
    (hsol₂.isShiftedMildSolOn hG_cont hst (lt_of_lt_of_le hlt (min_le_right _ _)))
    (right_mem_Icc.mpr hst))

/-- Uniqueness of strong solutions on `halfOpenHorizon s (min T₁ T₂)` for a continuous linear
feedback `G : StateSpaceH →L[ℝ] ℝ`. -/
theorem eqOn_controlledStrongSolOn {s : ℝ} {T₁ T₂ : ℝ≥0∞}
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (G : StateSpaceH →L[ℝ] ℝ)
    {wa₀ : StateSpaceH1} {wa₁ wa₂ : ℝ → StateSpaceH1}
    (hsol₁ : IsControlledStrongSolOn s T₁ wa₀ G wa₁)
    (hsol₂ : IsControlledStrongSolOn s T₂ wa₀ G wa₂) :
    Set.EqOn wa₁ wa₂ (halfOpenHorizon s (min T₁ T₂)) :=
  eqOn_controlledStrongSolOn_of_lip hT₁ hT₂ (norm_nonneg G) G
    (fun x y ↦ by rw [← Real.norm_eq_abs, ← map_sub]; exact G.le_opNorm _) hsol₁ hsol₂

private lemma exists_local_controlledStrongSolOn_of_norm_le {r : ℝ} (hr : 0 < r)
    (G : StateSpaceH →L[ℝ] ℝ) (s : ℝ) {wa₀ : StateSpaceH1} (hwa₀ : ‖wa₀‖ ≤ r) :
    ∃ wa₁ : ℝ → StateSpaceH1,
      IsControlledStrongSolOn s (ENNReal.ofReal (localStepHorizon G r)) wa₀ G wa₁ := by
  have hT₀ := localStepHorizon_pos G r
  obtain ⟨wa₁, hcont, hinit, hbd, hfst, hsnd⟩ := exists_local_h1_mild_fixedPoint hr G s hwa₀
  obtain ⟨_, hCf, hf_holder⟩ := holder_half_time_bounds hT₀ (by positivity) G hcont.continuousOn
    hbd hfst hsnd
  exact ⟨wa₁, strongSol_of_local_fixedPoint hT₀ hCf G hcont.continuousOn hinit hfst hsnd hf_holder⟩

/-- **Local strong well-posedness in `\mathcal{H}^1`**: for any continuous linear feedback
`G : \mathcal{H} →L[ℝ] ℝ`, initial time `s`, and `wa₀ ∈ \mathcal{H}^1`, there exists `T₀ > 0`
and a unique strong solution `wa₁` on `[s, s + T₀)`. -/
theorem existsUnique_local_controlledStrongSolOn (G : StateSpaceH →L[ℝ] ℝ)
    (s : ℝ) (wa₀ : StateSpaceH1) :
    ∃ T₀ > (0 : ℝ), ∃ wa₁ : ℝ → StateSpaceH1,
      IsControlledStrongSolOn s (ENNReal.ofReal T₀) wa₀ G wa₁ ∧
      ∀ (T' : ℝ≥0∞), 0 < T' → ∀ (wa' : ℝ → StateSpaceH1),
        IsControlledStrongSolOn s T' wa₀ G wa' →
        Set.EqOn wa' wa₁ (halfOpenHorizon s (min T' (ENNReal.ofReal T₀))) := by
  set r : ℝ := ‖wa₀‖ + 1; have hT₀ := localStepHorizon_pos G r
  obtain ⟨wa₁, hsol⟩ := exists_local_controlledStrongSolOn_of_norm_le (by positivity) G s
    (by linarith : ‖wa₀‖ ≤ r)
  exact ⟨localStepHorizon G r, hT₀, wa₁, hsol, fun T' hT' wa' hsol' ↦
    eqOn_controlledStrongSolOn hT' (ENNReal.ofReal_pos.mpr hT₀) G hsol' hsol⟩

private lemma deriv_eq_of_eventuallyEq {wa wa' : ℝ → StateSpaceH1} {τ : ℝ}
    (hev : wa =ᶠ[𝓝 τ] wa') :
    deriv (fun x ↦ (stateSpaceH1ToH (wa x)).fst) τ =
      deriv (fun x ↦ (stateSpaceH1ToH (wa' x)).fst) τ ∧
    deriv (fun x ↦ (wa x).snd) τ = deriv (fun x ↦ (wa' x).snd) τ :=
  ⟨Filter.EventuallyEq.deriv_eq
      (hev.mono fun _ hx ↦ congrArg (fun z ↦ (stateSpaceH1ToH z).fst) hx),
    Filter.EventuallyEq.deriv_eq (hev.mono fun _ hx ↦ congrArg (fun z ↦ z.snd) hx)⟩

private lemma IsControlledStrongSolOn.shift {s d₁ t₁ : ℝ} (hd₁ : 0 < d₁)
    {wa₀ : StateSpaceH1} {G : StateSpaceH → ℝ} {wa₁ : ℝ → StateSpaceH1}
    (ht₁ : t₁ ∈ Ioo s (s + d₁))
    (hsol : IsControlledStrongSolOn s (ENNReal.ofReal d₁) wa₀ G wa₁) :
    IsControlledStrongSolOn t₁ (ENNReal.ofReal (s + d₁ - t₁)) (wa₁ t₁) G wa₁ := by
  have hd' : 0 < s + d₁ - t₁ := sub_pos.mpr ht₁.2
  have hadd : t₁ + (s + d₁ - t₁) = s + d₁ := by ring
  obtain ⟨_, hcont, hc1, hwdom, hpde⟩ := (isControlledStrongSolOn_def _ _ _ _ _).mp hsol
  rw [halfOpenHorizon_ofReal s hd₁] at hcont; rw [openHorizon_ofReal s hd₁] at hc1
  refine (isControlledStrongSolOn_def _ _ _ _ _).mpr ⟨rfl,
    by rw [halfOpenHorizon_ofReal t₁ hd', hadd]; exact hcont.mono (Ico_subset_Ico_left ht₁.1.le),
    by rw [openHorizon_ofReal t₁ hd', hadd]; exact hc1.mono (Ioo_subset_Ioo_left ht₁.1.le),
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [openHorizon_ofReal t₁ hd', hadd] at ht
    exact hwdom t (by rw [openHorizon_ofReal s hd₁]; exact ⟨ht₁.1.trans ht.1, ht.2⟩)
  · rw [openHorizon_ofReal t₁ hd', hadd] at ht
    exact hpde t (by rw [openHorizon_ofReal s hd₁]; exact ⟨ht₁.1.trans ht.1, ht.2⟩)

private lemma IsControlledStrongSolOn.glue {s d₁ d₂ t₁ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (G : StateSpaceH →L[ℝ] ℝ) {wa₀ : StateSpaceH1} {wa₁ wa₂ : ℝ → StateSpaceH1}
    (ht₁ : t₁ ∈ Ioo s (s + d₁))
    (hsol₁ : IsControlledStrongSolOn s (ENNReal.ofReal d₁) wa₀ G wa₁)
    (hsol₂ : IsControlledStrongSolOn t₁ (ENNReal.ofReal d₂) (wa₁ t₁) G wa₂) :
    IsControlledStrongSolOn s (ENNReal.ofReal (t₁ - s + d₂)) wa₀ G
      (fun τ ↦ if τ ≤ t₁ then wa₁ τ else wa₂ τ) := by
  let wa : ℝ → StateSpaceH1 := fun τ ↦ if τ ≤ t₁ then wa₁ τ else wa₂ τ
  have hd : 0 < t₁ - s + d₂ := by linarith [ht₁.1]
  have hadd : s + (t₁ - s + d₂) = t₁ + d₂ := by ring
  have hd' : 0 < s + d₁ - t₁ := sub_pos.mpr ht₁.2
  have huniq := eqOn_controlledStrongSolOn (ENNReal.ofReal_pos.mpr hd')
    (ENNReal.ofReal_pos.mpr hd₂) G (hsol₁.shift hd₁ ht₁) hsol₂
  set u := min (s + d₁) (t₁ + d₂); set m := (t₁ + u) / 2
  have hm_lt : t₁ < m ∧ m < u := by
    have hlt := lt_min ht₁.2 (by linarith : t₁ < t₁ + d₂)
    dsimp only [m, u]; exact ⟨by linarith, by linarith⟩
  have hm_lt1 : m < s + d₁ := hm_lt.2.trans_le (min_le_left _ _)
  have hm_lt2 : m < t₁ + d₂ := hm_lt.2.trans_le (min_le_right _ _)
  have hwa_eq1 : Set.EqOn wa wa₁ (Ico s m) := fun τ hτ ↦ by
    dsimp only [wa]; split_ifs with hle
    · rfl
    · refine (huniq ((mem_halfOpenHorizon_iff (lt_min (ENNReal.ofReal_pos.mpr hd')
        (ENNReal.ofReal_pos.mpr hd₂))).mpr ⟨(not_le.mp hle).le, lt_min
          ((ENNReal.ofReal_lt_ofReal_iff hd').mpr (by linarith [hτ.2, hm_lt1]))
          ((ENNReal.ofReal_lt_ofReal_iff hd₂).mpr (by linarith [hτ.2, hm_lt2]))⟩)).symm
  have hwa_eq2 : Set.EqOn wa wa₂ (Ioo t₁ (t₁ + d₂)) := fun τ hτ ↦ by
    dsimp only [wa]; split_ifs <;> [linarith [hτ.1]; rfl]
  obtain ⟨hinit₁, hcont₁, hc1₁, hwdom₁, hpde₁⟩ := (isControlledStrongSolOn_def _ _ _ _ _).mp hsol₁
  obtain ⟨_, hcont₂, hc1₂, hwdom₂, hpde₂⟩ := (isControlledStrongSolOn_def _ _ _ _ _).mp hsol₂
  rw [halfOpenHorizon_ofReal s hd₁] at hcont₁; rw [openHorizon_ofReal s hd₁] at hc1₁
  rw [halfOpenHorizon_ofReal t₁ hd₂] at hcont₂; rw [openHorizon_ofReal t₁ hd₂] at hc1₂
  have hinit : wa s = wa₀ := by dsimp only [wa]; split_ifs <;> [exact hinit₁; linarith [ht₁.1]]
  have hcont : ContinuousOn wa (halfOpenHorizon s (ENNReal.ofReal (t₁ - s + d₂))) := by
    rw [halfOpenHorizon_ofReal s hd, hadd]; intro τ hτ
    rcases lt_or_ge τ m with hτm | hmτ
    · have hinter : Ico s (t₁ + d₂) ∩ Iio m = Ico s m := by
        ext x; exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans hm_lt2⟩, h.2⟩⟩
      have hcw := ((hcont₁.mono (Ico_subset_Ico_right hm_lt1.le)).congr hwa_eq1) τ ⟨hτ.1, hτm⟩
      rw [← hinter] at hcw
      exact (continuousWithinAt_inter' (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hτm))).mp hcw
    · exact (((hcont₂.mono Ioo_subset_Ico_self).congr hwa_eq2).continuousAt
        (isOpen_Ioo.mem_nhds ⟨hm_lt.1.trans_le hmτ, hτ.2⟩)).continuousWithinAt
  have hc1_left := (hc1₁.mono (Ioo_subset_Ioo_right hm_lt1.le)).congr
    fun x hx ↦ congrArg stateSpaceH1ToH (hwa_eq1 (Ioo_subset_Ico_self hx))
  have hc1_right := hc1₂.congr fun x hx ↦ congrArg stateSpaceH1ToH (hwa_eq2 hx)
  have hc1 : ContDiffOn ℝ 1 (fun τ ↦ stateSpaceH1ToH (wa τ))
      (openHorizon s (ENNReal.ofReal (t₁ - s + d₂))) := by
    rw [openHorizon_ofReal s hd, hadd]; intro τ hτ
    rcases lt_or_ge τ m with hτm | hmτ
    · exact (hc1_left.contDiffAt (isOpen_Ioo.mem_nhds ⟨hτ.1, hτm⟩)).contDiffWithinAt
    · exact (hc1_right.contDiffAt
        (isOpen_Ioo.mem_nhds ⟨hm_lt.1.trans_le hmτ, hτ.2⟩)).contDiffWithinAt
  have hwdom : ∀ τ ∈ openHorizon s (ENNReal.ofReal (t₁ - s + d₂)),
      (stateSpaceH1ToH (wa τ)).fst ∈
        (TauCeti.PDE.dirichletLaplacianL2 unitIntervalOpen).domain := by
    intro τ hτ; rw [openHorizon_ofReal s hd, hadd] at hτ
    rcases lt_or_ge τ m with hτm | hmτ
    · rw [hwa_eq1 (Ioo_subset_Ico_self ⟨hτ.1, hτm⟩)]
      exact hwdom₁ τ (by rw [openHorizon_ofReal s hd₁]; exact ⟨hτ.1, hτm.trans hm_lt1⟩)
    · rw [hwa_eq2 ⟨hm_lt.1.trans_le hmτ, hτ.2⟩]
      exact hwdom₂ τ (by rw [openHorizon_ofReal t₁ hd₂]; exact ⟨hm_lt.1.trans_le hmτ, hτ.2⟩)
  refine (isControlledStrongSolOn_def _ _ _ _ _).mpr ⟨hinit, hcont, hc1, hwdom, fun τ hτ ↦ ?_⟩
  have hτ_ioo : τ ∈ Ioo s (t₁ + d₂) := by rwa [openHorizon_ofReal s hd, hadd] at hτ
  rcases lt_or_ge τ m with hτm | hmτ
  · have hmem1 : τ ∈ Ioo s m := ⟨hτ_ioo.1, hτm⟩
    obtain ⟨hd1, hd2⟩ := deriv_eq_of_eventuallyEq (Filter.eventuallyEq_of_mem
      (isOpen_Ioo.mem_nhds hmem1) fun x hx ↦ hwa_eq1 (Ioo_subset_Ico_self hx))
    have hwa_τ := hwa_eq1 (Ioo_subset_Ico_self hmem1); dsimp only [wa] at hwa_τ
    rw [hd1, hd2]; simpa only [hwa_τ] using
      hpde₁ τ (by rw [openHorizon_ofReal s hd₁]; exact ⟨hτ_ioo.1, hτm.trans hm_lt1⟩)
  · have hmem2 : τ ∈ Ioo t₁ (t₁ + d₂) := ⟨hm_lt.1.trans_le hmτ, hτ_ioo.2⟩
    obtain ⟨hd1, hd2⟩ := deriv_eq_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hmem2) hwa_eq2)
    have hwa_τ := hwa_eq2 hmem2; dsimp only [wa] at hwa_τ
    rw [hd1, hd2]; simpa only [hwa_τ] using hpde₂ τ (by rw [openHorizon_ofReal t₁ hd₂]; exact hmem2)

/-- **Maximal strong well-posedness and `H^1` blow-up alternative** (Section 2, Lemma 2.1): for
any continuous linear feedback `G : \mathcal{H} →L[ℝ] ℝ`,
initial time `s : ℝ`, and `wa₀ ∈ \mathcal{H}^1`, there exists a maximal existence horizon
`0 < T_H ≤ ∞` and a unique strong solution `wa₁` on `[s, s + T_H)` such that if `T_H < ∞`,
then `‖wa₁ t‖_{\mathcal{H}^1} → +∞` as `t → (s + T_H)⁻`. -/
theorem existsUnique_maximal_controlledStrongSolOn (G : StateSpaceH →L[ℝ] ℝ)
    (s : ℝ) (wa₀ : StateSpaceH1) :
    ∃ T_H : ℝ≥0∞, 0 < T_H ∧
      ∃ wa₁ : ℝ → StateSpaceH1,
        IsControlledStrongSolOn s T_H wa₀ G wa₁ ∧
        (∀ (T' : ℝ≥0∞), 0 < T' → ∀ (wa' : ℝ → StateSpaceH1),
          IsControlledStrongSolOn s T' wa₀ G wa' →
          T' ≤ T_H ∧ Set.EqOn wa' wa₁ (halfOpenHorizon s T')) ∧
        (T_H ≠ ⊤ → Tendsto (fun t ↦ ‖wa₁ t‖) (𝓝[<] (s + T_H.toReal)) atTop) := by
  let E : Set ℝ := { d : ℝ | 0 < d ∧
    ∃ wa_d : ℝ → StateSpaceH1, IsControlledStrongSolOn s (ENNReal.ofReal d) wa₀ G wa_d }
  let T_H : ℝ≥0∞ := ⨆ d ∈ E, ENNReal.ofReal d
  obtain ⟨d₀, hd₀, wa_d₀, hsol_d₀, _⟩ := existsUnique_local_controlledStrongSolOn G s wa₀
  have hd₀_mem : d₀ ∈ E := ⟨hd₀, wa_d₀, hsol_d₀⟩
  have hT_pos : 0 < T_H := (ENNReal.ofReal_pos.mpr hd₀).trans_le (le_biSup ENNReal.ofReal hd₀_mem)
  have h_mem_ex : ∀ {t : ℝ}, t ∈ halfOpenHorizon s T_H →
      ∃ d ∈ E, t ∈ halfOpenHorizon s (ENNReal.ofReal d) := by
    intro t ht; obtain ⟨hst, hlt⟩ := (mem_halfOpenHorizon_iff hT_pos).mp ht
    dsimp only [T_H] at hlt; simp_rw [lt_iSup_iff] at hlt; obtain ⟨d, hd_mem, hdt⟩ := hlt
    exact ⟨d, hd_mem, (mem_halfOpenHorizon_iff (ENNReal.ofReal_pos.mpr hd_mem.1)).mpr ⟨hst, hdt⟩⟩
  classical
  let wa₁ : ℝ → StateSpaceH1 := fun t ↦
    if h : t ∈ halfOpenHorizon s T_H then (h_mem_ex h).choose_spec.1.2.choose t else wa₀
  have hwa₁_eq : ∀ {d : ℝ} (hd : d ∈ E) {sol : ℝ → StateSpaceH1}
      (hsol : IsControlledStrongSolOn s (ENNReal.ofReal d) wa₀ G sol),
      Set.EqOn sol wa₁ (halfOpenHorizon s (ENNReal.ofReal d)) := by
    intro d hd sol hsol t ht
    have hmem_T : t ∈ halfOpenHorizon s T_H :=
      halfOpenHorizon_mono (ENNReal.ofReal_pos.mpr hd.1) (le_biSup ENNReal.ofReal hd) ht
    have hd_t := (h_mem_ex hmem_T).choose_spec.1; have ht_t := (h_mem_ex hmem_T).choose_spec.2
    have huniq := eqOn_controlledStrongSolOn (ENNReal.ofReal_pos.mpr hd.1)
      (ENNReal.ofReal_pos.mpr hd_t.1) G hsol hd_t.2.choose_spec
    have ht1 := (mem_halfOpenHorizon_iff (ENNReal.ofReal_pos.mpr hd.1)).mp ht
    have ht2 := (mem_halfOpenHorizon_iff (ENNReal.ofReal_pos.mpr hd_t.1)).mp ht_t
    dsimp only [wa₁]; split_ifs
    exact huniq ((mem_halfOpenHorizon_iff
      (lt_min (ENNReal.ofReal_pos.mpr hd.1) (ENNReal.ofReal_pos.mpr hd_t.1))).mpr
      ⟨ht1.1, lt_min ht1.2 ht2.2⟩)
  have hinit : wa₁ s = wa₀ :=
    (hwa₁_eq hd₀_mem hsol_d₀ ((mem_halfOpenHorizon_iff (ENNReal.ofReal_pos.mpr hd₀)).mpr
      ⟨le_rfl, by simpa using ENNReal.ofReal_pos.mpr hd₀⟩)).symm.trans
      ((isControlledStrongSolOn_def _ _ _ _ _).mp hsol_d₀).1
  have hcont : ContinuousOn wa₁ (halfOpenHorizon s T_H) := by
    intro t ht; obtain ⟨d, hd, ht_d⟩ := h_mem_ex ht; obtain ⟨wa_d, hsol_d⟩ := hd.2
    have hcont_d := ((isControlledStrongSolOn_def _ _ _ _ _).mp hsol_d).2.1
    rw [halfOpenHorizon_ofReal s hd.1] at hcont_d ht_d
    have hinter : halfOpenHorizon s T_H ∩ Iio (s + d) = Ico s (s + d) := by
      ext x; refine ⟨fun h ↦ ⟨((mem_halfOpenHorizon_iff hT_pos).mp h.1).1, h.2⟩, fun h ↦
        ⟨halfOpenHorizon_mono (ENNReal.ofReal_pos.mpr hd.1) (le_biSup ENNReal.ofReal hd)
          (by rwa [halfOpenHorizon_ofReal s hd.1]), h.2⟩⟩
    have hcw := (hcont_d.congr fun x hx ↦
      (hwa₁_eq hd hsol_d (by rwa [halfOpenHorizon_ofReal s hd.1])).symm) t ht_d
    rw [← hinter] at hcw
    exact (continuousWithinAt_inter' (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds ht_d.2))).mp hcw
  have h_open_ex : ∀ {t : ℝ}, t ∈ openHorizon s T_H → ∃ d ∈ E, t ∈ Ioo s (s + d) := by
    intro t ht; obtain ⟨hst, hlt⟩ := (mem_openHorizon_iff hT_pos).mp ht
    obtain ⟨d, hd, ht_d⟩ := h_mem_ex ((mem_halfOpenHorizon_iff hT_pos).mpr ⟨hst.le, hlt⟩)
    rw [halfOpenHorizon_ofReal s hd.1] at ht_d; exact ⟨d, hd, ⟨hst, ht_d.2⟩⟩
  have hc1 : ContDiffOn ℝ 1 (fun t ↦ stateSpaceH1ToH (wa₁ t)) (openHorizon s T_H) := by
    intro t ht; obtain ⟨d, hd, ht_d⟩ := h_open_ex ht; obtain ⟨wa_d, hsol_d⟩ := hd.2
    have hc1_d := ((isControlledStrongSolOn_def _ _ _ _ _).mp hsol_d).2.2.1
    rw [openHorizon_ofReal s hd.1] at hc1_d
    exact ((hc1_d.congr fun x hx ↦ congrArg stateSpaceH1ToH (hwa₁_eq hd hsol_d
      (by rw [halfOpenHorizon_ofReal s hd.1]; exact Ioo_subset_Ico_self hx)).symm).contDiffAt
      (isOpen_Ioo.mem_nhds ht_d)).contDiffWithinAt
  have hwdom : ∀ t ∈ openHorizon s T_H, (stateSpaceH1ToH (wa₁ t)).fst ∈
      (TauCeti.PDE.dirichletLaplacianL2 unitIntervalOpen).domain := by
    intro t ht; obtain ⟨d, hd, ht_d⟩ := h_open_ex ht; obtain ⟨wa_d, hsol_d⟩ := hd.2
    have hwdom_d := ((isControlledStrongSolOn_def _ _ _ _ _).mp hsol_d).2.2.2.choose
    rw [← hwa₁_eq hd hsol_d (by rw [halfOpenHorizon_ofReal s hd.1]; exact Ioo_subset_Ico_self ht_d)]
    exact hwdom_d t (by rwa [openHorizon_ofReal s hd.1])
  have hsol_max : IsControlledStrongSolOn s T_H wa₀ G wa₁ := by
    refine (isControlledStrongSolOn_def _ _ _ _ _).mpr ⟨hinit, hcont, hc1, hwdom, fun t ht ↦ ?_⟩
    obtain ⟨d, hd, ht_d⟩ := h_open_ex ht; obtain ⟨wa_d, hsol_d⟩ := hd.2
    obtain ⟨_, _, _, _, hpde_d⟩ := (isControlledStrongSolOn_def _ _ _ _ _).mp hsol_d
    have hev : wa₁ =ᶠ[𝓝 t] wa_d := Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht_d)
      fun x hx ↦ (hwa₁_eq hd hsol_d
        (by rw [halfOpenHorizon_ofReal s hd.1]; exact Ioo_subset_Ico_self hx)).symm
    obtain ⟨hd1, hd2⟩ := deriv_eq_of_eventuallyEq hev
    rw [hd1, hd2]; simpa only [hev.eq_of_nhds] using hpde_d t (by rwa [openHorizon_ofReal s hd.1])
  refine ⟨T_H, hT_pos, wa₁, hsol_max, fun T' hT' wa' hsol' ↦ ?_, fun hT_fin ↦ ?_⟩
  · have hle : T' ≤ T_H := by
      rcases eq_top_or_lt_top T' with rfl | hT'_lt
      · by_contra hnot
        have hlt_top : T_H ≠ ⊤ := fun heq ↦ hnot (by rw [heq])
        set N : ℝ := (Nat.floor T_H.toReal : ℝ) + 1
        have hN_mem : N ∈ E := ⟨by dsimp only [N]; positivity, wa',
          hsol'.mono (ENNReal.ofReal_pos.mpr (by dsimp only [N]; positivity)) le_top⟩
        have hle_N : ENNReal.ofReal N ≤ T_H := le_biSup ENNReal.ofReal hN_mem
        rw [← ENNReal.ofReal_toReal hlt_top,
          ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hle_N
        linarith [Nat.lt_floor_add_one T_H.toReal]
      · have hd'_mem : T'.toReal ∈ E := ⟨ENNReal.toReal_pos hT'.ne' hT'_lt.ne, wa',
          (ENNReal.ofReal_toReal hT'_lt.ne).symm ▸ hsol'⟩
        exact (ENNReal.ofReal_toReal hT'_lt.ne).symm.trans_le (le_biSup ENNReal.ofReal hd'_mem)
    exact ⟨hle, fun t ht ↦ eqOn_controlledStrongSolOn hT' hT_pos G hsol' hsol_max
      ((min_eq_left hle).symm ▸ ht)⟩
  · have hd_H : 0 < T_H.toReal := ENNReal.toReal_pos hT_pos.ne' hT_fin
    have hT_eq : T_H = ENNReal.ofReal T_H.toReal := (ENNReal.ofReal_toReal hT_fin).symm
    rw [tendsto_atTop]; intro M
    set r : ℝ := max M 1; have hr : 0 < r := by positivity
    set δ : ℝ := localStepHorizon G r; have hδ := localStepHorizon_pos G r
    set ε : ℝ := min (T_H.toReal / 2) (δ / 2)
    have ht₀_lt : s + T_H.toReal - ε < s + T_H.toReal := by
      have : 0 < ε := lt_min (half_pos hd_H) (half_pos hδ); linarith
    filter_upwards [Ico_mem_nhdsLT ht₀_lt] with t ht
    by_contra hlt_M; push Not at hlt_M
    have ht_open : t ∈ openHorizon s T_H := by
      rw [hT_eq, openHorizon_ofReal s hd_H]
      exact ⟨by linarith [ht.1, min_le_left (T_H.toReal / 2) (δ / 2)], ht.2⟩
    obtain ⟨d, hd, ht_ioo⟩ := h_open_ex ht_open; obtain ⟨wa_d, hsol_d⟩ := hd.2
    have heq_t : wa_d t = wa₁ t := hwa₁_eq hd hsol_d
      (by rw [halfOpenHorizon_ofReal s hd.1]; exact Ioo_subset_Ico_self ht_ioo)
    obtain ⟨wa_ext, hsol_ext⟩ := exists_local_controlledStrongSolOn_of_norm_le hr G t
      (wa₀ := wa_d t) (by rw [heq_t]; exact hlt_M.le.trans (le_max_left _ _))
    have hmem_E : t - s + δ ∈ E :=
      ⟨by linarith [ht_ioo.1], _, IsControlledStrongSolOn.glue hd.1 hδ G ht_ioo hsol_d hsol_ext⟩
    have hle_T : ENNReal.ofReal (t - s + δ) ≤ ENNReal.ofReal T_H.toReal :=
      hT_eq ▸ le_biSup ENNReal.ofReal hmem_E
    rw [ENNReal.ofReal_le_ofReal_iff hd_H.le] at hle_T
    linarith [ht.1, min_le_right (T_H.toReal / 2) (δ / 2)]

end Papers.arxiv_2607_03031
end
