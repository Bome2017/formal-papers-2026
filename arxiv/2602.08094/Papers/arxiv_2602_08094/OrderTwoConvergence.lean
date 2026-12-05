module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin You, Juntian Zheng, Minchen Li,
   "Energy-Controllable Time Integration for Elastodynamic Contact", arXiv:2602.08094 (v1),
   https://arxiv.org/abs/2602.08094v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_08094.OrderOneConvergence

import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Order-2 Global ODE Convergence of Decoupled α-Methods

Order-2 `O(h^2)` convergence theorems against exact Banach-space ODE flows
`TauCeti.flowOfLipschitz` from Section 4.1 (`main.tex:680–681`) of
*Energy-Controllable Time Integration for Elastodynamic Contact* (`arXiv:2602.08094v1`):

1. `contDiff_three_flowOfLipschitz_of_contDiff_two`: orbits of globally Lipschitz `C^2` vector
   fields are `C^3` in time.
2. `implicitMidpoint_decoupledSeq_orderTwo_convergence` and
   `implicitMidpoint_decoupled_orderTwo_convergence`: global `O(h^2)` convergence of the
   decoupled Implicit Midpoint scheme for any globally Lipschitz `C^2` vector field (requiring no
   global Lipschitz bound on `fderiv ℝ f`).
3. `norm_rkFlow_local_error_le_of_isOrderTwo`,
   `decoupledSeq_orderTwo_flowOfLipschitz_convergence`, and
   `decoupled_orderTwo_flowOfLipschitz_convergence`: universal order-2 local error and global
   `O(h^2)` convergence for arbitrary node-consistent `IsOrderTwo` tableaus when `f` is `C^2` with
   globally Lipschitz `fderiv ℝ f`.

## Source correspondence

- `main.tex` (`arXiv:2602.08094v1`):
  - Section 4.1 (`\label{eq:decoupled}`, L680–681):
    `contDiff_three_flowOfLipschitz_of_contDiff_two`,
    `implicitMidpoint_decoupledSeq_orderTwo_convergence`,
    `implicitMidpoint_decoupled_orderTwo_convergence`,
    `norm_rkFlow_local_error_le_of_isOrderTwo`,
    `decoupledSeq_orderTwo_flowOfLipschitz_convergence`,
    `decoupled_orderTwo_flowOfLipschitz_convergence`.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_08094

open ButcherTableau NumericalAnalysis Filter
open scoped NNReal Topology

/-! ### 1. Smoothness Bootstrapping and Order-2 Implicit Midpoint Convergence -/

section OrderTwoConvergence

/-- Any orbit `t ↦ TauCeti.flowOfLipschitz f hv t x₀` of a globally Lipschitz `C^2` vector field
`f` is `C^3` in time. -/
theorem contDiff_three_flowOfLipschitz_of_contDiff_two {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : E → E} {K : NNReal} (hv : LipschitzWith K f)
    (hf : ContDiff ℝ 2 f) (x₀ : E) :
    ContDiff ℝ 3 (fun t ↦ TauCeti.flowOfLipschitz f hv t x₀) := by
  let y : ℝ → E := fun t ↦ TauCeti.flowOfLipschitz f hv t x₀
  have hy_deriv : ∀ t, HasDerivAt y (f (y t)) t :=
    fun t ↦ TauCeti.hasDerivAt_flowOfLipschitz hv x₀ t
  have hy_diff : Differentiable ℝ y := fun t ↦ (hy_deriv t).differentiableAt
  have hdy : deriv y = f ∘ y := funext fun t ↦ (hy_deriv t).deriv
  have hy1 : ContDiff ℝ 1 y := by
    rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv]
    exact ⟨hy_diff, fun h ↦ by simp at h, by
      rw [hdy]; exact contDiff_zero.mpr (hv.continuous.comp hy_diff.continuous)⟩
  have hy2 : ContDiff ℝ 2 y := by
    rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv]
    exact ⟨hy_diff, fun h ↦ by simp at h, by
      rw [hdy]; exact (hf.of_le (by norm_num)).comp hy1⟩
  rw [show (3 : WithTop ℕ∞) = (2 : WithTop ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv]
  exact ⟨hy_diff, fun h ↦ by simp at h, by rw [hdy]; exact hf.comp hy2⟩

/-- Global `O(h^2)` convergence of the decoupled **Implicit Midpoint** adaptive `α`-method against
`TauCeti.flowOfLipschitz` for any globally Lipschitz `C^2` vector field `f` (requiring no global
Lipschitz condition on `fderiv ℝ f` or `αSeq`). -/
theorem implicitMidpoint_decoupledSeq_orderTwo_convergence
    {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]
    {f : P × Q → P × Q} {K : NNReal} (hv : LipschitzWith K f) (hf : ContDiff ℝ 2 f)
    (αSeq : ℕ → P × Q → ℝ) {h₀ θ T_end h α_min α_max : ℝ} {n : ℕ} (u₀ x₀ : P × Q)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hh₀ : h₀ / 2 * K ≤ θ)
    (hα_mem : ∀ m < n,
      let hf_lip : ∀ u v : P × Q, ‖f u - f v‖ ≤ (K : ℝ) * ‖u - v‖ := fun u v ↦ hv.norm_sub_le u v
      let Φ := rkFlow implicitMidpointTableau hf_lip K.coe_nonneg hθ
      let ΦStar := rkFlow implicitMidpointTableau.symmAdjoint hf_lip K.coe_nonneg hθ
      αSeq m (decoupledSeq Φ ΦStar αSeq h u₀ m) ∈ Set.Icc α_min α_max)
    (hh : h ∈ Set.Ioc 0 h₀) (hnT : (n : ℝ) * h ≤ T_end) :
    let hf_lip : ∀ u v : P × Q, ‖f u - f v‖ ≤ (K : ℝ) * ‖u - v‖ := fun u v ↦ hv.norm_sub_le u v
    let Φ := rkFlow implicitMidpointTableau hf_lip K.coe_nonneg hθ
    let ΦStar := rkFlow implicitMidpointTableau.symmAdjoint hf_lip K.coe_nonneg hθ
    let Mα := max |α_min| |α_max|
    let Λd := (1 + 2 * Mα) * ((K : ℝ) / (1 - θ))
    ∃ C : ℝ, 0 ≤ C ∧
      ‖decoupledSeq Φ ΦStar αSeq h u₀ n - TauCeti.flowOfLipschitz f hv (n * h) x₀‖ ≤
        Real.exp (Λd * (n * h)) * ‖u₀ - x₀‖ + C * h ^ 2 * gronwallEnvelope Λd (n * h) := by
  intro hf_lip Φ ΦStar Mα Λd
  let y : ℝ → P × Q := fun t ↦ TauCeti.flowOfLipschitz f hv t x₀
  have hy_c3 : ContDiff ℝ 3 y := contDiff_three_flowOfLipschitz_of_contDiff_two hv hf x₀
  have hT_nn : 0 ≤ T_end := le_trans (mul_nonneg (Nat.cast_nonneg n) hh.1.le) hnT
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((ContDiff.continuous_iteratedDeriv 2 hy_c3 (by norm_num)).continuousOn :
      ContinuousOn (iteratedDeriv 2 y) (Set.Icc 0 T_end))
  obtain ⟨M₃, hM₃⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((ContDiff.continuous_iteratedDeriv 3 hy_c3 (by norm_num)).continuousOn :
      ContinuousOn (iteratedDeriv 3 y) (Set.Icc 0 T_end))
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0 ⟨le_rfl, hT_nn⟩)
  have hM₃_nn : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ 0 ⟨le_rfl, hT_nn⟩)
  let C_loc : ℝ := (K : ℝ) * M₂ / (8 * (1 - θ)) + M₃ / 24
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2
  have hC_nn : 0 ≤ C_loc :=
    add_nonneg (div_nonneg (mul_nonneg K.coe_nonneg hM₂_nn) (by linarith)) (by positivity)
  have hh₀_mid : h₀ * implicitMidpointTableau.rowSumNorm * K ≤ θ := by
    rw [implicitMidpointTableau_rowSumNorm]
    linarith
  have hΦ := hasLipschitzIncrement_rkFlow implicitMidpointTableau hf_lip K.coe_nonneg hθ hh₀_mid
  rw [implicitMidpointTableau_weightNorm, one_mul] at hΦ
  have hΦStar : HasLipschitzIncrement ΦStar h₀ ((K : ℝ) / (1 - θ)) := by
    dsimp only [ΦStar]
    rw [ButcherTableau.symmAdjoint_implicitMidpointTableau]
    exact hΦ
  have hΛ_nn : 0 ≤ (K : ℝ) / (1 - θ) := div_nonneg K.coe_nonneg h1θ.le
  have hMα_nn : 0 ≤ Mα := le_trans (abs_nonneg _) (le_max_left _ _)
  have hloc : ∀ τ ∈ Set.Ioc 0 h₀, ∀ t ∈ Set.Icc 0 (T_end - τ),
      ‖localTruncationDefect Φ (TauCeti.flowOfLipschitz f hv) τ
        (TauCeti.flowOfLipschitz f hv t x₀)‖ ≤ C_loc * τ ^ (2 + 1) := by
    intro τ hτ t ht
    let y_loc : ℝ → P × Q := fun s ↦ TauCeti.flowOfLipschitz f hv s (y t)
    have hy_loc_eq : y_loc = fun s ↦ y (s + t) := by
      funext s
      dsimp only [y_loc, y]
      rw [← Flow.map_add]
    have hy_loc_c3 : ContDiff ℝ 3 y_loc :=
      contDiff_three_flowOfLipschitz_of_contDiff_two hv hf (y t)
    have hτ_le : τ / 2 * K ≤ θ := by
      have : τ / 2 * K ≤ h₀ / 2 * K :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hτ.2 (by norm_num)) K.coe_nonneg
      exact this.trans hh₀
    have hloc_bound := norm_implicitMidpoint_stages_local_error_le hτ.1 K.coe_nonneg hf_lip hτ_le
      hθ.2 hy_loc_c3.contDiffOn
      (fun s _ ↦ (TauCeti.hasDerivAt_flowOfLipschitz hv (y t) s).hasDerivWithinAt)
      (fun s hs ↦ by
        rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hτ.1)
          (hy_loc_c3.contDiffAt.of_le (by norm_num)) hs, hy_loc_eq,
          iteratedDeriv_comp_add_const]
        exact hM₂ (s + t) ⟨add_nonneg hs.1 ht.1, by linarith [hs.2, ht.2]⟩)
      (fun s hs ↦ by
        rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hτ.1)
          (hy_loc_c3.contDiffAt.of_le (by norm_num)) hs, hy_loc_eq,
          iteratedDeriv_comp_add_const]
        exact hM₃ (s + t) ⟨add_nonneg hs.1 ht.1, by linarith [hs.2, ht.2]⟩)
    dsimp only at hloc_bound
    have hτ_contr : |τ| * implicitMidpointTableau.rowSumNorm * K ≤ θ := by
      rw [abs_of_pos hτ.1, implicitMidpointTableau_rowSumNorm]
      linarith
    have hy_loc0 : y_loc 0 = y t := Flow.map_zero_apply _ (y t)
    have hy_locτ : y_loc τ = TauCeti.flowOfLipschitz f hv τ (y t) := rfl
    have hstep : Φ τ (y t) =
        y_loc 0 + τ • f (implicitMidpointTableau.stages hf_lip K.coe_nonneg hθ hτ_contr (y_loc 0)
          0) := by
      dsimp only [Φ]
      rw [hy_loc0, rkFlow_of_le implicitMidpointTableau hf_lip K.coe_nonneg hθ hτ_contr,
        rkStep_apply, Fin.sum_univ_one, implicitMidpointTableau_weights_apply, one_smul]
    change ‖Φ τ (y t) - TauCeti.flowOfLipschitz f hv τ (y t)‖ ≤ _
    rw [hstep, ← hy_locτ]
    simpa [hy_loc0] using hloc_bound.2
  have hlocStar : ∀ τ ∈ Set.Ioc 0 h₀, ∀ t ∈ Set.Icc 0 (T_end - τ),
      ‖localTruncationDefect ΦStar (TauCeti.flowOfLipschitz f hv) τ
        (TauCeti.flowOfLipschitz f hv t x₀)‖ ≤ C_loc * τ ^ (2 + 1) := by
    intro τ hτ t ht
    dsimp only [ΦStar]
    rw [ButcherTableau.symmAdjoint_implicitMidpointTableau]
    exact hloc τ hτ t ht
  refine ⟨(1 + 2 * Mα) * C_loc, mul_nonneg (by positivity) hC_nn, ?_⟩
  have hmain := decoupledSeq_sub_flowOfLipschitz_le_gronwallEnvelope (hv := hv) αSeq
    (C := C_loc) (CStar := C_loc) (p := 2) (n := n) u₀ x₀ hΦ hΦStar hΛ_nn hΛ_nn hC_nn
    hα_mem hloc hlocStar hh hnT
  have hΛd_eq : max ((K : ℝ) / (1 - θ))
      (Mα * ((K : ℝ) / (1 - θ)) + (1 + Mα) * ((K : ℝ) / (1 - θ))) = Λd := by
    rw [max_eq_right (by nlinarith [hMα_nn, hΛ_nn])]
    dsimp only [Λd]; ring
  have hCd_eq : max C_loc (Mα * C_loc + (1 + Mα) * C_loc) = (1 + 2 * Mα) * C_loc := by
    rw [max_eq_right (by nlinarith [hMα_nn, hC_nn])]
    ring
  dsimp only at hmain
  rwa [hΛd_eq, hCd_eq] at hmain

/-- Fixed-`α` global `O(h^2)` convergence of the decoupled **Implicit Midpoint** method against
`TauCeti.flowOfLipschitz` from `ContDiff ℝ 2 f`. -/
theorem implicitMidpoint_decoupled_orderTwo_convergence
    {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]
    {f : P × Q → P × Q} {K : NNReal} (hv : LipschitzWith K f) (hf : ContDiff ℝ 2 f)
    (α : ℝ) {h₀ θ T_end h : ℝ} {n : ℕ} (u₀ x₀ : P × Q)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hh₀ : h₀ / 2 * K ≤ θ)
    (hh : h ∈ Set.Ioc 0 h₀) (hnT : (n : ℝ) * h ≤ T_end) :
    let hf_lip : ∀ u v : P × Q, ‖f u - f v‖ ≤ (K : ℝ) * ‖u - v‖ := fun u v ↦ hv.norm_sub_le u v
    let Φ := rkFlow implicitMidpointTableau hf_lip K.coe_nonneg hθ
    let ΦStar := rkFlow implicitMidpointTableau.symmAdjoint hf_lip K.coe_nonneg hθ
    let Λd := (1 + 2 * |α|) * ((K : ℝ) / (1 - θ))
    ∃ C : ℝ, 0 ≤ C ∧
      ‖(fun w ↦ decoupledStep α (Φ h w) (ΦStar h w))^[n] u₀ -
          TauCeti.flowOfLipschitz f hv (n * h) x₀‖ ≤
        Real.exp (Λd * (n * h)) * ‖u₀ - x₀‖ + C * h ^ 2 * gronwallEnvelope Λd (n * h) := by
  intro hf_lip Φ ΦStar Λd
  obtain ⟨C, hC_nn, hbound⟩ := implicitMidpoint_decoupledSeq_orderTwo_convergence hv hf
    (fun _ _ ↦ α) u₀ x₀ hθ hh₀ (α_min := α) (α_max := α) (fun _ _ ↦ ⟨le_rfl, le_rfl⟩) hh hnT
  refine ⟨C, hC_nn, ?_⟩
  simpa only [decoupledSeq_const, max_self] using hbound

/-! ### 2. Universal Order-2 Local Error and Global O(h²) Convergence -/

private lemma norm_sub_fderiv_le_of_fderiv_lipschitz {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : E → E} {L₂ : ℝ} (hf : ContDiff ℝ 1 f)
    (hf_lip : ∀ u v : E, ‖fderiv ℝ f u - fderiv ℝ f v‖ ≤ L₂ * ‖u - v‖) (x w : E) :
    ‖f (x + w) - f x - fderiv ℝ f x w‖ ≤ (L₂ / 2) * ‖w‖ ^ 2 := by
  let g : ℝ → E := fun t ↦ f (x + t • w)
  let g' : ℝ → E := fun t ↦ fderiv ℝ f (x + t • w) w
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • w) w t := by
      simpa using ((hasDerivAt_id t).smul_const w).const_add x
    exact ((hf.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp_hasDerivAt t hline
  have hg'_cont : Continuous g' := by
    have hfd : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
    have hlin : Continuous fun t : ℝ ↦ x + t • w :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact (hfd.comp hlin).clm_apply continuous_const
  have hftc : f (x + w) - f x = ∫ t in (0 : ℝ)..1, g' t := by
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hg_deriv t)
      (hg'_cont.intervalIntegrable 0 1)
    simpa [g] using heq.symm
  have hc : fderiv ℝ f x w = ∫ _ in (0 : ℝ)..1, fderiv ℝ f x w := by
    rw [intervalIntegral.integral_const, sub_zero, one_smul]
  have hdiff : f (x + w) - f x - fderiv ℝ f x w =
      ∫ t in (0 : ℝ)..1, (fderiv ℝ f (x + t • w) - fderiv ℝ f x) w := by
    rw [hftc]
    nth_rw 1 [hc]
    rw [← intervalIntegral.integral_sub (hg'_cont.intervalIntegrable 0 1)
      (continuous_const.intervalIntegrable 0 1)]
    rfl
  rw [hdiff]
  have hint := intervalIntegral.norm_integral_le_of_norm_le (a := (0 : ℝ)) (b := 1)
    (μ := MeasureTheory.volume)
    (f := fun t : ℝ ↦ (fderiv ℝ f (x + t • w) - fderiv ℝ f x) w)
    (g := fun t : ℝ ↦ L₂ * ‖w‖ ^ 2 * t) zero_le_one
    (Filter.Eventually.of_forall fun t ht ↦ by
      have h1 : ‖(fderiv ℝ f (x + t • w) - fderiv ℝ f x) w‖ ≤
          ‖fderiv ℝ f (x + t • w) - fderiv ℝ f x‖ * ‖w‖ :=
        ContinuousLinearMap.le_opNorm _ _
      have h2 : ‖fderiv ℝ f (x + t • w) - fderiv ℝ f x‖ ≤ L₂ * (t * ‖w‖) := by
        refine (hf_lip (x + t • w) x).trans_eq ?_
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
      calc
        ‖(fderiv ℝ f (x + t • w) - fderiv ℝ f x) w‖
            ≤ (L₂ * (t * ‖w‖)) * ‖w‖ := h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg w))
        _ = L₂ * ‖w‖ ^ 2 * t := by ring)
    ((continuous_const.mul continuous_id).intervalIntegrable 0 1)
  have hrhs : ∫ t in (0 : ℝ)..1, L₂ * ‖w‖ ^ 2 * t = (L₂ / 2) * ‖w‖ ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  exact hint.trans_eq hrhs

private lemma norm_taylor2_flow_remainder_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : E → E} {K : NNReal} (hv : LipschitzWith K f)
    (hf : ContDiff ℝ 2 f) (z₀ : E) {τ M₃ : ℝ} (hτ : 0 ≤ τ)
    (hM₃ : ∀ t ∈ Set.Icc (0 : ℝ) τ,
      ‖iteratedDeriv 3 (fun s ↦ TauCeti.flowOfLipschitz f hv s z₀) t‖ ≤ M₃) :
    let y : ℝ → E := fun s ↦ TauCeti.flowOfLipschitz f hv s z₀
    ‖y τ - (z₀ + τ • f z₀ + (τ ^ 2 / 2) • fderiv ℝ f z₀ (f z₀))‖ ≤ M₃ / 6 * τ ^ 3 := by
  intro y
  have hy_c3 : ContDiff ℝ 3 y := contDiff_three_flowOfLipschitz_of_contDiff_two hv hf z₀
  let y1 := iteratedDeriv 1 y
  let y2 := iteratedDeriv 2 y
  let y3 := iteratedDeriv 3 y
  have hy0 : y 0 = z₀ := Flow.map_zero_apply _ z₀
  have hdy : ∀ t, HasDerivAt y (f (y t)) t := fun t ↦ TauCeti.hasDerivAt_flowOfLipschitz hv z₀ t
  have hy1_eq : y1 = f ∘ y := funext fun t ↦ by
    change iteratedDeriv 1 y t = _
    rw [iteratedDeriv_one]
    exact (hdy t).deriv
  have hy2_eq : ∀ t, y2 t = fderiv ℝ f (y t) (f (y t)) := fun t ↦ by
    have hcomp : HasDerivAt (f ∘ y) (fderiv ℝ f (y t) (f (y t))) t :=
      ((hf.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt t (hdy t)
    have hy2_d : y2 t = deriv y1 t := by dsimp only [y2, y1]; rw [iteratedDeriv_succ]
    rw [hy2_d, hy1_eq]
    exact hcomp.deriv
  have hdk : ∀ (k : ℕ) (hk : (k : WithTop ℕ∞) < 3) (t : ℝ),
      HasDerivAt (iteratedDeriv k y) (iteratedDeriv (k + 1) y t) t := fun k hk t ↦ by
    rw [iteratedDeriv_succ]
    exact (hy_c3.differentiable_iteratedDeriv k hk t).hasDerivAt
  let P : ℝ → E := fun t ↦ y t + (τ - t) • y1 t + ((τ - t) ^ 2 / 2) • y2 t
  have hP_deriv : ∀ t : ℝ, HasDerivAt P (((τ - t) ^ 2 / 2) • y3 t) t := fun t ↦ by
    have h0 : HasDerivAt y (y1 t) t := by simpa [y1] using hdk 0 (by norm_num) t
    have h1 := hdk 1 (by norm_num) t
    have h2 := hdk 2 (by norm_num) t
    have hc1 : HasDerivAt (fun s : ℝ ↦ τ - s) (-1) t := (hasDerivAt_id t).const_sub τ
    have hc2 : HasDerivAt (fun s : ℝ ↦ (τ - s) ^ 2 / 2) (-(τ - t)) t := by
      have hsq := ((hasDerivAt_pow 2 (τ - t)).comp t hc1).div_const 2
      exact hsq.congr_deriv (by ring)
    exact ((h0.add (hc1.smul h1)).add (hc2.smul h2)).congr_deriv (by
      dsimp only [y1, y2, y3]; module)
  have hP_cont : Continuous fun t ↦ ((τ - t) ^ 2 / 2) • y3 t :=
    ((continuous_const.sub continuous_id).pow 2 |>.div_const 2).smul
      (ContDiff.continuous_iteratedDeriv 3 hy_c3 (by norm_num))
  have hP_int : P τ - P 0 = ∫ t in (0 : ℝ)..τ, ((τ - t) ^ 2 / 2) • y3 t :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hP_deriv t)
      (hP_cont.intervalIntegrable 0 τ)).symm
  have hP0 : P 0 = z₀ + τ • f z₀ + (τ ^ 2 / 2) • fderiv ℝ f z₀ (f z₀) := by
    simp only [P, sub_zero, hy0, hy1_eq, Function.comp_apply, hy2_eq]
  have hPτ : P τ = y τ := by simp [P]
  rw [← hPτ, ← hP0, hP_int]
  have hint := intervalIntegral.norm_integral_le_of_norm_le (a := (0 : ℝ)) (b := τ)
    (μ := MeasureTheory.volume)
    (f := fun t : ℝ ↦ ((τ - t) ^ 2 / 2) • y3 t)
    (g := fun t : ℝ ↦ ((τ - t) ^ 2 / 2) * M₃) hτ
    (Filter.Eventually.of_forall fun t ht ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hM₃ t ⟨ht.1.le, ht.2⟩) (by positivity))
    (((continuous_const.sub continuous_id).pow 2 |>.div_const 2 |>.mul
      continuous_const).intervalIntegrable 0 τ)
  have hrhs : ∫ t in (0 : ℝ)..τ, ((τ - t) ^ 2 / 2) * M₃ = M₃ / 6 * τ ^ 3 := by
    have hF : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ -(M₃ * (τ - s) ^ 3 / 6))
        (((τ - t) ^ 2 / 2) * M₃) t := fun t ↦ by
      have hc1 : HasDerivAt (fun s : ℝ ↦ τ - s) (-1) t := (hasDerivAt_id t).const_sub τ
      have hcu := (((hasDerivAt_pow 3 (τ - t)).comp t hc1).const_mul M₃).div_const 6
      exact hcu.neg.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF t)
      (((continuous_const.sub continuous_id).pow 2 |>.div_const 2 |>.mul
        continuous_const).intervalIntegrable 0 τ)]
    ring
  exact hint.trans_eq hrhs

/-- Universal order-2 local truncation defect bound for any **node-consistent** `IsOrderTwo`
tableau `T` against `TauCeti.flowOfLipschitz f hv` when `f` is `C^2` with `L₂`-Lipschitz
derivative `fderiv ℝ f`. -/
theorem norm_rkFlow_local_error_le_of_isOrderTwo {s : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (T : ButcherTableau s) {f : E → E} {K : NNReal}
    (hv : LipschitzWith K f) (hf_c2 : ContDiff ℝ 2 f) {L₂ θ τ M₁ M₃ : ℝ}
    (hf_lip : ∀ u v : E, ‖fderiv ℝ f u - fderiv ℝ f v‖ ≤ L₂ * ‖u - v‖)
    (hL₂ : 0 ≤ L₂) (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hτ_nonneg : 0 ≤ τ)
    (hτ_contr : τ * T.rowSumNorm * K ≤ θ) (hnc : T.IsNodeConsistent) (h2 : T.IsOrderTwo)
    (z₀ : E) (hM₁ : ‖f z₀‖ ≤ M₁)
    (hM₃ : ∀ t ∈ Set.Icc (0 : ℝ) τ,
      ‖iteratedDeriv 3 (fun s ↦ TauCeti.flowOfLipschitz f hv s z₀) t‖ ≤ M₃) :
    let R₁ := T.rowSumNorm / (1 - θ) * M₁
    let C := T.weightNorm * (K * T.rowSumNorm * K * R₁ + (L₂ / 2) * R₁ ^ 2) + M₃ / 6
    ‖localTruncationDefect (rkFlow T (fun u v ↦ hv.norm_sub_le u v) K.coe_nonneg hθ)
      (TauCeti.flowOfLipschitz f hv) τ z₀‖ ≤ C * τ ^ 3 := by
  intro R₁ C
  have hf_lip0 : ∀ u v : E, ‖f u - f v‖ ≤ (K : ℝ) * ‖u - v‖ := fun u v ↦ hv.norm_sub_le u v
  have hcontr : |τ| * T.rowSumNorm * K ≤ θ := by rwa [abs_of_nonneg hτ_nonneg]
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans hM₁
  have hR₁_nn : 0 ≤ R₁ := mul_nonneg (div_nonneg T.rowSumNorm_nonneg (sub_pos.mpr hθ.2).le) hM₁_nn
  let Y := T.stages hf_lip0 K.coe_nonneg hθ hcontr z₀
  let y : ℝ → E := fun s ↦ TauCeti.flowOfLipschitz f hv s z₀
  have hstage_sub : ∀ i : Fin s, ‖Y i - z₀‖ ≤ R₁ * τ := fun i ↦ by
    have hcomp : ∀ k : Fin s, ‖Y k - z₀‖ ≤ θ * ‖Y - fun _ ↦ z₀‖ + τ * T.rowSumNorm * M₁ :=
      fun k ↦ by
        have hYk : Y k - z₀ = τ • ∑ j : Fin s, T.matrix k j • f (Y j) := by
          dsimp only [Y]
          rw [T.stages_apply_eq hf_lip0 K.coe_nonneg hθ hcontr z₀ k, add_sub_cancel_left]
        rw [hYk, norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ_nonneg]
        have hsum_f : (∑ j : Fin s, |T.matrix k j| * ‖f (Y j)‖) ≤
            T.rowSumNorm * ((K : ℝ) * ‖Y - fun _ ↦ z₀‖ + M₁) := by
          have hitem : ∀ j : Fin s, |T.matrix k j| * ‖f (Y j)‖ ≤
              |T.matrix k j| * ((K : ℝ) * ‖Y - fun _ ↦ z₀‖ + M₁) := fun j ↦ by
            have hfj : ‖f (Y j)‖ ≤ (K : ℝ) * ‖Y - fun _ ↦ z₀‖ + M₁ := calc
              ‖f (Y j)‖ = ‖(f (Y j) - f z₀) + f z₀‖ := by rw [sub_add_cancel]
              _ ≤ ‖f (Y j) - f z₀‖ + ‖f z₀‖ := norm_add_le _ _
              _ ≤ (K : ℝ) * ‖Y j - z₀‖ + M₁ := add_le_add (hf_lip0 (Y j) z₀) hM₁
              _ ≤ (K : ℝ) * ‖Y - fun _ ↦ z₀‖ + M₁ := add_le_add
                (mul_le_mul_of_nonneg_left (norm_le_pi_norm (Y - fun _ ↦ z₀) j) K.coe_nonneg)
                le_rfl
            exact mul_le_mul_of_nonneg_left hfj (abs_nonneg _)
          have hnn : 0 ≤ (K : ℝ) * ‖Y - fun _ ↦ z₀‖ + M₁ :=
            add_nonneg (mul_nonneg K.coe_nonneg (norm_nonneg _)) hM₁_nn
          calc
            ∑ j : Fin s, |T.matrix k j| * ‖f (Y j)‖
                ≤ ∑ j : Fin s, |T.matrix k j| * ((K : ℝ) * ‖Y - fun _ ↦ z₀‖ + M₁) :=
                  Finset.sum_le_sum fun j _ ↦ hitem j
            _ = (∑ j : Fin s, |T.matrix k j|) * ((K : ℝ) * ‖Y - fun _ ↦ z₀‖ + M₁) :=
              (Finset.sum_mul _ _ _).symm
            _ ≤ T.rowSumNorm * ((K : ℝ) * ‖Y - fun _ ↦ z₀‖ + M₁) :=
              mul_le_mul_of_nonneg_right (T.sum_abs_matrix_le_rowSumNorm k) hnn
        calc
          τ * ‖∑ j : Fin s, T.matrix k j • f (Y j)‖
              ≤ τ * ∑ j : Fin s, |T.matrix k j| * ‖f (Y j)‖ :=
                mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq (by simp [norm_smul]))
                  hτ_nonneg
          _ ≤ τ * (T.rowSumNorm * ((K : ℝ) * ‖Y - fun _ ↦ z₀‖ + M₁)) :=
            mul_le_mul_of_nonneg_left hsum_f hτ_nonneg
          _ = (τ * T.rowSumNorm * (K : ℝ)) * ‖Y - fun _ ↦ z₀‖ + τ * T.rowSumNorm * M₁ := by ring
          _ ≤ θ * ‖Y - fun _ ↦ z₀‖ + τ * T.rowSumNorm * M₁ :=
            add_le_add (mul_le_mul_of_nonneg_right hτ_contr (norm_nonneg _)) le_rfl
    have hsup_nn : 0 ≤ θ * ‖Y - fun _ ↦ z₀‖ + τ * T.rowSumNorm * M₁ :=
      add_nonneg (mul_nonneg hθ.1 (norm_nonneg _))
        (mul_nonneg (mul_nonneg hτ_nonneg T.rowSumNorm_nonneg) hM₁_nn)
    have hsup : ‖Y - fun _ ↦ z₀‖ ≤ θ * ‖Y - fun _ ↦ z₀‖ + τ * T.rowSumNorm * M₁ :=
      (pi_norm_le_iff_of_nonneg hsup_nn).2 hcomp
    have hpi : ‖Y - fun _ ↦ z₀‖ ≤ R₁ * τ := by
      dsimp only [R₁]
      rw [mul_assoc, div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hθ.2)]
      linarith
    exact (norm_le_pi_norm (Y - fun _ ↦ z₀) i).trans hpi
  have hstage_taylor : ∀ i : Fin s,
      ‖(Y i - z₀) - (τ * T.nodes i) • f z₀‖ ≤ T.rowSumNorm * K * R₁ * τ ^ 2 := fun i ↦ by
    have hYi : Y i - z₀ = τ • ∑ j : Fin s, T.matrix i j • f (Y j) := by
      dsimp only [Y]
      rw [T.stages_apply_eq hf_lip0 K.coe_nonneg hθ hcontr z₀ i, add_sub_cancel_left]
    have hci : (τ * T.nodes i) • f z₀ = τ • ∑ j : Fin s, T.matrix i j • f z₀ := by
      rw [isNodeConsistent_iff.mp hnc i, mul_smul, Finset.sum_smul]
    have hdiff : (Y i - z₀) - (τ * T.nodes i) • f z₀ =
        τ • ∑ j : Fin s, T.matrix i j • (f (Y j) - f z₀) := by
      rw [hYi, hci, ← smul_sub, ← Finset.sum_sub_distrib]
      simp_rw [← smul_sub]
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ_nonneg]
    calc
      τ * ‖∑ j : Fin s, T.matrix i j • (f (Y j) - f z₀)‖
          ≤ τ * ∑ j : Fin s, |T.matrix i j| * ‖f (Y j) - f z₀‖ :=
            mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq (by simp [norm_smul]))
              hτ_nonneg
      _ ≤ τ * ∑ j : Fin s, |T.matrix i j| * ((K : ℝ) * (R₁ * τ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
          ((hf_lip0 (Y j) z₀).trans (mul_le_mul_of_nonneg_left (hstage_sub j) K.coe_nonneg))
          (abs_nonneg _)) hτ_nonneg
      _ = τ * (∑ j : Fin s, |T.matrix i j|) * ((K : ℝ) * R₁ * τ) := by
        rw [← Finset.sum_mul]; ring
      _ ≤ τ * T.rowSumNorm * ((K : ℝ) * R₁ * τ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (T.sum_abs_matrix_le_rowSumNorm i) hτ_nonneg)
          (mul_nonneg (mul_nonneg K.coe_nonneg hR₁_nn) hτ_nonneg)
      _ = T.rowSumNorm * K * R₁ * τ ^ 2 := by ring
  have hfderiv_bound : ‖fderiv ℝ f z₀‖ ≤ (K : ℝ) := norm_fderiv_le_of_lipschitz ℝ hv
  have hf_exp : ∀ i : Fin s,
      ‖f (Y i) - (f z₀ + (τ * T.nodes i) • fderiv ℝ f z₀ (f z₀))‖ ≤
        (K * T.rowSumNorm * K * R₁ + (L₂ / 2) * R₁ ^ 2) * τ ^ 2 := fun i ↦ by
    let r₁ : E := fderiv ℝ f z₀ ((Y i - z₀) - (τ * T.nodes i) • f z₀)
    let r₂ : E := f (z₀ + (Y i - z₀)) - f z₀ - fderiv ℝ f z₀ (Y i - z₀)
    have hsplit : f (Y i) - (f z₀ + (τ * T.nodes i) • fderiv ℝ f z₀ (f z₀)) = r₁ + r₂ := by
      simp only [r₁, r₂, add_sub_cancel, map_sub, map_smul]
      abel
    have hr1 : ‖r₁‖ ≤ K * T.rowSumNorm * K * R₁ * τ ^ 2 := calc
      ‖r₁‖ ≤ ‖fderiv ℝ f z₀‖ * ‖(Y i - z₀) - (τ * T.nodes i) • f z₀‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ (K : ℝ) * (T.rowSumNorm * K * R₁ * τ ^ 2) :=
        mul_le_mul hfderiv_bound (hstage_taylor i) (norm_nonneg _) K.coe_nonneg
      _ = K * T.rowSumNorm * K * R₁ * τ ^ 2 := by ring
    have hr2 : ‖r₂‖ ≤ (L₂ / 2) * R₁ ^ 2 * τ ^ 2 := by
      have hbase := norm_sub_fderiv_le_of_fderiv_lipschitz (hf_c2.of_le (by norm_num)) hf_lip
        z₀ (Y i - z₀)
      refine hbase.trans ?_
      have hsq : ‖Y i - z₀‖ ^ 2 ≤ (R₁ * τ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hstage_sub i) 2
      exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by ring)
    rw [hsplit]
    exact (norm_add_le r₁ r₂).trans ((add_le_add hr1 hr2).trans_eq (by ring))
  have hrk_poly :
      rkFlow T hf_lip0 K.coe_nonneg hθ τ z₀ -
          (z₀ + τ • f z₀ + (τ ^ 2 / 2) • fderiv ℝ f z₀ (f z₀)) =
        τ • ∑ i : Fin s, T.weights i •
          (f (Y i) - (f z₀ + (τ * T.nodes i) • fderiv ℝ f z₀ (f z₀))) := by
    rw [rkFlow_of_le T hf_lip0 K.coe_nonneg hθ hcontr, rkStep_apply]
    change z₀ + τ • ∑ i : Fin s, T.weights i • f (Y i) - _ = _
    have h1 := isOrderOne_iff.mp h2.1
    have h2' := (isOrderTwo_iff.mp h2).2
    have hsum1 : ∑ i : Fin s, T.weights i • f z₀ = f z₀ := by
      rw [← Finset.sum_smul, h1, one_smul]
    have hsum2 : τ • ∑ i : Fin s, T.weights i • ((τ * T.nodes i) • fderiv ℝ f z₀ (f z₀)) =
        (τ ^ 2 / 2) • fderiv ℝ f z₀ (f z₀) := by
      simp_rw [smul_smul, ← Finset.sum_smul, smul_smul]
      congr 1
      have hpull : (∑ i : Fin s, T.weights i * (τ * T.nodes i)) =
          τ * ∑ i : Fin s, T.weights i * T.nodes i := by
        simp_rw [mul_left_comm (T.weights _) τ _, ← Finset.mul_sum]
      rw [hpull, h2']
      ring
    have hrhs : τ • ∑ i : Fin s, T.weights i •
          (f (Y i) - (f z₀ + (τ * T.nodes i) • fderiv ℝ f z₀ (f z₀))) =
        τ • (∑ i : Fin s, T.weights i • f (Y i)) -
          (τ • f z₀ + (τ ^ 2 / 2) • fderiv ℝ f z₀ (f z₀)) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, smul_add, Finset.sum_add_distrib]
      rw [smul_sub, smul_add, hsum1, hsum2]
    rw [hrhs]
    abel
  have hrk_bound :
      ‖rkFlow T hf_lip0 K.coe_nonneg hθ τ z₀ -
          (z₀ + τ • f z₀ + (τ ^ 2 / 2) • fderiv ℝ f z₀ (f z₀))‖ ≤
        T.weightNorm * (K * T.rowSumNorm * K * R₁ + (L₂ / 2) * R₁ ^ 2) * τ ^ 3 := by
    rw [hrk_poly, norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ_nonneg]
    calc
      τ * ‖∑ i : Fin s, T.weights i •
            (f (Y i) - (f z₀ + (τ * T.nodes i) • fderiv ℝ f z₀ (f z₀)))‖
          ≤ τ * ∑ i : Fin s, |T.weights i| *
              ‖f (Y i) - (f z₀ + (τ * T.nodes i) • fderiv ℝ f z₀ (f z₀))‖ :=
            mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq (by simp [norm_smul]))
              hτ_nonneg
      _ ≤ τ * ∑ i : Fin s, |T.weights i| *
            ((K * T.rowSumNorm * K * R₁ + (L₂ / 2) * R₁ ^ 2) * τ ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (hf_exp i) (abs_nonneg _)) hτ_nonneg
      _ = T.weightNorm * (K * T.rowSumNorm * K * R₁ + (L₂ / 2) * R₁ ^ 2) * τ ^ 3 := by
        rw [← Finset.sum_mul, weightNorm_def]; ring
  have hflow_bound := norm_taylor2_flow_remainder_le hv hf_c2 z₀ hτ_nonneg hM₃
  have hsplit_all :
      localTruncationDefect (rkFlow T hf_lip0 K.coe_nonneg hθ)
          (TauCeti.flowOfLipschitz f hv) τ z₀ =
        (rkFlow T hf_lip0 K.coe_nonneg hθ τ z₀ -
          (z₀ + τ • f z₀ + (τ ^ 2 / 2) • fderiv ℝ f z₀ (f z₀))) -
        (y τ - (z₀ + τ • f z₀ + (τ ^ 2 / 2) • fderiv ℝ f z₀ (f z₀))) := by
    rw [localTruncationDefect_apply]
    abel
  rw [hsplit_all]
  refine (norm_sub_le _ _).trans ((add_le_add hrk_bound hflow_bound).trans_eq ?_)
  dsimp only [C]; ring

/-- Global `O(h^2)` convergence against `TauCeti.flowOfLipschitz` for any node-consistent
`IsOrderTwo` tableau `T` with adaptive bounded `αSeq m u_m ∈ [α_min, α_max]` when `f` is `C^2`
with globally Lipschitz derivative `fderiv ℝ f`. -/
theorem decoupledSeq_orderTwo_flowOfLipschitz_convergence {s : ℕ}
    {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]
    (T : ButcherTableau s) {f : P × Q → P × Q} {K : NNReal} (hv : LipschitzWith K f)
    (hf_c2 : ContDiff ℝ 2 f) (αSeq : ℕ → P × Q → ℝ)
    {L₂ h₀ θ T_end h α_min α_max : ℝ} {n : ℕ} (u₀ x₀ : P × Q)
    (hf_lip : ∀ u v : P × Q, ‖fderiv ℝ f u - fderiv ℝ f v‖ ≤ L₂ * ‖u - v‖)
    (hL₂ : 0 ≤ L₂) (hnc : T.IsNodeConsistent) (h2 : T.IsOrderTwo)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hh₀ : h₀ * (T.weightNorm + T.rowSumNorm) * K ≤ θ)
    (hα_mem : ∀ m < n,
      let hf_lip0 : ∀ u v : P × Q, ‖f u - f v‖ ≤ (K : ℝ) * ‖u - v‖ := fun u v ↦ hv.norm_sub_le u v
      let Φ := rkFlow T hf_lip0 K.coe_nonneg hθ
      let ΦStar := rkFlow T.symmAdjoint hf_lip0 K.coe_nonneg hθ
      αSeq m (decoupledSeq Φ ΦStar αSeq h u₀ m) ∈ Set.Icc α_min α_max)
    (hh : h ∈ Set.Ioc 0 h₀) (hnT : (n : ℝ) * h ≤ T_end) :
    let hf_lip0 : ∀ u v : P × Q, ‖f u - f v‖ ≤ (K : ℝ) * ‖u - v‖ := fun u v ↦ hv.norm_sub_le u v
    let Φ := rkFlow T hf_lip0 K.coe_nonneg hθ
    let ΦStar := rkFlow T.symmAdjoint hf_lip0 K.coe_nonneg hθ
    let Mα := max |α_min| |α_max|
    let Λd := (1 + 2 * Mα) * (T.weightNorm * K / (1 - θ))
    ∃ C : ℝ, 0 ≤ C ∧
      ‖decoupledSeq Φ ΦStar αSeq h u₀ n - TauCeti.flowOfLipschitz f hv (n * h) x₀‖ ≤
        Real.exp (Λd * (n * h)) * ‖u₀ - x₀‖ + C * h ^ 2 * gronwallEnvelope Λd (n * h) := by
  intro hf_lip0 Φ ΦStar Mα Λd
  let y : ℝ → P × Q := fun t ↦ TauCeti.flowOfLipschitz f hv t x₀
  have hy_c3 : ContDiff ℝ 3 y := contDiff_three_flowOfLipschitz_of_contDiff_two hv hf_c2 x₀
  have hT_nn : 0 ≤ T_end := le_trans (mul_nonneg (Nat.cast_nonneg n) hh.1.le) hnT
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hv.continuous.comp hy_c3.continuous).continuousOn :
      ContinuousOn (fun t ↦ f (y t)) (Set.Icc 0 T_end))
  obtain ⟨M₃, hM₃⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((ContDiff.continuous_iteratedDeriv 3 hy_c3 (by norm_num)).continuousOn :
      ContinuousOn (iteratedDeriv 3 y) (Set.Icc 0 T_end))
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0 ⟨le_rfl, hT_nn⟩)
  have hh₀_nn : 0 ≤ h₀ := hh.1.le.trans hh.2
  have hwn : 0 ≤ T.weightNorm := T.weightNorm_nonneg
  have hK : 0 ≤ (K : ℝ) := K.coe_nonneg
  have hT_contr : h₀ * T.rowSumNorm * K ≤ θ := by
    have hle : T.rowSumNorm ≤ T.weightNorm + T.rowSumNorm := le_add_of_nonneg_left hwn
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hh₀_nn) hK).trans hh₀
  have hS_contr : h₀ * T.symmAdjoint.rowSumNorm * K ≤ θ := by
    have hle : T.symmAdjoint.rowSumNorm ≤ T.weightNorm + T.rowSumNorm := symmAdjoint_rowSumNorm_le T
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hh₀_nn) hK).trans hh₀
  have hΦ := hasLipschitzIncrement_rkFlow T hf_lip0 K.coe_nonneg hθ hT_contr
  have hΦStar := hasLipschitzIncrement_rkFlow T.symmAdjoint hf_lip0 K.coe_nonneg hθ hS_contr
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2
  have hΛ_nn : 0 ≤ T.weightNorm * K / (1 - θ) := div_nonneg (mul_nonneg hwn hK) h1θ.le
  let R₁ := T.rowSumNorm / (1 - θ) * M₁
  let R₁Star := (T.weightNorm + T.rowSumNorm) / (1 - θ) * M₁
  let C := T.weightNorm * (K * T.rowSumNorm * K * R₁ + (L₂ / 2) * R₁ ^ 2) + M₃ / 6
  let CStar := T.weightNorm * (K * (T.weightNorm + T.rowSumNorm) * K * R₁Star +
    (L₂ / 2) * R₁Star ^ 2) + M₃ / 6
  have hM₃_nn : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ 0 ⟨le_rfl, hT_nn⟩)
  have hC_nn : 0 ≤ C :=
    add_nonneg (mul_nonneg hwn (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      hK T.rowSumNorm_nonneg) hK) (mul_nonneg (div_nonneg T.rowSumNorm_nonneg
      h1θ.le) hM₁_nn)) (mul_nonneg (by positivity) (sq_nonneg R₁)))) (by positivity)
  have hMα_nn : 0 ≤ Mα := le_trans (abs_nonneg _) (le_max_left _ _)
  have hR₁_le : R₁ ≤ R₁Star := by
    dsimp only [R₁, R₁Star]
    have h1θ_nn : 0 ≤ 1 - θ := h1θ.le
    have hle : T.rowSumNorm ≤ T.weightNorm + T.rowSumNorm := le_add_of_nonneg_left hwn
    gcongr
  have hR₁_nn : 0 ≤ R₁ := mul_nonneg (div_nonneg T.rowSumNorm_nonneg h1θ.le) hM₁_nn
  have hC_le_CStar : C ≤ CStar := by
    dsimp only [C, CStar]
    have hsq : R₁ ^ 2 ≤ R₁Star ^ 2 := pow_le_pow_left₀ hR₁_nn hR₁_le 2
    have hrow : T.rowSumNorm ≤ T.weightNorm + T.rowSumNorm := le_add_of_nonneg_left hwn
    have hsum_nn : 0 ≤ T.weightNorm + T.rowSumNorm := add_nonneg hwn T.rowSumNorm_nonneg
    gcongr
  refine ⟨Mα * CStar + (1 + Mα) * C, add_nonneg (mul_nonneg hMα_nn (hC_nn.trans hC_le_CStar))
    (mul_nonneg (by positivity) hC_nn), ?_⟩
  have hmain := decoupledSeq_sub_flowOfLipschitz_le_gronwallEnvelope (hv := hv) αSeq
    (C := C) (CStar := CStar) (p := 2) (n := n) u₀ x₀ hΦ hΦStar hΛ_nn
    (by simpa [symmAdjoint_weightNorm] using hΛ_nn) hC_nn hα_mem
    (fun τ hτ t ht ↦ ?_) (fun τ hτ t ht ↦ ?_) hh hnT
  · have hΛd_eq : max (T.weightNorm * K / (1 - θ))
        (Mα * (T.weightNorm * K / (1 - θ)) + (1 + Mα) * (T.weightNorm * K / (1 - θ))) = Λd := by
      rw [max_eq_right (by nlinarith [hMα_nn, hΛ_nn])]
      dsimp only [Λd]; ring
    have hCd_eq : max C (Mα * CStar + (1 + Mα) * C) = Mα * CStar + (1 + Mα) * C :=
      max_eq_right (by nlinarith [hMα_nn, hC_nn, hC_le_CStar])
    simp only [symmAdjoint_weightNorm] at hmain
    rwa [hΛd_eq, hCd_eq] at hmain
  · have hτ_contr : τ * T.rowSumNorm * K ≤ θ :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hτ.2 T.rowSumNorm_nonneg)
        hK).trans hT_contr
    have hm1 : ‖f (y t)‖ ≤ M₁ := hM₁ t ⟨ht.1, by linarith [ht.2, hτ.1]⟩
    have hm3 : ∀ s ∈ Set.Icc (0 : ℝ) τ,
        ‖iteratedDeriv 3 (fun r ↦ TauCeti.flowOfLipschitz f hv r (y t)) s‖ ≤ M₃ := fun s hs ↦ by
      have heq : (fun r ↦ TauCeti.flowOfLipschitz f hv r (y t)) = fun r ↦ y (r + t) := by
        funext r; dsimp only [y]; rw [← Flow.map_add]
      rw [heq, iteratedDeriv_comp_add_const]
      exact hM₃ (s + t) ⟨add_nonneg hs.1 ht.1, by linarith [hs.2, ht.2]⟩
    exact norm_rkFlow_local_error_le_of_isOrderTwo T hv hf_c2 hf_lip hL₂ hθ hτ.1.le hτ_contr hnc
      h2 (y t) hm1 hm3
  · have hτ_contr : τ * T.symmAdjoint.rowSumNorm * K ≤ θ :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hτ.2
        T.symmAdjoint.rowSumNorm_nonneg) hK).trans hS_contr
    have hm1 : ‖f (y t)‖ ≤ M₁ := hM₁ t ⟨ht.1, by linarith [ht.2, hτ.1]⟩
    have hm3 : ∀ s ∈ Set.Icc (0 : ℝ) τ,
        ‖iteratedDeriv 3 (fun r ↦ TauCeti.flowOfLipschitz f hv r (y t)) s‖ ≤ M₃ := fun s hs ↦ by
      have heq : (fun r ↦ TauCeti.flowOfLipschitz f hv r (y t)) = fun r ↦ y (r + t) := by
        funext r; dsimp only [y]; rw [← Flow.map_add]
      rw [heq, iteratedDeriv_comp_add_const]
      exact hM₃ (s + t) ⟨add_nonneg hs.1 ht.1, by linarith [hs.2, ht.2]⟩
    have hlocS := norm_rkFlow_local_error_le_of_isOrderTwo T.symmAdjoint hv hf_c2 hf_lip hL₂ hθ
      hτ.1.le hτ_contr (hnc.symmAdjoint h2.isOrderOne) (symmAdjoint_isOrderTwo h2) (y t) hm1 hm3
    refine hlocS.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hτ.1.le 3))
    rw [symmAdjoint_weightNorm]
    have hrow : T.symmAdjoint.rowSumNorm ≤ T.weightNorm + T.rowSumNorm :=
      symmAdjoint_rowSumNorm_le T
    have h1θ_nn : 0 ≤ 1 - θ := h1θ.le
    have hR_adj : T.symmAdjoint.rowSumNorm / (1 - θ) * M₁ ≤ R₁Star := by
      dsimp only [R₁Star]; gcongr
    have hR_adj_nn : 0 ≤ T.symmAdjoint.rowSumNorm / (1 - θ) * M₁ :=
      mul_nonneg (div_nonneg T.symmAdjoint.rowSumNorm_nonneg h1θ.le) hM₁_nn
    have hsq : (T.symmAdjoint.rowSumNorm / (1 - θ) * M₁) ^ 2 ≤ R₁Star ^ 2 :=
      pow_le_pow_left₀ hR_adj_nn hR_adj 2
    have hsum_nn : 0 ≤ T.weightNorm + T.rowSumNorm := add_nonneg hwn T.rowSumNorm_nonneg
    dsimp only [CStar]
    gcongr

/-- Fixed-`α` global `O(h^2)` convergence against `TauCeti.flowOfLipschitz` for any node-consistent
`IsOrderTwo` tableau `T` when `f` is `C^2` with globally Lipschitz derivative `fderiv ℝ f`. -/
theorem decoupled_orderTwo_flowOfLipschitz_convergence {s : ℕ}
    {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]
    (T : ButcherTableau s) {f : P × Q → P × Q} {K : NNReal} (hv : LipschitzWith K f)
    (hf_c2 : ContDiff ℝ 2 f) (α : ℝ) {L₂ h₀ θ T_end h : ℝ} {n : ℕ} (u₀ x₀ : P × Q)
    (hf_lip : ∀ u v : P × Q, ‖fderiv ℝ f u - fderiv ℝ f v‖ ≤ L₂ * ‖u - v‖)
    (hL₂ : 0 ≤ L₂) (hnc : T.IsNodeConsistent) (h2 : T.IsOrderTwo)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hh₀ : h₀ * (T.weightNorm + T.rowSumNorm) * K ≤ θ)
    (hh : h ∈ Set.Ioc 0 h₀) (hnT : (n : ℝ) * h ≤ T_end) :
    let hf_lip0 : ∀ u v : P × Q, ‖f u - f v‖ ≤ (K : ℝ) * ‖u - v‖ := fun u v ↦ hv.norm_sub_le u v
    let Φ := rkFlow T hf_lip0 K.coe_nonneg hθ
    let ΦStar := rkFlow T.symmAdjoint hf_lip0 K.coe_nonneg hθ
    let Λd := (1 + 2 * |α|) * (T.weightNorm * K / (1 - θ))
    ∃ C : ℝ, 0 ≤ C ∧
      ‖(fun w ↦ decoupledStep α (Φ h w) (ΦStar h w))^[n] u₀ -
          TauCeti.flowOfLipschitz f hv (n * h) x₀‖ ≤
        Real.exp (Λd * (n * h)) * ‖u₀ - x₀‖ + C * h ^ 2 * gronwallEnvelope Λd (n * h) := by
  intro hf_lip0 Φ ΦStar Λd
  obtain ⟨C, hC_nn, hbound⟩ := decoupledSeq_orderTwo_flowOfLipschitz_convergence T hv hf_c2
    (fun _ _ ↦ α) u₀ x₀ hf_lip hL₂ hnc h2 hθ hh₀ (α_min := α) (α_max := α)
    (fun _ _ ↦ ⟨le_rfl, le_rfl⟩) hh hnT
  refine ⟨C, hC_nn, ?_⟩
  simpa only [decoupledSeq_const, max_self] using hbound

end OrderTwoConvergence

end Papers.arxiv_2602_08094
