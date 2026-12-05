module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carmen Scalone, Nicola Guglielmi,
   "Convergence of a Low-Rank Strang Splitting for Stiff Matrix Differential Equations",
   arXiv:2602.07437v1, https://arxiv.org/abs/2602.07437v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07437.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Papers.arxiv_2602_07437.StrangErrorBound
import Papers.arxiv_2602_07437.StrangFullRank

/-!
# Tube-Local Nonlinear Flow Convergence (`Proposition \ref{spl_err}`)

This module complements `StrangErrorBound` for `arXiv:2602.07437v1` by defining the tube-local
exact nonlinear flow predicate `IsLocalNonlinearFlow`, proving its existence
`exists_isLocalNonlinearFlow` under `Assumption1` via Picard–Lindelöf (`IsPicardLindelof`), and
deriving unconditional `prop_spl_err_unconditional` and `errDelta_*_local` propagation bounds
without assuming a global nonlinear flow on all of `ℝ × ℂ^{m × m}`.
-/

public section

namespace Papers.arxiv_2602_07437

open Filter MeasureTheory Set
open scoped Matrix Papers.arxiv_2602_07437.FrobAnalysis

/-! ### 1. Tube-Local Nonlinear Flow and Picard–Lindelöf Convergence -/

section LocalNonlinearFlow

/-- Tube-local exact nonlinear flow predicate on `γ / 2`-balls around `X(t_start)` for step sizes
`0 ≤ τ ≤ τ_flow` inside `[t₀, T]`. -/
@[expose] def IsLocalNonlinearFlow {m : ℕ}
    (G : ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ)
    (X : ℝ → Matrix (Fin m) (Fin m) ℂ) (t₀ T γ τ_flow : ℝ)
    (phiG : ℝ → ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ) : Prop :=
  ∀ (t_start τ : ℝ), t₀ ≤ t_start → 0 ≤ τ → τ ≤ τ_flow → t_start + τ ≤ T →
    ∀ (Z : Matrix (Fin m) (Fin m) ℂ), Matrix.matrixFrobNorm (Z - X t_start) ≤ γ / 2 →
      ∃ X₂ : ℝ → Matrix (Fin m) (Fin m) ℂ,
        X₂ t_start = Z ∧
        X₂ (t_start + τ) = phiG t_start τ Z ∧
        (open scoped Matrix.Norms.Frobenius in
          ContinuousOn X₂ (Icc t_start (t_start + τ))) ∧
        ∀ t ∈ Icc t_start (t_start + τ),
          HasDerivWithinAt X₂ (G t (X₂ t)) (Icc t_start (t_start + τ)) t

/-- Definitional expansion of `IsLocalNonlinearFlow`. -/
theorem isLocalNonlinearFlow_def {m : ℕ}
    (G : ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ)
    (X : ℝ → Matrix (Fin m) (Fin m) ℂ) (t₀ T γ τ_flow : ℝ)
    (phiG : ℝ → ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ) :
    IsLocalNonlinearFlow G X t₀ T γ τ_flow phiG =
      (∀ (t_start τ : ℝ), t₀ ≤ t_start → 0 ≤ τ → τ ≤ τ_flow → t_start + τ ≤ T →
        ∀ (Z : Matrix (Fin m) (Fin m) ℂ), Matrix.matrixFrobNorm (Z - X t_start) ≤ γ / 2 →
          ∃ X₂ : ℝ → Matrix (Fin m) (Fin m) ℂ,
            X₂ t_start = Z ∧
            X₂ (t_start + τ) = phiG t_start τ Z ∧
            (open scoped Matrix.Norms.Frobenius in
              ContinuousOn X₂ (Icc t_start (t_start + τ))) ∧
            ∀ t ∈ Icc t_start (t_start + τ),
              HasDerivWithinAt X₂ (G t (X₂ t)) (Icc t_start (t_start + τ)) t) := rfl

/-- Any global nonlinear flow `IsNonlinearFlow G phiG` induces a tube-local nonlinear flow for any
`X, t₀, T, γ, τ_flow`. -/
theorem isNonlinearFlow_to_local {m : ℕ}
    {G : ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ}
    {phiG : ℝ → ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ}
    (h : IsNonlinearFlow G phiG) (X : ℝ → Matrix (Fin m) (Fin m) ℂ)
    (t₀ T γ τ_flow : ℝ) :
    IsLocalNonlinearFlow G X t₀ T γ τ_flow phiG := by
  intro t_start τ _ hτ _ _ Z _
  exact h t_start τ hτ Z

private lemma exists_local_sol_of_assumption1 {m r : ℕ} {S : StandingHypotheses m r}
    (A1 : Assumption1 S) {M_AX : ℝ} (hMAX_nn : 0 ≤ M_AX)
    (hMAX : ∀ t ∈ Icc S.t₀ S.T, Matrix.matrixFrobNorm (sylvesterOp S.A (S.X t)) ≤ M_AX)
    {t_start τ : ℝ} (ht0 : S.t₀ ≤ t_start) (hτ0 : 0 ≤ τ)
    (hτ_flow : τ ≤ A1.γ / (4 * (M_AX + A1.B + 1))) (htT : t_start + τ ≤ S.T)
    {Z : Matrix (Fin m) (Fin m) ℂ} (hZ : Matrix.matrixFrobNorm (Z - S.X t_start) ≤ A1.γ / 2) :
    ∃ X₂ : ℝ → Matrix (Fin m) (Fin m) ℂ,
      X₂ t_start = Z ∧
      (open scoped Matrix.Norms.Frobenius in ContinuousOn X₂ (Icc t_start (t_start + τ))) ∧
      ∀ t ∈ Icc t_start (t_start + τ),
        HasDerivWithinAt X₂ (S.G t (X₂ t)) (Icc t_start (t_start + τ)) t := by
  open scoped Matrix.Norms.Frobenius in
  let _ : CompleteSpace (Matrix (Fin m) (Fin m) ℂ) := FiniteDimensional.completeSpace ℝ _
  have hB_nn := A1.hB_nonneg
  have hL_nn := A1.hL_nonneg
  have hγ_pos := A1.hγ_pos
  have ha_nn : 0 ≤ A1.γ / 4 := by positivity
  let a : NNReal := ⟨A1.γ / 4, ha_nn⟩
  let Bnn : NNReal := ⟨A1.B, hB_nn⟩
  let Lnn : NNReal := ⟨A1.L, hL_nn⟩
  let t₀Icc : Icc t_start (t_start + τ) := ⟨t_start, left_mem_Icc.mpr (le_add_of_nonneg_right hτ0)⟩
  have hTube_ball : ∀ t ∈ Icc t_start (t_start + τ), ∀ Y ∈ Metric.closedBall Z (a : ℝ),
      Matrix.matrixFrobNorm (Y - S.X t) ≤ A1.γ := by
    intro t ht Y hY
    have hX_move : Matrix.matrixFrobNorm (S.X t - S.X t_start) ≤ (M_AX + A1.B) * (t - t_start) :=
      exact_sol_diff_le A1 hMAX ht.1 ht0 (ht.2.trans htT)
    have hX_τ : Matrix.matrixFrobNorm (S.X t - S.X t_start) ≤ A1.γ / 4 := by
      have hden : 0 < M_AX + A1.B + 1 := by linarith
      calc Matrix.matrixFrobNorm (S.X t - S.X t_start)
          ≤ (M_AX + A1.B) * (t - t_start) := hX_move
        _ ≤ (M_AX + A1.B + 1) * τ :=
            mul_le_mul (by linarith) (by linarith [ht.2]) (sub_nonneg.mpr ht.1) (by linarith)
        _ ≤ (M_AX + A1.B + 1) * (A1.γ / (4 * (M_AX + A1.B + 1))) :=
            mul_le_mul_of_nonneg_left hτ_flow (by linarith)
        _ = A1.γ / 4 := by field_simp [hden.ne']
    have hYZ : Matrix.matrixFrobNorm (Y - Z) ≤ A1.γ / 4 := by
      rw [Matrix.matrixFrobNorm_eq_frobenius_norm, ← dist_eq_norm]
      exact Metric.mem_closedBall.mp hY
    have hsplit : Y - S.X t = (Y - Z) + (Z - S.X t_start) - (S.X t - S.X t_start) := by abel
    have htri : Matrix.matrixFrobNorm (Y - S.X t) ≤
        Matrix.matrixFrobNorm (Y - Z) + Matrix.matrixFrobNorm (Z - S.X t_start) +
          Matrix.matrixFrobNorm (S.X t - S.X t_start) := by
      rw [hsplit, sub_eq_add_neg]
      refine (Matrix.matrixFrobNorm_add_le _ _).trans ?_
      rw [Matrix.matrixFrobNorm_neg]
      exact add_le_add (Matrix.matrixFrobNorm_add_le _ _) le_rfl
    linarith
  have hPL : IsPicardLindelof S.G t₀Icc Z a 0 Bnn Lnn :=
    { lipschitzOnWith := fun t ht ↦ LipschitzOnWith.of_dist_le_mul fun Y₁ hY₁ Y₂ hY₂ ↦ by
        simp only [dist_eq_norm, ← Matrix.matrixFrobNorm_eq_frobenius_norm]
        exact A1.gLipschitz t ⟨ht0.trans ht.1, ht.2.trans htT⟩ Y₁ Y₂
          (hTube_ball t ht Y₁ hY₁) (hTube_ball t ht Y₂ hY₂)
      continuousOn := fun Y hY ↦ by
        have hmaps : MapsTo (fun t : ℝ ↦ (t, Y)) (Icc t_start (t_start + τ))
            {p : ℝ × Matrix (Fin m) (Fin m) ℂ |
              p.1 ∈ Icc S.t₀ S.T ∧ Matrix.matrixFrobNorm (p.2 - S.X p.1) ≤ A1.γ} :=
          fun t ht ↦ ⟨⟨ht0.trans ht.1, ht.2.trans htT⟩, hTube_ball t ht Y hY⟩
        exact A1.gSmooth.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) hmaps
      norm_le := fun t ht Y hY ↦ by
        simp only [← Matrix.matrixFrobNorm_eq_frobenius_norm]
        exact A1.gBound t ⟨ht0.trans ht.1, ht.2.trans htT⟩ Y (hTube_ball t ht Y hY)
      mul_max_le := by
        change A1.B * max (t_start + τ - t_start) (t_start - t_start) ≤ A1.γ / 4 - 0
        rw [add_sub_cancel_left, sub_self, max_eq_left hτ0, sub_zero]
        have hden : 0 < M_AX + A1.B + 1 := by linarith
        calc A1.B * τ ≤ (M_AX + A1.B + 1) * τ := by
              exact mul_le_mul_of_nonneg_right (by linarith) hτ0
          _ ≤ (M_AX + A1.B + 1) * (A1.γ / (4 * (M_AX + A1.B + 1))) :=
              mul_le_mul_of_nonneg_left hτ_flow (by linarith)
          _ = A1.γ / 4 := by field_simp [hden.ne'] }
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hPL (Metric.mem_closedBall_self (le_refl 0))
  have hX₂_cont_frob : Continuous α.compProj := α.continuous_compProj
  have hX₂_mem : ∀ t ∈ Icc t_start (t_start + τ), α.compProj t ∈ Metric.closedBall Z (a : ℝ) :=
    fun t _ ↦ α.compProj_mem_closedBall hPL.mul_max_le
  have hEq : Set.EqOn α.compProj (ODE.picard S.G t_start Z α.compProj)
      (Icc t_start (t_start + τ)) := by
    intro s hs
    have hs' := (ODE.FunSpace.isFixedPt_next_iff hPL
      (Metric.mem_closedBall_self (le_refl 0))).mp hα ⟨s, hs⟩
    change α.compProj s = ODE.picard S.G t_start Z α.compProj s
    simpa only [ODE.FunSpace.compProj_of_mem hs] using hs'
  have hX₂_deriv : ∀ t ∈ Icc t_start (t_start + τ),
      HasDerivWithinAt α.compProj (S.G t (α.compProj t)) (Icc t_start (t_start + τ)) t := by
    intro t ht
    have hpd := ODE.hasDerivWithinAt_picard_Icc t₀Icc.2 hPL.continuousOn_uncurry
      hX₂_cont_frob.continuousOn hX₂_mem Z ht
    exact hpd.congr (fun s hs ↦ hEq hs) (hEq ht)
  refine ⟨α.compProj, ?_, hX₂_cont_frob.continuousOn, hX₂_deriv⟩
  have h0 := hEq (left_mem_Icc.mpr (le_add_of_nonneg_right hτ0))
  simpa only [ODE.picard_apply₀] using h0

/-- Existence of a tube-local nonlinear flow `phiG` under `Assumption1` via Picard–Lindelöf. -/
theorem exists_isLocalNonlinearFlow {m r : ℕ} {S : StandingHypotheses m r} (A1 : Assumption1 S) :
    ∃ τ_flow > 0, ∃ phiG : ℝ → ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ,
      IsLocalNonlinearFlow S.G S.X S.t₀ S.T A1.γ τ_flow phiG := by
  obtain ⟨M_AX, hMAX_nn, hMAX⟩ := matrixFrobNorm_sylvester_exact_bound (S := S)
  let τ_flow : ℝ := A1.γ / (4 * (M_AX + A1.B + 1))
  have hτ_flow : 0 < τ_flow := div_pos A1.hγ_pos (by linarith [A1.hB_nonneg])
  classical
  let phiG : ℝ → ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ :=
    fun t_start τ Z ↦
      if h : S.t₀ ≤ t_start ∧ 0 ≤ τ ∧ τ ≤ τ_flow ∧ t_start + τ ≤ S.T ∧
          Matrix.matrixFrobNorm (Z - S.X t_start) ≤ A1.γ / 2 then
        (exists_local_sol_of_assumption1 A1 hMAX_nn hMAX h.1 h.2.1 h.2.2.1 h.2.2.2.1
          h.2.2.2.2).choose (t_start + τ)
      else 0
  refine ⟨τ_flow, hτ_flow, phiG, ?_⟩
  intro t_start τ ht0 hτ0 hτ_le htT Z hZ
  have hcond : S.t₀ ≤ t_start ∧ 0 ≤ τ ∧ τ ≤ τ_flow ∧ t_start + τ ≤ S.T ∧
      Matrix.matrixFrobNorm (Z - S.X t_start) ≤ A1.γ / 2 :=
    ⟨ht0, hτ0, hτ_le, htT, hZ⟩
  let hspec := exists_local_sol_of_assumption1 A1 hMAX_nn hMAX ht0 hτ0 hτ_le htT hZ
  refine ⟨hspec.choose, hspec.choose_spec.1, ?_, hspec.choose_spec.2.1, hspec.choose_spec.2.2⟩
  dsimp only [phiG]
  split_ifs
  rfl

private lemma two_mul_tau_bound_of_le_one_local {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    τ ^ 2 * (1 + |Real.log τ|) ≤ 2 * τ := by
  have habs : |Real.log τ| = Real.log (1 / τ) := by
    rw [abs_of_nonpos (Real.log_nonpos hτ.le hτ1), Real.log_div one_ne_zero hτ.ne',
      Real.log_one, zero_sub]
  have h1 : 1 + |Real.log τ| ≤ 1 / τ := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 / τ)]
  calc τ ^ 2 * (1 + |Real.log τ|)
      ≤ τ ^ 2 * (1 / τ) := mul_le_mul_of_nonneg_left h1 (sq_nonneg τ)
    _ = τ := by field_simp [hτ.ne']
    _ ≤ 2 * τ := by linarith

private lemma exists_small_step_for_tube_local {m r : ℕ} {S : StandingHypotheses m r}
    (A1 : Assumption1 S) {M_AX C : ℝ} (hMAX_nn : 0 ≤ M_AX) (hC_pos : 0 < C) :
    ∃ τ₀ > 0, τ₀ ≤ 1 ∧
      (∀ τ ∈ Ioc 0 τ₀, C * τ ^ 2 * (1 + |Real.log τ|) ≤ A1.γ / 8) ∧
      (∀ τ ∈ Ioc 0 τ₀, (τ / 2) * Real.exp (max A1.ω 0 * (τ / 2)) * M_AX ≤ A1.γ / 8) ∧
      (∀ τ ∈ Ioc 0 τ₀, Real.exp (max A1.ω 0 * (τ / 2)) ≤ 3 / 2) ∧
      (∀ τ ∈ Ioc 0 τ₀, τ * (M_AX + 2 * A1.B) < A1.γ / 4) := by
  let E1 := Real.exp (max A1.ω 0 * (1 / 2))
  have hE1_pos : 0 < E1 := Real.exp_pos _
  let τ₁ := min 1 (A1.γ / (16 * C))
  let τ₂ := A1.γ / (4 * E1 * (M_AX + 1))
  let τ₃ := if max A1.ω 0 = 0 then 1 else Real.log (3 / 2) / max A1.ω 0
  let τ₄ := A1.γ / (8 * (M_AX + 2 * A1.B + 1))
  have hγ_pos := A1.hγ_pos
  have hB_nn := A1.hB_nonneg
  have hτ₁ : 0 < τ₁ := lt_min one_pos (div_pos hγ_pos (by positivity))
  have hτ₂ : 0 < τ₂ := div_pos hγ_pos (by positivity)
  have hτ₃ : 0 < τ₃ := by
    by_cases hω : max A1.ω 0 = 0
    · simp [τ₃, hω]
    · have hω_pos : 0 < max A1.ω 0 := lt_of_le_of_ne (le_max_right _ _) (Ne.symm hω)
      simp only [τ₃, hω, ↓reduceIte]; exact div_pos (Real.log_pos (by norm_num)) hω_pos
  have hτ₄ : 0 < τ₄ := div_pos hγ_pos (by linarith)
  let τ₀ := min (min τ₁ τ₂) (min τ₃ τ₄)
  have hτ₀_le1 : τ₀ ≤ 1 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  refine ⟨τ₀, lt_min (lt_min hτ₁ hτ₂) (lt_min hτ₃ hτ₄), hτ₀_le1,
    fun τ hτ ↦ ?_, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
  · have hτ_le_C : τ ≤ A1.γ / (16 * C) :=
      hτ.2.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    calc C * τ ^ 2 * (1 + |Real.log τ|)
        = C * (τ ^ 2 * (1 + |Real.log τ|)) := mul_assoc _ _ _
      _ ≤ C * (2 * τ) := mul_le_mul_of_nonneg_left
          (two_mul_tau_bound_of_le_one_local hτ.1 (hτ.2.trans hτ₀_le1)) hC_pos.le
      _ ≤ C * (2 * (A1.γ / (16 * C))) := by gcongr
      _ = A1.γ / 8 := by field_simp [hC_pos.ne']; ring
  · have hτ1 : τ ≤ 1 := hτ.2.trans hτ₀_le1
    have hexp : Real.exp (max A1.ω 0 * (τ / 2)) ≤ E1 :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) (le_max_right _ _))
    have hτ_le2 : τ ≤ τ₂ := hτ.2.trans ((min_le_left _ _).trans (min_le_right _ _))
    calc (τ / 2) * Real.exp (max A1.ω 0 * (τ / 2)) * M_AX
        ≤ (τ₂ / 2) * E1 * (M_AX + 1) := by gcongr; linarith
      _ = A1.γ / 8 := by simp only [τ₂]; field_simp [hE1_pos.ne']; ring
  · have hτ_le3 : τ ≤ τ₃ := hτ.2.trans ((min_le_right _ _).trans (min_le_left _ _))
    by_cases hω : max A1.ω 0 = 0
    · simp only [hω, zero_mul, Real.exp_zero]; norm_num
    · have hω_pos : 0 < max A1.ω 0 := lt_of_le_of_ne (le_max_right _ _) (Ne.symm hω)
      simp only [τ₃, hω, ↓reduceIte] at hτ_le3
      have harg : max A1.ω 0 * (τ / 2) ≤ Real.log (3 / 2) := by
        have hle : max A1.ω 0 * τ ≤ Real.log (3 / 2) := (le_div_iff₀' hω_pos).mp hτ_le3
        linarith [Real.log_pos (by norm_num : (1 : ℝ) < 3 / 2)]
      exact (Real.exp_le_exp.mpr harg).trans_eq (Real.exp_log (by norm_num))
  · have hτ_le4 : τ ≤ τ₄ := hτ.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hne : M_AX + 2 * A1.B + 1 ≠ 0 := by linarith
    calc τ * (M_AX + 2 * A1.B)
        < τ * (M_AX + 2 * A1.B + 1) := by nlinarith [hτ.1]
      _ ≤ τ₄ * (M_AX + 2 * A1.B + 1) := mul_le_mul_of_nonneg_right hτ_le4 (by linarith)
      _ = A1.γ / 8 := by simp only [τ₄]; field_simp [hne]
      _ < A1.γ / 4 := by linarith

private lemma tube_containment_of_ball_local {m r : ℕ} {S : StandingHypotheses m r}
    (A1 : Assumption1 S) {τ_flow : ℝ}
    {phiG : ℝ → ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ}
    (hphiG : IsLocalNonlinearFlow S.G S.X S.t₀ S.T A1.γ τ_flow phiG)
    {M_AX : ℝ}
    (hMAX : ∀ t ∈ Icc S.t₀ S.T, Matrix.matrixFrobNorm (sylvesterOp S.A (S.X t)) ≤ M_AX)
    {tk τ : ℝ} (hτ : 0 < τ) (hτ_le : τ ≤ τ_flow) (htk0 : S.t₀ ≤ tk) (htkT : tk + τ ≤ S.T)
    (hAXτ : (τ / 2) * Real.exp (max A1.ω 0 * (τ / 2)) * M_AX ≤ A1.γ / 8)
    (hExpτ : Real.exp (max A1.ω 0 * (τ / 2)) ≤ 3 / 2)
    (hStepτ : τ * (M_AX + 2 * A1.B) < A1.γ / 4)
    {Z : Matrix (Fin m) (Fin m) ℂ} (hZ : Matrix.matrixFrobNorm (Z - S.X tk) ≤ A1.γ / 4) :
    ∃ X₂ : ℝ → Matrix (Fin m) (Fin m) ℂ,
      let W := phiA S.A (τ / 2) Z
      X₂ tk = W ∧ X₂ (tk + τ) = phiG tk τ W ∧
      (open scoped Matrix.Norms.Frobenius in ContinuousOn X₂ (Icc tk (tk + τ))) ∧
      (∀ s ∈ Icc tk (tk + τ), HasDerivWithinAt X₂ (S.G s (X₂ s)) (Icc tk (tk + τ)) s) ∧
      (∀ s ∈ Icc tk (tk + τ), Matrix.matrixFrobNorm (X₂ s - S.X s) ≤ 3 * A1.γ / 4) := by
  let W := phiA S.A (τ / 2) Z
  have hInit : Matrix.matrixFrobNorm (W - S.X tk) ≤ A1.γ / 2 := by
    have hsplit : W - S.X tk =
        phiA S.A (τ / 2) (Z - S.X tk) + (phiA S.A (τ / 2) (S.X tk) - S.X tk) := by
      simp only [W, phiA_sub_mat]; abel
    have h1 : Matrix.matrixFrobNorm (phiA S.A (τ / 2) (Z - S.X tk)) ≤ 3 * A1.γ / 8 := by
      have hst := A1.stabilityBound_nonneg (by linarith : 0 ≤ τ / 2) (Z - S.X tk)
      have hexp1 : Real.exp (A1.ω * (τ / 2)) ≤ Real.exp (max A1.ω 0 * (τ / 2)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
      calc Matrix.matrixFrobNorm (phiA S.A (τ / 2) (Z - S.X tk))
          ≤ Real.exp (max A1.ω 0 * (τ / 2)) * Matrix.matrixFrobNorm (Z - S.X tk) :=
            hst.trans (mul_le_mul_of_nonneg_right hexp1 (Matrix.matrixFrobNorm_nonneg _))
        _ ≤ (3 / 2) * (A1.γ / 4) :=
            mul_le_mul hExpτ hZ (Matrix.matrixFrobNorm_nonneg _) (by norm_num)
        _ = 3 * A1.γ / 8 := by ring
    have h2 : Matrix.matrixFrobNorm (phiA S.A (τ / 2) (S.X tk) - S.X tk) ≤ A1.γ / 8 := by
      have hphi := phiA_sub_self_le A1 (by linarith : 0 ≤ τ / 2) (S.X tk)
      exact (hphi.trans (mul_le_mul_of_nonneg_left (hMAX tk ⟨htk0, by linarith⟩)
        (by positivity))).trans hAXτ
    rw [hsplit]
    exact (Matrix.matrixFrobNorm_add_le _ _).trans (by linarith)
  rcases hphiG tk τ htk0 hτ.le hτ_le htkT W hInit with
    ⟨X₂, hX₂_init, hX₂_end, hX₂_cont, hX₂_deriv⟩
  exact ⟨X₂, hX₂_init, hX₂_end, hX₂_cont, hX₂_deriv,
    nonlinearFlow_tube_exit_containment A1 hMAX hτ htk0 htkT hX₂_init hX₂_deriv hInit hStepτ⟩

/-- `Proposition \ref{spl_err}` using only a tube-local nonlinear flow `IsLocalNonlinearFlow`. -/
theorem prop_spl_err_of_localFlow {m r : ℕ} {S : StandingHypotheses m r} (A1 : Assumption1 S)
    {τ_flow : ℝ} (hτ_flow : 0 < τ_flow)
    {phiG : ℝ → ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ}
    (hphiG : IsLocalNonlinearFlow S.G S.X S.t₀ S.T A1.γ τ_flow phiG) :
    ∃ τ₀ > 0, ∃ C > 0, ∀ {τ : ℝ}, τ ∈ Ioc 0 τ₀ → ∀ {n : ℕ}, S.t₀ + (n : ℝ) * τ ≤ S.T →
      Matrix.matrixFrobNorm (errSp S phiG τ n) ≤ C * τ ^ 2 * (1 + |Real.log τ|) := by
  obtain ⟨C, hC_pos, hTubeBound⟩ := errSp_bound_of_tube A1
  obtain ⟨M_AX, hMAX_nn, hMAX⟩ := matrixFrobNorm_sylvester_exact_bound (S := S)
  obtain ⟨τ₀_tube, hτ₀_tube, _, hCτ, hAXτ, hExpτ, hStepτ⟩ :=
    exists_small_step_for_tube_local A1 hMAX_nn hC_pos
  refine ⟨min τ_flow τ₀_tube, lt_min hτ_flow hτ₀_tube, C, hC_pos, fun {τ} hτ {n} hn ↦ ?_⟩
  have hτ_flow_le : τ ≤ τ_flow := hτ.2.trans (min_le_left _ _)
  have hτ_tube : τ ∈ Ioc 0 τ₀_tube := ⟨hτ.1, hτ.2.trans (min_le_right _ _)⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have htk (k : ℕ) (hk : k < n) : S.t₀ ≤ S.t₀ + (k : ℝ) * τ ∧ S.t₀ + (k : ℝ) * τ + τ ≤ S.T := by
      refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hτ.1.le), ?_⟩
      have hk1 : ((k + 1 : ℕ) : ℝ) * τ ≤ (n : ℝ) * τ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hτ.1.le
      have : S.t₀ + (k : ℝ) * τ + τ = S.t₀ + ((k + 1 : ℕ) : ℝ) * τ := by push_cast; ring
      linarith
    have hTubeX : ∀ k < n, ∃ X₂ : ℝ → Matrix (Fin m) (Fin m) ℂ,
        let tk := S.t₀ + (k : ℝ) * τ
        let Wk := phiA S.A (τ / 2) (strangIterate S.A phiG S.t₀ τ k S.X0)
        X₂ tk = Wk ∧ X₂ (tk + τ) = phiG tk τ Wk ∧
        (∀ s ∈ Icc tk (tk + τ), HasDerivWithinAt X₂ (S.G s (X₂ s)) (Icc tk (tk + τ)) s) ∧
        (∀ s ∈ Icc tk (tk + τ), Matrix.matrixFrobNorm (X₂ s - S.X s) ≤ 3 * A1.γ / 4) := by
      intro k hk
      have hk_le : S.t₀ + (k : ℝ) * τ ≤ S.T := by linarith [(htk k hk).2, hτ.1]
      have hrev : Matrix.matrixFrobNorm
          (strangIterate S.A phiG S.t₀ τ k S.X0 - S.X (S.t₀ + (k : ℝ) * τ)) =
          Matrix.matrixFrobNorm (errSp S phiG τ k) := by
        rw [← neg_sub (S.X _) _, Matrix.matrixFrobNorm_neg]; rfl
      have hball : Matrix.matrixFrobNorm
          (strangIterate S.A phiG S.t₀ τ k S.X0 - S.X (S.t₀ + (k : ℝ) * τ)) ≤ A1.γ / 4 := by
        rw [hrev]; exact ((ih k hk hk_le).trans (hCτ τ hτ_tube)).trans (by linarith [A1.hγ_pos])
      obtain ⟨X₂, h1, h2, _, h3, h4⟩ := tube_containment_of_ball_local A1 hphiG hMAX hτ.1
        hτ_flow_le (htk k hk).1 (htk k hk).2 (hAXτ τ hτ_tube) (hExpτ τ hτ_tube)
        (hStepτ τ hτ_tube) hball
      exact ⟨X₂, h1, h2, h3, h4⟩
    have hTubeEx : ∀ k < n, ∃ X₂ : ℝ → Matrix (Fin m) (Fin m) ℂ,
        let tk := S.t₀ + (k : ℝ) * τ
        let Wk := phiA S.A (τ / 2) (S.X tk)
        X₂ tk = Wk ∧ X₂ (tk + τ) = phiG tk τ Wk ∧
        (∀ s ∈ Icc tk (tk + τ), HasDerivWithinAt X₂ (S.G s (X₂ s)) (Icc tk (tk + τ)) s) ∧
        (∀ s ∈ Icc tk (tk + τ), Matrix.matrixFrobNorm (X₂ s - S.X s) ≤ 3 * A1.γ / 4) := by
      intro k hk
      obtain ⟨X₂, h1, h2, _, h3, h4⟩ := tube_containment_of_ball_local A1 hphiG hMAX hτ.1
        hτ_flow_le (htk k hk).1 (htk k hk).2 (hAXτ τ hτ_tube) (hExpτ τ hτ_tube)
        (hStepτ τ hτ_tube) (by rw [sub_self, Matrix.matrixFrobNorm_zero]; linarith [A1.hγ_pos])
      exact ⟨X₂, h1, h2, h3, h4⟩
    exact hTubeBound hτ.1 hn hTubeX hTubeEx

/-- Unconditional `Proposition \ref{spl_err}` under `Assumption1` alone, constructing the
tube-local nonlinear flow `phiG` via Picard–Lindelöf (`exists_isLocalNonlinearFlow`). -/
theorem prop_spl_err_unconditional {m r : ℕ} {S : StandingHypotheses m r} (A1 : Assumption1 S) :
    ∃ τ_flow > 0, ∃ phiG : ℝ → ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ,
      IsLocalNonlinearFlow S.G S.X S.t₀ S.T A1.γ τ_flow phiG ∧
      ∃ τ₀ > 0, ∃ C > 0, ∀ {τ : ℝ}, τ ∈ Ioc 0 τ₀ → ∀ {n : ℕ}, S.t₀ + (n : ℝ) * τ ≤ S.T →
        Matrix.matrixFrobNorm (errSp S phiG τ n) ≤ C * τ ^ 2 * (1 + |Real.log τ|) := by
  obtain ⟨τ_flow, hτ_flow, phiG, hphiG⟩ := exists_isLocalNonlinearFlow A1
  exact ⟨τ_flow, hτ_flow, phiG, hphiG, prop_spl_err_of_localFlow A1 hτ_flow hphiG⟩

private lemma strangStepAt_lipschitz_of_tube_local {m r : ℕ} {S : StandingHypotheses m r}
    (A1 : Assumption1 S)
    {phiG : ℝ → ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ}
    {t τ : ℝ} (hτ : 0 ≤ τ) (ht0 : S.t₀ ≤ t) (htT : t + τ ≤ S.T)
    {Z₁ Z₂ : Matrix (Fin m) (Fin m) ℂ}
    (hTube₁ : ∃ X₂ : ℝ → Matrix (Fin m) (Fin m) ℂ,
      X₂ t = phiA S.A (τ / 2) Z₁ ∧ X₂ (t + τ) = phiG t τ (phiA S.A (τ / 2) Z₁) ∧
      (open scoped Matrix.Norms.Frobenius in ContinuousOn X₂ (Icc t (t + τ))) ∧
      (∀ s ∈ Icc t (t + τ), HasDerivWithinAt X₂ (S.G s (X₂ s)) (Icc t (t + τ)) s) ∧
      (∀ s ∈ Icc t (t + τ), Matrix.matrixFrobNorm (X₂ s - S.X s) ≤ A1.γ))
    (hTube₂ : ∃ X₂ : ℝ → Matrix (Fin m) (Fin m) ℂ,
      X₂ t = phiA S.A (τ / 2) Z₂ ∧ X₂ (t + τ) = phiG t τ (phiA S.A (τ / 2) Z₂) ∧
      (open scoped Matrix.Norms.Frobenius in ContinuousOn X₂ (Icc t (t + τ))) ∧
      (∀ s ∈ Icc t (t + τ), HasDerivWithinAt X₂ (S.G s (X₂ s)) (Icc t (t + τ)) s) ∧
      (∀ s ∈ Icc t (t + τ), Matrix.matrixFrobNorm (X₂ s - S.X s) ≤ A1.γ)) :
    Matrix.matrixFrobNorm (strangStepAt S.A phiG t τ Z₁ - strangStepAt S.A phiG t τ Z₂) ≤
      Real.exp ((A1.L + A1.ω) * τ) * Matrix.matrixFrobNorm (Z₁ - Z₂) := by
  rcases hTube₁ with ⟨X₂, hX_init, hX_end, hX_cont, hX_deriv, hX_tube⟩
  rcases hTube₂ with ⟨W₂, hW_init, hW_end, hW_cont, hW_deriv, hW_tube⟩
  have hhalf : 0 ≤ τ / 2 := div_nonneg hτ (by norm_num)
  have h1 : Matrix.matrixFrobNorm
      (strangStepAt S.A phiG t τ Z₁ - strangStepAt S.A phiG t τ Z₂) ≤
      Real.exp (A1.ω * (τ / 2)) *
        Matrix.matrixFrobNorm
          (phiG t τ (phiA S.A (τ / 2) Z₁) - phiG t τ (phiA S.A (τ / 2) Z₂)) := by
    rw [strangStepAt_def, strangStepAt_def, ← phiA_sub_mat]
    exact A1.stabilityBound_nonneg hhalf _
  have h2 : Matrix.matrixFrobNorm
      (phiG t τ (phiA S.A (τ / 2) Z₁) - phiG t τ (phiA S.A (τ / 2) Z₂)) ≤
      Real.exp (A1.L * τ) *
        Matrix.matrixFrobNorm (phiA S.A (τ / 2) Z₁ - phiA S.A (τ / 2) Z₂) := by
    have hgron := nonlinearFlow_lipschitz_of_tube A1 (le_add_of_nonneg_right hτ) ht0 htT
      hX_cont hX_deriv hX_tube hW_cont hW_deriv hW_tube
      (t + τ) ⟨le_add_of_nonneg_right hτ, le_rfl⟩
    simpa only [add_sub_cancel_left, hX_init, hX_end, hW_init, hW_end] using hgron
  have h3 : Matrix.matrixFrobNorm (phiA S.A (τ / 2) Z₁ - phiA S.A (τ / 2) Z₂) ≤
      Real.exp (A1.ω * (τ / 2)) * Matrix.matrixFrobNorm (Z₁ - Z₂) := by
    rw [← phiA_sub_mat]
    exact A1.stabilityBound_nonneg hhalf _
  calc Matrix.matrixFrobNorm (strangStepAt S.A phiG t τ Z₁ - strangStepAt S.A phiG t τ Z₂)
      ≤ Real.exp (A1.ω * (τ / 2)) *
          (Real.exp (A1.L * τ) *
            (Real.exp (A1.ω * (τ / 2)) * Matrix.matrixFrobNorm (Z₁ - Z₂))) :=
        h1.trans (mul_le_mul_of_nonneg_left
          (h2.trans (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le)) (Real.exp_pos _).le)
    _ = Real.exp ((A1.L + A1.ω) * τ) * Matrix.matrixFrobNorm (Z₁ - Z₂) := by
        rw [← mul_assoc, ← Real.exp_add, ← mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Small-`τ`, small-`δ` tube-contained `E^n_δ` propagation bound using only a tube-local
nonlinear flow `IsLocalNonlinearFlow`. -/
theorem errDelta_bound_of_small_delta_local {m r : ℕ} {S : StandingHypotheses m r}
    (A1 : Assumption1 S) {τ_flow : ℝ} (hτ_flow : 0 < τ_flow)
    {phiG : ℝ → ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ}
    (hphiG : IsLocalNonlinearFlow S.G S.X S.t₀ S.T A1.γ τ_flow phiG) :
    ∃ τ₀ > 0, ∀ {τ : ℝ}, τ ∈ Ioc 0 τ₀ →
      S.delta ≤ A1.γ / (8 * Real.exp (max (A1.L + A1.ω) 0 * (S.T - S.t₀))) →
      ∀ {n : ℕ}, S.t₀ + (n : ℝ) * τ ≤ S.T →
        Matrix.matrixFrobNorm (errDelta S phiG τ n) ≤
          Real.exp ((A1.L + A1.ω) * ((n : ℝ) * τ)) * S.delta := by
  obtain ⟨τ₀_sp, hτ₀_sp, C_sp, hC_sp_pos, hspl⟩ := prop_spl_err_of_localFlow A1 hτ_flow hphiG
  obtain ⟨M_AX, hMAX_nn, hMAX⟩ := matrixFrobNorm_sylvester_exact_bound (S := S)
  obtain ⟨τ₀_tube, hτ₀_tube, _, hCτ, hAXτ, hExpτ, hStepτ⟩ :=
    exists_small_step_for_tube_local A1 hMAX_nn hC_sp_pos
  refine ⟨min τ_flow (min τ₀_sp τ₀_tube), lt_min hτ_flow (lt_min hτ₀_sp hτ₀_tube),
    fun {τ} hτ hδ {n} hn ↦ ?_⟩
  have hτ_flow_le : τ ≤ τ_flow := hτ.2.trans (min_le_left _ _)
  have hτ_sp : τ ∈ Ioc 0 τ₀_sp := ⟨hτ.1, hτ.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hτ_tube : τ ∈ Ioc 0 τ₀_tube :=
    ⟨hτ.1, hτ.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simpa [errDelta_def] using S.hdelta
    obtain ⟨m_p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
    have hm_le : S.t₀ + (m_p : ℝ) * τ ≤ S.T := by
      have : (m_p : ℝ) * τ ≤ ((m_p + 1 : ℕ) : ℝ) * τ := by push_cast; nlinarith [hτ.1]
      linarith
    have hih := ih m_p (Nat.lt_succ_self m_p) hm_le
    have htm0 : S.t₀ ≤ S.t₀ + (m_p : ℝ) * τ :=
      le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hτ.1.le)
    have htmT : S.t₀ + (m_p : ℝ) * τ + τ ≤ S.T := by
      simpa [Nat.cast_add, add_mul, one_mul, add_assoc] using hn
    have hX_ball : Matrix.matrixFrobNorm
        (strangIterate S.A phiG S.t₀ τ m_p S.X0 - S.X (S.t₀ + (m_p : ℝ) * τ)) ≤ A1.γ / 4 := by
      have hrev : Matrix.matrixFrobNorm
          (strangIterate S.A phiG S.t₀ τ m_p S.X0 - S.X (S.t₀ + (m_p : ℝ) * τ)) =
          Matrix.matrixFrobNorm (errSp S phiG τ m_p) := by
        rw [← neg_sub (S.X _) _, Matrix.matrixFrobNorm_neg]; rfl
      rw [hrev]
      exact ((hspl hτ_sp hm_le).trans (hCτ τ hτ_tube)).trans (by linarith [A1.hγ_pos])
    have hY_ball : Matrix.matrixFrobNorm
        (strangIterate S.A phiG S.t₀ τ m_p S.Y0 - S.X (S.t₀ + (m_p : ℝ) * τ)) ≤ A1.γ / 4 := by
      have hEk : Matrix.matrixFrobNorm (errSp S phiG τ m_p) ≤ A1.γ / 8 :=
        (hspl hτ_sp hm_le).trans (hCτ τ hτ_tube)
      have hDk : Matrix.matrixFrobNorm (errDelta S phiG τ m_p) ≤ A1.γ / 8 := by
        have hexp : Real.exp ((A1.L + A1.ω) * ((m_p : ℝ) * τ)) ≤
            Real.exp (max (A1.L + A1.ω) 0 * (S.T - S.t₀)) := by
          refine Real.exp_le_exp.mpr ?_
          exact (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (mul_nonneg (Nat.cast_nonneg _) hτ.1.le)).trans
            (mul_le_mul_of_nonneg_left (by linarith) (le_max_right _ _))
        have hpos : 0 < Real.exp (max (A1.L + A1.ω) 0 * (S.T - S.t₀)) := Real.exp_pos _
        calc Matrix.matrixFrobNorm (errDelta S phiG τ m_p)
            ≤ Real.exp ((A1.L + A1.ω) * ((m_p : ℝ) * τ)) * S.delta := hih
          _ ≤ Real.exp (max (A1.L + A1.ω) 0 * (S.T - S.t₀)) * S.delta :=
              mul_le_mul_of_nonneg_right hexp S.hdelta_nonneg
          _ ≤ Real.exp (max (A1.L + A1.ω) 0 * (S.T - S.t₀)) *
                (A1.γ / (8 * Real.exp (max (A1.L + A1.ω) 0 * (S.T - S.t₀)))) :=
              mul_le_mul_of_nonneg_left hδ hpos.le
          _ = A1.γ / 8 := by field_simp [hpos.ne']
      have hsplit : strangIterate S.A phiG S.t₀ τ m_p S.Y0 - S.X (S.t₀ + (m_p : ℝ) * τ) =
          (-errDelta S phiG τ m_p) + (-errSp S phiG τ m_p) := by
        simp only [errDelta_def, errSp_def]; abel
      rw [hsplit]
      exact (Matrix.matrixFrobNorm_add_le _ _).trans
        (by rw [Matrix.matrixFrobNorm_neg, Matrix.matrixFrobNorm_neg]; linarith)
    have hTubeX := tube_containment_of_ball_local A1 hphiG hMAX hτ.1 hτ_flow_le htm0 htmT
      (hAXτ τ hτ_tube) (hExpτ τ hτ_tube) (hStepτ τ hτ_tube) hX_ball
    have hTubeY := tube_containment_of_ball_local A1 hphiG hMAX hτ.1 hτ_flow_le htm0 htmT
      (hAXτ τ hτ_tube) (hExpτ τ hτ_tube) (hStepτ τ hτ_tube) hY_ball
    have hstep := strangStepAt_lipschitz_of_tube_local A1 hτ.1.le htm0 htmT
      (by rcases hTubeX with ⟨X₂, h1, h2, h3, h4, h5⟩
          exact ⟨X₂, h1, h2, h3, h4, fun s hs ↦ (h5 s hs).trans (by linarith [A1.hγ_pos])⟩)
      (by rcases hTubeY with ⟨X₂, h1, h2, h3, h4, h5⟩
          exact ⟨X₂, h1, h2, h3, h4, fun s hs ↦ (h5 s hs).trans (by linarith [A1.hγ_pos])⟩)
    rw [errDelta_def, strangIterate_succ, strangIterate_succ]
    calc Matrix.matrixFrobNorm
          (strangStepAt S.A phiG (S.t₀ + (m_p : ℝ) * τ) τ
              (strangIterate S.A phiG S.t₀ τ m_p S.X0) -
            strangStepAt S.A phiG (S.t₀ + (m_p : ℝ) * τ) τ
              (strangIterate S.A phiG S.t₀ τ m_p S.Y0))
        ≤ Real.exp ((A1.L + A1.ω) * τ) * Matrix.matrixFrobNorm (errDelta S phiG τ m_p) := hstep
      _ ≤ Real.exp ((A1.L + A1.ω) * τ) *
            (Real.exp ((A1.L + A1.ω) * ((m_p : ℝ) * τ)) * S.delta) :=
          mul_le_mul_of_nonneg_left hih (Real.exp_pos _).le
      _ = Real.exp ((A1.L + A1.ω) * (((m_p + 1 : ℕ) : ℝ) * τ)) * S.delta := by
          rw [← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring

/-- Horizon-uniform small-`τ`, small-`δ` `E^n_δ` propagation bound using only a tube-local
nonlinear flow `IsLocalNonlinearFlow`. -/
theorem errDelta_horizon_bound_of_small_delta_local {m r : ℕ} {S : StandingHypotheses m r}
    (A1 : Assumption1 S) {τ_flow : ℝ} (hτ_flow : 0 < τ_flow)
    {phiG : ℝ → ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ}
    (hphiG : IsLocalNonlinearFlow S.G S.X S.t₀ S.T A1.γ τ_flow phiG) :
    ∃ τ₀ > 0, ∀ {τ : ℝ}, τ ∈ Ioc 0 τ₀ →
      S.delta ≤ A1.γ / (8 * Real.exp (max (A1.L + A1.ω) 0 * (S.T - S.t₀))) →
      ∀ {n : ℕ}, S.t₀ + (n : ℝ) * τ ≤ S.T →
        Matrix.matrixFrobNorm (errDelta S phiG τ n) ≤
          Real.exp (max (A1.L + A1.ω) 0 * (S.T - S.t₀)) * S.delta := by
  obtain ⟨τ₀, hτ₀, hbound⟩ := errDelta_bound_of_small_delta_local A1 hτ_flow hphiG
  refine ⟨τ₀, hτ₀, fun {τ} hτ hδ {n} hn ↦ ?_⟩
  refine (hbound hτ hδ hn).trans ?_
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) S.hdelta_nonneg
  calc (A1.L + A1.ω) * ((n : ℝ) * τ)
      ≤ max (A1.L + A1.ω) 0 * ((n : ℝ) * τ) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg (Nat.cast_nonneg _) hτ.1.le)
    _ ≤ max (A1.L + A1.ω) 0 * (S.T - S.t₀) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_max_right _ _)

end LocalNonlinearFlow

end Papers.arxiv_2602_07437
