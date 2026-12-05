module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akhilesh Gogikar, "Adaptive Runge-Kutta
   Step Control Buys Training Loss, Not Generalization: An Honest Compute-Matched Study of
   RK-Adam Optimizers", arXiv:2607.14516 (v1), https://arxiv.org/abs/2607.14516. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14516.ControllerSaturation

/-!
# Trajectory Diagnostics, Post-Pinning Reduction, and Infinite-Horizon Saturation

Formalization of stateful First-Same-As-Last (FSAL) caching rollouts and evaluation accounting,
Section 5 Cause 1 (always-accept) and Cause 3 (mixed-map embedded error vector) diagnostics,
post-pinning reduction of `rk3AdamRollout` to fixed-step `adamRollout`, and delayed saturation
with the Section 5.1 hyperparameter sweep cube from Akhilesh Gogikar, *"Adaptive Runge-Kutta
Step Control Buys Training Loss, Not Generalization: An Honest Compute-Matched Study of RK-Adam
Optimizers"* (`arXiv:2607.14516v1`), under standard Lean axioms.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_14516

open NumericalAnalysis Optimization

/-! ### Stateful FSAL Caching Rollout and Gradient-Evaluation Accounting -/

section FSALRollout

variable {ι : Type*}

/-- Stateful FSAL caching step of `AdaptiveEmbeddedRK3Optimizer` (Section 2): carries
`((st, h), k₁)` where `k₁` is the cached post-step gradient from the previous iteration,
evaluates `k₂, k₃` and post-Adam `k₄ = grad st'.params`, and caches `k₄` as the next `k₁`. -/
noncomputable def rk3AdamFSALStep [Fintype ι] (cfg : AdamParams) (grad : (ι → ℝ) → (ι → ℝ))
    (hmax atol ρ : ℝ) (state : (AdamState ι × ℝ) × (ι → ℝ)) :
    (AdamState ι × ℝ) × (ι → ℝ) :=
  let st := state.1.1
  let h := state.1.2
  let k₁ := state.2
  let k₂ := bsStage2 grad h st.params k₁
  let k₃ := bsStage3 grad h st.params k₂
  let g₃ := rk3AveragedGrad k₁ k₂ k₃
  let st' := adamStep { cfg with lr := h } st g₃
  let k₄ := grad st'.params
  let g₂ := rk2EmbeddedGrad k₁ k₂ k₃ k₄
  let err := rmsNormalizedError h atol ρ st.params g₃ g₂
  ((st', controllerNextStep cfg.lr hmax h err), k₄)

/-- Definitional unfolding of `rk3AdamFSALStep`. -/
theorem rk3AdamFSALStep_def [Fintype ι] (cfg : AdamParams) (grad : (ι → ℝ) → (ι → ℝ))
    (hmax atol ρ : ℝ) (state : (AdamState ι × ℝ) × (ι → ℝ)) :
    rk3AdamFSALStep cfg grad hmax atol ρ state =
      let st := state.1.1
      let h := state.1.2
      let k₁ := state.2
      let k₂ := bsStage2 grad h st.params k₁
      let k₃ := bsStage3 grad h st.params k₂
      let g₃ := rk3AveragedGrad k₁ k₂ k₃
      let st' := adamStep { cfg with lr := h } st g₃
      let k₄ := grad st'.params
      let g₂ := rk2EmbeddedGrad k₁ k₂ k₃ k₄
      let err := rmsNormalizedError h atol ρ st.params g₃ g₂
      ((st', controllerNextStep cfg.lr hmax h err), k₄) := by rfl

/-- First projection of `rk3AdamFSALStep`. -/
@[simp, grind =]
theorem rk3AdamFSALStep_fst [Fintype ι] (cfg : AdamParams) (grad : (ι → ℝ) → (ι → ℝ))
    (hmax atol ρ : ℝ) (state : (AdamState ι × ℝ) × (ι → ℝ)) :
    (rk3AdamFSALStep cfg grad hmax atol ρ state).1 =
      let st := state.1.1
      let h := state.1.2
      let k₁ := state.2
      let k₂ := bsStage2 grad h st.params k₁
      let k₃ := bsStage3 grad h st.params k₂
      let g₃ := rk3AveragedGrad k₁ k₂ k₃
      let st' := adamStep { cfg with lr := h } st g₃
      let g₂ := rk2EmbeddedGrad k₁ k₂ k₃ (grad st'.params)
      (st', controllerNextStep cfg.lr hmax h
        (rmsNormalizedError h atol ρ st.params g₃ g₂)) := by rfl

/-- Second projection (cached post-step gradient `k₄`) of `rk3AdamFSALStep`. -/
@[simp, grind =]
theorem rk3AdamFSALStep_snd [Fintype ι] (cfg : AdamParams) (grad : (ι → ℝ) → (ι → ℝ))
    (hmax atol ρ : ℝ) (state : (AdamState ι × ℝ) × (ι → ℝ)) :
    (rk3AdamFSALStep cfg grad hmax atol ρ state).2 =
      let st := state.1.1
      let h := state.1.2
      let k₁ := state.2
      let k₂ := bsStage2 grad h st.params k₁
      let k₃ := bsStage3 grad h st.params k₂
      grad (adamStep { cfg with lr := h } st (rk3AveragedGrad k₁ k₂ k₃)).params := by rfl

/-- `n`-step rollout of the stateful FSAL caching RK3–Adam optimizer along `grad`. -/
noncomputable def rk3AdamFSALRollout [Fintype ι] (cfg : AdamParams)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (hmax atol ρ : ℝ) :
    ℕ → (AdamState ι × ℝ) × (ι → ℝ) → (AdamState ι × ℝ) × (ι → ℝ)
  | 0, state => state
  | n + 1, state =>
    rk3AdamFSALStep cfg (grad n) hmax atol ρ (rk3AdamFSALRollout cfg grad hmax atol ρ n state)

/-- Base case of `rk3AdamFSALRollout`. -/
@[simp, grind =]
theorem rk3AdamFSALRollout_zero [Fintype ι] (cfg : AdamParams)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (hmax atol ρ : ℝ)
    (state : (AdamState ι × ℝ) × (ι → ℝ)) :
    rk3AdamFSALRollout cfg grad hmax atol ρ 0 state = state := by rfl

/-- Recursive step of `rk3AdamFSALRollout`. -/
@[simp, grind =]
theorem rk3AdamFSALRollout_succ [Fintype ι] (cfg : AdamParams)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (hmax atol ρ : ℝ) (n : ℕ)
    (state : (AdamState ι × ℝ) × (ι → ℝ)) :
    rk3AdamFSALRollout cfg grad hmax atol ρ (n + 1) state =
      rk3AdamFSALStep cfg (grad n) hmax atol ρ
        (rk3AdamFSALRollout cfg grad hmax atol ρ n state) := by rfl

/-- On an autonomous vector field `fun _ ↦ grad` with `state₀.2 = bsStage1 grad state₀.1.1.params`,
`rk3AdamFSALRollout` reproduces `rk3AdamRollout` on `.1` and caches `bsStage1 grad` on `.2`. -/
theorem rk3AdamFSALRollout_autonomous_eq [Fintype ι] (cfg : AdamParams)
    (grad : (ι → ℝ) → (ι → ℝ)) (hmax atol ρ : ℝ) (n : ℕ)
    (state₀ : (AdamState ι × ℝ) × (ι → ℝ))
    (hinit : state₀.2 = bsStage1 grad state₀.1.1.params) :
    (rk3AdamFSALRollout cfg (fun _ ↦ grad) hmax atol ρ n state₀).1 =
        rk3AdamRollout cfg (fun _ ↦ grad) hmax atol ρ n state₀.1 ∧
      (rk3AdamFSALRollout cfg (fun _ ↦ grad) hmax atol ρ n state₀).2 =
        bsStage1 grad
          (rk3AdamRollout cfg (fun _ ↦ grad) hmax atol ρ n state₀.1).1.params := by
  induction n with
  | zero => rw [rk3AdamFSALRollout_zero, rk3AdamRollout_zero]; exact ⟨rfl, hinit⟩
  | succ n ih =>
    rcases ih with ⟨h1, h2⟩
    rw [rk3AdamFSALRollout_succ, rk3AdamRollout_succ, rk3AdamFSALStep_def]
    dsimp only
    rw [h1, h2, rk3AdamStep_def, rk3AdamNormalizedError_def, rk3AdamGrad2_def]
    dsimp only
    rw [rk3AdamGrad3_def]
    dsimp only
    refine ⟨rfl, ?_⟩
    simp only [bsStage1_def]

/-- **Proposition 1 — Bit-Identical FSAL Iterates on Autonomous Vector
Fields**:
under `state₀.2 = bsStage1 grad state₀.1.1.params`, `0 ≤ cfg.lr`, `0.1 * cfg.lr ≤ 2 * state₀.1.2`,
and `state₀.1.2 ≤ hmax`, any two relative tolerances `ρ₁, ρ₂` for which saturation
`0 < err_k ≤ (0.9 / 2)^3` holds along `rk3AdamRollout cfg (fun _ ↦ grad) hmax atol ρ₁/ρ₂` for
all `k < n` yield identical `rk3AdamFSALRollout` states at step `n`. -/
theorem rk3AdamFSALRollout_bitIdentical_of_saturated [Fintype ι] (cfg : AdamParams)
    (grad : (ι → ℝ) → (ι → ℝ)) {hmax atol ρ₁ ρ₂ : ℝ}
    (state₀ : (AdamState ι × ℝ) × (ι → ℝ)) (n : ℕ)
    (hinit : state₀.2 = bsStage1 grad state₀.1.1.params)
    (hlr : 0 ≤ cfg.lr) (hh₀_lr : (1 / 10 : ℝ) * cfg.lr ≤ 2 * state₀.1.2)
    (hh₀_le : state₀.1.2 ≤ hmax)
    (hsat₁ : ∀ k < n,
      let s := rk3AdamRollout cfg (fun _ ↦ grad) hmax atol ρ₁ k state₀.1
      0 < rk3AdamNormalizedError cfg grad atol ρ₁ s.2 s.1 ∧
        rk3AdamNormalizedError cfg grad atol ρ₁ s.2 s.1 ≤ saturationThreshold)
    (hsat₂ : ∀ k < n,
      let s := rk3AdamRollout cfg (fun _ ↦ grad) hmax atol ρ₂ k state₀.1
      0 < rk3AdamNormalizedError cfg grad atol ρ₂ s.2 s.1 ∧
        rk3AdamNormalizedError cfg grad atol ρ₂ s.2 s.1 ≤ saturationThreshold) :
    rk3AdamFSALRollout cfg (fun _ ↦ grad) hmax atol ρ₁ n state₀ =
      rk3AdamFSALRollout cfg (fun _ ↦ grad) hmax atol ρ₂ n state₀ := by
  have h1 := rk3AdamFSALRollout_autonomous_eq cfg grad hmax atol ρ₁ n state₀ hinit
  have h2 := rk3AdamFSALRollout_autonomous_eq cfg grad hmax atol ρ₂ n state₀ hinit
  have hroll :
      rk3AdamRollout cfg (fun _ ↦ grad) hmax atol ρ₁ n state₀.1 =
        rk3AdamRollout cfg (fun _ ↦ grad) hmax atol ρ₂ n state₀.1 :=
    rk3AdamRollout_bitIdentical_of_saturated cfg (fun _ ↦ grad) state₀.1 n
      hlr hh₀_lr hh₀_le hsat₁ hsat₂
  ext1
  · rw [h1.1, h2.1, hroll]
  · rw [h1.2, h2.2, hroll]

/-- Under stochastic minibatch sampling (`grad_prev` followed by `grad_curr`), the cached FSAL
stage `state_mid.2` differs from `bsStage1 grad_curr θ_mid` by `grad_prev θ_mid - grad_curr θ_mid`,
perturbing `rk3AveragedGrad` by `(2 / 9) • (grad_prev θ_mid - grad_curr θ_mid)`, while agreement
`grad_prev θ_mid = grad_curr θ_mid` recovers `rk3AdamStep`. -/
theorem rk3AdamFSALStep_minibatch_perturbation [Fintype ι] (cfg : AdamParams)
    (grad_prev grad_curr : (ι → ℝ) → (ι → ℝ)) (hmax atol ρ : ℝ)
    (state₀ : (AdamState ι × ℝ) × (ι → ℝ)) :
    let state_mid := rk3AdamFSALStep cfg grad_prev hmax atol ρ state₀
    let θ_mid := state_mid.1.1.params
    state_mid.2 - bsStage1 grad_curr θ_mid = grad_prev θ_mid - grad_curr θ_mid ∧
      (∀ k₂ k₃ : ι → ℝ,
        rk3AveragedGrad state_mid.2 k₂ k₃ -
            rk3AveragedGrad (bsStage1 grad_curr θ_mid) k₂ k₃ =
          (2 / 9 : ℝ) • (grad_prev θ_mid - grad_curr θ_mid)) ∧
      (grad_prev θ_mid = grad_curr θ_mid →
        (rk3AdamFSALStep cfg grad_curr hmax atol ρ state_mid).1 =
          rk3AdamStep cfg grad_curr hmax atol ρ state_mid.1) := by
  dsimp only
  set state_mid := rk3AdamFSALStep cfg grad_prev hmax atol ρ state₀
  set θ_mid := state_mid.1.1.params
  have hcache : state_mid.2 = grad_prev θ_mid := by
    dsimp only [state_mid, θ_mid]
    rw [rk3AdamFSALStep_snd, rk3AdamFSALStep_fst]
  refine ⟨by rw [hcache, bsStage1_def], fun k₂ k₃ ↦ ?_, fun heq ↦ ?_⟩
  · rw [hcache]
    exact (minibatch_fsal_reuse_grad3_perturbation grad_prev grad_curr θ_mid k₂ k₃).1
  · have hstage1 : state_mid.2 = bsStage1 grad_curr θ_mid := by rw [hcache, bsStage1_def, heq]
    rw [rk3AdamFSALStep_fst, hstage1]
    dsimp only [θ_mid]
    rw [rk3AdamStep_def, rk3AdamNormalizedError_def, rk3AdamGrad2_def]
    dsimp only
    rw [rk3AdamGrad3_def]

end FSALRollout

/-- Gradient evaluations per `n` steps without FSAL (stochastic minibatch regime): `4 * n`. -/
def stochasticRK3EvalCount (n : ℕ) : ℕ := 4 * n

/-- Definitional unfolding of `stochasticRK3EvalCount`. -/
theorem stochasticRK3EvalCount_def (n : ℕ) : stochasticRK3EvalCount n = 4 * n := by rfl

/-- Gradient evaluations per `n` steps with valid FSAL caching (autonomous full-batch regime):
`0` for `n = 0` and `1 + 3 * n` for `n ≥ 1`. -/
def fullBatchFSALEvalCount (n : ℕ) : ℕ := if n = 0 then 0 else 1 + 3 * n

/-- Definitional unfolding of `fullBatchFSALEvalCount`. -/
theorem fullBatchFSALEvalCount_def (n : ℕ) :
    fullBatchFSALEvalCount n = if n = 0 then 0 else 1 + 3 * n := by rfl

/-- For `n ≥ 2`, full-batch FSAL caching uses strictly fewer gradient evaluations than stochastic
non-FSAL RK3 (`1 + 3 * n < 4 * n`). -/
theorem fullBatchFSALEvalCount_lt_stochastic {n : ℕ} (hn : 2 ≤ n) :
    fullBatchFSALEvalCount n < stochasticRK3EvalCount n := by
  rw [fullBatchFSALEvalCount_def, stochasticRK3EvalCount_def,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
  omega

/-! ### Section 5 Diagnostics: Cause 1 (No Rejection Branch) and Cause 3 (Mixed-Map Error) -/

/-- **Cause 1 diagnostic ("1. No rejection branch", Section 5)**: `rk3AdamStep` unconditionally
accepts the Adam-preconditioned update and increments the step counter `state.1.step + 1`,
regardless of the normalized error estimate. -/
theorem rk3AdamStep_always_accepts {ι : Type*} [Fintype ι] (cfg : AdamParams)
    (grad : (ι → ℝ) → (ι → ℝ)) (hmax atol ρ : ℝ) (state : AdamState ι × ℝ) :
    (rk3AdamStep cfg grad hmax atol ρ state).1 =
        adamStep { cfg with lr := state.2 } state.1 (rk3AdamGrad3 grad state.2 state.1) ∧
      (rk3AdamStep cfg grad hmax atol ρ state).1.step = state.1.step + 1 := by
  rw [rk3AdamStep_fst, adamStep_step]
  exact ⟨rfl, rfl⟩

/-- **Cause 1 diagnostic ("1. No rejection branch", Section 5)**: whenever `0 < state.2`,
`0.1 * cfg.lr < state.2`, and `1 < rk3AdamNormalizedError cfg grad atol ρ state.2 state.1`,
the controller strictly shrinks the next step size (`< state.2`) while `rk3AdamStep` still accepts
the Adam-preconditioned update and increments `state.1.step`. -/
theorem rk3AdamStep_accepts_despite_large_error {ι : Type*} [Fintype ι] (cfg : AdamParams)
    (grad : (ι → ℝ) → (ι → ℝ)) (hmax atol ρ : ℝ) (state : AdamState ι × ℝ)
    (hh_pos : 0 < state.2) (hlr_lt : (1 / 10 : ℝ) * cfg.lr < state.2)
    (herr : 1 < rk3AdamNormalizedError cfg grad atol ρ state.2 state.1) :
    (rk3AdamStep cfg grad hmax atol ρ state).2 < state.2 ∧
      (rk3AdamStep cfg grad hmax atol ρ state).1 =
        adamStep { cfg with lr := state.2 } state.1 (rk3AdamGrad3 grad state.2 state.1) ∧
      (rk3AdamStep cfg grad hmax atol ρ state).1.step = state.1.step + 1 := by
  set err := rk3AdamNormalizedError cfg grad atol ρ state.2 state.1
  have herr_nonneg : 0 ≤ err := by linarith
  have hpow_gt : 1 < err ^ (1 / 3 : ℝ) := Real.one_lt_rpow herr (by norm_num)
  have hinv_lt : err ^ (-(1 / 3 : ℝ)) < 1 := by
    rw [Real.rpow_neg herr_nonneg]
    exact inv_lt_one_of_one_lt₀ hpow_gt
  have hgf_lt : growthFactor err < 1 := by
    rw [growthFactor_def]
    refine lt_of_le_of_lt (min_le_left _ _) (max_lt ?_ (by norm_num))
    nlinarith
  have hstep_lt : (rk3AdamStep cfg grad hmax atol ρ state).2 < state.2 := by
    rw [rk3AdamStep_snd, controllerNextStep_def, clipStep_def]
    exact lt_of_le_of_lt (min_le_left _ _)
      (max_lt (mul_lt_of_lt_one_right hh_pos hgf_lt) hlr_lt)
  exact ⟨hstep_lt, rk3AdamStep_always_accepts cfg grad hmax atol ρ state⟩

/-- **Cause 3 embedded gradient discrepancy (Section 5, "3. Inconsistent estimate")**:
evaluating `k₄` at `st'.params` rather than `st.params - h • g₃` shifts `rk3AdamGrad2` by
`(1 / 8) • (grad st'.params - grad (st.params - h • g₃))`. -/
theorem rk3AdamGrad2_sub_rawRK2 {ι : Type*} (cfg : AdamParams) (grad : (ι → ℝ) → (ι → ℝ))
    (h : ℝ) (st : AdamState ι) :
    let k₁ := bsStage1 grad st.params
    let k₂ := bsStage2 grad h st.params k₁
    let k₃ := bsStage3 grad h st.params k₂
    let g₃ := rk3AveragedGrad k₁ k₂ k₃
    let st' := adamStep { cfg with lr := h } st g₃
    rk3AdamGrad2 cfg grad h st - rk2EmbeddedGrad k₁ k₂ k₃ (grad (st.params - h • g₃)) =
      (1 / 8 : ℝ) • (grad st'.params - grad (st.params - h • g₃)) := by
  dsimp only
  rw [rk3AdamGrad2_def]
  dsimp only
  rw [rk2EmbeddedGrad_def, rk2EmbeddedGrad_def]
  module

/-- **Cause 3 embedded error-vector discrepancy (Section 5, "3. Inconsistent estimate")**:
`h • (g₃ - rk3AdamGrad2 cfg grad h st)` differs from `bogackiShampineTableau.errorEstimate (-grad)
h st.params (bogackiShampineTableau.explicitStages (-grad) h st.params)` by
`(h / 8) • (grad (st.params - h • g₃) - grad st'.params)`. -/
theorem rk3AdamErrorVec_sub_bogackiShampine {ι : Type*} (cfg : AdamParams)
    (grad : (ι → ℝ) → (ι → ℝ)) (h : ℝ) (st : AdamState ι) :
    let g₃ := rk3AdamGrad3 grad h st
    let st' := adamStep { cfg with lr := h } st g₃
    h • (g₃ - rk3AdamGrad2 cfg grad h st) -
        bogackiShampineTableau.errorEstimate (-grad) h st.params
          (bogackiShampineTableau.explicitStages (-grad) h st.params) =
      (h / 8) • (grad (st.params - h • g₃) - grad st'.params) := by
  dsimp only
  rw [bogackiShampineTableau_errorEstimate_neg_grad, ButcherTableau.explicitStages_zero,
    bogackiShampineTableau_explicitStages_neg_grad_one,
    bogackiShampineTableau_explicitStages_neg_grad_two,
    bogackiShampineTableau_explicitStages_neg_grad_three]
  have hsub := rk3AdamGrad2_sub_rawRK2 cfg grad h st
  dsimp only at hsub
  rw [rk3AdamGrad3_def]
  dsimp only
  rw [bsStage1_def, bsStage2_def, bsStage3_def] at hsub ⊢
  have hsc : h * (1 / 8 : ℝ) = h / 8 := by ring
  rw [← smul_sub, sub_sub_sub_cancel_left, ← neg_sub, hsub, smul_neg, smul_smul, hsc, ← smul_neg,
    neg_sub]

/-! ### Post-Pinning Reduction to Fixed-Step Adam (Section 5) -/

/-- **Post-pinning reduction to fixed-step Adam (Section 5)**: starting from
`(AdamState.init θ₀, h₀)` under saturation (`0 < err_k ≤ saturationThreshold`), from
`t₀ = ⌈log₂(hmax / h₀)⌉₊` onward `(rk3AdamRollout ... (t₀ + m) ...).1` coincides identically with
`adamRollout { cfg with lr := hmax }`. -/
theorem rk3AdamRollout_eq_adamRollout_of_saturated_from_pinning {ι : Type*} [Fintype ι]
    (cfg : AdamParams) (grad : ℕ → (ι → ℝ) → (ι → ℝ)) {hmax atol ρ h₀ : ℝ}
    (θ₀ : ι → ℝ) (m : ℕ) (hlr : 0 ≤ cfg.lr) (hh₀_pos : 0 < h₀)
    (hh₀_lr : (1 / 10 : ℝ) * cfg.lr ≤ 2 * h₀) (hh₀_le : h₀ ≤ hmax)
    (hsat : ∀ k < ⌈Real.logb 2 (hmax / h₀)⌉₊ + m,
      let s := rk3AdamRollout cfg grad hmax atol ρ k (AdamState.init θ₀, h₀)
      0 < rk3AdamNormalizedError cfg (grad k) atol ρ s.2 s.1 ∧
        rk3AdamNormalizedError cfg (grad k) atol ρ s.2 s.1 ≤ saturationThreshold) :
    let t₀ := ⌈Real.logb 2 (hmax / h₀)⌉₊
    (rk3AdamRollout cfg grad hmax atol ρ (t₀ + m) (AdamState.init θ₀, h₀)).1 =
      adamRollout { cfg with lr := hmax }
        (fun k θ ↦ rk3AdamGrad3 (grad k) hmax (AdamState.init θ)) m
        (rk3AdamRollout cfg grad hmax atol ρ t₀ (AdamState.init θ₀, h₀)).1 := by
  dsimp only
  set t₀ := ⌈Real.logb 2 (hmax / h₀)⌉₊
  set state₀ : AdamState ι × ℝ := (AdamState.init θ₀, h₀)
  have hstep : ∀ k : ℕ, (rk3AdamRollout cfg grad hmax atol ρ k state₀).1.step = k := by
    intro k
    induction k with
    | zero => simp [state₀]
    | succ k ih => rw [rk3AdamRollout_succ, rk3AdamStep_fst, adamStep_step, ih]
  have hmain : ∀ j ≤ m,
      (rk3AdamRollout cfg grad hmax atol ρ (t₀ + j) state₀).1 =
        adamRollout { cfg with lr := hmax }
          (fun k θ ↦ rk3AdamGrad3 (grad k) hmax (AdamState.init θ)) j
          (rk3AdamRollout cfg grad hmax atol ρ t₀ state₀).1 := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hj_le : j ≤ m := Nat.le_of_succ_le hj
      have hsnd : (rk3AdamRollout cfg grad hmax atol ρ (t₀ + j) state₀).2 = hmax :=
        rk3AdamRollout_snd_eq_hmax_of_saturated cfg grad state₀ (t₀ + j) hlr hh₀_pos
          hh₀_lr hh₀_le (fun k hk ↦ hsat k (lt_of_lt_of_le hk (Nat.add_le_add_left hj_le t₀)))
          (Nat.le_add_right t₀ j)
      rw [← Nat.add_assoc, rk3AdamRollout_succ, rk3AdamStep_fst, hsnd,
        adamRollout_succ, ← ih hj_le, hstep (t₀ + j)]
      congr 1
      simp only [rk3AdamGrad3_def, AdamState.init_params]
  exact hmain m le_rfl

/-- **Delayed-pinning reduction to fixed-step Adam (Section 5.1 `\label{sec:sweep}`)**:
if `rk3AdamRollout` reaches step size `hmax` at step `t₀` (`0 ≤ hmax`,
`(1 / 10) * cfg.lr ≤ 2 * hmax`, `state₀.1.step = 0`) and remains saturated
(`0 < err_k ≤ saturationThreshold`) for `t₀ ≤ k < t₀ + m`, then for every `j ≤ m`, the step size
stays pinned at `hmax` and the Adam state trajectory from `t₀` onward coincides with
`adamRollout { cfg with lr := hmax }`. -/
theorem rk3AdamRollout_eq_adamRollout_of_pinned_at {ι : Type*} [Fintype ι]
    (cfg : AdamParams) (grad : ℕ → (ι → ℝ) → (ι → ℝ)) {hmax atol ρ : ℝ}
    (state₀ : AdamState ι × ℝ) (t₀ m : ℕ) (hinit_step : state₀.1.step = 0)
    (hhmax : 0 ≤ hmax) (hhmax_lr : (1 / 10 : ℝ) * cfg.lr ≤ 2 * hmax)
    (hpin₀ : (rk3AdamRollout cfg grad hmax atol ρ t₀ state₀).2 = hmax)
    (hsat : ∀ k, t₀ ≤ k → k < t₀ + m →
      let s := rk3AdamRollout cfg grad hmax atol ρ k state₀
      0 < rk3AdamNormalizedError cfg (grad k) atol ρ s.2 s.1 ∧
        rk3AdamNormalizedError cfg (grad k) atol ρ s.2 s.1 ≤ saturationThreshold) :
    ∀ j ≤ m,
      (rk3AdamRollout cfg grad hmax atol ρ (t₀ + j) state₀).2 = hmax ∧
      (rk3AdamRollout cfg grad hmax atol ρ (t₀ + j) state₀).1 =
        adamRollout { cfg with lr := hmax }
          (fun k θ ↦ rk3AdamGrad3 (grad k) hmax (AdamState.init θ)) j
          (rk3AdamRollout cfg grad hmax atol ρ t₀ state₀).1 := by
  have hstep : ∀ k : ℕ, (rk3AdamRollout cfg grad hmax atol ρ k state₀).1.step = k := by
    intro k
    induction k with
    | zero => simpa using hinit_step
    | succ k ih => rw [rk3AdamRollout_succ, rk3AdamStep_fst, adamStep_step, ih]
  intro j hj
  induction j with
  | zero => exact ⟨hpin₀, by simp⟩
  | succ j ih =>
    have hj_le : j ≤ m := Nat.le_of_succ_le hj
    rcases ih hj_le with ⟨hsnd_j, hfst_j⟩
    have hsat_j := hsat (t₀ + j) (Nat.le_add_right t₀ j) (by omega)
    dsimp only at hsat_j
    rw [hsnd_j] at hsat_j
    refine ⟨?_, ?_⟩
    · rw [← Nat.add_assoc, rk3AdamRollout_succ, rk3AdamStep_snd, hsnd_j,
        saturatedStep_hmax_fixedPoint hhmax hhmax_lr hsat_j.1 hsat_j.2]
    · rw [← Nat.add_assoc, rk3AdamRollout_succ, rk3AdamStep_fst, hsnd_j,
        adamRollout_succ, ← hfst_j, hstep (t₀ + j)]
      congr 1
      simp only [rk3AdamGrad3_def, AdamState.init_params]

/-! ### Delayed Saturation and Section 5.1 Hyperparameter Sweep Cube -/

/-- **Delayed controller saturation (Section 5.1)**: if saturation holds for `t₀ ≤ k < t` with
`0 < h t₀`, `(1 / 10) * lr ≤ 2 * h t₀`, and `h t₀ ≤ hmax`, then `h t = hmax` for all
`t ≥ t₀ + ⌈log₂(hmax / h t₀)⌉₊`. -/
theorem saturatedStep_eq_hmax_from_step {lr hmax : ℝ} {h err : ℕ → ℝ} {t₀ t : ℕ}
    (hlr_nonneg : 0 ≤ lr) (hht0_pos : 0 < h t₀)
    (hht0_lr : (1 / 10 : ℝ) * lr ≤ 2 * h t₀) (hht0_le : h t₀ ≤ hmax)
    (hstep : ∀ k, t₀ ≤ k → k < t → h (k + 1) = controllerNextStep lr hmax (h k) (err k))
    (hsat : ∀ k, t₀ ≤ k → k < t → 0 < err k ∧ err k ≤ saturationThreshold)
    (ht : t₀ + ⌈Real.logb 2 (hmax / h t₀)⌉₊ ≤ t) :
    h t = hmax := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right t₀ _) ht)
  have hm : ⌈Real.logb 2 (hmax / (fun j ↦ h (t₀ + j)) 0)⌉₊ ≤ m := by simpa using ht
  have hres := saturatedStep_eq_hmax_of_nat_ceil_logb_le (h := fun j ↦ h (t₀ + j))
    (err := fun j ↦ err (t₀ + j)) hlr_nonneg hht0_pos (by simpa using hht0_lr)
    (by simpa using hht0_le)
    (fun k hk ↦ by
      simpa [Nat.add_assoc] using hstep (t₀ + k) (Nat.le_add_right t₀ k) (by omega))
    (fun k hk ↦ hsat (t₀ + k) (Nat.le_add_right t₀ k) (by omega)) hm
  simpa using hres

private lemma sweep_cell_pinning {lr : ℝ} (h₀ hmax : ℝ) (k_pin : ℕ)
    (hlr : 0 < lr) (hh₀_pos : 0 < h₀) (hh₀_lr : (1 / 10 : ℝ) * lr ≤ 2 * h₀)
    (hdiv : hmax / h₀ = (2 : ℝ) ^ k_pin) :
    0 < h₀ ∧ (1 / 10 : ℝ) * lr ≤ 2 * h₀ ∧ h₀ ≤ hmax ∧
      ⌈Real.logb 2 (hmax / h₀)⌉₊ = k_pin ∧
      (∀ (h err : ℕ → ℝ) (t : ℕ), h 0 = h₀ →
        (∀ k < t, h (k + 1) = controllerNextStep lr hmax (h k) (err k)) →
        (∀ k < t, 0 < err k ∧ err k ≤ saturationThreshold) →
        k_pin ≤ t → h t = hmax) := by
  have hh₀_le : h₀ ≤ hmax := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k_pin := one_le_pow₀ (by norm_num)
    rw [← hdiv] at h1
    exact (one_le_div hh₀_pos).mp h1
  have hceil : ⌈Real.logb 2 (hmax / h₀)⌉₊ = k_pin := by
    rw [hdiv, ← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num), Nat.ceil_natCast]
  refine ⟨hh₀_pos, hh₀_lr, hh₀_le, hceil, fun h err t hh0 hstep hsat ht ↦ ?_⟩
  rw [← hh0] at hh₀_pos hh₀_lr hh₀_le hceil
  exact saturatedStep_eq_hmax_of_nat_ceil_logb_le hlr.le hh₀_pos hh₀_lr hh₀_le hstep hsat
    (hceil ▸ ht)

/-- **Section 5.1 hyperparameter-sweep cube pinning**: for `0 < lr`, every
`(h₀, hmax)` in `{(1/2)*lr, lr, 2*lr} × {2*lr, 8*lr}` satisfies `0 < h₀`, `(1/10)*lr ≤ 2*h₀`,
`h₀ ≤ hmax`, and under saturation `h t = hmax` for all `t ≥ 4`, with exact thresholds `2, 1, 0`
for `2 * lr` and `4, 3, 2` for `8 * lr`. -/
theorem section5_sweep_cube_pinned {lr : ℝ} (hlr : 0 < lr) :
    let P : ℝ → ℝ → ℕ → Prop := fun h₀ hmax k_pin ↦
      ∀ (h err : ℕ → ℝ) (t : ℕ), h 0 = h₀ →
        (∀ k < t, h (k + 1) = controllerNextStep lr hmax (h k) (err k)) →
        (∀ k < t, 0 < err k ∧ err k ≤ saturationThreshold) → k_pin ≤ t → h t = hmax
    (∀ h₀ ∈ ({(1 / 2 : ℝ) * lr, lr, 2 * lr} : Set ℝ),
      ∀ hmax ∈ ({2 * lr, 8 * lr} : Set ℝ),
        0 < h₀ ∧ (1 / 10 : ℝ) * lr ≤ 2 * h₀ ∧ h₀ ≤ hmax ∧
          ⌈Real.logb 2 (hmax / h₀)⌉₊ ≤ 4 ∧ P h₀ hmax 4) ∧
    (⌈Real.logb 2 ((2 * lr) / ((1 / 2 : ℝ) * lr))⌉₊ = 2 ∧
      ⌈Real.logb 2 ((2 * lr) / lr)⌉₊ = 1 ∧
      ⌈Real.logb 2 ((2 * lr) / (2 * lr))⌉₊ = 0 ∧
      ⌈Real.logb 2 ((8 * lr) / ((1 / 2 : ℝ) * lr))⌉₊ = 4 ∧
      ⌈Real.logb 2 ((8 * lr) / lr)⌉₊ = 3 ∧
      ⌈Real.logb 2 ((8 * lr) / (2 * lr))⌉₊ = 2) ∧
    (P ((1 / 2 : ℝ) * lr) (2 * lr) 2 ∧ P lr (2 * lr) 1 ∧ P (2 * lr) (2 * lr) 0 ∧
      P ((1 / 2 : ℝ) * lr) (8 * lr) 4 ∧ P lr (8 * lr) 3 ∧ P (2 * lr) (8 * lr) 2) := by
  dsimp only
  have c1 := sweep_cell_pinning ((1 / 2 : ℝ) * lr) (2 * lr) 2 hlr (by linarith) (by linarith)
    (by rw [mul_div_mul_right _ _ hlr.ne']; norm_num)
  have c2 := sweep_cell_pinning lr (2 * lr) 1 hlr hlr (by linarith)
    (by rw [mul_div_cancel_right₀ _ hlr.ne']; norm_num)
  have c3 := sweep_cell_pinning (2 * lr) (2 * lr) 0 hlr (by linarith) (by linarith)
    (by rw [div_self (mul_ne_zero two_ne_zero hlr.ne')]; norm_num)
  have c4 := sweep_cell_pinning ((1 / 2 : ℝ) * lr) (8 * lr) 4 hlr (by linarith) (by linarith)
    (by rw [mul_div_mul_right _ _ hlr.ne']; norm_num)
  have c5 := sweep_cell_pinning lr (8 * lr) 3 hlr hlr (by linarith)
    (by rw [mul_div_cancel_right₀ _ hlr.ne']; norm_num)
  have c6 := sweep_cell_pinning (2 * lr) (8 * lr) 2 hlr (by linarith) (by linarith)
    (by rw [mul_div_mul_right _ _ hlr.ne']; norm_num)
  refine ⟨?_, ⟨c1.2.2.2.1, c2.2.2.2.1, c3.2.2.2.1, c4.2.2.2.1, c5.2.2.2.1, c6.2.2.2.1⟩,
    ⟨c1.2.2.2.2, c2.2.2.2.2, c3.2.2.2.2, c4.2.2.2.2, c5.2.2.2.2, c6.2.2.2.2⟩⟩
  intro h₀ hh₀ hmax hhmax
  rcases hh₀ with rfl | rfl | rfl <;> rcases hhmax with rfl | rfl
  · exact ⟨c1.1, c1.2.1, c1.2.2.1, by omega, fun h err t h0 hs hsat ht ↦
      c1.2.2.2.2 h err t h0 hs hsat (by omega)⟩
  · exact ⟨c4.1, c4.2.1, c4.2.2.1, by omega, fun h err t h0 hs hsat ht ↦
      c4.2.2.2.2 h err t h0 hs hsat (by omega)⟩
  · exact ⟨c2.1, c2.2.1, c2.2.2.1, by omega, fun h err t h0 hs hsat ht ↦
      c2.2.2.2.2 h err t h0 hs hsat (by omega)⟩
  · exact ⟨c5.1, c5.2.1, c5.2.2.1, by omega, fun h err t h0 hs hsat ht ↦
      c5.2.2.2.2 h err t h0 hs hsat (by omega)⟩
  · exact ⟨c3.1, c3.2.1, c3.2.2.1, by omega, fun h err t h0 hs hsat ht ↦
      c3.2.2.2.2 h err t h0 hs hsat (by omega)⟩
  · exact ⟨c6.1, c6.2.1, c6.2.2.1, by omega, fun h err t h0 hs hsat ht ↦
      c6.2.2.2.2 h err t h0 hs hsat (by omega)⟩

end Papers.arxiv_2607_14516
