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

public import Papers.arxiv_2607_14516.RepairedController
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Repaired Multi-Step Rollouts, Fixed-Step Control, and Preconditioned SGLD Law

Formalization of Section 6 repaired controller rollouts, `FixedStep-RK3Adam` control, and
Section 7 preconditioned SGLD Gaussian transition law
(`\label{sec:temperature}`, Equation (3)) from Akhilesh Gogikar, *"Adaptive Runge-Kutta Step
Control Buys Training Loss, Not Generalization: An Honest Compute-Matched Study of RK-Adam
Optimizers"* (`arXiv:2607.14516v1`), under standard Lean axioms.

## Main declarations

- **Applied-update & accepted FSAL (Section 6)**: `adamStep_params_eq_sub_appliedDirection`,
  `fixedRK3AdamAppliedError_eq_params_diff`, `repairedPureRK3Step_fsal_valid_of_accept`,
  `repairedPureRK3Step_fsal_stage_eq_of_accept`.
- **`FixedStep-RK3Adam` control (`\label{tab:hmaxcontrol}`, Table 4)**:
  `fixedScheduleRK3AdamRollout_const_of_init_hmax`.
- **Repaired rollouts, rejection contraction, & budget counts**: `repairedPureRK3Rollout`,
  `repairedPureRK3Rollout_zero`, `repairedPureRK3Rollout_succ`,
  `repairedPureRK3Rollout_fst_of_rejects`, `repairedPureRK3Rollout_snd_le_of_rejects`,
  `repairedPureRK3Rollout_snd_eq_hmax_of_saturated`, `rk3AdamStep_ne_fixedRK3AdamStep_of_reject`,
  `fixedRK3AdamRollout`, `fixedRK3AdamRollout_zero`, `fixedRK3AdamRollout_succ`,
  `fixedRK3AdamRollout_fst_of_rejects`, `fixedRK3AdamRollout_snd_le_of_rejects`,
  `fixedRK3AdamAcceptCount`, `fixedRK3AdamAcceptCount_zero`, `fixedRK3AdamAcceptCount_succ`,
  `fixedRK3AdamAcceptCount_eq_of_accepts`, `fixedRK3AdamRejectCount`,
  `fixedRK3AdamRejectCount_zero`, `fixedRK3AdamRejectCount_succ`,
  `fixedRK3AdamAcceptCount_add_rejectCount`, `fixedRK3AdamRollout_step_eq_acceptCount`,
  `fixedRK3AdamRollout_eq_fixedSchedule_of_saturated`.
- **pSGLD Gaussian pushforward law (Section 7, Eq. (3))**: `pSGLDVariance`,
  `pSGLDVariance_def`, `pSGLDVariance_nonneg`, `pSGLDVariance_strictMono_temp`,
  `pSGLDStep_gaussian_law`, `pSGLDStep_gaussian_law_temp_zero`, `pSGLDStep_pi_gaussian_law`.

## Source correspondence

- `main.tex` (`arXiv:2607.14516v1`): Section 6, Table 4, and Section 7
  (`\label{sec:temperature}`, Eq. (3)).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_14516

open NumericalAnalysis Optimization MeasureTheory ProbabilityTheory

/-! ### Applied-Update Characterization and Accepted-Step FSAL Validity (Section 6) -/

section AppliedUpdateAndFSAL

variable {ι : Type*}

/-- Parameter update of `adamStep { cfg with lr := h } st g` expressed in terms of the applied
Adam direction `adamAppliedDirection { cfg with lr := h } st g` (Section 6). -/
theorem adamStep_params_eq_sub_appliedDirection (cfg : AdamParams) (h : ℝ) (st : AdamState ι)
    (g : ι → ℝ) (i : ι) :
    (adamStep { cfg with lr := h } st g).params i =
      st.params i - h * adamAppliedDirection { cfg with lr := h } st g i := by
  rw [adamStep_params_eq_hat, adamAppliedDirection_def]

/-- Exact equivalence between `fixedRK3AdamAppliedError` and the tolerance-normalized RMS
difference between the actually-applied third-order Adam iterate `st₃'` and embedded second-order
Adam iterate `st₂'` (Section 6). -/
theorem fixedRK3AdamAppliedError_eq_params_diff [Fintype ι] (cfg : AdamParams)
    (grad : (ι → ℝ) → (ι → ℝ)) (atol ρ h : ℝ) (st : AdamState ι) :
    let g₃ := rk3AdamGrad3 grad h st
    let g₂ := rk3AdamGrad2 cfg grad h st
    let st₃' := adamStep { cfg with lr := h } st g₃
    let st₂' := adamStep { cfg with lr := h } st g₂
    fixedRK3AdamAppliedError cfg grad atol ρ h st =
      Real.sqrt
        ((∑ i : ι, ((st₂'.params i - st₃'.params i) / (atol + ρ * |st.params i|)) ^ 2) /
          (Fintype.card ι : ℝ)) := by
  dsimp only
  rw [fixedRK3AdamAppliedError_def, rmsNormalizedError_def]
  refine congrArg Real.sqrt (congrArg (· / (Fintype.card ι : ℝ)) ?_)
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [scaledErrorComponent_def,
    adamStep_params_eq_sub_appliedDirection cfg h st (rk3AdamGrad2 cfg grad h st) i,
    adamStep_params_eq_sub_appliedDirection cfg h st (rk3AdamGrad3 grad h st) i]
  ring

/-- Autonomous FSAL validity on an accepted `PureRK3(2)` step (Section 6): when
`pureRK3NormalizedError grad atol ρ state.2 state.1 ≤ 1`, the post-step gradient
`grad (repairedPureRK3Step grad lr hmax atol ρ state).1` matches the fourth-stage evaluation
`grad (state.1 - state.2 • rk3AveragedGrad k₁ k₂ k₃)` used in the embedded error estimate. -/
theorem repairedPureRK3Step_fsal_valid_of_accept [Fintype ι] (grad : (ι → ℝ) → (ι → ℝ))
    (lr hmax atol ρ : ℝ) (state : (ι → ℝ) × ℝ)
    (hacc : pureRK3NormalizedError grad atol ρ state.2 state.1 ≤ 1) :
    let k₁ := bsStage1 grad state.1
    let k₂ := bsStage2 grad state.2 state.1 k₁
    let k₃ := bsStage3 grad state.2 state.1 k₂
    grad (repairedPureRK3Step grad lr hmax atol ρ state).1 =
      grad (state.1 - state.2 • rk3AveragedGrad k₁ k₂ k₃) := by
  dsimp only
  rw [repairedPureRK3Step_fst_of_accept grad lr hmax atol ρ state hacc]

/-- On an accepted `PureRK3(2)` step, the Bogacki–Shampine FSAL stage gradient
`grad (bogackiShampineTableau.explicitStages (-grad) state.2 state.1 3)` equals the first stage
gradient `bsStage1 grad (repairedPureRK3Step grad lr hmax atol ρ state).1` of the next step. -/
theorem repairedPureRK3Step_fsal_stage_eq_of_accept [Fintype ι] (grad : (ι → ℝ) → (ι → ℝ))
    (lr hmax atol ρ : ℝ) (state : (ι → ℝ) × ℝ)
    (hacc : pureRK3NormalizedError grad atol ρ state.2 state.1 ≤ 1) :
    grad (bogackiShampineTableau.explicitStages (-grad) state.2 state.1 3) =
      bsStage1 grad (repairedPureRK3Step grad lr hmax atol ρ state).1 := by
  have hfsal := pureRK3_fsal_stage_valid grad state.2 state.1
  dsimp only at hfsal
  rw [hfsal]
  congr 1
  exact (repairedPureRK3Step_fst_of_accept grad lr hmax atol ρ state hacc).symm

end AppliedUpdateAndFSAL

/-! ### `FixedStep-RK3Adam` Control (`\label{tab:hmaxcontrol}`, Section 6) -/

section FixedStepControl

/-- Along `fixedScheduleRK3AdamRollout` initialized at step size `hmax ≥ 0`, the step size remains
pinned at `hmax` at every step `k`. -/
private lemma fixedScheduleRK3AdamRollout_snd_eq_hmax {ι : Type*} (cfg : AdamParams)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) {hmax : ℝ} (hhmax : 0 ≤ hmax) (k : ℕ) (θ₀ : ι → ℝ) :
    (fixedScheduleRK3AdamRollout cfg grad hmax k (AdamState.init θ₀, hmax)).2 = hmax := by
  rw [fixedScheduleRK3AdamRollout_snd cfg grad hhmax (AdamState.init θ₀, hmax) le_rfl k]
  exact min_eq_right (le_mul_of_one_le_left hhmax (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)))

/-- **`FixedStep-RK3Adam` control equivalence (`\label{tab:hmaxcontrol}`, Section 6)**:
When `0 ≤ hmax` and the doubling-schedule rollout `fixedScheduleRK3AdamRollout` starts from
`(AdamState.init θ₀, hmax)`, its step size stays identically `hmax` and its Adam state trajectory
coincides with a constant-learning-rate `adamRollout` at `lr = hmax` driven by the third-order
averaged gradient `rk3AdamGrad3 (grad k) hmax`. -/
theorem fixedScheduleRK3AdamRollout_const_of_init_hmax {ι : Type*} (cfg : AdamParams)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) {hmax : ℝ} (hhmax : 0 ≤ hmax) (n : ℕ) (θ₀ : ι → ℝ) :
    (fixedScheduleRK3AdamRollout cfg grad hmax n (AdamState.init θ₀, hmax)).2 = hmax ∧
      (fixedScheduleRK3AdamRollout cfg grad hmax n (AdamState.init θ₀, hmax)).1 =
        adamRollout { cfg with lr := hmax }
          (fun k θ ↦ rk3AdamGrad3 (grad k) hmax (AdamState.init θ)) n (AdamState.init θ₀) := by
  refine ⟨fixedScheduleRK3AdamRollout_snd_eq_hmax cfg grad hhmax n θ₀, ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have hsnd :
        (fixedScheduleRK3AdamRollout cfg grad hmax n (AdamState.init θ₀, hmax)).2 = hmax :=
      fixedScheduleRK3AdamRollout_snd_eq_hmax cfg grad hhmax n θ₀
    have hstep :
        (fixedScheduleRK3AdamRollout cfg grad hmax n (AdamState.init θ₀, hmax)).1.step = n := by
      rw [ih, adamRollout_step, AdamState.init_step, zero_add]
    rw [fixedScheduleRK3AdamRollout_succ, fixedScheduleRK3AdamStep_fst, hsnd, adamRollout_succ,
      ← ih, hstep]
    congr 1
    rw [rk3AdamGrad3_def, rk3AdamGrad3_def, AdamState.init_params]

end FixedStepControl

/-! ### Multi-Step Repaired Rollouts, Rejection Contraction, and Budget Counts (Section 6) -/

section RepairedRollouts

/-- Generic step-size contraction along `n` consecutive rejected controller updates. -/
private lemma controller_seq_snd_le_of_rejects (hseq errseq : ℕ → ℝ) (lr hmax : ℝ)
    (hstep : ∀ k, hseq (k + 1) = controllerNextStep lr hmax (hseq k) (errseq k))
    (n : ℕ) (hh₀ : 0 ≤ hseq 0) (hlr : (1 / 10 : ℝ) * lr ≤ (9 / 10 : ℝ) ^ n * hseq 0)
    (hrej : ∀ k < n, 1 < errseq k) :
    hseq n ≤ (9 / 10 : ℝ) ^ n * hseq 0 := by
  rcases lt_or_ge hmax 0 with hhmax | hhmax
  · cases n with
    | zero => simp
    | succ m =>
      rw [hstep m]
      have h1 := controllerNextStep_le_hmax lr hmax (hseq m) (errseq m)
      have h2 : (0 : ℝ) ≤ (9 / 10 : ℝ) ^ (m + 1) * hseq 0 := mul_nonneg (by positivity) hh₀
      linarith
  · have hh_nonneg : ∀ k, 0 ≤ hseq k := fun k ↦ by
      induction k with
      | zero => exact hh₀
      | succ k ih =>
        rw [hstep k, controllerNextStep_def, clipStep_def]
        exact le_min (le_max_of_le_left
          (mul_nonneg ih (le_trans (by norm_num) (one_half_le_growthFactor (errseq k))))) hhmax
    induction n with
    | zero => simp
    | succ n ih =>
      have hpow_le : (9 / 10 : ℝ) ^ (n + 1) * hseq 0 ≤ (9 / 10 : ℝ) ^ n * hseq 0 := by
        rw [pow_succ']
        nlinarith [show (0 : ℝ) ≤ (9 / 10 : ℝ) ^ n * hseq 0 by positivity]
      have hn_le := ih (hlr.trans hpow_le) (fun k hk ↦ hrej k (Nat.lt_succ_of_lt hk))
      have hgf := (growthFactor_le_nine_tenths_of_one_lt (hrej n (Nat.lt_succ_self n))).1
      have hmul : hseq n * growthFactor (errseq n) ≤ (9 / 10 : ℝ) ^ (n + 1) * hseq 0 := by
        rw [pow_succ']
        nlinarith [hh_nonneg n]
      rw [hstep n, controllerNextStep_def, clipStep_def]
      exact le_trans (min_le_left _ _) (max_le hmul hlr)

variable {ι : Type*} [Fintype ι]

/-- `n`-step rollout of the Section 6 repaired `PureRK3(2)` controller along `grad`. -/
noncomputable def repairedPureRK3Rollout (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (lr hmax atol ρ : ℝ) :
    ℕ → (ι → ℝ) × ℝ → (ι → ℝ) × ℝ
  | 0, state => state
  | n + 1, state =>
    repairedPureRK3Step (grad n) lr hmax atol ρ
      (repairedPureRK3Rollout grad lr hmax atol ρ n state)

@[simp, grind =] theorem repairedPureRK3Rollout_zero (grad : ℕ → (ι → ℝ) → (ι → ℝ))
    (lr hmax atol ρ : ℝ) (state : (ι → ℝ) × ℝ) :
    repairedPureRK3Rollout grad lr hmax atol ρ 0 state = state := by rfl

@[simp, grind =] theorem repairedPureRK3Rollout_succ (grad : ℕ → (ι → ℝ) → (ι → ℝ))
    (lr hmax atol ρ : ℝ) (n : ℕ) (state : (ι → ℝ) × ℝ) :
    repairedPureRK3Rollout grad lr hmax atol ρ (n + 1) state =
      repairedPureRK3Step (grad n) lr hmax atol ρ
        (repairedPureRK3Rollout grad lr hmax atol ρ n state) := by rfl

/-- If every step `< n` of `repairedPureRK3Rollout` is rejected (`1 < err`), `.1 = state₀.1`. -/
theorem repairedPureRK3Rollout_fst_of_rejects (grad : ℕ → (ι → ℝ) → (ι → ℝ))
    (lr hmax atol ρ : ℝ) (state₀ : (ι → ℝ) × ℝ) (n : ℕ)
    (hrej : ∀ k < n,
      let s := repairedPureRK3Rollout grad lr hmax atol ρ k state₀
      1 < pureRK3NormalizedError (grad k) atol ρ s.2 s.1) :
    (repairedPureRK3Rollout grad lr hmax atol ρ n state₀).1 = state₀.1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [repairedPureRK3Rollout_succ,
      repairedPureRK3Step_fst_of_reject (grad n) lr hmax atol ρ _ (hrej n (Nat.lt_succ_self n)),
      ih (fun k hk ↦ hrej k (Nat.lt_succ_of_lt hk))]

/-- Geometric step-size contraction across `n` consecutive rejected steps of
`repairedPureRK3Rollout`: `.2 ≤ (9 / 10) ^ n * state₀.2` (Section 6). -/
theorem repairedPureRK3Rollout_snd_le_of_rejects (grad : ℕ → (ι → ℝ) → (ι → ℝ))
    (lr hmax atol ρ : ℝ) (state₀ : (ι → ℝ) × ℝ) (n : ℕ) (hh₀ : 0 ≤ state₀.2)
    (hlr : (1 / 10 : ℝ) * lr ≤ (9 / 10 : ℝ) ^ n * state₀.2)
    (hrej : ∀ k < n,
      let s := repairedPureRK3Rollout grad lr hmax atol ρ k state₀
      1 < pureRK3NormalizedError (grad k) atol ρ s.2 s.1) :
    (repairedPureRK3Rollout grad lr hmax atol ρ n state₀).2 ≤ (9 / 10 : ℝ) ^ n * state₀.2 := by
  refine controller_seq_snd_le_of_rejects
    (fun k ↦ (repairedPureRK3Rollout grad lr hmax atol ρ k state₀).2)
    (fun k ↦ pureRK3NormalizedError (grad k) atol ρ
      (repairedPureRK3Rollout grad lr hmax atol ρ k state₀).2
      (repairedPureRK3Rollout grad lr hmax atol ρ k state₀).1)
    lr hmax (fun k ↦ ?_) n hh₀ hlr hrej
  simp only [repairedPureRK3Rollout_succ, repairedPureRK3Step_def]
  split_ifs <;> rfl

/-- `n`-step rollout of the Section 6 repaired `FixedRK3Adam` controller along `grad`. -/
noncomputable def fixedRK3AdamRollout (cfg : AdamParams) (grad : ℕ → (ι → ℝ) → (ι → ℝ))
    (hmax atol ρ : ℝ) : ℕ → AdamState ι × ℝ → AdamState ι × ℝ
  | 0, state => state
  | n + 1, state =>
    fixedRK3AdamStep cfg (grad n) hmax atol ρ
      (fixedRK3AdamRollout cfg grad hmax atol ρ n state)

@[simp, grind =] theorem fixedRK3AdamRollout_zero (cfg : AdamParams)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (hmax atol ρ : ℝ) (state : AdamState ι × ℝ) :
    fixedRK3AdamRollout cfg grad hmax atol ρ 0 state = state := by rfl

@[simp, grind =] theorem fixedRK3AdamRollout_succ (cfg : AdamParams)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (hmax atol ρ : ℝ) (n : ℕ) (state : AdamState ι × ℝ) :
    fixedRK3AdamRollout cfg grad hmax atol ρ (n + 1) state =
      fixedRK3AdamStep cfg (grad n) hmax atol ρ
        (fixedRK3AdamRollout cfg grad hmax atol ρ n state) := by rfl

/-- If every step `< n` of `fixedRK3AdamRollout` is rejected (`1 < err`), `.1 = state₀.1`. -/
theorem fixedRK3AdamRollout_fst_of_rejects (cfg : AdamParams) (grad : ℕ → (ι → ℝ) → (ι → ℝ))
    (hmax atol ρ : ℝ) (state₀ : AdamState ι × ℝ) (n : ℕ)
    (hrej : ∀ k < n,
      let s := fixedRK3AdamRollout cfg grad hmax atol ρ k state₀
      1 < fixedRK3AdamAppliedError cfg (grad k) atol ρ s.2 s.1) :
    (fixedRK3AdamRollout cfg grad hmax atol ρ n state₀).1 = state₀.1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [fixedRK3AdamRollout_succ,
      fixedRK3AdamStep_fst_of_reject cfg (grad n) hmax atol ρ _ (hrej n (Nat.lt_succ_self n)),
      ih (fun k hk ↦ hrej k (Nat.lt_succ_of_lt hk))]

/-- Geometric step-size contraction across `n` consecutive rejected steps of `fixedRK3AdamRollout`:
`.2 ≤ (9 / 10) ^ n * state₀.2` (Section 6). -/
theorem fixedRK3AdamRollout_snd_le_of_rejects (cfg : AdamParams)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (hmax atol ρ : ℝ) (state₀ : AdamState ι × ℝ) (n : ℕ)
    (hh₀ : 0 ≤ state₀.2) (hlr : (1 / 10 : ℝ) * cfg.lr ≤ (9 / 10 : ℝ) ^ n * state₀.2)
    (hrej : ∀ k < n,
      let s := fixedRK3AdamRollout cfg grad hmax atol ρ k state₀
      1 < fixedRK3AdamAppliedError cfg (grad k) atol ρ s.2 s.1) :
    (fixedRK3AdamRollout cfg grad hmax atol ρ n state₀).2 ≤ (9 / 10 : ℝ) ^ n * state₀.2 := by
  refine controller_seq_snd_le_of_rejects
    (fun k ↦ (fixedRK3AdamRollout cfg grad hmax atol ρ k state₀).2)
    (fun k ↦ fixedRK3AdamAppliedError cfg (grad k) atol ρ
      (fixedRK3AdamRollout cfg grad hmax atol ρ k state₀).2
      (fixedRK3AdamRollout cfg grad hmax atol ρ k state₀).1)
    cfg.lr hmax (fun k ↦ ?_) n hh₀ hlr hrej
  simp only [fixedRK3AdamRollout_succ, fixedRK3AdamStep_def, repairedRK3AdamStep_def]
  split_ifs <;> rfl

/-- Number of accepted steps during `n` iterations of `fixedRK3AdamRollout`. -/
noncomputable def fixedRK3AdamAcceptCount (cfg : AdamParams) (grad : ℕ → (ι → ℝ) → (ι → ℝ))
    (hmax atol ρ : ℝ) : ℕ → AdamState ι × ℝ → ℕ
  | 0, _ => 0
  | n + 1, state =>
    let s := fixedRK3AdamRollout cfg grad hmax atol ρ n state
    fixedRK3AdamAcceptCount cfg grad hmax atol ρ n state +
      if fixedRK3AdamAppliedError cfg (grad n) atol ρ s.2 s.1 ≤ 1 then 1 else 0

@[simp, grind =] theorem fixedRK3AdamAcceptCount_zero (cfg : AdamParams)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (hmax atol ρ : ℝ) (state : AdamState ι × ℝ) :
    fixedRK3AdamAcceptCount cfg grad hmax atol ρ 0 state = 0 := by rfl

@[simp, grind =] theorem fixedRK3AdamAcceptCount_succ (cfg : AdamParams)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (hmax atol ρ : ℝ) (n : ℕ) (state : AdamState ι × ℝ) :
    fixedRK3AdamAcceptCount cfg grad hmax atol ρ (n + 1) state =
      let s := fixedRK3AdamRollout cfg grad hmax atol ρ n state
      fixedRK3AdamAcceptCount cfg grad hmax atol ρ n state +
        if fixedRK3AdamAppliedError cfg (grad n) atol ρ s.2 s.1 ≤ 1 then 1 else 0 := by rfl

/-- Number of rejected steps during `n` iterations of `fixedRK3AdamRollout`. -/
noncomputable def fixedRK3AdamRejectCount (cfg : AdamParams) (grad : ℕ → (ι → ℝ) → (ι → ℝ))
    (hmax atol ρ : ℝ) : ℕ → AdamState ι × ℝ → ℕ
  | 0, _ => 0
  | n + 1, state =>
    let s := fixedRK3AdamRollout cfg grad hmax atol ρ n state
    fixedRK3AdamRejectCount cfg grad hmax atol ρ n state +
      if fixedRK3AdamAppliedError cfg (grad n) atol ρ s.2 s.1 ≤ 1 then 0 else 1

@[simp, grind =] theorem fixedRK3AdamRejectCount_zero (cfg : AdamParams)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (hmax atol ρ : ℝ) (state : AdamState ι × ℝ) :
    fixedRK3AdamRejectCount cfg grad hmax atol ρ 0 state = 0 := by rfl

@[simp, grind =] theorem fixedRK3AdamRejectCount_succ (cfg : AdamParams)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (hmax atol ρ : ℝ) (n : ℕ) (state : AdamState ι × ℝ) :
    fixedRK3AdamRejectCount cfg grad hmax atol ρ (n + 1) state =
      let s := fixedRK3AdamRollout cfg grad hmax atol ρ n state
      fixedRK3AdamRejectCount cfg grad hmax atol ρ n state +
        if fixedRK3AdamAppliedError cfg (grad n) atol ρ s.2 s.1 ≤ 1 then 0 else 1 := by rfl

/-- Budget partition: `fixedRK3AdamAcceptCount + fixedRK3AdamRejectCount = n` (Section 6). -/
theorem fixedRK3AdamAcceptCount_add_rejectCount (cfg : AdamParams)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (hmax atol ρ : ℝ) (n : ℕ) (state₀ : AdamState ι × ℝ) :
    fixedRK3AdamAcceptCount cfg grad hmax atol ρ n state₀ +
      fixedRK3AdamRejectCount cfg grad hmax atol ρ n state₀ = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [fixedRK3AdamAcceptCount_succ, fixedRK3AdamRejectCount_succ]
    dsimp only
    split_ifs <;> omega

/-- Rejected steps consume iterations without advancing Adam's step counter:
`(fixedRK3AdamRollout ...).1.step = state₀.1.step + fixedRK3AdamAcceptCount ...` (Section 6). -/
theorem fixedRK3AdamRollout_step_eq_acceptCount (cfg : AdamParams)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (hmax atol ρ : ℝ) (n : ℕ) (state₀ : AdamState ι × ℝ) :
    (fixedRK3AdamRollout cfg grad hmax atol ρ n state₀).1.step =
      state₀.1.step + fixedRK3AdamAcceptCount cfg grad hmax atol ρ n state₀ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [fixedRK3AdamRollout_succ, fixedRK3AdamAcceptCount_succ]
    dsimp only
    set s := fixedRK3AdamRollout cfg grad hmax atol ρ n state₀
    by_cases hacc : fixedRK3AdamAppliedError cfg (grad n) atol ρ s.2 s.1 ≤ 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hacc).elim),
        fixedRK3AdamStep_fst_of_accept cfg (grad n) hmax atol ρ s hacc, adamStep_step, ih]
      omega
    · have hrej : 1 < fixedRK3AdamAppliedError cfg (grad n) atol ρ s.2 s.1 := lt_of_not_ge hacc
      rw [ite_eq_right_iff.mpr (fun h ↦ (hacc h).elim),
        fixedRK3AdamStep_fst_of_reject cfg (grad n) hmax atol ρ s hrej, ih]
      omega

/-- On any rejected step (`1 < fixedRK3AdamAppliedError cfg grad atol ρ state.2 state.1`),
the as-designed `rk3AdamStep` always increments Adam's step counter and therefore differs in its
Adam state from `fixedRK3AdamStep` (Section 6). -/
theorem rk3AdamStep_ne_fixedRK3AdamStep_of_reject (cfg : AdamParams)
    (grad : (ι → ℝ) → (ι → ℝ)) (hmax atol ρ₁ ρ : ℝ) (state : AdamState ι × ℝ)
    (hrej : 1 < fixedRK3AdamAppliedError cfg grad atol ρ state.2 state.1) :
    (rk3AdamStep cfg grad hmax atol ρ₁ state).1 ≠
      (fixedRK3AdamStep cfg grad hmax atol ρ state).1 := by
  intro heq
  have hstep := congrArg AdamState.step heq
  rw [rk3AdamStep_fst, adamStep_step,
    fixedRK3AdamStep_fst_of_reject cfg grad hmax atol ρ state hrej] at hstep
  omega

/-- Saturation doubling and `hmax` pinning along `repairedPureRK3Rollout` (Section 6): when the
normalized error along the first `n` steps satisfies `0 < err_k ≤ saturationThreshold`, the step
size equals `min (2 ^ n * state₀.2) hmax`, and reaches `hmax` once
`⌈Real.logb 2 (hmax / state₀.2)⌉₊ ≤ n`. -/
theorem repairedPureRK3Rollout_snd_eq_hmax_of_saturated (grad : ℕ → (ι → ℝ) → (ι → ℝ))
    (lr hmax atol ρ : ℝ) (state₀ : (ι → ℝ) × ℝ) (n : ℕ) (hlr : 0 ≤ lr)
    (hh₀_pos : 0 < state₀.2) (hh₀_lr : (1 / 10 : ℝ) * lr ≤ 2 * state₀.2)
    (hh₀_le : state₀.2 ≤ hmax)
    (hsat : ∀ k < n,
      let s := repairedPureRK3Rollout grad lr hmax atol ρ k state₀
      0 < pureRK3NormalizedError (grad k) atol ρ s.2 s.1 ∧
        pureRK3NormalizedError (grad k) atol ρ s.2 s.1 ≤ saturationThreshold) :
    (repairedPureRK3Rollout grad lr hmax atol ρ n state₀).2 = min (2 ^ n * state₀.2) hmax ∧
      (⌈Real.logb 2 (hmax / state₀.2)⌉₊ ≤ n →
        (repairedPureRK3Rollout grad lr hmax atol ρ n state₀).2 = hmax) := by
  have hstep : ∀ k < n,
      (repairedPureRK3Rollout grad lr hmax atol ρ (k + 1) state₀).2 =
        controllerNextStep lr hmax
          (repairedPureRK3Rollout grad lr hmax atol ρ k state₀).2
          (let s := repairedPureRK3Rollout grad lr hmax atol ρ k state₀
          pureRK3NormalizedError (grad k) atol ρ s.2 s.1) := by
    intro k _
    simp only [repairedPureRK3Rollout_succ, repairedPureRK3Step_def]
    split_ifs <;> rfl
  refine ⟨(saturatedStep_iterate_eq_min_two_pow
    (h := fun k ↦ (repairedPureRK3Rollout grad lr hmax atol ρ k state₀).2)
    (err := fun k ↦
      let s := repairedPureRK3Rollout grad lr hmax atol ρ k state₀
      pureRK3NormalizedError (grad k) atol ρ s.2 s.1)
    n hlr hh₀_lr hh₀_le hstep hsat).2, fun hn ↦ ?_⟩
  exact saturatedStep_eq_hmax_of_nat_ceil_logb_le
    (h := fun k ↦ (repairedPureRK3Rollout grad lr hmax atol ρ k state₀).2)
    (err := fun k ↦
      let s := repairedPureRK3Rollout grad lr hmax atol ρ k state₀
      pureRK3NormalizedError (grad k) atol ρ s.2 s.1)
    hlr hh₀_pos hh₀_lr hh₀_le hstep hsat hn

/-- When every step `< n` of `fixedRK3AdamRollout` is accepted (`err ≤ 1`), all `n` iterations are
counted as accepted and zero are rejected (Section 6). -/
theorem fixedRK3AdamAcceptCount_eq_of_accepts (cfg : AdamParams) (grad : ℕ → (ι → ℝ) → (ι → ℝ))
    (hmax atol ρ : ℝ) (n : ℕ) (state₀ : AdamState ι × ℝ)
    (hacc : ∀ k < n,
      let s := fixedRK3AdamRollout cfg grad hmax atol ρ k state₀
      fixedRK3AdamAppliedError cfg (grad k) atol ρ s.2 s.1 ≤ 1) :
    fixedRK3AdamAcceptCount cfg grad hmax atol ρ n state₀ = n ∧
      fixedRK3AdamRejectCount cfg grad hmax atol ρ n state₀ = 0 := by
  have hacc_eq : fixedRK3AdamAcceptCount cfg grad hmax atol ρ n state₀ = n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [fixedRK3AdamAcceptCount_succ]
      dsimp only
      have hacc_n := hacc n (Nat.lt_succ_self n)
      dsimp only at hacc_n
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hacc_n).elim),
        ih (fun k hk ↦ hacc k (Nat.lt_succ_of_lt hk))]
  have hpart := fixedRK3AdamAcceptCount_add_rejectCount cfg grad hmax atol ρ n state₀
  exact ⟨hacc_eq, by omega⟩

/-- Saturation reduction of `fixedRK3AdamRollout` (Section 6): when `0 ≤ cfg.lr`,
`(1 / 10) * cfg.lr ≤ 2 * state₀.2`, `state₀.2 ≤ hmax`, and `0 < err_k ≤ saturationThreshold` along
the first `n` steps of `fixedRK3AdamRollout`, every step is accepted (`acceptCount = n`,
`rejectCount = 0`) and the trajectory coincides with `fixedScheduleRK3AdamRollout`. -/
theorem fixedRK3AdamRollout_eq_fixedSchedule_of_saturated (cfg : AdamParams)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (hmax atol ρ : ℝ) (n : ℕ) (state₀ : AdamState ι × ℝ)
    (hlr : 0 ≤ cfg.lr) (hh₀_lr : (1 / 10 : ℝ) * cfg.lr ≤ 2 * state₀.2)
    (hh₀_le : state₀.2 ≤ hmax)
    (hsat : ∀ k < n,
      let s := fixedRK3AdamRollout cfg grad hmax atol ρ k state₀
      0 < fixedRK3AdamAppliedError cfg (grad k) atol ρ s.2 s.1 ∧
        fixedRK3AdamAppliedError cfg (grad k) atol ρ s.2 s.1 ≤ saturationThreshold) :
    fixedRK3AdamRollout cfg grad hmax atol ρ n state₀ =
        fixedScheduleRK3AdamRollout cfg grad hmax n state₀ ∧
      fixedRK3AdamAcceptCount cfg grad hmax atol ρ n state₀ = n ∧
      fixedRK3AdamRejectCount cfg grad hmax atol ρ n state₀ = 0 := by
  have hsat_lt_one : saturationThreshold < 1 := by
    rw [saturationThreshold_eq]
    norm_num
  have htraj : fixedRK3AdamRollout cfg grad hmax atol ρ n state₀ =
      fixedScheduleRK3AdamRollout cfg grad hmax n state₀ := by
    have hh₀_nonneg : 0 ≤ state₀.2 := by linarith
    have hhmax_nonneg : 0 ≤ hmax := hh₀_nonneg.trans hh₀_le
    have hhmax_lr : (1 / 10 : ℝ) * cfg.lr ≤ 2 * hmax := by linarith
    induction n with
    | zero => simp
    | succ n ih =>
      have hprev :
          fixedRK3AdamRollout cfg grad hmax atol ρ n state₀ =
            fixedScheduleRK3AdamRollout cfg grad hmax n state₀ :=
        ih (fun k hk ↦ hsat k (Nat.lt_succ_of_lt hk))
      have hsat_n := hsat n (Nat.lt_succ_self n)
      dsimp only at hsat_n
      rw [hprev] at hsat_n
      have hacc_n :
          fixedRK3AdamAppliedError cfg (grad n) atol ρ
            (fixedScheduleRK3AdamRollout cfg grad hmax n state₀).2
            (fixedScheduleRK3AdamRollout cfg grad hmax n state₀).1 ≤ 1 :=
        hsat_n.2.trans hsat_lt_one.le
      rw [fixedRK3AdamRollout_succ, fixedScheduleRK3AdamRollout_succ, hprev]
      set s := fixedScheduleRK3AdamRollout cfg grad hmax n state₀
      have hs_snd : s.2 = min (2 ^ n * state₀.2) hmax :=
        fixedScheduleRK3AdamRollout_snd cfg grad hhmax_nonneg state₀ hh₀_le n
      have hpow_ge : state₀.2 ≤ 2 ^ n * state₀.2 :=
        le_mul_of_one_le_left hh₀_nonneg (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
      have hlr_hs : (1 / 10 : ℝ) * cfg.lr ≤ 2 * s.2 := by
        rw [hs_snd, mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
        exact le_min (by linarith) hhmax_lr
      ext1
      · rw [fixedRK3AdamStep_fst_of_accept cfg (grad n) hmax atol ρ s hacc_n,
          fixedScheduleRK3AdamStep_fst]
      · rw [fixedRK3AdamStep_def, repairedRK3AdamStep_def, fixedScheduleRK3AdamStep_snd]
        dsimp only
        rw [ite_eq_left_iff.mpr (fun h ↦ (h hacc_n).elim)]
        exact controllerNextStep_eq_min_two_mul hsat_n.1 hsat_n.2 hlr_hs
  exact ⟨htraj, fixedRK3AdamAcceptCount_eq_of_accepts cfg grad hmax atol ρ n state₀
    fun k hk ↦ (hsat k hk).2.trans hsat_lt_one.le⟩

end RepairedRollouts

/-! ### Exact Gaussian Pushforward Law of Preconditioned SGLD (Section 7, Equation (3)) -/

section PreconditionedSGLDLaw

variable {ι : Type*}

/-- Per-coordinate noise variance `2 * lr * T * M_i` in Equation (3) preconditioned SGLD. -/
noncomputable def pSGLDVariance (lr T eps : ℝ) (vHat : ι → ℝ) (i : ι) : ℝ :=
  2 * lr * T * pSGLDPreconditioner eps vHat i

/-- Definitional unfolding of `pSGLDVariance`. -/
theorem pSGLDVariance_def (lr T eps : ℝ) (vHat : ι → ℝ) (i : ι) :
    pSGLDVariance lr T eps vHat i = 2 * lr * T * pSGLDPreconditioner eps vHat i := by rfl

/-- Nonnegativity of `pSGLDVariance` when `0 ≤ lr`, `0 ≤ T`, and `0 < eps`. -/
theorem pSGLDVariance_nonneg {lr T eps : ℝ} (hlr : 0 ≤ lr) (hT : 0 ≤ T) (heps : 0 < eps)
    (vHat : ι → ℝ) (i : ι) :
    0 ≤ pSGLDVariance lr T eps vHat i := by
  rw [pSGLDVariance_def]
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hlr) hT)
    (pSGLDPreconditioner_pos heps vHat i).le

/-- Strict monotonicity of `pSGLDVariance` in temperature `T` (`0 < lr`, `0 < eps`). -/
theorem pSGLDVariance_strictMono_temp {lr eps : ℝ} (hlr : 0 < lr) (heps : 0 < eps)
    (vHat : ι → ℝ) (i : ι) :
    StrictMono (fun T ↦ pSGLDVariance lr T eps vHat i) := by
  intro T₁ T₂ hT
  dsimp only
  rw [pSGLDVariance_def, pSGLDVariance_def]
  have hpos : 0 < 2 * lr * pSGLDPreconditioner eps vHat i :=
    mul_pos (mul_pos (by norm_num) hlr) (pSGLDPreconditioner_pos heps vHat i)
  nlinarith

/-- Exact Gaussian pushforward law of Equation (3) preconditioned SGLD (Section 7
`\label{sec:temperature}`): under `η_i ~ gaussianReal 0 1`, the single-step pSGLD coordinate
update has law `gaussianReal μ v` with `μ = θ_i - lr * M_i * g_i` and `v = 2 * lr * T * M_i`. -/
theorem pSGLDStep_gaussian_law {lr T eps : ℝ} (hlr : 0 ≤ lr) (hT : 0 ≤ T) (heps : 0 < eps)
    (θ vHat g : ι → ℝ) (i : ι) :
    let M := pSGLDPreconditioner eps vHat i
    let μ := θ i - lr * M * g i
    let v : NNReal := ⟨2 * lr * T * M,
      pSGLDVariance_def lr T eps vHat i ▸ pSGLDVariance_nonneg hlr hT heps vHat i⟩
    Measure.map (fun x ↦ θ i - lr * M * g i + Real.sqrt (2 * lr * T * M) * x)
        (gaussianReal 0 1) =
      gaussianReal μ v := by
  dsimp only
  set M := pSGLDPreconditioner eps vHat i
  set μ := θ i - lr * M * g i
  set σ := Real.sqrt (2 * lr * T * M)
  have hv_nonneg : 0 ≤ 2 * lr * T * M :=
    pSGLDVariance_def lr T eps vHat i ▸ pSGLDVariance_nonneg hlr hT heps vHat i
  have hcomp : (fun x ↦ μ + σ * x) = (fun y ↦ μ + y) ∘ (fun x ↦ σ * x) := rfl
  rw [hcomp, ← Measure.map_map (measurable_const_add μ) (measurable_const_mul σ),
    gaussianReal_map_const_mul σ, gaussianReal_map_const_add μ, mul_zero, zero_add, mul_one]
  congr 1
  ext
  exact Real.sq_sqrt hv_nonneg

/-- At `T = 0`, the Equation (3) pSGLD pushforward collapses to `Measure.dirac μ` (Section 7). -/
theorem pSGLDStep_gaussian_law_temp_zero (lr eps : ℝ) (θ vHat g : ι → ℝ) (i : ι) :
    let M := pSGLDPreconditioner eps vHat i
    Measure.map (fun x ↦ θ i - lr * M * g i + Real.sqrt (2 * lr * 0 * M) * x)
        (gaussianReal 0 1) =
      Measure.dirac (θ i - lr * M * g i) := by
  dsimp only
  simp [Measure.map_const]

/-- **Multivariate Gaussian pushforward law of Equation (3) preconditioned SGLD**
(Section 7 `\label{sec:temperature}`): for `[Fintype ι]`, when `η ~ 𝒩(0, I)` is drawn from the
product standard normal `Measure.pi (fun _ : ι ↦ gaussianReal 0 1)`, the full-vector update
`pSGLDStep lr T eps θ vHat g η` has law `Measure.pi (fun i ↦ gaussianReal μ_i v_i)` with
`μ_i = θ_i - lr * M_i * g_i` and `v_i = 2 * lr * T * M_i`. -/
theorem pSGLDStep_pi_gaussian_law [Fintype ι] {lr T eps : ℝ} (hlr : 0 ≤ lr) (hT : 0 ≤ T)
    (heps : 0 < eps) (θ vHat g : ι → ℝ) :
    Measure.map (fun η : ι → ℝ ↦ pSGLDStep lr T eps θ vHat g η)
        (Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
      Measure.pi fun i : ι ↦
        let M := pSGLDPreconditioner eps vHat i
        gaussianReal (θ i - lr * M * g i)
          ⟨2 * lr * T * M,
            pSGLDVariance_def lr T eps vHat i ▸ pSGLDVariance_nonneg hlr hT heps vHat i⟩ := by
  have hpi := Measure.pi_map_pi (μ := fun _ : ι ↦ gaussianReal 0 1)
    (fun i ↦ ((measurable_const_add
        (θ i - lr * pSGLDPreconditioner eps vHat i * g i)).comp
      (measurable_const_mul
        (Real.sqrt (2 * lr * T * pSGLDPreconditioner eps vHat i)))).aemeasurable)
  have hfn : (fun η : ι → ℝ ↦ pSGLDStep lr T eps θ vHat g η) =
      fun x i ↦ ((fun y ↦ θ i - lr * pSGLDPreconditioner eps vHat i * g i + y) ∘
        fun y ↦ Real.sqrt (2 * lr * T * pSGLDPreconditioner eps vHat i) * y) (x i) := by
    funext η i
    rw [pSGLDStep_def]
    rfl
  rw [hfn, hpi]
  congr 1
  funext i
  exact pSGLDStep_gaussian_law hlr hT heps θ vHat g i

end PreconditionedSGLDLaw

end Papers.arxiv_2607_14516
