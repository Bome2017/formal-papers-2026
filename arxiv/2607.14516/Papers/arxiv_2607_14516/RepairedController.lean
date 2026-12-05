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
# Repaired Accept/Reject Controllers (Section 6) and Preconditioned SGLD (Section 7)

Formalization of the Section 6 repaired accept/reject controllers (`PureRK3(2)` and
`FixedRK3Adam`), their strict step contraction on rejected steps, the Section 7 preconditioned
Stochastic Gradient Langevin Dynamics (pSGLD) update (Equation (3)) and its `T = 0` deterministic
reduction, and concrete intended-domain tolerance-separation witnesses on `Fin 2 → ℝ` for both
`PureRK3(2)` and `FixedRK3Adam` at the paper's actual tolerances `ρ₁ = 0.01` and `ρ₂ = 0.1`,
from Akhilesh Gogikar, *"Adaptive Runge-Kutta Step Control Buys Training Loss, Not
Generalization: An Honest Compute-Matched Study of RK-Adam Optimizers"* (`arXiv:2607.14516v1`),
under standard Lean axioms.

## Main declarations

- **Rejection step contraction**:
  `Papers.arxiv_2607_14516.growthFactor_le_nine_tenths_of_one_lt`.
- **Section 6 repaired `PureRK3(2)` controller**:
  `Papers.arxiv_2607_14516.pureRK3NormalizedError`,
  `Papers.arxiv_2607_14516.pureRK3NormalizedError_anti_rho`,
  `Papers.arxiv_2607_14516.repairedPureRK3Step`,
  `Papers.arxiv_2607_14516.repairedPureRK3Step_fst_of_accept`,
  `Papers.arxiv_2607_14516.repairedPureRK3Step_fst_of_reject`,
  `Papers.arxiv_2607_14516.repairedPureRK3Step_snd_lt_of_reject`.
- **Section 6 repaired `FixedRK3Adam` controller**:
  `Papers.arxiv_2607_14516.adamAppliedDirection`,
  `Papers.arxiv_2607_14516.adamAppliedDirection_init`,
  `Papers.arxiv_2607_14516.fixedRK3AdamAppliedError`,
  `Papers.arxiv_2607_14516.fixedRK3AdamAppliedError_anti_rho`,
  `Papers.arxiv_2607_14516.repairedRK3AdamStep`,
  `Papers.arxiv_2607_14516.repairedRK3AdamStep_fst_of_accept`,
  `Papers.arxiv_2607_14516.repairedRK3AdamStep_fst_of_reject`,
  `Papers.arxiv_2607_14516.repairedRK3AdamStep_snd_lt_of_reject`,
  `Papers.arxiv_2607_14516.fixedRK3AdamStep`,
  `Papers.arxiv_2607_14516.fixedRK3AdamStep_fst_of_accept`,
  `Papers.arxiv_2607_14516.fixedRK3AdamStep_fst_of_reject`,
  `Papers.arxiv_2607_14516.fixedRK3AdamStep_snd_lt_of_reject`.
- **Section 7 (`\label{sec:temperature}`, Equation (3)) — pSGLD**:
  `Papers.arxiv_2607_14516.pSGLDPreconditioner`,
  `Papers.arxiv_2607_14516.pSGLDPreconditioner_pos`,
  `Papers.arxiv_2607_14516.pSGLDPreconditioner_le_inv_eps`,
  `Papers.arxiv_2607_14516.pSGLDStep`,
  `Papers.arxiv_2607_14516.pSGLDStep_temp_zero`,
  `Papers.arxiv_2607_14516.pSGLDStep_temp_zero_indep_noise`.
- **Concrete tolerance-separation witnesses on `Fin 2 → ℝ`**:
  `Papers.arxiv_2607_14516.exists_fin2_repairedPureRK3_tolerance_separation`,
  `Papers.arxiv_2607_14516.exists_fin2_fixedRK3Adam_tolerance_separation`.

## Source correspondence

- `main.tex` (`arXiv:2607.14516v1`):
  - Section 6: `growthFactor_le_nine_tenths_of_one_lt`,
    `pureRK3NormalizedError`, `repairedPureRK3Step`, `adamAppliedDirection`,
    `fixedRK3AdamAppliedError`, `repairedRK3AdamStep`, `fixedRK3AdamStep`,
    `exists_fin2_repairedPureRK3_tolerance_separation`,
    `exists_fin2_fixedRK3Adam_tolerance_separation`.
  - Section 7 (`\label{sec:temperature}`, Equation (3)):
    `pSGLDPreconditioner`, `pSGLDPreconditioner_pos`, `pSGLDStep`, `pSGLDStep_temp_zero`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_14516

open NumericalAnalysis Optimization

/-! ### Rejection Step Contraction -/

/-- When the normalized error exceeds the tolerance threshold (`1 < err`), the controller growth
factor satisfies `growthFactor err ≤ 0.9 < 1`, strictly contracting the candidate step size on a
rejected step (Section 6). -/
theorem growthFactor_le_nine_tenths_of_one_lt {err : ℝ} (herr : 1 < err) :
    growthFactor err ≤ 9 / 10 ∧ growthFactor err < 1 := by
  have herr_pos : 0 < err := zero_lt_one.trans herr
  have hrpow : err ^ (-(1 / 3 : ℝ)) < 1 := by
    rw [Real.rpow_neg herr_pos.le]
    exact inv_lt_one_of_one_lt₀
      (by simpa using Real.rpow_lt_rpow zero_le_one herr (by norm_num : (0 : ℝ) < 1 / 3))
  have hmul : (9 / 10 : ℝ) * err ^ (-(1 / 3 : ℝ)) < 9 / 10 := by linarith
  have hle : growthFactor err ≤ 9 / 10 := by
    rw [growthFactor_def]
    exact le_trans (min_le_left _ _) (max_le hmul.le (by norm_num))
  exact ⟨hle, hle.trans_lt (by norm_num)⟩

section RepairedControllers

variable {ι : Type*}

/-! ### Section 6: Repaired `PureRK3(2)` Controller -/

/-- Consistent embedded normalized RMS error estimate for raw Bogacki–Shampine `PureRK3(2)`
(Section 6): `k₄` is evaluated at the raw RK3 candidate point `θ - h • g₃`, matching the map
actually applied on an accepted step. -/
noncomputable def pureRK3NormalizedError [Fintype ι] (grad : (ι → ℝ) → (ι → ℝ))
    (atol ρ h : ℝ) (θ : ι → ℝ) : ℝ :=
  let k₁ := bsStage1 grad θ
  let k₂ := bsStage2 grad h θ k₁
  let k₃ := bsStage3 grad h θ k₂
  let g₃ := rk3AveragedGrad k₁ k₂ k₃
  let k₄ := grad (θ - h • g₃)
  let g₂ := rk2EmbeddedGrad k₁ k₂ k₃ k₄
  rmsNormalizedError h atol ρ θ g₃ g₂

/-- Definitional unfolding of `pureRK3NormalizedError`. -/
theorem pureRK3NormalizedError_def [Fintype ι] (grad : (ι → ℝ) → (ι → ℝ))
    (atol ρ h : ℝ) (θ : ι → ℝ) :
    pureRK3NormalizedError grad atol ρ h θ =
      let k₁ := bsStage1 grad θ
      let k₂ := bsStage2 grad h θ k₁
      let k₃ := bsStage3 grad h θ k₂
      let g₃ := rk3AveragedGrad k₁ k₂ k₃
      let k₄ := grad (θ - h • g₃)
      let g₂ := rk2EmbeddedGrad k₁ k₂ k₃ k₄
      rmsNormalizedError h atol ρ θ g₃ g₂ := by rfl

/-- Monotonicity of `pureRK3NormalizedError` in the relative tolerance `ρ`. -/
theorem pureRK3NormalizedError_anti_rho [Fintype ι] (grad : (ι → ℝ) → (ι → ℝ)) (atol : ℝ)
    {ρ₁ ρ₂ : ℝ} (hatol : 0 < atol) (hρ₁ : 0 ≤ ρ₁) (hρ : ρ₁ ≤ ρ₂) (h : ℝ) (θ : ι → ℝ) :
    pureRK3NormalizedError grad atol ρ₂ h θ ≤ pureRK3NormalizedError grad atol ρ₁ h θ :=
  rmsNormalizedError_anti_rho h atol hatol hρ₁ hρ θ _ _

/-- Single step of the Section 6 repaired `PureRK3(2)` controller (raw Bogacki–Shampine step
`θ - h • g₃`, no preconditioning, consistent embedded error estimate): accepts when `err ≤ 1`
and rejects (`θ' = θ`) when `1 < err`. -/
noncomputable def repairedPureRK3Step [Fintype ι] (grad : (ι → ℝ) → (ι → ℝ))
    (lr hmax atol ρ : ℝ) (state : (ι → ℝ) × ℝ) : (ι → ℝ) × ℝ :=
  let θ := state.1
  let h := state.2
  let k₁ := bsStage1 grad θ
  let k₂ := bsStage2 grad h θ k₁
  let k₃ := bsStage3 grad h θ k₂
  let g₃ := rk3AveragedGrad k₁ k₂ k₃
  let θ_cand := θ - h • g₃
  let err := pureRK3NormalizedError grad atol ρ h θ
  let h' := controllerNextStep lr hmax h err
  if err ≤ 1 then (θ_cand, h') else (θ, h')

/-- Definitional unfolding of `repairedPureRK3Step`. -/
theorem repairedPureRK3Step_def [Fintype ι] (grad : (ι → ℝ) → (ι → ℝ)) (lr hmax atol ρ : ℝ)
    (state : (ι → ℝ) × ℝ) :
    repairedPureRK3Step grad lr hmax atol ρ state =
      let θ := state.1
      let h := state.2
      let k₁ := bsStage1 grad θ
      let k₂ := bsStage2 grad h θ k₁
      let k₃ := bsStage3 grad h θ k₂
      let g₃ := rk3AveragedGrad k₁ k₂ k₃
      let θ_cand := θ - h • g₃
      let err := pureRK3NormalizedError grad atol ρ h θ
      let h' := controllerNextStep lr hmax h err
      if err ≤ 1 then (θ_cand, h') else (θ, h') := by rfl

/-- On an accepted step (`pureRK3NormalizedError grad atol ρ state.2 state.1 ≤ 1`),
`repairedPureRK3Step` advances `state.1` by the raw third-order Bogacki–Shampine step
`θ - h • g₃`. -/
theorem repairedPureRK3Step_fst_of_accept [Fintype ι] (grad : (ι → ℝ) → (ι → ℝ))
    (lr hmax atol ρ : ℝ) (state : (ι → ℝ) × ℝ)
    (hacc : pureRK3NormalizedError grad atol ρ state.2 state.1 ≤ 1) :
    let k₁ := bsStage1 grad state.1
    let k₂ := bsStage2 grad state.2 state.1 k₁
    let k₃ := bsStage3 grad state.2 state.1 k₂
    (repairedPureRK3Step grad lr hmax atol ρ state).1 =
      state.1 - state.2 • rk3AveragedGrad k₁ k₂ k₃ := by
  simp [repairedPureRK3Step_def, hacc]

/-- On a rejected step (`1 < pureRK3NormalizedError grad atol ρ state.2 state.1`),
`repairedPureRK3Step` performs no parameter update (`state.1` is preserved unchanged). -/
theorem repairedPureRK3Step_fst_of_reject [Fintype ι] (grad : (ι → ℝ) → (ι → ℝ))
    (lr hmax atol ρ : ℝ) (state : (ι → ℝ) × ℝ)
    (hrej : 1 < pureRK3NormalizedError grad atol ρ state.2 state.1) :
    (repairedPureRK3Step grad lr hmax atol ρ state).1 = state.1 := by
  have hnot : ¬ (pureRK3NormalizedError grad atol ρ state.2 state.1 ≤ 1) := not_le.mpr hrej
  simp [repairedPureRK3Step_def, hnot]

/-- On a rejected step (`1 < pureRK3NormalizedError grad atol ρ state.2 state.1`) with
`0 < state.2` and `(1 / 10) * lr < state.2`, `repairedPureRK3Step` strictly decreases the step
size `(repairedPureRK3Step grad lr hmax atol ρ state).2 < state.2`. -/
theorem repairedPureRK3Step_snd_lt_of_reject [Fintype ι] (grad : (ι → ℝ) → (ι → ℝ))
    (lr hmax atol ρ : ℝ) (state : (ι → ℝ) × ℝ)
    (hh_pos : 0 < state.2) (hlr_lt : (1 / 10 : ℝ) * lr < state.2)
    (hrej : 1 < pureRK3NormalizedError grad atol ρ state.2 state.1) :
    (repairedPureRK3Step grad lr hmax atol ρ state).2 < state.2 := by
  have hnot : ¬ (pureRK3NormalizedError grad atol ρ state.2 state.1 ≤ 1) := not_le.mpr hrej
  have hgf : growthFactor (pureRK3NormalizedError grad atol ρ state.2 state.1) < 1 :=
    (growthFactor_le_nine_tenths_of_one_lt hrej).2
  have hmul : state.2 * growthFactor (pureRK3NormalizedError grad atol ρ state.2 state.1) <
      state.2 := by
    nlinarith
  simp only [repairedPureRK3Step_def, hnot, ite_false, controllerNextStep_def, clipStep_def]
  exact lt_of_le_of_lt (min_le_left _ _) (max_lt hmul hlr_lt)

/-! ### Section 6: Repaired `FixedRK3Adam` Controller -/

/-- Applied-update direction of Adam (Section 6): the effective preconditioned gradient
`u_i = (θ_i - θ'_i) / h = m̂_i / (√v̂_i + ε)` actually applied by `adamStep cfg st g`. -/
noncomputable def adamAppliedDirection (cfg : AdamParams) (st : AdamState ι) (g : ι → ℝ)
    (i : ι) : ℝ :=
  let st' := adamStep cfg st g
  adamFirstMomentHat cfg st' i / (Real.sqrt (adamSecondMomentHat cfg st' i) + cfg.eps)

/-- Definitional unfolding of `adamAppliedDirection`. -/
theorem adamAppliedDirection_def (cfg : AdamParams) (st : AdamState ι) (g : ι → ℝ) (i : ι) :
    adamAppliedDirection cfg st g i =
      let st' := adamStep cfg st g
      adamFirstMomentHat cfg st' i /
        (Real.sqrt (adamSecondMomentHat cfg st' i) + cfg.eps) := by rfl

/-- At initialization `AdamState.init θ₀` (`beta1 ≠ 1`, `beta2 ≠ 1`), the applied Adam direction
reduces to `g i / (|g i| + cfg.eps)`. -/
theorem adamAppliedDirection_init (cfg : AdamParams) (θ₀ g : ι → ℝ) (i : ι)
    (hβ1 : cfg.beta1 ≠ 1) (hβ2 : cfg.beta2 ≠ 1) :
    adamAppliedDirection cfg (AdamState.init θ₀) g i = g i / (|g i| + cfg.eps) := by
  rw [adamAppliedDirection_def]
  dsimp only
  rw [adamFirstMomentHat_step_init cfg θ₀ g i hβ1,
    adamSecondMomentHat_step_init cfg θ₀ g i hβ2, Real.sqrt_sq_eq_abs]

/-- Applied-map normalized RMS error estimate for `FixedRK3Adam` (Section 6): compares the
actually-applied third-order Adam update direction `u₃ = adamAppliedDirection { cfg with lr := h }
st g₃` against the embedded second-order Adam update direction
`u₂ = adamAppliedDirection { cfg with lr := h } st g₂` via `rmsNormalizedError`. -/
noncomputable def fixedRK3AdamAppliedError [Fintype ι] (cfg : AdamParams)
    (grad : (ι → ℝ) → (ι → ℝ)) (atol ρ h : ℝ) (st : AdamState ι) : ℝ :=
  let g₃ := rk3AdamGrad3 grad h st
  let g₂ := rk3AdamGrad2 cfg grad h st
  let u₃ := adamAppliedDirection { cfg with lr := h } st g₃
  let u₂ := adamAppliedDirection { cfg with lr := h } st g₂
  rmsNormalizedError h atol ρ st.params u₃ u₂

/-- Definitional unfolding of `fixedRK3AdamAppliedError`. -/
theorem fixedRK3AdamAppliedError_def [Fintype ι] (cfg : AdamParams)
    (grad : (ι → ℝ) → (ι → ℝ)) (atol ρ h : ℝ) (st : AdamState ι) :
    fixedRK3AdamAppliedError cfg grad atol ρ h st =
      let g₃ := rk3AdamGrad3 grad h st
      let g₂ := rk3AdamGrad2 cfg grad h st
      let u₃ := adamAppliedDirection { cfg with lr := h } st g₃
      let u₂ := adamAppliedDirection { cfg with lr := h } st g₂
      rmsNormalizedError h atol ρ st.params u₃ u₂ := by rfl

/-- Monotonicity of `fixedRK3AdamAppliedError` in the relative tolerance `ρ`. -/
theorem fixedRK3AdamAppliedError_anti_rho [Fintype ι] (cfg : AdamParams)
    (grad : (ι → ℝ) → (ι → ℝ)) (atol : ℝ) {ρ₁ ρ₂ : ℝ} (hatol : 0 < atol) (hρ₁ : 0 ≤ ρ₁)
    (hρ : ρ₁ ≤ ρ₂) (h : ℝ) (st : AdamState ι) :
    fixedRK3AdamAppliedError cfg grad atol ρ₂ h st ≤
      fixedRK3AdamAppliedError cfg grad atol ρ₁ h st :=
  rmsNormalizedError_anti_rho h atol hatol hρ₁ hρ st.params _ _

/-- Generic single step of a repaired RK3–Adam controller with a true accept/reject branch
parameterized by an applied-map normalized error functional `errFn` (Section 6): accepts
(`adamStep { cfg with lr := h } st g₃`) if `err ≤ 1`, and rejects (`st' = st`) if `1 < err`. -/
noncomputable def repairedRK3AdamStep (cfg : AdamParams) (grad : (ι → ℝ) → (ι → ℝ))
    (hmax : ℝ) (errFn : ℝ → AdamState ι → ℝ) (state : AdamState ι × ℝ) : AdamState ι × ℝ :=
  let st := state.1
  let h := state.2
  let err := errFn h st
  let h' := controllerNextStep cfg.lr hmax h err
  if err ≤ 1 then
    (adamStep { cfg with lr := h } st (rk3AdamGrad3 grad h st), h')
  else
    (st, h')

/-- Definitional unfolding of `repairedRK3AdamStep`. -/
theorem repairedRK3AdamStep_def (cfg : AdamParams) (grad : (ι → ℝ) → (ι → ℝ))
    (hmax : ℝ) (errFn : ℝ → AdamState ι → ℝ) (state : AdamState ι × ℝ) :
    repairedRK3AdamStep cfg grad hmax errFn state =
      let st := state.1
      let h := state.2
      let err := errFn h st
      let h' := controllerNextStep cfg.lr hmax h err
      if err ≤ 1 then
        (adamStep { cfg with lr := h } st (rk3AdamGrad3 grad h st), h')
      else
        (st, h') := by rfl

/-- On an accepted step (`errFn state.2 state.1 ≤ 1`), `repairedRK3AdamStep` updates the Adam
state via `adamStep { cfg with lr := state.2 } state.1 (rk3AdamGrad3 grad state.2 state.1)`. -/
theorem repairedRK3AdamStep_fst_of_accept (cfg : AdamParams) (grad : (ι → ℝ) → (ι → ℝ))
    (hmax : ℝ) (errFn : ℝ → AdamState ι → ℝ) (state : AdamState ι × ℝ)
    (hacc : errFn state.2 state.1 ≤ 1) :
    (repairedRK3AdamStep cfg grad hmax errFn state).1 =
      adamStep { cfg with lr := state.2 } state.1 (rk3AdamGrad3 grad state.2 state.1) := by
  simp [repairedRK3AdamStep_def, hacc]

/-- On a rejected step (`1 < errFn state.2 state.1`), `repairedRK3AdamStep` performs no parameter
or moment update (`state.1` is preserved unchanged). -/
theorem repairedRK3AdamStep_fst_of_reject (cfg : AdamParams) (grad : (ι → ℝ) → (ι → ℝ))
    (hmax : ℝ) (errFn : ℝ → AdamState ι → ℝ) (state : AdamState ι × ℝ)
    (hrej : 1 < errFn state.2 state.1) :
    (repairedRK3AdamStep cfg grad hmax errFn state).1 = state.1 := by
  have hnot : ¬ (errFn state.2 state.1 ≤ 1) := not_le.mpr hrej
  simp [repairedRK3AdamStep_def, hnot]

/-- On a rejected step (`1 < errFn state.2 state.1`) with `(1 / 10) * cfg.lr < state.2` and
`0 < state.2`, `repairedRK3AdamStep` strictly decreases the step size
`(repairedRK3AdamStep cfg grad hmax errFn state).2 < state.2`. -/
theorem repairedRK3AdamStep_snd_lt_of_reject (cfg : AdamParams) (grad : (ι → ℝ) → (ι → ℝ))
    (hmax : ℝ) (errFn : ℝ → AdamState ι → ℝ) (state : AdamState ι × ℝ)
    (hh_pos : 0 < state.2) (hlr_lt : (1 / 10 : ℝ) * cfg.lr < state.2)
    (hrej : 1 < errFn state.2 state.1) :
    (repairedRK3AdamStep cfg grad hmax errFn state).2 < state.2 := by
  have hnot : ¬ (errFn state.2 state.1 ≤ 1) := not_le.mpr hrej
  have hgf : growthFactor (errFn state.2 state.1) < 1 :=
    (growthFactor_le_nine_tenths_of_one_lt hrej).2
  have hmul : state.2 * growthFactor (errFn state.2 state.1) < state.2 := by
    nlinarith
  simp only [repairedRK3AdamStep_def, hnot, ite_false, controllerNextStep_def, clipStep_def]
  exact lt_of_le_of_lt (min_le_left _ _) (max_lt hmul hlr_lt)

/-- Concrete Section 6 `FixedRK3Adam` single step using `fixedRK3AdamAppliedError` (error
measured on the actually-applied Adam update directions). -/
noncomputable def fixedRK3AdamStep [Fintype ι] (cfg : AdamParams) (grad : (ι → ℝ) → (ι → ℝ))
    (hmax atol ρ : ℝ) (state : AdamState ι × ℝ) : AdamState ι × ℝ :=
  repairedRK3AdamStep cfg grad hmax (fixedRK3AdamAppliedError cfg grad atol ρ) state

/-- Definitional unfolding of `fixedRK3AdamStep`. -/
theorem fixedRK3AdamStep_def [Fintype ι] (cfg : AdamParams) (grad : (ι → ℝ) → (ι → ℝ))
    (hmax atol ρ : ℝ) (state : AdamState ι × ℝ) :
    fixedRK3AdamStep cfg grad hmax atol ρ state =
      repairedRK3AdamStep cfg grad hmax (fixedRK3AdamAppliedError cfg grad atol ρ) state := by
  rfl

/-- Acceptance behavior of `fixedRK3AdamStep`. -/
theorem fixedRK3AdamStep_fst_of_accept [Fintype ι] (cfg : AdamParams) (grad : (ι → ℝ) → (ι → ℝ))
    (hmax atol ρ : ℝ) (state : AdamState ι × ℝ)
    (hacc : fixedRK3AdamAppliedError cfg grad atol ρ state.2 state.1 ≤ 1) :
    (fixedRK3AdamStep cfg grad hmax atol ρ state).1 =
      adamStep { cfg with lr := state.2 } state.1 (rk3AdamGrad3 grad state.2 state.1) :=
  repairedRK3AdamStep_fst_of_accept cfg grad hmax _ state hacc

/-- Rejection state-preservation of `fixedRK3AdamStep`. -/
theorem fixedRK3AdamStep_fst_of_reject [Fintype ι] (cfg : AdamParams) (grad : (ι → ℝ) → (ι → ℝ))
    (hmax atol ρ : ℝ) (state : AdamState ι × ℝ)
    (hrej : 1 < fixedRK3AdamAppliedError cfg grad atol ρ state.2 state.1) :
    (fixedRK3AdamStep cfg grad hmax atol ρ state).1 = state.1 :=
  repairedRK3AdamStep_fst_of_reject cfg grad hmax _ state hrej

/-- Rejection step-size contraction of `fixedRK3AdamStep`. -/
theorem fixedRK3AdamStep_snd_lt_of_reject [Fintype ι] (cfg : AdamParams)
    (grad : (ι → ℝ) → (ι → ℝ)) (hmax atol ρ : ℝ) (state : AdamState ι × ℝ)
    (hh_pos : 0 < state.2) (hlr_lt : (1 / 10 : ℝ) * cfg.lr < state.2)
    (hrej : 1 < fixedRK3AdamAppliedError cfg grad atol ρ state.2 state.1) :
    (fixedRK3AdamStep cfg grad hmax atol ρ state).2 < state.2 :=
  repairedRK3AdamStep_snd_lt_of_reject cfg grad hmax _ state hh_pos hlr_lt hrej

/-! ### Section 7 (`\label{sec:temperature}`, Equation (3)): Preconditioned SGLD Update -/

/-- Coordinatewise RMSprop preconditioner `M_i = 1 / (√(v̂_i) + ε)` used in the Section 7
preconditioned Stochastic Gradient Langevin Dynamics (pSGLD) update (Equation (3)). -/
noncomputable def pSGLDPreconditioner (eps : ℝ) (vHat : ι → ℝ) (i : ι) : ℝ :=
  1 / (Real.sqrt (vHat i) + eps)

/-- Definitional unfolding of `pSGLDPreconditioner`. -/
theorem pSGLDPreconditioner_def (eps : ℝ) (vHat : ι → ℝ) (i : ι) :
    pSGLDPreconditioner eps vHat i = 1 / (Real.sqrt (vHat i) + eps) := by rfl

/-- Strict positivity of `pSGLDPreconditioner eps vHat i` whenever `0 < eps`. -/
theorem pSGLDPreconditioner_pos {eps : ℝ} (heps : 0 < eps) (vHat : ι → ℝ) (i : ι) :
    0 < pSGLDPreconditioner eps vHat i :=
  div_pos one_pos (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) heps)

/-- Upper bound `pSGLDPreconditioner eps vHat i ≤ 1 / eps` whenever `0 < eps`. -/
theorem pSGLDPreconditioner_le_inv_eps {eps : ℝ} (heps : 0 < eps) (vHat : ι → ℝ) (i : ι) :
    pSGLDPreconditioner eps vHat i ≤ 1 / eps := by
  rw [pSGLDPreconditioner_def]
  exact div_le_div_of_nonneg_left zero_le_one heps
    (le_add_of_nonneg_left (Real.sqrt_nonneg _))

/-- Preconditioned Stochastic Gradient Langevin Dynamics (pSGLD) parameter update
`θ_i ← θ_i - lr * M_i * g_i + √(2 * lr * T * M_i) * η_i` with `M_i = 1 / (√(v̂_i) + ε)`
(Section 7, Equation (3)). -/
noncomputable def pSGLDStep (lr T eps : ℝ) (θ vHat g η : ι → ℝ) (i : ι) : ℝ :=
  let M := pSGLDPreconditioner eps vHat i
  θ i - lr * M * g i + Real.sqrt (2 * lr * T * M) * η i

/-- Definitional unfolding of `pSGLDStep`. -/
theorem pSGLDStep_def (lr T eps : ℝ) (θ vHat g η : ι → ℝ) (i : ι) :
    pSGLDStep lr T eps θ vHat g η i =
      θ i - lr * pSGLDPreconditioner eps vHat i * g i +
        Real.sqrt (2 * lr * T * pSGLDPreconditioner eps vHat i) * η i := by rfl

/-- At temperature `T = 0`, the pSGLD update (Section 7, Equation (3)) reduces identically to the
deterministic RMSprop-preconditioned gradient update `θ_i - lr * M_i * g_i` for every noise
realization `η`. -/
@[simp, grind =]
theorem pSGLDStep_temp_zero (lr eps : ℝ) (θ vHat g η : ι → ℝ) (i : ι) :
    pSGLDStep lr 0 eps θ vHat g η i = θ i - lr * pSGLDPreconditioner eps vHat i * g i := by
  simp [pSGLDStep_def]

/-- At `T = 0`, `pSGLDStep` is completely independent of the Gaussian noise draw `η`. -/
theorem pSGLDStep_temp_zero_indep_noise (lr eps : ℝ) (θ vHat g η₁ η₂ : ι → ℝ) :
    pSGLDStep lr 0 eps θ vHat g η₁ = pSGLDStep lr 0 eps θ vHat g η₂ := by
  funext i
  simp

end RepairedControllers

/-! ### Concrete Intended-Domain Tolerance-Separation Witnesses on `Fin 2 → ℝ` -/

/-- Helper for `Fin 2`: when both coordinates have the same scaled error `c ≥ 0`, the RMS
normalized error equals `c`. -/
private lemma rmsNormalizedError_fin2_const {h atol ρ c : ℝ} {θ g₃ g₂ : Fin 2 → ℝ}
    (hc : 0 ≤ c) (hconst : ∀ i : Fin 2, scaledErrorComponent h atol ρ θ g₃ g₂ i = c) :
    rmsNormalizedError h atol ρ θ g₃ g₂ = c := by
  rw [rmsNormalizedError_def, Fin.sum_univ_two, hconst 0, hconst 1]
  have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by norm_num
  rw [hcard]
  have heq : (c ^ 2 + c ^ 2) / 2 = c ^ 2 := by ring
  rw [heq, Real.sqrt_sq hc]

/-- **Concrete tolerance-separation witness for repaired `PureRK3(2)` on `Fin 2 → ℝ`** (Section 6):
For the smooth convex quadratic objective `L(θ) = (15 / 2) ‖θ‖²` (`grad θ = 15 • θ`), initial
state `θ₀ = ![1, 1]`, `h₀ = lr = 1 / 10`, `hmax = 100 * h₀`, `atol = 1 / 10000`, and the paper's
actual tolerances `ρ₁ = 0.01` and `ρ₂ = 0.1`:
- `pureRK3NormalizedError` evaluates to `(9 / 256) / (101 / 10000) > 1` at `ρ₁ = 0.01` (rejected,
  preserving `θ₀` and strictly contracting `h' < h₀`), and
- `(9 / 256) / (1001 / 10000) ≤ 1` at `ρ₂ = 0.1` (accepted, moving to `![1/16, 1/16] ≠ θ₀`),
so `ρ₁ = 0.01` and `ρ₂ = 0.1` yield strictly distinct post-step iterates. -/
theorem exists_fin2_repairedPureRK3_tolerance_separation :
    let grad : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun θ i ↦ (15 : ℝ) * θ i
    let θ₀ : Fin 2 → ℝ := ![1, 1]
    let h₀ : ℝ := 1 / 10
    let lr : ℝ := 1 / 10
    let hmax : ℝ := 100 * h₀
    let atol : ℝ := 1 / 10000
    let ρ₁ : ℝ := 1 / 100
    let ρ₂ : ℝ := 1 / 10
    1 < pureRK3NormalizedError grad atol ρ₁ h₀ θ₀ ∧
      pureRK3NormalizedError grad atol ρ₂ h₀ θ₀ ≤ 1 ∧
      (repairedPureRK3Step grad lr hmax atol ρ₁ (θ₀, h₀)).1 = θ₀ ∧
      (repairedPureRK3Step grad lr hmax atol ρ₁ (θ₀, h₀)).2 < h₀ ∧
      (repairedPureRK3Step grad lr hmax atol ρ₁ (θ₀, h₀)).1 ≠
        (repairedPureRK3Step grad lr hmax atol ρ₂ (θ₀, h₀)).1 := by
  dsimp only
  set grad : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun θ i ↦ (15 : ℝ) * θ i
  set θ₀ : Fin 2 → ℝ := ![1, 1]
  set h₀ : ℝ := 1 / 10
  set lr : ℝ := 1 / 10
  set hmax : ℝ := 100 * h₀
  set atol : ℝ := 1 / 10000
  set ρ₁ : ℝ := 1 / 100
  set ρ₂ : ℝ := 1 / 10
  have hθ : ∀ i : Fin 2, θ₀ i = 1 := fun i ↦ by fin_cases i <;> rfl
  have hcomp : ∀ (ρ : ℝ) (i : Fin 2),
      let k₁ := bsStage1 grad θ₀
      let k₂ := bsStage2 grad h₀ θ₀ k₁
      let k₃ := bsStage3 grad h₀ θ₀ k₂
      let g₃ := rk3AveragedGrad k₁ k₂ k₃
      let k₄ := grad (θ₀ - h₀ • g₃)
      let g₂ := rk2EmbeddedGrad k₁ k₂ k₃ k₄
      scaledErrorComponent h₀ atol ρ θ₀ g₃ g₂ i = (9 / 256 : ℝ) / (atol + ρ) := fun ρ i ↦ by
    dsimp only
    simp only [scaledErrorComponent_def, rk3AveragedGrad_def, rk2EmbeddedGrad_def,
      bsStage1_def, bsStage2_def, bsStage3_def, grad, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, hθ i, h₀]
    norm_num
  have herr₁ : pureRK3NormalizedError grad atol ρ₁ h₀ θ₀ = (9 / 256 : ℝ) / (atol + ρ₁) := by
    rw [pureRK3NormalizedError_def]
    exact rmsNormalizedError_fin2_const (by norm_num [atol, ρ₁]) (hcomp ρ₁)
  have herr₂ : pureRK3NormalizedError grad atol ρ₂ h₀ θ₀ = (9 / 256 : ℝ) / (atol + ρ₂) := by
    rw [pureRK3NormalizedError_def]
    exact rmsNormalizedError_fin2_const (by norm_num [atol, ρ₂]) (hcomp ρ₂)
  have hrej : 1 < pureRK3NormalizedError grad atol ρ₁ h₀ θ₀ := by
    rw [herr₁]; norm_num [atol, ρ₁]
  have hacc : pureRK3NormalizedError grad atol ρ₂ h₀ θ₀ ≤ 1 := by
    rw [herr₂]; norm_num [atol, ρ₂]
  have hfst_rej : (repairedPureRK3Step grad lr hmax atol ρ₁ (θ₀, h₀)).1 = θ₀ :=
    repairedPureRK3Step_fst_of_reject grad lr hmax atol ρ₁ (θ₀, h₀) hrej
  have hsnd_lt : (repairedPureRK3Step grad lr hmax atol ρ₁ (θ₀, h₀)).2 < h₀ :=
    repairedPureRK3Step_snd_lt_of_reject grad lr hmax atol ρ₁ (θ₀, h₀)
      (by norm_num [h₀]) (by norm_num [lr, h₀]) hrej
  refine ⟨hrej, hacc, hfst_rej, hsnd_lt, ?_⟩
  rw [hfst_rej, repairedPureRK3Step_fst_of_accept grad lr hmax atol ρ₂ (θ₀, h₀) hacc]
  intro heq
  have h0 := congrFun heq 0
  simp only [rk3AveragedGrad_def, bsStage1_def, bsStage2_def, bsStage3_def, grad,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hθ 0, h₀] at h0
  norm_num at h0

/-- **Concrete tolerance-separation witness for repaired `FixedRK3Adam` on `Fin 2 → ℝ`**
(Section 6): for the smooth convex quadratic objective
`L(θ) = 250 ‖θ - 1‖² + (1 / 100) ⟨1, θ⟩` (`grad θ i = 500 * (θ i - 1) + 1 / 100`),
`cfg = adamDefaultParams`, initial state `(AdamState.init ![1, 1], 1 / 50)`, `hmax = 100 * h₀`,
`atol = 1 / 10000`, and the paper's actual tolerances `ρ₁ = 0.01` and `ρ₂ = 0.1`:
- `fixedRK3AdamAppliedError` exceeds `1` at `ρ₁ = 0.01` (rejected, preserving state and strictly
  contracting `h' < h₀`), and
- stays `≤ 1` at `ρ₂ = 0.1` (accepted, updating `θ` strictly away from `![1, 1]`),
so `fixedRK3AdamStep` produces distinct post-step parameters at `ρ₁ = 0.01` vs. `ρ₂ = 0.1`. -/
theorem exists_fin2_fixedRK3Adam_tolerance_separation :
    let cfg := adamDefaultParams
    let grad : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun θ i ↦ (500 : ℝ) * (θ i - 1) + 1 / 100
    let θ₀ : Fin 2 → ℝ := ![1, 1]
    let h₀ : ℝ := 1 / 50
    let hmax : ℝ := 100 * h₀
    let atol : ℝ := 1 / 10000
    let ρ₁ : ℝ := 1 / 100
    let ρ₂ : ℝ := 1 / 10
    let state₀ : AdamState (Fin 2) × ℝ := (AdamState.init θ₀, h₀)
    1 < fixedRK3AdamAppliedError cfg grad atol ρ₁ h₀ state₀.1 ∧
      fixedRK3AdamAppliedError cfg grad atol ρ₂ h₀ state₀.1 ≤ 1 ∧
      (fixedRK3AdamStep cfg grad hmax atol ρ₁ state₀).1 = state₀.1 ∧
      (fixedRK3AdamStep cfg grad hmax atol ρ₁ state₀).2 < h₀ ∧
      (fixedRK3AdamStep cfg grad hmax atol ρ₁ state₀).1.params ≠
        (fixedRK3AdamStep cfg grad hmax atol ρ₂ state₀).1.params := by
  dsimp only
  set cfg := adamDefaultParams
  set grad : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun θ i ↦ (500 : ℝ) * (θ i - 1) + 1 / 100
  set θ₀ : Fin 2 → ℝ := ![1, 1]
  set h₀ : ℝ := 1 / 50
  set hmax : ℝ := 100 * h₀
  set atol : ℝ := 1 / 10000
  set ρ₁ : ℝ := 1 / 100
  set ρ₂ : ℝ := 1 / 10
  set st₀ : AdamState (Fin 2) := AdamState.init θ₀
  have hθ : ∀ i : Fin 2, θ₀ i = 1 := fun i ↦ by fin_cases i <;> rfl
  have hβ1 : cfg.beta1 ≠ 1 := by rw [adamDefaultParams_beta1]; norm_num
  have hβ2 : cfg.beta2 ≠ 1 := by rw [adamDefaultParams_beta2]; norm_num
  have heps : cfg.eps = 1 / 100000000 := adamDefaultParams_eps
  have hg3 : ∀ i : Fin 2, rk3AdamGrad3 grad h₀ st₀ i = 19 / 150 := fun i ↦ by
    simp only [rk3AdamGrad3_def, rk3AveragedGrad_def, bsStage1_def, bsStage2_def, bsStage3_def,
      st₀, AdamState.init_params, grad, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      hθ i, h₀]
    norm_num
  set u₃ := adamAppliedDirection { cfg with lr := h₀ } st₀ (rk3AdamGrad3 grad h₀ st₀)
  set u₂ := adamAppliedDirection { cfg with lr := h₀ } st₀ (rk3AdamGrad2 cfg grad h₀ st₀)
  have hu₃_eq : ∀ i : Fin 2, u₃ i = (19 / 150 : ℝ) / (19 / 150 + cfg.eps) := fun i ↦ by
    change adamAppliedDirection { cfg with lr := h₀ } (AdamState.init θ₀) _ i = _
    rw [adamAppliedDirection_init { cfg with lr := h₀ } θ₀ _ i hβ1 hβ2, hg3 i]
    have hpos : (0 : ℝ) ≤ 19 / 150 := by norm_num
    rw [abs_of_nonneg hpos]
  have hu₃_bounds : ∀ i : Fin 2, (99 / 100 : ℝ) < u₃ i ∧ u₃ i < 1 := fun i ↦ by
    rw [hu₃_eq i, heps]
    constructor <;> norm_num
  have hg2_lt : ∀ i : Fin 2, rk3AdamGrad2 cfg grad h₀ st₀ i < -1 := fun i ↦ by
    have hstep_p := adamStep_init_params { cfg with lr := h₀ } θ₀
      (rk3AdamGrad3 grad h₀ st₀) i hβ1 hβ2
    have hu₃_lo := (hu₃_bounds i).1
    have hu₃_val :
        rk3AdamGrad3 grad h₀ st₀ i / (|rk3AdamGrad3 grad h₀ st₀ i| + cfg.eps) = u₃ i := by
      rw [hu₃_eq i, hg3 i, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 19 / 150)]
    rw [hu₃_val] at hstep_p
    rw [rk3AdamGrad2_def]
    dsimp only
    rw [← rk3AdamGrad3_def]
    simp only [rk2EmbeddedGrad_def, bsStage1_def, bsStage2_def, bsStage3_def, st₀,
      AdamState.init_params, grad, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      hθ i, h₀, hstep_p]
    linarith
  have hu₂_bounds : ∀ i : Fin 2, (-1 : ℝ) < u₂ i ∧ u₂ i < -(99 / 100 : ℝ) := fun i ↦ by
    change -1 < adamAppliedDirection { cfg with lr := h₀ } (AdamState.init θ₀) _ i ∧
      adamAppliedDirection { cfg with lr := h₀ } (AdamState.init θ₀) _ i < -(99 / 100)
    rw [adamAppliedDirection_init { cfg with lr := h₀ } θ₀ _ i hβ1 hβ2]
    set g := rk3AdamGrad2 cfg grad h₀ st₀ i
    have hg : g < -1 := hg2_lt i
    have habs : |g| = -g := abs_of_neg (by linarith)
    have hden : 0 < -g + cfg.eps := by rw [heps]; linarith
    rw [habs]
    constructor
    · rw [lt_div_iff₀ hden, heps]; linarith
    · rw [div_lt_iff₀ hden, heps]; linarith
  have hdiff_bounds : ∀ i : Fin 2, (198 / 100 : ℝ) < u₃ i - u₂ i ∧ u₃ i - u₂ i < 2 := fun i ↦ by
    have h3 := hu₃_bounds i
    have h2 := hu₂_bounds i
    constructor <;> linarith
  have hdiff_const : u₃ 0 - u₂ 0 = u₃ 1 - u₂ 1 := by
    have hstep0 := adamStep_init_params { cfg with lr := h₀ } θ₀
      (rk3AdamGrad3 grad h₀ st₀) 0 hβ1 hβ2
    have hstep1 := adamStep_init_params { cfg with lr := h₀ } θ₀
      (rk3AdamGrad3 grad h₀ st₀) 1 hβ1 hβ2
    have hu₃01 : u₃ 0 = u₃ 1 := by rw [hu₃_eq 0, hu₃_eq 1]
    have hg201 : rk3AdamGrad2 cfg grad h₀ st₀ 0 = rk3AdamGrad2 cfg grad h₀ st₀ 1 := by
      rw [rk3AdamGrad2_def]
      dsimp only
      rw [← rk3AdamGrad3_def]
      simp only [rk2EmbeddedGrad_def, bsStage1_def, bsStage2_def, bsStage3_def, st₀,
        AdamState.init_params, grad, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        hθ 0, hθ 1, h₀, hstep0, hstep1, hg3 0, hg3 1]
    have hu₂01 : u₂ 0 = u₂ 1 := by
      change adamAppliedDirection { cfg with lr := h₀ } (AdamState.init θ₀) _ 0 =
        adamAppliedDirection { cfg with lr := h₀ } (AdamState.init θ₀) _ 1
      rw [adamAppliedDirection_init { cfg with lr := h₀ } θ₀ _ 0 hβ1 hβ2,
        adamAppliedDirection_init { cfg with lr := h₀ } θ₀ _ 1 hβ1 hβ2, hg201]
    linarith
  have herr_eq : ∀ ρ : ℝ, 0 ≤ ρ →
      fixedRK3AdamAppliedError cfg grad atol ρ h₀ st₀ =
        h₀ * (u₃ 0 - u₂ 0) / (atol + ρ) := fun ρ hρ ↦ by
    rw [fixedRK3AdamAppliedError_def]
    dsimp only
    refine rmsNormalizedError_fin2_const
      (div_nonneg (mul_nonneg (by norm_num [h₀]) (by linarith [(hdiff_bounds 0).1]))
        (by norm_num [atol]; linarith))
      fun i ↦ ?_
    rw [scaledErrorComponent_def]
    have hst_i : st₀.params i = 1 := by simp [st₀, hθ i]
    rw [hst_i, abs_one, mul_one]
    fin_cases i
    · rfl
    · exact congrArg (fun x ↦ h₀ * x / (atol + ρ)) hdiff_const.symm
  have hden₁ : 0 < atol + ρ₁ := by norm_num [atol, ρ₁]
  have hden₂ : 0 < atol + ρ₂ := by norm_num [atol, ρ₂]
  have hrej : 1 < fixedRK3AdamAppliedError cfg grad atol ρ₁ h₀ st₀ := by
    rw [herr_eq ρ₁ (by norm_num [ρ₁]), lt_div_iff₀ hden₁]
    have h0 := (hdiff_bounds 0).1
    norm_num [h₀, atol, ρ₁] at *
    linarith
  have hacc : fixedRK3AdamAppliedError cfg grad atol ρ₂ h₀ st₀ ≤ 1 := by
    rw [herr_eq ρ₂ (by norm_num [ρ₂]), div_le_iff₀ hden₂]
    have h0 := (hdiff_bounds 0).2
    norm_num [h₀, atol, ρ₂] at *
    linarith
  have hfst_rej : (fixedRK3AdamStep cfg grad hmax atol ρ₁ (st₀, h₀)).1 = st₀ :=
    fixedRK3AdamStep_fst_of_reject cfg grad hmax atol ρ₁ (st₀, h₀) hrej
  have hsnd_lt : (fixedRK3AdamStep cfg grad hmax atol ρ₁ (st₀, h₀)).2 < h₀ :=
    fixedRK3AdamStep_snd_lt_of_reject cfg grad hmax atol ρ₁ (st₀, h₀)
      (by norm_num [h₀]) (by rw [adamDefaultParams_lr]; norm_num [h₀]) hrej
  refine ⟨hrej, hacc, hfst_rej, hsnd_lt, ?_⟩
  rw [hfst_rej, fixedRK3AdamStep_fst_of_accept cfg grad hmax atol ρ₂ (st₀, h₀) hacc]
  intro heq
  have h0 := congrFun heq 0
  have hstep0 := adamStep_init_params { cfg with lr := h₀ } θ₀
    (rk3AdamGrad3 grad h₀ st₀) 0 hβ1 hβ2
  change (AdamState.init θ₀).params 0 = _ at h0
  rw [AdamState.init_params, hstep0, hg3 0, heps, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 19 / 150)]
    at h0
  norm_num [h₀, hθ 0] at h0

end Papers.arxiv_2607_14516
