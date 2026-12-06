module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaofeng Zhou, Guangyu Hu, Hongce Zhang,
   Wei Zhang, "A-IC3: Learning-Guided Adaptive Inductive Generalization for Hardware Model
   Checking", arXiv:2604.21688, https://arxiv.org/abs/2604.21688. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_21688.PALinUCB
public import Papers.arxiv_2604_21688.RewardAndArms
public import Papers.arxiv_2604_21688.TransitionSystem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Integrated A-IC3 Proof-Loop Soundness and Intended-Domain Witnesses

Formalizes the integration of the PA-LinUCB adaptive generalization controller with IC3's
blocking and intermediate clause-pushing loop (Sections 3.1–3.4 of Zhou, Hu, Zhang, and Zhang,
`arXiv:2604.21688`, `main.tex`, lines 341–533), together with
an unconditional non-degenerate intended-domain witness on a 3-bit hardware circuit and the
7-arm `AIC3Arm` bandit configuration.

## Main definitions

- `AIC3State`: coupled IC3 frame sequence `F₀, …, F_N` and 8-dimensional `PALinUCBAgent`.
- `IsAIC3Sound`: joint soundness invariant combining `IsIC3FrameSeq` and positive definiteness
  of every arm's covariance matrix `Aₐ`.
- `GeneralizationStep`, `ValidGeneralizationStep`, `aic3Step`, `aic3Run`: single and
  multi-step A-IC3 generalization, intermediate `PushClause`, and PA-LinUCB online update.
- `hardware3BitCircuit`, `hardware3BitSafe`: non-degenerate 3-bit sequential hardware
  transition system whose safety property is not inductive on its own.

## Main results

- `aic3Step_preserves_soundness` and `aic3Run_preserves_soundness`: every valid A-IC3
  generalization-and-push step preserves both IC3 frame invariants and PA-LinUCB covariance
  positive definiteness, regardless of which strategy arm the bandit selects.
- `aic3Step_blocks_cti`: every valid A-IC3 generalization step excludes all states in the
  blocked CTI cube at `step.frameIdx`.
- `aic3_certifies_safety_of_equiv` and `aic3_finite_state_safety`: adjacent frame coincidence
  or finite-state frame depth `N > 2 ^ |V|` certifies safety `sys.IsSafe P`.
- `hardware3BitCircuit_witness`: unconditional non-degenerate joint-hypothesis witness showing
  all A-IC3 invariants, CTI generalization, safety certification, and strict PA-LinUCB
  uncertainty contraction hold simultaneously on the 3-bit hardware circuit and 7-arm bandit.
-/

public section

namespace Papers.arxiv_2604_21688

open Cslib.Logic.PL

/-- Coupled state of A-IC3: an IC3 frame sequence `F₀, …, F_N` together with the 8-dimensional
PA-LinUCB strategy-selection agent (`main.tex:341-362, 449-480`). -/
@[ext]
structure AIC3State (V Arm : Type*) (N : ℕ) where
  /-- Current IC3 frame sequence `F₀, …, F_N`. -/
  frames : Fin (N + 1) → Frame V
  /-- Online PA-LinUCB contextual bandit agent over `ℝ⁸`. -/
  agent : PALinUCBAgent Arm (Fin 8)

/-- Joint soundness invariant of A-IC3: the frames satisfy IC3's frame invariants (Equation (2)
with `F₀ ≡ I`) and every arm's covariance matrix `Aₐ` is positive definite. -/
structure IsAIC3Sound {V Arm : Type*} (sys : BoolTransitionSystem V)
    (P : (V → Bool) → Prop) (N : ℕ) (st : AIC3State V Arm N) : Prop where
  /-- IC3 frame invariants (`main.tex:241-250`). -/
  frames_valid : IsIC3FrameSeq sys P N st.frames
  /-- Every arm's covariance matrix `Aₐ` is positive definite (invertible and well-posed). -/
  cov_posDef : ∀ a, (st.agent.arms a).cov.PosDef

/-- One generalization-and-push iteration inside A-IC3's blocking loop (`main.tex:359-361, 479`).
-/
@[ext]
structure GeneralizationStep (V : Type*) (N : ℕ) where
  /-- Proof-aware 8-dimensional context vector `xₜ` extracted before generalization. -/
  context : ProofContext
  /-- CTI cube `s` targeted for blocking. -/
  cti : Cube V
  /-- Frame index `i` (`1 ≤ i ≤ N`) at which the generalized clause is added. -/
  frameIdx : Fin (N + 1)
  /-- Generalized blocking clause `c` derived from `s`. -/
  clause : Clause V
  /-- Optional intermediate `PushClause` frame index `k < N` (`main.tex:479`). -/
  pushTarget : Option ℕ
  /-- Real-time feedback reward `rₜ = w_s R_s + w_p R_p + R_b` (`main.tex:530`). -/
  reward : ℝ

/-- Semantic validity conditions for one generalization-and-push step relative to current
frames `F`. -/
structure ValidGeneralizationStep {V : Type*} (sys : BoolTransitionSystem V) (N : ℕ)
    (F : Fin (N + 1) → Frame V) (step : GeneralizationStep V N) : Prop where
  /-- Blocking occurs at a positive frame index `1 ≤ i ≤ N`. -/
  frameIdx_pos : 0 < step.frameIdx.val
  /-- The clause `c` is a literal-dropping generalization of CTI cube `s`. -/
  is_gen : IsGeneralization step.cti step.clause
  /-- The generalized clause `c` is inductive relative to `F_{i-1}`. -/
  rel_inductive :
    IsInductiveRelative sys (Frame.holds (F ⟨step.frameIdx.val - 1, by omega⟩)) step.clause
  /-- Any optional intermediate push at frame `k` is sound relative to the post-block frame
  `F'_k`. -/
  push_valid : ∀ k, step.pushTarget = some k →
    ∃ hk : k < N,
      (∀ s, Frame.holds (addClauseUpTo F step.frameIdx step.clause ⟨k, by omega⟩) s →
        step.clause.eval s = true) ∧
      (∀ s s', Frame.holds (addClauseUpTo F step.frameIdx step.clause ⟨k, by omega⟩) s →
        sys.trans s s' → step.clause.eval s' = true)

/-- Execute one A-IC3 iteration (`main.tex:354-361, 456-479`): select the argmax arm `aₜ`,
block the CTI with `step.clause` up to `step.frameIdx`, perform any intermediate `PushClause`,
and update arm `aₜ` with `(xₜ, rₜ)`. -/
noncomputable def aic3Step {V Arm : Type*} [Fintype Arm] [Nonempty Arm] [DecidableEq Arm]
    {N : ℕ} (st : AIC3State V Arm N) (step : GeneralizationStep V N) : AIC3State V Arm N :=
  let a := st.agent.selectArm step.context.toVec
  let F₁ := addClauseUpTo st.frames step.frameIdx step.clause
  let F₂ :=
    match step.pushTarget with
    | none => F₁
    | some k => pushClauseAt F₁ k step.clause
  { frames := F₂
    agent := st.agent.updateArm a step.context.toVec step.reward }

/-- Execute a finite sequence of A-IC3 iterations. -/
noncomputable def aic3Run {V Arm : Type*} [Fintype Arm] [Nonempty Arm] [DecidableEq Arm]
    {N : ℕ} (st : AIC3State V Arm N) (steps : List (GeneralizationStep V N)) :
    AIC3State V Arm N :=
  steps.foldl aic3Step st

/-- Soundness preservation of one A-IC3 iteration (`main.tex:354-361, 479`): regardless of which
strategy arm PA-LinUCB selects, a valid generalization-and-push step preserves both IC3 frame
invariants and positive definiteness of every arm's covariance matrix. -/
theorem aic3Step_preserves_soundness {V Arm : Type*} [Fintype Arm] [Nonempty Arm]
    [DecidableEq Arm] {sys : BoolTransitionSystem V} {P : (V → Bool) → Prop} {N : ℕ}
    {st : AIC3State V Arm N} (hsound : IsAIC3Sound sys P N st)
    {step : GeneralizationStep V N} (hvalid : ValidGeneralizationStep sys N st.frames step) :
    IsAIC3Sound sys P N (aic3Step st step) := by
  have hF₁ : IsIC3FrameSeq sys P N (addClauseUpTo st.frames step.frameIdx step.clause) :=
    addClauseUpTo_preserves_ic3FrameSeq hsound.frames_valid hvalid.frameIdx_pos
      hvalid.rel_inductive
  have hF₂ : IsIC3FrameSeq sys P N (aic3Step st step).frames := by
    simp only [aic3Step]
    cases hpt : step.pushTarget with
    | none => exact hF₁
    | some k =>
      obtain ⟨hk, hhold, hpush⟩ := hvalid.push_valid k hpt
      exact pushClauseAt_preserves_ic3FrameSeq hF₁ hk hhold hpush
  have hpd : ∀ b, ((aic3Step st step).agent.arms b).cov.PosDef :=
    PALinUCBAgent.updateArm_posDef hsound.cov_posDef
      (st.agent.selectArm step.context.toVec) step.context.toVec step.reward
  exact ⟨hF₂, hpd⟩

/-- Every valid A-IC3 generalization step blocks all states satisfying the targeted CTI cube
`step.cti` in frame `step.frameIdx` (`main.tex:262-263, 276-278`). -/
theorem aic3Step_blocks_cti {V Arm : Type*} [Fintype Arm] [Nonempty Arm] [DecidableEq Arm]
    {sys : BoolTransitionSystem V} {N : ℕ} {st : AIC3State V Arm N}
    {step : GeneralizationStep V N} (hvalid : ValidGeneralizationStep sys N st.frames step)
    {σ : V → Bool} (hcti : Cube.eval σ step.cti = true) :
    ¬Frame.holds ((aic3Step st step).frames step.frameIdx) σ := by
  have hfalse : step.clause.eval σ = false := generalization_excludes_cti hvalid.is_gen hcti
  have hmem : 0 < step.frameIdx.val ∧ step.frameIdx.val ≤ step.frameIdx.val :=
    ⟨hvalid.frameIdx_pos, le_rfl⟩
  intro hholds
  simp only [aic3Step] at hholds
  cases hpt : step.pushTarget with
  | none =>
    simp only [hpt] at hholds
    rw [addClauseUpTo_of_mem st.frames step.frameIdx step.frameIdx step.clause hmem,
      frame_holds_cons_iff] at hholds
    rw [hfalse] at hholds
    exact Bool.noConfusion hholds.1
  | some k =>
    simp only [hpt] at hholds
    by_cases heq : step.frameIdx.val = k + 1
    · rw [pushClauseAt_eq _ k step.frameIdx step.clause heq, frame_holds_cons_iff] at hholds
      rw [hfalse] at hholds
      exact Bool.noConfusion hholds.1
    · rw [pushClauseAt_ne _ k step.frameIdx step.clause heq,
        addClauseUpTo_of_mem st.frames step.frameIdx step.frameIdx step.clause hmem,
        frame_holds_cons_iff] at hholds
      rw [hfalse] at hholds
      exact Bool.noConfusion hholds.1

/-- Inductive validity of a finite sequence of A-IC3 steps starting from state `st`. -/
def ValidRun {V Arm : Type*} [Fintype Arm] [Nonempty Arm] [DecidableEq Arm]
    (sys : BoolTransitionSystem V) (N : ℕ) :
    AIC3State V Arm N → List (GeneralizationStep V N) → Prop
  | _, [] => True
  | st, step :: rest =>
      ValidGeneralizationStep sys N st.frames step ∧ ValidRun sys N (aic3Step st step) rest

/-- Multi-step soundness preservation of A-IC3: any finite run of valid generalization-and-push
steps preserves `IsAIC3Sound`. -/
theorem aic3Run_preserves_soundness {V Arm : Type*} [Fintype Arm] [Nonempty Arm]
    [DecidableEq Arm] {sys : BoolTransitionSystem V} {P : (V → Bool) → Prop} {N : ℕ}
    (steps : List (GeneralizationStep V N)) (st : AIC3State V Arm N)
    (hsound : IsAIC3Sound sys P N st) (hrun : ValidRun sys N st steps) :
    IsAIC3Sound sys P N (aic3Run st steps) := by
  induction steps generalizing st with
  | nil => exact hsound
  | cons step rest ih =>
    rcases hrun with ⟨hvalid, hrest⟩
    exact ih (aic3Step st step) (aic3Step_preserves_soundness hsound hvalid) hrest

/-- Safety certification from A-IC3 state: whenever two adjacent frames coincide
(`F_k ≡ F_{k+1}`), the hardware transition system is safe (`main.tex:254-255`). -/
theorem aic3_certifies_safety_of_equiv {V Arm : Type*} {sys : BoolTransitionSystem V}
    {P : (V → Bool) → Prop} {N : ℕ} {st : AIC3State V Arm N}
    (hsound : IsAIC3Sound sys P N st) (k : ℕ) (hk : k < N)
    (heq : ∀ s, Frame.holds (st.frames ⟨k + 1, by omega⟩) s →
      Frame.holds (st.frames ⟨k, by omega⟩) s) :
    sys.IsSafe P :=
  ic3FrameSeq_safe_of_equiv hsound.frames_valid k hk heq

/-- Finite-state safety certification: on a finite state-variable set `V`, any sound A-IC3
state with `N > 2 ^ |V|` frames guarantees an inductive invariant and safety `sys.IsSafe P`. -/
theorem aic3_finite_state_safety {V Arm : Type*} [Fintype V] {sys : BoolTransitionSystem V}
    {P : (V → Bool) → Prop} {N : ℕ} {st : AIC3State V Arm N}
    (hsound : IsAIC3Sound sys P N st) (hN : 2 ^ Fintype.card V < N) :
    sys.IsSafe P := by
  obtain ⟨_, _, _, hinv⟩ := ic3FrameSeq_exists_adjacent_equiv hsound.frames_valid hN
  exact isInductiveInvariant_sound hinv

/-- Non-degenerate 3-bit sequential hardware circuit for intended-domain verification:
initial state `(0, 0, 0)`, register `v₀` toggles each cycle, `v₁` latches its value, and
error bit `v₂` latches `v₁ ∨ v₂`. -/
def hardware3BitCircuit : BoolTransitionSystem (Fin 3) where
  initSet := {s | s 0 = false ∧ s 1 = false ∧ s 2 = false}
  transSet := {p | p.2 0 = !p.1 0 ∧ p.2 1 = p.1 1 ∧ p.2 2 = (p.1 1 || p.1 2)}

/-- Safety property `P(V) = ¬v₂` (error bit never asserted) on `hardware3BitCircuit`. -/
def hardware3BitSafe (s : Fin 3 → Bool) : Prop :=
  s 2 = false

/-- The safety property `P = ¬v₂` is NOT inductive on its own: state `(0, 1, 0)` satisfies `P`
yet transitions in one cycle to unsafe state `(1, 1, 1)` (a genuine CTI). -/
theorem hardware3BitSafe_not_inductive :
    ¬IsInductiveInvariant hardware3BitCircuit hardware3BitSafe hardware3BitSafe := by
  intro hinv
  let sCti : Fin 3 → Bool := fun i ↦ i.val == 1
  let sBad : Fin 3 → Bool := fun _ ↦ true
  have hp : hardware3BitSafe sCti := rfl
  have ht : hardware3BitCircuit.trans sCti sBad := by
    rw [BoolTransitionSystem.trans_def]
    exact ⟨rfl, rfl, rfl⟩
  have hbad := hinv.consecution sCti sBad hp ht
  exact Bool.noConfusion hbad

/-- Unconditional non-degenerate intended-domain joint-hypothesis witness:
on `hardware3BitCircuit` (`Fin 3`) with the 7-arm `AIC3Arm` PA-LinUCB agent (`λ = 1, α = 1`),
the Fig. 2 proof-aware context (`main.tex:385-397`), and paper reward hyperparameters
(`main.tex:563`), a single `aic3Step` generalizes CTI `(0, 1, 0)` to the unit clause `¬v₁`,
preserves `IsAIC3Sound`, blocks the CTI, turns `F₁` into an inductive invariant certifying
`hardware3BitCircuit.IsSafe hardware3BitSafe`, and strictly contracts the selected arm's
exploration quadratic form. -/
theorem hardware3BitCircuit_witness :
    ∃ (st₀ : AIC3State (Fin 3) AIC3Arm 1) (step : GeneralizationStep (Fin 3) 1),
      IsAIC3Sound hardware3BitCircuit hardware3BitSafe 1 st₀ ∧
      ValidGeneralizationStep hardware3BitCircuit 1 st₀.frames step ∧
      IsAIC3Sound hardware3BitCircuit hardware3BitSafe 1 (aic3Step st₀ step) ∧
      ¬Frame.holds ((aic3Step st₀ step).frames 1) (fun i ↦ i.val == 1) ∧
      IsInductiveInvariant hardware3BitCircuit hardware3BitSafe
        (Frame.holds ((aic3Step st₀ step).frames 1)) ∧
      hardware3BitCircuit.IsSafe hardware3BitSafe ∧
      let a := st₀.agent.selectArm step.context.toVec
      ((aic3Step st₀ step).agent.arms a).quadForm step.context.toVec <
        (st₀.agent.arms a).quadForm step.context.toVec := by
  let f0 : Frame (Fin 3) := [[(0, false)], [(1, false)], [(2, false)]]
  let f1 : Frame (Fin 3) := [[(2, false)]]
  let frames₀ : Fin 2 → Frame (Fin 3) := fun i ↦ if i.val = 0 then f0 else f1
  let st₀ : AIC3State (Fin 3) AIC3Arm 1 :=
    { frames := frames₀
      agent := PALinUCBAgent.init 1 1 }
  let ctx : ProofContext := ProofContext.ofRaw (3 / 4) 1 1 0 (1 / 2) 2 4 4
  let ctiCube : Cube (Fin 3) := [(0, false), (1, true), (2, false)]
  let genClause : Clause (Fin 3) := [(1, false)]
  let rs : ℝ := sizeReductionQuality paperBeta 3 1
  let rp : ℝ := pushQuality paperPushPenalty 1 1 1
  let rb : ℝ := bonusReward paperBonusWeights (fun e ↦ e == .size1)
  let step : GeneralizationStep (Fin 3) 1 :=
    { context := ctx
      cti := ctiCube
      frameIdx := 1
      clause := genClause
      pushTarget := none
      reward := totalReward paperWeightS paperWeightP rs rp rb }
  have hf0_iff : ∀ s, Frame.holds f0 s ↔ hardware3BitCircuit.init s := by
    intro s
    rw [frame_holds_iff, BoolTransitionSystem.init_def]
    simp [f0, Clause.eval_cons, Clause.eval_nil, Literal.eval_mk, hardware3BitCircuit]
  have hf1_iff : ∀ s, Frame.holds f1 s ↔ s 2 = false := by
    intro s
    rw [frame_holds_iff]
    simp [f1, Clause.eval_cons, Clause.eval_nil, Literal.eval_mk]
  have hF0 : IsIC3FrameSeq hardware3BitCircuit hardware3BitSafe 1 st₀.frames := by
    refine
      { init_iff := fun s ↦ by
          simpa only [st₀, frames₀, Fin.val_zero, ↓reduceIte] using hf0_iff s
        step_mono := fun i hi s hs ↦ by
          have hi0 : i = 0 := by omega
          subst hi0
          simp only [st₀, frames₀, ↓reduceIte] at hs
          simp only [st₀, frames₀, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          have hinit := (hf0_iff s).mp hs
          rw [BoolTransitionSystem.init_def] at hinit
          simp only [hardware3BitCircuit, Set.mem_ofPred_eq] at hinit
          exact (hf1_iff s).mpr hinit.2.2
        step_trans := fun i hi s s' hs ht ↦ by
          have hi0 : i = 0 := by omega
          subst hi0
          simp only [st₀, frames₀, ↓reduceIte] at hs
          simp only [st₀, frames₀, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          have hinit := (hf0_iff s).mp hs
          rw [BoolTransitionSystem.init_def] at hinit
          rw [BoolTransitionSystem.trans_def] at ht
          simp only [hardware3BitCircuit, Set.mem_ofPred_eq] at hinit ht
          exact (hf1_iff s').mpr (by rw [ht.2.2, hinit.2.1, hinit.2.2]; rfl)
        safe := fun i s hs ↦ by
          fin_cases i
          · simp only [st₀, frames₀, ↓reduceIte] at hs
            have hinit := (hf0_iff s).mp hs
            rw [BoolTransitionSystem.init_def] at hinit
            simp only [hardware3BitCircuit, Set.mem_ofPred_eq] at hinit
            exact hinit.2.2
          · simp only [st₀, frames₀, one_ne_zero, ↓reduceIte] at hs
            exact (hf1_iff s).mp hs }
  have hsound₀ : IsAIC3Sound hardware3BitCircuit hardware3BitSafe 1 st₀ :=
    ⟨hF0, PALinUCBAgent.init_posDef zero_lt_one 1⟩
  have hvalid : ValidGeneralizationStep hardware3BitCircuit 1 st₀.frames step := by
    refine
      { frameIdx_pos := by decide
        is_gen := (isGeneralization_iff step.cti step.clause).mpr fun l hl ↦ by
          simp only [step, genClause, List.mem_singleton] at hl
          subst hl
          simp [step, ctiCube, Std.Sat.Literal.negate]
        rel_inductive :=
          { init_imp := fun s hs ↦ by
              rw [BoolTransitionSystem.init_def] at hs
              simp only [hardware3BitCircuit, Set.mem_ofPred_eq] at hs
              simp [step, genClause, Clause.eval_cons, Clause.eval_nil, Literal.eval_mk,
                hs.2.1]
            consecution := fun s s' _ hcs ht ↦ by
              rw [BoolTransitionSystem.trans_def] at ht
              simp only [hardware3BitCircuit, Set.mem_ofPred_eq] at ht
              simp only [step, genClause, Clause.eval_cons, Clause.eval_nil, Literal.eval_mk,
                Bool.or_false, beq_iff_eq] at hcs ⊢
              rw [ht.2.1, hcs] }
        push_valid := fun _ h ↦ nomatch h }
  have hsound₁ : IsAIC3Sound hardware3BitCircuit hardware3BitSafe 1 (aic3Step st₀ step) :=
    aic3Step_preserves_soundness hsound₀ hvalid
  have hcti_true : Cube.eval (fun i : Fin 3 ↦ i.val == 1) step.cti = true := by
    simp [step, ctiCube, Literal.eval_mk]
  have hblocked : ¬Frame.holds ((aic3Step st₀ step).frames 1) (fun i ↦ i.val == 1) :=
    aic3Step_blocks_cti hvalid hcti_true
  have hF1_eq : (aic3Step st₀ step).frames 1 = genClause :: f1 := by
    simp only [aic3Step, step]
    rw [addClauseUpTo_of_mem st₀.frames 1 1 genClause (by simp)]
    rfl
  have hF1_iff : ∀ s, Frame.holds ((aic3Step st₀ step).frames 1) s ↔
      s 1 = false ∧ s 2 = false := by
    intro s
    rw [hF1_eq, frame_holds_cons_iff, hf1_iff]
    simp [genClause, Clause.eval_cons, Clause.eval_nil, Literal.eval_mk]
  have hinv : IsInductiveInvariant hardware3BitCircuit hardware3BitSafe
      (Frame.holds ((aic3Step st₀ step).frames 1)) :=
    { init_imp := fun s hs ↦ by
        rw [BoolTransitionSystem.init_def] at hs
        simp only [hardware3BitCircuit, Set.mem_ofPred_eq] at hs
        exact (hF1_iff s).mpr ⟨hs.2.1, hs.2.2⟩
      consecution := fun s s' hs ht ↦ by
        have h12 := (hF1_iff s).mp hs
        rw [BoolTransitionSystem.trans_def] at ht
        simp only [hardware3BitCircuit, Set.mem_ofPred_eq] at ht
        refine (hF1_iff s').mpr ⟨by rw [ht.2.1, h12.1], ?_⟩
        rw [ht.2.2, h12.1, h12.2]
        rfl
      safe := fun s hs ↦ ((hF1_iff s).mp hs).2 }
  have hsafe : hardware3BitCircuit.IsSafe hardware3BitSafe := isInductiveInvariant_sound hinv
  have hcontract :
      let a := st₀.agent.selectArm step.context.toVec
      ((aic3Step st₀ step).agent.arms a).quadForm step.context.toVec <
        (st₀.agent.arms a).quadForm step.context.toVec := by
    intro a
    have hpdA : (st₀.agent.arms a).cov.PosDef := hsound₀.cov_posDef a
    have hx_ne : step.context.toVec ≠ 0 :=
      ProofContext.toVec_ne_zero_of_bias_ne_zero
        (by rw [ProofContext.ofRaw_bias]; exact one_ne_zero)
    have hq_pos : 0 < (st₀.agent.arms a).quadForm step.context.toVec :=
      ArmState.quadForm_pos hpdA hx_ne
    have hupd_arm : (aic3Step st₀ step).agent.arms a =
        (st₀.agent.arms a).update step.context.toVec step.reward := by
      simp only [aic3Step, PALinUCBAgent.updateArm_self, a]
    rw [hupd_arm]
    have hself := (ArmState.update_quadForm_self hpdA step.context.toVec step.reward).1
    rw [hself]
    have hden : 0 < 1 + (st₀.agent.arms a).quadForm step.context.toVec := by linarith
    rw [div_lt_iff₀ hden]
    nlinarith
  exact ⟨st₀, step, hsound₀, hvalid, hsound₁, hblocked, hinv, hsafe, hcontract⟩

end Papers.arxiv_2604_21688
