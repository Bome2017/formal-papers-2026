module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zihao Li, Ji Guan, Mingsheng Ying,
   "QSeqSim: A Symbolic Simulator for Qiskit While Loops Using Sequential Quantum Circuits",
   arXiv:2605.14881, https://arxiv.org/abs/2605.14881, DOI:
   https://doi.org/10.1007/978-3-032-26204-2_30. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14881.BooleanGates
public import Papers.arxiv_2605_14881.SeqOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Operational Semantics and Soundness of `Simulator` (Algorithm 1) and `BDDSeqSim` (Algorithm 2)

This module formalizes the control-flow IR (CQC / DQC / SQC block decomposition), the symbolic
small-step/big-step simulator `Simulator` with `HandleMeasure` (`arXiv:2605.14881`, Section 4,
Algorithm 1 / `alg:bddsim`), the sequential quantum circuit kernel `BDDSeqSim` (Algorithm 2 /
`alg:seqsim` and Appendix A soundness), and the bounded state-reachability and
measurement-outcome-reachability semantics (Sections 5.2–5.3 and 6.2–6.3).

## Main definitions

* `Papers.arxiv_2605_14881.CircuitOp`, `CircuitBlock`: CQC, DQC (`if`/`switch`), and SQC
  (`while`-loop) block syntax over `n` qubits and `c` classical bits.
* `Papers.arxiv_2605_14881.SimConfig`, `handleMeasure`, `SimExecBlocks`: symbolic operational
  semantics of Algorithm 1 (`alg:bddsim`).
* `Papers.arxiv_2605_14881.QuantumConfig`, `quantumHandleMeasure`, `QuantumExecBlocks`: exact
  Hilbert-space reference operational semantics on `Cslib.Quantum.Qubits n`.
* `Papers.arxiv_2605_14881.BDDSeqSimStep`, `BDDSeqSimRun`: single- and multi-iteration symbolic
  SQC execution (Algorithm 2 / `alg:seqsim`).
* `Papers.arxiv_2605_14881.sqcUnitaryUnnorm`, `sqcUnitaryNorm`, `termPathProb`, `cumTermProb`:
  unnormalized vs. step-renormalized unitary SQC evolution and reachability probabilities.

## Main results

* `Papers.arxiv_2605_14881.handleMeasure_sound`, `handleMeasure_pGlobal_eq_norm_sq`:
  exactness and squared-norm path-probability invariant of `HandleMeasure`.
* `Papers.arxiv_2605_14881.simulator_sound`: end-to-end soundness of Algorithm 1 (`alg:bddsim`).
* `Papers.arxiv_2605_14881.sqcStep_sound`, `bddSeqSim_sound`: single- and multi-iteration
  soundness of Algorithm 2 (`alg:seqsim`, Appendix A).
* `Papers.arxiv_2605_14881.sqcUnitary_unnorm_eq_norm`: delayed normalization in unnormalized
  symbolic execution agrees exactly with step-by-step `Cslib.Quantum.postMeasure` renormalization.
* `Papers.arxiv_2605_14881.cumTermProb_add_survivalProb`: exact conservation law
  `p_term(k) + p_surv(k + 1) = 1` for measurement-outcome reachability (Sections 5.3 & 6.3).
-/

public section

namespace Papers.arxiv_2605_14881

open Finset

/-! ### CQC / DQC / SQC Block Intermediate Representation (Section 4) -/

/-- Elementary operations inside a CQC block: a Clifford+T unitary gate or a measurement
`q → cl` tagged as final (`isFinal = true`) or mid-circuit (`isFinal = false`). -/
inductive CircuitOp (n c : ℕ) : Type
  | gate (g : CliffordTGate n)
  | measure (q : Fin n) (cl : Fin c) (isFinal : Bool)
  deriving DecidableEq

/-- Hierarchical block syntax produced by the `QSeqSim` Parser (`arXiv:2605.14881`, Section 4):
combinational (`cqc`), dynamic branching (`dqc`), and sequential `while`-loop (`sqc`) blocks. -/
inductive CircuitBlock (n c : ℕ) : Type
  | cqc (ops : List (CircuitOp n c))
  | dqc (guard : (Fin c → Bool) → ℕ) (branches : ℕ → List (CircuitBlock n c))
  | sqc (cond : (Fin c → Bool) → Bool) (body : List (CircuitBlock n c))

/-! ### Algorithm 1 (`alg:bddsim`): `Simulator`, `ExecuteBlocks`, and `HandleMeasure` -/

/-- Symbolic execution configuration maintained by `Simulator` (Algorithm 1): bit-sliced state `s`,
accumulated path probability `p_global`, classical bit store `clbits`, and deferred final
measurements. -/
@[ext]
structure SimConfig (n r c : ℕ) where
  /-- Current BDD/bit-sliced symbolic quantum state. -/
  state : BitSlicedState n r
  /-- Accumulated path probability `p_global`. -/
  pGlobal : ℝ
  /-- Classical bit store `clbits`. -/
  clbits : Fin c → Bool
  /-- Deferred final measurements `(q → cl)`. -/
  deferred : List (Fin n × Fin c)

/-- Exact Hilbert-space execution configuration corresponding to `SimConfig`. -/
@[ext]
structure QuantumConfig (n c : ℕ) where
  /-- Current unnormalized quantum state vector in `ℂ^{{0,1}^n}`. -/
  state : Cslib.Quantum.Qubits n
  /-- Accumulated path probability `p_global`. -/
  pGlobal : ℝ
  /-- Classical bit store `clbits`. -/
  clbits : Fin c → Bool
  /-- Deferred final measurements `(q → cl)`. -/
  deferred : List (Fin n × Fin c)

/-- Semantic denotation of a symbolic simulator configuration as a quantum configuration. -/
noncomputable def SimConfig.toQuantum {n r c : ℕ} (cfg : SimConfig n r c) : QuantumConfig n c where
  state := cfg.state.toState
  pGlobal := cfg.pGlobal
  clbits := cfg.clbits
  deferred := cfg.deferred

/-- Initial symbolic simulator state (`|0⋯0⟩`, `p_global = 1`, empty classical store; Algorithm 1
lines 1–4). -/
def SimConfig.init (n r c : ℕ) : SimConfig n r c where
  state := BitSlicedState.zeroState n r
  pGlobal := 1
  clbits := fun _ ↦ false
  deferred := []

@[simp]
theorem SimConfig.init_state (n r c : ℕ) :
    (SimConfig.init n r c).state = BitSlicedState.zeroState n r := by
  rfl

@[simp]
theorem SimConfig.init_pGlobal (n r c : ℕ) : (SimConfig.init n r c).pGlobal = 1 := by
  rfl

@[simp]
theorem SimConfig.init_clbits (n r c : ℕ) :
    (SimConfig.init n r c).clbits = fun _ ↦ false := by
  rfl

@[simp]
theorem SimConfig.init_deferred (n r c : ℕ) : (SimConfig.init n r c).deferred = [] := by
  rfl

/-- Initial exact quantum simulator state (`|0⋯0⟩`, `p_global = 1`, empty classical store). -/
noncomputable def QuantumConfig.init (n c : ℕ) : QuantumConfig n c where
  state := Cslib.Quantum.ket (fun _ : Fin n ↦ false)
  pGlobal := 1
  clbits := fun _ ↦ false
  deferred := []

/-- For `2 ≤ r`, the initial symbolic configuration denotes `QuantumConfig.init n c` and has
`pGlobal = ‖state.toState‖² = 1`. -/
theorem SimConfig.init_toQuantum {n r c : ℕ} (hr : 2 ≤ r) :
    (SimConfig.init n r c).toQuantum = QuantumConfig.init n c := by
  ext
  · exact congrArg (fun v : Cslib.Quantum.Qubits n ↦ v.ofLp _) (BitSlicedState.toState_zeroState hr)
  · rfl
  · rfl
  · rfl

theorem SimConfig.init_pGlobal_eq_norm_sq {n r c : ℕ} (hr : 2 ≤ r) :
    (SimConfig.init n r c).pGlobal = ‖(SimConfig.init n r c).state.toState‖ ^ 2 := by
  simp [SimConfig.init, BitSlicedState.toState_zeroState hr, Cslib.Quantum.norm_ket]

/-- Symbolic `HandleMeasure(q, cl, isFinal)` procedure (Algorithm 1, lines 29–44) for a fixed
measurement outcome `outcome : Bool` (provided by preset mode or realized by sampling). -/
noncomputable def handleMeasure {n r c : ℕ} (cfg : SimConfig n r c)
    (q : Fin n) (cl : Fin c) (isFinal : Bool) (outcome : Bool) : SimConfig n r c :=
  if isFinal then
    { cfg with deferred := cfg.deferred ++ [(q, cl)] }
  else
    let probs := getProb cfg.state q
    let p0 := probs.1 / (probs.1 + probs.2)
    let p1 := 1 - p0
    { state := midMeasure cfg.state q outcome
      pGlobal := cfg.pGlobal * (if outcome then p1 else p0)
      clbits := Function.update cfg.clbits cl outcome
      deferred := cfg.deferred }

@[simp]
theorem handleMeasure_mid_state {n r c : ℕ} (cfg : SimConfig n r c)
    (q : Fin n) (cl : Fin c) (outcome : Bool) :
    (handleMeasure cfg q cl false outcome).state = midMeasure cfg.state q outcome := by
  rfl

@[simp]
theorem handleMeasure_mid_clbits {n r c : ℕ} (cfg : SimConfig n r c)
    (q : Fin n) (cl : Fin c) (outcome : Bool) :
    (handleMeasure cfg q cl false outcome).clbits = Function.update cfg.clbits cl outcome := by
  rfl

/-- Exact quantum reference semantics of `HandleMeasure(q, cl, isFinal)`. -/
noncomputable def quantumHandleMeasure {n c : ℕ} (cfg : QuantumConfig n c)
    (q : Fin n) (cl : Fin c) (isFinal : Bool) (outcome : Bool) : QuantumConfig n c :=
  if isFinal then
    { cfg with deferred := cfg.deferred ++ [(q, cl)] }
  else
    let p0j := Cslib.Quantum.measureProb cfg.state (Finset.univ.filter fun z ↦ z q = false)
    let p1j := Cslib.Quantum.measureProb cfg.state (Finset.univ.filter fun z ↦ z q = true)
    let p0 := p0j / (p0j + p1j)
    let p1 := 1 - p0
    { state := Cslib.Quantum.projOutcomes (fun z ↦ z q = outcome) cfg.state
      pGlobal := cfg.pGlobal * (if outcome then p1 else p0)
      clbits := Function.update cfg.clbits cl outcome
      deferred := cfg.deferred }

/-- **Soundness of `HandleMeasure` (Algorithm 1, lines 29–44)**: symbolic `handleMeasure` commutes
with `SimConfig.toQuantum`. -/
theorem handleMeasure_sound {n r c : ℕ} (cfg : SimConfig n r c)
    (q : Fin n) (cl : Fin c) (isFinal : Bool) (outcome : Bool) :
    (handleMeasure cfg q cl isFinal outcome).toQuantum =
      quantumHandleMeasure cfg.toQuantum q cl isFinal outcome := by
  unfold handleMeasure quantumHandleMeasure
  cases isFinal
  · simp only [Bool.false_eq_true, ↓reduceIte]
    ext z
    · exact congrArg (fun v : Cslib.Quantum.Qubits n ↦ v.ofLp z)
        (midMeasure_sound cfg.state q outcome)
    · simp only [SimConfig.toQuantum, getProb_fst, getProb_snd]
    · rfl
    · rfl
  · simp [SimConfig.toQuantum]

/-- **Path-probability invariant of `HandleMeasure`**: if `cfg.pGlobal = ‖cfg.state.toState‖²`,
then `handleMeasure` preserves `pGlobal = ‖state.toState‖²` (including on zero-probability
branches). -/
theorem handleMeasure_pGlobal_eq_norm_sq {n r c : ℕ} (cfg : SimConfig n r c)
    (q : Fin n) (cl : Fin c) (isFinal : Bool) (outcome : Bool)
    (hp : cfg.pGlobal = ‖cfg.state.toState‖ ^ 2) :
    (handleMeasure cfg q cl isFinal outcome).pGlobal =
      ‖(handleMeasure cfg q cl isFinal outcome).state.toState‖ ^ 2 := by
  unfold handleMeasure
  cases isFinal
  · simp only [Bool.false_eq_true, ↓reduceIte, norm_midMeasure_sq]
    have hsum : (getProb cfg.state q).1 + (getProb cfg.state q).2 = ‖cfg.state.toState‖ ^ 2 :=
      getProb_add cfg.state q
    rw [hp]
    by_cases hzero : ‖cfg.state.toState‖ ^ 2 = 0
    · have hψ0 : cfg.state.toState = 0 := by
        have hnorm0 : ‖cfg.state.toState‖ = 0 := by nlinarith [norm_nonneg cfg.state.toState]
        exact norm_eq_zero.mp hnorm0
      rw [hzero, zero_mul, hψ0]
      simp [Cslib.Quantum.measureProb]
    · rw [hsum]
      cases outcome
      · simp only [Bool.false_eq_true, ↓reduceIte, getProb_fst]
        exact mul_div_cancel₀ _ hzero
      · simp only [↓reduceIte]
        have h1 : 1 - (getProb cfg.state q).1 / ‖cfg.state.toState‖ ^ 2 =
            (getProb cfg.state q).2 / ‖cfg.state.toState‖ ^ 2 := by
          rw [sub_eq_iff_eq_add, ← add_div, add_comm, hsum, div_self hzero]
        rw [h1, getProb_snd]
        exact mul_div_cancel₀ _ hzero
  · simp [hp]

/-- Big-step symbolic execution of a CQC operation list (`Algorithm 1`, lines 14–20). -/
inductive SimExecOps {n r c : ℕ} :
    SimConfig n r c → List (CircuitOp n c) → List Bool → SimConfig n r c → Prop
  | nil (cfg : SimConfig n r c) :
      SimExecOps cfg [] [] cfg
  | gate {cfg cfg' : SimConfig n r c} {g : CliffordTGate n} {ops : List (CircuitOp n c)}
      {tr : List Bool}
      (hov : GateNoOverflow cfg.state g)
      (hrest : SimExecOps { cfg with state := applyGate cfg.state g } ops tr cfg') :
      SimExecOps cfg (.gate g :: ops) tr cfg'
  | measure_final {cfg cfg' : SimConfig n r c} {q : Fin n} {cl : Fin c}
      {ops : List (CircuitOp n c)} {tr : List Bool}
      (hrest : SimExecOps (handleMeasure cfg q cl true false) ops tr cfg') :
      SimExecOps cfg (.measure q cl true :: ops) tr cfg'
  | measure_mid {cfg cfg' : SimConfig n r c} {q : Fin n} {cl : Fin c} (b : Bool)
      {ops : List (CircuitOp n c)} {tr : List Bool}
      (hrest : SimExecOps (handleMeasure cfg q cl false b) ops tr cfg') :
      SimExecOps cfg (.measure q cl false :: ops) (b :: tr) cfg'

/-- Exact quantum reference execution of a CQC operation list. -/
inductive QuantumExecOps {n c : ℕ} :
    QuantumConfig n c → List (CircuitOp n c) → List Bool → QuantumConfig n c → Prop
  | nil (cfg : QuantumConfig n c) :
      QuantumExecOps cfg [] [] cfg
  | gate {cfg cfg' : QuantumConfig n c} {g : CliffordTGate n} {ops : List (CircuitOp n c)}
      {tr : List Bool}
      (hrest : QuantumExecOps { cfg with state := g.toPlacedGate.eval cfg.state } ops tr cfg') :
      QuantumExecOps cfg (.gate g :: ops) tr cfg'
  | measure_final {cfg cfg' : QuantumConfig n c} {q : Fin n} {cl : Fin c}
      {ops : List (CircuitOp n c)} {tr : List Bool}
      (hrest : QuantumExecOps (quantumHandleMeasure cfg q cl true false) ops tr cfg') :
      QuantumExecOps cfg (.measure q cl true :: ops) tr cfg'
  | measure_mid {cfg cfg' : QuantumConfig n c} {q : Fin n} {cl : Fin c} (b : Bool)
      {ops : List (CircuitOp n c)} {tr : List Bool}
      (hrest : QuantumExecOps (quantumHandleMeasure cfg q cl false b) ops tr cfg') :
      QuantumExecOps cfg (.measure q cl false :: ops) (b :: tr) cfg'

/-- Big-step symbolic execution of a block sequence (`ExecuteBlocks`, Algorithm 1, lines 12–28). -/
inductive SimExecBlocks {n r c : ℕ} :
    SimConfig n r c → List (CircuitBlock n c) → List Bool → SimConfig n r c → Prop
  | nil (cfg : SimConfig n r c) :
      SimExecBlocks cfg [] [] cfg
  | cqc {cfg cfg₁ cfg₂ : SimConfig n r c} {ops : List (CircuitOp n c)}
      {bs : List (CircuitBlock n c)} {tr₁ tr₂ : List Bool}
      (hops : SimExecOps cfg ops tr₁ cfg₁)
      (hbs : SimExecBlocks cfg₁ bs tr₂ cfg₂) :
      SimExecBlocks cfg (.cqc ops :: bs) (tr₁ ++ tr₂) cfg₂
  | dqc {cfg cfg₁ cfg₂ : SimConfig n r c} {guard : (Fin c → Bool) → ℕ}
      {branches : ℕ → List (CircuitBlock n c)} {bs : List (CircuitBlock n c)}
      {tr₁ tr₂ : List Bool}
      (hbranch : SimExecBlocks cfg (branches (guard cfg.clbits)) tr₁ cfg₁)
      (hbs : SimExecBlocks cfg₁ bs tr₂ cfg₂) :
      SimExecBlocks cfg (.dqc guard branches :: bs) (tr₁ ++ tr₂) cfg₂
  | sqc_false {cfg cfg' : SimConfig n r c} {cond : (Fin c → Bool) → Bool}
      {body bs : List (CircuitBlock n c)} {tr : List Bool}
      (hcond : cond cfg.clbits = false)
      (hbs : SimExecBlocks cfg bs tr cfg') :
      SimExecBlocks cfg (.sqc cond body :: bs) tr cfg'
  | sqc_true {cfg cfg₁ cfg₂ : SimConfig n r c} {cond : (Fin c → Bool) → Bool}
      {body bs : List (CircuitBlock n c)} {tr₁ tr₂ : List Bool}
      (hcond : cond cfg.clbits = true)
      (hbody : SimExecBlocks cfg body tr₁ cfg₁)
      (hloop : SimExecBlocks cfg₁ (.sqc cond body :: bs) tr₂ cfg₂) :
      SimExecBlocks cfg (.sqc cond body :: bs) (tr₁ ++ tr₂) cfg₂

/-- Exact quantum reference execution of a block sequence. -/
inductive QuantumExecBlocks {n c : ℕ} :
    QuantumConfig n c → List (CircuitBlock n c) → List Bool → QuantumConfig n c → Prop
  | nil (cfg : QuantumConfig n c) :
      QuantumExecBlocks cfg [] [] cfg
  | cqc {cfg cfg₁ cfg₂ : QuantumConfig n c} {ops : List (CircuitOp n c)}
      {bs : List (CircuitBlock n c)} {tr₁ tr₂ : List Bool}
      (hops : QuantumExecOps cfg ops tr₁ cfg₁)
      (hbs : QuantumExecBlocks cfg₁ bs tr₂ cfg₂) :
      QuantumExecBlocks cfg (.cqc ops :: bs) (tr₁ ++ tr₂) cfg₂
  | dqc {cfg cfg₁ cfg₂ : QuantumConfig n c} {guard : (Fin c → Bool) → ℕ}
      {branches : ℕ → List (CircuitBlock n c)} {bs : List (CircuitBlock n c)}
      {tr₁ tr₂ : List Bool}
      (hbranch : QuantumExecBlocks cfg (branches (guard cfg.clbits)) tr₁ cfg₁)
      (hbs : QuantumExecBlocks cfg₁ bs tr₂ cfg₂) :
      QuantumExecBlocks cfg (.dqc guard branches :: bs) (tr₁ ++ tr₂) cfg₂
  | sqc_false {cfg cfg' : QuantumConfig n c} {cond : (Fin c → Bool) → Bool}
      {body bs : List (CircuitBlock n c)} {tr : List Bool}
      (hcond : cond cfg.clbits = false)
      (hbs : QuantumExecBlocks cfg bs tr cfg') :
      QuantumExecBlocks cfg (.sqc cond body :: bs) tr cfg'
  | sqc_true {cfg cfg₁ cfg₂ : QuantumConfig n c} {cond : (Fin c → Bool) → Bool}
      {body bs : List (CircuitBlock n c)} {tr₁ tr₂ : List Bool}
      (hcond : cond cfg.clbits = true)
      (hbody : QuantumExecBlocks cfg body tr₁ cfg₁)
      (hloop : QuantumExecBlocks cfg₁ (.sqc cond body :: bs) tr₂ cfg₂) :
      QuantumExecBlocks cfg (.sqc cond body :: bs) (tr₁ ++ tr₂) cfg₂

/-- Soundness and path-probability invariant of `SimExecOps`. -/
theorem simExecOps_sound {n r c : ℕ} {cfg cfg' : SimConfig n r c} {ops : List (CircuitOp n c)}
    {tr : List Bool} (hexec : SimExecOps cfg ops tr cfg') :
    QuantumExecOps cfg.toQuantum ops tr cfg'.toQuantum ∧
      (cfg.pGlobal = ‖cfg.state.toState‖ ^ 2 → cfg'.pGlobal = ‖cfg'.state.toState‖ ^ 2) := by
  induction hexec with
  | nil cfg =>
    exact ⟨QuantumExecOps.nil _, fun h ↦ h⟩
  | @gate cfg cfg' g ops tr hov _ ih =>
    have htoQ :
        ({ cfg with state := applyGate cfg.state g } : SimConfig n r c).toQuantum =
          { cfg.toQuantum with state := g.toPlacedGate.eval cfg.toQuantum.state } := by
      ext z
      · exact congrArg (fun v : Cslib.Quantum.Qubits n ↦ v.ofLp z)
          (applyGate_sound cfg.state g hov)
      · rfl
      · rfl
      · rfl
    refine ⟨QuantumExecOps.gate (htoQ ▸ ih.1), fun hp ↦ ih.2 ?_⟩
    change cfg.pGlobal = ‖(applyGate cfg.state g).toState‖ ^ 2
    rw [applyGate_sound cfg.state g hov, (g.toPlacedGate.eval).norm_map]
    exact hp
  | @measure_final cfg cfg' q cl ops tr _ ih =>
    have htoQ := handleMeasure_sound cfg q cl true false
    refine ⟨QuantumExecOps.measure_final (htoQ ▸ ih.1), fun hp ↦
      ih.2 (handleMeasure_pGlobal_eq_norm_sq cfg q cl true false hp)⟩
  | @measure_mid cfg cfg' q cl b ops tr _ ih =>
    have htoQ := handleMeasure_sound cfg q cl false b
    refine ⟨QuantumExecOps.measure_mid b (htoQ ▸ ih.1), fun hp ↦
      ih.2 (handleMeasure_pGlobal_eq_norm_sq cfg q cl false b hp)⟩

/-- Soundness and path-probability preservation of `ExecuteBlocks` (Algorithm 1). -/
theorem simExecBlocks_sound {n r c : ℕ} {cfg cfg' : SimConfig n r c}
    {blocks : List (CircuitBlock n c)} {tr : List Bool}
    (hexec : SimExecBlocks cfg blocks tr cfg') :
    QuantumExecBlocks cfg.toQuantum blocks tr cfg'.toQuantum ∧
      (cfg.pGlobal = ‖cfg.state.toState‖ ^ 2 → cfg'.pGlobal = ‖cfg'.state.toState‖ ^ 2) := by
  induction hexec with
  | nil cfg =>
    exact ⟨QuantumExecBlocks.nil _, fun hp ↦ hp⟩
  | cqc hops _ ih =>
    obtain ⟨hq₁, hp₁⟩ := simExecOps_sound hops
    exact ⟨QuantumExecBlocks.cqc hq₁ ih.1, fun hp ↦ ih.2 (hp₁ hp)⟩
  | dqc _ _ ih₁ ih₂ =>
    exact ⟨QuantumExecBlocks.dqc ih₁.1 ih₂.1, fun hp ↦ ih₂.2 (ih₁.2 hp)⟩
  | sqc_false hcond _ ih =>
    exact ⟨QuantumExecBlocks.sqc_false hcond ih.1, ih.2⟩
  | sqc_true hcond _ _ ih₁ ih₂ =>
    exact ⟨QuantumExecBlocks.sqc_true hcond ih₁.1 ih₂.1, fun hp ↦ ih₂.2 (ih₁.2 hp)⟩

/-- **Soundness of `Simulator` (Algorithm 1 / `alg:bddsim`, Section 4)**: starting from `|0⋯0⟩`
(`2 ≤ r`) and `p_global = 1`, every overflow-free symbolic execution of a parsed CQC/DQC/SQC
block sequence matches the exact quantum operational semantics on `Qubits n` and computes the
exact path probability `cfg'.pGlobal = ‖cfg'.state.toState‖²`. -/
theorem simulator_sound {n r c : ℕ} (hr : 2 ≤ r) {blocks : List (CircuitBlock n c)}
    {tr : List Bool} {cfg' : SimConfig n r c}
    (hexec : SimExecBlocks (SimConfig.init n r c) blocks tr cfg') :
    QuantumExecBlocks (QuantumConfig.init n c) blocks tr cfg'.toQuantum ∧
      cfg'.pGlobal = ‖cfg'.state.toState‖ ^ 2 := by
  obtain ⟨hq, hp⟩ := simExecBlocks_sound hexec
  rw [SimConfig.init_toQuantum hr] at hq
  exact ⟨hq, hp (SimConfig.init_pGlobal_eq_norm_sq hr)⟩

/-! ### Algorithm 2 (`alg:seqsim`): `BDDSeqSim` and Appendix A SQC Soundness -/

/-- One symbolic SQC iteration of `BDDSeqSim` (Algorithm 2, lines 3–10; Appendix A):
1. State composition via `stateCompose` (Theorem 1).
2. Execution of the dynamic body `C'` via `SimExecBlocks` (Algorithm 1 + Theorem 2).
3. State retention via `stateRetain` (Theorem 3).
4. Conditional probability evaluation via weighted model counting `wmcProb` (Challenge 3). -/
def BDDSeqSimStep {m l r c : ℕ} (body : List (CircuitBlock (m + l) c))
    (ψIn : BitSlicedState l r) (pIn : ℝ)
    (ex : BitSlicedState m r) (midTrace : List Bool) (M : Cslib.BitString m)
    (ψOut : BitSlicedState l r) (pOut : ℝ) : Prop :=
  ∃ midCfg : SimConfig (m + l) r c,
    SimExecBlocks ⟨stateCompose ex ψIn, pIn, fun _ ↦ false, []⟩ body midTrace midCfg ∧
    ψOut = stateRetain midCfg.state M ∧
    pOut = midCfg.pGlobal *
      (wmcProb midCfg.state (Finset.univ.filter fun z ↦ splitEx z = M) /
        wmcProb midCfg.state Finset.univ)

/-- Constructor lemma for `BDDSeqSimStep`. -/
theorem BDDSeqSimStep.intro {m l r c : ℕ} {body : List (CircuitBlock (m + l) c)}
    {ψIn ψOut : BitSlicedState l r} {pIn pOut : ℝ} {ex : BitSlicedState m r}
    {midTrace : List Bool} {M : Cslib.BitString m}
    (midCfg : SimConfig (m + l) r c)
    (hexec : SimExecBlocks ⟨stateCompose ex ψIn, pIn, fun _ ↦ false, []⟩ body midTrace midCfg)
    (hret : ψOut = stateRetain midCfg.state M)
    (hprob : pOut = midCfg.pGlobal *
      (wmcProb midCfg.state (Finset.univ.filter fun z ↦ splitEx z = M) /
        wmcProb midCfg.state Finset.univ)) :
    BDDSeqSimStep body ψIn pIn ex midTrace M ψOut pOut :=
  ⟨midCfg, hexec, hret, hprob⟩

/-- Exact quantum reference semantics for one SQC iteration on `H_ex ⊗ H_in`. -/
def QuantumSQCStep {m l c : ℕ} (body : List (CircuitBlock (m + l) c))
    (ΦIn : Cslib.Quantum.Qubits l) (pIn : ℝ)
    (e : Cslib.BitString m) (midTrace : List Bool) (M : Cslib.BitString m)
    (ΦOut : Cslib.Quantum.Qubits l) (pOut : ℝ) : Prop :=
  ∃ midCfg : QuantumConfig (m + l) c,
    QuantumExecBlocks
      ⟨(splitStateEquiv m l).symm (Cslib.Quantum.prodState (Cslib.Quantum.ket e) ΦIn),
        pIn, fun _ ↦ false, []⟩
      body midTrace midCfg ∧
    ΦOut = Cslib.Quantum.condState M (splitStateEquiv m l midCfg.state) ∧
    pOut = midCfg.pGlobal * (‖ΦOut‖ ^ 2 / ‖midCfg.state‖ ^ 2)

/-- **Soundness of one SQC iteration (Appendix A, lines 1061–1063; Algorithm 2)**:
chaining Theorem 1 (`stateCompose_sound`), `SimExecBlocks` soundness (`simExecBlocks_sound`),
Theorem 3 (`stateRetain_sound`), and weighted model counting (`wmcProb_eq_measureProb`) yields
exact agreement with `QuantumSQCStep` and preserves `pOut = ‖ψOut.toState‖²`. -/
theorem sqcStep_sound {m l r c : ℕ} {body : List (CircuitBlock (m + l) c)}
    {ψIn ψOut : BitSlicedState l r} {pIn pOut : ℝ} {ex : BitSlicedState m r}
    {e : Cslib.BitString m} {midTrace : List Bool} {M : Cslib.BitString m}
    (hk : ex.scale = 0) (hket : ex.toState = Cslib.Quantum.ket e)
    (hpIn : pIn = ‖ψIn.toState‖ ^ 2)
    (hstep : BDDSeqSimStep body ψIn pIn ex midTrace M ψOut pOut) :
    QuantumSQCStep body ψIn.toState pIn e midTrace M ψOut.toState pOut ∧
      pOut = ‖ψOut.toState‖ ^ 2 := by
  obtain ⟨midCfg, hexec, hret, hprob⟩ := hstep
  have hcomp :
      (stateCompose ex ψIn).toState =
        (splitStateEquiv m l).symm (Cslib.Quantum.prodState (Cslib.Quantum.ket e) ψIn.toState) := by
    apply (splitStateEquiv m l).injective
    rw [LinearIsometryEquiv.apply_symm_apply, stateCompose_sound ex ψIn hk hket, hket]
  have hnormComp : ‖(stateCompose ex ψIn).toState‖ ^ 2 = ‖ψIn.toState‖ ^ 2 := by
    rw [hcomp, (splitStateEquiv m l).symm.norm_map, Cslib.Quantum.norm_prodState,
      Cslib.Quantum.norm_ket, one_mul]
  obtain ⟨hqExec, hmidP⟩ := simExecBlocks_sound hexec
  have hmidP' : midCfg.pGlobal = ‖midCfg.state.toState‖ ^ 2 := hmidP (hpIn.trans hnormComp.symm)
  have hretQ :
      ψOut.toState = Cslib.Quantum.condState M (splitStateEquiv m l midCfg.state.toState) := by
    rw [hret]
    exact stateRetain_sound midCfg.state M
  have hnum : wmcProb midCfg.state (Finset.univ.filter fun z ↦ splitEx z = M) =
      ‖ψOut.toState‖ ^ 2 := by
    rw [hret, norm_stateRetain_sq]
  have hden : wmcProb midCfg.state Finset.univ = ‖midCfg.state.toState‖ ^ 2 := by
    rw [wmcProb_eq_measureProb, Cslib.Quantum.measureProb_univ]
  have hprobQ :
      pOut = midCfg.toQuantum.pGlobal * (‖ψOut.toState‖ ^ 2 / ‖midCfg.toQuantum.state‖ ^ 2) := by
    simpa only [SimConfig.toQuantum, hnum, hden] using hprob
  have hpOut : pOut = ‖ψOut.toState‖ ^ 2 := by
    rw [hprob, hnum, hden, hmidP']
    by_cases h0 : ‖midCfg.state.toState‖ ^ 2 = 0
    · have hzero : midCfg.state.toState = 0 :=
        norm_eq_zero.mp (by nlinarith [norm_nonneg midCfg.state.toState])
      rw [h0, zero_mul, hretQ, hzero]
      simp
    · exact mul_div_cancel₀ _ h0
  have hstart :
      ({ state := stateCompose ex ψIn, pGlobal := pIn, clbits := fun _ ↦ false,
         deferred := [] } : SimConfig (m + l) r c).toQuantum =
      ⟨(splitStateEquiv m l).symm (Cslib.Quantum.prodState (Cslib.Quantum.ket e) ψIn.toState),
        pIn, fun _ ↦ false, []⟩ := by
    ext z
    · exact congrArg (fun v : Cslib.Quantum.Qubits (m + l) ↦ v.ofLp z) hcomp
    · rfl
    · rfl
    · rfl
  exact ⟨⟨midCfg.toQuantum, hstart ▸ hqExec, hretQ, hprobQ⟩, hpOut⟩

/-- Multi-iteration execution of `BDDSeqSim` (Algorithm 2 / `alg:seqsim`, lines 1–14) over a
sequence of `(external input, internal mid-circuit trace, external outcome)` tuples. -/
inductive BDDSeqSimRun {m l r c : ℕ} (body : List (CircuitBlock (m + l) c)) :
    BitSlicedState l r → ℝ →
    List (BitSlicedState m r × List Bool × Cslib.BitString m) →
    BitSlicedState l r → ℝ → Prop
  | nil (ψ : BitSlicedState l r) (p : ℝ) :
      BDDSeqSimRun body ψ p [] ψ p
  | cons {ψ₀ ψ₁ ψ₂ : BitSlicedState l r} {p₀ p₁ p₂ : ℝ}
      {ex : BitSlicedState m r} {midTrace : List Bool} {M : Cslib.BitString m}
      {rest : List (BitSlicedState m r × List Bool × Cslib.BitString m)}
      (hstep : BDDSeqSimStep body ψ₀ p₀ ex midTrace M ψ₁ p₁)
      (hrest : BDDSeqSimRun body ψ₁ p₁ rest ψ₂ p₂) :
      BDDSeqSimRun body ψ₀ p₀ ((ex, midTrace, M) :: rest) ψ₂ p₂

/-- Exact multi-iteration quantum reference execution of an SQC. -/
inductive QuantumSQCRun {m l c : ℕ} (body : List (CircuitBlock (m + l) c)) :
    Cslib.Quantum.Qubits l → ℝ →
    List (Cslib.BitString m × List Bool × Cslib.BitString m) →
    Cslib.Quantum.Qubits l → ℝ → Prop
  | nil (Φ : Cslib.Quantum.Qubits l) (p : ℝ) :
      QuantumSQCRun body Φ p [] Φ p
  | cons {Φ₀ Φ₁ Φ₂ : Cslib.Quantum.Qubits l} {p₀ p₁ p₂ : ℝ}
      {e : Cslib.BitString m} {midTrace : List Bool} {M : Cslib.BitString m}
      {rest : List (Cslib.BitString m × List Bool × Cslib.BitString m)}
      (hstep : QuantumSQCStep body Φ₀ p₀ e midTrace M Φ₁ p₁)
      (hrest : QuantumSQCRun body Φ₁ p₁ rest Φ₂ p₂) :
      QuantumSQCRun body Φ₀ p₀ ((e, midTrace, M) :: rest) Φ₂ p₂

/-- Well-formedness pairing a list of symbolic external inputs `(0, {F_{x,ex}^i})` with their
corresponding computational basis strings `e_t`. -/
inductive ValidExternalInputs {m r : ℕ} :
    List (BitSlicedState m r × List Bool × Cslib.BitString m) →
    List (Cslib.BitString m × List Bool × Cslib.BitString m) → Prop
  | nil : ValidExternalInputs [] []
  | cons {ex : BitSlicedState m r} {e : Cslib.BitString m}
      {midTrace : List Bool} {M : Cslib.BitString m}
      {sRest : List (BitSlicedState m r × List Bool × Cslib.BitString m)}
      {qRest : List (Cslib.BitString m × List Bool × Cslib.BitString m)}
      (hk : ex.scale = 0) (hket : ex.toState = Cslib.Quantum.ket e)
      (hrest : ValidExternalInputs sRest qRest) :
      ValidExternalInputs ((ex, midTrace, M) :: sRest) ((e, midTrace, M) :: qRest)

private theorem bddSeqSimRun_sound_aux {m l r c : ℕ} {body : List (CircuitBlock (m + l) c)}
    {ψ₀ ψF : BitSlicedState l r} {p₀ pF : ℝ}
    {sSteps : List (BitSlicedState m r × List Bool × Cslib.BitString m)}
    {qSteps : List (Cslib.BitString m × List Bool × Cslib.BitString m)}
    (hvalid : ValidExternalInputs sSteps qSteps)
    (hp₀ : p₀ = ‖ψ₀.toState‖ ^ 2)
    (hrun : BDDSeqSimRun body ψ₀ p₀ sSteps ψF pF) :
    QuantumSQCRun body ψ₀.toState p₀ qSteps ψF.toState pF ∧
      pF = ‖ψF.toState‖ ^ 2 := by
  induction hrun generalizing qSteps with
  | nil ψ p =>
    cases hvalid
    exact ⟨QuantumSQCRun.nil _ _, hp₀⟩
  | @cons ψ₀ ψ₁ ψ₂ p₀ p₁ p₂ ex midTrace M rest hstep _ ih =>
    cases hvalid with
    | cons hk hket hvalidRest =>
      obtain ⟨hqStep, hp₁⟩ := sqcStep_sound hk hket hp₀ hstep
      obtain ⟨hqRest, hp₂⟩ := ih hvalidRest hp₁
      exact ⟨QuantumSQCRun.cons hqStep hqRest, hp₂⟩

/-- **Soundness of `BDDSeqSim` (Algorithm 2 / `alg:seqsim`, Section 4 & Appendix A)**:
for any normalized initial internal state (`‖ψ₀.toState‖ = 1`) and any sequence of computational-
basis external inputs, multi-iteration symbolic execution in `BDDSeqSim` agrees with exact quantum
SQC evolution and returns the exact path probability `pF = ‖ψF.toState‖²`. -/
theorem bddSeqSim_sound {m l r c : ℕ} {body : List (CircuitBlock (m + l) c)}
    {ψ₀ ψF : BitSlicedState l r} {pF : ℝ}
    {sSteps : List (BitSlicedState m r × List Bool × Cslib.BitString m)}
    {qSteps : List (Cslib.BitString m × List Bool × Cslib.BitString m)}
    (hnorm : ‖ψ₀.toState‖ = 1)
    (hvalid : ValidExternalInputs sSteps qSteps)
    (hrun : BDDSeqSimRun body ψ₀ 1 sSteps ψF pF) :
    QuantumSQCRun body ψ₀.toState 1 qSteps ψF.toState pF ∧
      pF = ‖ψF.toState‖ ^ 2 :=
  bddSeqSimRun_sound_aux hvalid (by rw [hnorm, one_pow]) hrun

/-! ### Unitary-Body SQC: Delayed Normalization vs. Step-by-Step `postMeasure` -/

/-- One unnormalized unitary SQC step: `Φ ↦ (⟨M| ⊗ I) U (|e⟩ ⊗ Φ)`. -/
noncomputable def sqcUnitaryStep {m l : ℕ}
    (U : Cslib.Quantum.Qubits (m + l) →ₗᵢ[ℂ] Cslib.Quantum.Qubits (m + l))
    (e M : Cslib.BitString m) (Φ : Cslib.Quantum.Qubits l) : Cslib.Quantum.Qubits l :=
  Cslib.Quantum.condState M
    (splitStateEquiv m l (U ((splitStateEquiv m l).symm
      (Cslib.Quantum.prodState (Cslib.Quantum.ket e) Φ))))

/-- Coordinatewise characterization of `sqcUnitaryStep`. -/
theorem sqcUnitaryStep_apply {m l : ℕ}
    (U : Cslib.Quantum.Qubits (m + l) →ₗᵢ[ℂ] Cslib.Quantum.Qubits (m + l))
    (e M : Cslib.BitString m) (Φ : Cslib.Quantum.Qubits l) (t : Cslib.BitString l) :
    (sqcUnitaryStep U e M Φ).ofLp t =
      (U ((splitStateEquiv m l).symm
        (Cslib.Quantum.prodState (Cslib.Quantum.ket e) Φ))).ofLp (joinBits M t) := by
  unfold sqcUnitaryStep
  rw [Cslib.Quantum.condState_apply, splitStateEquiv_apply]

/-- `sqcUnitaryStep` is `ℂ`-homogeneous in the internal state `Φ`. -/
theorem sqcUnitaryStep_smul {m l : ℕ}
    (U : Cslib.Quantum.Qubits (m + l) →ₗᵢ[ℂ] Cslib.Quantum.Qubits (m + l))
    (e M : Cslib.BitString m) (α : ℂ) (Φ : Cslib.Quantum.Qubits l) :
    sqcUnitaryStep U e M (α • Φ) = α • sqcUnitaryStep U e M Φ := by
  have hprod :
      Cslib.Quantum.prodState (Cslib.Quantum.ket e) (α • Φ) =
        α • Cslib.Quantum.prodState (Cslib.Quantum.ket e) Φ := by
    ext ⟨s, t⟩
    simp only [Cslib.Quantum.prodState_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    ring
  unfold sqcUnitaryStep
  rw [hprod, map_smul, map_smul, map_smul, map_smul]

/-- Multi-iteration unnormalized unitary SQC evolution. -/
noncomputable def sqcUnitaryUnnorm {m l : ℕ}
    (U : Cslib.Quantum.Qubits (m + l) →ₗᵢ[ℂ] Cslib.Quantum.Qubits (m + l))
    (Φ : Cslib.Quantum.Qubits l) :
    List (Cslib.BitString m × Cslib.BitString m) → Cslib.Quantum.Qubits l
  | [] => Φ
  | (e, M) :: rest => sqcUnitaryUnnorm U (sqcUnitaryStep U e M Φ) rest

@[simp]
theorem sqcUnitaryUnnorm_nil {m l : ℕ}
    (U : Cslib.Quantum.Qubits (m + l) →ₗᵢ[ℂ] Cslib.Quantum.Qubits (m + l))
    (Φ : Cslib.Quantum.Qubits l) :
    sqcUnitaryUnnorm U Φ [] = Φ := by
  rfl

@[simp]
theorem sqcUnitaryUnnorm_cons {m l : ℕ}
    (U : Cslib.Quantum.Qubits (m + l) →ₗᵢ[ℂ] Cslib.Quantum.Qubits (m + l))
    (Φ : Cslib.Quantum.Qubits l) (e M : Cslib.BitString m)
    (rest : List (Cslib.BitString m × Cslib.BitString m)) :
    sqcUnitaryUnnorm U Φ ((e, M) :: rest) =
      sqcUnitaryUnnorm U (sqcUnitaryStep U e M Φ) rest := by
  rfl

/-- Concatenation law for `sqcUnitaryUnnorm`. -/
theorem sqcUnitaryUnnorm_append {m l : ℕ}
    (U : Cslib.Quantum.Qubits (m + l) →ₗᵢ[ℂ] Cslib.Quantum.Qubits (m + l))
    (Φ : Cslib.Quantum.Qubits l)
    (s₁ s₂ : List (Cslib.BitString m × Cslib.BitString m)) :
    sqcUnitaryUnnorm U Φ (s₁ ++ s₂) = sqcUnitaryUnnorm U (sqcUnitaryUnnorm U Φ s₁) s₂ := by
  induction s₁ generalizing Φ with
  | nil => rfl
  | cons a s₁ ih => exact ih _

/-- Multi-iteration step-by-step renormalized unitary SQC evolution, pairing the normalized internal
state (`Cslib.Quantum.postMeasure`) with the accumulated Born-rule product probability. -/
noncomputable def sqcUnitaryNorm {m l : ℕ}
    (U : Cslib.Quantum.Qubits (m + l) →ₗᵢ[ℂ] Cslib.Quantum.Qubits (m + l))
    (Φ : Cslib.Quantum.Qubits l) (p : ℝ) :
    List (Cslib.BitString m × Cslib.BitString m) → Cslib.Quantum.Qubits l × ℝ
  | [] => (Φ, p)
  | (e, M) :: rest =>
    let Ψ := splitStateEquiv m l (U ((splitStateEquiv m l).symm
      (Cslib.Quantum.prodState (Cslib.Quantum.ket e) Φ)))
    let pStep := ‖Cslib.Quantum.condState M Ψ‖ ^ 2
    sqcUnitaryNorm U (Cslib.Quantum.postMeasure M Ψ) (p * pStep) rest

private theorem sqcUnitary_unnorm_smul {m l : ℕ}
    (U : Cslib.Quantum.Qubits (m + l) →ₗᵢ[ℂ] Cslib.Quantum.Qubits (m + l))
    (α : ℂ) (Φ : Cslib.Quantum.Qubits l)
    (steps : List (Cslib.BitString m × Cslib.BitString m)) :
    sqcUnitaryUnnorm U (α • Φ) steps = α • sqcUnitaryUnnorm U Φ steps := by
  induction steps generalizing Φ with
  | nil => rfl
  | cons p rest ih =>
    simp only [sqcUnitaryUnnorm, sqcUnitaryStep_smul]
    exact ih _

private theorem sqcUnitary_norm_prob_scale {m l : ℕ}
    (U : Cslib.Quantum.Qubits (m + l) →ₗᵢ[ℂ] Cslib.Quantum.Qubits (m + l))
    (Φ : Cslib.Quantum.Qubits l) (p q : ℝ)
    (steps : List (Cslib.BitString m × Cslib.BitString m)) :
    sqcUnitaryNorm U Φ (p * q) steps =
      ((sqcUnitaryNorm U Φ q steps).1, p * (sqcUnitaryNorm U Φ q steps).2) := by
  induction steps generalizing Φ q with
  | nil => rfl
  | cons step rest ih =>
    simp only [sqcUnitaryNorm, mul_assoc]
    exact ih _ _

/-- **Delayed-normalization equivalence**: for any normalized initial internal state `Φ₀` and any
positive-probability sequence of `(external input, external outcome)` pairs, unnormalized SQC
simulation (`BDDSeqSim`) produces:
1. squared norm equal to the exact product of step-by-step conditional probabilities, and
2. final normalized state identical to step-by-step `Cslib.Quantum.postMeasure` renormalization. -/
theorem sqcUnitary_unnorm_eq_norm {m l : ℕ}
    (U : Cslib.Quantum.Qubits (m + l) →ₗᵢ[ℂ] Cslib.Quantum.Qubits (m + l))
    (Φ₀ : Cslib.Quantum.Qubits l) (hnorm : ‖Φ₀‖ = 1)
    (steps : List (Cslib.BitString m × Cslib.BitString m))
    (hne : sqcUnitaryUnnorm U Φ₀ steps ≠ 0) :
    ‖sqcUnitaryUnnorm U Φ₀ steps‖ ^ 2 = (sqcUnitaryNorm U Φ₀ 1 steps).2 ∧
      (((‖sqcUnitaryUnnorm U Φ₀ steps‖⁻¹ : ℝ) : ℂ)) • sqcUnitaryUnnorm U Φ₀ steps =
        (sqcUnitaryNorm U Φ₀ 1 steps).1 := by
  induction steps generalizing Φ₀ with
  | nil =>
    simp [sqcUnitaryUnnorm, sqcUnitaryNorm, hnorm]
  | cons step rest ih =>
    rcases step with ⟨e, M⟩
    set Ψ := splitStateEquiv m l (U ((splitStateEquiv m l).symm
      (Cslib.Quantum.prodState (Cslib.Quantum.ket e) Φ₀)))
    set Φ₁ := sqcUnitaryStep U e M Φ₀
    have hΦ₁_eq : Φ₁ = Cslib.Quantum.condState M Ψ := rfl
    have hΦ₁_ne : Φ₁ ≠ 0 := by
      intro h0
      apply hne
      simp only [sqcUnitaryUnnorm]
      change sqcUnitaryUnnorm U Φ₁ rest = 0
      rw [h0]
      have hzero := sqcUnitary_unnorm_smul U 0 (0 : Cslib.Quantum.Qubits l) rest
      simpa only [zero_smul] using hzero
    have hnorm1_pos : 0 < ‖Φ₁‖ := norm_pos_iff.mpr hΦ₁_ne
    have hnorm1_ne : ‖Φ₁‖ ≠ 0 := ne_of_gt hnorm1_pos
    set Φ₁Norm := Cslib.Quantum.postMeasure M Ψ
    have hnorm_post : ‖Φ₁Norm‖ = 1 :=
      Cslib.Quantum.norm_postMeasure M Ψ (hΦ₁_eq ▸ hΦ₁_ne)
    have hpost_eq : Φ₁Norm = (((‖Φ₁‖⁻¹ : ℝ) : ℂ)) • Φ₁ := by
      change Cslib.Quantum.postMeasure M Ψ = _
      rw [Cslib.Quantum.postMeasure_def, ← hΦ₁_eq]
    have hscale : Φ₁ = ((‖Φ₁‖ : ℝ) : ℂ) • Φ₁Norm := by
      rw [hpost_eq, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hnorm1_ne,
        Complex.ofReal_one, one_smul]
    have hunnorm :
        sqcUnitaryUnnorm U Φ₀ ((e, M) :: rest) =
          ((‖Φ₁‖ : ℝ) : ℂ) • sqcUnitaryUnnorm U Φ₁Norm rest := by
      simp only [sqcUnitaryUnnorm]
      change sqcUnitaryUnnorm U Φ₁ rest = _
      conv_lhs => rw [hscale]
      exact sqcUnitary_unnorm_smul U _ _ _
    have hrest_ne : sqcUnitaryUnnorm U Φ₁Norm rest ≠ 0 := by
      intro h0
      apply hne
      rw [hunnorm, h0, smul_zero]
    obtain ⟨ihP, ihS⟩ := ih Φ₁Norm hnorm_post hrest_ne
    have hstepNorm :
        sqcUnitaryNorm U Φ₀ 1 ((e, M) :: rest) =
          ((sqcUnitaryNorm U Φ₁Norm 1 rest).1,
            ‖Φ₁‖ ^ 2 * (sqcUnitaryNorm U Φ₁Norm 1 rest).2) := by
      change sqcUnitaryNorm U Φ₁Norm (1 * ‖Φ₁‖ ^ 2) rest = _
      rw [one_mul]
      have hsc := sqcUnitary_norm_prob_scale U Φ₁Norm (‖Φ₁‖ ^ 2) 1 rest
      simpa only [mul_one] using hsc
    rw [hunnorm, hstepNorm]
    constructor
    · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hnorm1_pos, mul_pow, ihP]
    · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hnorm1_pos, mul_inv,
        Complex.ofReal_mul, smul_smul]
      have hcancel :
          ((‖Φ₁‖⁻¹ : ℝ) : ℂ) * ((‖sqcUnitaryUnnorm U Φ₁Norm rest‖⁻¹ : ℝ) : ℂ) *
            ((‖Φ₁‖ : ℝ) : ℂ) =
          ((‖sqcUnitaryUnnorm U Φ₁Norm rest‖⁻¹ : ℝ) : ℂ) := by
        rw [mul_comm (((‖Φ₁‖⁻¹ : ℝ) : ℂ)), mul_assoc, ← Complex.ofReal_mul,
          inv_mul_cancel₀ hnorm1_ne, Complex.ofReal_one, mul_one]
      rw [hcancel, ihS]

/-! ### Bounded State Reachability and Measurement Outcome Reachability (Sections 5.2–5.3 & 6) -/

/-- Squared-norm conservation for one unitary SQC step on a `1`-qubit external register:
splitting over the two outcomes `false` and `true` preserves `‖Φ‖²`. -/
theorem norm_sqcUnitaryStep_add {l : ℕ}
    (U : Cslib.Quantum.Qubits (1 + l) →ₗᵢ[ℂ] Cslib.Quantum.Qubits (1 + l))
    (e : Cslib.BitString 1) (Φ : Cslib.Quantum.Qubits l) (cont : Bool) :
    ‖sqcUnitaryStep U e (fun _ ↦ cont) Φ‖ ^ 2 +
        ‖sqcUnitaryStep U e (fun _ ↦ !cont) Φ‖ ^ 2 = ‖Φ‖ ^ 2 := by
  set Ψ := splitStateEquiv 1 l (U ((splitStateEquiv 1 l).symm
    (Cslib.Quantum.prodState (Cslib.Quantum.ket e) Φ)))
  have hnormΨ : ‖Ψ‖ ^ 2 = ‖Φ‖ ^ 2 := by
    rw [LinearIsometryEquiv.norm_map, U.norm_map, LinearIsometryEquiv.norm_map,
      Cslib.Quantum.norm_prodState, Cslib.Quantum.norm_ket, one_mul]
  have h0 : ‖sqcUnitaryStep U e (fun _ ↦ cont) Φ‖ ^ 2 =
      Cslib.Quantum.measureProb Ψ (Finset.univ.filter fun p ↦ p.1 = fun _ ↦ cont) :=
    Cslib.Quantum.norm_condState_sq _ Ψ
  have h1 : ‖sqcUnitaryStep U e (fun _ ↦ !cont) Φ‖ ^ 2 =
      Cslib.Quantum.measureProb Ψ (Finset.univ.filter fun p ↦ p.1 = fun _ ↦ !cont) :=
    Cslib.Quantum.norm_condState_sq _ Ψ
  rw [h0, h1, ← hnormΨ, ← Cslib.Quantum.measureProb_univ Ψ]
  unfold Cslib.Quantum.measureProb
  have hcompl :
      Finset.univ.filter (fun p : Cslib.BitString 1 × Cslib.BitString l ↦
        p.1 = fun _ ↦ !cont) =
      Finset.univ.filter (fun p : Cslib.BitString 1 × Cslib.BitString l ↦
        ¬(p.1 = fun _ ↦ cont)) := by
    ext ⟨s, t⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, Fin.forall_fin_one]
    cases s 0 <;> cases cont <;> simp
  rw [hcompl, Finset.sum_filter_add_sum_filter_not]

/-- Path probability `p_path(i)` of observing `i` continuation outcomes `cont` followed by
termination outcome `!cont` on a `1`-qubit external flag/ancilla register (Sections 5.3 & 6.3). -/
noncomputable def termPathProb {l : ℕ}
    (U : Cslib.Quantum.Qubits (1 + l) →ₗᵢ[ℂ] Cslib.Quantum.Qubits (1 + l))
    (Φ₀ : Cslib.Quantum.Qubits l) (e : Cslib.BitString 1) (cont : Bool) (i : ℕ) : ℝ :=
  ‖sqcUnitaryUnnorm U Φ₀
    (List.replicate i (e, fun _ ↦ cont) ++ [(e, fun _ ↦ !cont)])‖ ^ 2

/-- Characterization of `termPathProb` as squared norm of the unnormalized state. -/
theorem termPathProb_eq {l : ℕ}
    (U : Cslib.Quantum.Qubits (1 + l) →ₗᵢ[ℂ] Cslib.Quantum.Qubits (1 + l))
    (Φ₀ : Cslib.Quantum.Qubits l) (e : Cslib.BitString 1) (cont : Bool) (i : ℕ) :
    termPathProb U Φ₀ e cont i =
      ‖sqcUnitaryUnnorm U Φ₀
        (List.replicate i (e, fun _ ↦ cont) ++ [(e, fun _ ↦ !cont)])‖ ^ 2 := by
  rfl

/-- Cumulative termination probability `p_term(k) = ∑_{i=0}^k p_path(i)` within `k + 1` iterations
(`arXiv:2605.14881`, Section 6.3, line 994). -/
noncomputable def cumTermProb {l : ℕ}
    (U : Cslib.Quantum.Qubits (1 + l) →ₗᵢ[ℂ] Cslib.Quantum.Qubits (1 + l))
    (Φ₀ : Cslib.Quantum.Qubits l) (e : Cslib.BitString 1) (cont : Bool) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), termPathProb U Φ₀ e cont i

/-- Characterization of `cumTermProb` as the finite sum of first-hitting path probabilities. -/
theorem cumTermProb_eq {l : ℕ}
    (U : Cslib.Quantum.Qubits (1 + l) →ₗᵢ[ℂ] Cslib.Quantum.Qubits (1 + l))
    (Φ₀ : Cslib.Quantum.Qubits l) (e : Cslib.BitString 1) (cont : Bool) (k : ℕ) :
    cumTermProb U Φ₀ e cont k = ∑ i ∈ Finset.range (k + 1), termPathProb U Φ₀ e cont i := by
  rfl

/-- Survival probability `p_surv(n)` of observing `n` consecutive continuation outcomes `cont`. -/
noncomputable def survivalProb {l : ℕ}
    (U : Cslib.Quantum.Qubits (1 + l) →ₗᵢ[ℂ] Cslib.Quantum.Qubits (1 + l))
    (Φ₀ : Cslib.Quantum.Qubits l) (e : Cslib.BitString 1) (cont : Bool) (n : ℕ) : ℝ :=
  ‖sqcUnitaryUnnorm U Φ₀ (List.replicate n (e, fun _ ↦ cont))‖ ^ 2

/-- Characterization of `survivalProb` as squared norm of the surviving unnormalized state. -/
theorem survivalProb_eq {l : ℕ}
    (U : Cslib.Quantum.Qubits (1 + l) →ₗᵢ[ℂ] Cslib.Quantum.Qubits (1 + l))
    (Φ₀ : Cslib.Quantum.Qubits l) (e : Cslib.BitString 1) (cont : Bool) (n : ℕ) :
    survivalProb U Φ₀ e cont n =
      ‖sqcUnitaryUnnorm U Φ₀ (List.replicate n (e, fun _ ↦ cont))‖ ^ 2 := by
  rfl

/-- **Quantum state reachability criterion (Sections 5.2 & 6.2)**: for a flag-qubit SQC with
continuation outcome `0` and target-hit outcome `1`, the first-hitting probability `p_path(i)`
of pattern `0^i 1` is strictly positive iff the post-body state at iteration `i + 1` has a nonzero
component with flag qubit `q_0 = 1`. -/
theorem termPathProb_pos_iff {l : ℕ}
    (U : Cslib.Quantum.Qubits (1 + l) →ₗᵢ[ℂ] Cslib.Quantum.Qubits (1 + l))
    (Φ₀ : Cslib.Quantum.Qubits l) (e : Cslib.BitString 1) (cont : Bool) (i : ℕ) :
    0 < termPathProb U Φ₀ e cont i ↔
      sqcUnitaryStep U e (fun _ ↦ !cont)
        (sqcUnitaryUnnorm U Φ₀ (List.replicate i (e, fun _ ↦ cont))) ≠ 0 := by
  unfold termPathProb
  rw [sqcUnitaryUnnorm_append]
  simp only [sqcUnitaryUnnorm]
  constructor
  · intro hpos h0
    rw [h0, norm_zero, zero_pow (by norm_num)] at hpos
    exact lt_irrefl 0 hpos
  · intro hne
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)

/-- **Measurement-outcome reachability conservation law (Sections 5.3 & 6.3)**:
for any normalized initial internal state `Φ₀`, the cumulative termination probability
`p_term(k) = ∑_{i=0}^k p_path(i)` plus the survival probability after `k + 1` continuing iterations
equals `1` identically. -/
theorem cumTermProb_add_survivalProb {l : ℕ}
    (U : Cslib.Quantum.Qubits (1 + l) →ₗᵢ[ℂ] Cslib.Quantum.Qubits (1 + l))
    (Φ₀ : Cslib.Quantum.Qubits l) (hnorm : ‖Φ₀‖ = 1)
    (e : Cslib.BitString 1) (cont : Bool) (k : ℕ) :
    cumTermProb U Φ₀ e cont k + survivalProb U Φ₀ e cont (k + 1) = 1 := by
  have hstep (i : ℕ) :
      survivalProb U Φ₀ e cont (i + 1) + termPathProb U Φ₀ e cont i =
        survivalProb U Φ₀ e cont i := by
    unfold survivalProb termPathProb
    rw [List.replicate_succ', sqcUnitaryUnnorm_append, sqcUnitaryUnnorm_append]
    simp only [sqcUnitaryUnnorm]
    exact norm_sqcUnitaryStep_add U e
      (sqcUnitaryUnnorm U Φ₀ (List.replicate i (e, fun _ ↦ cont))) cont
  induction k with
  | zero =>
    unfold cumTermProb
    simp only [zero_add, Finset.sum_range_one]
    have h0 := hstep 0
    have hsurv0 : survivalProb U Φ₀ e cont 0 = 1 := by
      rw [survivalProb, List.replicate_zero, sqcUnitaryUnnorm, hnorm, one_pow]
    linarith
  | succ k ih =>
    unfold cumTermProb at ih ⊢
    rw [Finset.sum_range_succ]
    have hk := hstep (k + 1)
    linarith

/-- Cumulative termination probability lies in `[0, 1]`. -/
theorem cumTermProb_mem_Icc {l : ℕ}
    (U : Cslib.Quantum.Qubits (1 + l) →ₗᵢ[ℂ] Cslib.Quantum.Qubits (1 + l))
    (Φ₀ : Cslib.Quantum.Qubits l) (hnorm : ‖Φ₀‖ = 1)
    (e : Cslib.BitString 1) (cont : Bool) (k : ℕ) :
    0 ≤ cumTermProb U Φ₀ e cont k ∧ cumTermProb U Φ₀ e cont k ≤ 1 := by
  have hnn : 0 ≤ cumTermProb U Φ₀ e cont k :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsurv : 0 ≤ survivalProb U Φ₀ e cont (k + 1) := sq_nonneg _
  have hcons := cumTermProb_add_survivalProb U Φ₀ hnorm e cont k
  exact ⟨hnn, by linarith⟩

/-- Cumulative termination probability `p_term(k)` is monotone nondecreasing in `k`. -/
theorem cumTermProb_mono {l : ℕ}
    (U : Cslib.Quantum.Qubits (1 + l) →ₗᵢ[ℂ] Cslib.Quantum.Qubits (1 + l))
    (Φ₀ : Cslib.Quantum.Qubits l) (e : Cslib.BitString 1) (cont : Bool)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    cumTermProb U Φ₀ e cont k₁ ≤ cumTermProb U Φ₀ e cont k₂ := by
  unfold cumTermProb
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hk))
    fun _ _ _ ↦ sq_nonneg _

end Papers.arxiv_2605_14881
