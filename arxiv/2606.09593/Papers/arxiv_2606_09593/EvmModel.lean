module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian C. Moore, Fernando Paredes García,
   "Parent-Hash DAG: A Cost Analysis of Constant-Time Append for On-Chain Registries",
   arXiv:2606.09593, https://arxiv.org/abs/2606.09593. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Data.Finset.Disjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# EVM Gas Model and $O(1)$ Complexity of Parent-Hash DAG Append

This module formalizes the EVM storage and per-transaction access-list model of Section 2 and
Section 3.1 of Moore and Paredes García (`arXiv:2606.09593`, `main.tex`), establishing:

* The contract storage footprint $\mathcal{O}(n)$ of a Parent-Hash DAG (PHDAG) registry of
  cardinality $n$, with $|\mathcal{O}(n)| = 3n + 1$ (`main.tex:541-555`).
* Operational execution semantics for EVM `SLOAD` and `SSTORE` under both the paper's nominal
  EIP-2929/3529 schedule (`EvmGasSchedule`) and exact EIP-2200/2929 value-transition pricing
  (`Eip2200Schedule`).
* **Lemma 1** (`lemma:bounded`, `main.tex:471-517`): bounded on-chain EVM operations per PHDAG
  append, independent of registry size $n$ and graph depth.
* **Lemma 2** (`lemma:nodep`, `main.tex:525-666`): exact storage-gas evaluation of the 7-step
  append trace (`3 * γ_R + 3 * γ + β` non-root, `2 * γ_R + 2 * γ + γ_0 + β` root), registry-size
  invariance ($\partial G / \partial n = 0$), and the exact EIP-2200/2929 steady-state invariance
  ($n \ge 1$) together with the one-time $n = 0$ counter-initialization delta (`sstoreSet -
  sstoreReset`, evaluating to `17,100` gas under standard constants as noted in Sections 5–6).
* **Theorem 1** (`thm:phdag`, `eq:phdag`, `main.tex:668-714`): explicit constant gas bound and
  $O(1)$ complexity in registry size and tree depth, proved under both Mathlib's
  `Asymptotics.IsBigO` and `Cslib.CostIsBigO`.
* Unconditional non-degenerate witness (`phdag_nonvacuity_witness`) using `concreteLayoutNat`
  on `ℕ` slots with realistic EIP-2929/3529 and EIP-2200/2929 prices.
-/

public section

open Filter

namespace Papers.arxiv_2606_09593

/-- Concrete 256-bit EVM storage slot address (`{0, 1}^{256}`). -/
abbrev EvmWord : Type := BitVec 256

/-- Nominal EVM gas schedule from Section 2.1 and Lemma `lemma:nodep` (`main.tex:174-219`,
`564-650`, `688-714`). -/
@[ext]
structure EvmGasSchedule where
  /-- Fixed per-transaction overhead $\alpha_{\mathrm{PHDAG}}$ (base transaction, calldata, event
  emission, and input validation). -/
  txFixedOverhead : ℕ
  /-- Nominal cold / zero-to-nonzero `SSTORE` allocation cost $\gamma$ ($\approx 22{,}100$). -/
  coldSstore : ℕ
  /-- Nominal warm `SSTORE` reset cost $\beta$ ($\approx 5{,}000$). -/
  warmSstore : ℕ
  /-- Zero-to-zero no-op `SSTORE` cost (incurred by root appends writing zero to `parents`). -/
  zeroSstore : ℕ
  /-- Cold `SLOAD` cost $\gamma_{\mathrm{R}}$ ($\approx 2{,}100$). -/
  coldSload : ℕ
  /-- Warm `SLOAD` cost $\beta_{\mathrm{R}}$ ($\approx 100$). -/
  warmSload : ℕ
  deriving DecidableEq, Repr

/-- Standard nominal EIP-2929/3529 gas constants quoted in Section 2.1 (`main.tex:195-218`). -/
@[expose] def standardNominalSchedule : EvmGasSchedule where
  txFixedOverhead := 24800
  coldSstore := 22100
  warmSstore := 5000
  zeroSstore := 2200
  coldSload := 2100
  warmSload := 100

/-- Exact EIP-2200 / EIP-2929 value-transition gas schedule (`main.tex:188-205`, `705-710`). -/
@[ext]
structure Eip2200Schedule where
  /-- Fixed per-transaction overhead (base transaction, calldata, event, validation). -/
  txFixedOverhead : ℕ
  /-- Cold slot access surcharge (`COLD_SLOAD_COST`, `2100` gas). -/
  coldSload : ℕ
  /-- Warm slot access / no-op cost (`WARM_STORAGE_READ_COST`, `100` gas). -/
  warmSload : ℕ
  /-- Zero-to-nonzero allocation base cost (`SSTORE_SET_GAS`, `20000` gas). -/
  sstoreSet : ℕ
  /-- Nonzero-to-nonzero update base cost (`SSTORE_RESET_GAS`, `2900` gas). -/
  sstoreReset : ℕ
  deriving DecidableEq, Repr

/-- Standard EIP-2200 / EIP-2929 constants on Ethereum mainnet and Base Sepolia. -/
@[expose] def standardEip2200Schedule : Eip2200Schedule where
  txFixedOverhead := 24876
  coldSload := 2100
  warmSload := 100
  sstoreSet := 20000
  sstoreReset := 2900

/-- Elementary EVM operations modeled in the PHDAG and IMT execution traces. -/
inductive EvmOp (K V : Type*) where
  /-- Constant-time input validation step (length / non-empty checks). -/
  | validate
  /-- Storage read `SLOAD` at slot `slot`. -/
  | sload (slot : K)
  /-- Storage write `SSTORE` storing `val` into slot `slot`. -/
  | sstore (slot : K) (val : V)
  /-- Single `keccak256` hash evaluation. -/
  | keccak256
  /-- Single `LOG` event emission (`Appended` or `Inserted`). -/
  | emitLog
  /-- Fixed per-iteration loop control overhead. -/
  | loopStep
  deriving DecidableEq, Repr

/-- Transient EVM execution state during a single transaction: world storage mapping $\sigma$,
per-transaction access list $\mathcal{A}_t$, and cumulative storage gas consumed. -/
@[ext]
structure EvmExecState (K V : Type*) where
  /-- Persistent contract storage $\sigma : K \to V$. -/
  storage : K → V
  /-- Per-transaction transient access list $\mathcal{A}_t \subseteq K$. -/
  accessList : Finset K
  /-- Cumulative storage gas charged so far in the current transaction. -/
  storageGas : ℕ

/-- Initial transaction state before step $t = 0$: $\mathcal{A}_0 = \emptyset$ and zero storage gas
(`main.tex:582-584`). -/
def EvmExecState.init {K V : Type*} (σ : K → V) : EvmExecState K V where
  storage := σ
  accessList := ∅
  storageGas := 0

/-- Gas charged by a single `SLOAD` under `EvmGasSchedule`. -/
def EvmGasSchedule.sloadCost (sched : EvmGasSchedule) (warm : Bool) : ℕ :=
  if warm then sched.warmSload else sched.coldSload

/-- Gas charged by a single `SSTORE` under the paper's nominal schedule (`main.tex:570-637`):
a zero-to-zero write is billed at `zeroSstore`, a zero-to-nonzero allocation is billed at
`coldSstore`, a warm write to a nonzero slot is billed at `warmSstore`, and a cold write to a
nonzero slot is billed at `coldSstore`. -/
def EvmGasSchedule.sstoreCost {V : Type*} [DecidableEq V] [Zero V]
    (sched : EvmGasSchedule) (warm : Bool) (oldVal newVal : V) : ℕ :=
  if oldVal = 0 ∧ newVal = 0 then
    sched.zeroSstore
  else if oldVal = 0 then
    sched.coldSstore
  else if warm then
    sched.warmSstore
  else
    sched.coldSstore

/-- Execute one EVM operation under the paper's nominal gas schedule, monotonically updating the
transient access list $\mathcal{A}_{t+1} = \mathcal{A}_t \cup \{k\}$ (`main.tex:580-582`). -/
def execNominalOp {K V : Type*} [DecidableEq K] [DecidableEq V] [Zero V]
    (sched : EvmGasSchedule) (st : EvmExecState K V) : EvmOp K V → EvmExecState K V
  | .sload k =>
      { storage := st.storage
        accessList := insert k st.accessList
        storageGas := st.storageGas + sched.sloadCost (decide (k ∈ st.accessList)) }
  | .sstore k v =>
      { storage := Function.update st.storage k v
        accessList := insert k st.accessList
        storageGas :=
          st.storageGas + sched.sstoreCost (decide (k ∈ st.accessList)) (st.storage k) v }
  | _ => st

/-- Execute a sequence of EVM operations under the paper's nominal gas schedule. -/
def execNominalTrace {K V : Type*} [DecidableEq K] [DecidableEq V] [Zero V]
    (sched : EvmGasSchedule) (st : EvmExecState K V) (ops : List (EvmOp K V)) :
    EvmExecState K V :=
  ops.foldl (execNominalOp sched) st

/-- Gas charged by a single `SLOAD` under exact EIP-2200/2929 pricing. -/
def Eip2200Schedule.sloadCost (sched : Eip2200Schedule) (warm : Bool) : ℕ :=
  if warm then sched.warmSload else sched.coldSload

/-- Gas charged by a single `SSTORE` under exact EIP-2200/2929 value-transition pricing:
cold access adds `coldSload`; `oldVal = newVal` costs `warmSload`, `0 → nonzero` costs `sstoreSet`,
and `nonzero → nonzero` costs `sstoreReset`. -/
def Eip2200Schedule.sstoreCost {V : Type*} [DecidableEq V] [Zero V]
    (sched : Eip2200Schedule) (warm : Bool) (oldVal newVal : V) : ℕ :=
  (if warm then 0 else sched.coldSload) +
    if oldVal = newVal then sched.warmSload
    else if oldVal = 0 then sched.sstoreSet
    else sched.sstoreReset

/-- Execute one EVM operation under exact EIP-2200/2929 pricing. -/
def execEip2200Op {K V : Type*} [DecidableEq K] [DecidableEq V] [Zero V]
    (sched : Eip2200Schedule) (st : EvmExecState K V) : EvmOp K V → EvmExecState K V
  | .sload k =>
      { storage := st.storage
        accessList := insert k st.accessList
        storageGas := st.storageGas + sched.sloadCost (decide (k ∈ st.accessList)) }
  | .sstore k v =>
      { storage := Function.update st.storage k v
        accessList := insert k st.accessList
        storageGas :=
          st.storageGas + sched.sstoreCost (decide (k ∈ st.accessList)) (st.storage k) v }
  | _ => st

/-- Execute a sequence of EVM operations under exact EIP-2200/2929 pricing. -/
def execEip2200Trace {K V : Type*} [DecidableEq K] [DecidableEq V] [Zero V]
    (sched : Eip2200Schedule) (st : EvmExecState K V) (ops : List (EvmOp K V)) :
    EvmExecState K V :=
  ops.foldl (execEip2200Op sched) st

/-! ### PHDAG Storage Layout and Footprint (`main.tex:541-563`) -/

/-- Solidity storage layout of a deployed PHDAG contract (`main.tex:541-563`):
three mapping positions `pReg`, `pPar`, `pMan` accessed via `slotAddr key pos` (modeling
`keccak256(key ‖ pos)`), and the fixed monotonic counter slot `ctrSlot`. -/
@[ext]
structure PhdagLayout (K : Type*) where
  /-- Mapping slot-address function $k(\kappa, p) = \mathrm{keccak256}(\kappa \,\|\, p)$. -/
  slotAddr : K → K → K
  /-- Mapping base position $p_{\mathrm{reg}}$ for `registered`. -/
  pReg : K
  /-- Mapping base position $p_{\mathrm{par}}$ for `parents`. -/
  pPar : K
  /-- Mapping base position $p_{\mathrm{man}}$ for `manifests`. -/
  pMan : K
  /-- Fixed storage slot $k_{\mathrm{ctr}}$ for the monotonic counter `count`. -/
  ctrSlot : K

/-- Storage slot for `registered[κ]`. -/
@[expose] def PhdagLayout.regSlot {K : Type*} (L : PhdagLayout K) (κ : K) : K :=
  L.slotAddr κ L.pReg

/-- Storage slot for `parents[κ]`. -/
@[expose] def PhdagLayout.parSlot {K : Type*} (L : PhdagLayout K) (κ : K) : K :=
  L.slotAddr κ L.pPar

/-- Storage slot for `manifests[κ]`. -/
@[expose] def PhdagLayout.manSlot {K : Type*} (L : PhdagLayout K) (κ : K) : K :=
  L.slotAddr κ L.pMan

/-- Collision-freeness of the PHDAG contract's `keccak256` storage layout (`main.tex:546-563`):
each mapping address function is injective in keys, distinct mappings have disjoint images,
and no mapping slot collides with the fixed counter slot `ctrSlot`. -/
structure PhdagLayout.CollisionFree {K : Type*} (L : PhdagLayout K) : Prop where
  /-- `registered` mapping slots are injective in the identifier. -/
  reg_inj : Function.Injective L.regSlot
  /-- `parents` mapping slots are injective in the identifier. -/
  par_inj : Function.Injective L.parSlot
  /-- `manifests` mapping slots are injective in the identifier. -/
  man_inj : Function.Injective L.manSlot
  /-- `registered` and `parents` mapping ranges are disjoint. -/
  reg_ne_par : ∀ a b, L.regSlot a ≠ L.parSlot b
  /-- `registered` and `manifests` mapping ranges are disjoint. -/
  reg_ne_man : ∀ a b, L.regSlot a ≠ L.manSlot b
  /-- `parents` and `manifests` mapping ranges are disjoint. -/
  par_ne_man : ∀ a b, L.parSlot a ≠ L.manSlot b
  /-- `registered` mapping slots never collide with `ctrSlot`. -/
  reg_ne_ctr : ∀ a, L.regSlot a ≠ L.ctrSlot
  /-- `parents` mapping slots never collide with `ctrSlot`. -/
  par_ne_ctr : ∀ a, L.parSlot a ≠ L.ctrSlot
  /-- `manifests` mapping slots never collide with `ctrSlot`. -/
  man_ne_ctr : ∀ a, L.manSlot a ≠ L.ctrSlot

/-- The occupied storage footprint $\mathcal{O}(n) = S_{\mathrm{reg}} \cup S_{\mathrm{par}} \cup
S_{\mathrm{man}} \cup \{k_{\mathrm{ctr}}\}$ of a PHDAG contract with registered identifier set
`keys` (`main.tex:545-555`). -/
def PhdagLayout.footprint {K : Type*} [DecidableEq K] (L : PhdagLayout K)
    (keys : Finset K) : Finset K :=
  keys.image L.regSlot ∪ keys.image L.parSlot ∪ keys.image L.manSlot ∪ {L.ctrSlot}

/-- Membership characterization for `PhdagLayout.footprint`. -/
theorem PhdagLayout.mem_footprint_iff {K : Type*} [DecidableEq K] (L : PhdagLayout K)
    (keys : Finset K) (s : K) :
    s ∈ L.footprint keys ↔
      s ∈ keys.image L.regSlot ∨ s ∈ keys.image L.parSlot ∨
      s ∈ keys.image L.manSlot ∨ s = L.ctrSlot := by
  unfold PhdagLayout.footprint
  simp only [Finset.mem_union, Finset.mem_singleton, or_assoc]

/-- Storage footprint cardinality $|\mathcal{O}(n)| = 3n + 1$ (`main.tex:554-555`). -/
theorem phdag_footprint_card {K : Type*} [DecidableEq K] (L : PhdagLayout K)
    (hL : L.CollisionFree) (keys : Finset K) :
    (L.footprint keys).card = 3 * keys.card + 1 := by
  have h1 : Disjoint (keys.image L.regSlot) (keys.image L.parSlot) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, _, hba⟩
    exact hL.reg_ne_par a b hba.symm
  have h2 : Disjoint (keys.image L.regSlot ∪ keys.image L.parSlot) (keys.image L.manSlot) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    rcases Finset.mem_image.mp hy with ⟨b, _, rfl⟩
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_image.mp hx with ⟨a, _, hab⟩
      exact hL.reg_ne_man a b hab
    · rcases Finset.mem_image.mp hx with ⟨a, _, hab⟩
      exact hL.par_ne_man a b hab
  have h3 : Disjoint
      (keys.image L.regSlot ∪ keys.image L.parSlot ∪ keys.image L.manSlot) {L.ctrSlot} := by
    rw [Finset.disjoint_singleton_right]
    intro hmem
    rcases Finset.mem_union.mp hmem with hmem | hmem
    · rcases Finset.mem_union.mp hmem with hmem | hmem
      · rcases Finset.mem_image.mp hmem with ⟨a, _, ha⟩
        exact hL.reg_ne_ctr a ha
      · rcases Finset.mem_image.mp hmem with ⟨a, _, ha⟩
        exact hL.par_ne_ctr a ha
    · rcases Finset.mem_image.mp hmem with ⟨a, _, ha⟩
      exact hL.man_ne_ctr a ha
  unfold PhdagLayout.footprint
  rw [Finset.card_union_of_disjoint h3, Finset.card_union_of_disjoint h2,
    Finset.card_union_of_disjoint h1, Finset.card_singleton,
    Finset.card_image_of_injective _ hL.reg_inj,
    Finset.card_image_of_injective _ hL.par_inj,
    Finset.card_image_of_injective _ hL.man_inj]
  ring

/-! ### PHDAG Append Execution Trace and Lemma 1 (`lemma:bounded`) -/

/-- Input parameters for a PHDAG append call (`main.tex:368-373`, `587-592`):
identifier `arId`, parent identifier `parent` (`0` for a root node), manifest commitment
`manifest`, and nonzero registration flag `regFlag` (conventionally `1`). -/
@[ext]
structure PhdagAppendInput (K V : Type*) where
  /-- Fresh globally unique node identifier $\kappa^*$. -/
  arId : K
  /-- Parent identifier $\kappa_{\mathrm{par}}$ (`0` for a root append). -/
  parent : K
  /-- Storage word written into `parents[arId]` (`0` iff root append). -/
  parentWord : V
  /-- Nonzero manifest commitment word written into `manifests[arId]`. -/
  manifestWord : V
  /-- Nonzero registration flag word written into `registered[arId]`. -/
  regFlag : V
  /-- New counter word `count + 1` written into `ctrSlot`. -/
  nextCountWord : V

/-- Exact 5-step / 7-storage-operation EVM execution trace of a PHDAG append
(`main.tex:479-516`, `594-637`). When `inp.parent = 0` (root append), step `t = 1`
(the parent-existence `SLOAD`) is skipped by short-circuit evaluation. -/
def phdagAppendTrace {K V : Type*} [DecidableEq K] [Zero K]
    (L : PhdagLayout K) (inp : PhdagAppendInput K V) : List (EvmOp K V) :=
  [.validate] ++
  [.sload (L.regSlot inp.arId)] ++
  (if inp.parent = 0 then [] else [.sload (L.regSlot inp.parent)]) ++
  [ .sstore (L.regSlot inp.arId) inp.regFlag,
    .sstore (L.parSlot inp.arId) inp.parentWord,
    .sstore (L.manSlot inp.arId) inp.manifestWord,
    .sload L.ctrSlot,
    .sstore L.ctrSlot inp.nextCountWord,
    .emitLog ]

/-- Predicate identifying an `SLOAD` operation in an execution trace. -/
def EvmOp.isSload {K V : Type*} : EvmOp K V → Bool
  | .sload _ => true
  | _ => false

/-- Predicate identifying an `SSTORE` operation in an execution trace. -/
def EvmOp.isSstore {K V : Type*} : EvmOp K V → Bool
  | .sstore _ _ => true
  | _ => false

/-- Predicate identifying a `LOG` emission in an execution trace. -/
def EvmOp.isLog {K V : Type*} : EvmOp K V → Bool
  | .emitLog => true
  | _ => false

/-- Count of `SLOAD` operations in a trace. -/
def sloadCount {K V : Type*} (ops : List (EvmOp K V)) : ℕ :=
  ops.countP EvmOp.isSload

/-- Count of `SSTORE` operations in a trace. -/
def sstoreCount {K V : Type*} (ops : List (EvmOp K V)) : ℕ :=
  ops.countP EvmOp.isSstore

/-- Count of `LOG` emissions in a trace. -/
def logCount {K V : Type*} (ops : List (EvmOp K V)) : ℕ :=
  ops.countP EvmOp.isLog

/-- **Lemma 1 (Bounded On-Chain Operations, `lemma:bounded`, `main.tex:471-517`)**:
every PHDAG append executes at most `9` modeled operations (`9` for non-root, `8` for root):
`1` validation step, at most `3` `SLOAD`s (`2` for root, `3` for non-root), exactly `4`
`SSTORE`s, and exactly `1` `LOG` emission, completely independent of registry size and depth. -/
theorem phdag_bounded_ops {K V : Type*} [DecidableEq K] [Zero K]
    (L : PhdagLayout K) (inp : PhdagAppendInput K V) :
    (phdagAppendTrace L inp).length ≤ 9 ∧
    sloadCount (phdagAppendTrace L inp) ≤ 3 ∧
    sstoreCount (phdagAppendTrace L inp) = 4 ∧
    logCount (phdagAppendTrace L inp) = 1 := by
  unfold phdagAppendTrace sloadCount sstoreCount logCount
  split_ifs <;>
    simp [List.countP_cons, List.countP_nil, EvmOp.isSload, EvmOp.isSstore, EvmOp.isLog]

/-- Exact operation count for a non-root PHDAG append: `9` ops, `3` `SLOAD`s, `4` `SSTORE`s,
`1` `LOG` (`main.tex:508-516`). -/
theorem phdag_nonroot_op_counts {K V : Type*} [DecidableEq K] [Zero K]
    (L : PhdagLayout K) (inp : PhdagAppendInput K V) (hpar : inp.parent ≠ 0) :
    (phdagAppendTrace L inp).length = 9 ∧
    sloadCount (phdagAppendTrace L inp) = 3 ∧
    sstoreCount (phdagAppendTrace L inp) = 4 ∧
    logCount (phdagAppendTrace L inp) = 1 := by
  unfold phdagAppendTrace sloadCount sstoreCount logCount
  simp [hpar, List.countP_cons, List.countP_nil, EvmOp.isSload, EvmOp.isSstore, EvmOp.isLog]

/-- Exact operation count for a root PHDAG append: `8` ops, `2` `SLOAD`s, `4` `SSTORE`s,
`1` `LOG` (`main.tex:486-516`). -/
theorem phdag_root_op_counts {K V : Type*} [DecidableEq K] [Zero K]
    (L : PhdagLayout K) (inp : PhdagAppendInput K V) (hpar : inp.parent = 0) :
    (phdagAppendTrace L inp).length = 8 ∧
    sloadCount (phdagAppendTrace L inp) = 2 ∧
    sstoreCount (phdagAppendTrace L inp) = 4 ∧
    logCount (phdagAppendTrace L inp) = 1 := by
  unfold phdagAppendTrace sloadCount sstoreCount logCount
  simp [hpar, List.countP_cons, List.countP_nil, EvmOp.isSload, EvmOp.isSstore, EvmOp.isLog]

/-! ### Pre-Append Contract Invariant and Lemma 2 (`lemma:nodep`) -/

/-- Valid pre-append storage preconditions for a PHDAG append (`main.tex:587-637`):
the fresh identifier `arId` is distinct from `parent` and its three mapping slots currently hold
zero in `σ`, the registration flag and manifest word are nonzero, and `parentWord = 0` iff
`parent = 0`. -/
structure ValidPhdagPreState {K V : Type*} [Zero K] [Zero V]
    (L : PhdagLayout K) (σ : K → V) (inp : PhdagAppendInput K V) : Prop where
  /-- Identifier `arId` is fresh and differs from `parent`. -/
  arId_ne_parent : inp.arId ≠ inp.parent
  /-- `registered[arId]` is currently unoccupied (holds zero). -/
  reg_zero : σ (L.regSlot inp.arId) = 0
  /-- `parents[arId]` is currently unoccupied (holds zero). -/
  par_zero : σ (L.parSlot inp.arId) = 0
  /-- `manifests[arId]` is currently unoccupied (holds zero). -/
  man_zero : σ (L.manSlot inp.arId) = 0
  /-- Registration flag written to `registered[arId]` is nonzero. -/
  regFlag_ne_zero : inp.regFlag ≠ 0
  /-- Manifest commitment written to `manifests[arId]` is nonzero. -/
  manifest_ne_zero : inp.manifestWord ≠ 0
  /-- `parentWord = 0` holds if and only if this is a root append (`parent = 0`). -/
  parentWord_zero_iff : inp.parentWord = 0 ↔ inp.parent = 0
  /-- The updated counter word differs from the previous counter word (`count += 1`). -/
  nextCount_ne_old : inp.nextCountWord ≠ σ L.ctrSlot
  /-- The updated counter word is nonzero (no overflow wrap-around to `0`). -/
  nextCount_ne_zero : inp.nextCountWord ≠ 0

/-- Storage gas consumed by executing `phdagAppendTrace` starting from $\mathcal{A}_0 = \emptyset$
under the paper's nominal schedule (`main.tex:582-648`). -/
def phdagNominalStorageGas {K V : Type*} [DecidableEq K] [Zero K] [DecidableEq V] [Zero V]
    (sched : EvmGasSchedule) (L : PhdagLayout K) (σ : K → V) (inp : PhdagAppendInput K V) : ℕ :=
  (execNominalTrace sched (EvmExecState.init σ) (phdagAppendTrace L inp)).storageGas

/-- Storage gas consumed by executing `phdagAppendTrace` starting from $\mathcal{A}_0 = \emptyset$
under exact EIP-2200/2929 pricing. -/
def phdagEip2200StorageGas {K V : Type*} [DecidableEq K] [Zero K] [DecidableEq V] [Zero V]
    (sched : Eip2200Schedule) (L : PhdagLayout K) (σ : K → V) (inp : PhdagAppendInput K V) : ℕ :=
  (execEip2200Trace sched (EvmExecState.init σ) (phdagAppendTrace L inp)).storageGas

/-- Unified exact evaluation of `phdagNominalStorageGas` for any collision-free layout and valid
pre-append state, branching only on whether the append is a root (`parent = 0`) and whether the
counter slot currently holds zero (`σ ctrSlot = 0`). -/
private theorem phdag_nominal_storage_gas_eval {K V : Type*}
    [DecidableEq K] [Zero K] [DecidableEq V] [Zero V]
    (sched : EvmGasSchedule) (L : PhdagLayout K) (hL : L.CollisionFree)
    (σ : K → V) (inp : PhdagAppendInput K V) (hpre : ValidPhdagPreState L σ inp) :
    phdagNominalStorageGas sched L σ inp =
      (if inp.parent = 0 then 2 * sched.coldSload + 2 * sched.coldSstore + sched.zeroSstore
        else 3 * sched.coldSload + 3 * sched.coldSstore) +
      (if σ L.ctrSlot = 0 then sched.coldSstore else sched.warmSstore) := by
  have h1 : L.regSlot inp.parent ≠ L.regSlot inp.arId :=
    fun h => hpre.arId_ne_parent (hL.reg_inj h).symm
  have h2 : L.parSlot inp.arId ≠ L.regSlot inp.arId := (hL.reg_ne_par _ _).symm
  have h4 : L.manSlot inp.arId ≠ L.regSlot inp.arId := (hL.reg_ne_man _ _).symm
  have h6 : L.manSlot inp.arId ≠ L.parSlot inp.arId := (hL.par_ne_man _ _).symm
  have h7 : L.ctrSlot ≠ L.regSlot inp.arId := (hL.reg_ne_ctr _).symm
  have h8 : L.ctrSlot ≠ L.regSlot inp.parent := (hL.reg_ne_ctr _).symm
  have h9 : L.ctrSlot ≠ L.parSlot inp.arId := (hL.par_ne_ctr _).symm
  have h10 : L.ctrSlot ≠ L.manSlot inp.arId := (hL.man_ne_ctr _).symm
  unfold phdagNominalStorageGas execNominalTrace phdagAppendTrace EvmExecState.init
  by_cases hpar : inp.parent = 0
  · have hpw : inp.parentWord = 0 := hpre.parentWord_zero_iff.mpr hpar
    by_cases hctr : σ L.ctrSlot = 0
    · simp only [hpar, ↓reduceIte, List.cons_append, List.nil_append, List.foldl_cons,
        List.foldl_nil, execNominalOp, EvmGasSchedule.sloadCost, EvmGasSchedule.sstoreCost,
        Finset.notMem_empty, decide_false, Bool.false_eq_true, Finset.mem_insert, h2, h4, h6,
        h7, h9, h10, or_self, Function.update_apply, hpre.reg_zero, hpre.par_zero,
        hpre.man_zero, hpre.regFlag_ne_zero, hpw, hpre.manifest_ne_zero, hctr,
        hpre.nextCount_ne_zero, and_false, and_self]
      ring
    · simp only [hpar, ↓reduceIte, List.cons_append, List.nil_append, List.foldl_cons,
        List.foldl_nil, execNominalOp, EvmGasSchedule.sloadCost, EvmGasSchedule.sstoreCost,
        Finset.notMem_empty, decide_false, Bool.false_eq_true, Finset.mem_insert, h2, h4, h6,
        h7, h9, h10, or_self, or_false, decide_true, Function.update_apply, hpre.reg_zero,
        hpre.par_zero, hpre.man_zero, hpre.regFlag_ne_zero, hpw, hpre.manifest_ne_zero, hctr,
        and_false, false_and, and_self]
      ring
  · have hpw : inp.parentWord ≠ 0 := fun h0 => hpar (hpre.parentWord_zero_iff.mp h0)
    by_cases hctr : σ L.ctrSlot = 0
    · simp only [hpar, ↓reduceIte, List.cons_append, List.nil_append, List.foldl_cons,
        List.foldl_nil, execNominalOp, EvmGasSchedule.sloadCost, EvmGasSchedule.sstoreCost,
        Finset.notMem_empty, decide_false, Bool.false_eq_true, Finset.mem_insert, h1, h2, h4,
        h6, h7, h8, h9, h10, or_self, Function.update_apply, hpre.reg_zero, hpre.par_zero,
        hpre.man_zero, hpre.regFlag_ne_zero, hpw, hpre.manifest_ne_zero, hctr,
        hpre.nextCount_ne_zero, and_false]
      ring
    · simp only [hpar, ↓reduceIte, List.cons_append, List.nil_append, List.foldl_cons,
        List.foldl_nil, execNominalOp, EvmGasSchedule.sloadCost, EvmGasSchedule.sstoreCost,
        Finset.notMem_empty, decide_false, Bool.false_eq_true, Finset.mem_insert, h1, h2, h4,
        h6, h7, h8, h9, h10, or_self, or_false, decide_true, Function.update_apply, hpre.reg_zero,
        hpre.par_zero, hpre.man_zero, hpre.regFlag_ne_zero, hpw, hpre.manifest_ne_zero, hctr,
        and_false, false_and]
      ring

/-- Unified exact evaluation of `phdagEip2200StorageGas` for any collision-free layout and valid
pre-append state. -/
private theorem phdag_eip2200_storage_gas_eval {K V : Type*}
    [DecidableEq K] [Zero K] [DecidableEq V] [Zero V]
    (sched : Eip2200Schedule) (L : PhdagLayout K) (hL : L.CollisionFree)
    (σ : K → V) (inp : PhdagAppendInput K V) (hpre : ValidPhdagPreState L σ inp) :
    phdagEip2200StorageGas sched L σ inp =
      (if inp.parent = 0 then 4 * sched.coldSload + sched.warmSload + 2 * sched.sstoreSet
        else 5 * sched.coldSload + 3 * sched.sstoreSet) +
      (if σ L.ctrSlot = 0 then sched.sstoreSet else sched.sstoreReset) := by
  have h1 : L.regSlot inp.parent ≠ L.regSlot inp.arId :=
    fun h => hpre.arId_ne_parent (hL.reg_inj h).symm
  have h2 : L.parSlot inp.arId ≠ L.regSlot inp.arId := (hL.reg_ne_par _ _).symm
  have h3 : L.parSlot inp.arId ≠ L.regSlot inp.parent := (hL.reg_ne_par _ _).symm
  have h4 : L.manSlot inp.arId ≠ L.regSlot inp.arId := (hL.reg_ne_man _ _).symm
  have h5 : L.manSlot inp.arId ≠ L.regSlot inp.parent := (hL.reg_ne_man _ _).symm
  have h6 : L.manSlot inp.arId ≠ L.parSlot inp.arId := (hL.par_ne_man _ _).symm
  have h7 : L.ctrSlot ≠ L.regSlot inp.arId := (hL.reg_ne_ctr _).symm
  have h8 : L.ctrSlot ≠ L.regSlot inp.parent := (hL.reg_ne_ctr _).symm
  have h9 : L.ctrSlot ≠ L.parSlot inp.arId := (hL.par_ne_ctr _).symm
  have h10 : L.ctrSlot ≠ L.manSlot inp.arId := (hL.man_ne_ctr _).symm
  have hrf : (0 : V) ≠ inp.regFlag := hpre.regFlag_ne_zero.symm
  have hmw : (0 : V) ≠ inp.manifestWord := hpre.manifest_ne_zero.symm
  have hnc : σ L.ctrSlot ≠ inp.nextCountWord := hpre.nextCount_ne_old.symm
  unfold phdagEip2200StorageGas execEip2200Trace phdagAppendTrace EvmExecState.init
  by_cases hpar : inp.parent = 0
  · have hpw : inp.parentWord = 0 := hpre.parentWord_zero_iff.mpr hpar
    by_cases hctr : σ L.ctrSlot = 0
    · have hnc0 : (0 : V) ≠ inp.nextCountWord := hpre.nextCount_ne_zero.symm
      simp only [hpar, ↓reduceIte, List.cons_append, List.nil_append, List.foldl_cons,
        List.foldl_nil, execEip2200Op, Eip2200Schedule.sloadCost, Eip2200Schedule.sstoreCost,
        Finset.notMem_empty, decide_false, Bool.false_eq_true, Finset.mem_insert, h2, h4, h6,
        h7, h9, h10, or_self, or_false, decide_true, Function.update_apply, hpre.reg_zero,
        hpre.par_zero, hpre.man_zero, hrf, hpw, hmw, hnc0, hctr]
      ring
    · simp only [hpar, ↓reduceIte, List.cons_append, List.nil_append, List.foldl_cons,
        List.foldl_nil, execEip2200Op, Eip2200Schedule.sloadCost, Eip2200Schedule.sstoreCost,
        Finset.notMem_empty, decide_false, Bool.false_eq_true, Finset.mem_insert, h2, h4, h6,
        h7, h9, h10, or_self, or_false, decide_true, Function.update_apply, hpre.reg_zero,
        hpre.par_zero, hpre.man_zero, hrf, hpw, hmw, hnc, hctr]
      ring
  · have hpw' : (0 : V) ≠ inp.parentWord :=
      fun h0 => hpar (hpre.parentWord_zero_iff.mp h0.symm)
    by_cases hctr : σ L.ctrSlot = 0
    · have hnc0 : (0 : V) ≠ inp.nextCountWord := hpre.nextCount_ne_zero.symm
      simp only [hpar, ↓reduceIte, List.cons_append, List.nil_append, List.foldl_cons,
        List.foldl_nil, execEip2200Op, Eip2200Schedule.sloadCost, Eip2200Schedule.sstoreCost,
        Finset.notMem_empty, decide_false, Bool.false_eq_true, Finset.mem_insert, h1, h2, h3,
        h4, h5, h6, h7, h8, h9, h10, or_self, or_false, or_true, decide_true,
        Function.update_apply, hpre.reg_zero, hpre.par_zero, hpre.man_zero, hrf, hpw', hmw,
        hnc0, hctr]
      ring
    · simp only [hpar, ↓reduceIte, List.cons_append, List.nil_append, List.foldl_cons,
        List.foldl_nil, execEip2200Op, Eip2200Schedule.sloadCost, Eip2200Schedule.sstoreCost,
        Finset.notMem_empty, decide_false, Bool.false_eq_true, Finset.mem_insert, h1, h2, h3,
        h4, h5, h6, h7, h8, h9, h10, or_self, or_false, or_true, decide_true,
        Function.update_apply, hpre.reg_zero, hpre.par_zero, hpre.man_zero, hrf, hpw', hmw,
        hnc, hctr]
      ring

/-- **Lemma 2 (Non-root execution trace, `lemma:nodep`, `main.tex:586-643`)**:
for any collision-free layout and any valid pre-append storage state whose counter slot is already
occupied ($\sigma(k_{\mathrm{ctr}}) \neq 0$, steady-state $n \ge 1$), the storage gas of a non-root
PHDAG append is exactly $3\gamma_{\mathrm{R}} + 3\gamma + \beta$, independent of the registry size
$n$ and all other entries of $\sigma$. -/
theorem phdag_nominal_storage_gas_nonroot {K V : Type*}
    [DecidableEq K] [Zero K] [DecidableEq V] [Zero V]
    (sched : EvmGasSchedule) (L : PhdagLayout K) (hL : L.CollisionFree)
    (σ : K → V) (inp : PhdagAppendInput K V)
    (hpre : ValidPhdagPreState L σ inp) (hpar : inp.parent ≠ 0) (hctr : σ L.ctrSlot ≠ 0) :
    phdagNominalStorageGas sched L σ inp =
      3 * sched.coldSload + 3 * sched.coldSstore + sched.warmSstore := by
  rw [phdag_nominal_storage_gas_eval sched L hL σ inp hpre]
  simp only [hpar, hctr, ↓reduceIte]

/-- **Lemma 2 (Root execution trace, `lemma:nodep`, `main.tex:603-648`)**:
for any collision-free layout and any valid pre-append storage state whose counter slot is already
occupied ($\sigma(k_{\mathrm{ctr}}) \neq 0$), a root append (`parent = 0`) skips the parent
`SLOAD` and performs a zero-to-zero no-op on `parents[arId]`, costing exactly
$2\gamma_{\mathrm{R}} + 2\gamma + \gamma_0 + \beta$, independent of $n$ and $\sigma$. -/
theorem phdag_nominal_storage_gas_root {K V : Type*}
    [DecidableEq K] [Zero K] [DecidableEq V] [Zero V]
    (sched : EvmGasSchedule) (L : PhdagLayout K) (hL : L.CollisionFree)
    (σ : K → V) (inp : PhdagAppendInput K V)
    (hpre : ValidPhdagPreState L σ inp) (hpar : inp.parent = 0) (hctr : σ L.ctrSlot ≠ 0) :
    phdagNominalStorageGas sched L σ inp =
      2 * sched.coldSload + 2 * sched.coldSstore + sched.zeroSstore + sched.warmSstore := by
  rw [phdag_nominal_storage_gas_eval sched L hL σ inp hpre]
  simp only [hpar, hctr, ↓reduceIte]

/-- First-append cold-initialization case (`σ L.ctrSlot = 0`, i.e. $n = 0$ on a freshly deployed
contract) under `EvmGasSchedule`: the counter write transitions `0 → nonzero`, incurring
`coldSstore` in place of `warmSstore`. -/
theorem phdag_nominal_storage_gas_first_append_nonroot {K V : Type*}
    [DecidableEq K] [Zero K] [DecidableEq V] [Zero V]
    (sched : EvmGasSchedule) (L : PhdagLayout K) (hL : L.CollisionFree)
    (σ : K → V) (inp : PhdagAppendInput K V)
    (hpre : ValidPhdagPreState L σ inp) (hpar : inp.parent ≠ 0) (hctr : σ L.ctrSlot = 0) :
    phdagNominalStorageGas sched L σ inp =
      3 * sched.coldSload + 4 * sched.coldSstore := by
  rw [phdag_nominal_storage_gas_eval sched L hL σ inp hpre]
  simp only [hpar, hctr, ↓reduceIte]
  ring

/-- First-append cold-initialization case for a root append (`σ L.ctrSlot = 0`, `parent = 0`) under
`EvmGasSchedule`. -/
theorem phdag_nominal_storage_gas_first_append_root {K V : Type*}
    [DecidableEq K] [Zero K] [DecidableEq V] [Zero V]
    (sched : EvmGasSchedule) (L : PhdagLayout K) (hL : L.CollisionFree)
    (σ : K → V) (inp : PhdagAppendInput K V)
    (hpre : ValidPhdagPreState L σ inp) (hpar : inp.parent = 0) (hctr : σ L.ctrSlot = 0) :
    phdagNominalStorageGas sched L σ inp =
      2 * sched.coldSload + 3 * sched.coldSstore + sched.zeroSstore := by
  rw [phdag_nominal_storage_gas_eval sched L hL σ inp hpre]
  simp only [hpar, hctr, ↓reduceIte]
  ring

/-- Exact EIP-2200/2929 storage gas for a steady-state non-root append ($\sigma(k_{\mathrm{ctr}})
\neq 0$): `5 * coldSload + 3 * sstoreSet + sstoreReset` (3 cold SLOADs + 2 cold `0→nonzero` sets +
1 pre-warmed `0→nonzero` set + 1 warm `nonzero→nonzero` counter reset). -/
theorem phdag_eip2200_storage_gas_nonroot {K V : Type*}
    [DecidableEq K] [Zero K] [DecidableEq V] [Zero V]
    (sched : Eip2200Schedule) (L : PhdagLayout K) (hL : L.CollisionFree)
    (σ : K → V) (inp : PhdagAppendInput K V)
    (hpre : ValidPhdagPreState L σ inp) (hpar : inp.parent ≠ 0) (hctr : σ L.ctrSlot ≠ 0) :
    phdagEip2200StorageGas sched L σ inp =
      5 * sched.coldSload + 3 * sched.sstoreSet + sched.sstoreReset := by
  rw [phdag_eip2200_storage_gas_eval sched L hL σ inp hpre]
  simp only [hpar, hctr, ↓reduceIte]

/-- Exact EIP-2200/2929 storage gas for a steady-state root append ($\sigma(k_{\mathrm{ctr}})
\neq 0$, `parent = 0`): `4 * coldSload + warmSload + 2 * sstoreSet + sstoreReset` (`51,400` gas
under `standardEip2200Schedule`). -/
theorem phdag_eip2200_storage_gas_root {K V : Type*}
    [DecidableEq K] [Zero K] [DecidableEq V] [Zero V]
    (sched : Eip2200Schedule) (L : PhdagLayout K) (hL : L.CollisionFree)
    (σ : K → V) (inp : PhdagAppendInput K V)
    (hpre : ValidPhdagPreState L σ inp) (hpar : inp.parent = 0) (hctr : σ L.ctrSlot ≠ 0) :
    phdagEip2200StorageGas sched L σ inp =
      4 * sched.coldSload + sched.warmSload + 2 * sched.sstoreSet + sched.sstoreReset := by
  rw [phdag_eip2200_storage_gas_eval sched L hL σ inp hpre]
  simp only [hpar, hctr, ↓reduceIte]

/-- Exact EIP-2200/2929 storage gas for the first (root) append against a freshly deployed contract
($\sigma(k_{\mathrm{ctr}}) = 0$, $n = 0$): `4 * coldSload + warmSload + 3 * sstoreSet`, exceeding
steady state by the exact one-time counter-initialization delta `sstoreSet - sstoreReset`
(`17,100` gas under `standardEip2200Schedule`, matching Section 6, `main.tex:1310-1314`). -/
theorem phdag_eip2200_storage_gas_first_root {K V : Type*}
    [DecidableEq K] [Zero K] [DecidableEq V] [Zero V]
    (sched : Eip2200Schedule) (L : PhdagLayout K) (hL : L.CollisionFree)
    (σ : K → V) (inp : PhdagAppendInput K V)
    (hpre : ValidPhdagPreState L σ inp) (hpar : inp.parent = 0) (hctr : σ L.ctrSlot = 0) :
    phdagEip2200StorageGas sched L σ inp =
      4 * sched.coldSload + sched.warmSload + 3 * sched.sstoreSet := by
  rw [phdag_eip2200_storage_gas_eval sched L hL σ inp hpre]
  simp only [hpar, hctr, ↓reduceIte]
  ring

/-- **Lemma 2 (Registry-Size Invariance, `lemma:nodep`, `main.tex:525-666`)**:
for any two valid steady-state pre-append storage states $\sigma_1, \sigma_2$ (of arbitrary
pre-append registry cardinalities $n_1, n_2$) with matching append kind (both non-root or both
root), the PHDAG storage gas is identical. -/
theorem phdag_storage_gas_invariant {K V : Type*}
    [DecidableEq K] [Zero K] [DecidableEq V] [Zero V]
    (sched : EvmGasSchedule) (L : PhdagLayout K) (hL : L.CollisionFree)
    (σ₁ σ₂ : K → V) (inp₁ inp₂ : PhdagAppendInput K V)
    (hpre₁ : ValidPhdagPreState L σ₁ inp₁) (hpre₂ : ValidPhdagPreState L σ₂ inp₂)
    (hctr₁ : σ₁ L.ctrSlot ≠ 0) (hctr₂ : σ₂ L.ctrSlot ≠ 0)
    (hkind : inp₁.parent = 0 ↔ inp₂.parent = 0) :
    phdagNominalStorageGas sched L σ₁ inp₁ = phdagNominalStorageGas sched L σ₂ inp₂ := by
  by_cases h1 : inp₁.parent = 0
  · have h2 : inp₂.parent = 0 := hkind.mp h1
    rw [phdag_nominal_storage_gas_root sched L hL σ₁ inp₁ hpre₁ h1 hctr₁,
      phdag_nominal_storage_gas_root sched L hL σ₂ inp₂ hpre₂ h2 hctr₂]
  · have h2 : inp₂.parent ≠ 0 := fun h => h1 (hkind.mpr h)
    rw [phdag_nominal_storage_gas_nonroot sched L hL σ₁ inp₁ hpre₁ h1 hctr₁,
      phdag_nominal_storage_gas_nonroot sched L hL σ₂ inp₂ hpre₂ h2 hctr₂]

/-- Steady-state PHDAG storage gas as a function of pre-append registry cardinality $n$:
$G(n) = 3\gamma_{\mathrm{R}} + 3\gamma + \beta$ for non-root and
$G_{\mathrm{root}}(n) = 2\gamma_{\mathrm{R}} + 2\gamma + \gamma_0 + \beta$ for root
(`main.tex:642-648`). -/
def phdagSteadyStorageGas (sched : EvmGasSchedule) (isRoot : Bool) (_n : ℕ) : ℕ :=
  if isRoot then
    2 * sched.coldSload + 2 * sched.coldSstore + sched.zeroSstore + sched.warmSstore
  else
    3 * sched.coldSload + 3 * sched.coldSstore + sched.warmSstore

/-- **Lemma 2 (Zero derivative, `lemma:nodep`, `main.tex:531`, `658`)**:
extending the steady-state PHDAG storage gas function $G(n)$ to $\mathbb{R}$, its derivative with
respect to registry size vanishes identically: $\frac{\partial G}{\partial n} = 0$. -/
theorem phdag_storage_gas_deriv_zero (sched : EvmGasSchedule) (isRoot : Bool) (x : ℝ) :
    deriv (fun _ : ℝ => (phdagSteadyStorageGas sched isRoot 0 : ℝ)) x = 0 :=
  deriv_const x _

/-- Discrete registry-size invariance of `phdagSteadyStorageGas`: $G(n_1) = G(n_2)$ for all
$n_1, n_2 \in \mathbb{N}$ (`main.tex:656-665`). -/
theorem phdag_steady_storage_gas_eq (sched : EvmGasSchedule) (isRoot : Bool) (n₁ n₂ : ℕ) :
    phdagSteadyStorageGas sched isRoot n₁ = phdagSteadyStorageGas sched isRoot n₂ := by rfl

/-! ### Theorem 1 ($O(1)$ Gas Complexity of PHDAG Append, `thm:phdag`, `eq:phdag`) -/

/-- Total per-append gas cost of PHDAG under `EvmGasSchedule`: fixed per-transaction overhead
$\alpha_{\mathrm{PHDAG}}$ plus the storage gas computed by executing `phdagAppendTrace`
(`main.tex:688-714`). -/
def phdagTotalGas {K V : Type*} [DecidableEq K] [Zero K] [DecidableEq V] [Zero V]
    (sched : EvmGasSchedule) (L : PhdagLayout K) (σ : K → V) (inp : PhdagAppendInput K V) : ℕ :=
  sched.txFixedOverhead + phdagNominalStorageGas sched L σ inp

/-- Universal upper constant bound for PHDAG total gas covering all append cases (root, non-root,
steady state, and first-append counter initialization). -/
def phdagUniversalBound (sched : EvmGasSchedule) : ℕ :=
  sched.txFixedOverhead + 3 * sched.coldSload + 4 * sched.coldSstore +
    sched.warmSstore + sched.zeroSstore

/-- **Equation (1) (`eq:phdag`, `main.tex:688-691`)**:
exact structural gas formula for a steady-state non-root PHDAG append:
$g_{\mathrm{PHDAG}} = \alpha_{\mathrm{PHDAG}} + 3\gamma + 3\gamma_{\mathrm{R}} + \beta$. -/
theorem phdag_total_gas_eq_nonroot {K V : Type*}
    [DecidableEq K] [Zero K] [DecidableEq V] [Zero V]
    (sched : EvmGasSchedule) (L : PhdagLayout K) (hL : L.CollisionFree)
    (σ : K → V) (inp : PhdagAppendInput K V)
    (hpre : ValidPhdagPreState L σ inp) (hpar : inp.parent ≠ 0) (hctr : σ L.ctrSlot ≠ 0) :
    phdagTotalGas sched L σ inp =
      sched.txFixedOverhead + 3 * sched.coldSstore + 3 * sched.coldSload + sched.warmSstore := by
  unfold phdagTotalGas
  rw [phdag_nominal_storage_gas_nonroot sched L hL σ inp hpre hpar hctr]
  ring

/-- Exact structural gas formula for a steady-state root PHDAG append (`main.tex:698-704`):
$g_{\mathrm{PHDAG,root}} = \alpha_{\mathrm{PHDAG}} + 2\gamma + \gamma_0 + 2\gamma_{\mathrm{R}} +
\beta$. -/
theorem phdag_total_gas_eq_root {K V : Type*}
    [DecidableEq K] [Zero K] [DecidableEq V] [Zero V]
    (sched : EvmGasSchedule) (L : PhdagLayout K) (hL : L.CollisionFree)
    (σ : K → V) (inp : PhdagAppendInput K V)
    (hpre : ValidPhdagPreState L σ inp) (hpar : inp.parent = 0) (hctr : σ L.ctrSlot ≠ 0) :
    phdagTotalGas sched L σ inp =
      sched.txFixedOverhead + 2 * sched.coldSstore + sched.zeroSstore +
        2 * sched.coldSload + sched.warmSstore := by
  unfold phdagTotalGas
  rw [phdag_nominal_storage_gas_root sched L hL σ inp hpre hpar hctr]
  ring

/-- Tight steady-state upper bound: when `zeroSstore ≤ coldSstore` and the counter slot is
occupied ($\sigma(k_{\mathrm{ctr}}) \neq 0$), every PHDAG append (root or non-root) costs at most
the non-root nominal total $\alpha_{\mathrm{PHDAG}} + 3\gamma + 3\gamma_{\mathrm{R}} + \beta$. -/
theorem phdag_total_gas_le_nonroot_steady {K V : Type*}
    [DecidableEq K] [Zero K] [DecidableEq V] [Zero V]
    (sched : EvmGasSchedule) (hzero : sched.zeroSstore ≤ sched.coldSstore)
    (L : PhdagLayout K) (hL : L.CollisionFree)
    (σ : K → V) (inp : PhdagAppendInput K V)
    (hpre : ValidPhdagPreState L σ inp) (hctr : σ L.ctrSlot ≠ 0) :
    phdagTotalGas sched L σ inp ≤
      sched.txFixedOverhead + 3 * sched.coldSstore + 3 * sched.coldSload + sched.warmSstore := by
  by_cases hpar : inp.parent = 0
  · rw [phdag_total_gas_eq_root sched L hL σ inp hpre hpar hctr]
    omega
  · rw [phdag_total_gas_eq_nonroot sched L hL σ inp hpre hpar hctr]

/-- Unconditional upper bound on `phdagTotalGas` across all append kinds and all pre-append
states (including $n = 0$ and arbitrary `zeroSstore`/`warmSstore`). -/
theorem phdag_total_gas_le_universal {K V : Type*}
    [DecidableEq K] [Zero K] [DecidableEq V] [Zero V]
    (sched : EvmGasSchedule) (L : PhdagLayout K) (hL : L.CollisionFree)
    (σ : K → V) (inp : PhdagAppendInput K V) (hpre : ValidPhdagPreState L σ inp) :
    phdagTotalGas sched L σ inp ≤ phdagUniversalBound sched := by
  unfold phdagTotalGas phdagUniversalBound
  by_cases hpar : inp.parent = 0
  · by_cases hctr : σ L.ctrSlot = 0
    · rw [phdag_nominal_storage_gas_first_append_root sched L hL σ inp hpre hpar hctr]
      omega
    · rw [phdag_nominal_storage_gas_root sched L hL σ inp hpre hpar hctr]
      omega
  · by_cases hctr : σ L.ctrSlot = 0
    · rw [phdag_nominal_storage_gas_first_append_nonroot sched L hL σ inp hpre hpar hctr]
      omega
    · rw [phdag_nominal_storage_gas_nonroot sched L hL σ inp hpre hpar hctr]
      omega

/-- **Theorem 1 ($O(1)$ Gas Complexity of PHDAG Append — explicit constant bound, `thm:phdag`,
`main.tex:668-685`)**: there exists a strictly positive constant $C > 0$ (independent of registry
size $n$, graph depth $d$, and storage state $\sigma$) such that every valid PHDAG append costs at
most $C$ gas. -/
theorem phdag_gas_le_const {K V : Type*}
    [DecidableEq K] [Zero K] [DecidableEq V] [Zero V]
    (sched : EvmGasSchedule) (L : PhdagLayout K) (hL : L.CollisionFree) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (σ : K → V) (inp : PhdagAppendInput K V),
        ValidPhdagPreState L σ inp → (phdagTotalGas sched L σ inp : ℝ) ≤ C := by
  refine ⟨(phdagUniversalBound sched : ℝ) + 1, by positivity, ?_⟩
  intro σ inp hpre
  have hle : phdagTotalGas sched L σ inp ≤ phdagUniversalBound sched :=
    phdag_total_gas_le_universal sched L hL σ inp hpre
  have hleR : (phdagTotalGas sched L σ inp : ℝ) ≤ (phdagUniversalBound sched : ℝ) := by
    exact_mod_cast hle
  linarith

/-- Bundled valid PHDAG append query (carrying pre-append storage, input, registry size $n$, and
node depth $d$) used to state multivariate `Cslib.CostIsBigO` complexity in `(n, d)`. -/
structure ValidPhdagQuery {K V : Type*} [Zero K] [Zero V] (L : PhdagLayout K) where
  /-- Pre-append contract storage $\sigma$. -/
  storage : K → V
  /-- Append input parameters. -/
  input : PhdagAppendInput K V
  /-- Pre-append registry size $n$. -/
  registrySize : ℕ
  /-- Graph-theoretic depth $d$ of the appended node. -/
  nodeDepth : ℕ
  /-- Validity of the pre-append storage state. -/
  valid : ValidPhdagPreState L storage input

/-- **Theorem 1 ($O(1)$ Gas Complexity of PHDAG Append — `Cslib.CostIsBigO`, `thm:phdag`,
`main.tex:668-685`)**: the gas cost of PHDAG append is `O(1)` jointly in `(registrySize, nodeDepth)`
along `Filter.atTop`. -/
theorem phdag_gas_costIsBigO_one {K V : Type*}
    [DecidableEq K] [Zero K] [DecidableEq V] [Zero V]
    (sched : EvmGasSchedule) (L : PhdagLayout K) (hL : L.CollisionFree) :
    Cslib.CostIsBigO (Filter.atTop : Filter (ℕ × ℕ)) (fun _ => (1 : ℝ))
      (fun q : ValidPhdagQuery (V := V) L => (q.registrySize, q.nodeDepth))
      (fun q : ValidPhdagQuery (V := V) L => phdagTotalGas sched L q.storage q.input) := by
  refine Cslib.CostIsBigO.of_le_nat (F := fun _ => phdagUniversalBound sched)
    monotone_const ?_ ?_
  · exact Asymptotics.isBigO_const_const (phdagUniversalBound sched : ℝ) one_ne_zero Filter.atTop
  · intro q
    exact phdag_total_gas_le_universal sched L hL q.storage q.input q.valid

/-- **Theorem 1 (`Asymptotics.IsBigO` in `(n, d)`, `thm:phdag`, `main.tex:668-685`)**:
for any family of valid PHDAG queries indexed by `(n, d) : ℕ × ℕ`, the append gas cost is
$O(1)$ along `Filter.atTop`. -/
theorem phdag_gas_isBigO_one {K V : Type*}
    [DecidableEq K] [Zero K] [DecidableEq V] [Zero V]
    (sched : EvmGasSchedule) (L : PhdagLayout K) (hL : L.CollisionFree)
    (family : ℕ × ℕ → ValidPhdagQuery (V := V) L) :
    (fun p : ℕ × ℕ => (phdagTotalGas sched L (family p).storage (family p).input : ℝ))
      =O[Filter.atTop] (fun _ : ℕ × ℕ => (1 : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨(phdagUniversalBound sched : ℝ), Filter.Eventually.of_forall fun p => ?_⟩
  have hle : phdagTotalGas sched L (family p).storage (family p).input ≤
      phdagUniversalBound sched :=
    phdag_total_gas_le_universal sched L hL (family p).storage (family p).input (family p).valid
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg zero_le_one, mul_one]
  exact_mod_cast hle

/-! ### Unconditional Non-Degenerate Witness -/

/-- Concrete collision-free layout on `ℕ` (all keys `κ : ℕ`, modeling an arbitrary-size registry
with `regSlot κ = 3 * κ + 1`, `parSlot κ = 3 * κ + 2`, `manSlot κ = 3 * κ + 3`, `ctrSlot = 0`). -/
@[expose] def concreteLayoutNat : PhdagLayout ℕ where
  slotAddr k p := 3 * k + p
  pReg := 1
  pPar := 2
  pMan := 3
  ctrSlot := 0

/-- `concreteLayoutNat` is unconditionally `CollisionFree`. -/
theorem concreteLayoutNat_collisionFree : concreteLayoutNat.CollisionFree where
  reg_inj := fun a b h => by
    simp only [PhdagLayout.regSlot, concreteLayoutNat] at h; omega
  par_inj := fun a b h => by
    simp only [PhdagLayout.parSlot, concreteLayoutNat] at h; omega
  man_inj := fun a b h => by
    simp only [PhdagLayout.manSlot, concreteLayoutNat] at h; omega
  reg_ne_par := fun a b h => by
    simp only [PhdagLayout.regSlot, PhdagLayout.parSlot, concreteLayoutNat] at h; omega
  reg_ne_man := fun a b h => by
    simp only [PhdagLayout.regSlot, PhdagLayout.manSlot, concreteLayoutNat] at h; omega
  par_ne_man := fun a b h => by
    simp only [PhdagLayout.parSlot, PhdagLayout.manSlot, concreteLayoutNat] at h; omega
  reg_ne_ctr := fun a h => by
    simp only [PhdagLayout.regSlot, concreteLayoutNat] at h; omega
  par_ne_ctr := fun a h => by
    simp only [PhdagLayout.parSlot, concreteLayoutNat] at h; omega
  man_ne_ctr := fun a h => by
    simp only [PhdagLayout.manSlot, concreteLayoutNat] at h; omega

/-- Unconditional non-degenerate joint-hypothesis witness for Lemma 1, Lemma 2, and Theorem 1:
a populated 3-node registry (`n = 3`, occupied footprint cardinality `10 = 3 * 3 + 1`), executing a
non-root append (`arId = 4`, `parent = 2`, `manifest = 999`, `count: 3 → 4`), evaluating to exact
nominal total gas `102,400` and exact EIP-2200/2929 steady-state root vs first-append delta
`17,100` gas (`main.tex:1310-1314`). -/
theorem phdag_nonvacuity_witness :
    ∃ (σ σ₀ : ℕ → ℕ) (inpNonRoot inpRoot : PhdagAppendInput ℕ ℕ) (keys : Finset ℕ),
      keys.card = 3 ∧
      (concreteLayoutNat.footprint keys).card = 10 ∧
      ValidPhdagPreState concreteLayoutNat σ inpNonRoot ∧
      inpNonRoot.parent ≠ 0 ∧
      σ concreteLayoutNat.ctrSlot ≠ 0 ∧
      phdagTotalGas standardNominalSchedule concreteLayoutNat σ inpNonRoot = 102400 ∧
      ValidPhdagPreState concreteLayoutNat σ₀ inpRoot ∧
      ValidPhdagPreState concreteLayoutNat σ inpRoot ∧
      inpRoot.parent = 0 ∧
      σ₀ concreteLayoutNat.ctrSlot = 0 ∧
      phdagEip2200StorageGas standardEip2200Schedule concreteLayoutNat σ₀ inpRoot -
        phdagEip2200StorageGas standardEip2200Schedule concreteLayoutNat σ inpRoot = 17100 := by
  let σ : ℕ → ℕ := fun slot => if slot = 0 then 3 else if slot < 10 then 1 else 0
  let σ₀ : ℕ → ℕ := fun _ => 0
  let inpNonRoot : PhdagAppendInput ℕ ℕ :=
    { arId := 4, parent := 2, parentWord := 2, manifestWord := 999,
      regFlag := 1, nextCountWord := 4 }
  let inpRoot : PhdagAppendInput ℕ ℕ :=
    { arId := 5, parent := 0, parentWord := 0, manifestWord := 777,
      regFlag := 1, nextCountWord := 1 }
  let keys : Finset ℕ := {1, 2, 3}
  have hpreNR : ValidPhdagPreState concreteLayoutNat σ inpNonRoot := by
    refine ⟨by decide, ?_, ?_, ?_, by decide, by decide, by decide, ?_, by decide⟩
    · change σ (3 * 4 + 1) = 0; simp [σ]
    · change σ (3 * 4 + 2) = 0; simp [σ]
    · change σ (3 * 4 + 3) = 0; simp [σ]
    · change 4 ≠ σ 0; simp [σ]
  have hpreR0 : ValidPhdagPreState concreteLayoutNat σ₀ inpRoot := by
    refine ⟨by decide, rfl, rfl, rfl, by decide, by decide, by decide, by decide, by decide⟩
  have hpreR : ValidPhdagPreState concreteLayoutNat σ inpRoot := by
    refine ⟨by decide, ?_, ?_, ?_, by decide, by decide, by decide, ?_, by decide⟩
    · change σ (3 * 5 + 1) = 0; simp [σ]
    · change σ (3 * 5 + 2) = 0; simp [σ]
    · change σ (3 * 5 + 3) = 0; simp [σ]
    · change 1 ≠ σ 0; simp [σ]
  have hctr : σ concreteLayoutNat.ctrSlot ≠ 0 := by simp [σ, concreteLayoutNat]
  refine ⟨σ, σ₀, inpNonRoot, inpRoot, keys, by decide, ?_, hpreNR, by decide, hctr, ?_,
    hpreR0, hpreR, rfl, rfl, ?_⟩
  · rw [phdag_footprint_card concreteLayoutNat concreteLayoutNat_collisionFree keys]
    decide
  · rw [phdag_total_gas_eq_nonroot standardNominalSchedule concreteLayoutNat
      concreteLayoutNat_collisionFree σ inpNonRoot hpreNR (by decide) hctr]
    decide
  · rw [phdag_eip2200_storage_gas_first_root standardEip2200Schedule concreteLayoutNat
      concreteLayoutNat_collisionFree σ₀ inpRoot hpreR0 rfl rfl,
      phdag_eip2200_storage_gas_root standardEip2200Schedule concreteLayoutNat
      concreteLayoutNat_collisionFree σ inpRoot hpreR rfl hctr]
    decide

end Papers.arxiv_2606_09593
