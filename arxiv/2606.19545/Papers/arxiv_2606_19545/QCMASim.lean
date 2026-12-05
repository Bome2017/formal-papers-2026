/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santiago Cifuentes, "Complexity of
   detecting large coefficients in the Pauli basis", arXiv:2606.19545,
   https://arxiv.org/abs/2606.19545. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_19545.Defs
public import CslibFrontier.Computability.Circuit.Quantum.PhaseCode
import CslibFrontier.Computability.Circuit.Quantum.Classical
import CslibFrontier.Computability.Circuit.Quantum.Input
import CslibFrontier.Computability.Circuit.Quantum.Parallel
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Universal Single-Copy Phase-Circuit Simulator for `LPCBounded` (`Prop 4.1`)

This module implements the single-copy quantum phase-circuit simulator used in the proof of
Proposition 4.1 (`prop:qcma`, `main.tex:371-399`) that `LPCBounded q ∈ PromiseQCMA`.

Given read-only classical flag bits computed by a deterministic polynomial-time preprocessor
(`valid`, `sign`, Pauli rotation/parity flags `pSdag`/`pH`/`pPar`, `kPrec`-bit dyadic threshold
`mBit`, and `n` gate slots `hasC1`/`hasC2`/`hFlag`/`c1Flag`/`c2Flag`/`tFlag`), the simulator:

1. Simulates an arbitrary `GateCode` state preparation circuit `C` (`C.totalQubits ≤ n`,
   `C.gates.length ≤ n`) on a register `sim[0 .. n - 1]` using `O(n^2)` elementary gates and
   no controlled-Hadamard gates (routing each Hadamard via conditional swaps with a fresh ancilla).
2. Rotates `sim[0 .. n - 1]` into the eigenbasis of a witness Pauli string `P` using controlled
   `S†` phase gates (`PhaseGateCode`) and conditional Hadamard gates.
3. Prepares an independent `kPrec`-bit uniform coin and a 50/50 mixer bit `cMix`.
4. Runs a purely classical post-processing circuit (`postClassicalCodes`) computing the Pauli
   parity `par`, the `kPrec`-bit comparison `R < M`, the 50/50 mixture gated by `valid`, and a
   final swap into qubit `0`.

## Main definitions

* `Papers.arxiv_2606_19545.SimLayout`: wire layout for the flag and quantum work registers.
* `Papers.arxiv_2606_19545.qcmaSimPhaseCodes`: the complete `O(n^2 + kPrec)` phase-gate circuit.
* `Papers.arxiv_2606_19545.SimFlagsMatch`: predicate asserting that read-only flag wires encode
  `(C, P, signBit, M)`.

## Main results

* `Papers.arxiv_2606_19545.wellFormed_qcmaSimPhaseCodes`: every gate code is well formed.
* `Papers.arxiv_2606_19545.computableInPolyTime_qcmaSimPhaseCodes`: uniform poly-time generation.
* `Papers.arxiv_2606_19545.acceptProb_qcmaSimPhaseCodes_invalid`: `valid = false` gives `0`.
* `Papers.arxiv_2606_19545.acceptProb_qcmaSimPhaseCodes_valid`: `valid = true` gives exact
  acceptance probability `(1 / 2) * ((1 + (-1)^s Tr(P ρ_C)) / 2) + (1 / 2) * (M / 2^kPrec)`.
-/

public section

namespace Papers.arxiv_2606_19545

open scoped InnerProductSpace
open Cslib.Quantum Matrix Finset Turing.MultiTapeTM

/-! ### Wire layout -/

/-- Number of read-only classical flag bits per simulated gate slot. -/
@[expose] def slotFlagStride (n : ℕ) : ℕ := 4 * n + 2

/-- Total number of read-only classical flag bits for circuit size bound `n` and precision `kPrec`.
-/
@[expose] def numSimFlags (n kPrec : ℕ) : ℕ := 2 + 3 * n + kPrec + n * slotFlagStride n

/-- Total number of quantum work wires for circuit size bound `n` and precision `kPrec`. -/
@[expose] def numSimWork (n kPrec : ℕ) : ℕ := 3 * n + 8 + 3 * kPrec

theorem slotFlagStride_eq (n : ℕ) : slotFlagStride n = 4 * n + 2 := by rfl

theorem numSimFlags_eq (n kPrec : ℕ) :
    numSimFlags n kPrec = 2 + 3 * n + kPrec + n * slotFlagStride n := by rfl

theorem numSimFlags_pos (n kPrec : ℕ) : 0 < numSimFlags n kPrec := by
  unfold numSimFlags; omega

theorem numSimWork_eq (n kPrec : ℕ) : numSimWork n kPrec = 3 * n + 8 + 3 * kPrec := by rfl

/-- Wire layout parameters for the single-copy `QCMA` simulator. -/
@[ext]
structure SimLayout where
  /-- Starting wire index of the read-only classical flags. -/
  flagBase : ℕ
  /-- Starting wire index of the quantum work register (disjoint from the flags). -/
  workBase : ℕ
  /-- Upper bound on the simulated circuit's total qubits and gate count. -/
  n : ℕ
  /-- Bit precision of the dyadic threshold coin. -/
  kPrec : ℕ

namespace SimLayout

/-- Validity of a simulator layout: flags do not overlap the work register. -/
@[expose] def Valid (L : SimLayout) : Prop :=
  L.flagBase + numSimFlags L.n L.kPrec ≤ L.workBase

theorem valid_iff (L : SimLayout) :
    L.Valid ↔ L.flagBase + numSimFlags L.n L.kPrec ≤ L.workBase := by rfl

/-- Total number of qubits of the simulator circuit. -/
@[expose] def width (L : SimLayout) : ℕ := L.workBase + numSimWork L.n L.kPrec

/-- Flag wire indicating validity of the instance and witness. -/
@[expose] def validWire (L : SimLayout) : ℕ := L.flagBase
/-- Flag wire storing the witness sign bit `s`. -/
@[expose] def signWire (L : SimLayout) : ℕ := L.flagBase + 1
/-- Flag wire enabling the controlled `S†` Pauli rotation on qubit `i`. -/
@[expose] def pSdagWire (L : SimLayout) (i : ℕ) : ℕ := L.flagBase + 2 + i
/-- Flag wire enabling the conditional Hadamard Pauli rotation on qubit `i`. -/
@[expose] def pHWire (L : SimLayout) (i : ℕ) : ℕ := L.flagBase + 2 + L.n + i
/-- Flag wire indicating whether Pauli coordinate `i` enters the parity measurement. -/
@[expose] def pParWire (L : SimLayout) (i : ℕ) : ℕ := L.flagBase + 2 + 2 * L.n + i
/-- Flag wire storing bit `b` of the `kPrec`-bit dyadic threshold `M`. -/
@[expose] def mBitWire (L : SimLayout) (b : ℕ) : ℕ := L.flagBase + 2 + 3 * L.n + b
/-- Starting flag wire offset for simulated circuit gate slot `s`. -/
@[expose] def slotBase (L : SimLayout) (s : ℕ) : ℕ :=
  L.flagBase + 2 + 3 * L.n + L.kPrec + s * slotFlagStride L.n
/-- Flag wire indicating whether gate slot `s` has a first control wire. -/
@[expose] def hasC1Wire (L : SimLayout) (s : ℕ) : ℕ := L.slotBase s
/-- Flag wire indicating whether gate slot `s` has a second control wire. -/
@[expose] def hasC2Wire (L : SimLayout) (s : ℕ) : ℕ := L.slotBase s + 1
/-- One-hot flag wire selecting qubit `i` as the Hadamard target in slot `s`. -/
@[expose] def hFlagWire (L : SimLayout) (s i : ℕ) : ℕ := L.slotBase s + 2 + i
/-- One-hot flag wire selecting qubit `i` as the first control in slot `s`. -/
@[expose] def c1FlagWire (L : SimLayout) (s i : ℕ) : ℕ := L.slotBase s + 2 + L.n + i
/-- One-hot flag wire selecting qubit `i` as the second control in slot `s`. -/
@[expose] def c2FlagWire (L : SimLayout) (s i : ℕ) : ℕ := L.slotBase s + 2 + 2 * L.n + i
/-- One-hot flag wire selecting qubit `i` as the classical gate target in slot `s`. -/
@[expose] def tFlagWire (L : SimLayout) (s i : ℕ) : ℕ := L.slotBase s + 2 + 3 * L.n + i

/-- Simulated circuit register wire `i`. -/
@[expose] def simWire (L : SimLayout) (i : ℕ) : ℕ := L.workBase + i
/-- Reusable scratch wire holding the first control-line activation bit. -/
@[expose] def ctl1Wire (L : SimLayout) : ℕ := L.workBase + L.n
/-- Reusable scratch wire holding the second control-line activation bit. -/
@[expose] def ctl2Wire (L : SimLayout) : ℕ := L.workBase + L.n + 1
/-- Reusable scratch wire holding the combined classical-gate trigger bit. -/
@[expose] def tgtActWire (L : SimLayout) : ℕ := L.workBase + L.n + 2
/-- Fresh Hadamard routing ancilla wire for circuit slot `s`. -/
@[expose] def uhWire (L : SimLayout) (s : ℕ) : ℕ := L.workBase + L.n + 3 + s
/-- Fresh Hadamard routing ancilla wire for Pauli basis rotation on qubit `i`. -/
@[expose] def upWire (L : SimLayout) (i : ℕ) : ℕ := L.workBase + 2 * L.n + 3 + i
/-- Uniform dyadic coin bit wire `b`. -/
@[expose] def rWire (L : SimLayout) (b : ℕ) : ℕ := L.workBase + 3 * L.n + 3 + b
/-- Uniform 50/50 branch-mixer coin wire. -/
@[expose] def cMixWire (L : SimLayout) : ℕ := L.workBase + 3 * L.n + 3 + L.kPrec
/-- Scratch wire accumulating the measured Pauli parity outcome. -/
@[expose] def parWire (L : SimLayout) : ℕ := L.workBase + 3 * L.n + 4 + L.kPrec
/-- Comparator prefix wire `lt[b]` tracking `R[0..b) < M[0..b)`. -/
@[expose] def ltWire (L : SimLayout) (b : ℕ) : ℕ := L.workBase + 3 * L.n + 5 + L.kPrec + b
/-- Comparator equality scratch wire `eq[b]` tracking `R[b] == M[b]`. -/
@[expose] def eqWire (L : SimLayout) (b : ℕ) : ℕ :=
  L.workBase + 3 * L.n + 6 + 2 * L.kPrec + b
/-- Mixed acceptance branch bit prior to gating by `validWire`. -/
@[expose] def mixWire (L : SimLayout) : ℕ := L.workBase + 3 * L.n + 6 + 3 * L.kPrec
/-- Final acceptance bit wire swapped into qubit `0`. -/
@[expose] def ansWire (L : SimLayout) : ℕ := L.workBase + 3 * L.n + 7 + 3 * L.kPrec

theorem width_pos (L : SimLayout) : 0 < L.width := by
  unfold width numSimWork; omega

theorem ansWire_pos (L : SimLayout) : 0 < L.ansWire := by
  unfold ansWire; omega

theorem ansWire_lt_width (L : SimLayout) : L.ansWire < L.width := by
  unfold ansWire width numSimWork; omega

theorem slot_flag_lt_workBase {L : SimLayout} (hL : L.Valid) {s i : ℕ}
    (hs : s < L.n) (hi : i < L.n) :
    L.tFlagWire s i < L.workBase := by
  unfold Valid numSimFlags slotFlagStride at hL
  unfold tFlagWire slotBase slotFlagStride
  have hmul : (s + 1) * (4 * L.n + 2) ≤ L.n * (4 * L.n + 2) :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at hmul
  omega

theorem width_eq (L : SimLayout) : L.width = L.workBase + (3 * L.n + 8 + 3 * L.kPrec) := by rfl
theorem validWire_eq (L : SimLayout) : L.validWire = L.flagBase := by rfl
theorem signWire_eq (L : SimLayout) : L.signWire = L.flagBase + 1 := by rfl
theorem pSdagWire_eq (L : SimLayout) (i : ℕ) : L.pSdagWire i = L.flagBase + 2 + i := by rfl
theorem pHWire_eq (L : SimLayout) (i : ℕ) : L.pHWire i = L.flagBase + 2 + L.n + i := by rfl
theorem pParWire_eq (L : SimLayout) (i : ℕ) : L.pParWire i = L.flagBase + 2 + 2 * L.n + i := by rfl
theorem mBitWire_eq (L : SimLayout) (b : ℕ) : L.mBitWire b = L.flagBase + 2 + 3 * L.n + b := by rfl
theorem slotBase_eq (L : SimLayout) (s : ℕ) :
    L.slotBase s = L.flagBase + 2 + 3 * L.n + L.kPrec + s * slotFlagStride L.n := by rfl
theorem hasC1Wire_eq (L : SimLayout) (s : ℕ) : L.hasC1Wire s = L.slotBase s := by rfl
theorem hasC2Wire_eq (L : SimLayout) (s : ℕ) : L.hasC2Wire s = L.slotBase s + 1 := by rfl
theorem hFlagWire_eq (L : SimLayout) (s i : ℕ) : L.hFlagWire s i = L.slotBase s + 2 + i := by rfl
theorem c1FlagWire_eq (L : SimLayout) (s i : ℕ) :
    L.c1FlagWire s i = L.slotBase s + 2 + L.n + i := by rfl
theorem c2FlagWire_eq (L : SimLayout) (s i : ℕ) :
    L.c2FlagWire s i = L.slotBase s + 2 + 2 * L.n + i := by rfl
theorem tFlagWire_eq (L : SimLayout) (s i : ℕ) :
    L.tFlagWire s i = L.slotBase s + 2 + 3 * L.n + i := by rfl
theorem simWire_eq (L : SimLayout) (i : ℕ) : L.simWire i = L.workBase + i := by rfl
theorem ctl1Wire_eq (L : SimLayout) : L.ctl1Wire = L.workBase + L.n := by rfl
theorem ctl2Wire_eq (L : SimLayout) : L.ctl2Wire = L.workBase + L.n + 1 := by rfl
theorem tgtActWire_eq (L : SimLayout) : L.tgtActWire = L.workBase + L.n + 2 := by rfl
theorem uhWire_eq (L : SimLayout) (s : ℕ) : L.uhWire s = L.workBase + L.n + 3 + s := by rfl
theorem upWire_eq (L : SimLayout) (i : ℕ) : L.upWire i = L.workBase + 2 * L.n + 3 + i := by rfl
theorem rWire_eq (L : SimLayout) (b : ℕ) : L.rWire b = L.workBase + 3 * L.n + 3 + b := by rfl
theorem cMixWire_eq (L : SimLayout) : L.cMixWire = L.workBase + 3 * L.n + 3 + L.kPrec := by rfl
theorem parWire_eq (L : SimLayout) : L.parWire = L.workBase + 3 * L.n + 4 + L.kPrec := by rfl

theorem validWire_lt_workBase {L : SimLayout} (hL : L.Valid) : L.validWire < L.workBase := by
  unfold Valid numSimFlags at hL; unfold validWire; omega

theorem validWire_lt_width {L : SimLayout} (hL : L.Valid) : L.validWire < L.width := by
  have := validWire_lt_workBase hL; unfold width numSimWork; omega

theorem simWire_lt_width (L : SimLayout) {i : ℕ} (hi : i < L.n) : L.simWire i < L.width := by
  unfold simWire width numSimWork; omega

theorem ctl1Wire_lt_width (L : SimLayout) : L.ctl1Wire < L.width := by
  unfold ctl1Wire width numSimWork; omega

theorem ctl2Wire_lt_width (L : SimLayout) : L.ctl2Wire < L.width := by
  unfold ctl2Wire width numSimWork; omega

theorem tgtActWire_lt_width (L : SimLayout) : L.tgtActWire < L.width := by
  unfold tgtActWire width numSimWork; omega

theorem uhWire_lt_width (L : SimLayout) {s : ℕ} (hs : s < L.n) : L.uhWire s < L.width := by
  unfold uhWire width numSimWork; omega

theorem upWire_lt_width (L : SimLayout) {i : ℕ} (hi : i < L.n) : L.upWire i < L.width := by
  unfold upWire width numSimWork; omega

theorem rWire_lt_width (L : SimLayout) {b : ℕ} (hb : b < L.kPrec) : L.rWire b < L.width := by
  unfold rWire width numSimWork; omega

theorem cMixWire_lt_width (L : SimLayout) : L.cMixWire < L.width := by
  unfold cMixWire width numSimWork; omega

theorem parWire_lt_width (L : SimLayout) : L.parWire < L.width := by
  unfold parWire width numSimWork; omega

theorem workBase_le_simWire (L : SimLayout) (i : ℕ) : L.workBase ≤ L.simWire i := by
  unfold simWire; omega

theorem workBase_le_ctl1Wire (L : SimLayout) : L.workBase ≤ L.ctl1Wire := by
  unfold ctl1Wire; omega

theorem workBase_le_ctl2Wire (L : SimLayout) : L.workBase ≤ L.ctl2Wire := by
  unfold ctl2Wire; omega

theorem workBase_le_tgtActWire (L : SimLayout) : L.workBase ≤ L.tgtActWire := by
  unfold tgtActWire; omega

theorem workBase_le_uhWire (L : SimLayout) (s : ℕ) : L.workBase ≤ L.uhWire s := by
  unfold uhWire; omega

theorem workBase_le_upWire (L : SimLayout) (i : ℕ) : L.workBase ≤ L.upWire i := by
  unfold upWire; omega

theorem workBase_le_rWire (L : SimLayout) (b : ℕ) : L.workBase ≤ L.rWire b := by
  unfold rWire; omega

theorem workBase_le_cMixWire (L : SimLayout) : L.workBase ≤ L.cMixWire := by
  unfold cMixWire; omega

theorem workBase_le_parWire (L : SimLayout) : L.workBase ≤ L.parWire := by
  unfold parWire; omega

end SimLayout

/-! ### Simulator gate constructions -/

/-- Conditional swap of qubits `a` and `b` controlled by `ctrl`, using 2 CNOTs and 1 Toffoli. -/
@[expose] def cswapCodes (ctrl a b : ℕ) : List GateCode :=
  [(false, a, [b]), (false, b, [ctrl, a]), (false, a, [b])]

/-- Conditional Hadamard: applies `H` to `t` if `flag = true`, else applies `H` to `anc`. -/
@[expose] def condHadamardOneCodes (flag t anc : ℕ) : List GateCode :=
  cswapCodes flag t anc ++ [(true, anc, [])] ++ cswapCodes flag t anc

/-- Conditional Hadamard over `n` candidate targets `sim[0 .. n - 1]` with one-hot flags
`hFlags[0 .. n - 1]` and fresh ancilla `anc`. -/
@[expose] def condHadamardLoopCodes (hFlag sim : ℕ → ℕ) (n anc : ℕ) : List GateCode :=
  let sw := (List.range n).flatMap fun i => cswapCodes (hFlag i) (sim i) anc
  sw ++ [(true, anc, [])] ++ sw

/-- Compute (or uncompute, since XOR is self-inverse) a single control-line bit `ctl` as
`(¬hasC) ^^ ⨁_{i < n} (cFlag i && sim i)`. -/
@[expose] def computeCtlCodes (hasC : ℕ) (cFlag sim : ℕ → ℕ) (n ctl : ℕ) : List GateCode :=
  [(false, ctl, []), (false, ctl, [hasC])] ++
    (List.range n).map fun i => (false, ctl, [cFlag i, sim i])

/-- Classical-gate portion of slot `s` (purely classical; leaves `ctl1, ctl2, tgtAct` uncomputed).
-/
@[expose] def simClassicalSlotCodes (L : SimLayout) (s : ℕ) : List GateCode :=
  computeCtlCodes (L.hasC1Wire s) (L.c1FlagWire s) L.simWire L.n L.ctl1Wire ++
  computeCtlCodes (L.hasC2Wire s) (L.c2FlagWire s) L.simWire L.n L.ctl2Wire ++
  [(false, L.tgtActWire, [L.ctl1Wire, L.ctl2Wire])] ++
  ((List.range L.n).map fun i => (false, L.simWire i, [L.tFlagWire s i, L.tgtActWire])) ++
  [(false, L.tgtActWire, [L.ctl1Wire, L.ctl2Wire])] ++
  computeCtlCodes (L.hasC2Wire s) (L.c2FlagWire s) L.simWire L.n L.ctl2Wire ++
  computeCtlCodes (L.hasC1Wire s) (L.c1FlagWire s) L.simWire L.n L.ctl1Wire

/-- Hadamard portion of slot `s` using fresh ancilla `uhWire s`. -/
@[expose] def simHadamardSlotCodes (L : SimLayout) (s : ℕ) : List GateCode :=
  condHadamardLoopCodes (L.hFlagWire s) L.simWire L.n (L.uhWire s)

/-- All `n` simulated circuit slots. -/
@[expose] def simCircuitCodes (L : SimLayout) : List GateCode :=
  (List.range L.n).flatMap fun s => simClassicalSlotCodes L s ++ simHadamardSlotCodes L s

/-- Pauli basis-rotation phase-gate circuit on `sim[0 .. n - 1]` using controlled `S†` and
conditional Hadamards with ancillas `upWire i`. -/
@[expose] def pauliRotPhaseCodes (L : SimLayout) : List PhaseGateCode :=
  (List.range L.n).flatMap fun i =>
    [(true, (true, L.simWire i, [L.pSdagWire i]))] ++
      (condHadamardOneCodes (L.pHWire i) (L.simWire i) (L.upWire i)).map fun g => (false, g)

/-- Hadamard gates preparing the `kPrec`-bit uniform coin `r` and 50/50 mixer `cMix`. -/
@[expose] def coinHadamardCodes (L : SimLayout) : List GateCode :=
  ((List.range L.kPrec).map fun b => (true, L.rWire b, [])) ++ [(true, L.cMixWire, [])]

/-- Single bit step of the `kPrec`-bit comparator `R < M`: sets `eq[b] = (r[b] == mBit[b])` and
`lt[b + 1] = ((r[b] == mBit[b]) && lt[b]) ^^ (!r[b] && mBit[b])`, restoring `r[b]`. -/
@[expose] def cmpStepCodes (L : SimLayout) (b : ℕ) : List GateCode :=
  [ (false, L.eqWire b, [])
  , (false, L.eqWire b, [L.rWire b])
  , (false, L.eqWire b, [L.mBitWire b])
  , (false, L.ltWire (b + 1), [L.eqWire b, L.ltWire b])
  , (false, L.rWire b, [])
  , (false, L.ltWire (b + 1), [L.rWire b, L.mBitWire b])
  , (false, L.rWire b, []) ]

/-- Purely classical post-processing: computes `par`, `lt[kPrec]`, `mix`, `ans = valid && mix`,
and swaps `ans` into qubit `0`. -/
@[expose] def postClassicalCodes (L : SimLayout) : List GateCode :=
  ((List.range L.n).map fun i => (false, L.parWire, [L.pParWire i, L.simWire i])) ++
  [(false, L.parWire, [L.signWire]), (false, L.parWire, [])] ++
  ((List.range L.kPrec).flatMap fun b => cmpStepCodes L b) ++
  [ (false, L.mixWire, [L.cMixWire, L.parWire])
  , (false, L.cMixWire, [])
  , (false, L.mixWire, [L.cMixWire, L.ltWire L.kPrec])
  , (false, L.cMixWire, [])
  , (false, L.ansWire, [L.validWire, L.mixWire]) ] ++
  GateCode.swapCodes L.ansWire

/-- The complete quantum phase-gate circuit before classical post-processing. -/
@[expose] def qcmaQuantumPhaseCodes (L : SimLayout) : List PhaseGateCode :=
  (simCircuitCodes L).map (fun g => (false, g)) ++
  pauliRotPhaseCodes L ++
  (coinHadamardCodes L).map (fun g => (false, g))

/-- The complete single-copy `QCMA` simulator phase-gate circuit. -/
@[expose] def qcmaSimPhaseCodes (L : SimLayout) : List PhaseGateCode :=
  qcmaQuantumPhaseCodes L ++ (postClassicalCodes L).map fun g => (false, g)

theorem cswapCodes_eq (ctrl a b : ℕ) :
    cswapCodes ctrl a b = [(false, a, [b]), (false, b, [ctrl, a]), (false, a, [b])] := by rfl

theorem condHadamardOneCodes_eq (flag t anc : ℕ) :
    condHadamardOneCodes flag t anc =
      cswapCodes flag t anc ++ [(true, anc, [])] ++ cswapCodes flag t anc := by rfl

theorem computeCtlCodes_eq (hasC : ℕ) (cFlag sim : ℕ → ℕ) (n ctl : ℕ) :
    computeCtlCodes hasC cFlag sim n ctl =
      [(false, ctl, []), (false, ctl, [hasC])] ++
        (List.range n).map fun i => (false, ctl, [cFlag i, sim i]) := by rfl

theorem simClassicalSlotCodes_eq (L : SimLayout) (s : ℕ) :
    simClassicalSlotCodes L s =
      computeCtlCodes (L.hasC1Wire s) (L.c1FlagWire s) L.simWire L.n L.ctl1Wire ++
      computeCtlCodes (L.hasC2Wire s) (L.c2FlagWire s) L.simWire L.n L.ctl2Wire ++
      [(false, L.tgtActWire, [L.ctl1Wire, L.ctl2Wire])] ++
      ((List.range L.n).map fun i => (false, L.simWire i, [L.tFlagWire s i, L.tgtActWire])) ++
      [(false, L.tgtActWire, [L.ctl1Wire, L.ctl2Wire])] ++
      computeCtlCodes (L.hasC2Wire s) (L.c2FlagWire s) L.simWire L.n L.ctl2Wire ++
      computeCtlCodes (L.hasC1Wire s) (L.c1FlagWire s) L.simWire L.n L.ctl1Wire := by rfl

theorem simCircuitCodes_eq (L : SimLayout) :
    simCircuitCodes L =
      (List.range L.n).flatMap fun s => simClassicalSlotCodes L s ++ simHadamardSlotCodes L s := by
  rfl

theorem pauliRotPhaseCodes_eq (L : SimLayout) :
    pauliRotPhaseCodes L =
      (List.range L.n).flatMap fun i =>
        [(true, (true, L.simWire i, [L.pSdagWire i]))] ++
          (condHadamardOneCodes (L.pHWire i) (L.simWire i) (L.upWire i)).map
            fun g => (false, g) := by rfl

theorem coinHadamardCodes_eq (L : SimLayout) :
    coinHadamardCodes L =
      ((List.range L.kPrec).map fun b => (true, L.rWire b, [])) ++ [(true, L.cMixWire, [])] := by
  rfl

theorem qcmaQuantumPhaseCodes_eq (L : SimLayout) :
    qcmaQuantumPhaseCodes L =
      (simCircuitCodes L).map (fun g => (false, g)) ++
      pauliRotPhaseCodes L ++
      (coinHadamardCodes L).map (fun g => (false, g)) := by rfl

theorem qcmaSimPhaseCodes_eq (L : SimLayout) :
    qcmaSimPhaseCodes L =
      qcmaQuantumPhaseCodes L ++ (postClassicalCodes L).map fun g => (false, g) := by rfl

/-! ### Well-formedness and classicality -/

theorem isClassical_cswapCodes {W ctrl a b : ℕ}
    (hc : ctrl < W) (ha : a < W) (hb : b < W) (hca : ctrl ≠ a) (hcb : ctrl ≠ b) (hab : a ≠ b) :
    GateCode.IsClassical W (cswapCodes ctrl a b) := by
  intro g hg
  simp only [cswapCodes, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact ⟨rfl, by simp [GateCode.WellFormed, ha, hb, hab]⟩
  · exact ⟨rfl, by simp [GateCode.WellFormed, hc, ha, hb, hca, hcb.symm, hab.symm]⟩
  · exact ⟨rfl, by simp [GateCode.WellFormed, ha, hb, hab]⟩

private theorem wellFormed_condHadamardOneCodes {W flag t anc : ℕ}
    (hf : flag < W) (ht : t < W) (ha : anc < W)
    (hft : flag ≠ t) (hfa : flag ≠ anc) (hta : t ≠ anc) :
    ∀ g ∈ condHadamardOneCodes flag t anc, g.WellFormed W := by
  intro g hg
  simp only [condHadamardOneCodes, List.mem_append, List.mem_singleton] at hg
  rcases hg with (hg | rfl) | hg
  · exact (isClassical_cswapCodes hf ht ha hft hfa hta g hg).2
  · exact ⟨ha, rfl⟩
  · exact (isClassical_cswapCodes hf ht ha hft hfa hta g hg).2

theorem isClassical_simClassicalSlotCodes {L : SimLayout} (hL : L.Valid)
    {s : ℕ} (hs : s < L.n) :
    GateCode.IsClassical L.width (simClassicalSlotCodes L s) := by
  have hctl : ∀ hasC : ℕ, ∀ cFlag : ℕ → ℕ, ∀ ctl : ℕ,
      hasC < L.workBase → (∀ i < L.n, cFlag i < L.workBase) →
      L.workBase + L.n ≤ ctl → ctl < L.width →
      GateCode.IsClassical L.width (computeCtlCodes hasC cFlag L.simWire L.n ctl) := by
    intro hasC cFlag ctl hhas hcF hctl_ge hctl_lt
    refine GateCode.IsClassical.append.mpr ⟨?_, ?_⟩
    · intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact ⟨rfl, by simp [GateCode.WellFormed, hctl_lt]⟩
      · exact ⟨rfl, by simp [GateCode.WellFormed, hctl_lt]; omega⟩
    · intro g hg
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
      have hi' : i < L.n := List.mem_range.mp hi
      have hci := hcF i hi'
      refine ⟨rfl, ?_⟩
      simp only [GateCode.WellFormed, SimLayout.simWire, List.length_cons, List.length_nil,
        Nat.reduceLeDiff, true_and, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        not_or, not_false_eq_true, List.nodup_nil, and_true, forall_eq_or_imp, forall_eq]
      omega
  have hslot_lt : ∀ i < L.n, L.tFlagWire s i < L.workBase := fun i hi =>
    L.slot_flag_lt_workBase hL hs hi
  have hhas1 : L.hasC1Wire s < L.workBase := by
    have := hslot_lt 0 (by omega); unfold SimLayout.hasC1Wire SimLayout.tFlagWire at *; omega
  have hhas2 : L.hasC2Wire s < L.workBase := by
    have := hslot_lt 0 (by omega); unfold SimLayout.hasC2Wire SimLayout.tFlagWire at *; omega
  have hc1 : ∀ i < L.n, L.c1FlagWire s i < L.workBase := fun i hi => by
    have := hslot_lt i hi; unfold SimLayout.c1FlagWire SimLayout.tFlagWire at *; omega
  have hc2 : ∀ i < L.n, L.c2FlagWire s i < L.workBase := fun i hi => by
    have := hslot_lt i hi; unfold SimLayout.c2FlagWire SimLayout.tFlagWire at *; omega
  have hctl1_wf := hctl (L.hasC1Wire s) (L.c1FlagWire s) L.ctl1Wire hhas1 hc1
    (by unfold SimLayout.ctl1Wire; omega)
    (by unfold SimLayout.ctl1Wire SimLayout.width numSimWork; omega)
  have hctl2_wf := hctl (L.hasC2Wire s) (L.c2FlagWire s) L.ctl2Wire hhas2 hc2
    (by unfold SimLayout.ctl2Wire; omega)
    (by unfold SimLayout.ctl2Wire SimLayout.width numSimWork; omega)
  have htgt_wf :
      GateCode.IsClassical L.width [(false, L.tgtActWire, [L.ctl1Wire, L.ctl2Wire])] := by
    intro g hg
    obtain rfl := List.mem_singleton.mp hg
    refine ⟨rfl, ?_⟩
    simp only [GateCode.WellFormed, SimLayout.tgtActWire, SimLayout.ctl1Wire, SimLayout.ctl2Wire,
      SimLayout.width, numSimWork, List.length_cons, List.length_nil, Nat.reduceLeDiff, true_and,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
      List.nodup_nil, and_true, forall_eq_or_imp, forall_eq]
    omega
  have happly_wf : GateCode.IsClassical L.width
      ((List.range L.n).map fun i => (false, L.simWire i, [L.tFlagWire s i, L.tgtActWire])) := by
    intro g hg
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    have hi' : i < L.n := List.mem_range.mp hi
    have hti := hslot_lt i hi'
    refine ⟨rfl, ?_⟩
    simp only [GateCode.WellFormed, SimLayout.simWire, SimLayout.tgtActWire, SimLayout.width,
      numSimWork, List.length_cons, List.length_nil, Nat.reduceLeDiff, true_and, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil,
      and_true, forall_eq_or_imp, forall_eq]
    omega
  unfold simClassicalSlotCodes
  simp only [GateCode.IsClassical.append]
  exact ⟨⟨⟨⟨⟨⟨hctl1_wf, hctl2_wf⟩, htgt_wf⟩, happly_wf⟩, htgt_wf⟩, hctl2_wf⟩, hctl1_wf⟩

theorem isClassical_postClassicalCodes {L : SimLayout} (hL : L.Valid) :
    GateCode.IsClassical L.width (postClassicalCodes L) := by
  unfold SimLayout.Valid numSimFlags slotFlagStride at hL
  unfold postClassicalCodes
  simp only [GateCode.IsClassical.append]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, GateCode.isClassical_swapCodes L.ansWire_pos L.ansWire_lt_width⟩
  · intro g hg
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    have hi' : i < L.n := List.mem_range.mp hi
    refine ⟨rfl, ?_⟩
    simp only [GateCode.WellFormed, SimLayout.parWire, SimLayout.pParWire, SimLayout.simWire,
      SimLayout.width, numSimWork, List.length_cons, List.length_nil, Nat.reduceLeDiff, true_and,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
      List.nodup_nil, and_true, forall_eq_or_imp, forall_eq]
    omega
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · refine ⟨rfl, ?_⟩
      simp only [GateCode.WellFormed, SimLayout.parWire, SimLayout.signWire, SimLayout.width,
        numSimWork, List.length_cons, List.length_nil, Nat.reduceLeDiff, true_and, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil, and_true,
        forall_eq_or_imp, forall_eq]
      omega
    · refine ⟨rfl, ?_⟩
      simp only [GateCode.WellFormed, SimLayout.parWire, SimLayout.width, numSimWork,
        List.length_nil, Nat.zero_le, true_and, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, not_false_eq_true, List.nodup_nil, and_self, forall_eq]
      omega
  · refine GateCode.IsClassical.flatMap fun b hb => ?_
    have hb' : b < L.kPrec := List.mem_range.mp hb
    intro g hg
    simp only [cmpStepCodes, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨rfl, ?_⟩ <;>
      simp only [GateCode.WellFormed, SimLayout.eqWire, SimLayout.rWire, SimLayout.mBitWire,
        SimLayout.ltWire, SimLayout.width, numSimWork, List.length_cons, List.length_nil,
        Nat.zero_le, Nat.reduceLeDiff, true_and, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, not_or, not_false_eq_true, List.nodup_nil, and_true, and_self, forall_eq_or_imp,
        forall_eq] <;>
      omega
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨rfl, ?_⟩ <;>
      simp only [GateCode.WellFormed, SimLayout.mixWire, SimLayout.cMixWire, SimLayout.parWire,
        SimLayout.ltWire, SimLayout.ansWire, SimLayout.validWire, SimLayout.width, numSimWork,
        List.length_cons, List.length_nil, Nat.zero_le, Nat.reduceLeDiff, true_and, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil,
        and_true, and_self, forall_eq_or_imp, forall_eq] <;>
      omega

theorem wellFormed_qcmaSimPhaseCodes {L : SimLayout} (hL : L.Valid) :
    ∀ g ∈ qcmaSimPhaseCodes L, g.WellFormed L.width := by
  have hL' : L.flagBase + (2 + 3 * L.n + L.kPrec + L.n * (4 * L.n + 2)) ≤ L.workBase := hL
  intro g hg
  simp only [qcmaSimPhaseCodes, qcmaQuantumPhaseCodes, List.mem_append, List.mem_map] at hg
  rcases hg with (((⟨g', hg', rfl⟩ | hg) | ⟨g', hg', rfl⟩) | ⟨g', hg', rfl⟩)
  · -- `simCircuitCodes L`
    obtain ⟨s, hs, hg'⟩ := List.mem_flatMap.mp hg'
    have hs' : s < L.n := List.mem_range.mp hs
    rcases List.mem_append.mp hg' with hg' | hg'
    · exact (isClassical_simClassicalSlotCodes hL hs' g' hg').2
    · simp only [simHadamardSlotCodes, condHadamardLoopCodes, List.mem_append,
        List.mem_singleton] at hg'
      have hsw : ∀ x ∈ (List.range L.n).flatMap (fun i =>
          cswapCodes (L.hFlagWire s i) (L.simWire i) (L.uhWire s)), x.WellFormed L.width := by
        intro x hx
        obtain ⟨i, hi, hx⟩ := List.mem_flatMap.mp hx
        have hi' : i < L.n := List.mem_range.mp hi
        have ht := L.slot_flag_lt_workBase hL hs' hi'
        have hh : L.hFlagWire s i < L.workBase := by
          unfold SimLayout.hFlagWire SimLayout.tFlagWire at *; omega
        exact (isClassical_cswapCodes (W := L.width)
          (by unfold SimLayout.width numSimWork; omega)
          (by unfold SimLayout.simWire SimLayout.width numSimWork; omega)
          (by unfold SimLayout.uhWire SimLayout.width numSimWork; omega)
          (by unfold SimLayout.simWire; omega)
          (by unfold SimLayout.uhWire; omega)
          (by unfold SimLayout.simWire SimLayout.uhWire; omega) x hx).2
      rcases hg' with (hg' | rfl) | hg'
      · exact hsw g' hg'
      · exact ⟨by unfold SimLayout.uhWire SimLayout.width numSimWork; omega, rfl⟩
      · exact hsw g' hg'
  · -- `pauliRotPhaseCodes L`
    obtain ⟨i, hi, hg⟩ := List.mem_flatMap.mp hg
    have hi' : i < L.n := List.mem_range.mp hi
    simp only [List.mem_append, List.mem_singleton, List.mem_map] at hg
    rcases hg with rfl | ⟨g', hg', rfl⟩
    · refine ⟨by simp, ?_, ?_⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
          List.nodup_nil, and_true, SimLayout.simWire, SimLayout.pSdagWire]
        omega
      · intro q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false, SimLayout.simWire,
          SimLayout.pSdagWire, SimLayout.width, numSimWork] at hq ⊢
        rcases hq with rfl | rfl <;> omega
    · exact wellFormed_condHadamardOneCodes
        (by unfold SimLayout.pHWire SimLayout.width numSimWork; omega)
        (by unfold SimLayout.simWire SimLayout.width numSimWork; omega)
        (by unfold SimLayout.upWire SimLayout.width numSimWork; omega)
        (by unfold SimLayout.pHWire SimLayout.simWire; omega)
        (by unfold SimLayout.pHWire SimLayout.upWire; omega)
        (by unfold SimLayout.simWire SimLayout.upWire; omega) g' hg'
  · -- `coinHadamardCodes L`
    simp only [coinHadamardCodes, List.mem_append, List.mem_map, List.mem_singleton] at hg'
    rcases hg' with ⟨b, hb, rfl⟩ | rfl
    · have hb' : b < L.kPrec := List.mem_range.mp hb
      exact ⟨by unfold SimLayout.rWire SimLayout.width numSimWork; omega, rfl⟩
    · exact ⟨by unfold SimLayout.cMixWire SimLayout.width numSimWork; omega, rfl⟩
  · -- `postClassicalCodes L`
    exact (isClassical_postClassicalCodes hL g' hg').2

/-! ### Polynomial-time computability of the simulator gate list -/

section SimPolyTime

attribute [local irreducible] encUnary encNat encBits encBool encPair encList

private theorem cpt_gate0 {γ : Type} {enc : γ ↪ List Bool} (isH : Bool) {t : γ → ℕ}
    (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun x => ((isH, t x, []) : GateCode)) enc encGateCode :=
  (ComputableInPolyTime.const isH).prod (ht.prod (ComputableInPolyTime.const []))

private theorem cpt_gate1 {γ : Type} {enc : γ ↪ List Bool} (isH : Bool) {t c1 : γ → ℕ}
    (ht : ComputableInPolyTime t enc encUnary) (hc1 : ComputableInPolyTime c1 enc encUnary) :
    ComputableInPolyTime (fun x => ((isH, t x, [c1 x]) : GateCode)) enc encGateCode :=
  (ComputableInPolyTime.const isH).prod
    (ht.prod (ComputableInPolyTime.cons' hc1 (ComputableInPolyTime.const [])))

private theorem cpt_gate2 {γ : Type} {enc : γ ↪ List Bool} (isH : Bool) {t c1 c2 : γ → ℕ}
    (ht : ComputableInPolyTime t enc encUnary) (hc1 : ComputableInPolyTime c1 enc encUnary)
    (hc2 : ComputableInPolyTime c2 enc encUnary) :
    ComputableInPolyTime (fun x => ((isH, t x, [c1 x, c2 x]) : GateCode)) enc encGateCode :=
  (ComputableInPolyTime.const isH).prod
    (ht.prod (ComputableInPolyTime.cons' hc1
      (ComputableInPolyTime.cons' hc2 (ComputableInPolyTime.const []))))

private theorem computableInPolyTime_cswapCodes {γ : Type} {enc : γ ↪ List Bool}
    {ctrl a b : γ → ℕ}
    (hc : ComputableInPolyTime ctrl enc encUnary)
    (ha : ComputableInPolyTime a enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => cswapCodes (ctrl x) (a x) (b x)) enc (encList encGateCode) := by
  unfold cswapCodes
  have hg1 := cpt_gate1 false ha hb
  have hg2 := cpt_gate2 false hb hc ha
  exact ComputableInPolyTime.cons' hg1
    (ComputableInPolyTime.cons' hg2
      (ComputableInPolyTime.cons' hg1 (ComputableInPolyTime.const [])))

theorem computableInPolyTime_qcmaSimPhaseCodes {γ : Type} {enc : γ ↪ List Bool}
    {L : γ → SimLayout}
    (hfb : ComputableInPolyTime (fun x => (L x).flagBase) enc encUnary)
    (hwb : ComputableInPolyTime (fun x => (L x).workBase) enc encUnary)
    (hn : ComputableInPolyTime (fun x => (L x).n) enc encUnary)
    (hk : ComputableInPolyTime (fun x => (L x).kPrec) enc encUnary) :
    ComputableInPolyTime (fun x => qcmaSimPhaseCodes (L x)) enc (encList encPhaseGateCode) := by
  let enc1 := encPair enc encUnary
  let enc2 := encPair enc1 encUnary
  have hx1 : ComputableInPolyTime (fun p : γ × ℕ => p.1) enc1 enc :=
    ComputableInPolyTime.fst enc encUnary
  have hi1 : ComputableInPolyTime (fun p : γ × ℕ => p.2) enc1 encUnary :=
    ComputableInPolyTime.snd enc encUnary
  have hx2 : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ => p.1.1) enc2 enc :=
    hx1.comp (ComputableInPolyTime.fst enc1 encUnary)
  have hs2 : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ => p.1.2) enc2 encUnary :=
    hi1.comp (ComputableInPolyTime.fst enc1 encUnary)
  have hi2 : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ => p.2) enc2 encUnary :=
    ComputableInPolyTime.snd enc1 encUnary
  have hfb1 := hfb.comp hx1; have hwb1 := hwb.comp hx1
  have hn1 := hn.comp hx1; have hk1 := hk.comp hx1
  have hfb2 := hfb.comp hx2; have hwb2 := hwb.comp hx2
  have hn2 := hn.comp hx2; have hk2 := hk.comp hx2
  have hsb1 : ComputableInPolyTime (fun p : γ × ℕ => (L p.1).slotBase p.2) enc1 encUnary := by
    unfold SimLayout.slotBase slotFlagStride; fun_prop
  have hsb2 : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ => (L p.1.1).slotBase p.1.2)
      enc2 encUnary := by
    unfold SimLayout.slotBase slotFlagStride; fun_prop
  -- 1. `simCircuitCodes`
  have hsim : ComputableInPolyTime (fun x => simCircuitCodes (L x)) enc (encList encGateCode) := by
    have hctl1_loop : ComputableInPolyTime
        (fun p : γ × ℕ => (List.range (L p.1).n).map fun i =>
          (false, (L p.1).ctl1Wire, [(L p.1).c1FlagWire p.2 i, (L p.1).simWire i]))
        enc1 (encList encGateCode) :=
      ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hn1)
        (cpt_gate2 false (by unfold SimLayout.ctl1Wire; fun_prop)
          (by unfold SimLayout.c1FlagWire; fun_prop) (by unfold SimLayout.simWire; fun_prop))
    have hctl2_loop : ComputableInPolyTime
        (fun p : γ × ℕ => (List.range (L p.1).n).map fun i =>
          (false, (L p.1).ctl2Wire, [(L p.1).c2FlagWire p.2 i, (L p.1).simWire i]))
        enc1 (encList encGateCode) :=
      ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hn1)
        (cpt_gate2 false (by unfold SimLayout.ctl2Wire; fun_prop)
          (by unfold SimLayout.c2FlagWire; fun_prop) (by unfold SimLayout.simWire; fun_prop))
    have happ_loop : ComputableInPolyTime
        (fun p : γ × ℕ => (List.range (L p.1).n).map fun i =>
          (false, (L p.1).simWire i, [(L p.1).tFlagWire p.2 i, (L p.1).tgtActWire]))
        enc1 (encList encGateCode) :=
      ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hn1)
        (cpt_gate2 false (by unfold SimLayout.simWire; fun_prop)
          (by unfold SimLayout.tFlagWire; fun_prop) (by unfold SimLayout.tgtActWire; fun_prop))
    have hsw_loop : ComputableInPolyTime
        (fun p : γ × ℕ => (List.range (L p.1).n).flatMap fun i =>
          cswapCodes ((L p.1).hFlagWire p.2 i) ((L p.1).simWire i) ((L p.1).uhWire p.2))
        enc1 (encList encGateCode) :=
      ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hn1)
        (computableInPolyTime_cswapCodes (by unfold SimLayout.hFlagWire; fun_prop)
          (by unfold SimLayout.simWire; fun_prop) (by unfold SimLayout.uhWire; fun_prop))
    have hctl1 : ComputableInPolyTime (fun p : γ × ℕ => (L p.1).ctl1Wire) enc1 encUnary := by
      unfold SimLayout.ctl1Wire; fun_prop
    have hctl2 : ComputableInPolyTime (fun p : γ × ℕ => (L p.1).ctl2Wire) enc1 encUnary := by
      unfold SimLayout.ctl2Wire; fun_prop
    have htgt : ComputableInPolyTime (fun p : γ × ℕ => (L p.1).tgtActWire) enc1 encUnary := by
      unfold SimLayout.tgtActWire; fun_prop
    have hhc1 : ComputableInPolyTime (fun p : γ × ℕ => (L p.1).hasC1Wire p.2) enc1 encUnary := by
      unfold SimLayout.hasC1Wire; fun_prop
    have hhc2 : ComputableInPolyTime (fun p : γ × ℕ => (L p.1).hasC2Wire p.2) enc1 encUnary := by
      unfold SimLayout.hasC2Wire; fun_prop
    have huh : ComputableInPolyTime (fun p : γ × ℕ => (L p.1).uhWire p.2) enc1 encUnary := by
      unfold SimLayout.uhWire; fun_prop
    have hcomp1 : ComputableInPolyTime
        (fun p : γ × ℕ =>
          computeCtlCodes ((L p.1).hasC1Wire p.2) ((L p.1).c1FlagWire p.2)
            (L p.1).simWire (L p.1).n (L p.1).ctl1Wire)
        enc1 (encList encGateCode) := by
      unfold computeCtlCodes
      exact ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.cons' (cpt_gate0 false hctl1)
          (ComputableInPolyTime.cons' (cpt_gate1 false hctl1 hhc1) (ComputableInPolyTime.const [])))
        hctl1_loop
    have hcomp2 : ComputableInPolyTime
        (fun p : γ × ℕ =>
          computeCtlCodes ((L p.1).hasC2Wire p.2) ((L p.1).c2FlagWire p.2)
            (L p.1).simWire (L p.1).n (L p.1).ctl2Wire)
        enc1 (encList encGateCode) := by
      unfold computeCtlCodes
      exact ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.cons' (cpt_gate0 false hctl2)
          (ComputableInPolyTime.cons' (cpt_gate1 false hctl2 hhc2) (ComputableInPolyTime.const [])))
        hctl2_loop
    have htgtG : ComputableInPolyTime
        (fun p : γ × ℕ =>
          [((false, (L p.1).tgtActWire, [(L p.1).ctl1Wire, (L p.1).ctl2Wire]) : GateCode)])
        enc1 (encList encGateCode) :=
      ComputableInPolyTime.cons' (cpt_gate2 false htgt hctl1 hctl2) (ComputableInPolyTime.const [])
    have hclSlot : ComputableInPolyTime (fun p : γ × ℕ => simClassicalSlotCodes (L p.1) p.2)
        enc1 (encList encGateCode) := by
      unfold simClassicalSlotCodes
      exact (((((hcomp1.listAppend' hcomp2).listAppend' htgtG).listAppend' happ_loop).listAppend'
        htgtG).listAppend' hcomp2).listAppend' hcomp1
    have hhadSlot : ComputableInPolyTime (fun p : γ × ℕ => simHadamardSlotCodes (L p.1) p.2)
        enc1 (encList encGateCode) := by
      unfold simHadamardSlotCodes condHadamardLoopCodes
      exact (hsw_loop.listAppend'
        (ComputableInPolyTime.cons' (cpt_gate0 true huh)
          (ComputableInPolyTime.const []))).listAppend' hsw_loop
    unfold simCircuitCodes
    exact ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hn)
      (hclSlot.listAppend' hhadSlot)
  -- 2. `pauliRotPhaseCodes`
  have hpauli : ComputableInPolyTime (fun x => pauliRotPhaseCodes (L x))
      enc (encList encPhaseGateCode) := by
    unfold pauliRotPhaseCodes
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hn) ?_
    have hsw : ComputableInPolyTime
        (fun p : γ × ℕ =>
          cswapCodes ((L p.1).pHWire p.2) ((L p.1).simWire p.2) ((L p.1).upWire p.2))
        enc1 (encList encGateCode) :=
      computableInPolyTime_cswapCodes
        (by unfold SimLayout.pHWire; fun_prop)
        (by unfold SimLayout.simWire; fun_prop)
        (by unfold SimLayout.upWire; fun_prop)
    have hsim_u : ComputableInPolyTime (fun p : γ × ℕ => (L p.1).simWire p.2) enc1 encUnary := by
      unfold SimLayout.simWire; fun_prop
    have hsd_u : ComputableInPolyTime (fun p : γ × ℕ => (L p.1).pSdagWire p.2) enc1 encUnary := by
      unfold SimLayout.pSdagWire; fun_prop
    have hup_u : ComputableInPolyTime (fun p : γ × ℕ => (L p.1).upWire p.2) enc1 encUnary := by
      unfold SimLayout.upWire; fun_prop
    have hph1 : ComputableInPolyTime
        (fun p : γ × ℕ =>
          [((true, (true, (L p.1).simWire p.2, [(L p.1).pSdagWire p.2])) : PhaseGateCode)])
        enc1 (encList encPhaseGateCode) :=
      ComputableInPolyTime.cons'
        ((ComputableInPolyTime.const true).prod (cpt_gate1 true hsim_u hsd_u))
        (ComputableInPolyTime.const [])
    have hch : ComputableInPolyTime
        (fun p : γ × ℕ =>
          condHadamardOneCodes ((L p.1).pHWire p.2) ((L p.1).simWire p.2) ((L p.1).upWire p.2))
        enc1 (encList encGateCode) := by
      unfold condHadamardOneCodes
      exact (hsw.listAppend'
        (ComputableInPolyTime.cons' (cpt_gate0 true hup_u)
          (ComputableInPolyTime.const []))).listAppend' hsw
    exact hph1.listAppend' ((ComputableInPolyTime.map
      ((ComputableInPolyTime.const false).prod
        (ComputableInPolyTime.id' (encIn := encGateCode)))).comp hch)
  -- 3. `coinHadamardCodes`
  have hcoin : ComputableInPolyTime (fun x => coinHadamardCodes (L x))
      enc (encList encGateCode) := by
    have hloop : ComputableInPolyTime
        (fun x => (List.range (L x).kPrec).map fun b => (true, (L x).rWire b, []))
        enc (encList encGateCode) :=
      ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hk)
        (cpt_gate0 true (by unfold SimLayout.rWire; fun_prop))
    have hcm : ComputableInPolyTime (fun x => (L x).cMixWire) enc encUnary := by
      unfold SimLayout.cMixWire; fun_prop
    unfold coinHadamardCodes
    exact hloop.listAppend'
      (ComputableInPolyTime.cons' (cpt_gate0 true hcm) (ComputableInPolyTime.const []))
  -- 4. `postClassicalCodes`
  have hpost : ComputableInPolyTime (fun x => postClassicalCodes (L x))
      enc (encList encGateCode) := by
    have hpar_loop : ComputableInPolyTime
        (fun x => (List.range (L x).n).map fun i =>
          (false, (L x).parWire, [(L x).pParWire i, (L x).simWire i]))
        enc (encList encGateCode) :=
      ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hn)
        (cpt_gate2 false (by unfold SimLayout.parWire; fun_prop)
          (by unfold SimLayout.pParWire; fun_prop) (by unfold SimLayout.simWire; fun_prop))
    have hcmp_loop : ComputableInPolyTime
        (fun x => (List.range (L x).kPrec).flatMap fun b => cmpStepCodes (L x) b)
        enc (encList encGateCode) := by
      refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hk) ?_
      have heq : ComputableInPolyTime (fun p : γ × ℕ => (L p.1).eqWire p.2) enc1 encUnary := by
        unfold SimLayout.eqWire; fun_prop
      have hr : ComputableInPolyTime (fun p : γ × ℕ => (L p.1).rWire p.2) enc1 encUnary := by
        unfold SimLayout.rWire; fun_prop
      have hm : ComputableInPolyTime (fun p : γ × ℕ => (L p.1).mBitWire p.2) enc1 encUnary := by
        unfold SimLayout.mBitWire; fun_prop
      have hlt : ComputableInPolyTime (fun p : γ × ℕ => (L p.1).ltWire p.2) enc1 encUnary := by
        unfold SimLayout.ltWire; fun_prop
      have hlt1 : ComputableInPolyTime (fun p : γ × ℕ => (L p.1).ltWire (p.2 + 1))
          enc1 encUnary := by
        unfold SimLayout.ltWire; fun_prop
      unfold cmpStepCodes
      exact ComputableInPolyTime.cons' (cpt_gate0 false heq)
        (ComputableInPolyTime.cons' (cpt_gate1 false heq hr)
        (ComputableInPolyTime.cons' (cpt_gate1 false heq hm)
        (ComputableInPolyTime.cons' (cpt_gate2 false hlt1 heq hlt)
        (ComputableInPolyTime.cons' (cpt_gate0 false hr)
        (ComputableInPolyTime.cons' (cpt_gate2 false hlt1 hr hm)
        (ComputableInPolyTime.cons' (cpt_gate0 false hr) (ComputableInPolyTime.const [])))))))
    have hpw : ComputableInPolyTime (fun x => (L x).parWire) enc encUnary := by
      unfold SimLayout.parWire; fun_prop
    have hsg : ComputableInPolyTime (fun x => (L x).signWire) enc encUnary := by
      unfold SimLayout.signWire; fun_prop
    have hmx : ComputableInPolyTime (fun x => (L x).mixWire) enc encUnary := by
      unfold SimLayout.mixWire; fun_prop
    have hcm : ComputableInPolyTime (fun x => (L x).cMixWire) enc encUnary := by
      unfold SimLayout.cMixWire; fun_prop
    have hltk : ComputableInPolyTime (fun x => (L x).ltWire (L x).kPrec) enc encUnary := by
      unfold SimLayout.ltWire; fun_prop
    have hans : ComputableInPolyTime (fun x => (L x).ansWire) enc encUnary := by
      unfold SimLayout.ansWire; fun_prop
    have hval : ComputableInPolyTime (fun x => (L x).validWire) enc encUnary := by
      unfold SimLayout.validWire; fun_prop
    have hsign : ComputableInPolyTime
        (fun x =>
          [((false, (L x).parWire, [(L x).signWire]) : GateCode), (false, (L x).parWire, [])])
        enc (encList encGateCode) :=
      ComputableInPolyTime.cons' (cpt_gate1 false hpw hsg)
        (ComputableInPolyTime.cons' (cpt_gate0 false hpw) (ComputableInPolyTime.const []))
    have htail : ComputableInPolyTime
        (fun x =>
          [ ((false, (L x).mixWire, [(L x).cMixWire, (L x).parWire]) : GateCode)
          , (false, (L x).cMixWire, [])
          , (false, (L x).mixWire, [(L x).cMixWire, (L x).ltWire (L x).kPrec])
          , (false, (L x).cMixWire, [])
          , (false, (L x).ansWire, [(L x).validWire, (L x).mixWire]) ])
        enc (encList encGateCode) :=
      ComputableInPolyTime.cons' (cpt_gate2 false hmx hcm hpw)
        (ComputableInPolyTime.cons' (cpt_gate0 false hcm)
        (ComputableInPolyTime.cons' (cpt_gate2 false hmx hcm hltk)
        (ComputableInPolyTime.cons' (cpt_gate0 false hcm)
        (ComputableInPolyTime.cons' (cpt_gate2 false hans hval hmx)
          (ComputableInPolyTime.const [])))))
    have hsw : ComputableInPolyTime (fun x => GateCode.swapCodes (L x).ansWire)
        enc (encList encGateCode) := by
      unfold GateCode.swapCodes GateCode.swapWireCodes
      exact ComputableInPolyTime.cons' (cpt_gate1 false (ComputableInPolyTime.const 0) hans)
        (ComputableInPolyTime.cons' (cpt_gate1 false hans (ComputableInPolyTime.const 0))
        (ComputableInPolyTime.cons' (cpt_gate1 false (ComputableInPolyTime.const 0) hans)
          (ComputableInPolyTime.const [])))
    unfold postClassicalCodes
    exact (((hpar_loop.listAppend' hsign).listAppend' hcmp_loop).listAppend' htail).listAppend' hsw
  have hwrap : ComputableInPolyTime (fun gs : List GateCode => gs.map fun g => (false, g))
      (encList encGateCode) (encList encPhaseGateCode) :=
    ComputableInPolyTime.map
      ((ComputableInPolyTime.const false).prod (ComputableInPolyTime.id' (encIn := encGateCode)))
  unfold qcmaSimPhaseCodes qcmaQuantumPhaseCodes
  exact (((hwrap.comp hsim).listAppend' hpauli).listAppend' (hwrap.comp hcoin)).listAppend'
    (hwrap.comp hpost)

end SimPolyTime

/-! ### Elementary gate coordinate semantics -/

private theorem eval_hadamard_ket {W t : ℕ} (ht : t < W) (x : Fin W → Bool) :
    Circuit.eval (Circuit.ofCodes W [(true, t, [])]) (ket x) =
      ∑ c : Bool, ((if x ⟨t, ht⟩ && c then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) •
        ket (Function.update x ⟨t, ht⟩ c) := by
  obtain ⟨pg, hpg⟩ := Option.isSome_iff_exists.mp
    (GateCode.isSome_toPlacedGate?_iff.mpr
      (show GateCode.WellFormed W (true, t, []) from ⟨ht, rfl⟩))
  simp only [Circuit.ofCodes, List.filterMap_cons, hpg, List.filterMap_nil, Circuit.eval_cons,
    Circuit.eval_nil]
  exact GateCode.eval_toPlacedGate_hadamard_ket hpg ht x

theorem eval_hadamard_apply {W t : ℕ} (ht : t < W) (ψ : Qubits W) (y : Fin W → Bool) :
    (Circuit.eval (Circuit.ofCodes W [(true, t, [])]) ψ).ofLp y =
      ∑ c : Bool, ((if c && y ⟨t, ht⟩ then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
        ψ.ofLp (Function.update y ⟨t, ht⟩ c) := by
  conv_lhs => rw [← sum_smul_ket ψ, map_sum]
  simp only [map_smul, eval_hadamard_ket ht, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul, ket_apply, Finset.mul_sum]
  have hinner (x : Fin W → Bool) :
      (∑ c : Bool, ψ.ofLp x * ((if x ⟨t, ht⟩ && c then -1 else 1) *
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * if y = Function.update x ⟨t, ht⟩ c then 1 else 0)) =
      if y = Function.update x ⟨t, ht⟩ (y ⟨t, ht⟩) then
        ((if x ⟨t, ht⟩ && y ⟨t, ht⟩ then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * ψ.ofLp x
      else 0 := by
    rw [Finset.sum_eq_single (y ⟨t, ht⟩)]
    · split_ifs <;> ring
    · intro c _ hc
      have hne : y ≠ Function.update x ⟨t, ht⟩ c := fun h =>
        hc ((by simpa using congrFun h ⟨t, ht⟩ : y ⟨t, ht⟩ = c).symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  have hsub : (Finset.univ.filter fun x : Fin W → Bool =>
      y = Function.update x ⟨t, ht⟩ (y ⟨t, ht⟩)) =
      {Function.update y ⟨t, ht⟩ true, Function.update y ⟨t, ht⟩ false} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hy
      cases hxt : x ⟨t, ht⟩
      · right; funext i; by_cases hi : i = ⟨t, ht⟩
        · subst hi; simp [hxt]
        · have := congrFun hy i; simpa [hi] using this.symm
      · left; funext i; by_cases hi : i = ⟨t, ht⟩
        · subst hi; simp [hxt]
        · have := congrFun hy i; simpa [hi] using this.symm
    · rintro (rfl | rfl) <;> simp
  rw [← Finset.sum_filter, hsub, Finset.sum_pair, Fintype.sum_bool]
  · simp [Function.update_self]
  · intro h; have := congrFun h ⟨t, ht⟩; simp at this

theorem eval_ctrlPhaseInv_apply {W t c : ℕ} (ht : t < W) (hc : c < W) (hne : c ≠ t)
    (ψ : Qubits W) (y : Fin W → Bool) :
    (Circuit.eval (Circuit.ofPhaseCodes W [(true, (true, t, [c]))]) ψ).ofLp y =
      (if y ⟨c, hc⟩ = true ∧ y ⟨t, ht⟩ = true then -Complex.I else 1) * ψ.ofLp y := by
  have hcond : c < W ∧ t < W ∧ c ≠ t := ⟨hc, ht, hne⟩
  let e : Fin 2 ↪ Fin W := ⟨![⟨c, hc⟩, ⟨t, ht⟩], by
    intro i j hij; fin_cases i <;> fin_cases j <;> first | rfl | (simp [Fin.ext_iff] at hij; omega)⟩
  have hto : PhaseGateCode.toPlacedGate? W (true, (true, t, [c])) =
      some (PlacedGate.ctrlPhase true e) := by
    simp [PhaseGateCode.toPlacedGate?, hcond, e]
  conv_lhs => rw [← sum_smul_ket ψ, map_sum]
  simp only [Circuit.ofPhaseCodes, List.filterMap_cons, hto, List.filterMap_nil, Circuit.eval_cons,
    Circuit.eval_nil, map_smul, PlacedGate.eval_ctrlPhase_ket, WithLp.ofLp_sum, Finset.sum_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
  rw [Finset.sum_eq_single y]
  · simp only [ite_true, mul_one, Fin.forall_fin_two, Bool.cond_true]
    have he0 : e 0 = ⟨c, hc⟩ := rfl
    have he1 : e 1 = ⟨t, ht⟩ := rfl
    rw [he0, he1, mul_comm]
  · intro x _ hx; simp [Ne.symm hx]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Any `PhaseGateCode` list whose non-phase gates never target wire `q` preserves the value of
wire `q` across the entire support of a state vector. -/
theorem eval_ofPhaseCodes_preserves_wire {W : ℕ} {q : Fin W} {b : Bool}
    {gs : List PhaseGateCode}
    (hwf : ∀ g ∈ gs, g.WellFormed W)
    (hno : ∀ g ∈ gs, g.1 = false → g.2.2.1 ≠ q.val)
    {ψ : Qubits W} (hψ : ∀ y, y q ≠ b → ψ.ofLp y = 0) :
    ∀ y, y q ≠ b → (Circuit.eval (Circuit.ofPhaseCodes W gs) ψ).ofLp y = 0 := by
  induction gs generalizing ψ with
  | nil => intro y hy; simp [Circuit.ofPhaseCodes, hψ y hy]
  | cons c gs ih =>
    rw [Circuit.ofPhaseCodes_cons, Circuit.eval_append]
    refine ih (fun g hg => hwf g (List.mem_cons_of_mem _ hg))
      (fun g hg => hno g (List.mem_cons_of_mem _ hg)) ?_
    have hc_wf := hwf c List.mem_cons_self
    match c, hc_wf with
    | (false, (false, t, cs)), hc_wf =>
      have hne : t ≠ q.val := hno _ List.mem_cons_self rfl
      have hcl : GateCode.IsClassical W [(false, t, cs)] := by
        intro g hg; obtain rfl := List.mem_singleton.mp hg; exact ⟨rfl, hc_wf⟩
      intro y hy
      rw [show [(false, (false, t, cs))] = [(false, t, cs)].map (fun g => (false, g)) from rfl,
        Circuit.ofPhaseCodes_map, Circuit.eval_ofCodes_apply hcl]
      apply hψ
      have hbit : GateCode.classicalStep (false, t, cs) y q = y q := by
        have h := GateCode.readBit_classicalStep (false, t, cs) y q.val
        simpa [readBit, q.isLt, hne.symm] using h
      change GateCode.classicalStep (false, t, cs) y q ≠ b
      rw [hbit]
      exact hy
    | (false, (true, t, cs)), hc_wf =>
      rcases hc_wf with ⟨ht, rfl⟩
      have hne : t ≠ q.val := hno _ List.mem_cons_self rfl
      intro y hy
      rw [show [(false, (true, t, []))] = [(true, t, [])].map (fun g => (false, g)) from rfl,
        Circuit.ofPhaseCodes_map, eval_hadamard_apply ht]
      refine Finset.sum_eq_zero fun c _ => ?_
      have hqne : q ≠ ⟨t, ht⟩ := fun h => hne (congrArg Fin.val h).symm
      rw [hψ _ (by simpa [Function.update_of_ne hqne] using hy), mul_zero]
    | (true, (inv, t, cs)), hc_wf =>
      obtain ⟨k, e, he, _⟩ := PhaseGateCode.exists_toPlacedGate?_eq_ctrlPhase hc_wf
      intro y hy
      have hdiag : (Circuit.eval (Circuit.ofPhaseCodes W [(true, (inv, t, cs))]) ψ).ofLp y =
          (if ∀ i, y (e i) = true then (bif inv then -Complex.I else Complex.I) else 1) *
            ψ.ofLp y := by
        conv_lhs => rw [← sum_smul_ket ψ, map_sum]
        simp only [Circuit.ofPhaseCodes, List.filterMap_cons, he, List.filterMap_nil,
          Circuit.eval_cons, Circuit.eval_nil, map_smul, PlacedGate.eval_ctrlPhase_ket,
          WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          ket_apply]
        rw [Finset.sum_eq_single y]
        · simp [mul_comm]
        · intro x _ hx; simp [Ne.symm hx]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hdiag, hψ y hy, mul_zero]

theorem qcmaQuantumPhaseCodes_targets_range {L : SimLayout} (_hL : L.Valid)
    {g : PhaseGateCode} (hg : g ∈ qcmaQuantumPhaseCodes L) (hfalse : g.1 = false) :
    L.workBase ≤ g.2.2.1 ∧ g.2.2.1 < L.parWire := by
  simp only [qcmaQuantumPhaseCodes, List.mem_append, List.mem_map] at hg
  rcases hg with (⟨g', hg', rfl⟩ | hg) | ⟨g', hg', rfl⟩
  · obtain ⟨s, hs, hg'⟩ := List.mem_flatMap.mp hg'
    have hs' : s < L.n := List.mem_range.mp hs
    rcases List.mem_append.mp hg' with hg' | hg'
    · simp only [simClassicalSlotCodes, computeCtlCodes, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false, List.mem_map, List.mem_range] at hg'
      rcases hg' with ((((((((rfl | rfl) | ⟨i, hi, rfl⟩) |
        ((rfl | rfl) | ⟨i, hi, rfl⟩)) | rfl) | ⟨i, hi, rfl⟩) | rfl) |
        ((rfl | rfl) | ⟨i, hi, rfl⟩)) | ((rfl | rfl) | ⟨i, hi, rfl⟩)) <;>
        (dsimp only [SimLayout.ctl1Wire, SimLayout.ctl2Wire, SimLayout.tgtActWire,
          SimLayout.simWire, SimLayout.parWire]; omega)
    · simp only [simHadamardSlotCodes, condHadamardLoopCodes, List.mem_append,
        List.mem_flatMap, List.mem_range, cswapCodes, List.mem_cons,
        List.not_mem_nil, or_false] at hg'
      rcases hg' with (⟨i, hi, rfl | rfl | rfl⟩ | rfl) | ⟨i, hi, rfl | rfl | rfl⟩ <;>
        (dsimp only [SimLayout.simWire, SimLayout.uhWire, SimLayout.parWire]; omega)
  · obtain ⟨i, hi, hg⟩ := List.mem_flatMap.mp hg
    have hi' : i < L.n := List.mem_range.mp hi
    simp only [List.mem_append, List.mem_singleton, List.mem_map] at hg
    rcases hg with rfl | ⟨g', hg', rfl⟩
    · simp at hfalse
    · simp only [condHadamardOneCodes, cswapCodes, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hg'
      rcases hg' with ((rfl | rfl | rfl) | rfl) | (rfl | rfl | rfl) <;>
        (dsimp only [SimLayout.simWire, SimLayout.upWire, SimLayout.parWire]; omega)
  · simp only [coinHadamardCodes, List.mem_append, List.mem_map, List.mem_range,
      List.mem_singleton] at hg'
    rcases hg' with ⟨b, hb, rfl⟩ | rfl <;>
      (dsimp only [SimLayout.rWire, SimLayout.cMixWire, SimLayout.parWire]; omega)

/-! ### Classical post-processing exact semantics -/

/-- Natural number encoded in little-endian binary by `f : Fin k → Bool`. -/
@[expose] def natOfBits {k : ℕ} (f : Fin k → Bool) : ℕ :=
  ∑ b : Fin k, if f b then 2 ^ b.val else 0

private theorem natOfBits_lt {k : ℕ} (f : Fin k → Bool) : natOfBits f < 2 ^ k := by
  induction k with
  | zero => simp [natOfBits]
  | succ k ih =>
    unfold natOfBits
    rw [Fin.sum_univ_castSucc]
    have hlt := ih (fun b : Fin k => f b.castSucc)
    unfold natOfBits at hlt
    dsimp only at hlt
    simp only [Fin.val_castSucc, Fin.val_last, pow_succ]
    split_ifs <;> omega

/-- Little-endian binary representation is a bijection `(Fin k → Bool) ≃ Fin (2 ^ k)`. -/
def natOfBitsEquiv (k : ℕ) : (Fin k → Bool) ≃ Fin (2 ^ k) where
  toFun f := ⟨natOfBits f, natOfBits_lt f⟩
  invFun m b := m.val.testBit b.val
  left_inv f := by
    induction k with
    | zero => funext b; exact Fin.elim0 b
    | succ k ih =>
      funext b
      have hsplit : natOfBits f =
          natOfBits (fun j : Fin k => f j.castSucc) + if f (Fin.last k) then 2 ^ k else 0 := by
        unfold natOfBits; rw [Fin.sum_univ_castSucc]; rfl
      refine Fin.lastCases ?_ (fun j => ?_) b
      · dsimp only
        rw [hsplit]
        have hlt := natOfBits_lt (fun j : Fin k => f j.castSucc)
        cases hlast : f (Fin.last k)
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
          exact Nat.testBit_lt_two_pow hlt
        · simp only [↓reduceIte, Fin.val_last]
          rw [Nat.testBit_eq_decide_div_mod_eq,
            Nat.add_div_right _ (Nat.pos_of_ne_zero (by positivity)), Nat.div_eq_of_lt hlt]
          simp
      · dsimp only
        rw [hsplit]
        cases hlast : f (Fin.last k)
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
          exact congrFun (ih (fun i => f i.castSucc)) j
        · simp only [↓reduceIte]
          have hpow : 2 ^ k = 2 ^ j.val * 2 ^ (k - j.val) := by
            rw [← pow_add]; congr 1; omega
          have hbit : (natOfBits (fun i : Fin k => f i.castSucc) + 2 ^ k).testBit j.val =
              (natOfBits (fun i : Fin k => f i.castSucc)).testBit j.val := by
            rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hpow,
              Nat.add_mul_div_left _ _ (by positivity)]
            have hge : 1 ≤ k - j.val := by omega
            have heven : 2 ^ (k - j.val) % 2 = 0 := by
              rw [show k - j.val = (k - j.val - 1) + 1 by omega, pow_succ]
              omega
            simp [Nat.add_mod, heven]
          simp only [Fin.val_castSucc]
          rw [hbit]
          exact congrFun (ih (fun i => f i.castSucc)) j
  right_inv m := by
    apply Fin.ext
    dsimp only
    induction k with
    | zero =>
      have hm := m.isLt; simp only [pow_zero] at hm; simp [natOfBits]
    | succ k ih =>
      unfold natOfBits
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      have hdiv : m.val % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
      have hih := ih ⟨m.val % 2 ^ k, hdiv⟩
      unfold natOfBits at hih
      have hbits (j : Fin k) : m.val.testBit j.val = (m.val % 2 ^ k).testBit j.val := by
        rw [Nat.testBit_mod_two_pow]; simp [j.isLt]
      have hsum : (∑ j : Fin k, if m.val.testBit j.val then 2 ^ j.val else 0) = m.val % 2 ^ k := by
        simpa only [hbits] using hih
      rw [hsum]
      have hq : m.val / 2 ^ k < 2 := by
        have hm : m.val < 2 ^ k * 2 := by simpa only [pow_succ] using m.isLt
        exact Nat.div_lt_of_lt_mul (by linarith)
      have htb : m.val.testBit k = decide (m.val / 2 ^ k = 1) := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have : m.val / 2 ^ k % 2 = m.val / 2 ^ k := Nat.mod_eq_of_lt hq
        rw [this]
      rw [htb]
      have hdm : 2 ^ k * (m.val / 2 ^ k) + m.val % 2 ^ k = m.val := Nat.div_add_mod m.val (2 ^ k)
      have hcases : m.val / 2 ^ k = 0 ∨ m.val / 2 ^ k = 1 := by
        cases h : m.val / 2 ^ k with
        | zero => exact Or.inl rfl
        | succ a =>
          cases a with
          | zero => exact Or.inr rfl
          | succ b => rw [h] at hq; omega
      rcases hcases with h0 | h1
      · simp only [h0, mul_zero, zero_add] at hdm; simp [h0, hdm]
      · simp only [h1, mul_one] at hdm
        simp only [h1, decide_true, ↓reduceIte]
        exact (Nat.add_comm _ _).trans hdm

/-- Little-endian binary representation of `M < 2 ^ k` recovers `M`. -/
theorem natOfBits_testBit {k M : ℕ} (hM : M < 2 ^ k) :
    natOfBits (fun b : Fin k => M.testBit b.val) = M :=
  congrArg Fin.val ((natOfBitsEquiv k).apply_symm_apply ⟨M, hM⟩)

@[simp] theorem natOfBitsEquiv_apply_val {k : ℕ} (f : Fin k → Bool) :
    (natOfBitsEquiv k f).val = natOfBits f := by rfl

/-- XOR parity of `{i < n | pPar i ∧ z i}`. -/
@[expose] def boolParity (n : ℕ) (pPar z : ℕ → Bool) : Bool :=
  (List.range n).foldl (fun acc i => acc ^^ (pPar i && z i)) false

@[simp] theorem boolParity_zero (pPar z : ℕ → Bool) : boolParity 0 pPar z = false := by rfl

theorem boolParity_succ (n : ℕ) (pPar z : ℕ → Bool) :
    boolParity (n + 1) pPar z = (boolParity n pPar z ^^ (pPar n && z n)) := by
  simp [boolParity, List.range_succ]

theorem classicalRun_postClassicalCodes_zero {L : SimLayout} (hL : L.Valid)
    (x : Fin L.width → Bool)
    (hzero : ∀ q, L.parWire ≤ q → q < L.width → readBit x q = false) :
    readBit (GateCode.classicalRun (postClassicalCodes L) x) 0 =
      (readBit x L.validWire &&
        if readBit x L.cMixWire then
          !(boolParity L.n (fun i => readBit x (L.pParWire i))
              (fun i => readBit x (L.simWire i)) ^^ readBit x L.signWire)
        else
          decide (natOfBits (fun b : Fin L.kPrec => readBit x (L.rWire b.val)) <
            natOfBits (fun b : Fin L.kPrec => readBit x (L.mBitWire b.val)))) := by
  have hL' : L.flagBase + (2 + 3 * L.n + L.kPrec + L.n * (4 * L.n + 2)) ≤ L.workBase := hL
  -- Step 1: Parity loop on `parWire`.
  let gsPar := (List.range L.n).map fun i => (false, L.parWire, [L.pParWire i, L.simWire i])
  let x1 := GateCode.classicalRun gsPar x
  have hx1_all : ∀ k ≤ L.n, ∀ q,
      readBit (GateCode.classicalRun
        ((List.range k).map fun i => (false, L.parWire, [L.pParWire i, L.simWire i])) x) q =
      if q = L.parWire then
        boolParity k (fun i => readBit x (L.pParWire i))
          (fun i => readBit x (L.simWire i))
      else readBit x q := by
    intro k hk
    induction k with
    | zero =>
      intro q
      simp only [List.range_zero, List.map_nil, GateCode.classicalRun_nil, boolParity,
        List.foldl_nil]
      split_ifs with hq
      · subst hq
        exact hzero L.parWire le_rfl (by unfold SimLayout.parWire SimLayout.width numSimWork; omega)
      · rfl
    | succ k ih =>
      intro q
      rw [List.range_succ, List.map_append, List.map_singleton, GateCode.classicalRun_append,
        GateCode.classicalRun_cons, GateCode.classicalRun_nil, GateCode.readBit_classicalStep]
      have hih := ih (by omega)
      have hpp_ne : L.pParWire k ≠ L.parWire := by
        unfold SimLayout.pParWire SimLayout.parWire; omega
      have hsm_ne : L.simWire k ≠ L.parWire := by
        unfold SimLayout.simWire SimLayout.parWire; omega
      have hpw_lt : L.parWire < L.width := by
        unfold SimLayout.parWire SimLayout.width numSimWork; omega
      simp only [GateCode.target_mk, GateCode.controls_mk, List.all_cons, List.all_nil,
        Bool.and_true, hih, hpp_ne, hsm_ne, ↓reduceIte, hpw_lt, and_true, boolParity_succ]
      by_cases hq : q = L.parWire
      · subst hq; simp
      · simp [hq]
  have hx1 (q : ℕ) : readBit x1 q =
      if q = L.parWire then
        boolParity L.n (fun i => readBit x (L.pParWire i))
          (fun i => readBit x (L.simWire i))
      else readBit x q := hx1_all L.n le_rfl q
  -- Step 2: Sign XOR and NOT on `parWire`.
  let gsSign : List GateCode := [(false, L.parWire, [L.signWire]), (false, L.parWire, [])]
  let x2 := GateCode.classicalRun gsSign x1
  have hx2 (q : ℕ) : readBit x2 q =
      if q = L.parWire then
        !(boolParity L.n (fun i => readBit x (L.pParWire i))
            (fun i => readBit x (L.simWire i)) ^^ readBit x L.signWire)
      else readBit x q := by
    have hsg_ne : L.signWire ≠ L.parWire := by unfold SimLayout.signWire SimLayout.parWire; omega
    have hpw_lt : L.parWire < L.width := by
      unfold SimLayout.parWire SimLayout.width numSimWork; omega
    simp only [x2, gsSign, GateCode.classicalRun_cons, GateCode.classicalRun_nil,
      GateCode.readBit_classicalStep, GateCode.target_mk, GateCode.controls_mk, List.all_cons,
      List.all_nil, Bool.and_true, hx1, hsg_ne, ↓reduceIte, hpw_lt, and_true]
    by_cases hq : q = L.parWire
    · subst hq; simp
    · simp [hq]
  -- Step 3: Comparator loop computing `ltWire b` for `natPref r b < natPref m b`.
  let natPref (f : ℕ → Bool) (k : ℕ) : ℕ :=
    ∑ b : Fin k, if f b.val then 2 ^ b.val else 0
  have hnatPref_succ (f : ℕ → Bool) (k : ℕ) :
      natPref f (k + 1) = natPref f k + if f k then 2 ^ k else 0 := by
    unfold natPref; rw [Fin.sum_univ_castSucc]; rfl
  have hnatPref_lt (f : ℕ → Bool) (k : ℕ) : natPref f k < 2 ^ k := by
    simpa [natPref, natOfBits] using natOfBits_lt (fun b : Fin k => f b.val)
  let gsCmp := (List.range L.kPrec).flatMap fun b => cmpStepCodes L b
  let x3 := GateCode.classicalRun gsCmp x2
  have hcmp_all : ∀ k ≤ L.kPrec,
      readBit (GateCode.classicalRun
        ((List.range k).flatMap fun b => cmpStepCodes L b) x2) (L.ltWire k) =
        decide (natPref (fun b => readBit x (L.rWire b)) k <
          natPref (fun b => readBit x (L.mBitWire b)) k) ∧
      (∀ q, (q < L.ltWire 1 ∨ L.eqWire k ≤ q ∨ (L.ltWire (k + 1) ≤ q ∧ q < L.eqWire 0)) →
        readBit (GateCode.classicalRun
          ((List.range k).flatMap fun b => cmpStepCodes L b) x2) q = readBit x2 q) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨?_, fun q _ => rfl⟩
      simp only [List.range_zero, List.flatMap_nil, GateCode.classicalRun_nil, natPref,
        Finset.univ_eq_empty, Finset.sum_empty, lt_self_iff_false, decide_false]
      rw [hx2, ite_eq_right (by unfold SimLayout.ltWire SimLayout.parWire; omega)]
      exact hzero (L.ltWire 0) (by unfold SimLayout.ltWire SimLayout.parWire; omega)
        (by unfold SimLayout.ltWire SimLayout.width numSimWork; omega)
    | succ k ih =>
      obtain ⟨ih_lt, ih_rest⟩ := ih (by omega)
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
        GateCode.classicalRun_append]
      set y := GateCode.classicalRun ((List.range k).flatMap fun b => cmpStepCodes L b) x2
      have hy_r : readBit y (L.rWire k) = readBit x (L.rWire k) := by
        rw [ih_rest (L.rWire k) (Or.inl (by unfold SimLayout.rWire SimLayout.ltWire; omega)),
          hx2, ite_eq_right (by unfold SimLayout.rWire SimLayout.parWire; omega)]
      have hy_m : readBit y (L.mBitWire k) = readBit x (L.mBitWire k) := by
        rw [ih_rest (L.mBitWire k) (Or.inl (by unfold SimLayout.mBitWire SimLayout.ltWire; omega)),
          hx2, ite_eq_right (by unfold SimLayout.mBitWire SimLayout.parWire; omega)]
      have hy_eq : readBit y (L.eqWire k) = false := by
        rw [ih_rest (L.eqWire k) (Or.inr (Or.inl (by unfold SimLayout.eqWire; omega))),
          hx2, ite_eq_right (by unfold SimLayout.eqWire SimLayout.parWire; omega)]
        exact hzero (L.eqWire k) (by unfold SimLayout.eqWire SimLayout.parWire; omega)
          (by unfold SimLayout.eqWire SimLayout.width numSimWork; omega)
      have hy_lt1 : readBit y (L.ltWire (k + 1)) = false := by
        rw [ih_rest (L.ltWire (k + 1))
            (Or.inr (Or.inr ⟨by unfold SimLayout.ltWire; omega,
              by unfold SimLayout.ltWire SimLayout.eqWire; omega⟩)),
          hx2, ite_eq_right (by unfold SimLayout.ltWire SimLayout.parWire; omega)]
        exact hzero (L.ltWire (k + 1)) (by unfold SimLayout.ltWire SimLayout.parWire; omega)
          (by unfold SimLayout.ltWire SimLayout.width numSimWork; omega)
      have hstep_all (q : ℕ) :
          readBit (GateCode.classicalRun (cmpStepCodes L k) y) q =
          if q = L.ltWire (k + 1) then
            ((!(readBit x (L.rWire k) ^^ readBit x (L.mBitWire k)) &&
                readBit y (L.ltWire k)) ^^
              (!readBit x (L.rWire k) && readBit x (L.mBitWire k)))
          else if q = L.eqWire k then
            !(readBit x (L.rWire k) ^^ readBit x (L.mBitWire k))
          else readBit y q := by
        have hlt_eq : L.eqWire k < L.width := by
          unfold SimLayout.eqWire SimLayout.width numSimWork; omega
        have hlt_lt1 : L.ltWire (k + 1) < L.width := by
          unfold SimLayout.ltWire SimLayout.width numSimWork; omega
        have hlt_r : L.rWire k < L.width := by
          unfold SimLayout.rWire SimLayout.width numSimWork; omega
        have hne1 : L.rWire k ≠ L.eqWire k := by unfold SimLayout.rWire SimLayout.eqWire; omega
        have hne2 : L.mBitWire k ≠ L.eqWire k := by
          unfold SimLayout.mBitWire SimLayout.eqWire; omega
        have hne3 : L.ltWire k ≠ L.eqWire k := by unfold SimLayout.ltWire SimLayout.eqWire; omega
        have hne4 : L.eqWire k ≠ L.ltWire (k + 1) := by
          unfold SimLayout.eqWire SimLayout.ltWire; omega
        have hne5 : L.rWire k ≠ L.ltWire (k + 1) := by
          unfold SimLayout.rWire SimLayout.ltWire; omega
        have hne6 : L.mBitWire k ≠ L.ltWire (k + 1) := by
          unfold SimLayout.mBitWire SimLayout.ltWire; omega
        have hne7 : L.mBitWire k ≠ L.rWire k := by unfold SimLayout.mBitWire SimLayout.rWire; omega
        have hne8 : L.ltWire (k + 1) ≠ L.rWire k := hne5.symm
        have hne9 : L.eqWire k ≠ L.rWire k := hne1.symm
        simp only [cmpStepCodes, GateCode.classicalRun_cons, GateCode.classicalRun_nil,
          GateCode.readBit_classicalStep, GateCode.target_mk, GateCode.controls_mk, List.all_cons,
          List.all_nil, Bool.and_true, hlt_eq, hlt_lt1, hlt_r, and_true, hne1, hne2, hne3,
          hne5, hne6, hne7, hy_r, hy_m, hy_eq]
        by_cases h1 : q = L.ltWire (k + 1)
        · subst h1
          simp only [hne5.symm, hne4.symm, hy_lt1, ite_true, ite_false]
          cases readBit x (L.rWire k) <;> cases readBit x (L.mBitWire k) <;>
            cases readBit y (L.ltWire k) <;> rfl
        · by_cases h2 : q = L.eqWire k
          · subst h2
            simp only [hne1.symm, hne4, hy_eq, ite_true, ite_false]
            cases readBit x (L.rWire k) <;> cases readBit x (L.mBitWire k) <;> rfl
          · by_cases h3 : q = L.rWire k
            · subst h3
              simp [hne1, hne5, hy_r]
            · simp [h1, h2, h3]
      constructor
      · rw [hstep_all (L.ltWire (k + 1)), ite_eq_left rfl, ih_lt]
        rw [hnatPref_succ (fun b => readBit x (L.rWire b)) k,
          hnatPref_succ (fun b => readBit x (L.mBitWire b)) k]
        have hlt_r := hnatPref_lt (fun b => readBit x (L.rWire b)) k
        have hlt_m := hnatPref_lt (fun b => readBit x (L.mBitWire b)) k
        cases hr : readBit x (L.rWire k) <;> cases hm : readBit x (L.mBitWire k)
        · simp
        · simp only [Bool.false_xor, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
            add_zero]
          have : natPref (fun b => readBit x (L.rWire b)) k <
              natPref (fun b => readBit x (L.mBitWire b)) k + 2 ^ k := by omega
          simp [this]
        · simp only [Bool.true_xor, Bool.not_true, Bool.false_and, ↓reduceIte,
            Bool.false_eq_true, add_zero]
          have : ¬(natPref (fun b => readBit x (L.rWire b)) k + 2 ^ k <
              natPref (fun b => readBit x (L.mBitWire b)) k) := by omega
          simp [this]
        · simp
      · intro q hq
        have hq1 : q ≠ L.ltWire (k + 1) := by
          dsimp only [SimLayout.ltWire, SimLayout.eqWire] at hq ⊢; omega
        have hq2 : q ≠ L.eqWire k := by
          dsimp only [SimLayout.ltWire, SimLayout.eqWire] at hq ⊢; omega
        rw [hstep_all q, ite_eq_right hq1, ite_eq_right hq2]
        refine ih_rest q ?_
        dsimp only [SimLayout.ltWire, SimLayout.eqWire] at hq ⊢
        omega
  obtain ⟨hx3_lt, hx3_rest⟩ := hcmp_all L.kPrec le_rfl
  change readBit x3 (L.ltWire L.kPrec) = _ at hx3_lt
  -- Step 4: Mix (`mix := if cMix then par else lt[kPrec]`), gate by `valid`, and swap `ans` to `0`.
  let gsTail : List GateCode :=
    [ (false, L.mixWire, [L.cMixWire, L.parWire])
    , (false, L.cMixWire, [])
    , (false, L.mixWire, [L.cMixWire, L.ltWire L.kPrec])
    , (false, L.cMixWire, [])
    , (false, L.ansWire, [L.validWire, L.mixWire]) ]
  have hsplit : postClassicalCodes L =
      ((gsPar ++ gsSign) ++ gsCmp) ++ (gsTail ++ GateCode.swapCodes L.ansWire) := by
    simp only [postClassicalCodes, gsPar, gsSign, gsCmp, gsTail, List.append_assoc]
  rw [hsplit, GateCode.classicalRun_append, GateCode.classicalRun_append,
    GateCode.classicalRun_append, GateCode.classicalRun_append,
    GateCode.readBit_classicalRun_swapCodes L.ansWire_pos L.ansWire_lt_width]
  change readBit (GateCode.classicalRun gsTail x3) L.ansWire = _
  have hx3_par : readBit x3 L.parWire =
      !(boolParity L.n (fun i => readBit x (L.pParWire i))
          (fun i => readBit x (L.simWire i)) ^^ readBit x L.signWire) := by
    rw [hx3_rest L.parWire (Or.inl (by unfold SimLayout.parWire SimLayout.ltWire; omega)),
      hx2, ite_eq_left rfl]
  have hx3_cmix : readBit x3 L.cMixWire = readBit x L.cMixWire := by
    rw [hx3_rest L.cMixWire (Or.inl (by unfold SimLayout.cMixWire SimLayout.ltWire; omega)),
      hx2, ite_eq_right (by unfold SimLayout.cMixWire SimLayout.parWire; omega)]
  have hx3_val : readBit x3 L.validWire = readBit x L.validWire := by
    rw [hx3_rest L.validWire (Or.inl (by unfold SimLayout.validWire SimLayout.ltWire; omega)),
      hx2, ite_eq_right (by unfold SimLayout.validWire SimLayout.parWire; omega)]
  have hx3_mix : readBit x3 L.mixWire = false := by
    rw [hx3_rest L.mixWire (Or.inr (Or.inl (by unfold SimLayout.mixWire SimLayout.eqWire; omega))),
      hx2, ite_eq_right (by unfold SimLayout.mixWire SimLayout.parWire; omega)]
    exact hzero L.mixWire (by unfold SimLayout.mixWire SimLayout.parWire; omega)
      (by unfold SimLayout.mixWire SimLayout.width numSimWork; omega)
  have hx3_ans : readBit x3 L.ansWire = false := by
    rw [hx3_rest L.ansWire (Or.inr (Or.inl (by unfold SimLayout.ansWire SimLayout.eqWire; omega))),
      hx2, ite_eq_right (by unfold SimLayout.ansWire SimLayout.parWire; omega)]
    exact hzero L.ansWire (by unfold SimLayout.ansWire SimLayout.parWire; omega) L.ansWire_lt_width
  have hlt_mix : L.mixWire < L.width := by
    unfold SimLayout.mixWire SimLayout.width numSimWork; omega
  have hlt_cm : L.cMixWire < L.width := by
    unfold SimLayout.cMixWire SimLayout.width numSimWork; omega
  have hne_cm_mx : L.cMixWire ≠ L.mixWire := by unfold SimLayout.cMixWire SimLayout.mixWire; omega
  have hne_lt_cm : L.ltWire L.kPrec ≠ L.cMixWire := by
    unfold SimLayout.ltWire SimLayout.cMixWire; omega
  have hne_lt_mx : L.ltWire L.kPrec ≠ L.mixWire := by
    unfold SimLayout.ltWire SimLayout.mixWire; omega
  have hne_val_cm : L.validWire ≠ L.cMixWire := by
    unfold SimLayout.validWire SimLayout.cMixWire; omega
  have hne_val_mx : L.validWire ≠ L.mixWire := by
    unfold SimLayout.validWire SimLayout.mixWire; omega
  have hne_ans_cm : L.ansWire ≠ L.cMixWire := by unfold SimLayout.ansWire SimLayout.cMixWire; omega
  have hne_ans_mx : L.ansWire ≠ L.mixWire := by unfold SimLayout.ansWire SimLayout.mixWire; omega
  simp only [gsTail, GateCode.classicalRun_cons, GateCode.classicalRun_nil,
    GateCode.readBit_classicalStep, GateCode.target_mk, GateCode.controls_mk, List.all_cons,
    List.all_nil, Bool.and_true, hlt_mix, hlt_cm, L.ansWire_lt_width, and_true, hne_cm_mx,
    hne_lt_cm, hne_lt_mx, hne_val_cm, hne_val_mx, hne_ans_cm, hne_ans_mx,
    hne_cm_mx.symm, hx3_par, hx3_cmix, hx3_val, hx3_mix, hx3_ans, hx3_lt, Bool.false_xor]
  cases readBit x L.cMixWire <;> simp [natPref, natOfBits]

end Papers.arxiv_2606_19545
