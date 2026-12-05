module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nader H. Bshouty, "Sublinear Time
   Algorithms for Abelian Group Property Testing", arXiv:2606.23162,
   https://arxiv.org/abs/2606.23162. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23162.GeneratorsPSBSGS
public import Papers.arxiv_2606_23162.GeneratorsPSExtend
public import Papers.arxiv_2606_23162.GeneratorsPSMember
public import Papers.arxiv_2606_23162.GeneratorsPSRadix
public import Papers.arxiv_2606_23162.GeneratorsPSSplitBox
public import Papers.arxiv_2606_23162.GeneratorsPSSplitBoxLeft
public import Papers.arxiv_2606_23162.HandleOracle
public import Papers.arxiv_2606_23162.MonomialGroupAlgo
public import Papers.arxiv_2606_23162.OracleModel
public import Papers.arxiv_2606_23162.RAMSupport
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sublinear `Random-Generators` Program and Universal Magma-Independent Bounds

Defines the shared BSGS generator-discovery RAM phase (`genBSGSPhaseProg`), the size-oblivious
PS-model doubling program (`randomGeneratorsPS : PSIterProgram`), and the fixed-size FS-model
wrapper (`randomGeneratorsFSProg n : RAMStmt`) for Bshouty's `Random-Generators` algorithm
(`Lemma \ref{AlgGabelian21}`, `main.tex:206-218`).

Proves universal, magma-independent worst-case support step/query bounds and structural
`ProbOracleComp.IsQueryBounded` guarantees across every possible oracle response (not only abelian
groups), ensuring Algorithm 2 (`TestersTwoSided.lean`) never exceeds `Õ(√n)` queries or RAM steps
even on arbitrary non-group magmas.

## Main definitions

* `genBSGSSampleBody`, `genBSGSStageBody`, `genBSGSPhaseProg`: shared BSGS generator-discovery
  phase using `.oracleSample` and `.oracleMul`.
* `randomGeneratorsPSInit`, `randomGeneratorsPSAdvance`, `randomGeneratorsPSPhase`,
  `randomGeneratorsPS`: size-oblivious doubling `PSIterProgram` (`B = 2^p`, `p = 1, 2, …`).
* `randomGeneratorsFSInit`, `randomGeneratorsFSProg`: single-phase FS-model `RAMStmt` with
  `B = Nat.sqrt n + 1`.
* `psPhaseStar`, `stageStepBound`, `stageQueryBound`, `genPhaseStepBound`, `genPhaseQueryBound`,
  `psPhaseStepBound`, `psPhaseQueryBound`, `psCumStepBound`, `psCumQueryBound`,
  `fsGenStepBound`, `fsGenQueryBound`.

## Main results

* `genBSGSPhaseProg_compileFS_support_bounds`, `genBSGSPhaseProg_compilePS_support_bounds`.
* `randomGeneratorsPS_run_support_bounds`, `randomGeneratorsPS_run_isQueryBounded`,
  `randomGeneratorsPS_run_transcriptBounded`.
* `randomGeneratorsFSProg_support_bounds`, `randomGeneratorsFSProg_isQueryBounded`.
* `psCumQueryBound_le_tildeSqrt`, `psCumStepBound_le_tildeSqrt`,
  `fsGenQueryBound_le_tildeSqrt`, `fsGenStepBound_le_tildeSqrt`.
-/

public section

namespace Papers.arxiv_2606_23162

open Cslib

/-! ### Program Definitions -/

/-- One sample-loop iteration: if no element outside `H` has been found yet, draw a random handle
into `regCand`, test membership in `H` via `memberHProg`, and flag `regFoundNew := 1` if outside
`H`. -/
@[expose]
def genBSGSSampleBody : RAMStmt :=
  .ite (.eq (.reg regFoundNew) (.const 0))
    (ramSeq
      [ .oracleSample regCand,
        memberHProg regCand,
        .ite (.eq (.reg regMemFound) (.const 0))
          (.assign regFoundNew (.const 1))
          .skip ])
    .skip

/-- One stage of `genBSGSPhaseProg`: if neither finished (`regDone = 0`) nor aborted
(`regGotId = 1`), build the balanced split-box for `H`, draw up to `regSamples` uniform elements to
search for `x ∉ H`, and either declare `regDone := 1` or extend `H` via `bsgsOrderRelProg`. -/
@[expose]
def genBSGSStageBody : RAMStmt :=
  .ite (.eq (.reg regDone) (.const 0))
    (.ite (.eq (.reg regGotId) (.const 1))
      (ramSeq
        [ buildSplitBoxProg,
          .assign regFoundNew (.const 0),
          forUpProg regSampleIdx regSampleLim (.reg regSamples) genBSGSSampleBody,
          .ite (.eq (.reg regFoundNew) (.const 0))
            (.assign regDone (.const 1))
            bsgsOrderRelProg ])
      .skip)
    .skip

/-- Core BSGS generator-discovery phase program (shared between PS-model and FS-model):
initializes `H = {1}`, discovers the identity handle via `bsgsIdProg`, runs up to `regStageLim`
subgroup-extension stages, and upon `regDone = 1` packs `arrLFlat` into `arrL` and sets
`regN := regHSize`. -/
@[expose]
def genBSGSPhaseProg : RAMStmt :=
  ramSeq
    [ .assign regT (.const 0),
      .assign regHSize (.const 1),
      .assign regDone (.const 0),
      .oracleSample regCand,
      bsgsIdProg regCand,
      .ite (.eq (.reg regGotId) (.const 1))
        (forUpProg regStageIdx regStageLim (.reg regStageLim) genBSGSStageBody)
        .skip,
      .ite (.eq (.reg regDone) (.const 1))
        (ramSeq
          [ packLFlatToLProg,
            .assign regN (.reg regHSize) ])
        .skip ]

/-- One-time initialization for the size-oblivious PS-model doubling schedule (`p = 1`, `B = 2`,
`bitsB = 2`, `B² = 4`, `bitsB2 = 3`, `stageLim = 3`, `samples = 10`, `done = 0`). -/
@[expose]
def randomGeneratorsPSInit : RAMStmt :=
  ramSeq
    [ .assign regPhase (.const 1),
      .assign regPSB (.const 2),
      .assign regBitsB (.const 2),
      .assign regB2 (.const 4),
      .assign regBitsB2 (.const 3),
      .assign regStageLim (.const 3),
      .assign regSamples (.const 10),
      .assign regDone (.const 0) ]

/-- Pure-RAM phase-parameter doubling update executed when a phase ends with `regDone = 0`. -/
@[expose]
def randomGeneratorsPSAdvance : RAMStmt :=
  ramSeq
    [ .assign regPhase (.add (.reg regPhase) (.const 1)),
      .assign regPSB (.mul (.reg regPSB) (.const 2)),
      .assign regBitsB (.add (.reg regBitsB) (.const 1)),
      .assign regB2 (.mul (.reg regB2) (.const 4)),
      .assign regBitsB2 (.add (.reg regBitsB2) (.const 2)),
      .assign regStageLim (.add (.reg regStageLim) (.const 2)),
      .assign regSamples (.add (.reg regSamples) (.const 2)) ]

/-- One phase of `randomGeneratorsPS`: run `genBSGSPhaseProg`, and if `regDone = 0` advance
`B ↦ 2B` for the next phase. -/
@[expose]
def randomGeneratorsPSPhase : RAMStmt :=
  ramSeq
    [ genBSGSPhaseProg,
      .ite (.eq (.reg regDone) (.const 0))
        randomGeneratorsPSAdvance
        .skip ]

/-- Size-oblivious PS-model `Random-Generators` algorithm (`Lemma \ref{AlgGabelian21}`, PS part).
Independent of `|G|`; halts by phase `psPhaseStar |G|` with probability `≥ 11 / 12` in `Õ(√|G|)`
queries and RAM steps. -/
@[expose]
def randomGeneratorsPS : PSIterProgram where
  init := randomGeneratorsPSInit
  phase := randomGeneratorsPSPhase
  doneReg := regDone

/-- Pure-RAM parameter setup for the single-phase FS-model `Random-Generators` wrapper on size `n`.
Sets `B = Nat.sqrt n + 1`, `bitsB = Nat.log 2 B + 1`, `B² = B * B`, `bitsB2 = 2 * bitsB`,
`stageLim = bitsB2`, `samples = bitsB2 + 8`. -/
@[expose]
def randomGeneratorsFSInit (n : ℕ) : RAMStmt :=
  let B := Nat.sqrt n + 1
  let bitsB := Nat.log 2 B + 1
  let bitsB2 := 2 * bitsB
  ramSeq
    [ .assign regPSB (.const B),
      .assign regBitsB (.const bitsB),
      .assign regB2 (.const (B * B)),
      .assign regBitsB2 (.const bitsB2),
      .assign regStageLim (.const bitsB2),
      .assign regSamples (.const (bitsB2 + 8)) ]

/-- Single-phase FS-model `Random-Generators` RAM program on known size `n ≥ 1`. Runs in worst-case
`Õ(√n)` queries and RAM steps on every magma `(Fin n, op)`, and succeeds with probability
`≥ 11 / 12` on every abelian group of size `n`. -/
@[expose]
def randomGeneratorsFSProg (n : ℕ) : RAMStmt :=
  ramSeq [ randomGeneratorsFSInit n, genBSGSPhaseProg ]

/-! ### Explicit Complexity Bounds -/

/-- Halting phase index `p*(n) = Nat.log 2 (Nat.sqrt n + 1) + 1` for the PS doubling schedule. -/
@[expose]
def psPhaseStar (n : ℕ) : ℕ :=
  Nat.log 2 (Nat.sqrt n + 1) + 1

/-- `psPhaseStar n` is always at least `1`. -/
theorem psPhaseStar_pos (n : ℕ) : 1 ≤ psPhaseStar n := Nat.succ_le_succ (Nat.zero_le _)

/-- Characterization of `genBSGSSampleBody`. -/
theorem genBSGSSampleBody_eq :
    genBSGSSampleBody =
      .ite (.eq (.reg regFoundNew) (.const 0)) (ramSeq [.oracleSample regCand, memberHProg regCand,
        .ite (.eq (.reg regMemFound) (.const 0)) (.assign regFoundNew (.const 1)) .skip]) .skip :=
  rfl

/-- Characterization of `genBSGSStageBody`. -/
theorem genBSGSStageBody_eq :
    genBSGSStageBody =
      .ite (.eq (.reg regDone) (.const 0)) (.ite (.eq (.reg regGotId) (.const 1))
        (ramSeq [buildSplitBoxProg, .assign regFoundNew (.const 0),
          forUpProg regSampleIdx regSampleLim (.reg regSamples) genBSGSSampleBody,
          .ite (.eq (.reg regFoundNew) (.const 0)) (.assign regDone (.const 1)) bsgsOrderRelProg])
        .skip) .skip := rfl

/-- Characterization of `genBSGSPhaseProg`. -/
theorem genBSGSPhaseProg_eq :
    genBSGSPhaseProg =
      ramSeq [.assign regT (.const 0), .assign regHSize (.const 1), .assign regDone (.const 0),
        .oracleSample regCand, bsgsIdProg regCand, .ite (.eq (.reg regGotId) (.const 1))
          (forUpProg regStageIdx regStageLim (.reg regStageLim) genBSGSStageBody) .skip,
        .ite (.eq (.reg regDone) (.const 1)) (ramSeq [packLFlatToLProg,
          .assign regN (.reg regHSize)]) .skip] := rfl

/-- Characterization of `randomGeneratorsPSInit`. -/
theorem randomGeneratorsPSInit_eq :
    randomGeneratorsPSInit =
      ramSeq [.assign regPhase (.const 1), .assign regPSB (.const 2), .assign regBitsB (.const 2),
        .assign regB2 (.const 4), .assign regBitsB2 (.const 3), .assign regStageLim (.const 3),
        .assign regSamples (.const 10), .assign regDone (.const 0)] := rfl

/-- Characterization of `randomGeneratorsPSAdvance`. -/
theorem randomGeneratorsPSAdvance_eq :
    randomGeneratorsPSAdvance =
      ramSeq [.assign regPhase (.add (.reg regPhase) (.const 1)),
        .assign regPSB (.mul (.reg regPSB) (.const 2)),
        .assign regBitsB (.add (.reg regBitsB) (.const 1)),
        .assign regB2 (.mul (.reg regB2) (.const 4)),
        .assign regBitsB2 (.add (.reg regBitsB2) (.const 2)),
        .assign regStageLim (.add (.reg regStageLim) (.const 2)),
        .assign regSamples (.add (.reg regSamples) (.const 2))] := rfl

/-- Characterization of `randomGeneratorsPSPhase`. -/
theorem randomGeneratorsPSPhase_eq :
    randomGeneratorsPSPhase =
      ramSeq [genBSGSPhaseProg, .ite (.eq (.reg regDone) (.const 0)) randomGeneratorsPSAdvance
        .skip] := rfl

/-- Initializer field of `randomGeneratorsPS`. -/
theorem randomGeneratorsPS_init : randomGeneratorsPS.init = randomGeneratorsPSInit := rfl

/-- Phase body field of `randomGeneratorsPS`. -/
theorem randomGeneratorsPS_phase : randomGeneratorsPS.phase = randomGeneratorsPSPhase := rfl

/-- Termination register field of `randomGeneratorsPS`. -/
theorem randomGeneratorsPS_doneReg : randomGeneratorsPS.doneReg = regDone := rfl

/-- Characterization of `randomGeneratorsFSInit`. -/
theorem randomGeneratorsFSInit_eq (n : ℕ) :
    randomGeneratorsFSInit n =
      let B := Nat.sqrt n + 1; let bitsB := Nat.log 2 B + 1; let bitsB2 := 2 * bitsB
      ramSeq [.assign regPSB (.const B), .assign regBitsB (.const bitsB),
        .assign regB2 (.const (B * B)), .assign regBitsB2 (.const bitsB2),
        .assign regStageLim (.const bitsB2), .assign regSamples (.const (bitsB2 + 8))] := rfl

/-- Characterization of `randomGeneratorsFSProg`. -/
theorem randomGeneratorsFSProg_eq (n : ℕ) :
    randomGeneratorsFSProg n = ramSeq [randomGeneratorsFSInit n, genBSGSPhaseProg] := rfl

/-- Worst-case step bound for one stage of `genBSGSPhaseProg`. -/
@[expose]
def stageStepBound (B bitsB bits2 samples : ℕ) : ℕ :=
  ((bitsB + 2) * (240 * B + 320) + 35 * bits2 * bits2 + 300 * bits2 + 200 * B + 420) +
  samples * ((2 * B + 2) * (35 * (bitsB + 2) + 72) + 32 * bits2 + 147) +
  ((bits2 + 1) * ((2 * B + 2) * (35 * (bitsB + 2) + 72) + 90 * bits2 + 220) +
    bitsB * (160 * B + 100) + 160 * B + 60 * bits2 + 200) + 50

/-- Worst-case query bound for one stage of `genBSGSPhaseProg`. -/
@[expose]
def stageQueryBound (B bits2 samples : ℕ) : ℕ :=
  (4 * B + 2 * bits2 * bits2 + 4 * bits2 + 4) +
  samples * (2 * B + 2) +
  ((bits2 + 1) * (2 * B + 2 * bits2 + 1) + 2 * B)

/-- Worst-case RAM step bound for one execution of `genBSGSPhaseProg`. -/
@[expose]
def genPhaseStepBound (B bitsB bits2 stageLim samples : ℕ) : ℕ :=
  bitsB * (160 * B + 100) + 120 * B + 40 * bits2 + 220 +
  stageLim * (stageStepBound B bitsB bits2 samples + 7) +
  35 * bits2 * bits2 + 30 * bits2 + 100

/-- Worst-case query bound for one execution of `genBSGSPhaseProg`. -/
@[expose]
def genPhaseQueryBound (B bits2 stageLim samples : ℕ) : ℕ :=
  2 * B + 2 * bits2 + 1 + stageLim * stageQueryBound B bits2 samples

/-- Worst-case step bound for phase `p` (`p ≥ 1`) of `randomGeneratorsPS`. -/
@[expose]
def psPhaseStepBound (p : ℕ) : ℕ :=
  genPhaseStepBound (2 ^ p) (p + 1) (2 * p + 1) (2 * p + 1) (2 * p + 8) + 40

/-- Worst-case query bound for phase `p` (`p ≥ 1`) of `randomGeneratorsPS`. -/
@[expose]
def psPhaseQueryBound (p : ℕ) : ℕ :=
  genPhaseQueryBound (2 ^ p) (2 * p + 1) (2 * p + 1) (2 * p + 8)

/-- Cumulative worst-case RAM step bound for `randomGeneratorsPS.run maxPhases`. -/
@[expose]
def psCumStepBound (maxPhases : ℕ) : ℕ :=
  30 + ∑ j ∈ Finset.range maxPhases, (psPhaseStepBound (j + 1) + 1)

/-- Cumulative worst-case query bound for `randomGeneratorsPS.run maxPhases`. -/
@[expose]
def psCumQueryBound (maxPhases : ℕ) : ℕ :=
  ∑ j ∈ Finset.range maxPhases, psPhaseQueryBound (j + 1)

/-- Worst-case RAM step bound for `randomGeneratorsFSProg n`. -/
@[expose]
def fsGenStepBound (n : ℕ) : ℕ :=
  let B := Nat.sqrt n + 1
  let bitsB := Nat.log 2 B + 1
  let bits2 := 2 * bitsB
  genPhaseStepBound B bitsB bits2 bits2 (bits2 + 8) + 20

/-- Worst-case FS query bound for `randomGeneratorsFSProg n`. -/
@[expose]
def fsGenQueryBound (n : ℕ) : ℕ :=
  let B := Nat.sqrt n + 1
  let bitsB := Nat.log 2 B + 1
  let bits2 := 2 * bitsB
  genPhaseQueryBound B bits2 bits2 (bits2 + 8)

/-! ### Universal Magma-Independent Bounds for `genBSGSPhaseProg` -/

private theorem packLFlatToLProg_bounds (s₀ : RAMState) :
    let res := packLFlatToLProg.execPure s₀
    (∀ a, a ≠ arrL → res.1.arrs a = s₀.arrs a) ∧
    (∀ r < 125, res.1.regs r = s₀.regs r) ∧
    res.2 ≤ 35 * s₀.regs regT * s₀.regs regT + 25 * s₀.regs regT + 10 := by
  let t := s₀.regs regT
  let K : Fin t → ℕ := fun i => s₀.arrs arrK i.val
  let L : Fin t → Fin t → ℕ := fun i j =>
    if j < i then s₀.arrs arrLFlat (i.val * s₀.regs regBitsB2 + j.val) else 0
  have hP := packLFlatToLProg_spec (t := t) (K := K) (L := L)
    (fun i j hij => by simp [L, not_lt.mpr hij]) s₀ rfl (fun _ => rfl)
    (fun i j hij => by simp [L, hij])
  exact ⟨hP.2.1, hP.2.2.1, hP.2.2.2⟩

private theorem splitBoxArith_of_eq {s s' : RAMState} (hA : SplitBoxArith s)
    (hK : s'.arrs arrK = s.arrs arrK) (hSLK : s'.arrs arrSLK = s.arrs arrSLK)
    (hR : ∀ x, x = regT ∨ (80 ≤ x ∧ x ≤ 84) ∨ (100 ≤ x ∧ x ≤ 107) → s'.regs x = s.regs x) :
    SplitBoxArith s' :=
  { arith :=
      { hB1 := by rw [hR regPSB (Or.inr (Or.inl (by decide)))]; exact hA.arith.hB1
        hBbits := by
          rw [hR regPSB (Or.inr (Or.inl (by decide))), hR regBitsB (Or.inr (Or.inl (by decide)))]
          exact hA.arith.hBbits
        hB2 := by
          rw [hR regB2 (Or.inr (Or.inl (by decide))), hR regPSB (Or.inr (Or.inl (by decide)))]
          exact hA.arith.hB2
        hB2bits := by
          rw [hR regB2 (Or.inr (Or.inl (by decide))), hR regBitsB2 (Or.inr (Or.inl (by decide)))]
          exact hA.arith.hB2bits
        hK2 := fun i hi => by rw [hR regT (Or.inl rfl)] at hi; rw [hK]; exact hA.arith.hK2 i hi
        hHSize := by
          rw [hR regHSize (Or.inr (Or.inl (by decide))), hR regT (Or.inl rfl), hK]
          exact hA.arith.hHSize
        hHle := by
          rw [hR regHSize (Or.inr (Or.inl (by decide))), hR regB2 (Or.inr (Or.inl (by decide)))]
          exact hA.arith.hHle
        ht_lt := by
          rw [hR regT (Or.inl rfl), hR regBitsB2 (Or.inr (Or.inl (by decide)))]
          exact hA.arith.ht_lt }
    hLenL_pos := by rw [hR regLenL (Or.inr (Or.inr (by decide)))]; exact hA.hLenL_pos
    hLenL_lt := by
      rw [hR regLenL (Or.inr (Or.inr (by decide))), hR regPSB (Or.inr (Or.inl (by decide)))]
      exact hA.hLenL_lt
    hLenR_pos := by rw [hR regLenR (Or.inr (Or.inr (by decide)))]; exact hA.hLenR_pos
    hLenR_lt := by
      rw [hR regLenR (Or.inr (Or.inr (by decide))), hR regPSB (Or.inr (Or.inl (by decide)))]
      exact hA.hLenR_lt
    hBitsL_le := by
      rw [hR regBitsL (Or.inr (Or.inr (by decide))), hR regBitsB (Or.inr (Or.inl (by decide)))]
      exact hA.hBitsL_le
    hLenL_bits := by
      rw [hR regLenL (Or.inr (Or.inr (by decide))), hR regBitsL (Or.inr (Or.inr (by decide)))]
      exact hA.hLenL_bits
    hZero := fun h => by
      rw [hR regT (Or.inl rfl)] at h
      rw [hR regLenL (Or.inr (Or.inr (by decide))), hR regLenR (Or.inr (Or.inr (by decide))),
        hR regBitsL (Or.inr (Or.inr (by decide)))]; exact hA.hZero h
    hSplitIdx := fun h => by
      rw [hR regT (Or.inl rfl)] at h
      rw [hR regSplitIdx (Or.inr (Or.inr (by decide))), hR regT (Or.inl rfl)]
      exact hA.hSplitIdx h
    hPrefL := fun h => by
      rw [hR regT (Or.inl rfl)] at h
      rw [hR regPrefL (Or.inr (Or.inr (by decide))),
        hR regSplitIdx (Or.inr (Or.inr (by decide))), hK]; exact hA.hPrefL h
    hSplitD := fun h => by
      rw [hR regT (Or.inl rfl)] at h
      rw [hR regSplitD (Or.inr (Or.inr (by decide))),
        hR regSplitIdx (Or.inr (Or.inr (by decide))), hK]; exact hA.hSplitD h
    hSplitQ := fun h => by
      rw [hR regT (Or.inl rfl)] at h
      rw [hR regSplitQ (Or.inr (Or.inr (by decide))), hR regSplitD (Or.inr (Or.inr (by decide))),
        hR regSplitIdx (Or.inr (Or.inr (by decide))), hK]; exact hA.hSplitQ h
    hLenL_eq := fun h => by
      rw [hR regT (Or.inl rfl)] at h
      rw [hR regLenL (Or.inr (Or.inr (by decide))), hR regPrefL (Or.inr (Or.inr (by decide))),
        hR regSplitD (Or.inr (Or.inr (by decide)))]; exact hA.hLenL_eq h
    hLenR_eq := fun h => by
      rw [hR regT (Or.inl rfl)] at h
      rw [hR regLenR (Or.inr (Or.inr (by decide))), hR regSplitQ (Or.inr (Or.inr (by decide))),
        hR regT (Or.inl rfl), hR regSplitIdx (Or.inr (Or.inr (by decide))), hK]
      exact hA.hLenR_eq h
    hSortedL := fun i j hij hj => by
      rw [hR regLenL (Or.inr (Or.inr (by decide)))] at hj; rw [hSLK]; exact hA.hSortedL i j hij hj }

private theorem splitBoxArith_setReg_lt97 {s : RAMState} (hA : SplitBoxArith s) {r v : ℕ}
    (hr : r ≠ regT ∧ ¬ (80 ≤ r ∧ r ≤ 84) ∧ ¬ (100 ≤ r ∧ r ≤ 107)) :
    SplitBoxArith (s.setReg r v) :=
  splitBoxArith_of_eq hA (congrFun (RAMState.setReg_arrs _ _ _) arrK)
    (congrFun (RAMState.setReg_arrs _ _ _) arrSLK) fun x hx =>
    RAMState.setReg_regs_ne _ (fun h => by subst h; rcases hx with h1 | h2 | h3 <;> omega) _

private theorem splitBoxArith_of_memberH {s s' : RAMState} (hA : SplitBoxArith s)
    (hArr : ∀ a, a ≠ arrPSCoord → s'.arrs a = s.arrs a)
    (hReg : ∀ r, (r < 97 ∨ (100 ≤ r ∧ r < 110) ∨ 130 ≤ r) → s'.regs r = s.regs r) :
    SplitBoxArith s' :=
  splitBoxArith_of_eq hA (hArr arrK (by decide)) (hArr arrSLK (by decide)) fun x hx =>
    hReg x (by
      rcases hx with rfl | ⟨_, _⟩ | ⟨_, _⟩
      · exact Or.inl (by decide)
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (by omega)))

/-- Outer phase parameters preserved across `genBSGSPhaseProg`. -/
private def phaseParamReg (r : ℕ) : Prop :=
  r = regPSB ∨ r = regBitsB ∨ r = regB2 ∨ r = regBitsB2 ∨
  r = regPhase ∨ r = regSamples ∨ r = regStageLim

private theorem genBSGSSampleBody_support_bounds (M : RAMSupportModel) (s₀ : RAMState)
    (hA : SplitBoxArith s₀) {res : RAMState × ℕ × ℕ} (hres : M.mem genBSGSSampleBody s₀ res) :
    let B := s₀.regs regPSB
    let bitsB := s₀.regs regBitsB
    let bits2 := s₀.regs regBitsB2
    SplitBoxArith res.1 ∧
    (∀ r, r < 97 → r ≠ regFoundNew → r ≠ regCand → res.1.regs r = s₀.regs r) ∧
    res.2.1 ≤ (2 * B + 2) * (35 * (bitsB + 2) + 72) + 32 * bits2 + 140 ∧
    res.2.2 ≤ 2 * B + 2 := by
  set B := s₀.regs regPSB
  set bitsB := s₀.regs regBitsB
  set bits2 := s₀.regs regBitsB2
  have hsq := M.hsq
  rcases M.of_ite _ _ _ _ _ hres with ⟨_, st, c, q, hBody, rfl⟩ | ⟨_, st, c, q, hSkip, rfl⟩
  · obtain ⟨s1, c1, q1, st2, c2, q2, h1, h2, hEq⟩ := M.of_seq _ _ _ _ hBody
    simp only [Prod.mk.injEq] at hEq; obtain ⟨rfl, rfl, rfl⟩ := hEq
    obtain ⟨v, h1Eq⟩ := M.of_sample _ _ _ h1
    simp only [Prod.mk.injEq] at h1Eq; obtain ⟨rfl, rfl, rfl⟩ := h1Eq
    have hs1A : SplitBoxArith (s₀.setReg regCand v) :=
      splitBoxArith_setReg_lt97 hA (by decide)
    obtain ⟨s2, c2a, q2a, s3, c3, q3, h2a, h3, hEq2⟩ := M.of_seq _ _ _ _ h2
    simp only [Prod.mk.injEq] at hEq2; obtain ⟨rfl, rfl, rfl⟩ := hEq2
    obtain ⟨tM, htM⟩ := M.of_detFS (memberHProg_isDetFS regCand) _ _ h2a
    have hMB := memberHProg_bounds tapeHandleOracle (regZ := regCand) (Or.inl (by decide))
      (s₀.setReg regCand v) tM hs1A
    rw [htM] at hMB; dsimp only at hMB
    obtain ⟨_, h2Arr, h2Reg, hc2, hq2⟩ := hMB
    have hs1B : (s₀.setReg regCand v).regs regPSB = B := RAMState.setReg_regs_ne _ (by decide) _
    have hs1Bi : (s₀.setReg regCand v).regs regBitsB = bitsB :=
      RAMState.setReg_regs_ne _ (by decide) _
    have hs1Bi2 : (s₀.setReg regCand v).regs regBitsB2 = bits2 :=
      RAMState.setReg_regs_ne _ (by decide) _
    rw [hs1B, hs1Bi, hs1Bi2] at hc2; rw [hs1B] at hq2
    have hs2A : SplitBoxArith s2 := splitBoxArith_of_memberH hs1A h2Arr h2Reg
    have hcost0 : (RAMExpr.eq (.reg regFoundNew) (.const 0)).cost = 3 := rfl
    rcases M.of_ite _ _ _ _ _ h3 with ⟨_, s3', c3', q3', hAss, hEq3⟩ | ⟨_, s3', c3', q3', hSk, hEq3⟩
    · simp only [Prod.mk.injEq] at hEq3; obtain ⟨rfl, rfl, rfl⟩ := hEq3
      obtain ⟨tA, htA⟩ := M.of_detFS (p := .assign regFoundNew (.const 1)) trivial s2 _ hAss
      simp only [execDetH_assign, RAMExpr.eval_const, RAMExpr.cost_const, Prod.mk.injEq] at htA
      obtain ⟨rfl, _, rfl, rfl⟩ := htA
      have hcost1 : (RAMExpr.eq (.reg regMemFound) (.const 0)).cost = 3 := rfl
      refine ⟨splitBoxArith_setReg_lt97 hs2A (by decide),
        fun r hr hF hC => by
          rw [RAMState.setReg_regs_ne _ hF, h2Reg r (Or.inl hr), RAMState.setReg_regs_ne _ hC],
        by dsimp only [B, bitsB, bits2] at hc2 ⊢; omega, by dsimp only; omega⟩
    · simp only [Prod.mk.injEq] at hEq3; obtain ⟨rfl, rfl, rfl⟩ := hEq3
      obtain ⟨tS, htS⟩ := M.of_detFS (p := .skip) trivial s2 _ hSk
      simp only [execDetH_skip, Prod.mk.injEq] at htS
      obtain ⟨rfl, _, rfl, rfl⟩ := htS
      have hcost1 : (RAMExpr.eq (.reg regMemFound) (.const 0)).cost = 3 := rfl
      refine ⟨hs2A,
        fun r hr _ hC => (h2Reg r (Or.inl hr)).trans (RAMState.setReg_regs_ne _ hC _),
        by dsimp only [B, bitsB, bits2] at hc2 ⊢; omega, by dsimp only; omega⟩
  · obtain ⟨tS, htS⟩ := M.of_detFS (p := .skip) trivial s₀ _ hSkip
    simp only [execDetH_skip, Prod.mk.injEq] at htS
    obtain ⟨rfl, _, rfl, rfl⟩ := htS
    have hcost0 : (RAMExpr.eq (.reg regFoundNew) (.const 0)).cost = 3 := rfl
    exact ⟨hA, fun _ _ _ _ => rfl, by dsimp only; omega, Nat.zero_le _⟩

private theorem genBSGSStageBody_support_bounds (M : RAMSupportModel) (s₀ : RAMState)
    (hA : GenPSArith s₀) {res : RAMState × ℕ × ℕ} (hres : M.mem genBSGSStageBody s₀ res) :
    let B := s₀.regs regPSB
    let bitsB := s₀.regs regBitsB
    let bits2 := s₀.regs regBitsB2
    let samples := s₀.regs regSamples
    GenPSArith res.1 ∧
    (∀ r, (r = regN ∨ r = regId ∨ phaseParamReg r ∨ r = regStageIdx) → res.1.regs r = s₀.regs r) ∧
    res.2.1 ≤ stageStepBound B bitsB bits2 samples ∧
    res.2.2 ≤ stageQueryBound B bits2 samples := by
  set B := s₀.regs regPSB
  set bitsB := s₀.regs regBitsB
  set bits2 := s₀.regs regBitsB2
  set samples := s₀.regs regSamples
  have hP97 : ∀ r, (r = regN ∨ r = regId ∨ phaseParamReg r ∨ r = regStageIdx) →
      r < 97 ∧ r ≠ regFoundNew ∧ r ≠ regCand ∧ r ≠ regSampleIdx ∧ r ≠ regSampleLim ∧
      r ≠ regDone := by
    intro r hr
    rcases hr with rfl | rfl | (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;> decide
  have hPExt : ∀ r, (r = regN ∨ r = regId ∨ phaseParamReg r ∨ r = regStageIdx) →
      r = regN ∨ r = regId ∨ (80 ≤ r ∧ r ≤ 94 ∧ r ≠ regHSize) := by
    intro r hr
    rcases hr with rfl | rfl | (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;> decide
  rcases M.of_ite _ _ _ _ _ hres with ⟨_, st1, c1, q1, hIte2, rfl⟩ | ⟨_, st1, c1, q1, hSk1, rfl⟩
  · rcases M.of_ite _ _ _ _ _ hIte2 with ⟨_, st2, c2, q2, hSeq, hEqI2⟩ |
        ⟨_, st2, c2, q2, hSk2, hEqI2⟩
    · simp only [Prod.mk.injEq] at hEqI2; obtain ⟨rfl, rfl, rfl⟩ := hEqI2
      obtain ⟨s1, cB, qB, st3, c3, q3, hSBm, hSeq2, hEq⟩ := M.of_seq _ _ _ _ hSeq
      simp only [Prod.mk.injEq] at hEq; obtain ⟨rfl, rfl, rfl⟩ := hEq
      obtain ⟨tSB, htSB⟩ := M.of_detFS buildSplitBoxProg_isDetFS s₀ _ hSBm
      have hSB := buildSplitBoxProg_bounds tapeHandleOracle s₀ tSB hA
      rw [htSB] at hSB; dsimp only at hSB
      obtain ⟨hs1SB, _, h1Reg, hcB, hqB⟩ := hSB
      obtain ⟨s2, cF, qF, st4, c4, q4, hFm, hSeq3, hEq2⟩ := M.of_seq _ _ _ _ hSeq2
      simp only [Prod.mk.injEq] at hEq2; obtain ⟨rfl, rfl, rfl⟩ := hEq2
      obtain ⟨tF, htF⟩ := M.of_detFS (p := .assign regFoundNew (.const 0)) trivial s1 _ hFm
      simp only [execDetH_assign, RAMExpr.eval_const, RAMExpr.cost_const, Prod.mk.injEq] at htF
      obtain ⟨rfl, _, rfl, rfl⟩ := htF
      have hs2SB : SplitBoxArith (s1.setReg regFoundNew 0) :=
        splitBoxArith_setReg_lt97 hs1SB (by decide)
      obtain ⟨s3, cL, qL, s4, c4a, q4a, hLm, hEndm, hEq3⟩ := M.of_seq _ _ _ _ hSeq3
      simp only [Prod.mk.injEq] at hEq3; obtain ⟨rfl, rfl, rfl⟩ := hEq3
      let LInv (_ : ℕ) (u : RAMState) : Prop :=
        SplitBoxArith u ∧
        (∀ r, (r = regN ∨ r = regId ∨ phaseParamReg r ∨ r = regStageIdx) → u.regs r = s₀.regs r)
      have hSamples2 : RAMExpr.eval (s1.setReg regFoundNew 0) (.reg regSamples) = samples := by
        simp only [RAMExpr.eval_reg,
          RAMState.setReg_regs_ne _ (by decide : regSamples ≠ regFoundNew)]
        exact h1Reg regSamples (by decide)
      have hLoop := M.of_forUp (by decide : regSampleIdx ≠ regSampleLim) (.reg regSamples)
        genBSGSSampleBody (s1.setReg regFoundNew 0) LInv
        ((2 * B + 2) * (35 * (bitsB + 2) + 72) + 32 * bits2 + 140) (2 * B + 2)
        ⟨splitBoxArith_setReg_lt97 (splitBoxArith_setReg_lt97 hs2SB (by decide)) (by decide),
         fun r hr => by
           have hp := hP97 r hr
           rw [RAMState.setReg_regs_ne _ hp.2.2.2.1, RAMState.setReg_regs_ne _ hp.2.2.2.2.1,
             RAMState.setReg_regs_ne _ hp.2.1, h1Reg r (by omega)]⟩
        (fun i u r _ hI hL ⟨huSB, huReg⟩ hr => by
          have hBnd := genBSGSSampleBody_support_bounds M u huSB hr
          have huB : u.regs regPSB = B := huReg regPSB (Or.inr (Or.inr (Or.inl (Or.inl rfl))))
          have huBi : u.regs regBitsB = bitsB :=
            huReg regBitsB (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl rfl)))))
          have huBi2 : u.regs regBitsB2 = bits2 :=
            huReg regBitsB2 (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
          rw [huB, huBi, huBi2] at hBnd
          refine ⟨(hBnd.2.1 regSampleIdx (by decide) (by decide) (by decide)).trans hI,
            (hBnd.2.1 regSampleLim (by decide) (by decide) (by decide)).trans hL,
            ⟨splitBoxArith_setReg_lt97 hBnd.1 (by decide), fun x hx => by
               have hp := hP97 x hx
               rw [RAMState.setReg_regs_ne _ hp.2.2.2.1,
                 hBnd.2.1 x hp.1 hp.2.1 hp.2.2.1, huReg x hx]⟩,
            hBnd.2.2.1, hBnd.2.2.2⟩)
        hLm
      rw [hSamples2] at hLoop
      obtain ⟨_, _, ⟨hs3SB, hs3Reg⟩, hcL, hqL⟩ := hLoop
      have hs3B : s3.regs regPSB = B := hs3Reg regPSB (Or.inr (Or.inr (Or.inl (Or.inl rfl))))
      have hs3Bi : s3.regs regBitsB = bitsB :=
        hs3Reg regBitsB (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl rfl)))))
      have hs3Bi2 : s3.regs regBitsB2 = bits2 :=
        hs3Reg regBitsB2 (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      have hc0 : (RAMExpr.eq (.reg regDone) (.const 0)).cost = 3 := rfl
      have hc1 : (RAMExpr.eq (.reg regGotId) (.const 1)).cost = 3 := rfl
      have hc2 : (RAMExpr.eq (.reg regFoundNew) (.const 0)).cost = 3 := rfl
      have hcS : (RAMExpr.reg regSamples).cost = 1 := rfl
      have hcL' : cL ≤ 9 + samples *
          ((2 * B + 2) * (35 * (bitsB + 2) + 72) + 32 * bits2 + 147) := by
        rw [hcS] at hcL; exact hcL
      rcases M.of_ite _ _ _ _ _ hEndm with ⟨_, s4', c4', q4', hDone, hEq4⟩ |
          ⟨_, s4', c4', q4', hExtm, hEq4⟩
      · simp only [Prod.mk.injEq] at hEq4; obtain ⟨rfl, rfl, rfl⟩ := hEq4
        obtain ⟨tD, htD⟩ := M.of_detFS (p := .assign regDone (.const 1)) trivial s3 _ hDone
        simp only [execDetH_assign, RAMExpr.eval_const, RAMExpr.cost_const, Prod.mk.injEq] at htD
        obtain ⟨rfl, _, rfl, rfl⟩ := htD
        refine ⟨(splitBoxArith_setReg_lt97 hs3SB (by decide)).arith,
          fun r hr => by
            rw [RAMState.setReg_regs_ne _ (hP97 r hr).2.2.2.2.2, hs3Reg r hr],
          ?_, ?_⟩
        · dsimp only [stageStepBound, B, bitsB, bits2, samples] at hcB hcL' ⊢; omega
        · dsimp only [stageQueryBound, B, bits2, samples] at hqB hqL ⊢; omega
      · simp only [Prod.mk.injEq] at hEq4; obtain ⟨rfl, rfl, rfl⟩ := hEq4
        obtain ⟨tE, htE⟩ := M.of_detFS bsgsOrderRelProg_isDetFS s3 _ hExtm
        have hEB := bsgsOrderRelProg_bounds tapeHandleOracle s3 tE hs3SB
        rw [htE] at hEB; dsimp only at hEB
        obtain ⟨hs4A, hs4Reg, hcE, hqE⟩ := hEB
        rw [hs3B, hs3Bi, hs3Bi2] at hcE; rw [hs3B, hs3Bi2] at hqE
        refine ⟨hs4A, fun r hr => (hs4Reg r (hPExt r hr)).trans (hs3Reg r hr), ?_, ?_⟩
        · dsimp only [stageStepBound, B, bitsB, bits2, samples] at hcB hcL' hcE ⊢; omega
        · dsimp only [stageQueryBound, B, bits2, samples] at hqB hqL hqE ⊢; omega
    · simp only [Prod.mk.injEq] at hEqI2; obtain ⟨rfl, rfl, rfl⟩ := hEqI2
      obtain ⟨tS, htS⟩ := M.of_detFS (p := .skip) trivial s₀ _ hSk2
      simp only [execDetH_skip, Prod.mk.injEq] at htS; obtain ⟨rfl, _, rfl, rfl⟩ := htS
      have hc0 : (RAMExpr.eq (.reg regDone) (.const 0)).cost = 3 := rfl
      have hc1 : (RAMExpr.eq (.reg regGotId) (.const 1)).cost = 3 := rfl
      exact ⟨hA, fun _ _ => rfl, by dsimp only [stageStepBound]; omega, Nat.zero_le _⟩
  · obtain ⟨tS, htS⟩ := M.of_detFS (p := .skip) trivial s₀ _ hSk1
    simp only [execDetH_skip, Prod.mk.injEq] at htS; obtain ⟨rfl, _, rfl, rfl⟩ := htS
    have hc0 : (RAMExpr.eq (.reg regDone) (.const 0)).cost = 3 := rfl
    exact ⟨hA, fun _ _ => rfl, by dsimp only [stageStepBound]; omega, Nat.zero_le _⟩

private theorem genBSGSPhaseProg_support_bounds (M : RAMSupportModel) (s₀ : RAMState)
    (hB1 : 1 ≤ s₀.regs regPSB) (hBbits : s₀.regs regPSB < 2 ^ s₀.regs regBitsB)
    (hB2 : s₀.regs regB2 = s₀.regs regPSB * s₀.regs regPSB)
    (hB2bits : s₀.regs regB2 < 2 ^ s₀.regs regBitsB2)
    (hBi2pos : 1 ≤ s₀.regs regBitsB2)
    {res : RAMState × ℕ × ℕ} (hres : M.mem genBSGSPhaseProg s₀ res) :
    let B := s₀.regs regPSB
    let bitsB := s₀.regs regBitsB
    let bits2 := s₀.regs regBitsB2
    let stageLim := s₀.regs regStageLim
    let samples := s₀.regs regSamples
    GenPSArith res.1 ∧
    (∀ r, phaseParamReg r → res.1.regs r = s₀.regs r) ∧
    (res.1.regs regDone = 1 → res.1.regs regN = res.1.regs regHSize) ∧
    res.2.1 ≤ genPhaseStepBound B bitsB bits2 stageLim samples ∧
    res.2.2 ≤ genPhaseQueryBound B bits2 stageLim samples := by
  set B := s₀.regs regPSB
  set bitsB := s₀.regs regBitsB
  set bits2 := s₀.regs regBitsB2
  set stageLim := s₀.regs regStageLim
  set samples := s₀.regs regSamples
  have hsq := M.hsq
  obtain ⟨s1, c1, q1, r1, cr1, qr1, h1, hr1, rfl⟩ := M.of_seq _ _ _ _ hres
  obtain ⟨t1, ht1⟩ := M.of_detFS (p := .assign regT (.const 0)) trivial s₀ _ h1
  simp only [execDetH_assign, RAMExpr.eval_const, RAMExpr.cost_const, Prod.mk.injEq] at ht1
  obtain ⟨rfl, _, rfl, rfl⟩ := ht1
  obtain ⟨s2, c2, q2, r2, cr2, qr2, h2, hr2, hEq1⟩ := M.of_seq _ _ _ _ hr1
  simp only [Prod.mk.injEq] at hEq1; obtain ⟨rfl, rfl, rfl⟩ := hEq1
  obtain ⟨t2, ht2⟩ := M.of_detFS (p := .assign regHSize (.const 1)) trivial _ _ h2
  simp only [execDetH_assign, RAMExpr.eval_const, RAMExpr.cost_const, Prod.mk.injEq] at ht2
  obtain ⟨rfl, _, rfl, rfl⟩ := ht2
  obtain ⟨s3, c3, q3, r3, cr3, qr3, h3, hr3, hEq2⟩ := M.of_seq _ _ _ _ hr2
  simp only [Prod.mk.injEq] at hEq2; obtain ⟨rfl, rfl, rfl⟩ := hEq2
  obtain ⟨t3, ht3⟩ := M.of_detFS (p := .assign regDone (.const 0)) trivial _ _ h3
  simp only [execDetH_assign, RAMExpr.eval_const, RAMExpr.cost_const, Prod.mk.injEq] at ht3
  obtain ⟨rfl, _, rfl, rfl⟩ := ht3
  obtain ⟨s4, c4, q4, r4, cr4, qr4, h4, hr4, hEq3⟩ := M.of_seq _ _ _ _ hr3
  simp only [Prod.mk.injEq] at hEq3; obtain ⟨rfl, rfl, rfl⟩ := hEq3
  obtain ⟨v, h4Eq⟩ := M.of_sample _ _ _ h4
  simp only [Prod.mk.injEq] at h4Eq; obtain ⟨rfl, rfl, rfl⟩ := h4Eq
  set sPre := (((s₀.setReg regT 0).setReg regHSize 1).setReg regDone 0).setReg regCand v
  have hsPreP : ∀ r, phaseParamReg r → sPre.regs r = s₀.regs r := fun r hr => by
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [sPre]
  obtain ⟨s5, c5, q5, r5, cr5, qr5, h5, hr5, hEq4⟩ := M.of_seq _ _ _ _ hr4
  simp only [Prod.mk.injEq] at hEq4; obtain ⟨rfl, rfl, rfl⟩ := hEq4
  obtain ⟨t5, ht5⟩ := M.of_detFS (bsgsIdProg_isDetFS regCand) sPre _ h5
  have hIdB := bsgsIdProg_bounds tapeHandleOracle (regX := regCand) (by decide) (by decide)
    (by decide) sPre t5
    (by rw [hsPreP regPSB (Or.inl rfl)]; exact hB1)
    (by rw [hsPreP regPSB (Or.inl rfl), hsPreP regBitsB (Or.inr (Or.inl rfl))]; exact hBbits)
  rw [ht5] at hIdB; dsimp only at hIdB
  obtain ⟨_, _, h5Reg, hc5, hq5⟩ := hIdB
  rw [hsPreP regPSB (Or.inl rfl), hsPreP regBitsB (Or.inr (Or.inl rfl)),
    hsPreP regBitsB2 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))] at hc5
  rw [hsPreP regPSB (Or.inl rfl),
    hsPreP regBitsB2 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))] at hq5
  have hs5P : ∀ r, phaseParamReg r → s5.regs r = s₀.regs r := fun r hr =>
    (h5Reg r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans (hsPreP r hr)
  have hs5T : s5.regs regT = 0 := by
    rw [h5Reg regT (by decide) (by decide) (by decide) (by decide)]
    simp [sPre]
  have hs5H : s5.regs regHSize = 1 := by
    rw [h5Reg regHSize (by decide) (by decide) (by decide) (by decide)]
    simp [sPre]
  have hs5A : GenPSArith s5 :=
    { hB1 := by rw [hs5P regPSB (Or.inl rfl)]; exact hB1
      hBbits := by
        rw [hs5P regPSB (Or.inl rfl), hs5P regBitsB (Or.inr (Or.inl rfl))]; exact hBbits
      hB2 := by
        rw [hs5P regB2 (Or.inr (Or.inr (Or.inl rfl))), hs5P regPSB (Or.inl rfl)]; exact hB2
      hB2bits := by
        rw [hs5P regB2 (Or.inr (Or.inr (Or.inl rfl))),
          hs5P regBitsB2 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]; exact hB2bits
      hK2 := fun _ hi => by rw [hs5T] at hi; omega
      hHSize := by rw [hs5H, hs5T]; simp
      hHle := by
        rw [hs5H, hs5P regB2 (Or.inr (Or.inr (Or.inl rfl))), hB2]
        exact Nat.mul_pos hB1 hB1
      ht_lt := by
        rw [hs5T, hs5P regBitsB2 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]; omega }
  obtain ⟨s6, c6, q6, s7, c7, q7, h6, h7, hEq5⟩ := M.of_seq _ _ _ _ hr5
  simp only [Prod.mk.injEq] at hEq5; obtain ⟨rfl, rfl, rfl⟩ := hEq5
  have hStageRes : GenPSArith s6 ∧ (∀ r, phaseParamReg r → s6.regs r = s₀.regs r) ∧
      c6 ≤ 12 + stageLim * (stageStepBound B bitsB bits2 samples + 7) ∧
      q6 ≤ stageLim * stageQueryBound B bits2 samples := by
    have hcG : (RAMExpr.eq (.reg regGotId) (.const 1)).cost = 3 := rfl
    rcases M.of_ite _ _ _ _ _ h6 with ⟨_, s6', c6', q6', hLm, hEq6⟩ |
        ⟨_, s6', c6', q6', hSk, hEq6⟩
    · simp only [Prod.mk.injEq] at hEq6; obtain ⟨rfl, rfl, rfl⟩ := hEq6
      let SInv (_ : ℕ) (u : RAMState) : Prop :=
        GenPSArith u ∧ (∀ r, phaseParamReg r → u.regs r = s₀.regs r)
      have hLim5 : RAMExpr.eval s5 (.reg regStageLim) = stageLim :=
        hs5P regStageLim (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
      have hLoop := M.of_forUp (by decide : regStageIdx ≠ regStageLim) (.reg regStageLim)
        genBSGSStageBody s5 SInv (stageStepBound B bitsB bits2 samples)
        (stageQueryBound B bits2 samples)
        ⟨{ hB1 := by simpa using hs5A.hB1
           hBbits := by simpa using hs5A.hBbits
           hB2 := by simpa using hs5A.hB2
           hB2bits := by simpa using hs5A.hB2bits
           hK2 := fun i hi => by
             simp only [RAMState.setReg_arrs,
               RAMState.setReg_regs_ne _ (by decide : regT ≠ regStageIdx),
               RAMState.setReg_regs_ne _ (by decide : regT ≠ regStageLim)] at hi ⊢
             exact hs5A.hK2 i hi
           hHSize := by
             simp only [RAMState.setReg_arrs,
               RAMState.setReg_regs_ne _ (by decide : regHSize ≠ regStageIdx),
               RAMState.setReg_regs_ne _ (by decide : regHSize ≠ regStageLim),
               RAMState.setReg_regs_ne _ (by decide : regT ≠ regStageIdx),
               RAMState.setReg_regs_ne _ (by decide : regT ≠ regStageLim)]
             exact hs5A.hHSize
           hHle := by simpa using hs5A.hHle
           ht_lt := by simpa using hs5A.ht_lt },
         fun r hr => by
           rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
           · simpa using hs5P regPSB (Or.inl rfl)
           · simpa using hs5P regBitsB (Or.inr (Or.inl rfl))
           · simpa using
               hs5P regB2 (Or.inr (Or.inr (Or.inl rfl)))
           · simpa using
               hs5P regBitsB2 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
           · simpa using
               hs5P regPhase (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
           · simpa using
               hs5P regSamples (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
           · rw [RAMState.setReg_regs_ne _ (by decide : regStageLim ≠ regStageIdx),
               RAMState.setReg_regs_same]; exact hLim5⟩
        (fun i u r _ hI hL ⟨huA, huP⟩ hr => by
          have hSt := genBSGSStageBody_support_bounds M u huA hr
          have huB : u.regs regPSB = B := huP regPSB (Or.inl rfl)
          have huBi : u.regs regBitsB = bitsB := huP regBitsB (Or.inr (Or.inl rfl))
          have huBi2 : u.regs regBitsB2 = bits2 :=
            huP regBitsB2 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          have huSam : u.regs regSamples = samples :=
            huP regSamples (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
          rw [huB, huBi, huBi2, huSam] at hSt
          refine ⟨(hSt.2.1 regStageIdx (Or.inr (Or.inr (Or.inr rfl)))).trans hI,
            (hSt.2.1 regStageLim
              (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))
              ).trans hL,
            ⟨{ hB1 := by simpa using hSt.1.hB1
               hBbits := by simpa using hSt.1.hBbits
               hB2 := by simpa using hSt.1.hB2
               hB2bits := by simpa using hSt.1.hB2bits
               hK2 := fun j hj => by
                 simp only [RAMState.setReg_arrs,
                   RAMState.setReg_regs_ne _ (by decide : regT ≠ regStageIdx)] at hj ⊢
                 exact hSt.1.hK2 j hj
               hHSize := by
                 simp only [RAMState.setReg_arrs,
                   RAMState.setReg_regs_ne _ (by decide : regHSize ≠ regStageIdx),
                   RAMState.setReg_regs_ne _ (by decide : regT ≠ regStageIdx)]
                 exact hSt.1.hHSize
               hHle := by simpa using hSt.1.hHle
               ht_lt := by simpa using hSt.1.ht_lt },
             fun x hx => by
               have hne : x ≠ regStageIdx := by
                 rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
               rw [RAMState.setReg_regs_ne _ hne,
                 hSt.2.1 x (Or.inr (Or.inr (Or.inl hx))), huP x hx]⟩,
            hSt.2.2.1, hSt.2.2.2⟩)
        hLm
      rw [hLim5] at hLoop
      have hcLim : (RAMExpr.reg regStageLim).cost = 1 := rfl
      have hcLoop := hLoop.2.2.2.1
      dsimp only at hcLoop ⊢
      exact ⟨hLoop.2.2.1.1, hLoop.2.2.1.2, by omega, hLoop.2.2.2.2⟩
    · simp only [Prod.mk.injEq] at hEq6; obtain ⟨rfl, rfl, rfl⟩ := hEq6
      obtain ⟨tS, htS⟩ := M.of_detFS (p := .skip) trivial s5 _ hSk
      simp only [execDetH_skip, Prod.mk.injEq] at htS; obtain ⟨rfl, _, rfl, rfl⟩ := htS
      exact ⟨hs5A, hs5P, by omega, Nat.zero_le _⟩
  obtain ⟨hs6A, hs6P, hc6, hq6⟩ := hStageRes
  have hcD : (RAMExpr.eq (.reg regDone) (.const 1)).cost = 3 := rfl
  rcases M.of_ite _ _ _ _ _ h7 with ⟨hD1, s7', c7', q7', hPackSeq, hEq7⟩ |
      ⟨hD0, s7', c7', q7', hSk, hEq7⟩
  · simp only [Prod.mk.injEq] at hEq7; obtain ⟨rfl, rfl, rfl⟩ := hEq7
    obtain ⟨sP, cP, qP, sN, cN, qN, hPm, hNm, hEqP⟩ := M.of_seq _ _ _ _ hPackSeq
    simp only [Prod.mk.injEq] at hEqP; obtain ⟨rfl, rfl, rfl⟩ := hEqP
    obtain ⟨tP, htP⟩ := M.of_detFS packLFlatToLProg_isPure.isDetFS s6 _ hPm
    rw [RAMStmt.execDetH_pure tapeHandleOracle packLFlatToLProg_isPure s6 tP] at htP
    simp only [Prod.mk.injEq] at htP; obtain ⟨rfl, _, rfl, rfl⟩ := htP
    have hPB := packLFlatToLProg_bounds s6
    obtain ⟨tN, htN⟩ := M.of_detFS (p := .assign regN (.reg regHSize)) trivial _ _ hNm
    simp only [execDetH_assign, RAMExpr.eval_reg, RAMExpr.cost_reg, Prod.mk.injEq] at htN
    obtain ⟨rfl, _, rfl, rfl⟩ := htN
    have hs6T_lt : s6.regs regT < bits2 := by
      dsimp only [bits2]
      rw [← hs6P regBitsB2 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]; exact hs6A.ht_lt
    have hPReg100 : ∀ r < 125, r ≠ regN →
        ((packLFlatToLProg.execPure s6).1.setReg regN
          ((packLFlatToLProg.execPure s6).1.regs regHSize)).regs r = s6.regs r := fun r hr hN =>
      (RAMState.setReg_regs_ne _ hN _).trans (hPB.2.1 r hr)
    have hPK : ((packLFlatToLProg.execPure s6).1.setReg regN
        ((packLFlatToLProg.execPure s6).1.regs regHSize)).arrs arrK = s6.arrs arrK := by
      rw [RAMState.setReg_arrs]; exact hPB.1 arrK (by decide)
    have hs7A : GenPSArith ((packLFlatToLProg.execPure s6).1.setReg regN
        ((packLFlatToLProg.execPure s6).1.regs regHSize)) :=
      { hB1 := by rw [hPReg100 regPSB (by decide) (by decide)]; exact hs6A.hB1
        hBbits := by
          rw [hPReg100 regPSB (by decide) (by decide), hPReg100 regBitsB (by decide) (by decide)]
          exact hs6A.hBbits
        hB2 := by
          rw [hPReg100 regB2 (by decide) (by decide), hPReg100 regPSB (by decide) (by decide)]
          exact hs6A.hB2
        hB2bits := by
          rw [hPReg100 regB2 (by decide) (by decide), hPReg100 regBitsB2 (by decide) (by decide)]
          exact hs6A.hB2bits
        hK2 := fun i hi => by
          rw [hPReg100 regT (by decide) (by decide)] at hi; rw [hPK]; exact hs6A.hK2 i hi
        hHSize := by
          rw [hPReg100 regHSize (by decide) (by decide), hPReg100 regT (by decide) (by decide), hPK]
          exact hs6A.hHSize
        hHle := by
          rw [hPReg100 regHSize (by decide) (by decide), hPReg100 regB2 (by decide) (by decide)]
          exact hs6A.hHle
        ht_lt := by
          rw [hPReg100 regT (by decide) (by decide), hPReg100 regBitsB2 (by decide) (by decide)]
          exact hs6A.ht_lt }
    have hTsq : 35 * s6.regs regT * s6.regs regT ≤ 35 * bits2 * bits2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 35 (le_of_lt hs6T_lt)) (le_of_lt hs6T_lt)
    refine ⟨hs7A, fun r hr =>
        (hPReg100 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
          (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans (hs6P r hr),
      fun _ => by
        rw [RAMState.setReg_regs_same, RAMState.setReg_regs_ne _ (by decide : regHSize ≠ regN)],
      ?_, ?_⟩
    · have hcP := hPB.2.2
      dsimp only [genPhaseStepBound, B, bitsB, bits2, stageLim, samples] at hc5 hc6 hcP hs6T_lt hTsq
      dsimp only [genPhaseStepBound, B, bitsB, bits2, stageLim, samples]
      omega
    · dsimp only [genPhaseQueryBound, B, bits2, stageLim, samples] at hq5 hq6 ⊢; omega
  · simp only [Prod.mk.injEq] at hEq7; obtain ⟨rfl, rfl, rfl⟩ := hEq7
    obtain ⟨tS, htS⟩ := M.of_detFS (p := .skip) trivial s6 _ hSk
    simp only [execDetH_skip, Prod.mk.injEq] at htS; obtain ⟨rfl, _, rfl, rfl⟩ := htS
    have hDne1 : s6.regs regDone ≠ 1 := by
      intro h; simp [h] at hD0
    refine ⟨hs6A, hs6P, fun h => absurd h hDne1, ?_, ?_⟩
    · dsimp only [genPhaseStepBound, B, bitsB, bits2, stageLim, samples] at hc5 hc6 ⊢; omega
    · dsimp only [genPhaseQueryBound, B, bits2, stageLim, samples] at hq5 hq6 ⊢; omega

/-- Universal magma-independent support bounds for `genBSGSPhaseProg.compileFS`. -/
theorem genBSGSPhaseProg_compileFS_support_bounds {n : ℕ} [NeZero n] (s₀ : RAMState)
    (hB1 : 1 ≤ s₀.regs regPSB) (hBbits : s₀.regs regPSB < 2 ^ s₀.regs regBitsB)
    (hB2 : s₀.regs regB2 = s₀.regs regPSB * s₀.regs regPSB)
    (hB2bits : s₀.regs regB2 < 2 ^ s₀.regs regBitsB2)
    (hBi2pos : 1 ≤ s₀.regs regBitsB2)
    {res : RAMState × ℕ × ℕ} (hres : res ∈ (genBSGSPhaseProg.compileFS n s₀).support) :
    GenPSArith res.1 ∧
    (res.1.regs regDone = 1 → res.1.regs regN = res.1.regs regHSize) ∧
    res.2.1 ≤ genPhaseStepBound (s₀.regs regPSB) (s₀.regs regBitsB) (s₀.regs regBitsB2)
      (s₀.regs regStageLim) (s₀.regs regSamples) ∧
    res.2.2 ≤ genPhaseQueryBound (s₀.regs regPSB) (s₀.regs regBitsB2)
      (s₀.regs regStageLim) (s₀.regs regSamples) := by
  have h := genBSGSPhaseProg_support_bounds (fsSupportModel n) s₀ hB1 hBbits hB2 hB2bits hBi2pos
    hres
  exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- Universal magma-independent support bounds for `genBSGSPhaseProg.compilePS`. -/
theorem genBSGSPhaseProg_compilePS_support_bounds (s₀ : RAMState)
    (hB1 : 1 ≤ s₀.regs regPSB) (hBbits : s₀.regs regPSB < 2 ^ s₀.regs regBitsB)
    (hB2 : s₀.regs regB2 = s₀.regs regPSB * s₀.regs regPSB)
    (hB2bits : s₀.regs regB2 < 2 ^ s₀.regs regBitsB2)
    (hBi2pos : 1 ≤ s₀.regs regBitsB2)
    {res : RAMState × ℕ × ℕ} (hres : res ∈ (genBSGSPhaseProg.compilePS s₀).support) :
    GenPSArith res.1 ∧
    (∀ r, (r = regPSB ∨ r = regBitsB ∨ r = regB2 ∨ r = regBitsB2 ∨
      r = regPhase ∨ r = regSamples ∨ r = regStageLim) → res.1.regs r = s₀.regs r) ∧
    (res.1.regs regDone = 1 → res.1.regs regN = res.1.regs regHSize) ∧
    res.2.1 ≤ genPhaseStepBound (s₀.regs regPSB) (s₀.regs regBitsB) (s₀.regs regBitsB2)
      (s₀.regs regStageLim) (s₀.regs regSamples) ∧
    res.2.2 ≤ genPhaseQueryBound (s₀.regs regPSB) (s₀.regs regBitsB2)
      (s₀.regs regStageLim) (s₀.regs regSamples) :=
  genBSGSPhaseProg_support_bounds psSupportModel s₀ hB1 hBbits hB2 hB2bits hBi2pos hres

/-! ### Universal Bounds for `randomGeneratorsPS` and `randomGeneratorsFSProg` -/

/-- Phase-`p` parameter invariant for `randomGeneratorsPS`. -/
@[expose]
def PSPhaseParams (p : ℕ) (s : RAMState) : Prop :=
  1 ≤ p ∧
  s.regs regPhase = p ∧
  s.regs regPSB = 2 ^ p ∧
  s.regs regBitsB = p + 1 ∧
  s.regs regB2 = 4 ^ p ∧
  s.regs regBitsB2 = 2 * p + 1 ∧
  s.regs regStageLim = 2 * p + 1 ∧
  s.regs regSamples = 2 * p + 8

private theorem randomGeneratorsPSInit_isPure : randomGeneratorsPSInit.IsPure :=
  ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

private theorem randomGeneratorsPSAdvance_isPure : randomGeneratorsPSAdvance.IsPure :=
  ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

private theorem randomGeneratorsPSPhase_support_bounds {p : ℕ} {s₀ : RAMState}
    (hP : PSPhaseParams p s₀) {res : RAMState × ℕ × ℕ}
    (hres : res ∈ (randomGeneratorsPSPhase.compilePS s₀).support) :
    (res.1.regs regDone = 0 → PSPhaseParams (p + 1) res.1) ∧
    res.2.1 ≤ psPhaseStepBound p ∧
    res.2.2 ≤ psPhaseQueryBound p := by
  obtain ⟨hp1, hPh, hB, hBi, hB2, hBi2, hSL, hSam⟩ := hP
  obtain ⟨s1, c1, q1, s2, c2, q2, h1, h2, rfl⟩ := psSupportModel.of_seq _ _ _ _ hres
  have hB1 : 1 ≤ s₀.regs regPSB := by rw [hB]; exact Nat.one_le_pow p 2 (by omega)
  have hBbits : s₀.regs regPSB < 2 ^ s₀.regs regBitsB := by
    rw [hB, hBi]; exact Nat.pow_lt_pow_right (by omega) (by omega)
  have hB2eq : s₀.regs regB2 = s₀.regs regPSB * s₀.regs regPSB := by
    rw [hB2, hB, ← mul_pow]; norm_num
  have hB2bits : s₀.regs regB2 < 2 ^ s₀.regs regBitsB2 := by
    rw [hB2, hBi2, show (4 : ℕ) ^ p = 2 ^ (2 * p) by rw [pow_mul]; norm_num]
    exact Nat.pow_lt_pow_right (by omega) (by omega)
  have hPhB := genBSGSPhaseProg_compilePS_support_bounds s₀ hB1 hBbits hB2eq hB2bits
    (by rw [hBi2]; omega) h1
  rw [hB, hBi, hBi2, hSL, hSam] at hPhB
  obtain ⟨_, h1P, _, hc1, hq1⟩ := hPhB
  dsimp only at hc1 hq1
  have hcD : (RAMExpr.eq (.reg regDone) (.const 0)).cost = 3 := rfl
  rcases psSupportModel.of_ite _ _ _ _ _ h2 with ⟨hD0, st, ct, qt, hAdv, hEq⟩ |
      ⟨hDnz, st, ct, qt, hSk, hEq⟩
  · simp only [Prod.mk.injEq] at hEq; obtain ⟨rfl, rfl, rfl⟩ := hEq
    simp only [psSupportModel_mem] at hAdv
    rw [RAMStmt.compilePS_pure randomGeneratorsPSAdvance_isPure, OracleComp.support,
      OracleComp.supportWith_pure, Set.mem_singleton_iff] at hAdv
    simp only [Prod.mk.injEq] at hAdv; obtain ⟨rfl, rfl, rfl⟩ := hAdv
    have h1Ph : s1.regs regPhase = p := (h1P regPhase (by tauto)).trans hPh
    have h1B : s1.regs regPSB = 2 ^ p := (h1P regPSB (by tauto)).trans hB
    have h1Bi : s1.regs regBitsB = p + 1 := (h1P regBitsB (by tauto)).trans hBi
    have h1B2 : s1.regs regB2 = 4 ^ p := (h1P regB2 (by tauto)).trans hB2
    have h1Bi2 : s1.regs regBitsB2 = 2 * p + 1 := (h1P regBitsB2 (by tauto)).trans hBi2
    have h1SL : s1.regs regStageLim = 2 * p + 1 := (h1P regStageLim (by tauto)).trans hSL
    have h1Sam : s1.regs regSamples = 2 * p + 8 := (h1P regSamples (by tauto)).trans hSam
    have hAdvStep : (randomGeneratorsPSAdvance.execPure s1).1.regs regPhase = s1.regs regPhase + 1 ∧
        (randomGeneratorsPSAdvance.execPure s1).1.regs regPSB = s1.regs regPSB * 2 ∧
        (randomGeneratorsPSAdvance.execPure s1).1.regs regBitsB = s1.regs regBitsB + 1 ∧
        (randomGeneratorsPSAdvance.execPure s1).1.regs regB2 = s1.regs regB2 * 4 ∧
        (randomGeneratorsPSAdvance.execPure s1).1.regs regBitsB2 = s1.regs regBitsB2 + 2 ∧
        (randomGeneratorsPSAdvance.execPure s1).1.regs regStageLim = s1.regs regStageLim + 2 ∧
        (randomGeneratorsPSAdvance.execPure s1).1.regs regSamples = s1.regs regSamples + 2 ∧
        (randomGeneratorsPSAdvance.execPure s1).2 = 28 := by
      simp [randomGeneratorsPSAdvance, ramSeq_cons_cons, ramSeq_singleton]
    exact ⟨fun _ => ⟨by omega, by rw [hAdvStep.1, h1Ph],
        by rw [hAdvStep.2.1, h1B, pow_succ], by rw [hAdvStep.2.2.1, h1Bi],
        by rw [hAdvStep.2.2.2.1, h1B2, pow_succ], by rw [hAdvStep.2.2.2.2.1, h1Bi2]; omega,
        by rw [hAdvStep.2.2.2.2.2.1, h1SL]; omega, by rw [hAdvStep.2.2.2.2.2.2.1, h1Sam]; omega⟩,
      by dsimp only [psPhaseStepBound]; rw [hAdvStep.2.2.2.2.2.2.2]; omega,
      by dsimp only [psPhaseQueryBound]; omega⟩
  · simp only [Prod.mk.injEq] at hEq; obtain ⟨rfl, rfl, rfl⟩ := hEq
    obtain ⟨tS, htS⟩ := psSupportModel.of_detFS (p := .skip) trivial s1 _ hSk
    simp only [execDetH_skip, Prod.mk.injEq] at htS; obtain ⟨rfl, _, rfl, rfl⟩ := htS
    have hDne : s1.regs regDone ≠ 0 := by intro h; simp [h] at hDnz
    exact ⟨fun h => absurd h hDne, by dsimp only [psPhaseStepBound]; omega,
      by dsimp only [psPhaseQueryBound]; omega⟩

private theorem randomGeneratorsPS_runLoop_bounds (k p : ℕ) (s : RAMState) (c q : ℕ)
    (hP : s.regs regDone = 0 → PSPhaseParams p s) :
    (∀ r ∈ (randomGeneratorsPS.runLoop k s c q).support,
      match r with
      | none => True
      | some (_, c', q') =>
        c' ≤ c + 1 + ∑ j ∈ Finset.range k, (psPhaseStepBound (p + j) + 1) ∧
        q' ≤ q + ∑ j ∈ Finset.range k, psPhaseQueryBound (p + j)) ∧
    ProbOracleComp.IsQueryBounded (randomGeneratorsPS.runLoop k s c q)
      (∑ j ∈ Finset.range k, psPhaseQueryBound (p + j)) := by
  have : ∀ q : PSQuery, Nonempty (psSpec q) := fun q => by cases q <;> exact ⟨default⟩
  induction k generalizing p s c q with
  | zero =>
    constructor
    · intro r hr
      simp only [PSIterProgram.runLoop_zero, randomGeneratorsPS] at hr
      split_ifs at hr
      · simp only [OracleComp.support, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hr
        subst hr; simp
      · simp only [OracleComp.support, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hr
        subst hr; trivial
    · simp only [PSIterProgram.runLoop_zero, randomGeneratorsPS]
      rw [Finset.range_zero, Finset.sum_empty]
      split_ifs <;> exact OracleComp.IsCostBounded.pure _ _
  | succ k ih =>
    have hsumC : ∑ j ∈ Finset.range (k + 1), (psPhaseStepBound (p + j) + 1) =
        (psPhaseStepBound p + 1) + ∑ j ∈ Finset.range k, (psPhaseStepBound (p + 1 + j) + 1) := by
      rw [Finset.sum_range_succ', Nat.add_zero, Nat.add_comm]
      exact congrArg ((psPhaseStepBound p + 1) + ·)
        (Finset.sum_congr rfl fun j _ => by rw [show p + (j + 1) = p + 1 + j by omega])
    have hsumQ : ∑ j ∈ Finset.range (k + 1), psPhaseQueryBound (p + j) =
        psPhaseQueryBound p + ∑ j ∈ Finset.range k, psPhaseQueryBound (p + 1 + j) := by
      rw [Finset.sum_range_succ', Nat.add_zero, Nat.add_comm]
      exact congrArg (psPhaseQueryBound p + ·)
        (Finset.sum_congr rfl fun j _ => by rw [show p + (j + 1) = p + 1 + j by omega])
    by_cases hD : s.regs regDone ≠ 0
    · constructor
      · intro r hr
        simp only [PSIterProgram.runLoop_succ, randomGeneratorsPS] at hr
        split_ifs at hr
        simp only [OracleComp.support, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hr
        subst hr; exact ⟨by omega, by omega⟩
      · simp only [PSIterProgram.runLoop_succ, randomGeneratorsPS]
        split_ifs
        exact OracleComp.IsCostBounded.pure _ _
    · have hD0 : s.regs regDone = 0 := not_ne_iff.mp hD
      have hP' : PSPhaseParams p s := hP hD0
      have hPhQB : ProbOracleComp.IsQueryBounded (randomGeneratorsPSPhase.compilePS s)
          (psPhaseQueryBound p) :=
        RAMStmt.compilePS_isQueryBounded_of_support _ s
          (fun res hr => (randomGeneratorsPSPhase_support_bounds hP' hr).2.2)
      constructor
      · intro r hr
        simp only [PSIterProgram.runLoop_succ] at hr
        change r ∈ (if s.regs regDone ≠ 0 then pure (some (s, c + 1, q))
          else randomGeneratorsPSPhase.compilePS s >>= fun (s₁, c₁, q₁) =>
            randomGeneratorsPS.runLoop k s₁ (c + 1 + c₁) (q + q₁)).support at hr
        split_ifs at hr
        simp only [OracleComp.support, OracleComp.mem_supportWith_bind_iff] at hr
        rcases hr with ⟨⟨s₁, c₁, q₁⟩, h₁, h₂⟩
        have hB₁ := randomGeneratorsPSPhase_support_bounds hP' h₁
        have hRest := (ih (p + 1) s₁ (c + 1 + c₁) (q + q₁) hB₁.1).1 r h₂
        cases r with
        | none => trivial
        | some out =>
          rcases out with ⟨sf, cf, qf⟩
          dsimp only at hB₁ hRest ⊢
          exact ⟨by omega, by omega⟩
      · simp only [PSIterProgram.runLoop_succ]
        change ProbOracleComp.IsQueryBounded
          (if s.regs regDone ≠ 0 then pure (some (s, c + 1, q))
           else randomGeneratorsPSPhase.compilePS s >>= fun (s₁, c₁, q₁) =>
             randomGeneratorsPS.runLoop k s₁ (c + 1 + c₁) (q + q₁)) _
        split_ifs
        rw [hsumQ]
        refine isQueryBounded_bind_of_mem_support hPhQB fun ⟨s₁, c₁, q₁⟩ h₁ => ?_
        have hB₁ := randomGeneratorsPSPhase_support_bounds hP' h₁
        exact (ih (p + 1) s₁ (c + 1 + c₁) (q + q₁) hB₁.1).2

/-- Universal magma-independent support step/query bounds for `randomGeneratorsPS.run maxPhases`. -/
theorem randomGeneratorsPS_run_support_bounds (maxPhases : ℕ) (s₀ : RAMState)
    {out : RAMState × ℕ × ℕ}
    (hout : some out ∈ (randomGeneratorsPS.run maxPhases s₀).support) :
    out.2.1 ≤ psCumStepBound maxPhases ∧ out.2.2 ≤ psCumQueryBound maxPhases := by
  rcases out with ⟨sf, cf, qf⟩
  have hRun : randomGeneratorsPS.run maxPhases s₀ =
      randomGeneratorsPS.runLoop maxPhases (randomGeneratorsPSInit.execPure s₀).1
        (randomGeneratorsPSInit.execPure s₀).2 0 := by
    simp only [PSIterProgram.run_eq]
    change randomGeneratorsPSInit.compilePS s₀ >>= _ = _
    rw [RAMStmt.compilePS_pure randomGeneratorsPSInit_isPure, pure_bind]
  rw [hRun] at hout
  have hInit : (randomGeneratorsPSInit.execPure s₀).1.regs regDone = 0 ∧
      PSPhaseParams 1 (randomGeneratorsPSInit.execPure s₀).1 ∧
      (randomGeneratorsPSInit.execPure s₀).2 = 16 := by
    refine ⟨?_, ⟨le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩ <;>
      simp [randomGeneratorsPSInit, ramSeq_cons_cons, ramSeq_singleton]
  have hL := (randomGeneratorsPS_runLoop_bounds maxPhases 1
    (randomGeneratorsPSInit.execPure s₀).1 (randomGeneratorsPSInit.execPure s₀).2 0
    (fun _ => hInit.2.1)).1 (some (sf, cf, qf)) hout
  dsimp only at hL ⊢
  refine ⟨?_, ?_⟩
  · dsimp only [psCumStepBound]
    have hsum : ∑ j ∈ Finset.range maxPhases, (psPhaseStepBound (1 + j) + 1) =
        ∑ j ∈ Finset.range maxPhases, (psPhaseStepBound (j + 1) + 1) :=
      Finset.sum_congr rfl fun j _ => by rw [Nat.add_comm 1 j]
    rw [hInit.2.2, hsum] at hL; omega
  · dsimp only [psCumQueryBound]
    have hsum : ∑ j ∈ Finset.range maxPhases, psPhaseQueryBound (1 + j) =
        ∑ j ∈ Finset.range maxPhases, psPhaseQueryBound (j + 1) :=
      Finset.sum_congr rfl fun j _ => by rw [Nat.add_comm 1 j]
    rw [hsum] at hL; omega

/-- Structural `ProbOracleComp.IsQueryBounded` for `randomGeneratorsPS.run maxPhases`. -/
theorem randomGeneratorsPS_run_isQueryBounded (maxPhases : ℕ) (s₀ : RAMState) :
    ProbOracleComp.IsQueryBounded (randomGeneratorsPS.run maxPhases s₀)
      (psCumQueryBound maxPhases) := by
  have hRun : randomGeneratorsPS.run maxPhases s₀ =
      randomGeneratorsPS.runLoop maxPhases (randomGeneratorsPSInit.execPure s₀).1
        (randomGeneratorsPSInit.execPure s₀).2 0 := by
    simp only [PSIterProgram.run_eq]
    change randomGeneratorsPSInit.compilePS s₀ >>= _ = _
    rw [RAMStmt.compilePS_pure randomGeneratorsPSInit_isPure, pure_bind]
  rw [hRun]
  have hInit : PSPhaseParams 1 (randomGeneratorsPSInit.execPure s₀).1 := by
    refine ⟨le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [randomGeneratorsPSInit, ramSeq_cons_cons, ramSeq_singleton]
  have hL := (randomGeneratorsPS_runLoop_bounds maxPhases 1
    (randomGeneratorsPSInit.execPure s₀).1 (randomGeneratorsPSInit.execPure s₀).2 0
    (fun _ => hInit)).2
  have hsum : ∑ j ∈ Finset.range maxPhases, psPhaseQueryBound (1 + j) =
      psCumQueryBound maxPhases :=
    Finset.sum_congr rfl fun j _ => by rw [Nat.add_comm 1 j]
  rwa [hsum] at hL

/-- Magma-independent `PSTranscriptBounded` for `randomGeneratorsPS.run maxPhases`. -/
theorem randomGeneratorsPS_run_transcriptBounded {G : Type} [Fintype G] [Nonempty G] [DecidableEq G]
    (op : G → G → G) (maxPhases : ℕ) (s₀ : RAMState) :
    PSTranscriptBounded (randomGeneratorsPS.run maxPhases s₀) op (psCumQueryBound maxPhases) :=
  psTranscriptBounded_of_isQueryBounded (randomGeneratorsPS_run_isQueryBounded maxPhases s₀) op

private theorem randomGeneratorsFSInit_isPure (n : ℕ) : (randomGeneratorsFSInit n).IsPure :=
  ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

/-- Universal magma-independent support step/query bounds for `randomGeneratorsFSProg n`. -/
theorem randomGeneratorsFSProg_support_bounds (n : ℕ) [NeZero n] (s₀ : RAMState)
    {res : RAMState × ℕ × ℕ} (hres : res ∈ ((randomGeneratorsFSProg n).compileFS n s₀).support) :
    GenPSArith res.1 ∧
    (res.1.regs regDone = 1 → res.1.regs regN = res.1.regs regHSize) ∧
    res.2.1 ≤ fsGenStepBound n ∧
    res.2.2 ≤ fsGenQueryBound n := by
  obtain ⟨s1, c1, q1, s2, c2, q2, h1, h2, rfl⟩ := (fsSupportModel n).of_seq _ _ _ _ hres
  simp only [fsSupportModel_mem] at h1
  rw [RAMStmt.compileFS_pure (randomGeneratorsFSInit_isPure n), OracleComp.support,
    OracleComp.supportWith_pure, Set.mem_singleton_iff] at h1
  simp only [Prod.mk.injEq] at h1; obtain ⟨rfl, rfl, rfl⟩ := h1
  set B := Nat.sqrt n + 1
  set bitsB := Nat.log 2 B + 1
  set bits2 := 2 * bitsB
  have hInit :
      ((randomGeneratorsFSInit n).execPure s₀).1.regs regPSB = B ∧
      ((randomGeneratorsFSInit n).execPure s₀).1.regs regBitsB = bitsB ∧
      ((randomGeneratorsFSInit n).execPure s₀).1.regs regB2 = B * B ∧
      ((randomGeneratorsFSInit n).execPure s₀).1.regs regBitsB2 = bits2 ∧
      ((randomGeneratorsFSInit n).execPure s₀).1.regs regStageLim = bits2 ∧
      ((randomGeneratorsFSInit n).execPure s₀).1.regs regSamples = bits2 + 8 ∧
      ((randomGeneratorsFSInit n).execPure s₀).2 = 12 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;>
      simp [randomGeneratorsFSInit, ramSeq_cons_cons, ramSeq_singleton, B, bitsB, bits2]
  have hB1 : 1 ≤ ((randomGeneratorsFSInit n).execPure s₀).1.regs regPSB := by
    rw [hInit.1]; omega
  have hBbits : ((randomGeneratorsFSInit n).execPure s₀).1.regs regPSB <
      2 ^ ((randomGeneratorsFSInit n).execPure s₀).1.regs regBitsB := by
    rw [hInit.1, hInit.2.1]
    exact Nat.lt_pow_succ_log_self (by omega : 1 < 2) B
  have hB2eq : ((randomGeneratorsFSInit n).execPure s₀).1.regs regB2 =
      ((randomGeneratorsFSInit n).execPure s₀).1.regs regPSB *
        ((randomGeneratorsFSInit n).execPure s₀).1.regs regPSB := by
    rw [hInit.2.2.1, hInit.1]
  have hB2bits : ((randomGeneratorsFSInit n).execPure s₀).1.regs regB2 <
      2 ^ ((randomGeneratorsFSInit n).execPure s₀).1.regs regBitsB2 := by
    rw [hInit.2.2.1, hInit.2.2.2.1, show 2 ^ bits2 = 2 ^ bitsB * 2 ^ bitsB by
      dsimp only [bits2]; rw [two_mul, pow_add]]
    exact Nat.mul_lt_mul'' (Nat.lt_pow_succ_log_self (by omega) B)
      (Nat.lt_pow_succ_log_self (by omega) B)
  have hPh := genBSGSPhaseProg_compileFS_support_bounds
    ((randomGeneratorsFSInit n).execPure s₀).1 hB1 hBbits hB2eq hB2bits
    (by rw [hInit.2.2.2.1]; omega) h2
  rw [hInit.1, hInit.2.1, hInit.2.2.2.1, hInit.2.2.2.2.1, hInit.2.2.2.2.2.1] at hPh
  have hPhC := hPh.2.2.1
  have hPhQ := hPh.2.2.2
  have hC1 := hInit.2.2.2.2.2.2
  dsimp only [fsGenStepBound, fsGenQueryBound, B, bitsB, bits2] at hPhC hPhQ ⊢
  exact ⟨hPh.1, hPh.2.1, by omega, by omega⟩

/-- Structural `ProbOracleComp.IsQueryBounded` for `randomGeneratorsFSProg n`. -/
theorem randomGeneratorsFSProg_isQueryBounded (n : ℕ) [NeZero n] (s₀ : RAMState) :
    ProbOracleComp.IsQueryBounded ((randomGeneratorsFSProg n).compileFS n s₀) (fsGenQueryBound n) :=
  RAMStmt.compileFS_isQueryBounded_of_support _ s₀
    (fun _ hres => (randomGeneratorsFSProg_support_bounds n s₀ hres).2.2.2)

/-! ### Explicit `Õ(√n)` Asymptotic Upper Bounds -/

private theorem log_sqrt_succ_le (n : ℕ) :
    Nat.log 2 (Nat.sqrt n + 1) ≤ Nat.log 2 n + 1 := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hle : Nat.sqrt n + 1 ≤ 2 * n := by
      have hsq : Nat.sqrt n ≤ n := Nat.sqrt_le_self n
      omega
    calc Nat.log 2 (Nat.sqrt n + 1) ≤ Nat.log 2 (2 * n) := Nat.log_mono_right hle
      _ = Nat.log 2 n + 1 := by rw [mul_comm, Nat.log_mul_base (by omega) hn]

private theorem two_pow_psPhaseStar_le (n : ℕ) :
    2 ^ psPhaseStar n ≤ 2 * (Nat.sqrt n + 1) := by
  unfold psPhaseStar
  rw [pow_succ']
  exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (Nat.succ_ne_zero _))

/-- `n ≤ 4 ^ (psPhaseStar n)` for every `n : ℕ`, ensuring the PS doubling schedule covers `|G|`. -/
theorem le_four_pow_psPhaseStar (n : ℕ) : n ≤ 4 ^ psPhaseStar n := by
  have hlt : Nat.sqrt n + 1 < 2 ^ psPhaseStar n :=
    Nat.lt_pow_succ_log_self (by omega : 1 < 2) (Nat.sqrt n + 1)
  have hsq : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
  have h4 : 4 ^ psPhaseStar n = 2 ^ psPhaseStar n * 2 ^ psPhaseStar n := by
    rw [← mul_pow]; norm_num
  rw [h4]
  exact le_of_lt (lt_trans hsq (Nat.mul_lt_mul'' hlt hlt))

private theorem stageQueryBound_poly {B bits2 samples L : ℕ} (hB1 : 1 ≤ B) (hL5 : 5 ≤ L)
    (hBi2 : bits2 ≤ 3 * L) (hSam : samples ≤ 5 * L) :
    stageQueryBound B bits2 samples ≤ 70 * (B * L ^ 2) := by
  have hL2 : 25 ≤ L ^ 2 := by nlinarith
  have hBL2 : B ≤ B * L ^ 2 := Nat.le_mul_of_pos_right B (by omega)
  have hL2B : L ^ 2 ≤ B * L ^ 2 := Nat.le_mul_of_pos_left _ hB1
  have h2 : 2 * bits2 * bits2 ≤ 18 * (B * L ^ 2) := by
    have : 2 * bits2 * bits2 ≤ 2 * (3 * L) * (3 * L) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 hBi2) hBi2
    have : 2 * (3 * L) * (3 * L) = 18 * L ^ 2 := by ring
    omega
  have h3 : 4 * B + 4 * bits2 + 4 ≤ 8 * (B * L ^ 2) := by
    have : 4 * bits2 + 4 ≤ 16 * L := by omega
    have : 16 * L ≤ 4 * L ^ 2 := by nlinarith
    omega
  have h4 : samples * (2 * B + 2) ≤ 4 * (B * L ^ 2) := by
    have ha : samples * (2 * B + 2) ≤ (5 * L) * (4 * B) := Nat.mul_le_mul hSam (by omega)
    have hb : 5 * L * (4 * B) = 4 * B * (5 * L) := by ring
    have hc : 4 * B * (5 * L) ≤ 4 * B * L ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
    have hd : 4 * B * L ^ 2 = 4 * (B * L ^ 2) := by ring
    omega
  have h5 : (bits2 + 1) * (2 * B + 2 * bits2 + 1) + 2 * B ≤ 40 * (B * L ^ 2) := by
    have ha : 2 * B + 2 * bits2 + 1 ≤ 9 * (B * L) := by
      have : 2 * bits2 + 1 ≤ 7 * L := by omega
      have : L ≤ B * L := Nat.le_mul_of_pos_left L hB1
      have : B ≤ B * L := Nat.le_mul_of_pos_right B (by omega)
      omega
    have hb : (bits2 + 1) * (2 * B + 2 * bits2 + 1) ≤ (4 * L) * (9 * (B * L)) :=
      Nat.mul_le_mul (by omega) ha
    have hc : 4 * L * (9 * (B * L)) = 36 * (B * L ^ 2) := by ring
    omega
  unfold stageQueryBound; omega

private theorem stageStepBound_poly {B bitsB bits2 samples L : ℕ} (hB1 : 1 ≤ B) (hL5 : 5 ≤ L)
    (hBiL : bitsB ≤ 2 * L) (hBi2 : bits2 ≤ 3 * L) (hSam : samples ≤ 5 * L) :
    stageStepBound B bitsB bits2 samples + 7 ≤ 25000 * (B * L ^ 3) := by
  have hBL2 : B * L ^ 2 ≤ B * L ^ 3 :=
    Nat.mul_le_mul_left B (Nat.pow_le_pow_right (by omega) (by omega))
  have hBL : B * L ≤ B * L ^ 2 := by
    have : L ≤ L ^ 2 := by calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
    exact Nat.mul_le_mul_left B this
  have hBL3 : B * L ≤ B * L ^ 3 := le_trans hBL hBL2
  have hL23 : L ^ 2 ≤ B * L ^ 3 := le_trans (Nat.le_mul_of_pos_left _ hB1) hBL2
  have hL1 : L ≤ B * L := Nat.le_mul_of_pos_left L hB1
  have hB_le : B ≤ B * L := Nat.le_mul_of_pos_right B (by omega)
  have h1 : (bitsB + 2) * (240 * B + 320) + 35 * bits2 * bits2 + 300 * bits2 + 200 * B + 420 ≤
      4000 * (B * L ^ 3) := by
    have ha : (bitsB + 2) * (240 * B + 320) ≤ (3 * L) * (560 * B) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hb : 3 * L * (560 * B) = 1680 * (B * L) := by ring
    have hc : 35 * bits2 * bits2 ≤ 35 * (3 * L) * (3 * L) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 35 hBi2) hBi2
    have hd : 35 * (3 * L) * (3 * L) = 315 * L ^ 2 := by ring
    have he : 300 * bits2 + 200 * B + 420 ≤ 1200 * (B * L) := by omega
    omega
  have hInner : (2 * B + 2) * (35 * (bitsB + 2) + 72) + 90 * bits2 + 220 ≤ 1000 * (B * L) := by
    have ha : (2 * B + 2) * (35 * (bitsB + 2) + 72) ≤ (4 * B) * (150 * L) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hb : 4 * B * (150 * L) = 600 * (B * L) := by ring
    have hc : 90 * bits2 + 220 ≤ 400 * (B * L) := by omega
    omega
  have h2 : samples * ((2 * B + 2) * (35 * (bitsB + 2) + 72) + 32 * bits2 + 147) ≤
      5000 * (B * L ^ 3) := by
    have ha : (2 * B + 2) * (35 * (bitsB + 2) + 72) + 32 * bits2 + 147 ≤ 1000 * (B * L) := by
      omega
    have hb : samples * ((2 * B + 2) * (35 * (bitsB + 2) + 72) + 32 * bits2 + 147) ≤
        (5 * L) * (1000 * (B * L)) := Nat.mul_le_mul hSam ha
    have hc : 5 * L * (1000 * (B * L)) = 5000 * (B * L ^ 2) := by ring
    omega
  have h3 : (bits2 + 1) * ((2 * B + 2) * (35 * (bitsB + 2) + 72) + 90 * bits2 + 220) +
      bitsB * (160 * B + 100) + 160 * B + 60 * bits2 + 200 ≤ 10000 * (B * L ^ 3) := by
    have ha : (bits2 + 1) * ((2 * B + 2) * (35 * (bitsB + 2) + 72) + 90 * bits2 + 220) ≤
        (4 * L) * (1000 * (B * L)) := Nat.mul_le_mul (by omega) hInner
    have hb : 4 * L * (1000 * (B * L)) = 4000 * (B * L ^ 2) := by ring
    have hc : bitsB * (160 * B + 100) ≤ (2 * L) * (260 * B) :=
      Nat.mul_le_mul hBiL (by omega)
    have hd : 2 * L * (260 * B) = 520 * (B * L) := by ring
    have he : 160 * B + 60 * bits2 + 200 ≤ 600 * (B * L) := by omega
    omega
  have h57 : 57 ≤ 6000 * (B * L ^ 3) := by
    have : 1 ≤ B * L ^ 3 := Nat.mul_pos hB1 (pow_pos (by omega) 3)
    omega
  unfold stageStepBound; omega

/-- Explicit `Õ(√n)` query bound for `randomGeneratorsFSProg n`: `O(√n · (log n + 5)³)`. -/
theorem fsGenQueryBound_le_tildeSqrt (n : ℕ) :
    fsGenQueryBound n ≤ 160 * (Nat.sqrt n + 1) * (Nat.log 2 n + 5) ^ 3 := by
  set B := Nat.sqrt n + 1
  set bitsB := Nat.log 2 B + 1
  set bits2 := 2 * bitsB
  set L := Nat.log 2 n + 5
  have hB1 : 1 ≤ B := by omega
  have hL5 : 5 ≤ L := by omega
  have hBiL : bitsB ≤ L := by dsimp only [bitsB, B, L]; have := log_sqrt_succ_le n; omega
  have hBi2L : bits2 ≤ 2 * L := by omega
  have hSt := stageQueryBound_poly hB1 hL5 (by omega : bits2 ≤ 3 * L) (by omega : bits2 + 8 ≤ 5 * L)
  have h4 : bits2 * stageQueryBound B bits2 (bits2 + 8) ≤ (2 * L) * (70 * (B * L ^ 2)) :=
    Nat.mul_le_mul hBi2L hSt
  have h4' : 2 * L * (70 * (B * L ^ 2)) = 140 * (B * L ^ 3) := by ring
  have hpre : 2 * B + 2 * bits2 + 1 ≤ 20 * (B * L ^ 3) := by
    have hL1 : L ≤ B * L := Nat.le_mul_of_pos_left L hB1
    have hB_le : B ≤ B * L := Nat.le_mul_of_pos_right B (by omega)
    have hLL3 : L ≤ L ^ 3 := by
      calc L = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    have hBL3 : B * L ≤ B * L ^ 3 := Nat.mul_le_mul_left B hLL3
    omega
  have hR : 160 * B * L ^ 3 = 160 * (B * L ^ 3) := by ring
  unfold fsGenQueryBound genPhaseQueryBound
  change 2 * B + 2 * bits2 + 1 + bits2 * stageQueryBound B bits2 (bits2 + 8) ≤ 160 * B * L ^ 3
  linarith

/-- Explicit `Õ(√n)` RAM step bound for `randomGeneratorsFSProg n`: `O(√n · (log n + 5)⁴)`. -/
theorem fsGenStepBound_le_tildeSqrt (n : ℕ) :
    fsGenStepBound n ≤ 60000 * (Nat.sqrt n + 1) * (Nat.log 2 n + 5) ^ 4 := by
  set B := Nat.sqrt n + 1
  set bitsB := Nat.log 2 B + 1
  set bits2 := 2 * bitsB
  set L := Nat.log 2 n + 5
  have hB1 : 1 ≤ B := by omega
  have hL5 : 5 ≤ L := by omega
  have hBiL : bitsB ≤ L := by dsimp only [bitsB, B, L]; have := log_sqrt_succ_le n; omega
  have hBi2L : bits2 ≤ 2 * L := by omega
  have hSt := stageStepBound_poly hB1 hL5 (by omega : bitsB ≤ 2 * L) (by omega : bits2 ≤ 3 * L)
    (by omega : bits2 + 8 ≤ 5 * L)
  have h4 : bits2 * (stageStepBound B bitsB bits2 (bits2 + 8) + 7) ≤
      (2 * L) * (25000 * (B * L ^ 3)) := Nat.mul_le_mul hBi2L hSt
  have h4' : 2 * L * (25000 * (B * L ^ 3)) = 50000 * (B * L ^ 4) := by ring
  have hL2_4 : L ^ 2 ≤ B * L ^ 4 := by
    have : L ^ 2 ≤ L ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    exact le_trans this (Nat.le_mul_of_pos_left _ hB1)
  have hBL_4 : B * L ≤ B * L ^ 4 := by
    have : L ≤ L ^ 4 := by
      calc L = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    exact Nat.mul_le_mul_left B this
  have hL1 : L ≤ B * L := Nat.le_mul_of_pos_left L hB1
  have hB_le : B ≤ B * L := Nat.le_mul_of_pos_right B (by omega)
  have hpre : bitsB * (160 * B + 100) + 120 * B + 40 * bits2 + 220 +
      35 * bits2 * bits2 + 30 * bits2 + 100 + 20 ≤ 10000 * (B * L ^ 4) := by
    have ha : bitsB * (160 * B + 100) ≤ L * (260 * B) := Nat.mul_le_mul hBiL (by omega)
    have hb : 35 * bits2 * bits2 ≤ 35 * (2 * L) * (2 * L) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 35 hBi2L) hBi2L
    have hd : L * (260 * B) = 260 * (B * L) := by ring
    have he : 35 * (2 * L) * (2 * L) = 140 * L ^ 2 := by ring
    linarith
  have hR : 60000 * B * L ^ 4 = 60000 * (B * L ^ 4) := by ring
  unfold fsGenStepBound genPhaseStepBound
  change bitsB * (160 * B + 100) + 120 * B + 40 * bits2 + 220 +
    bits2 * (stageStepBound B bitsB bits2 (bits2 + 8) + 7) +
    35 * bits2 * bits2 + 30 * bits2 + 100 + 20 ≤ 60000 * B * L ^ 4
  linarith

private theorem sum_two_pow_succ_le (m : ℕ) :
    ∑ j ∈ Finset.range m, 2 ^ (j + 1) ≤ 2 * 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ (2 : ℕ) m]; omega

/-- Explicit `Õ(√n)` query bound for `randomGeneratorsPS.run (psPhaseStar n)`:
`O(√n · (log n + 5)³)`. -/
theorem psCumQueryBound_le_tildeSqrt (n : ℕ) :
    psCumQueryBound (psPhaseStar n) ≤ 960 * (Nat.sqrt n + 1) * (Nat.log 2 n + 5) ^ 3 := by
  set pS := psPhaseStar n
  set L := Nat.log 2 n + 5
  have hpL : pS ≤ L := by unfold pS psPhaseStar; have := log_sqrt_succ_le n; omega
  have hL5 : 5 ≤ L := by omega
  have hEach : ∀ j ∈ Finset.range pS, psPhaseQueryBound (j + 1) ≤ 240 * 2 ^ (j + 1) * L ^ 3 := by
    intro j hj
    have hjp : j + 1 ≤ L := by have := Finset.mem_range.mp hj; omega
    set B := 2 ^ (j + 1)
    set bits2 := 2 * (j + 1) + 1
    have hB1 : 1 ≤ B := Nat.one_le_pow _ 2 (by omega)
    have hBi2 : bits2 ≤ 3 * L := by omega
    have hSt := stageQueryBound_poly hB1 hL5 hBi2 (by omega : 2 * (j + 1) + 8 ≤ 5 * L)
    have h4 : bits2 * stageQueryBound B bits2 (2 * (j + 1) + 8) ≤ (3 * L) * (70 * (B * L ^ 2)) :=
      Nat.mul_le_mul hBi2 hSt
    have h4' : 3 * L * (70 * (B * L ^ 2)) = 210 * (B * L ^ 3) := by ring
    have hpre : 2 * B + 2 * bits2 + 1 ≤ 30 * (B * L ^ 3) := by
      have hL1 : L ≤ B * L := Nat.le_mul_of_pos_left L hB1
      have hB_le : B ≤ B * L := Nat.le_mul_of_pos_right B (by omega)
      have hLL3 : L ≤ L ^ 3 := by
        calc L = L ^ 1 := (pow_one L).symm
          _ ≤ L ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
      have hBL3 : B * L ≤ B * L ^ 3 := Nat.mul_le_mul_left B hLL3
      omega
    have hR : 240 * B * L ^ 3 = 240 * (B * L ^ 3) := by ring
    unfold psPhaseQueryBound genPhaseQueryBound
    change 2 * B + 2 * bits2 + 1 + bits2 * stageQueryBound B bits2 (2 * (j + 1) + 8) ≤
      240 * B * L ^ 3
    linarith
  calc psCumQueryBound pS
      ≤ ∑ j ∈ Finset.range pS, 240 * 2 ^ (j + 1) * L ^ 3 := Finset.sum_le_sum hEach
    _ = (∑ j ∈ Finset.range pS, 2 ^ (j + 1)) * (240 * L ^ 3) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ (2 * 2 ^ pS) * (240 * L ^ 3) := Nat.mul_le_mul_right _ (sum_two_pow_succ_le pS)
    _ ≤ (2 * (2 * (Nat.sqrt n + 1))) * (240 * L ^ 3) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (two_pow_psPhaseStar_le n))
    _ = 960 * (Nat.sqrt n + 1) * L ^ 3 := by ring

/-- Explicit `Õ(√n)` RAM step bound for `randomGeneratorsPS.run (psPhaseStar n)`:
`O(√n · (log n + 5)⁴)`. -/
theorem psCumStepBound_le_tildeSqrt (n : ℕ) :
    psCumStepBound (psPhaseStar n) ≤ 400000 * (Nat.sqrt n + 1) * (Nat.log 2 n + 5) ^ 4 := by
  set pS := psPhaseStar n
  set L := Nat.log 2 n + 5
  have hpL : pS ≤ L := by unfold pS psPhaseStar; have := log_sqrt_succ_le n; omega
  have hL5 : 5 ≤ L := by omega
  have hEach : ∀ j ∈ Finset.range pS,
      psPhaseStepBound (j + 1) + 1 ≤ 90000 * 2 ^ (j + 1) * L ^ 4 := by
    intro j hj
    have hjp : j + 1 ≤ L := by have := Finset.mem_range.mp hj; omega
    set B := 2 ^ (j + 1)
    set bitsB := j + 2
    set bits2 := 2 * (j + 1) + 1
    have hB1 : 1 ≤ B := Nat.one_le_pow _ 2 (by omega)
    have hBiL : bitsB ≤ 2 * L := by omega
    have hBi2L : bits2 ≤ 3 * L := by omega
    have hSt := stageStepBound_poly hB1 hL5 hBiL hBi2L (by omega : 2 * (j + 1) + 8 ≤ 5 * L)
    have h4 : bits2 * (stageStepBound B bitsB bits2 (2 * (j + 1) + 8) + 7) ≤
        (3 * L) * (25000 * (B * L ^ 3)) := Nat.mul_le_mul hBi2L hSt
    have h4' : 3 * L * (25000 * (B * L ^ 3)) = 75000 * (B * L ^ 4) := by ring
    have hL2_4 : L ^ 2 ≤ B * L ^ 4 := by
      have : L ^ 2 ≤ L ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      exact le_trans this (Nat.le_mul_of_pos_left _ hB1)
    have hBL_4 : B * L ≤ B * L ^ 4 := by
      have : L ≤ L ^ 4 := by
        calc L = L ^ 1 := (pow_one L).symm
          _ ≤ L ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      exact Nat.mul_le_mul_left B this
    have hL1 : L ≤ B * L := Nat.le_mul_of_pos_left L hB1
    have hB_le : B ≤ B * L := Nat.le_mul_of_pos_right B (by omega)
    have hpre : bitsB * (160 * B + 100) + 120 * B + 40 * bits2 + 220 +
        35 * bits2 * bits2 + 30 * bits2 + 100 + 40 + 1 ≤ 15000 * (B * L ^ 4) := by
      have ha : bitsB * (160 * B + 100) ≤ (2 * L) * (260 * B) := Nat.mul_le_mul hBiL (by omega)
      have hb : 35 * bits2 * bits2 ≤ 35 * (3 * L) * (3 * L) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 35 hBi2L) hBi2L
      have hd : 2 * L * (260 * B) = 520 * (B * L) := by ring
      have he : 35 * (3 * L) * (3 * L) = 315 * L ^ 2 := by ring
      linarith
    have hR : 90000 * B * L ^ 4 = 90000 * (B * L ^ 4) := by ring
    unfold psPhaseStepBound genPhaseStepBound
    change bitsB * (160 * B + 100) + 120 * B + 40 * bits2 + 220 +
      bits2 * (stageStepBound B bitsB bits2 (2 * (j + 1) + 8) + 7) +
      35 * bits2 * bits2 + 30 * bits2 + 100 + 40 + 1 ≤ 90000 * B * L ^ 4
    linarith
  have hSum : ∑ j ∈ Finset.range pS, (psPhaseStepBound (j + 1) + 1) ≤
      360000 * (Nat.sqrt n + 1) * L ^ 4 := by
    calc ∑ j ∈ Finset.range pS, (psPhaseStepBound (j + 1) + 1)
        ≤ ∑ j ∈ Finset.range pS, 90000 * 2 ^ (j + 1) * L ^ 4 := Finset.sum_le_sum hEach
      _ = (∑ j ∈ Finset.range pS, 2 ^ (j + 1)) * (90000 * L ^ 4) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (2 * 2 ^ pS) * (90000 * L ^ 4) := Nat.mul_le_mul_right _ (sum_two_pow_succ_le pS)
      _ ≤ (2 * (2 * (Nat.sqrt n + 1))) * (90000 * L ^ 4) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (two_pow_psPhaseStar_le n))
      _ = 360000 * (Nat.sqrt n + 1) * L ^ 4 := by ring
  unfold psCumStepBound
  have h1 : 30 ≤ 40000 * (Nat.sqrt n + 1) * L ^ 4 := by
    have : 1 ≤ (Nat.sqrt n + 1) * L ^ 4 := Nat.mul_pos (by omega) (pow_pos (by omega) 4)
    nlinarith
  have hsplit : 360000 * (Nat.sqrt n + 1) * L ^ 4 + 40000 * (Nat.sqrt n + 1) * L ^ 4 =
      400000 * (Nat.sqrt n + 1) * L ^ 4 := by ring
  omega

end Papers.arxiv_2606_23162
