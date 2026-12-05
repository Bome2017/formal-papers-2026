module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex May, Philip Verduyn Lunel, "Quantum
   gate lower bounds for loss-tolerant position verification", arXiv:2608.16495,
   https://arxiv.org/abs/2608.16495. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
public import Papers.arxiv_2608_16495.BB84
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptive quantum circuits with mid-circuit measurements

Models the adaptive first-round quantum operations used in Section 4.2 (`main.tex:887–912`) of
Alex May and Philip Verduyn Lunel, *Quantum gate lower bounds for loss-tolerant position
verification* (`arXiv:2608.16495`).

A party acts on `q` qubits (`Fin q → Bool`) using a gate set of size `4` consisting of single- or
two-qubit unitaries (`GateOp`), together with single-qubit computational-basis measurements
(`projBit`). A fixed schedule `sched : List StepKind` records `numGates sched` gate slots and
`numMeas sched` measurement slots; within that schedule, an `AdaptiveCircuit` chooses each gate,
its target wire(s), and each measured wire adaptively as a function of all prior mid-circuit
measurement outcomes.

## Main definitions

* `GateOp`, `GatePlacement`, `GateChoice`: single- and two-qubit gates from a size-`4` gate set
  placed on valid wires of `Fin q`.
* `projBit`: the computational-basis measurement projector onto `s w = b` on a `q`-qubit register.
* `StepKind`, `Transcript`, `AdaptiveCircuit`: schedules, execution transcripts, and adaptive
  circuits with mid-circuit measurements.
* `transcriptOp`, `AdaptiveCircuit.krausOp`: transcript-only operator reconstruction and
  circuit-consistent Kraus operators.
* `RandomizedAdaptiveCircuit`: a finite classical mixture of adaptive circuits, together with its
  local transcript-sampling POVM (`transcriptPOVM`).

## Main results

* `card_transcript_le`: `|Transcript q gateSet sched| ≤ (4 q²)^{C_G} · (2 q)^{C_M}`.
* `logb_card_transcript_le`: `log₂ |Transcript| ≤ (log₂ q + 1) (2 C_G + C_M)` for `1 ≤ q`.
* `AdaptiveCircuit.sum_conjTranspose_mul_krausOp_eq_one`: trace-preserving Kraus completeness.
* `AdaptiveCircuit.krausOp_eq_ite_transcriptOp`: every consistent branch has Kraus operator equal
  to the input-independent `transcriptOp t`.
-/

public section

namespace Papers.arxiv_2608_16495

open Matrix Finset Cslib.Quantum
open scoped ComplexOrder MatrixOrder

/-! ### Single- and two-qubit gates from a size-4 gate set -/

/-- A quantum gate acting on at most two qubits (`1`-qubit or `2`-qubit unitary). -/
inductive GateOp : Type
  /-- A single-qubit unitary gate. -/
  | single (U : Gate 1)
  /-- A two-qubit unitary gate. -/
  | double (U : Gate 2)

/-- Valid wire placement on a `q`-qubit register for a `GateOp`: one wire for a `1`-qubit gate,
or an ordered pair of distinct wires for a `2`-qubit gate. -/
@[expose] def GatePlacement (q : ℕ) : GateOp → Type
  | .single _ => Fin q
  | .double _ => { p : Fin q × Fin q // p.1 ≠ p.2 }

namespace GatePlacement

instance instDecidableEq (q : ℕ) : (op : GateOp) → DecidableEq (GatePlacement q op)
  | .single _ => inferInstanceAs (DecidableEq (Fin q))
  | .double _ => inferInstanceAs (DecidableEq { p : Fin q × Fin q // p.1 ≠ p.2 })

instance instFintype (q : ℕ) : (op : GateOp) → Fintype (GatePlacement q op)
  | .single _ => inferInstanceAs (Fintype (Fin q))
  | .double _ => inferInstanceAs (Fintype { p : Fin q × Fin q // p.1 ≠ p.2 })

/-- Wire embedding `Fin 1 ↪ Fin q` for a single wire. -/
def wireEmb1 {q : ℕ} (w : Fin q) : Fin 1 ↪ Fin q where
  toFun _ := w
  inj' i j _ := Subsingleton.elim i j

/-- Wire embedding `Fin 2 ↪ Fin q` for an ordered pair of distinct wires. -/
def wireEmb2 {q : ℕ} (p : { p : Fin q × Fin q // p.1 ≠ p.2 }) : Fin 2 ↪ Fin q where
  toFun i := if i.val = 0 then p.val.1 else p.val.2
  inj' i j h := by
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd h p.property
    · exact absurd h.symm p.property
    · rfl

/-- The full `q`-qubit unitary matrix obtained by placing `op` on wires `w`. -/
noncomputable def matrix {q : ℕ} : (op : GateOp) → GatePlacement q op →
    unitaryGroup (Fin q → Bool) ℂ
  | .single U, w => place (wireEmb1 w) U
  | .double U, p => place (wireEmb2 p) U

/-- Placement of a single-qubit gate `U` on wire `w`. -/
theorem matrix_single {q : ℕ} (U : Gate 1) (w : Fin q) :
    matrix (.single U) w = place (wireEmb1 w) U := by rfl

/-- Placement of a two-qubit gate `U` on distinct wires `p`. -/
theorem matrix_double {q : ℕ} (U : Gate 2) (p : { p : Fin q × Fin q // p.1 ≠ p.2 }) :
    matrix (.double U) p = place (wireEmb2 p) U := by rfl

/-- Action of `wireEmb1 w`. -/
theorem wireEmb1_apply {q : ℕ} (w : Fin q) (i : Fin 1) : wireEmb1 w i = w := by rfl

/-- Action of `wireEmb2 p` on index `0` and `1`. -/
theorem wireEmb2_apply {q : ℕ} (p : { p : Fin q × Fin q // p.1 ≠ p.2 }) (i : Fin 2) :
    wireEmb2 p i = if i.val = 0 then p.val.1 else p.val.2 := by rfl

/-- Injective encoding of a wire placement into `Fin q × Fin q`. -/
def encode {q : ℕ} : (op : GateOp) → GatePlacement q op → Fin q × Fin q
  | .single _, w => (w, w)
  | .double _, p => p.val

/-- `encode` is injective for every `op : GateOp`. -/
theorem encode_injective {q : ℕ} (op : GateOp) : Function.Injective (encode (q := q) op) := by
  cases op with
  | single _ =>
    intro w₁ w₂ h
    exact congrArg Prod.fst h
  | double _ =>
    intro p₁ p₂ h
    exact Subtype.ext h

end GatePlacement

/-- A gate choice from a fixed size-`4` gate set `gateSet : Fin 4 → GateOp`, paired with a valid
wire placement on `q` qubits. -/
abbrev GateChoice (q : ℕ) (gateSet : Fin 4 → GateOp) : Type :=
  (idx : Fin 4) × GatePlacement q (gateSet idx)

namespace GateChoice

/-- The `q`-qubit unitary matrix of a `GateChoice`. -/
noncomputable def matrix {q : ℕ} {gateSet : Fin 4 → GateOp} (c : GateChoice q gateSet) :
    unitaryGroup (Fin q → Bool) ℂ :=
  GatePlacement.matrix (gateSet c.1) c.2

/-- Matrix of a `GateChoice` in terms of `GatePlacement.matrix`. -/
theorem matrix_eq {q : ℕ} {gateSet : Fin 4 → GateOp} (c : GateChoice q gateSet) :
    c.matrix = GatePlacement.matrix (gateSet c.1) c.2 := by rfl

/-- Encoding of `GateChoice q gateSet` into `Fin 4 × (Fin q × Fin q)`. -/
def encode {q : ℕ} {gateSet : Fin 4 → GateOp} (c : GateChoice q gateSet) :
    Fin 4 × (Fin q × Fin q) :=
  (c.1, GatePlacement.encode (gateSet c.1) c.2)

/-- `GateChoice.encode` is injective. -/
theorem encode_injective {q : ℕ} {gateSet : Fin 4 → GateOp} :
    Function.Injective (encode (q := q) (gateSet := gateSet)) := by
  rintro ⟨i₁, p₁⟩ ⟨i₂, p₂⟩ h
  have hi : i₁ = i₂ := congrArg Prod.fst h
  subst hi
  have hp : GatePlacement.encode (gateSet i₁) p₁ = GatePlacement.encode (gateSet i₁) p₂ :=
    congrArg Prod.snd h
  exact Sigma.ext rfl (heq_of_eq (GatePlacement.encode_injective (gateSet i₁) hp))

/-- Every size-`4` gate set on `q` qubits has at most `4 q²` placed gate choices. -/
theorem card_le (q : ℕ) (gateSet : Fin 4 → GateOp) :
    Fintype.card (GateChoice q gateSet) ≤ 4 * q ^ 2 := by
  calc Fintype.card (GateChoice q gateSet)
      ≤ Fintype.card (Fin 4 × (Fin q × Fin q)) := Fintype.card_le_of_injective _ encode_injective
    _ = 4 * q ^ 2 := by
        rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, sq]

end GateChoice

/-! ### Single-qubit computational-basis measurement projectors -/

/-- Orthogonal projector onto computational basis strings `s : Fin q → Bool` with `s w = b`. -/
def projBit {q : ℕ} (w : Fin q) (b : Bool) : Matrix (Fin q → Bool) (Fin q → Bool) ℂ :=
  Matrix.diagonal fun s => if s w = b then 1 else 0

/-- Entrywise formula for `projBit`. -/
theorem projBit_apply {q : ℕ} (w : Fin q) (b : Bool) (s t : Fin q → Bool) :
    projBit w b s t = if s = t then (if s w = b then 1 else 0) else 0 := by
  simp [projBit, Matrix.diagonal_apply]

/-- `projBit w b` is Hermitian. -/
theorem projBit_conjTranspose {q : ℕ} (w : Fin q) (b : Bool) :
    (projBit w b)ᴴ = projBit w b := by
  ext s t
  simp only [projBit, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases hst : s = t
  · subst hst; split_ifs <;> simp
  · simp [hst, Ne.symm hst]

/-- `projBit w b` is idempotent. -/
theorem projBit_mul_self {q : ℕ} (w : Fin q) (b : Bool) :
    projBit w b * projBit w b = projBit w b := by
  rw [projBit, Matrix.diagonal_mul_diagonal]
  congr 1
  funext s
  split_ifs <;> simp

/-- Summing `projBit w b` over `b ∈ {false, true}` gives the identity matrix. -/
theorem projBit_sum_eq_one {q : ℕ} (w : Fin q) :
    ∑ b : Bool, projBit w b = 1 := by
  ext s t
  rw [Matrix.sum_apply, Fintype.sum_bool]
  simp only [projBit, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hst : s = t
  · subst hst; cases s w <;> simp
  · simp [hst]

/-! ### Schedules, execution transcripts, and adaptive quantum circuits -/

/-- Kind of step in a first-round quantum circuit schedule. -/
inductive StepKind : Type
  /-- Apply a gate from the size-`4` gate set. -/
  | gate
  /-- Measure a single qubit in the computational basis and record the outcome. -/
  | meas
  deriving DecidableEq

/-- Number of gate steps in a schedule `sched`. -/
@[expose] def numGates : List StepKind → ℕ
  | [] => 0
  | .gate :: rest => numGates rest + 1
  | .meas :: rest => numGates rest

/-- Number of single-qubit measurement steps in a schedule `sched`. -/
@[expose] def numMeas : List StepKind → ℕ
  | [] => 0
  | .gate :: rest => numMeas rest
  | .meas :: rest => numMeas rest + 1

/-- Classical transcript of all gates applied (with target wires) and all single-qubit
measurements performed (with target wire and outcome bit) along a schedule `sched`. -/
@[expose] def Transcript (q : ℕ) (gateSet : Fin 4 → GateOp) : List StepKind → Type
  | [] => Unit
  | .gate :: rest => GateChoice q gateSet × Transcript q gateSet rest
  | .meas :: rest => (Fin q × Bool) × Transcript q gateSet rest

namespace Transcript

instance instDecidableEq (q : ℕ) (gateSet : Fin 4 → GateOp) :
    (sched : List StepKind) → DecidableEq (Transcript q gateSet sched)
  | [] => inferInstanceAs (DecidableEq Unit)
  | .gate :: rest =>
    let _ := instDecidableEq q gateSet rest
    inferInstanceAs (DecidableEq (GateChoice q gateSet × Transcript q gateSet rest))
  | .meas :: rest =>
    let _ := instDecidableEq q gateSet rest
    inferInstanceAs (DecidableEq ((Fin q × Bool) × Transcript q gateSet rest))

instance instFintype (q : ℕ) (gateSet : Fin 4 → GateOp) :
    (sched : List StepKind) → Fintype (Transcript q gateSet sched)
  | [] => inferInstanceAs (Fintype Unit)
  | .gate :: rest =>
    let _ := instFintype q gateSet rest
    inferInstanceAs (Fintype (GateChoice q gateSet × Transcript q gateSet rest))
  | .meas :: rest =>
    let _ := instFintype q gateSet rest
    inferInstanceAs (Fintype ((Fin q × Bool) × Transcript q gateSet rest))

/-- Cardinality upper bound `|Transcript q gateSet sched| ≤ (4 q²)^{C_G} · (2 q)^{C_M}`. -/
theorem card_le (q : ℕ) (gateSet : Fin 4 → GateOp) :
    ∀ sched : List StepKind,
      Fintype.card (Transcript q gateSet sched) ≤
        (4 * q ^ 2) ^ numGates sched * (2 * q) ^ numMeas sched
  | [] => by
    change Fintype.card Unit ≤ (4 * q ^ 2) ^ 0 * (2 * q) ^ 0
    simp
  | .gate :: rest => by
    have ih := card_le q gateSet rest
    have hgate := GateChoice.card_le q gateSet
    change Fintype.card (GateChoice q gateSet × Transcript q gateSet rest) ≤ _
    rw [Fintype.card_prod, numGates, numMeas, pow_succ' (4 * q ^ 2)]
    calc Fintype.card (GateChoice q gateSet) * Fintype.card (Transcript q gateSet rest)
        ≤ (4 * q ^ 2) * ((4 * q ^ 2) ^ numGates rest * (2 * q) ^ numMeas rest) :=
          Nat.mul_le_mul hgate ih
      _ = (4 * q ^ 2) * (4 * q ^ 2) ^ numGates rest * (2 * q) ^ numMeas rest := by ring
  | .meas :: rest => by
    have ih := card_le q gateSet rest
    change Fintype.card ((Fin q × Bool) × Transcript q gateSet rest) ≤ _
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, numGates,
      numMeas, pow_succ' (2 * q)]
    calc q * 2 * Fintype.card (Transcript q gateSet rest)
        ≤ (2 * q) * ((4 * q ^ 2) ^ numGates rest * (2 * q) ^ numMeas rest) := by
          rw [Nat.mul_comm q 2]
          exact Nat.mul_le_mul_left _ ih
      _ = (4 * q ^ 2) ^ numGates rest * (2 * q * (2 * q) ^ numMeas rest) := by ring

/-- Logarithmic message-size bound (`main.tex:909–911`): if `qA ≤ q`, `1 ≤ q`, and `Transcript`
is nonempty, then `log₂ |Transcript| ≤ (log₂ q + 1) * (2 C_G + C_M)`. -/
theorem logb_card_le {qA q : ℕ} (hq : 1 ≤ q) (hqA : qA ≤ q) (gateSet : Fin 4 → GateOp)
    (sched : List StepKind) [Nonempty (Transcript qA gateSet sched)] :
    Real.logb 2 (Fintype.card (Transcript qA gateSet sched)) ≤
      (Real.logb 2 q + 1) * (2 * (numGates sched : ℝ) + (numMeas sched : ℝ)) := by
  have hcard_pos : (0 : ℝ) < Fintype.card (Transcript qA gateSet sched) := by
    exact_mod_cast Fintype.card_pos (α := Transcript qA gateSet sched)
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hq
  have hle_nat : Fintype.card (Transcript qA gateSet sched) ≤
      (4 * q ^ 2) ^ numGates sched * (2 * q) ^ numMeas sched := by
    refine (card_le qA gateSet sched).trans ?_
    exact Nat.mul_le_mul
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hqA 2)) _)
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hqA) _)
  have hle_real : (Fintype.card (Transcript qA gateSet sched) : ℝ) ≤
      ((4 : ℝ) * (q : ℝ) ^ 2) ^ numGates sched * ((2 : ℝ) * (q : ℝ)) ^ numMeas sched := by
    exact_mod_cast hle_nat
  have hlog := Real.logb_le_logb_of_le one_lt_two hcard_pos hle_real
  have h4q : (4 : ℝ) * (q : ℝ) ^ 2 = ((2 : ℝ) * (q : ℝ)) ^ 2 := by ring
  rw [h4q, Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
    Real.logb_pow, Real.logb_mul (by norm_num) hq_pos.ne', Real.logb_self_eq_one one_lt_two]
    at hlog
  calc Real.logb 2 (Fintype.card (Transcript qA gateSet sched))
      ≤ _ := hlog
    _ = (Real.logb 2 q + 1) * (2 * (numGates sched : ℝ) + (numMeas sched : ℝ)) := by
        push_cast; ring

end Transcript

/-- Transcript-only Kraus operator `op(t)` reconstructed purely from a transcript `t`
(independent of the party's input `x` or private randomness, `main.tex:908`). -/
noncomputable def transcriptOp {q : ℕ} {gateSet : Fin 4 → GateOp} :
    {sched : List StepKind} → Transcript q gateSet sched →
    Matrix (Fin q → Bool) (Fin q → Bool) ℂ
  | [], () => 1
  | .gate :: _, (choice, rest) => transcriptOp rest * (choice.matrix : Matrix (Fin q → Bool) _ ℂ)
  | .meas :: _, ((w, b), rest) => transcriptOp rest * projBit w b

/-- `transcriptOp` on the empty schedule is the identity matrix. -/
theorem transcriptOp_nil {q : ℕ} {gateSet : Fin 4 → GateOp} :
    transcriptOp (q := q) (gateSet := gateSet) (sched := []) () = 1 := by rfl

/-- `transcriptOp` on a gate step multiplies by `choice.matrix` on the right. -/
theorem transcriptOp_gate {q : ℕ} {gateSet : Fin 4 → GateOp} {rest : List StepKind}
    (choice : GateChoice q gateSet) (t : Transcript q gateSet rest) :
    transcriptOp (sched := .gate :: rest) (choice, t) =
      transcriptOp t * (choice.matrix : Matrix (Fin q → Bool) _ ℂ) := by rfl

/-- `transcriptOp` on a measurement step multiplies by `projBit w b` on the right. -/
theorem transcriptOp_meas {q : ℕ} {gateSet : Fin 4 → GateOp} {rest : List StepKind}
    (w : Fin q) (b : Bool) (t : Transcript q gateSet rest) :
    transcriptOp (sched := .meas :: rest) ((w, b), t) =
      transcriptOp t * projBit w b := by rfl

/-- An adaptive quantum circuit on `q` qubits over a size-`4` gate set `gateSet` following
schedule `sched`, where each gate choice and measurement wire may adapt arbitrarily to all
previous mid-circuit measurement outcomes (`main.tex:439, 905–908`). -/
inductive AdaptiveCircuit (q : ℕ) (gateSet : Fin 4 → GateOp) : List StepKind → Type
  /-- Empty circuit (`I`). -/
  | nil : AdaptiveCircuit q gateSet []
  /-- Apply gate `choice` and continue with `next`. -/
  | gate {rest : List StepKind} (choice : GateChoice q gateSet)
      (next : AdaptiveCircuit q gateSet rest) : AdaptiveCircuit q gateSet (.gate :: rest)
  /-- Measure qubit `wire` in the computational basis and branch on the outcome bit `b`. -/
  | meas {rest : List StepKind} (wire : Fin q)
      (next : Bool → AdaptiveCircuit q gateSet rest) : AdaptiveCircuit q gateSet (.meas :: rest)

namespace AdaptiveCircuit

/-- Produce a witness transcript from any `AdaptiveCircuit` (following outcome `false` on each
measurement), establishing `Nonempty (Transcript q gateSet sched)`. -/
def defaultTranscript {q : ℕ} {gateSet : Fin 4 → GateOp} :
    {sched : List StepKind} → AdaptiveCircuit q gateSet sched → Transcript q gateSet sched
  | [], .nil => ()
  | .gate :: _, .gate choice next => (choice, next.defaultTranscript)
  | .meas :: _, .meas w next => ((w, false), (next false).defaultTranscript)

/-- Whether transcript `t` is consistent with executing adaptive circuit `c`. -/
def consistent {q : ℕ} {gateSet : Fin 4 → GateOp} :
    {sched : List StepKind} → AdaptiveCircuit q gateSet sched →
    Transcript q gateSet sched → Bool
  | [], .nil, () => true
  | .gate :: _, .gate choice next, (g, rest) => decide (g = choice) && next.consistent rest
  | .meas :: _, .meas wire next, ((w, b), rest) => decide (w = wire) && (next b).consistent rest

/-- Consistency of the empty circuit. -/
theorem consistent_nil {q : ℕ} {gateSet : Fin 4 → GateOp} :
    (AdaptiveCircuit.nil (q := q) (gateSet := gateSet)).consistent () = true := by rfl

/-- Consistency of a gate step. -/
theorem consistent_gate {q : ℕ} {gateSet : Fin 4 → GateOp} {rest : List StepKind}
    (choice g : GateChoice q gateSet) (next : AdaptiveCircuit q gateSet rest)
    (t : Transcript q gateSet rest) :
    (AdaptiveCircuit.gate choice next).consistent (g, t) =
      (decide (g = choice) && next.consistent t) := by rfl

/-- Consistency of a measurement step. -/
theorem consistent_meas {q : ℕ} {gateSet : Fin 4 → GateOp} {rest : List StepKind}
    (wire w : Fin q) (b : Bool) (next : Bool → AdaptiveCircuit q gateSet rest)
    (t : Transcript q gateSet rest) :
    (AdaptiveCircuit.meas wire next).consistent ((w, b), t) =
      (decide (w = wire) && (next b).consistent t) := by rfl

/-- The Kraus operator of adaptive circuit `c` on transcript branch `t`: equals `transcriptOp t`
when `c.consistent t = true`, and `0` otherwise. -/
noncomputable def krausOp {q : ℕ} {gateSet : Fin 4 → GateOp} {sched : List StepKind}
    (c : AdaptiveCircuit q gateSet sched) (t : Transcript q gateSet sched) :
    Matrix (Fin q → Bool) (Fin q → Bool) ℂ :=
  if c.consistent t then transcriptOp t else 0

/-- Every consistent branch has Kraus operator equal to the input-independent `transcriptOp t`,
and inconsistent branches vanish. -/
theorem krausOp_eq_ite_transcriptOp {q : ℕ} {gateSet : Fin 4 → GateOp} {sched : List StepKind}
    (c : AdaptiveCircuit q gateSet sched) (t : Transcript q gateSet sched) :
    c.krausOp t = if c.consistent t then transcriptOp t else 0 := by rfl

/-- **Trace-preserving Kraus completeness** of any `AdaptiveCircuit`:
`∑_t K(c, t)ᴴ K(c, t) = 1`. -/
theorem sum_conjTranspose_mul_krausOp_eq_one {q : ℕ} {gateSet : Fin 4 → GateOp} :
    ∀ {sched : List StepKind} (c : AdaptiveCircuit q gateSet sched),
      ∑ t : Transcript q gateSet sched, (c.krausOp t)ᴴ * c.krausOp t = 1
  | [], .nil => by
    change ∑ _ : Unit, (AdaptiveCircuit.nil.krausOp ())ᴴ * AdaptiveCircuit.nil.krausOp () = 1
    simp [krausOp, consistent, transcriptOp]
  | .gate :: rest, .gate choice next => by
    have ih := sum_conjTranspose_mul_krausOp_eq_one next
    change ∑ p : GateChoice q gateSet × Transcript q gateSet rest,
      ((AdaptiveCircuit.gate choice next).krausOp p)ᴴ *
        (AdaptiveCircuit.gate choice next).krausOp p = 1
    rw [Fintype.sum_prod_type, Finset.sum_eq_single choice]
    · have hterm (t : Transcript q gateSet rest) :
          ((AdaptiveCircuit.gate choice next).krausOp (choice, t))ᴴ *
            (AdaptiveCircuit.gate choice next).krausOp (choice, t) =
          (choice.matrix : Matrix (Fin q → Bool) _ ℂ)ᴴ *
            ((next.krausOp t)ᴴ * next.krausOp t) *
            (choice.matrix : Matrix (Fin q → Bool) _ ℂ) := by
        simp only [krausOp, consistent, decide_true, Bool.true_and, transcriptOp]
        split_ifs
        · rw [Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
        · simp
      simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum, ih, Matrix.mul_one]
      exact (Matrix.mem_unitaryGroup_iff').mp choice.matrix.2
    · intro g _ hg
      refine Finset.sum_eq_zero fun t _ => ?_
      simp [krausOp, consistent, hg]
    · simp
  | .meas :: rest, .meas wire next => by
    have ih (b : Bool) := sum_conjTranspose_mul_krausOp_eq_one (next b)
    change ∑ p : (Fin q × Bool) × Transcript q gateSet rest,
      ((AdaptiveCircuit.meas wire next).krausOp p)ᴴ *
        (AdaptiveCircuit.meas wire next).krausOp p = 1
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single wire]
    · have hterm (b : Bool) (t : Transcript q gateSet rest) :
          ((AdaptiveCircuit.meas wire next).krausOp ((wire, b), t))ᴴ *
            (AdaptiveCircuit.meas wire next).krausOp ((wire, b), t) =
          projBit wire b * (((next b).krausOp t)ᴴ * (next b).krausOp t) * projBit wire b := by
        simp only [krausOp, consistent, decide_true, Bool.true_and, transcriptOp]
        split_ifs
        · rw [Matrix.conjTranspose_mul, projBit_conjTranspose]
          simp only [Matrix.mul_assoc]
        · simp
      have hinner (b : Bool) :
          ∑ t : Transcript q gateSet rest,
            ((AdaptiveCircuit.meas wire next).krausOp ((wire, b), t))ᴴ *
              (AdaptiveCircuit.meas wire next).krausOp ((wire, b), t) = projBit wire b := by
        simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum, ih b, Matrix.mul_one,
          projBit_mul_self]
      simp_rw [hinner]
      exact projBit_sum_eq_one wire
    · intro w _ hw
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun t _ => ?_
      simp [krausOp, consistent, hw]
    · simp

end AdaptiveCircuit

/-! ### Randomized adaptive circuits and transcript-sampling POVMs -/

/-- A randomized adaptive quantum circuit on `q` qubits over a size-`4` gate set `gateSet` with
schedule `sched`: chooses a random seed `ω ~ dist` and executes `circuit ω`. -/
structure RandomizedAdaptiveCircuit (q : ℕ) (gateSet : Fin 4 → GateOp)
    (sched : List StepKind) where
  /-- Private classical randomness index type. -/
  Ω : Type
  /-- `Fintype` instance for `Ω`. -/
  [fintypeΩ : Fintype Ω]
  [nonemptyΩ : Nonempty Ω]
  /-- Distribution over private randomness. -/
  dist : PMF Ω
  /-- Adaptive circuit executed on seed `ω`. -/
  circuit : Ω → AdaptiveCircuit q gateSet sched

namespace RandomizedAdaptiveCircuit

variable {q : ℕ} {gateSet : Fin 4 → GateOp} {sched : List StepKind}

instance instFintypeΩ (R : RandomizedAdaptiveCircuit q gateSet sched) : Fintype R.Ω := R.fintypeΩ
instance instNonemptyΩ (R : RandomizedAdaptiveCircuit q gateSet sched) : Nonempty R.Ω := R.nonemptyΩ

/-- A deterministic `AdaptiveCircuit` viewed as a `RandomizedAdaptiveCircuit` with `Ω = Unit`. -/
@[expose] noncomputable def deterministic (c : AdaptiveCircuit q gateSet sched) :
    RandomizedAdaptiveCircuit q gateSet sched where
  Ω := Unit
  dist := PMF.pure ()
  circuit _ := c

/-- Every `RandomizedAdaptiveCircuit` witnesses `Nonempty (Transcript q gateSet sched)`. -/
theorem nonempty_transcript (r : RandomizedAdaptiveCircuit q gateSet sched) :
    Nonempty (Transcript q gateSet sched) :=
  ⟨(r.circuit (Classical.arbitrary r.Ω)).defaultTranscript⟩

/-- Probability weight `α(t) = Pr_ω[circuit ω is consistent with t]` of transcript `t`. -/
noncomputable def consistencyWeight (r : RandomizedAdaptiveCircuit q gateSet sched)
    (t : Transcript q gateSet sched) : ℝ :=
  ∑ ω : r.Ω, if (r.circuit ω).consistent t then (r.dist ω).toReal else 0

/-- `consistencyWeight r t ≥ 0`. -/
theorem consistencyWeight_nonneg (r : RandomizedAdaptiveCircuit q gateSet sched)
    (t : Transcript q gateSet sched) : 0 ≤ r.consistencyWeight t := by
  refine Finset.sum_nonneg fun ω _ => ?_
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- Local POVM on `Fin q → Bool` that outputs the classical transcript `t` obtained by executing
`r` (`E_t = α(t) · op(t)ᴴ op(t)`), used by Alice and Bob in the `SMP*` reduction
(`main.tex:906–908`). -/
noncomputable def transcriptPOVM (r : RandomizedAdaptiveCircuit q gateSet sched) :
    POVM (Transcript q gateSet sched) (Fin q → Bool) where
  effect t := ((r.consistencyWeight t : ℝ) : ℂ) • ((transcriptOp t)ᴴ * transcriptOp t)
  posSemidef t :=
    posSemidef_ofReal_smul (Matrix.posSemidef_conjTranspose_mul_self (transcriptOp t))
      (r.consistencyWeight_nonneg t)
  sum_effect := by
    have hterm (t : Transcript q gateSet sched) :
        ((r.consistencyWeight t : ℝ) : ℂ) • ((transcriptOp t)ᴴ * transcriptOp t) =
        ∑ ω : r.Ω, ((r.dist ω).toReal : ℂ) •
          (((r.circuit ω).krausOp t)ᴴ * (r.circuit ω).krausOp t) := by
      dsimp only [consistencyWeight]
      rw [Complex.ofReal_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun ω _ => ?_
      dsimp only [AdaptiveCircuit.krausOp]
      split_ifs <;> simp
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hinner (ω : r.Ω) :
        ∑ t : Transcript q gateSet sched,
          ((r.dist ω).toReal : ℂ) • (((r.circuit ω).krausOp t)ᴴ * (r.circuit ω).krausOp t) =
        ((r.dist ω).toReal : ℂ) • (1 : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) := by
      rw [← Finset.smul_sum, (r.circuit ω).sum_conjTranspose_mul_krausOp_eq_one]
    simp_rw [hinner, ← Finset.sum_smul, ← Complex.ofReal_sum]
    have hsum : ∑ ω : r.Ω, r.dist ω = 1 := by
      simpa only [tsum_fintype] using r.dist.tsum_coe
    have hne : ∀ ω ∈ (Finset.univ : Finset r.Ω), r.dist ω ≠ ⊤ :=
      fun ω _ => r.dist.apply_ne_top ω
    rw [← ENNReal.toReal_sum hne, hsum, ENNReal.toReal_one, Complex.ofReal_one, one_smul]

/-- Effect formula for `transcriptPOVM`. -/
theorem transcriptPOVM_effect (r : RandomizedAdaptiveCircuit q gateSet sched)
    (t : Transcript q gateSet sched) :
    r.transcriptPOVM.effect t =
      ((r.consistencyWeight t : ℝ) : ℂ) • ((transcriptOp t)ᴴ * transcriptOp t) := by rfl

/-- Kraus operator of the randomized circuit indexed by `(ω, t) : r.Ω × Transcript`. -/
noncomputable def krausOp (r : RandomizedAdaptiveCircuit q gateSet sched)
    (ωt : r.Ω × Transcript q gateSet sched) : Matrix (Fin q → Bool) (Fin q → Bool) ℂ :=
  ((Real.sqrt (r.dist ωt.1).toReal : ℝ) : ℂ) • (r.circuit ωt.1).krausOp ωt.2

/-- On a deterministic circuit, `krausOp ((), t)` equals `c.krausOp t`. -/
theorem deterministic_krausOp (c : AdaptiveCircuit q gateSet sched)
    (t : Transcript q gateSet sched) :
    (deterministic c).krausOp ((), t) = c.krausOp t := by
  dsimp only [krausOp, deterministic]
  simp [PMF.pure_apply]

/-- Summing a quadratic Kraus action over private randomness `ω` collapses to multiplying the
transcript-only operator action by `r.consistencyWeight t`. -/
theorem sum_krausOp_quad_factor (r : RandomizedAdaptiveCircuit q gateSet sched)
    (t : Transcript q gateSet sched) {α : Type*} [AddCommMonoid α] [Module ℂ α] (v : α) :
    ∑ ω : r.Ω,
        (((Real.sqrt (r.dist ω).toReal : ℝ) : ℂ) * ((Real.sqrt (r.dist ω).toReal : ℝ) : ℂ)) •
          (if (r.circuit ω).consistent t then v else 0) =
      ((r.consistencyWeight t : ℝ) : ℂ) • v := by
  dsimp only [consistencyWeight]
  rw [Complex.ofReal_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun ω _ => ?_
  split_ifs
  · rw [← Complex.ofReal_mul, Real.mul_self_sqrt ENNReal.toReal_nonneg]
  · simp

/-- Explicit factorized formula for `r.krausOp (ω, t)`. -/
theorem krausOp_eq_smul_ite (r : RandomizedAdaptiveCircuit q gateSet sched)
    (ω : r.Ω) (t : Transcript q gateSet sched) :
    r.krausOp (ω, t) =
      ((Real.sqrt (r.dist ω).toReal : ℝ) : ℂ) •
        (if (r.circuit ω).consistent t then transcriptOp t else 0) := by rfl

/-- Trace-preserving Kraus completeness of `RandomizedAdaptiveCircuit.krausOp`. -/
theorem krausOp_tp (r : RandomizedAdaptiveCircuit q gateSet sched) :
    ∑ ωt : r.Ω × Transcript q gateSet sched, (r.krausOp ωt)ᴴ * r.krausOp ωt = 1 := by
  rw [Fintype.sum_prod_type]
  have hinner (ω : r.Ω) :
      ∑ t : Transcript q gateSet sched, (r.krausOp (ω, t))ᴴ * r.krausOp (ω, t) =
        ((r.dist ω).toReal : ℂ) • (1 : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) := by
    have hterm (t : Transcript q gateSet sched) :
        (r.krausOp (ω, t))ᴴ * r.krausOp (ω, t) =
        ((r.dist ω).toReal : ℂ) • (((r.circuit ω).krausOp t)ᴴ * (r.circuit ω).krausOp t) := by
      dsimp only [krausOp]
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt ENNReal.toReal_nonneg]
    simp_rw [hterm, ← Finset.smul_sum, (r.circuit ω).sum_conjTranspose_mul_krausOp_eq_one]
  simp_rw [hinner, ← Finset.sum_smul, ← Complex.ofReal_sum]
  have hsum : ∑ ω : r.Ω, r.dist ω = 1 := by
    simpa only [tsum_fintype] using r.dist.tsum_coe
  have hne : ∀ ω ∈ (Finset.univ : Finset r.Ω), r.dist ω ≠ ⊤ :=
    fun ω _ => r.dist.apply_ne_top ω
  rw [← ENNReal.toReal_sum hne, hsum, ENNReal.toReal_one, Complex.ofReal_one, one_smul]

end RandomizedAdaptiveCircuit

end Papers.arxiv_2608_16495
