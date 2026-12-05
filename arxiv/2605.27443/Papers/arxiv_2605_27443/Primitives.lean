module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahim Ulgen, Hasan Ozgur Cildiroglu, Oğuz
   Yayla, "Quantum Circuit Realization and Grover Cryptanalysis of the Hybrid ARX-SPN Cipher
   GFSPX", arXiv:2605.27443, https://arxiv.org/abs/2605.27443, DOI:
   https://doi.org/10.1088/1402-4896/ae86c7. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_27443.GFSPX
public import Papers.arxiv_2605_27443.RevCircuit
import Mathlib.Tactic.FinCases

/-!
# Quantum Circuit Primitives for GFSPX

This module formalizes Section 3 (`sec3`, `main.tex:219-325`) of Ulgen, Cildiroglu, and Yayla
(`arXiv:2605.27443`), constructing executable, well-formed `Cslib.Quantum.Circuit` realizations
for every GFSPX primitive and proving both their unitary basis-state correctness on
`Cslib.Quantum.Qubits` and their exact gate counts and depths (Table 3, `main.tex:329-371`).

## Main definitions

* `Papers.arxiv_2605_27443.majGate`, `uma3Gate`, `cuccaroModAdder`: general `n`-bit (`n ≥ 3`)
  modulo-`2^n` Cuccaro ripple-carry adder on `2n + 1` qubits (`main.tex:246-252`).
* `Papers.arxiv_2605_27443.f1Circuit`, `f1InvCircuit`: 33-qubit ARX `F₁` and uncomputation
  `F₁⁻¹` circuits (`main.tex:244-255`).
* `Papers.arxiv_2605_27443.sboxCircuit`, `sboxInvCircuit`: 4-qubit PRESENT `S`-box (2 NOT,
  5 CNOT, 4 CCNOT, 2 SWAP, Selinger depth 33) and inverse `S⁻¹` (`main.tex:260-269, 338`).
* `Papers.arxiv_2605_27443.pLayerCircuit`, `pLayerInvCircuit`: 32-qubit `P`-layer using 24 SWAP
  gates in 4 parallel layers of 6 disjoint SWAPs (CNOT depth 12) (`main.tex:271-285, 342`).
* `Papers.arxiv_2605_27443.f2Circuit`, `f2InvCircuit`: 64-qubit SPN `F₂` and `F₂⁻¹` circuits
  (`main.tex:256-292, 351`).
* `Papers.arxiv_2605_27443.keyScheduleCircuit`: 128-qubit dynamic key-schedule circuit using 127
  SWAPs in 7 parallel layers (`≤ 9`), 2 parallel `S`-boxes, and round-counter `NOT` gates
  (`main.tex:294-323, 344`).

## Main results

* `Papers.arxiv_2605_27443.cuccaroModAdder_correct`, `countsOf_cuccaroModAdder`: general `n`-bit
  modulo-`2^n` unitary addition correctness (`|a, b, 0⟩ ↦ |a, (a + b) mod 2^n, 0⟩`) with exact
  counts `(2n - 6 NOT, 5n - 8 CNOT, 2n - 3 CCNOT, 0 SWAP)` (`≤ 5n - 7` CNOTs).
* `Papers.arxiv_2605_27443.f1_feistel_uncompute_correct`, `countsOf_f1Circuit`: exact Feistel
  `F₁` XOR-accumulation with full input and 17-ancilla restoration.
* `Papers.arxiv_2605_27443.sboxCircuit_correct`, `countsOf_sboxCircuit`,
  `depth_sboxCircuit`: exact functional correctness, gate counts `(2, 5, 4, 2)`, and Selinger
  depth `33` of `sboxCircuit`.
* `Papers.arxiv_2605_27443.pLayerCircuit_correct`, `countsOf_pLayerCircuit`,
  `depth_pLayerCircuit`: exact `P`-layer correctness, `24` SWAPs, and CNOT depth `12`.
* `Papers.arxiv_2605_27443.f2Circuit_correct`, `countsOf_f2Circuit`: exact `F₂` correctness and
  gate counts `(16, 72, 32, 40)`.
* `Papers.arxiv_2605_27443.keyScheduleCircuit_correct`, `countsOf_keyScheduleCircuit`: exact
  key-schedule correctness and gate counts `(4 + RC, 10, 8, 131)`.
-/

public section

namespace Papers.arxiv_2605_27443

open Cslib.Quantum
open Cslib.BitString

/-! ### 1. General `n`-Bit Modulo-`2^n` Cuccaro Ripple-Carry Adder (`main.tex:246-252`) -/

/-- Majority carry function `MAJ(a, b, c) = ab ⊕ ac ⊕ bc` (`main.tex:248`). -/
@[expose] def majBool (a b c : Bool) : Bool :=
  (a && b) ^^ (a && c) ^^ (b && c)

/-- In-place Cuccaro Majority (`MAJ`) subroutine on wires `(c, bi, ai)`: 2 `CNOT`s and 1 `CCNOT`
(`main.tex:248`). -/
@[expose] def majGate (c bi ai : ℕ) : List RevGate :=
  [.cnot ai bi, .cnot ai c, .ccnot c bi ai]

/-- Cuccaro 3-CNOT UnMajority-and-Add (`UMA`) subroutine on wires `(c, bi, ai)`: 2 `NOT`s,
3 `CNOT`s, and 1 `CCNOT` (`main.tex:248-250`). -/
@[expose] def uma3Gate (c bi ai : ℕ) : List RevGate :=
  [.cnot c bi, .not bi, .ccnot c bi ai, .not bi, .cnot ai c, .cnot ai bi]

/-- Terminal two-bit modulo-`2^n` core for bits `n - 2` and `n - 1` (omitting `c_n`): 6 `CNOT`s
and 1 `CCNOT`, computing `s_{n-2}` and `s_{n-1}` without overwriting `a_{n-2}` (`main.tex:250`). -/
@[expose] def cuccaroTopBlock (n prev : ℕ) : List RevGate :=
  [ .cnot (n - 2) (2 * n - 2),
    .cnot (n - 2) prev,
    .cnot (n - 2) (2 * n - 1),
    .ccnot prev (2 * n - 2) (2 * n - 1),
    .cnot (n - 2) prev,
    .cnot prev (2 * n - 2),
    .cnot (n - 1) (2 * n - 1) ]

/-- Recursive ripple core for bits `i, ..., n - 1` of the `n`-bit modulo-`2^n` Cuccaro adder,
receiving carry-in on wire `prev`. -/
@[expose] def cuccaroCore (n : ℕ) : ℕ → ℕ → ℕ → List RevGate
  | 0, _, prev => cuccaroTopBlock n prev
  | d + 1, i, prev =>
    majGate prev (n + i) i ++ cuccaroCore n d (i + 1) i ++ uma3Gate prev (n + i) i

/-- Full `n`-bit (`n ≥ 3`) modulo-`2^n` Cuccaro ripple-carry adder on `2n + 1` qubits:
`a[0..n-1] = 0..n-1`, `b[0..n-1] = n..2n-1`, carry ancilla `c₀ = 2n` (`main.tex:246-252`). -/
@[expose] def cuccaroModAdder (n : ℕ) : List RevGate :=
  [.ccnot 0 n (2 * n)] ++ cuccaroCore n (n - 3) 1 (2 * n) ++ [.ccnot 0 n (2 * n), .cnot 0 n]

/-- Pack two `n`-bit operands `(a, b)` and 1 carry ancilla bit `c` into a `(2n + 1)`-qubit
computational basis state. -/
@[expose] def packAdderState {n : ℕ} (a b : BitVec n) (c : Bool) : Fin (2 * n + 1) → Bool :=
  fun q =>
    if q.val < n then a.getLsbD q.val
    else if q.val < 2 * n then b.getLsbD (q.val - n)
    else c

private theorem countsOf_cuccaroCore (n d i prev : ℕ) :
    countsOf (cuccaroCore n d i prev) = ⟨2 * d, 5 * d + 6, 2 * d + 1, 0⟩ := by
  induction d generalizing i prev with
  | zero =>
    rfl
  | succ d ih =>
    simp only [cuccaroCore, countsOf_append, ih]
    have hmaj : countsOf (majGate prev (n + i) i) = ⟨0, 2, 1, 0⟩ := rfl
    have huma : countsOf (uma3Gate prev (n + i) i) = ⟨2, 3, 1, 0⟩ := rfl
    rw [hmaj, huma]
    ext <;> simp only [ResourceCounts.notCount_add, ResourceCounts.cnotCount_add,
      ResourceCounts.ccnotCount_add, ResourceCounts.swapCount_add] <;> omega

/-- Exact gate counts of `cuccaroModAdder n` for every `n ≥ 3`:
`2n - 6` `NOT`, `5n - 8` `CNOT` (`≤ 5n - 7`), `2n - 3` `CCNOT`, and `0` `SWAP` gates
(`main.tex:250, 252`). -/
theorem countsOf_cuccaroModAdder {n : ℕ} (hn : 3 ≤ n) :
    countsOf (cuccaroModAdder n) = ⟨2 * n - 6, 5 * n - 8, 2 * n - 3, 0⟩ := by
  simp only [cuccaroModAdder, countsOf_append, countsOf_cuccaroCore]
  have hpre : countsOf [.ccnot 0 n (2 * n)] = ⟨0, 0, 1, 0⟩ := rfl
  have hpost : countsOf [.ccnot 0 n (2 * n), .cnot 0 n] = ⟨0, 1, 1, 0⟩ := rfl
  rw [hpre, hpost]
  ext <;> simp only [ResourceCounts.notCount_add, ResourceCounts.cnotCount_add,
    ResourceCounts.ccnotCount_add, ResourceCounts.swapCount_add] <;> omega

/-- Specialized 16-bit arithmetic layer counts: `26 NOT`, `72 CNOT` (`≤ 73`), `29 CCNOT`,
`0 SWAP` (`main.tex:252, 347`). -/
theorem countsOf_cuccaroModAdder_16 :
    countsOf (cuccaroModAdder 16) = ⟨26, 72, 29, 0⟩ :=
  countsOf_cuccaroModAdder (by omega)

private theorem wellFormedList_cuccaroCore {n d i prev : ℕ}
    (hd : i + d + 2 = n) (hprev_lt : prev < 2 * n + 1)
    (hprev_a : ∀ j, i ≤ j → j < n → prev ≠ j)
    (hprev_b : ∀ j, i ≤ j → j < n → prev ≠ n + j) :
    WellFormedList (2 * n + 1) (cuccaroCore n d i prev) := by
  induction d generalizing i prev with
  | zero =>
    intro g hg
    simp only [cuccaroCore, cuccaroTopBlock, List.mem_cons, List.not_mem_nil, or_false] at hg
    have hp1 : prev ≠ n - 2 := hprev_a (n - 2) (by omega) (by omega)
    have hp2 : prev ≠ 2 * n - 2 := by
      have := hprev_b (n - 2) (by omega) (by omega); omega
    have hp3 : prev ≠ 2 * n - 1 := by
      have := hprev_b (n - 1) (by omega) (by omega); omega
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [RevGate.wellFormed_cnot, RevGate.wellFormed_ccnot] <;> omega
  | succ d ih =>
    rw [cuccaroCore, wellFormedList_append, wellFormedList_append]
    have hpa : prev ≠ i := hprev_a i (by omega) (by omega)
    have hpb : prev ≠ n + i := hprev_b i (by omega) (by omega)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro g hg
      simp only [majGate, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl <;>
        simp only [RevGate.wellFormed_cnot, RevGate.wellFormed_ccnot] <;> omega
    · exact ih (by omega) (by omega) (fun j hj _ => by omega) (fun j hj _ => by omega)
    · intro g hg
      simp only [uma3Gate, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [RevGate.wellFormed_not, RevGate.wellFormed_cnot, RevGate.wellFormed_ccnot] <;>
        omega

/-- `cuccaroModAdder n` is well-formed on `2n + 1` qubits for every `n ≥ 3`. -/
theorem wellFormedList_cuccaroModAdder {n : ℕ} (hn : 3 ≤ n) :
    WellFormedList (2 * n + 1) (cuccaroModAdder n) := by
  rw [cuccaroModAdder, wellFormedList_append, wellFormedList_append]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro g hg
    obtain rfl := List.mem_singleton.mp hg
    rw [RevGate.wellFormed_ccnot]; omega
  · exact wellFormedList_cuccaroCore (by omega) (by omega)
      (fun j _ hj => by omega) (fun j _ hj => by omega)
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;>
      simp only [RevGate.wellFormed_cnot, RevGate.wellFormed_ccnot] <;> omega

private theorem ite_pos {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by simp only [h, ↓reduceIte]
private theorem ite_neg {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by simp only [h, ↓reduceIte]
private theorem dite_pos {α : Sort*} {p : Prop} [Decidable p] {a : p → α} {b : ¬ p → α} (h : p) :
    (if hp : p then a hp else b hp) = a h := by simp only [h, ↓reduceDIte]
private theorem dite_neg {α : Sort*} {p : Prop} [Decidable p] {a : p → α} {b : ¬ p → α} (h : ¬ p) :
    (if hp : p then a hp else b hp) = b h := by simp only [h, ↓reduceDIte]

private theorem readBit_majGate {m c bi ai : ℕ}
    (hc : c < m) (hb : bi < m) (ha : ai < m)
    (hcb : c ≠ bi) (hca : c ≠ ai) (hba : bi ≠ ai)
    (x : Fin m → Bool) (q : ℕ) :
    readBit (evalBits (majGate c bi ai) x) q =
      if q = ai then majBool (readBit x ai) (readBit x bi) (readBit x c)
      else if q = bi then readBit x bi ^^ readBit x ai
      else if q = c then readBit x c ^^ readBit x ai
      else readBit x q := by
  simp only [majGate, evalBits_cons, evalBits_nil,
    RevGate.readBit_evalStep_ccnot ha, RevGate.readBit_evalStep_cnot hc,
    RevGate.readBit_evalStep_cnot hb]
  by_cases hqa : q = ai
  · subst hqa
    simp only [↓reduceIte, decide_true, Bool.true_and, hcb, hca.symm, hba.symm, hcb.symm,
      decide_false, Bool.false_and, Bool.xor_false, majBool]
    cases readBit x q <;> cases readBit x bi <;> cases readBit x c <;> rfl
  · by_cases hqb : q = bi
    · subst hqb
      simp only [hqa, ↓reduceIte, hcb.symm, decide_true, decide_false, Bool.true_and,
        Bool.false_and, Bool.xor_false]
    · by_cases hqc : q = c
      · subst hqc
        simp only [hqa, hqb, hba.symm, ↓reduceIte, decide_true, decide_false, Bool.true_and,
          Bool.false_and, Bool.xor_false]
      · simp only [hqa, hqb, hqc, ↓reduceIte, decide_false, Bool.false_and, Bool.xor_false]

private theorem readBit_uma3Gate {m c bi ai : ℕ}
    (hc : c < m) (hb : bi < m) (ha : ai < m)
    (hcb : c ≠ bi) (hca : c ≠ ai) (hba : bi ≠ ai)
    (x : Fin m → Bool) (a0 b0 c0 : Bool)
    (hxa : readBit x ai = majBool a0 b0 c0)
    (hxb : readBit x bi = (b0 ^^ a0))
    (hxc : readBit x c = (c0 ^^ a0)) (q : ℕ) :
    readBit (evalBits (uma3Gate c bi ai) x) q =
      if q = ai then a0
      else if q = bi then a0 ^^ b0 ^^ c0
      else if q = c then c0
      else readBit x q := by
  simp only [uma3Gate, evalBits_cons, evalBits_nil,
    RevGate.readBit_evalStep_cnot hb, RevGate.readBit_evalStep_cnot hc,
    RevGate.readBit_evalStep_not hb, RevGate.readBit_evalStep_ccnot ha]
  by_cases hqa : q = ai
  · subst hqa
    simp only [↓reduceIte, decide_true, Bool.true_and, hcb, hca.symm, hba.symm,
      decide_false, Bool.false_and, Bool.xor_false, hxa, hxb, hxc, majBool]
    cases a0 <;> cases b0 <;> cases c0 <;> rfl
  · by_cases hqb : q = bi
    · subst hqb
      simp only [hqa, ↓reduceIte, decide_true, Bool.true_and, hcb, hca.symm, hba.symm,
        hcb.symm, decide_false, Bool.false_and, Bool.xor_false, hxa, hxb, hxc, majBool]
      cases a0 <;> cases b0 <;> cases c0 <;> rfl
    · by_cases hqc : q = c
      · subst hqc
        simp only [hqa, hqb, hba.symm, ↓reduceIte, decide_true, Bool.true_and,
          decide_false, Bool.false_and, Bool.xor_false, hxa, hxb, hxc, majBool]
        cases a0 <;> cases b0 <;> cases c0 <;> rfl
      · simp only [hqa, hqb, hqc, ↓reduceIte, decide_false, Bool.false_and, Bool.xor_false]

/-- Ripple carry bit starting from initial carry `cin` at bit offset `start`. -/
private def rippleCarryFrom (a b : ℕ → Bool) (start : ℕ) (cin : Bool) : ℕ → Bool
  | 0 => cin
  | k + 1 => majBool (a (start + k)) (b (start + k)) (rippleCarryFrom a b start cin k)

private theorem rippleCarryFrom_succ_start (a b : ℕ → Bool) (start : ℕ) (cin : Bool) (k : ℕ) :
    rippleCarryFrom a b start cin (k + 1) =
      rippleCarryFrom a b (start + 1) (majBool (a start) (b start) cin) k := by
  induction k with
  | zero =>
    simp [rippleCarryFrom]
  | succ k ih =>
    change majBool (a (start + (k + 1))) (b (start + (k + 1)))
        (rippleCarryFrom a b start cin (k + 1)) =
      majBool (a (start + 1 + k)) (b (start + 1 + k))
        (rippleCarryFrom a b (start + 1) (majBool (a start) (b start) cin) k)
    rw [ih, show start + (k + 1) = start + 1 + k by omega]

private theorem evalBits_cuccaroCore {n d i prev : ℕ}
    (hd : i + d + 2 = n) (hprev_lt : prev < 2 * n + 1)
    (hprev_a : ∀ j, i ≤ j → j < n → prev ≠ j)
    (hprev_b : ∀ j, i ≤ j → j < n → prev ≠ n + j)
    (x : Fin (2 * n + 1) → Bool) (q : ℕ) :
    readBit (evalBits (cuccaroCore n d i prev) x) q =
      if _h : n + i ≤ q ∧ q < 2 * n then
        readBit x (q - n) ^^ readBit x q ^^
          rippleCarryFrom (readBit x) (fun j => readBit x (n + j)) i (readBit x prev)
            (q - (n + i))
      else
        readBit x q := by
  induction d generalizing i prev x q with
  | zero =>
    have hi_eq : i = n - 2 := by omega
    have h1 : n - 2 < 2 * n + 1 := by omega
    have h2 : n - 1 < 2 * n + 1 := by omega
    have h3 : 2 * n - 2 < 2 * n + 1 := by omega
    have h4 : 2 * n - 1 < 2 * n + 1 := by omega
    have hp1 : prev ≠ n - 2 := hprev_a (n - 2) (by omega) (by omega)
    have hp2 : prev ≠ 2 * n - 2 := by
      have := hprev_b (n - 2) (by omega) (by omega); omega
    have hp3 : prev ≠ 2 * n - 1 := by
      have := hprev_b (n - 1) (by omega) (by omega); omega
    have hp4 : prev ≠ n - 1 := hprev_a (n - 1) (by omega) (by omega)
    simp only [cuccaroCore, cuccaroTopBlock, evalBits_cons, evalBits_nil,
      RevGate.readBit_evalStep_cnot h4, RevGate.readBit_evalStep_cnot h3,
      RevGate.readBit_evalStep_cnot hprev_lt, RevGate.readBit_evalStep_ccnot h4]
    by_cases hq1 : q = 2 * n - 2
    · subst hq1
      have hcond : n + i ≤ 2 * n - 2 ∧ 2 * n - 2 < 2 * n := by omega
      have hsub : 2 * n - 2 - (n + i) = 0 := by omega
      have hsubn : 2 * n - 2 - n = n - 2 := by omega
      rw [dite_pos hcond, hsub, hsubn, rippleCarryFrom]
      simp only [show 2 * n - 2 ≠ 2 * n - 1 by omega, show 2 * n - 2 ≠ prev from hp2.symm,
        show prev ≠ 2 * n - 2 from hp2, show n - 2 ≠ 2 * n - 2 by omega,
        show n - 2 ≠ prev from hp1.symm, show prev ≠ 2 * n - 1 from hp3,
        show n - 2 ≠ 2 * n - 1 by omega, decide_true, decide_false,
        Bool.true_and, Bool.false_and, Bool.xor_false]
      cases readBit x (n - 2) <;> cases readBit x (2 * n - 2) <;> cases readBit x prev <;> rfl
    · by_cases hq2 : q = 2 * n - 1
      · subst hq2
        have hcond : n + i ≤ 2 * n - 1 ∧ 2 * n - 1 < 2 * n := by omega
        have hsub : 2 * n - 1 - (n + i) = 1 := by omega
        have hsubn : 2 * n - 1 - n = n - 1 := by omega
        rw [dite_pos hcond, hsub, hsubn]
        simp only [rippleCarryFrom, show i + 0 = n - 2 by omega,
          show n + (n - 2) = 2 * n - 2 by omega, majBool,
          show 2 * n - 1 ≠ 2 * n - 2 by omega, show 2 * n - 1 ≠ prev from hp3.symm,
          show 2 * n - 2 ≠ 2 * n - 1 by omega, show 2 * n - 2 ≠ prev from hp2.symm,
          show n - 1 ≠ 2 * n - 2 by omega, show n - 1 ≠ prev from hp4.symm,
          show n - 1 ≠ 2 * n - 1 by omega, show prev ≠ 2 * n - 2 from hp2,
          show n - 2 ≠ 2 * n - 2 by omega, show n - 2 ≠ prev from hp1.symm,
          show n - 2 ≠ 2 * n - 1 by omega, show prev ≠ 2 * n - 1 from hp3,
          decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.xor_false]
        cases readBit x (n - 1) <;> cases readBit x (2 * n - 1) <;>
          cases readBit x (n - 2) <;> cases readBit x (2 * n - 2) <;>
          cases readBit x prev <;> rfl
      · have hnot : ¬ (n + i ≤ q ∧ q < 2 * n) := by omega
        rw [dite_neg hnot]
        by_cases hqp : q = prev
        · subst q
          simp only [hq1, hq2, hp1.symm,
            show n - 2 ≠ 2 * n - 2 by omega, show n - 2 ≠ 2 * n - 1 by omega,
            show 2 * n - 2 ≠ prev from hp2.symm, show 2 * n - 2 ≠ 2 * n - 1 by omega,
            decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.xor_false]
          cases readBit x prev <;> cases readBit x (n - 2) <;> rfl
        · simp [hq1, hq2, hqp]
  | succ d ih =>
    have hpa : prev ≠ i := hprev_a i (by omega) (by omega)
    have hpb : prev ≠ n + i := hprev_b i (by omega) (by omega)
    have hi_lt : i < 2 * n + 1 := by omega
    have hni_lt : n + i < 2 * n + 1 := by omega
    simp only [cuccaroCore, evalBits_append]
    set y1 := evalBits (majGate prev (n + i) i) x
    set y2 := evalBits (cuccaroCore n d (i + 1) i) y1
    have hy1 : ∀ r, readBit y1 r =
        if r = i then majBool (readBit x i) (readBit x (n + i)) (readBit x prev)
        else if r = n + i then readBit x (n + i) ^^ readBit x i
        else if r = prev then readBit x prev ^^ readBit x i
        else readBit x r :=
      fun r => readBit_majGate hprev_lt hni_lt hi_lt hpb hpa (by omega) x r
    have hy2 : ∀ r, readBit y2 r =
        if h : n + (i + 1) ≤ r ∧ r < 2 * n then
          readBit y1 (r - n) ^^ readBit y1 r ^^
            rippleCarryFrom (readBit y1) (fun j => readBit y1 (n + j)) (i + 1) (readBit y1 i)
              (r - (n + (i + 1)))
        else readBit y1 r :=
      fun r => ih (by omega) hi_lt (fun j hj _ => by omega) (fun j hj _ => by omega) y1 r
    have hy2_i : readBit y2 i = majBool (readBit x i) (readBit x (n + i)) (readBit x prev) := by
      rw [hy2 i, dite_neg (by omega), hy1 i, ite_pos rfl]
    have hy2_ni : readBit y2 (n + i) = (readBit x (n + i) ^^ readBit x i) := by
      rw [hy2 (n + i), dite_neg (by omega), hy1 (n + i), ite_neg (by omega), ite_pos rfl]
    have hy2_p : readBit y2 prev = (readBit x prev ^^ readBit x i) := by
      rw [hy2 prev, dite_neg (fun h => hprev_b (prev - n) (by omega) (by omega) (by omega)),
        hy1 prev, ite_neg hpa, ite_neg hpb, ite_pos rfl]
    rw [readBit_uma3Gate hprev_lt hni_lt hi_lt hpb hpa (by omega) y2
      (readBit x i) (readBit x (n + i)) (readBit x prev) hy2_i hy2_ni hy2_p q]
    by_cases hqi : q = i
    · subst hqi
      rw [ite_pos rfl, dite_neg (by omega)]
    · by_cases hqni : q = n + i
      · subst hqni
        rw [ite_neg hqi, ite_pos rfl, dite_pos (by omega)]
        simp only [show n + i - n = i by omega, show n + i - (n + i) = 0 by omega,
          rippleCarryFrom]
      · by_cases hqp : q = prev
        · subst q
          rw [ite_neg hqi, ite_neg hqni, ite_pos rfl,
            dite_neg (fun h => hprev_b (prev - n) (by omega) (by omega) (by omega))]
        · rw [ite_neg hqi, ite_neg hqni, ite_neg hqp, hy2 q]
          by_cases hhi : n + (i + 1) ≤ q ∧ q < 2 * n
          · rw [dite_pos hhi, dite_pos (by omega)]
            have hy1_qn : readBit y1 (q - n) = readBit x (q - n) := by
              rw [hy1, ite_neg (by omega), ite_neg (by omega),
                ite_neg (fun h => hprev_a (q - n) (by omega) (by omega) h.symm)]
            have hy1_q : readBit y1 q = readBit x q := by
              rw [hy1, ite_neg hqi, ite_neg hqni, ite_neg hqp]
            have hrc_eq : ∀ k, i + 1 + k < n →
                rippleCarryFrom (readBit y1) (fun j => readBit y1 (n + j))
                  (i + 1) (readBit y1 i) k =
                rippleCarryFrom (readBit x) (fun j => readBit x (n + j))
                  i (readBit x prev) (k + 1) := by
              intro k hk
              rw [rippleCarryFrom_succ_start]
              induction k with
              | zero =>
                rw [rippleCarryFrom, rippleCarryFrom, hy1 i, ite_pos rfl]
              | succ k ihk =>
                simp only [rippleCarryFrom]
                rw [ihk (by omega)]
                have ha_eq : readBit y1 (i + 1 + k) = readBit x (i + 1 + k) := by
                  rw [hy1, ite_neg (by omega), ite_neg (by omega),
                    ite_neg (fun h => hprev_a (i + 1 + k) (by omega) (by omega) h.symm)]
                have hb_eq : readBit y1 (n + (i + 1 + k)) = readBit x (n + (i + 1 + k)) := by
                  rw [hy1, ite_neg (by omega), ite_neg (by omega),
                    ite_neg (fun h => hprev_b (i + 1 + k) (by omega) (by omega) h.symm)]
                rw [ha_eq, hb_eq]
            have hk_eq : q - (n + i) = q - (n + (i + 1)) + 1 := by omega
            rw [hy1_qn, hy1_q, hk_eq, hrc_eq (q - (n + (i + 1))) (by omega)]
          · rw [dite_neg hhi, dite_neg (by omega), hy1 q, ite_neg hqi, ite_neg hqni, ite_neg hqp]

private theorem bitVec_carry_eq_rippleCarry {n : ℕ} (a b : BitVec n) (k : ℕ) (hk : k < n) :
    BitVec.carry k a b false =
      rippleCarryFrom (fun j => a.getLsbD j) (fun j => b.getLsbD j) 0 false k := by
  induction k with
  | zero => rw [BitVec.carry_zero, rippleCarryFrom]
  | succ k ih =>
    rw [BitVec.carry_succ, ih (by omega), rippleCarryFrom]
    simp only [Nat.zero_add, majBool]
    cases a.getLsbD k <;> cases b.getLsbD k <;>
      cases rippleCarryFrom (fun j => a.getLsbD j) (fun j => b.getLsbD j) 0 false k <;> rfl

/-- **General `n`-bit modulo-`2^n` Cuccaro adder correctness (`main.tex:246-252`)**: for every
`n ≥ 3` and every pair of `n`-bit words `a, b : BitVec n`, executing the `2n + 1`-qubit quantum
circuit `cuccaroModAdder n` on `|a, b, 0⟩` produces `|a, (a + b) mod 2^n, 0⟩` in
`Cslib.Quantum.Qubits (2 * n + 1)`. -/
theorem cuccaroModAdder_evalBits {n : ℕ} (hn : 3 ≤ n) (a b : BitVec n) :
    evalBits (cuccaroModAdder n) (packAdderState a b false) =
      packAdderState a (a + b) false := by
  refine funext_readBit fun q => ?_
  simp only [cuccaroModAdder, evalBits_append, evalBits_cons, evalBits_nil]
  set x0 := packAdderState a b false
  set x1 := (RevGate.ccnot 0 n (2 * n)).evalStep x0
  set x2 := evalBits (cuccaroCore n (n - 3) 1 (2 * n)) x1
  have h2n : 2 * n < 2 * n + 1 := by omega
  have hn_lt : n < 2 * n + 1 := by omega
  have hx0_a : ∀ j, j < n → readBit x0 j = a.getLsbD j := by
    intro j hj; rw [readBit_of_lt _ (by omega)]; simp [x0, packAdderState, hj]
  have hx0_b : ∀ j, j < n → readBit x0 (n + j) = b.getLsbD j := by
    intro j hj; rw [readBit_of_lt _ (by omega)]
    simp [x0, packAdderState, show ¬ (n + j < n) by omega, show n + j < 2 * n by omega]
  have hx0_c : readBit x0 (2 * n) = false := by
    rw [readBit_of_lt _ h2n]
    simp only [x0, packAdderState, show ¬ (2 * n < n) by omega, show ¬ (2 * n < 2 * n) by omega,
      ↓reduceIte]
  have hx1 : ∀ r, readBit x1 r =
      if r = 2 * n then a.getLsbD 0 && b.getLsbD 0 else readBit x0 r := by
    intro r
    rw [RevGate.readBit_evalStep_ccnot h2n]
    by_cases hr : r = 2 * n
    · subst hr
      simp only [↓reduceIte, decide_true, Bool.true_and, hx0_c, Bool.false_xor,
        hx0_a 0 (by omega), show readBit x0 n = b.getLsbD 0 by simpa using hx0_b 0 (by omega)]
    · simp [hr]
  have hx2 : ∀ r, readBit x2 r =
      if h : n + 1 ≤ r ∧ r < 2 * n then
        readBit x1 (r - n) ^^ readBit x1 r ^^
          rippleCarryFrom (readBit x1) (fun j => readBit x1 (n + j)) 1 (readBit x1 (2 * n))
            (r - (n + 1))
      else readBit x1 r :=
    fun r => evalBits_cuccaroCore (by omega) h2n
      (fun j _ hj => by omega) (fun j _ hj => by omega) x1 r
  rw [RevGate.readBit_evalStep_cnot hn_lt, RevGate.readBit_evalStep_ccnot h2n,
    RevGate.readBit_evalStep_ccnot h2n]
  by_cases hq_a : q < n
  · have hqn : q ≠ n := by omega
    have hq2n : q ≠ 2 * n := by omega
    simp only [hqn, hq2n, decide_false, Bool.false_and, Bool.xor_false]
    rw [hx2 q, dite_neg (by omega), hx1 q, ite_neg hq2n, hx0_a q hq_a,
      readBit_of_lt _ (by omega)]
    simp [packAdderState, hq_a]
  · by_cases hq_b0 : q = n
    · subst q
      have h02n : (0 : ℕ) ≠ 2 * n := by omega
      have hn2n : n ≠ 2 * n := by omega
      simp only [decide_true, Bool.true_and, h02n, hn2n, decide_false, Bool.false_and,
        Bool.xor_false]
      rw [hx2 n, dite_neg (by omega), hx1 n, ite_neg hn2n,
        hx2 0, dite_neg (by omega), hx1 0, ite_neg h02n,
        show readBit x0 n = b.getLsbD 0 by simpa using hx0_b 0 (by omega),
        hx0_a 0 (by omega), readBit_of_lt _ (by omega)]
      simp only [packAdderState, show ¬ (n < n) by omega, ↓reduceIte,
        show n < 2 * n by omega, Nat.sub_self]
      rw [BitVec.getLsbD_add (by omega), BitVec.carry_zero, Bool.xor_false, Bool.xor_comm]
    · by_cases hq_b : q < 2 * n
      · have hqn : q ≠ n := hq_b0
        have hq2n : q ≠ 2 * n := by omega
        simp only [hqn, hq2n, decide_false, Bool.false_and, Bool.xor_false]
        rw [hx2 q, dite_pos (by omega)]
        have hx1_qn : readBit x1 (q - n) = a.getLsbD (q - n) := by
          rw [hx1, ite_neg (by omega), hx0_a (q - n) (by omega)]
        have hx1_q : readBit x1 q = b.getLsbD (q - n) := by
          have hq_eq : q = n + (q - n) := by omega
          rw [hx1, ite_neg hq2n]
          conv_lhs => rw [hq_eq]
          exact hx0_b (q - n) (by omega)
        have hrc : rippleCarryFrom (readBit x1) (fun j => readBit x1 (n + j)) 1
            (readBit x1 (2 * n)) (q - (n + 1)) =
            rippleCarryFrom (fun j => a.getLsbD j) (fun j => b.getLsbD j) 0 false (q - n) := by
          have hk : q - n = (q - (n + 1)) + 1 := by omega
          rw [hk, rippleCarryFrom_succ_start]
          have hinit : readBit x1 (2 * n) = majBool (a.getLsbD 0) (b.getLsbD 0) false := by
            rw [hx1, ite_pos rfl, majBool]
            cases a.getLsbD 0 <;> cases b.getLsbD 0 <;> rfl
          rw [hinit]
          have hgen : ∀ k, 1 + k < n →
              rippleCarryFrom (readBit x1) (fun j => readBit x1 (n + j)) 1
                (majBool (a.getLsbD 0) (b.getLsbD 0) false) k =
              rippleCarryFrom (fun j => a.getLsbD j) (fun j => b.getLsbD j) 1
                (majBool (a.getLsbD 0) (b.getLsbD 0) false) k := by
            intro k hk'
            induction k with
            | zero => rfl
            | succ k ihk =>
              simp only [rippleCarryFrom]
              rw [ihk (by omega), hx1 (1 + k), ite_neg (by omega), hx0_a (1 + k) (by omega),
                hx1 (n + (1 + k)), ite_neg (by omega), hx0_b (1 + k) (by omega)]
          exact hgen (q - (n + 1)) (by omega)
        rw [hx1_qn, hx1_q, hrc, ← bitVec_carry_eq_rippleCarry a b (q - n) (by omega),
          readBit_of_lt _ (by omega)]
        simp only [packAdderState, show ¬ (q < n) by omega, ↓reduceIte, hq_b]
        rw [BitVec.getLsbD_add (by omega), Bool.xor_assoc]
      · by_cases hq_c : q = 2 * n
        · subst q
          have h02n : (0 : ℕ) ≠ 2 * n := by omega
          have hn2n : n ≠ 2 * n := by omega
          simp only [hn2n.symm, decide_false, Bool.false_and, Bool.xor_false, decide_true,
            Bool.true_and]
          rw [hx2 (2 * n), dite_neg (by omega), hx1 (2 * n), ite_pos rfl,
            hx2 0, dite_neg (by omega), hx1 0, ite_neg h02n,
            hx2 n, dite_neg (by omega), hx1 n, ite_neg hn2n,
            hx0_a 0 (by omega),
            show readBit x0 n = b.getLsbD 0 by simpa using hx0_b 0 (by omega),
            Bool.xor_self, readBit_of_lt _ h2n]
          simp [packAdderState, show ¬ (2 * n < n) by omega]
        · have hge : 2 * n + 1 ≤ q := by omega
          have hqn : q ≠ n := by omega
          have hq2n : q ≠ 2 * n := hq_c
          simp only [hqn, hq2n, decide_false, Bool.false_and, Bool.xor_false]
          rw [hx2 q, dite_neg (by omega), hx1 q, ite_neg hq2n,
            readBit_of_le _ hge, readBit_of_le _ hge]

/-- Unitary Hilbert-space correctness of `cuccaroModAdder n` on `Qubits (2 * n + 1)`. -/
theorem cuccaroModAdder_correct {n : ℕ} (hn : 3 ≤ n) (a b : BitVec n) :
    Cslib.Quantum.Circuit.eval (toCircuit (2 * n + 1) (cuccaroModAdder n))
      (ket (packAdderState a b false)) =
      ket (packAdderState a (a + b) false) := by
  rw [toCircuit_eval_ket (wellFormedList_cuccaroModAdder hn), cuccaroModAdder_evalBits hn]

/-! ### 2. Quantum `F₁` and `F₁⁻¹` Circuits (`main.tex:244-255, 349`) -/

/-- The single 16-cycle for 1-bit left circular rotation on 16 qubits (`i ↦ (i + 1) % 16`). -/
@[expose] def lcr1Cycle16 : List ℕ := List.range 16

/-- 15-SWAP parallel 1-bit left circular rotation circuit on 16 qubits (4 parallel SWAP layers). -/
@[expose] def lcr1Circuit16 : List RevGate := cycleSwapCircuit lcr1Cycle16

/-- The 15-SWAP 1-bit rotation circuit is well-formed on 16 qubits and uses 15 SWAPs in 4 layers. -/
theorem lcr1Circuit16_spec :
    WellFormedList 16 lcr1Circuit16 ∧
    countsOf lcr1Circuit16 = ⟨0, 0, 0, 15⟩ ∧
    (cycleSwapLayers lcr1Cycle16).length = 4 := by
  have hwf := wellFormedList_cycleSwapCircuit (m := 16) (cyc := lcr1Cycle16)
    List.nodup_range (fun x hx => List.mem_range.mp hx)
  refine ⟨hwf.1, ?_, ?_⟩
  · simpa [lcr1Circuit16, lcr1Cycle16] using countsOf_cycleSwapCircuit lcr1Cycle16 (by decide)
  · exact length_cycleSwapLayers_pow2 lcr1Cycle16 4 (by decide)

private theorem lcr1Circuit16_swaps :
    ∀ g ∈ lcr1Circuit16, g.isSwapIn 16 = true :=
  (wellFormedList_cycleSwapCircuit (m := 16) (cyc := lcr1Cycle16)
    List.nodup_range (fun _ hx => List.mem_range.mp hx)).2

private theorem evalSwapsOnPerm_lcr1Circuit16 :
    ∀ i : Fin 16, evalSwapsOnPerm lcr1Circuit16 i.val = (i.val + 15) % 16 := by
  intro i
  have h := (evalSwapsOnPerm_cycleSwapCircuit (cyc := lcr1Cycle16) List.nodup_range).1
    i.val (by simp [lcr1Cycle16])
  simpa [lcr1Circuit16, lcr1Cycle16, Nat.add_sub_assoc] using h

/-- `lcr1Circuit16` rotates a 16-bit word left by 1 bit. -/
theorem lcr1Circuit16_evalBits (x : BitVec 16) :
    evalBits lcr1Circuit16 (equivBitVec.symm x) = equivBitVec.symm (x.rotateLeft 1) := by
  refine funext_readBit fun q => ?_
  by_cases hq : q < 16
  · rw [readBit_evalBits_of_swaps lcr1Circuit16_swaps, evalSwapsOnPerm_lcr1Circuit16 ⟨q, hq⟩]
    rw [readBit_of_lt _ (by omega), readBit_of_lt _ hq]
    simp only [equivBitVec_symm_apply, BitVec.getElem_rotateLeft]
    split_ifs <;> (congr 1; omega)
  · rw [readBit_of_le _ (Nat.le_of_not_lt hq), readBit_of_le _ (Nat.le_of_not_lt hq)]

/-- 33-qubit quantum circuit realizing the ARX function `F₁(X) = (X ⊞ (X ⋘ 5)) ⊕ (X ⋘ 1)` on
wires `X[0..15]`, ancilla `A[16..31]`, and carry ancilla `c₀ = 32` (`main.tex:244-252`). -/
@[expose] def f1Circuit : List RevGate :=
  ((List.range 16).map fun i => RevGate.cnot ((i + 11) % 16) (16 + i)) ++
  cuccaroModAdder 16 ++
  mapWiresList id lcr1Circuit16 ++
  ((List.range 16).map fun i => RevGate.cnot i (16 + i))

/-- Inverse 33-qubit uncomputation circuit `F₁⁻¹` (`main.tex:254`). -/
@[expose] def f1InvCircuit : List RevGate := f1Circuit.reverse

/-- `f1Circuit` is well-formed on 33 qubits. -/
theorem wellFormedList_f1Circuit : WellFormedList 33 f1Circuit := by
  rw [f1Circuit, wellFormedList_append, wellFormedList_append, wellFormedList_append]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · decide
  · exact wellFormedList_cuccaroModAdder (by omega)
  · exact wellFormedList_mapWiresList (fun _ hi => by omega) (fun _ _ _ _ h => h)
      lcr1Circuit16_spec.1
  · decide

/-- Exact gate counts of `f1Circuit` and `f1InvCircuit`: `26 NOT`, `104 CNOT` (`≤ 105`),
`29 CCNOT`, and `15 SWAP` gates (`main.tex:252, 254, 349`). -/
theorem countsOf_f1Circuit :
    countsOf f1Circuit = ⟨26, 104, 29, 15⟩ ∧
    countsOf f1InvCircuit = ⟨26, 104, 29, 15⟩ := by
  have hf : countsOf f1Circuit = ⟨26, 104, 29, 15⟩ := by
    simp only [f1Circuit, countsOf_append, countsOf_cuccaroModAdder_16,
      countsOf_mapWiresList, lcr1Circuit16_spec.2.1]
    have h1 : countsOf ((List.range 16).map fun i => RevGate.cnot ((i + 11) % 16) (16 + i)) =
        ⟨0, 16, 0, 0⟩ := by decide
    have h2 : countsOf ((List.range 16).map fun i => RevGate.cnot i (16 + i)) =
        ⟨0, 16, 0, 0⟩ := by decide
    rw [h1, h2]
    decide
  exact ⟨hf, by rw [f1InvCircuit, countsOf_reverse, hf]⟩

private theorem evalBits_cnot_range16_shift5 (x : BitVec 16) :
    evalBits ((List.range 16).map fun i => RevGate.cnot ((i + 11) % 16) (16 + i))
      (packAdderState x 0#16 false) = packAdderState x (x.rotateLeft 5) false := by
  have hgen : ∀ k, k ≤ 16 →
      ∀ q, readBit (evalBits ((List.range k).map fun i => RevGate.cnot ((i + 11) % 16) (16 + i))
        (packAdderState x 0#16 false)) q =
        if 16 ≤ q ∧ q < 16 + k then (x.rotateLeft 5).getLsbD (q - 16)
        else readBit (packAdderState x 0#16 false) q := by
    intro k hk
    induction k with
    | zero => intro q; simp
    | succ k ih =>
      intro q
      rw [List.range_succ, List.map_append, List.map_singleton, evalBits_append,
        evalBits_cons, evalBits_nil, RevGate.readBit_evalStep_cnot (by omega)]
      by_cases hqk : q = 16 + k
      · subst hqk
        rw [ite_pos (by omega), decide_eq_true rfl, Bool.true_and]
        rw [ih (by omega) (16 + k), ite_neg (by omega), ih (by omega) ((k + 11) % 16),
          ite_neg (by omega)]
        rw [readBit_of_lt _ (by omega), readBit_of_lt _ (by omega)]
        simp only [packAdderState, show ¬ (16 + k < 16) by omega, ↓reduceIte,
          show 16 + k < 32 by omega, show (k + 11) % 16 < 16 by omega,
          BitVec.getLsbD_zero, Bool.false_xor, Nat.add_sub_cancel_left]
        have hklt : k < 16 := by omega
        rw [BitVec.getLsbD_eq_getElem hklt, BitVec.getElem_rotateLeft]
        have hlt2 : (k + 11) % 16 < 16 := by omega
        rw [BitVec.getLsbD_eq_getElem hlt2]
        split_ifs <;> (congr 1; omega)
      · rw [decide_eq_false hqk, Bool.false_and, Bool.xor_false, ih (by omega) q]
        by_cases h : 16 ≤ q ∧ q < 16 + k
        · rw [ite_pos h, ite_pos (by omega)]
        · rw [ite_neg h, ite_neg (by omega)]
  refine funext_readBit fun q => ?_
  rw [hgen 16 le_rfl q]
  by_cases hq : q < 16
  · rw [ite_neg (by omega), readBit_of_lt _ (by omega), readBit_of_lt _ (by omega)]
    simp [packAdderState, hq]
  · by_cases hq2 : q < 32
    · rw [ite_pos (by omega), readBit_of_lt _ (by omega)]
      simp [packAdderState, hq, hq2]
    · rw [ite_neg (by omega)]
      by_cases hq3 : q = 32
      · subst hq3; rw [readBit_of_lt _ (by omega), readBit_of_lt _ (by omega)]
        simp [packAdderState]
      · rw [readBit_of_le _ (by omega), readBit_of_le _ (by omega)]

private theorem readBit_cnot_block16 {m : ℕ} (src dst : ℕ) (hdst : dst + 16 ≤ m)
    (hdisj : src + 16 ≤ dst ∨ dst + 16 ≤ src) (x : Fin m → Bool) (q : ℕ) :
    readBit (evalBits ((List.range 16).map fun i => RevGate.cnot (src + i) (dst + i)) x) q =
      if dst ≤ q ∧ q < dst + 16 then readBit x q ^^ readBit x (src + (q - dst))
      else readBit x q := by
  have hgen : ∀ k, k ≤ 16 → ∀ r,
      readBit (evalBits ((List.range k).map fun i => RevGate.cnot (src + i) (dst + i)) x) r =
        if dst ≤ r ∧ r < dst + k then readBit x r ^^ readBit x (src + (r - dst))
        else readBit x r := by
    intro k hk; induction k with
    | zero => intro r; simp
    | succ k ih =>
      intro r
      rw [List.range_succ, List.map_append, List.map_singleton, evalBits_append,
        evalBits_cons, evalBits_nil, RevGate.readBit_evalStep_cnot (by omega)]
      by_cases hr : r = dst + k
      · subst r
        rw [ite_pos (by omega), decide_eq_true rfl, Bool.true_and, ih (by omega) (dst + k),
          ite_neg (by omega), ih (by omega) (src + k), ite_neg (by omega), Nat.add_sub_cancel_left]
      · rw [decide_eq_false hr, Bool.false_and, Bool.xor_false, ih (by omega) r]
        by_cases h : dst ≤ r ∧ r < dst + k
        · rw [ite_pos h, ite_pos (by omega)]
        · rw [ite_neg h, ite_neg (by omega)]
  exact hgen 16 le_rfl q

private theorem evalBits_cnot_range16_xor (x s : BitVec 16) :
    evalBits ((List.range 16).map fun i => RevGate.cnot i (16 + i))
      (packAdderState x s false) = packAdderState x (s ^^^ x) false := by
  refine funext_readBit fun q => ?_
  have h := readBit_cnot_block16 0 16 (by omega) (Or.inl (by omega)) (packAdderState x s false) q
  have hfn : (fun i => RevGate.cnot i (16 + i)) = (fun i => RevGate.cnot (0 + i) (16 + i)) := by
    funext i; simp
  rw [hfn, h]
  by_cases hq : 16 ≤ q ∧ q < 32
  · rw [ite_pos hq, readBit_of_lt _ (by omega), readBit_of_lt _ (by omega),
      readBit_of_lt _ (by omega)]
    simp [packAdderState, show ¬ (q < 16) by omega, hq.2, show q - 16 < 16 by omega]
  · rw [ite_neg hq]
    by_cases hlt : q < 33
    · rw [readBit_of_lt _ hlt, readBit_of_lt _ hlt]; dsimp only [packAdderState]
      split_ifs <;> first | omega | rfl
    · rw [readBit_of_le _ (by omega), readBit_of_le _ (by omega)]

/-- Functional bitstring correctness of `f1Circuit`: on `|X, 0^{16}, 0⟩`, computes
`|X ⋘ 1, F₁(X), 0⟩`. -/
theorem f1Circuit_evalBits (x : BitVec 16) :
    evalBits f1Circuit (packAdderState x 0#16 false) =
      packAdderState (x.rotateLeft 1) (f1 x) false := by
  simp only [f1Circuit, evalBits_append]
  rw [evalBits_cnot_range16_shift5, cuccaroModAdder_evalBits (by omega)]
  have hrot : evalBits (mapWiresList id lcr1Circuit16)
      (packAdderState x (x + x.rotateLeft 5) false) =
      packAdderState (x.rotateLeft 1) (x + x.rotateLeft 5) false := by
    have hframe := evalBits_mapWiresList (k := 16) (m := 33) (f := id)
      (fun _ hi => by simp only [id_eq]; omega) (fun _ _ _ _ h => h) lcr1Circuit16_spec.1
      (packAdderState x (x + x.rotateLeft 5) false)
    have hslice : (fun j : Fin 16 =>
        readBit (packAdderState x (x + x.rotateLeft 5) false) j.val) = equivBitVec.symm x := by
      funext j
      rw [readBit_of_lt _ (by omega)]
      simp [packAdderState, j.isLt]
    refine funext_readBit fun q => ?_
    by_cases hq : q < 16
    · have h1 := hframe.1 ⟨q, hq⟩
      simp only [id_eq] at h1
      rw [hslice, lcr1Circuit16_evalBits] at h1
      rw [h1, readBit_of_lt _ hq, readBit_of_lt _ (by omega)]
      simp [packAdderState, hq]
    · rw [hframe.2 q (fun i hi => by simp only [id_eq]; omega)]
      by_cases hq2 : q < 33
      · rw [readBit_of_lt _ hq2, readBit_of_lt _ hq2]
        simp [packAdderState, hq]
      · rw [readBit_of_le _ (by omega), readBit_of_le _ (by omega)]
  rw [hrot, evalBits_cnot_range16_xor]
  rfl

/-- Unitary Hilbert-space correctness of `f1Circuit` on `Cslib.Quantum.Qubits 33`. -/
theorem f1Circuit_correct (x : BitVec 16) :
    Cslib.Quantum.Circuit.eval (toCircuit 33 f1Circuit) (ket (packAdderState x 0#16 false)) =
      ket (packAdderState (x.rotateLeft 1) (f1 x) false) := by
  rw [toCircuit_eval_ket wellFormedList_f1Circuit, f1Circuit_evalBits]

/-- 49-qubit Feistel `F₁` compute–copy–uncompute sequence on `X[0..15]`, target `T[16..31]`,
ancilla `A[32..47]`, and carry `c₀ = 48` (`main.tex:223`): applies `F₁` to `(X, A, c₀)`, copies
`A` into `T` via 16 `CNOT`s, and applies `F₁⁻¹` to restore `X`, `A = 0^{16}`, and `c₀ = 0`. -/
@[expose] def f1FeistelAccumCircuit : List RevGate :=
  let emb (i : ℕ) : ℕ := if i < 16 then i else i + 16
  mapWiresList emb f1Circuit ++
  ((List.range 16).map fun i => RevGate.cnot (32 + i) (16 + i)) ++
  mapWiresList emb f1InvCircuit

/-- Pack 49-qubit Feistel `F₁` state `(X, T, A, c₀)`. -/
@[expose] def packF1AccumState (x t a : BitVec 16) (c : Bool) : Fin 49 → Bool :=
  fun q =>
    if q.val < 16 then x.getLsbD q.val
    else if q.val < 32 then t.getLsbD (q.val - 16)
    else if q.val < 48 then a.getLsbD (q.val - 32)
    else c

/-- Bit-level characterization of `packF1AccumState`. -/
theorem packF1AccumState_apply (x t a : BitVec 16) (c : Bool) (q : Fin 49) :
    packF1AccumState x t a c q =
      if q.val < 16 then x.getLsbD q.val else if q.val < 32 then t.getLsbD (q.val - 16)
      else if q.val < 48 then a.getLsbD (q.val - 32) else c := rfl

/-- Exact gate counts of `f1FeistelAccumCircuit`: `52 NOT`, `224 CNOT`, `58 CCNOT`, `30 SWAP`. -/
theorem countsOf_f1FeistelAccumCircuit :
    countsOf f1FeistelAccumCircuit = ⟨52, 224, 58, 30⟩ := by
  simp only [f1FeistelAccumCircuit, countsOf_append, countsOf_mapWiresList,
    countsOf_f1Circuit.1, countsOf_f1Circuit.2]
  have hc16 : countsOf ((List.range 16).map fun i => RevGate.cnot (32 + i) (16 + i)) =
      ⟨0, 16, 0, 0⟩ := by decide
  rw [hc16]; decide

/-- `f1FeistelAccumCircuit` is well-formed on 49 qubits. -/
theorem wellFormedList_f1FeistelAccumCircuit : WellFormedList 49 f1FeistelAccumCircuit := by
  rw [f1FeistelAccumCircuit, wellFormedList_append, wellFormedList_append]
  have hemb_b : ∀ i < 33, (if i < 16 then i else i + 16) < 49 := by intro i hi; split_ifs <;> omega
  have hemb_i : ∀ i < 33, ∀ j < 33,
      (if i < 16 then i else i + 16) = (if j < 16 then j else j + 16) → i = j := by
    intro i hi j hj h; split_ifs at h <;> omega
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact wellFormedList_mapWiresList hemb_b hemb_i wellFormedList_f1Circuit
  · decide
  · exact wellFormedList_mapWiresList hemb_b hemb_i
      (wellFormedList_reverse wellFormedList_f1Circuit)

private theorem evalBits_copy32to16 (x t a : BitVec 16) :
    evalBits ((List.range 16).map fun i => RevGate.cnot (32 + i) (16 + i))
      (packF1AccumState x t a false) = packF1AccumState x (t ^^^ a) a false := by
  refine funext_readBit fun q => ?_
  rw [readBit_cnot_block16 32 16 (by omega) (Or.inr (by omega))]
  by_cases hq : 16 ≤ q ∧ q < 32
  · rw [ite_pos hq, readBit_of_lt _ (by omega), readBit_of_lt _ (by omega),
      readBit_of_lt _ (by omega)]
    simp [packF1AccumState, show ¬ (q < 16) by omega, hq.2, show ¬ (32 + (q - 16) < 16) by omega,
      show ¬ (32 + (q - 16) < 32) by omega, show 32 + (q - 16) < 48 by omega, BitVec.getLsbD_xor]
  · rw [ite_neg hq]
    by_cases hlt : q < 49
    · rw [readBit_of_lt _ hlt, readBit_of_lt _ hlt]; dsimp only [packF1AccumState]
      split_ifs <;> first | omega | rfl
    · rw [readBit_of_le _ (by omega), readBit_of_le _ (by omega)]

/-- Functional bitstring correctness of `f1FeistelAccumCircuit`: accumulates `F₁(X)` into `T`
while cleanly restoring `X`, all 16 `F₁` ancillas, and the carry ancilla (`main.tex:223`). -/
theorem f1FeistelAccumCircuit_evalBits (x t : BitVec 16) :
    evalBits f1FeistelAccumCircuit (packF1AccumState x t 0#16 false) =
      packF1AccumState x (t ^^^ f1 x) 0#16 false := by
  let emb : ℕ → ℕ := fun i => if i < 16 then i else i + 16
  have hemb_b : ∀ i < 33, emb i < 49 := by intro i hi; dsimp only [emb]; split_ifs <;> omega
  have hemb_i : ∀ i < 33, ∀ j < 33, emb i = emb j → i = j := by
    intro i hi j hj h; dsimp only [emb] at h; split_ifs at h <;> omega
  have hslice_eq : ∀ u v w : BitVec 16,
      (fun j : Fin 33 => readBit (packF1AccumState u v w false) (emb j.val)) =
        packAdderState u w false := by
    intro u v w
    funext j
    rw [readBit_of_lt _ (hemb_b j.val j.isLt)]
    dsimp only [emb, packF1AccumState, packAdderState]
    split_ifs <;> first | omega | rfl
  have hlift : ∀ (gs : List RevGate) (_ : WellFormedList 33 gs)
      (u u' v w w' : BitVec 16),
      evalBits gs (packAdderState u w false) = packAdderState u' w' false →
      evalBits (mapWiresList emb gs) (packF1AccumState u v w false) =
        packF1AccumState u' v w' false := by
    intro gs hwf u u' v w w' hbits
    have hfr := evalBits_mapWiresList hemb_b hemb_i hwf (packF1AccumState u v w false)
    refine funext_readBit fun q => ?_
    by_cases hq1 : q < 16
    · have h1 := hfr.1 ⟨q, by omega⟩
      have he : emb q = q := ite_pos hq1
      rw [he, hslice_eq, hbits] at h1
      rw [h1, readBit_of_lt _ (by omega), readBit_of_lt _ (by omega)]
      simp [packAdderState, packF1AccumState, hq1]
    · by_cases hq2 : q < 32
      · rw [hfr.2 q (fun i hi => by dsimp only [emb]; split_ifs <;> omega)]
        rw [readBit_of_lt _ (by omega), readBit_of_lt _ (by omega)]
        simp [packF1AccumState, hq1, hq2]
      · by_cases hq3 : q < 49
        · have h1 := hfr.1 ⟨q - 16, by omega⟩
          have he : emb (q - 16) = q := by dsimp only [emb]; rw [ite_neg (by omega)]; omega
          rw [he, hslice_eq, hbits] at h1
          rw [h1, readBit_of_lt _ (by omega), readBit_of_lt _ hq3]
          dsimp only [packAdderState, packF1AccumState]
          split_ifs <;> first | omega | rfl
        · rw [readBit_of_le _ (by omega), readBit_of_le _ (by omega)]
  have hinv_bits : evalBits f1InvCircuit (packAdderState (x.rotateLeft 1) (f1 x) false) =
      packAdderState x 0#16 false := by
    rw [← f1Circuit_evalBits x, f1InvCircuit, evalBits_reverse_cancel wellFormedList_f1Circuit]
  simp only [f1FeistelAccumCircuit, evalBits_append]
  rw [hlift f1Circuit wellFormedList_f1Circuit x (x.rotateLeft 1) t 0#16 (f1 x)
        (f1Circuit_evalBits x),
      evalBits_copy32to16,
      hlift f1InvCircuit (wellFormedList_reverse wellFormedList_f1Circuit)
        (x.rotateLeft 1) x (t ^^^ f1 x) (f1 x) 0#16 hinv_bits]

/-- Unitary Hilbert-space correctness of `f1FeistelAccumCircuit` on `Cslib.Quantum.Qubits 49`. -/
theorem f1_feistel_uncompute_correct (x t : BitVec 16) :
    Cslib.Quantum.Circuit.eval (toCircuit 49 f1FeistelAccumCircuit)
      (ket (packF1AccumState x t 0#16 false)) =
      ket (packF1AccumState x (t ^^^ f1 x) 0#16 false) := by
  rw [toCircuit_eval_ket wellFormedList_f1FeistelAccumCircuit, f1FeistelAccumCircuit_evalBits]

/-! ### 3. Quantum PRESENT `S`-Box & `S⁻¹`-Box Circuits (`main.tex:260-269, 338`) -/

/-- Exact 4-qubit reversible quantum circuit realizing the PRESENT `S`-box with `2 NOT`, `5 CNOT`,
`4 CCNOT`, and `2 SWAP` gates (`TOTAL = 13`, `COST = 31`, `COST♠ = 37`, Selinger depth `33`;
Table 3, `main.tex:260, 338`). -/
@[expose] def sboxCircuit : List RevGate :=
  [ .cnot 2 1,
    .ccnot 1 2 3,
    .ccnot 1 3 2,
    .ccnot 0 2 1,
    .cnot 3 2,
    .not 3,
    .cnot 1 2,
    .cnot 3 0,
    .cnot 0 1,
    .ccnot 2 1 3,
    .not 0,
    .swap 1 2,
    .swap 2 3 ]

/-- Exact 4-qubit inverse PRESENT `S⁻¹`-box circuit obtained by reversing `sboxCircuit`. -/
@[expose] def sboxInvCircuit : List RevGate := sboxCircuit.reverse

/-- `sboxCircuit` is well-formed on 4 qubits. -/
theorem wellFormedList_sboxCircuit : WellFormedList 4 sboxCircuit := by decide

/-- Exact resource counts of `sboxCircuit` matching Table 3 (`main.tex:338`):
`2 NOT`, `5 CNOT`, `4 CCNOT`, `2 SWAP`, `TOTAL = 13`, `COST = 31`, `COST♠ = 37`. -/
theorem countsOf_sboxCircuit :
    countsOf sboxCircuit = ⟨2, 5, 4, 2⟩ ∧
    (countsOf sboxCircuit).totalGates = 13 ∧
    (countsOf sboxCircuit).baselineCost = 31 ∧
    (countsOf sboxCircuit).swapInclusiveCost = 37 := by
  decide

/-- Under Selinger's Toffoli depth-7 model (with logical wire-relabeling SWAPs at depth 0),
`sboxCircuit` has exact parallel depth `33` (Table 3, `main.tex:338, 379`). -/
theorem depth_sboxCircuit : circuitDepth 7 0 4 sboxCircuit = 33 := by decide

/-- Functional bitstring correctness of `sboxCircuit` on all 16 4-bit inputs. -/
theorem sboxCircuit_evalBits (x : BitVec 4) :
    evalBits sboxCircuit (equivBitVec.symm x) = equivBitVec.symm (sbox x) := by
  revert x; decide

/-- Unitary Hilbert-space correctness of `sboxCircuit` on `Cslib.Quantum.Qubits 4`. -/
theorem sboxCircuit_correct (x : BitVec 4) :
    Cslib.Quantum.Circuit.eval (toCircuit 4 sboxCircuit) (ket (equivBitVec.symm x)) =
      ket (equivBitVec.symm (sbox x)) := by
  rw [toCircuit_eval_ket wellFormedList_sboxCircuit, sboxCircuit_evalBits]

/-- Functional bitstring correctness of `sboxInvCircuit` on all 16 4-bit inputs. -/
theorem sboxInvCircuit_evalBits (y : BitVec 4) :
    evalBits sboxInvCircuit (equivBitVec.symm y) = equivBitVec.symm (sboxInv y) := by
  have h := sboxCircuit_evalBits (sboxInv y)
  rw [sbox_sboxInv] at h
  rw [← h, sboxInvCircuit, evalBits_reverse_cancel wellFormedList_sboxCircuit]

/-- Unitary Hilbert-space correctness of `sboxInvCircuit` on `Cslib.Quantum.Qubits 4`. -/
theorem sboxInvCircuit_correct (y : BitVec 4) :
    Cslib.Quantum.Circuit.eval (toCircuit 4 sboxInvCircuit) (ket (equivBitVec.symm y)) =
      ket (equivBitVec.symm (sboxInv y)) := by
  rw [sboxInvCircuit, toCircuit_eval_ket (wellFormedList_reverse wellFormedList_sboxCircuit),
    ← sboxInvCircuit, sboxInvCircuit_evalBits]

/-! ### 4. Quantum `P`-Layer & `P⁻¹`-Layer Circuits (`main.tex:271-285, 342`) -/

/-- Exact 32-qubit `P`-layer SWAP circuit organized as four parallel layers of six disjoint SWAP
gates across the six 5-cycles of `pLayerCycles` (`main.tex:285, 342`). -/
@[expose] def pLayerCircuit : List RevGate :=
  ([3, 2, 1, 0]).flatMap fun k =>
    pLayerCycles.map fun c => RevGate.swap (c.getD k 0) (c.getD (k + 1) 0)

/-- Exact 32-qubit inverse `P⁻¹`-layer SWAP circuit. -/
@[expose] def pLayerInvCircuit : List RevGate := pLayerCircuit.reverse

/-- `pLayerCircuit` is well-formed on 32 qubits. -/
theorem wellFormedList_pLayerCircuit : WellFormedList 32 pLayerCircuit := by decide

/-- Exact resource counts of `pLayerCircuit` and `pLayerInvCircuit` matching Table 3
(`main.tex:342`): `0 NOT`, `0 CNOT`, `0 CCNOT`, `24 SWAP`, `TOTAL = 24`, `COST = 0`,
`COST♠ = 72`. -/
theorem countsOf_pLayerCircuit :
    countsOf pLayerCircuit = ⟨0, 0, 0, 24⟩ ∧
    (countsOf pLayerCircuit).totalGates = 24 ∧
    (countsOf pLayerCircuit).baselineCost = 0 ∧
    (countsOf pLayerCircuit).swapInclusiveCost = 72 ∧
    countsOf pLayerInvCircuit = ⟨0, 0, 0, 24⟩ := by
  decide

/-- Under 3-CNOT SWAP decomposition (`swapWeight = 3`), the four parallel layers of six disjoint
SWAPs in `pLayerCircuit` have exact parallel circuit depth `12` (Table 3, `main.tex:285, 342`). -/
theorem depth_pLayerCircuit : circuitDepth 7 3 32 pLayerCircuit = 12 := by decide

private theorem pLayerCircuit_swaps :
    ∀ g ∈ pLayerCircuit, g.isSwapIn 32 = true := by
  decide

private theorem evalSwapsOnPerm_pLayerCircuit :
    ∀ j : Fin 32, evalSwapsOnPerm pLayerCircuit j.val = (pLayerIdxInv j).val := by
  decide

/-- Functional bitstring correctness of `pLayerCircuit` on all 32-bit states. -/
theorem pLayerCircuit_evalBits (x : BitVec 32) :
    evalBits pLayerCircuit (equivBitVec.symm x) = equivBitVec.symm (pLayer x) := by
  refine funext_readBit fun q => ?_
  by_cases hq : q < 32
  · rw [readBit_evalBits_of_swaps pLayerCircuit_swaps, evalSwapsOnPerm_pLayerCircuit ⟨q, hq⟩]
    rw [readBit_of_lt _ (Fin.is_lt _), readBit_of_lt _ hq]
    simp only [equivBitVec_symm_apply]
    rw [← BitVec.getLsbD_eq_getElem (Fin.is_lt _), ← BitVec.getLsbD_eq_getElem hq]
    exact (getLsbD_pLayer x ⟨q, hq⟩).symm
  · rw [readBit_of_le _ (Nat.le_of_not_lt hq), readBit_of_le _ (Nat.le_of_not_lt hq)]

/-- Unitary Hilbert-space correctness of `pLayerCircuit` on `Cslib.Quantum.Qubits 32`. -/
theorem pLayerCircuit_correct (x : BitVec 32) :
    Cslib.Quantum.Circuit.eval (toCircuit 32 pLayerCircuit) (ket (equivBitVec.symm x)) =
      ket (equivBitVec.symm (pLayer x)) := by
  rw [toCircuit_eval_ket wellFormedList_pLayerCircuit, pLayerCircuit_evalBits]

/-- Functional bitstring correctness of `pLayerInvCircuit` on all 32-bit states. -/
theorem pLayerInvCircuit_evalBits (y : BitVec 32) :
    evalBits pLayerInvCircuit (equivBitVec.symm y) = equivBitVec.symm (pLayerInv y) := by
  have h := pLayerCircuit_evalBits (pLayerInv y)
  rw [pLayer_pLayerInv] at h
  rw [← h, pLayerInvCircuit, evalBits_reverse_cancel wellFormedList_pLayerCircuit]

/-! ### 5. Quantum `F₂` and `F₂⁻¹` Circuits (`main.tex:256-292, 351`) -/

/-- 64-qubit SPN `F₂` circuit acting on state `X[0..31]` and subkey `K₁[32..63]`:
32 parallel subkey `CNOT`s, 8 parallel PRESENT `S`-boxes, and the 24-SWAP `P`-layer
(`main.tex:256-292`). -/
@[expose] def f2Circuit : List RevGate :=
  ((List.range 32).map fun i => RevGate.cnot (32 + i) i) ++
  ((List.range 8).flatMap fun j => mapWiresList (fun t => 4 * j + t) sboxCircuit) ++
  mapWiresList id pLayerCircuit

/-- 64-qubit inverse SPN `F₂⁻¹` circuit (`f2Circuit.reverse`). -/
@[expose] def f2InvCircuit : List RevGate := f2Circuit.reverse

/-- Pack a 32-bit data word `x` and 32-bit subkey `k1` into a 64-qubit basis state. -/
@[expose] def packF2State (x k1 : BitVec 32) : Fin 64 → Bool :=
  fun q => if q.val < 32 then x.getLsbD q.val else k1.getLsbD (q.val - 32)

/-- Bit-level characterization of `packF2State`. -/
theorem packF2State_apply (x k1 : BitVec 32) (q : Fin 64) :
    packF2State x k1 q = if q.val < 32 then x.getLsbD q.val else k1.getLsbD (q.val - 32) := rfl

/-- `f2Circuit` is well-formed on 64 qubits. -/
theorem wellFormedList_f2Circuit : WellFormedList 64 f2Circuit := by
  rw [f2Circuit, wellFormedList_append, wellFormedList_append]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · decide
  · refine wellFormedList_flatMap fun j hj => ?_
    have hjlt : j < 8 := List.mem_range.mp hj
    exact wellFormedList_mapWiresList (fun _ hi => by omega) (fun _ _ _ _ h => by omega)
      wellFormedList_sboxCircuit
  · exact wellFormedList_mapWiresList (fun _ hi => by omega) (fun _ _ _ _ h => h)
      wellFormedList_pLayerCircuit

/-- Exact resource counts of `f2Circuit` matching Table 3 and Fig. 7 (`main.tex:290, 351`):
`16 NOT`, `72 CNOT`, `32 CCNOT`, `40 SWAP`, `TOTAL = 160`, `COST = 280`, `COST♠ = 400`. -/
theorem countsOf_f2Circuit :
    countsOf f2Circuit = ⟨16, 72, 32, 40⟩ ∧
    (countsOf f2Circuit).totalGates = 160 ∧
    (countsOf f2Circuit).baselineCost = 280 ∧
    (countsOf f2Circuit).swapInclusiveCost = 400 := by
  have h1 : countsOf ((List.range 32).map fun i => RevGate.cnot (32 + i) i) =
      ⟨0, 32, 0, 0⟩ := by decide
  have h2 : countsOf ((List.range 8).flatMap fun j =>
      mapWiresList (fun t => 4 * j + t) sboxCircuit) = ⟨16, 40, 32, 16⟩ := by
    rw [countsOf_flatMap]
    simp only [countsOf_mapWiresList, countsOf_sboxCircuit.1]
    decide
  have hf : countsOf f2Circuit = ⟨16, 72, 32, 40⟩ := by
    simp only [f2Circuit, countsOf_append, h1, h2, countsOf_mapWiresList, countsOf_pLayerCircuit.1]
    decide
  refine ⟨hf, ?_, ?_, ?_⟩ <;>
    simp [hf, ResourceCounts.totalGates_mk, ResourceCounts.baselineCost_mk,
      ResourceCounts.swapInclusiveCost_mk]

private theorem evalBits_f2_keyXor (x k1 : BitVec 32) :
    evalBits ((List.range 32).map fun i => RevGate.cnot (32 + i) i) (packF2State x k1) =
      packF2State (x ^^^ k1) k1 := by
  have hgen : ∀ k, k ≤ 32 →
      ∀ q, readBit (evalBits ((List.range k).map fun i => RevGate.cnot (32 + i) i)
        (packF2State x k1)) q =
        if q < k then x.getLsbD q ^^ k1.getLsbD q
        else readBit (packF2State x k1) q := by
    intro k hk
    induction k with
    | zero => intro q; simp
    | succ k ih =>
      intro q
      rw [List.range_succ, List.map_append, List.map_singleton, evalBits_append,
        evalBits_cons, evalBits_nil, RevGate.readBit_evalStep_cnot (by omega)]
      by_cases hqk : q = k
      · subst hqk
        rw [ite_pos (by omega), decide_eq_true rfl, Bool.true_and,
          ih (by omega) q, ite_neg (by omega), ih (by omega) (32 + q), ite_neg (by omega)]
        rw [readBit_of_lt _ (by omega), readBit_of_lt _ (by omega)]
        simp [packF2State, show q < 32 by omega, show ¬ (32 + q < 32) by omega]
      · rw [decide_eq_false hqk, Bool.false_and, Bool.xor_false, ih (by omega) q]
        by_cases h : q < k
        · rw [ite_pos h, ite_pos (by omega)]
        · rw [ite_neg h, ite_neg (by omega)]
  refine funext_readBit fun q => ?_
  rw [hgen 32 le_rfl q]
  by_cases hq : q < 32
  · rw [ite_pos hq, readBit_of_lt _ (by omega)]
    simp [packF2State, hq]
  · rw [ite_neg hq]
    by_cases hq2 : q < 64
    · rw [readBit_of_lt _ hq2, readBit_of_lt _ hq2]
      simp [packF2State, hq]
    · rw [readBit_of_le _ (by omega), readBit_of_le _ (by omega)]

private theorem evalBits_f2_sboxLayer (x k1 : BitVec 32) :
    evalBits ((List.range 8).flatMap fun j => mapWiresList (fun t => 4 * j + t) sboxCircuit)
      (packF2State x k1) = packF2State (sboxLayer32 x) k1 := by
  have hgen : ∀ k, k ≤ 8 →
      ∀ q, readBit (evalBits ((List.range k).flatMap fun j =>
        mapWiresList (fun t => 4 * j + t) sboxCircuit) (packF2State x k1)) q =
        if q < 4 * k then (sboxLayer32 x).getLsbD q
        else readBit (packF2State x k1) q := by
    intro k hk
    induction k with
    | zero => intro q; simp
    | succ k ih =>
      intro q
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalBits_append]
      set st := evalBits ((List.range k).flatMap fun j =>
        mapWiresList (fun t => 4 * j + t) sboxCircuit) (packF2State x k1)
      have hfr := evalBits_mapWiresList (k := 4) (m := 64) (f := fun t => 4 * k + t)
        (fun _ hi => by omega) (fun _ _ _ _ h => by omega) wellFormedList_sboxCircuit st
      have hslice : (fun t : Fin 4 => readBit st (4 * k + t.val)) =
          equivBitVec.symm (x.extractLsb' (4 * k) 4) := by
        funext t
        rw [ih (by omega) (4 * k + t.val), ite_neg (by omega), readBit_of_lt _ (by omega)]
        simp only [packF2State, show 4 * k + t.val < 32 by omega, ↓reduceIte,
          equivBitVec_symm_apply]
        rw [← BitVec.getLsbD_eq_getElem t.isLt, BitVec.getLsbD_extractLsb']
        simp only [t.isLt, decide_true, Bool.true_and]
      by_cases hqk : 4 * k ≤ q ∧ q < 4 * (k + 1)
      · have h1 := hfr.1 ⟨q - 4 * k, by omega⟩
        rw [show 4 * k + (q - 4 * k) = q by omega, hslice, sboxCircuit_evalBits] at h1
        rw [h1, ite_pos (by omega), readBit_of_lt _ (by omega), equivBitVec_symm_apply,
          ← BitVec.getLsbD_eq_getElem (by omega), getLsbD_sboxLayer32 _ (by omega)]
        simp only [show q / 4 = k by omega, show q % 4 = q - 4 * k by omega]
      · rw [hfr.2 q (fun i hi => by omega), ih (by omega) q]
        by_cases hlt : q < 4 * k
        · rw [ite_pos hlt, ite_pos (by omega)]
        · rw [ite_neg hlt, ite_neg (by omega)]
  refine funext_readBit fun q => ?_
  rw [hgen 8 le_rfl q]
  by_cases hq : q < 32
  · rw [ite_pos hq, readBit_of_lt _ (by omega)]
    simp [packF2State, hq]
  · rw [ite_neg hq]
    by_cases hq2 : q < 64
    · rw [readBit_of_lt _ hq2, readBit_of_lt _ hq2]
      simp [packF2State, hq]
    · rw [readBit_of_le _ (by omega), readBit_of_le _ (by omega)]

/-- Functional bitstring correctness of `f2Circuit`: maps `|x, k₁⟩` to `|F₂(x, k₁), k₁⟩`. -/
theorem f2Circuit_evalBits (x k1 : BitVec 32) :
    evalBits f2Circuit (packF2State x k1) = packF2State (f2 x k1) k1 := by
  simp only [f2Circuit, evalBits_append]
  rw [evalBits_f2_keyXor, evalBits_f2_sboxLayer]
  have hfr := evalBits_mapWiresList (k := 32) (m := 64) (f := id)
    (fun _ hi => by simp only [id_eq]; omega) (fun _ _ _ _ h => h) wellFormedList_pLayerCircuit
    (packF2State (sboxLayer32 (x ^^^ k1)) k1)
  have hslice : (fun j : Fin 32 =>
      readBit (packF2State (sboxLayer32 (x ^^^ k1)) k1) j.val) =
      equivBitVec.symm (sboxLayer32 (x ^^^ k1)) := by
    funext j
    rw [readBit_of_lt _ (by omega)]
    simp [packF2State, j.isLt]
  refine funext_readBit fun q => ?_
  by_cases hq : q < 32
  · have h1 := hfr.1 ⟨q, hq⟩
    simp only [id_eq] at h1
    rw [hslice, pLayerCircuit_evalBits] at h1
    rw [h1, readBit_of_lt _ hq, readBit_of_lt _ (by omega)]
    simp [packF2State, hq, f2_apply_eq]
  · rw [hfr.2 q (fun i hi => by simp only [id_eq]; omega)]
    by_cases hq2 : q < 64
    · rw [readBit_of_lt _ hq2, readBit_of_lt _ hq2]
      simp [packF2State, hq]
    · rw [readBit_of_le _ (by omega), readBit_of_le _ (by omega)]

/-- Unitary Hilbert-space correctness of `f2Circuit` on `Cslib.Quantum.Qubits 64`. -/
theorem f2Circuit_correct (x k1 : BitVec 32) :
    Cslib.Quantum.Circuit.eval (toCircuit 64 f2Circuit) (ket (packF2State x k1)) =
      ket (packF2State (f2 x k1) k1) := by
  rw [toCircuit_eval_ket wellFormedList_f2Circuit, f2Circuit_evalBits]

/-- Functional bitstring correctness of `f2InvCircuit`: maps `|y, k₁⟩` to `|F₂⁻¹(y, k₁), k₁⟩`. -/
theorem f2InvCircuit_evalBits (y k1 : BitVec 32) :
    evalBits f2InvCircuit (packF2State y k1) = packF2State (f2Inv y k1) k1 := by
  have h := f2Circuit_evalBits (f2Inv y k1) k1
  rw [f2_f2Inv] at h
  rw [← h, f2InvCircuit, evalBits_reverse_cancel wellFormedList_f2Circuit]

/-! ### 6. Quantum Dynamic Key Schedule Circuit (`main.tex:294-323, 344`) -/

/-- The single 128-cycle for 113-bit left circular rotation on 128 qubits (`k ↦ (113k) mod 128`). -/
@[expose] def lcr113Cycle128 : List ℕ :=
  (List.range 128).map fun k => (k * 113) % 128

/-- 127-SWAP parallel 113-bit left circular rotation circuit on 128 qubits (7 parallel layers). -/
@[expose] def lcr113Circuit128 : List RevGate := cycleSwapCircuit lcr113Cycle128

private theorem lcr113Cycle128_nodup : lcr113Cycle128.Nodup := by
  rw [lcr113Cycle128]
  refine List.Nodup.map_on (fun a ha b hb hab => ?_) List.nodup_range
  have ha' : a < 128 := List.mem_range.mp ha
  have hb' : b < 128 := List.mem_range.mp hb
  have hmul : (a * 113 % 128 * 17) % 128 = (b * 113 % 128 * 17) % 128 := by rw [hab]
  rw [Nat.mod_mul_mod, Nat.mod_mul_mod] at hmul
  omega

private theorem lcr113Cycle128_lt : ∀ x ∈ lcr113Cycle128, x < 128 := by
  intro x hx
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
  exact Nat.mod_lt _ (by omega)

/-- `lcr113Circuit128` is well-formed on 128 qubits, uses exactly `127` SWAP gates, and executes in
`7` parallel SWAP layers (`≤ 9` layers reported in `main.tex:294`). -/
theorem lcr113Circuit128_spec :
    WellFormedList 128 lcr113Circuit128 ∧
    countsOf lcr113Circuit128 = ⟨0, 0, 0, 127⟩ ∧
    (cycleSwapLayers lcr113Cycle128).length = 7 := by
  have hwf := wellFormedList_cycleSwapCircuit lcr113Cycle128_nodup lcr113Cycle128_lt
  have hlen : lcr113Cycle128.length = 128 := by simp [lcr113Cycle128]
  refine ⟨hwf.1, ?_, ?_⟩
  · have hc := countsOf_cycleSwapCircuit lcr113Cycle128 (by omega)
    simpa [lcr113Circuit128, hlen] using hc
  · exact length_cycleSwapLayers_pow2 lcr113Cycle128 7 (by rw [hlen]; rfl)

private theorem lcr113Circuit128_swaps :
    ∀ g ∈ lcr113Circuit128, g.isSwapIn 128 = true :=
  (wellFormedList_cycleSwapCircuit lcr113Cycle128_nodup lcr113Cycle128_lt).2

private theorem lcr113Cycle128_length : lcr113Cycle128.length = 128 := by
  rw [lcr113Cycle128, List.length_map, List.length_range]

private theorem lcr113Cycle128_getElem (k : ℕ) (hk : k < lcr113Cycle128.length) :
    lcr113Cycle128[k]'hk = (k * 113) % 128 := by
  have hk1 : k < ((List.range 128).map fun j => (j * 113) % 128).length := hk
  have h1 : ((List.range 128).map fun j => (j * 113) % 128)[k]'hk1 =
      (((List.range 128)[k]'(by simpa using hk1)) * 113) % 128 :=
    List.getElem_map _
  exact h1.trans (by rw [List.getElem_range])

private theorem evalSwapsOnPerm_lcr113Circuit128 :
    ∀ i : Fin 128, evalSwapsOnPerm lcr113Circuit128 i.val = (i.val + 15) % 128 := by
  intro i
  set k := (i.val * 17) % 128
  have hk : k < lcr113Cycle128.length := by
    rw [lcr113Cycle128_length]; exact Nat.mod_lt _ (by omega)
  have hget : lcr113Cycle128[k]'hk = i.val := by
    rw [lcr113Cycle128_getElem]
    dsimp only [k]
    rw [Nat.mod_mul_mod]
    have hi : i.val < 128 := i.isLt
    omega
  have hcyc := (evalSwapsOnPerm_cycleSwapCircuit lcr113Cycle128_nodup).1 k hk
  rw [hget] at hcyc
  rw [lcr113Circuit128, hcyc, lcr113Cycle128_getElem]
  rw [lcr113Cycle128_length]
  dsimp only [k]
  have h1 : (i.val * 17 % 128 + 128 - 1) % 128 = (i.val * 17 + 127) % 128 := by omega
  rw [h1, Nat.mod_mul_mod]
  omega

/-- Functional bitstring correctness of `lcr113Circuit128`: rotates a 128-bit key register left
by 113 bits. -/
theorem lcr113Circuit128_evalBits (k : BitVec 128) :
    evalBits lcr113Circuit128 (equivBitVec.symm k) = equivBitVec.symm (k.rotateLeft 113) := by
  refine funext_readBit fun q => ?_
  by_cases hq : q < 128
  · rw [readBit_evalBits_of_swaps lcr113Circuit128_swaps,
      evalSwapsOnPerm_lcr113Circuit128 ⟨q, hq⟩]
    rw [readBit_of_lt _ (by omega), readBit_of_lt _ hq]
    simp only [equivBitVec_symm_apply, BitVec.getElem_rotateLeft]
    split_ifs <;> (congr 1; omega)
  · rw [readBit_of_le _ (Nat.le_of_not_lt hq), readBit_of_le _ (Nat.le_of_not_lt hq)]

/-- Round-counter `NOT` gates on wires `[10..14]` for round counter `rc` (Table `round`,
`main.tex:296-315`). -/
@[expose] def rcNotCircuit (rc : ℕ) : List RevGate :=
  ((List.range 5).filter fun b => (BitVec.ofNat 5 rc).getLsbD b).map fun b =>
    RevGate.not (10 + b)

/-- 128-qubit reversible key-schedule step circuit `K^{i-1} ↦ Kⁱ` (`main.tex:294, 344`):
127-SWAP 113-bit left circular rotation, two parallel `S`-boxes on `[127:124]` and `[123:120]`,
and round-counter `NOT` gates on `[14:10]`. -/
@[expose] def keyScheduleCircuit (rc : ℕ) : List RevGate :=
  lcr113Circuit128 ++
  mapWiresList (fun t => 124 + t) sboxCircuit ++
  mapWiresList (fun t => 120 + t) sboxCircuit ++
  rcNotCircuit rc

/-- `keyScheduleCircuit rc` is well-formed on 128 qubits for every `rc`. -/
theorem wellFormedList_keyScheduleCircuit (rc : ℕ) :
    WellFormedList 128 (keyScheduleCircuit rc) := by
  rw [keyScheduleCircuit, wellFormedList_append, wellFormedList_append, wellFormedList_append]
  refine ⟨⟨⟨lcr113Circuit128_spec.1, ?_⟩, ?_⟩, ?_⟩
  · exact wellFormedList_mapWiresList (fun _ hi => by omega) (fun _ _ _ _ h => by omega)
      wellFormedList_sboxCircuit
  · exact wellFormedList_mapWiresList (fun _ hi => by omega) (fun _ _ _ _ h => by omega)
      wellFormedList_sboxCircuit
  · intro g hg
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hg
    have hbr : b < 5 := List.mem_range.mp (List.mem_filter.mp hb).1
    rw [RevGate.wellFormed_not]; omega

private theorem countsOf_rcNotCircuit (rc : ℕ) :
    countsOf (rcNotCircuit rc) = ⟨roundCounterNotCount rc, 0, 0, 0⟩ := by
  have hmap : ∀ (l : List ℕ),
      countsOf (l.map fun b => RevGate.not (10 + b)) = ⟨l.length, 0, 0, 0⟩ := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.map_cons, countsOf_cons, ih, ResourceCounts.ofGate_not, List.length_cons]
      ext <;> simp [Nat.add_comm]
  exact hmap _

/-- Exact resource counts of `keyScheduleCircuit rc` matching Table 3 (`main.tex:344`):
`4 + RC` `NOT`, `10` `CNOT`, `8` `CCNOT`, `131` `SWAP`, `TOTAL = 153 + RC`, `COST = 62 + RC`,
and `COST♠ = 455 + RC`. -/
theorem countsOf_keyScheduleCircuit (rc : ℕ) :
    countsOf (keyScheduleCircuit rc) = ⟨4 + roundCounterNotCount rc, 10, 8, 131⟩ ∧
    (countsOf (keyScheduleCircuit rc)).totalGates = 153 + roundCounterNotCount rc ∧
    (countsOf (keyScheduleCircuit rc)).baselineCost = 62 + roundCounterNotCount rc ∧
    (countsOf (keyScheduleCircuit rc)).swapInclusiveCost = 455 + roundCounterNotCount rc := by
  have hc : countsOf (keyScheduleCircuit rc) = ⟨4 + roundCounterNotCount rc, 10, 8, 131⟩ := by
    simp only [keyScheduleCircuit, countsOf_append, lcr113Circuit128_spec.2.1,
      countsOf_mapWiresList, countsOf_sboxCircuit.1, countsOf_rcNotCircuit]
    ext <;> simp only [ResourceCounts.notCount_add, ResourceCounts.cnotCount_add,
      ResourceCounts.ccnotCount_add, ResourceCounts.swapCount_add]
  refine ⟨hc, ?_, ?_, ?_⟩
  · rw [hc, ResourceCounts.totalGates_mk]; omega
  · rw [hc, ResourceCounts.baselineCost_mk]; omega
  · rw [hc, ResourceCounts.swapInclusiveCost_mk]; omega

private theorem readBit_evalBits_rcNotCircuit (rc : ℕ) (x : Fin 128 → Bool) (q : ℕ) :
    readBit (evalBits (rcNotCircuit rc) x) q =
      if 10 ≤ q ∧ q < 15 then readBit x q ^^ (BitVec.ofNat 5 rc).getLsbD (q - 10)
      else readBit x q := by
  have hgen : ∀ (l : List ℕ), l.Nodup → (∀ b ∈ l, b < 5) →
      ∀ (y : Fin 128 → Bool),
        readBit (evalBits (l.map fun b => RevGate.not (10 + b)) y) q =
          (readBit y q ^^ decide (∃ b ∈ l, 10 + b = q)) := by
    intro l hnd hlt y
    induction l generalizing y with
    | nil => simp
    | cons a t ih =>
      obtain ⟨ha_not, ht_nd⟩ := List.nodup_cons.mp hnd
      have ha_lt : a < 5 := hlt a List.mem_cons_self
      have ht_lt : ∀ b ∈ t, b < 5 := fun b hb => hlt b (List.mem_cons_of_mem a hb)
      simp only [List.map_cons, evalBits_cons]
      rw [ih ht_nd ht_lt, RevGate.readBit_evalStep_not (by omega)]
      by_cases hqa : q = 10 + a
      · subst hqa
        have hnot : ¬ (∃ b ∈ t, 10 + b = 10 + a) := by
          rintro ⟨b, hb, hba⟩
          exact ha_not (show a = b by omega ▸ hb)
        have hex : ∃ b ∈ a :: t, 10 + b = 10 + a := ⟨a, List.mem_cons_self, rfl⟩
        rw [decide_eq_true rfl, decide_eq_false hnot, decide_eq_true hex, Bool.xor_false]
      · have heq : (∃ b ∈ a :: t, 10 + b = q) ↔ (∃ b ∈ t, 10 + b = q) := by
          constructor
          · rintro ⟨b, hb, hbq⟩
            rcases List.mem_cons.mp hb with rfl | hb'
            · exact absurd hbq.symm hqa
            · exact ⟨b, hb', hbq⟩
          · rintro ⟨b, hb, hbq⟩
            exact ⟨b, List.mem_cons_of_mem a hb, hbq⟩
        rw [decide_eq_false hqa, Bool.xor_false, decide_eq_decide.mpr heq]
  have hnd : ((List.range 5).filter fun b => (BitVec.ofNat 5 rc).getLsbD b).Nodup :=
    List.Nodup.filter _ List.nodup_range
  have hlt : ∀ b ∈ (List.range 5).filter fun b => (BitVec.ofNat 5 rc).getLsbD b, b < 5 :=
    fun b hb => List.mem_range.mp (List.mem_filter.mp hb).1
  rw [rcNotCircuit, hgen _ hnd hlt x]
  by_cases hq : 10 ≤ q ∧ q < 15
  · rw [ite_pos hq]
    have hiff : (∃ b ∈ (List.range 5).filter (fun b => (BitVec.ofNat 5 rc).getLsbD b),
        10 + b = q) ↔ (BitVec.ofNat 5 rc).getLsbD (q - 10) = true := by
      constructor
      · rintro ⟨b, hb, hbq⟩
        have hb' := (List.mem_filter.mp hb).2
        rw [show q - 10 = b by omega]
        exact hb'
      · intro hbit
        exact ⟨q - 10, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), hbit⟩, by omega⟩
    cases hbit : (BitVec.ofNat 5 rc).getLsbD (q - 10)
    · have hno : ¬ ∃ b ∈ (List.range 5).filter (fun b => (BitVec.ofNat 5 rc).getLsbD b),
          10 + b = q := fun h => by rw [hiff.mp h] at hbit; exact Bool.noConfusion hbit
      rw [decide_eq_false hno, Bool.xor_false]
    · have hyes : ∃ b ∈ (List.range 5).filter (fun b => (BitVec.ofNat 5 rc).getLsbD b),
          10 + b = q := hiff.mpr hbit
      rw [decide_eq_true hyes]
  · rw [ite_neg hq]
    have hno : ¬ ∃ b ∈ (List.range 5).filter (fun b => (BitVec.ofNat 5 rc).getLsbD b),
        10 + b = q := by
      rintro ⟨b, hb, hbq⟩
      have := hlt b hb
      omega
    rw [decide_eq_false hno, Bool.xor_false]

/-- Functional bitstring correctness of `keyScheduleCircuit rc`: transforms `|K⟩` into
`|keyScheduleStep rc K⟩` on 128 qubits. -/
theorem keyScheduleCircuit_evalBits (rc : ℕ) (k : BitVec 128) :
    evalBits (keyScheduleCircuit rc) (equivBitVec.symm k) =
      equivBitVec.symm (keyScheduleStep rc k) := by
  simp only [keyScheduleCircuit, evalBits_append]
  rw [lcr113Circuit128_evalBits]
  set t0 := k.rotateLeft 113
  set s1 := evalBits (mapWiresList (fun t => 124 + t) sboxCircuit) (equivBitVec.symm t0)
  set s2 := evalBits (mapWiresList (fun t => 120 + t) sboxCircuit) s1
  have hfr1 := evalBits_mapWiresList (k := 4) (m := 128) (f := fun t => 124 + t)
    (fun _ hi => by omega) (fun _ _ _ _ h => by omega) wellFormedList_sboxCircuit
    (equivBitVec.symm t0)
  have hsl1 : (fun j : Fin 4 => readBit (equivBitVec.symm t0) (124 + j.val)) =
      equivBitVec.symm (t0.extractLsb' 124 4) := by
    funext j
    rw [readBit_of_lt _ (by omega), equivBitVec_symm_apply, equivBitVec_symm_apply,
      ← BitVec.getLsbD_eq_getElem (by omega), ← BitVec.getLsbD_eq_getElem j.isLt,
      BitVec.getLsbD_extractLsb']
    simp only [j.isLt, decide_true, Bool.true_and]
  have hs1 : ∀ q, readBit s1 q =
      if 124 ≤ q ∧ q < 128 then (sbox (t0.extractLsb' 124 4)).getLsbD (q - 124)
      else readBit (equivBitVec.symm t0) q := by
    intro q
    by_cases hq : 124 ≤ q ∧ q < 128
    · have h1 := hfr1.1 ⟨q - 124, by omega⟩
      rw [show 124 + (q - 124) = q by omega, hsl1, sboxCircuit_evalBits] at h1
      rw [ite_pos hq, h1, readBit_of_lt _ (by omega), equivBitVec_symm_apply,
        ← BitVec.getLsbD_eq_getElem (by omega)]
    · rw [ite_neg hq, hfr1.2 q (fun i hi => by omega)]
  have hfr2 := evalBits_mapWiresList (k := 4) (m := 128) (f := fun t => 120 + t)
    (fun _ hi => by omega) (fun _ _ _ _ h => by omega) wellFormedList_sboxCircuit s1
  have hsl2 : (fun j : Fin 4 => readBit s1 (120 + j.val)) =
      equivBitVec.symm (t0.extractLsb' 120 4) := by
    funext j
    rw [hs1 (120 + j.val), ite_neg (by omega), readBit_of_lt _ (by omega),
      equivBitVec_symm_apply, equivBitVec_symm_apply,
      ← BitVec.getLsbD_eq_getElem (by omega), ← BitVec.getLsbD_eq_getElem j.isLt,
      BitVec.getLsbD_extractLsb']
    simp only [j.isLt, decide_true, Bool.true_and]
  have hs2 : ∀ q, readBit s2 q =
      if 120 ≤ q ∧ q < 124 then (sbox (t0.extractLsb' 120 4)).getLsbD (q - 120)
      else readBit s1 q := by
    intro q
    by_cases hq : 120 ≤ q ∧ q < 124
    · have h1 := hfr2.1 ⟨q - 120, by omega⟩
      rw [show 120 + (q - 120) = q by omega, hsl2, sboxCircuit_evalBits] at h1
      rw [ite_pos hq, h1, readBit_of_lt _ (by omega), equivBitVec_symm_apply,
        ← BitVec.getLsbD_eq_getElem (by omega)]
    · rw [ite_neg hq, hfr2.2 q (fun i hi => by omega)]
  refine funext_readBit fun q => ?_
  rw [readBit_evalBits_rcNotCircuit]
  by_cases hq : q < 128
  · rw [readBit_of_lt (equivBitVec.symm (keyScheduleStep rc k)) hq, equivBitVec_symm_apply,
      ← BitVec.getLsbD_eq_getElem hq, getLsbD_keyScheduleStep rc k hq]
    dsimp only
    by_cases h1 : q < 10
    · rw [ite_neg (by omega), ite_pos h1, hs2 q, ite_neg (by omega), hs1 q, ite_neg (by omega),
        readBit_of_lt _ hq, equivBitVec_symm_apply, ← BitVec.getLsbD_eq_getElem hq,
        BitVec.getLsbD_extractLsb']
      simp only [h1, decide_true, Bool.true_and, Nat.zero_add]; rfl
    · by_cases h2 : q < 15
      · rw [ite_pos (by omega), ite_neg h1, ite_pos h2, hs2 q, ite_neg (by omega), hs1 q,
          ite_neg (by omega), readBit_of_lt _ hq, equivBitVec_symm_apply,
          ← BitVec.getLsbD_eq_getElem hq, BitVec.getLsbD_xor, BitVec.getLsbD_extractLsb']
        simp only [show q - 10 < 5 by omega, decide_true, Bool.true_and,
          show 10 + (q - 10) = q by omega]; rfl
      · by_cases h3 : q < 120
        · rw [ite_neg (by omega), ite_neg h1, ite_neg h2, ite_pos h3, hs2 q, ite_neg (by omega),
            hs1 q, ite_neg (by omega), readBit_of_lt _ hq, equivBitVec_symm_apply,
            ← BitVec.getLsbD_eq_getElem hq, BitVec.getLsbD_extractLsb']
          simp only [show q - 15 < 105 by omega, decide_true, Bool.true_and,
            show 15 + (q - 15) = q by omega]; rfl
        · by_cases h4 : q < 124
          · rw [ite_neg (by omega), ite_neg h1, ite_neg h2, ite_neg h3, ite_pos h4,
              hs2 q, ite_pos (by omega)]
          · rw [ite_neg (by omega), ite_neg h1, ite_neg h2, ite_neg h3, ite_neg h4,
              hs2 q, ite_neg (by omega), hs1 q, ite_pos (by omega)]
  · rw [ite_neg (by omega), hs2 q, ite_neg (by omega), hs1 q, ite_neg (by omega),
      readBit_of_le _ (Nat.le_of_not_lt hq), readBit_of_le _ (Nat.le_of_not_lt hq)]

/-- Unitary Hilbert-space correctness of `keyScheduleCircuit rc` on `Cslib.Quantum.Qubits 128`. -/
theorem keyScheduleCircuit_correct (rc : ℕ) (k : BitVec 128) :
    Cslib.Quantum.Circuit.eval (toCircuit 128 (keyScheduleCircuit rc))
      (ket (equivBitVec.symm k)) =
      ket (equivBitVec.symm (keyScheduleStep rc k)) := by
  rw [toCircuit_eval_ket (wellFormedList_keyScheduleCircuit rc), keyScheduleCircuit_evalBits]

end Papers.arxiv_2605_27443
