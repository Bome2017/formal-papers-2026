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

public import CslibFrontier.Computability.Circuit.Quantum.Classical
public import CslibFrontier.Foundations.Data.BitString.BitVec
public import Mathlib.Data.List.Nodup

/-!
# Reversible Quantum Circuit Bridge on `Cslib.Quantum`

This module connects structured reversible circuits over the paper's gate set
`{NOT, CNOT, CCNOT, SWAP}` (`main.tex:244-371`) to the canonical unitary quantum circuit semantics
`Cslib.Quantum.Circuit` and `Cslib.Quantum.GateCode` from `CslibFrontier`.

## Main definitions

* `Papers.arxiv_2605_27443.RevGate`: reversible gate inductive (`not`, `cnot`, `ccnot`, `swap`).
* `Papers.arxiv_2605_27443.RevGate.toGateCodes`, `toGateCodesList`, `toCircuit`: lowering to
  `Cslib.Quantum.GateCode` (decomposing `SWAP` via `Cslib.Quantum.GateCode.swapWireCodes` into
  three `CNOT`s) and to unitary `Cslib.Quantum.Circuit m` on `Cslib.Quantum.Qubits m`.
* `Papers.arxiv_2605_27443.RevGate.evalBits`, `mapWiresList`: direct bitstring semantics and
  wire-embedding combinators.
* `Papers.arxiv_2605_27443.ResourceCounts`, `countsOf`, `circuitDepth`: exact gate-count,
  cost (`NOT + CNOT + 6·CCNOT`, and `+ 3·SWAP` for SWAP-inclusive cost), and parallel depth
  functions directly computed from concrete `List RevGate` circuits.
* `Papers.arxiv_2605_27443.cycleSwapLayers`, `cycleSwapCircuit`: recursive parallel cycle-halving
  SWAP network realizing any cycle of length `L` in `L - 1` SWAPs.

## Main results

* `Papers.arxiv_2605_27443.toCircuit_eval_ket`: unitary action of `toCircuit m gs` on every
  computational basis state `|x⟩` matches `|evalBits gs x⟩`.
* `Papers.arxiv_2605_27443.toCircuit_eval_reverse_cancel`: reversing any well-formed reversible
  circuit yields its exact unitary inverse on all superpositions `ψ : Cslib.Quantum.Qubits m`.
* `Papers.arxiv_2605_27443.evalBits_mapWiresList`: wire-embedding frame theorem for composing
  sub-circuits into larger quantum registers.
* `Papers.arxiv_2605_27443.countsOf_cycleSwapCircuit`, `evalBits_cycleSwapCircuit`: exact
  `L - 1` SWAP count and cyclic-shift correctness for `cycleSwapCircuit`.
-/

public section

namespace Papers.arxiv_2605_27443

open Cslib.Quantum
open Cslib.Quantum.GateCode

/-! ### Reversible Gate Set `{NOT, CNOT, CCNOT, SWAP}` -/

/-- Elementary reversible gates used in the GFSPX quantum circuit realization (`main.tex:336`). -/
inductive RevGate where
  /-- Pauli-X (`NOT`) gate on wire `t`. -/
  | not (t : ℕ)
  /-- Controlled-NOT (`CNOT`) gate with control `c` and target `t`. -/
  | cnot (c t : ℕ)
  /-- Doubly-controlled-NOT (`CCNOT` / Toffoli) gate with controls `c1`, `c2` and target `t`. -/
  | ccnot (c1 c2 t : ℕ)
  /-- Two-qubit `SWAP` gate exchanging wires `u` and `v`. -/
  | swap (u v : ℕ)
  deriving DecidableEq, Repr

namespace RevGate

/-- Wires touched by a single reversible gate. -/
@[expose] def wires : RevGate → List ℕ
  | .not t => [t]
  | .cnot c t => [c, t]
  | .ccnot c1 c2 t => [c1, c2, t]
  | .swap u v => [u, v]

/-- Wire list of a `NOT` gate. -/
theorem wires_not (t : ℕ) : (RevGate.not t).wires = [t] := rfl

/-- Wire list of a `CNOT` gate. -/
theorem wires_cnot (c t : ℕ) : (RevGate.cnot c t).wires = [c, t] := rfl

/-- Wire list of a `CCNOT` gate. -/
theorem wires_ccnot (c1 c2 t : ℕ) : (RevGate.ccnot c1 c2 t).wires = [c1, c2, t] := rfl

/-- Wire list of a `SWAP` gate. -/
theorem wires_swap (u v : ℕ) : (RevGate.swap u v).wires = [u, v] := rfl

/-- Well-formedness of a reversible gate on `m` qubits: all wires are distinct and below `m`. -/
@[expose] def WellFormed (m : ℕ) : RevGate → Prop
  | .not t => t < m
  | .cnot c t => c < m ∧ t < m ∧ c ≠ t
  | .ccnot c1 c2 t => c1 < m ∧ c2 < m ∧ t < m ∧ c1 ≠ c2 ∧ c1 ≠ t ∧ c2 ≠ t
  | .swap u v => u < m ∧ v < m ∧ u ≠ v

/-- Well-formedness criterion for a `NOT` gate. -/
theorem wellFormed_not (m t : ℕ) : (RevGate.not t).WellFormed m ↔ t < m := Iff.rfl

/-- Well-formedness criterion for a `CNOT` gate. -/
theorem wellFormed_cnot (m c t : ℕ) :
    (RevGate.cnot c t).WellFormed m ↔ c < m ∧ t < m ∧ c ≠ t := Iff.rfl

/-- Well-formedness criterion for a `CCNOT` gate. -/
theorem wellFormed_ccnot (m c1 c2 t : ℕ) :
    (RevGate.ccnot c1 c2 t).WellFormed m ↔
      c1 < m ∧ c2 < m ∧ t < m ∧ c1 ≠ c2 ∧ c1 ≠ t ∧ c2 ≠ t := Iff.rfl

/-- Well-formedness criterion for a `SWAP` gate. -/
theorem wellFormed_swap (m u v : ℕ) :
    (RevGate.swap u v).WellFormed m ↔ u < m ∧ v < m ∧ u ≠ v := Iff.rfl

/-- Monotonicity of gate well-formedness under register widening `m ≤ n`. -/
theorem WellFormed.mono {m n : ℕ} (hmn : m ≤ n) {g : RevGate} (hg : g.WellFormed m) :
    g.WellFormed n := by
  cases g with
  | not t => exact Nat.lt_of_lt_of_le hg hmn
  | cnot c t => exact ⟨Nat.lt_of_lt_of_le hg.1 hmn, Nat.lt_of_lt_of_le hg.2.1 hmn, hg.2.2⟩
  | ccnot c1 c2 t =>
    exact ⟨Nat.lt_of_lt_of_le hg.1 hmn, Nat.lt_of_lt_of_le hg.2.1 hmn,
      Nat.lt_of_lt_of_le hg.2.2.1 hmn, hg.2.2.2⟩
  | swap u v => exact ⟨Nat.lt_of_lt_of_le hg.1 hmn, Nat.lt_of_lt_of_le hg.2.1 hmn, hg.2.2⟩

/-- Decidability of `RevGate.WellFormed`. -/
instance instDecidableWellFormed (m : ℕ) : DecidablePred (WellFormed m)
  | .not _ => inferInstanceAs (Decidable (_ < _))
  | .cnot _ _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))
  | .ccnot _ _ _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
  | .swap _ _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Lowering a reversible gate to `Cslib.Quantum.GateCode`s (`SWAP` decomposes into 3 `CNOT`s via
`Cslib.Quantum.GateCode.swapWireCodes`). -/
@[expose] def toGateCodes : RevGate → List GateCode
  | .not t => [(false, t, [])]
  | .cnot c t => [(false, t, [c])]
  | .ccnot c1 c2 t => [(false, t, [c1, c2])]
  | .swap u v => swapWireCodes u v

/-- Direct classical action of a single reversible gate on a computational basis bitstring. -/
@[expose] def evalStep {m : ℕ} (g : RevGate) (x : Fin m → Bool) : Fin m → Bool :=
  match g with
  | .not t => fun q => x q ^^ decide (q.val = t)
  | .cnot c t => fun q => x q ^^ (decide (q.val = t) && readBit x c)
  | .ccnot c1 c2 t => fun q => x q ^^ (decide (q.val = t) && readBit x c1 && readBit x c2)
  | .swap u v => fun q =>
    if q.val = u then readBit x v
    else if q.val = v then readBit x u
    else x q

/-- Wire-relabeling map on a single reversible gate. -/
@[expose] def mapWires (f : ℕ → ℕ) : RevGate → RevGate
  | .not t => .not (f t)
  | .cnot c t => .cnot (f c) (f t)
  | .ccnot c1 c2 t => .ccnot (f c1) (f c2) (f t)
  | .swap u v => .swap (f u) (f v)

/-- Well-formedness of a gate implies its lowering is `Cslib.Quantum.GateCode.IsClassical`. -/
theorem isClassical_toGateCodes {m : ℕ} {g : RevGate} (hg : g.WellFormed m) :
    IsClassical m g.toGateCodes := by
  cases g with
  | not t =>
    have ht : t < m := hg
    intro c hc
    obtain rfl := List.mem_singleton.mp hc
    exact ⟨rfl, by simp [GateCode.WellFormed, ht]⟩
  | cnot c t =>
    intro gc hgc
    obtain rfl := List.mem_singleton.mp hgc
    rcases hg with ⟨hc, ht, hne⟩
    refine ⟨rfl, ?_⟩
    simp [GateCode.WellFormed, hc, ht, hne.symm]
  | ccnot c1 c2 t =>
    intro gc hgc
    obtain rfl := List.mem_singleton.mp hgc
    rcases hg with ⟨h1, h2, ht, h12, h1t, h2t⟩
    refine ⟨rfl, ?_⟩
    simp [GateCode.WellFormed, h1, h2, ht, h12, h1t.symm, h2t.symm]
  | swap u v =>
    rcases hg with ⟨hu, hv, huv⟩
    exact isClassical_swapWireCodes huv hu hv

/-- Every well-formed `RevGate` acts identically to its lowered `GateCode` list under
`Cslib.Quantum.GateCode.classicalRun`. -/
theorem classicalRun_toGateCodes {m : ℕ} {g : RevGate} (hg : g.WellFormed m) (x : Fin m → Bool) :
    classicalRun g.toGateCodes x = g.evalStep x := by
  refine funext_readBit fun q => ?_
  cases g with
  | not t =>
    have ht : t < m := hg
    simp only [toGateCodes, classicalRun_cons, classicalRun_nil, readBit_classicalStep,
      target_mk, controls_mk, List.all_nil, Bool.and_true]
    by_cases hq : q < m
    · rw [readBit_of_lt _ hq, readBit_of_lt _ hq]
      simp [evalStep, ht]
    · rw [readBit_of_le _ (Nat.le_of_not_lt hq), readBit_of_le _ (Nat.le_of_not_lt hq)]
      have hne : q ≠ t := by omega
      simp [hne]
  | cnot c t =>
    rcases hg with ⟨hc, ht, hne⟩
    simp only [toGateCodes, classicalRun_cons, classicalRun_nil, readBit_classicalStep,
      target_mk, controls_mk, List.all_cons, List.all_nil, Bool.and_true]
    by_cases hq : q < m
    · rw [readBit_of_lt _ hq, readBit_of_lt _ hq]
      simp [evalStep, ht]
    · rw [readBit_of_le _ (Nat.le_of_not_lt hq), readBit_of_le _ (Nat.le_of_not_lt hq)]
      have hqt : q ≠ t := by omega
      simp [hqt]
  | ccnot c1 c2 t =>
    rcases hg with ⟨h1, h2, ht, _, _, _⟩
    simp only [toGateCodes, classicalRun_cons, classicalRun_nil, readBit_classicalStep,
      target_mk, controls_mk, List.all_cons, List.all_nil, Bool.and_true]
    by_cases hq : q < m
    · rw [readBit_of_lt _ hq, readBit_of_lt _ hq]
      simp [evalStep, ht, Bool.and_assoc]
    · rw [readBit_of_le _ (Nat.le_of_not_lt hq), readBit_of_le _ (Nat.le_of_not_lt hq)]
      have hqt : q ≠ t := by omega
      simp [hqt]
  | swap u v =>
    rcases hg with ⟨hu, hv, huv⟩
    simp only [toGateCodes]
    by_cases hqu : q = u
    · subst hqu
      rw [readBit_classicalRun_swapWireCodes huv hu hv, readBit_of_lt _ hu]
      simp [evalStep]
    · by_cases hqv : q = v
      · subst hqv
        have hswap : readBit (classicalRun (swapWireCodes u q) x) q = readBit x u := by
          simp only [swapWireCodes, classicalRun_cons, classicalRun_nil, readBit_classicalStep,
            target_mk, controls_mk, List.all_cons, List.all_nil, Bool.and_true, hu, hv,
            huv.symm, decide_true, Bool.true_and, and_self]
          cases readBit x q <;> cases readBit x u <;> rfl
        rw [hswap, readBit_of_lt _ hv]
        simp [evalStep, hqu]
      · rw [readBit_classicalRun_swapWireCodes_of_ne hqu hqv]
        by_cases hq : q < m
        · rw [readBit_of_lt _ hq, readBit_of_lt _ hq]
          simp [evalStep, hqu, hqv]
        · rw [readBit_of_le _ (Nat.le_of_not_lt hq), readBit_of_le _ (Nat.le_of_not_lt hq)]

/-- Every well-formed `RevGate` is an involution under `evalStep`. -/
theorem evalStep_evalStep {m : ℕ} {g : RevGate} (hg : g.WellFormed m) (x : Fin m → Bool) :
    g.evalStep (g.evalStep x) = x := by
  funext q
  cases g with
  | not t =>
    simp [evalStep]
  | cnot c t =>
    rcases hg with ⟨hc, ht, hne⟩
    have hread : readBit (evalStep (.cnot c t) x) c = readBit x c := by
      rw [readBit_of_lt _ hc, readBit_of_lt _ hc]
      simp [evalStep, hne]
    conv_lhs => rw [evalStep]
    rw [hread, evalStep]
    simp only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  | ccnot c1 c2 t =>
    rcases hg with ⟨h1, h2, ht, _, h1t, h2t⟩
    have hr1 : readBit (evalStep (.ccnot c1 c2 t) x) c1 = readBit x c1 := by
      rw [readBit_of_lt _ h1, readBit_of_lt _ h1]
      simp [evalStep, h1t]
    have hr2 : readBit (evalStep (.ccnot c1 c2 t) x) c2 = readBit x c2 := by
      rw [readBit_of_lt _ h2, readBit_of_lt _ h2]
      simp [evalStep, h2t]
    conv_lhs => rw [evalStep]
    rw [hr1, hr2, evalStep]
    simp only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  | swap u v =>
    rcases hg with ⟨hu, hv, huv⟩
    have hru : readBit (evalStep (.swap u v) x) u = readBit x v := by
      rw [readBit_of_lt _ hu]; simp [evalStep]
    have hrv : readBit (evalStep (.swap u v) x) v = readBit x u := by
      rw [readBit_of_lt _ hv]; simp [evalStep, huv.symm]
    conv_lhs => rw [evalStep]
    rw [hru, hrv]
    dsimp only
    split_ifs with h1 h2
    · rw [readBit_of_lt _ hu]; exact congrArg x (Fin.ext h1.symm)
    · rw [readBit_of_lt _ hv]; exact congrArg x (Fin.ext h2.symm)
    · simp [evalStep, h1, h2]

/-- Bit-level update lemma for `RevGate.not`. -/
theorem readBit_evalStep_not {m : ℕ} {t : ℕ} (ht : t < m) (x : Fin m → Bool) (q : ℕ) :
    readBit (evalStep (.not t) x) q = (readBit x q ^^ decide (q = t)) := by
  by_cases hq : q < m
  · rw [readBit_of_lt _ hq, readBit_of_lt _ hq]; simp [evalStep]
  · rw [readBit_of_le _ (Nat.le_of_not_lt hq), readBit_of_le _ (Nat.le_of_not_lt hq)]
    have : q ≠ t := by omega
    simp [this]

/-- Bit-level update lemma for `RevGate.cnot`. -/
theorem readBit_evalStep_cnot {m : ℕ} {c t : ℕ} (ht : t < m) (x : Fin m → Bool) (q : ℕ) :
    readBit (evalStep (.cnot c t) x) q = (readBit x q ^^ (decide (q = t) && readBit x c)) := by
  by_cases hq : q < m
  · rw [readBit_of_lt _ hq, readBit_of_lt _ hq]; simp [evalStep]
  · rw [readBit_of_le _ (Nat.le_of_not_lt hq), readBit_of_le _ (Nat.le_of_not_lt hq)]
    have : q ≠ t := by omega
    simp [this]

/-- Bit-level update lemma for `RevGate.ccnot`. -/
theorem readBit_evalStep_ccnot {m : ℕ} {c1 c2 t : ℕ} (ht : t < m) (x : Fin m → Bool) (q : ℕ) :
    readBit (evalStep (.ccnot c1 c2 t) x) q =
      (readBit x q ^^ (decide (q = t) && readBit x c1 && readBit x c2)) := by
  by_cases hq : q < m
  · rw [readBit_of_lt _ hq, readBit_of_lt _ hq]; simp [evalStep]
  · rw [readBit_of_le _ (Nat.le_of_not_lt hq), readBit_of_le _ (Nat.le_of_not_lt hq)]
    have : q ≠ t := by omega
    simp [this]

/-- Bit-level update lemma for `RevGate.swap`. -/
theorem readBit_evalStep_swap {m : ℕ} {u v : ℕ} (hu : u < m) (hv : v < m) (x : Fin m → Bool)
    (q : ℕ) :
    readBit (evalStep (.swap u v) x) q =
      if q = u then readBit x v else if q = v then readBit x u else readBit x q := by
  by_cases hq : q < m
  · rw [readBit_of_lt _ hq, readBit_of_lt _ hq]; simp [evalStep]
  · have hqu : q ≠ u := by omega
    have hqv : q ≠ v := by omega
    rw [readBit_of_le _ (Nat.le_of_not_lt hq), readBit_of_le _ (Nat.le_of_not_lt hq)]
    simp [hqu, hqv]

end RevGate

/-! ### Lists of Reversible Gates & Unitary Quantum Circuit Semantics -/

/-- Well-formedness of a list of reversible gates on `m` qubits. -/
@[expose] def WellFormedList (m : ℕ) (gs : List RevGate) : Prop :=
  ∀ g ∈ gs, g.WellFormed m

/-- Decidability of `WellFormedList`. -/
instance instDecidableWellFormedList (m : ℕ) (gs : List RevGate) :
    Decidable (WellFormedList m gs) :=
  inferInstanceAs (Decidable (∀ g ∈ gs, g.WellFormed m))

/-- Append preserves well-formedness. -/
theorem wellFormedList_append {m : ℕ} {gs hs : List RevGate} :
    WellFormedList m (gs ++ hs) ↔ WellFormedList m gs ∧ WellFormedList m hs :=
  List.forall_mem_append

/-- Reversing a gate list preserves well-formedness. -/
theorem wellFormedList_reverse {m : ℕ} {gs : List RevGate} (h : WellFormedList m gs) :
    WellFormedList m gs.reverse := by
  intro g hg
  exact h g (List.mem_reverse.mp hg)

/-- `flatMap` preserves well-formedness. -/
theorem wellFormedList_flatMap {α : Type*} {m : ℕ} {l : List α} {f : α → List RevGate}
    (h : ∀ a ∈ l, WellFormedList m (f a)) : WellFormedList m (l.flatMap f) := by
  intro g hg
  obtain ⟨a, ha, hga⟩ := List.mem_flatMap.mp hg
  exact h a ha g hga

/-- Lower a list of reversible gates to `List Cslib.Quantum.GateCode`. -/
@[expose] def toGateCodesList (gs : List RevGate) : List GateCode :=
  gs.flatMap RevGate.toGateCodes

/-- Lower a list of reversible gates to an executable unitary `Cslib.Quantum.Circuit m`. -/
@[expose] noncomputable def toCircuit (m : ℕ) (gs : List RevGate) : Cslib.Quantum.Circuit m :=
  Cslib.Quantum.Circuit.ofCodes m (toGateCodesList gs)

/-- Direct bitstring execution of a list of reversible gates. -/
@[expose] def evalBits {m : ℕ} (gs : List RevGate) (x : Fin m → Bool) : Fin m → Bool :=
  gs.foldl (fun y g => g.evalStep y) x

@[simp] theorem evalBits_nil {m : ℕ} (x : Fin m → Bool) : evalBits [] x = x := rfl

@[simp] theorem evalBits_cons {m : ℕ} (g : RevGate) (gs : List RevGate) (x : Fin m → Bool) :
    evalBits (g :: gs) x = evalBits gs (g.evalStep x) := rfl

/-- Composition law for `evalBits` under list append. -/
theorem evalBits_append {m : ℕ} (gs hs : List RevGate) (x : Fin m → Bool) :
    evalBits (gs ++ hs) x = evalBits hs (evalBits gs x) :=
  List.foldl_append

/-- Composition law for `evalBits` under `List.flatMap`. -/
theorem evalBits_flatMap {α : Type*} {m : ℕ} (l : List α) (f : α → List RevGate)
    (x : Fin m → Bool) :
    evalBits (l.flatMap f) x = l.foldl (fun y a => evalBits (f a) y) x := by
  induction l generalizing x with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons, evalBits_append, List.foldl_cons]
    exact ih _

/-- A well-formed reversible circuit lowers to `Cslib.Quantum.GateCode.IsClassical`. -/
theorem isClassical_toGateCodesList {m : ℕ} {gs : List RevGate} (h : WellFormedList m gs) :
    IsClassical m (toGateCodesList gs) :=
  IsClassical.flatMap fun g hg => RevGate.isClassical_toGateCodes (h g hg)

/-- `Cslib.Quantum.GateCode.classicalRun` on the lowered gate codes agrees with `evalBits`. -/
theorem classicalRun_toGateCodesList {m : ℕ} {gs : List RevGate} (h : WellFormedList m gs)
    (x : Fin m → Bool) :
    classicalRun (toGateCodesList gs) x = evalBits gs x := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    simp only [toGateCodesList, List.flatMap_cons, classicalRun_append, evalBits_cons]
    rw [RevGate.classicalRun_toGateCodes (h g List.mem_cons_self)]
    exact ih (fun g' hg' => h g' (List.mem_cons_of_mem g hg')) _

/-- Reversing a well-formed reversible circuit is a left inverse under `evalBits`. -/
theorem evalBits_reverse_cancel {m : ℕ} {gs : List RevGate} (h : WellFormedList m gs)
    (x : Fin m → Bool) :
    evalBits gs.reverse (evalBits gs x) = x := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    have hg : g.WellFormed m := h g List.mem_cons_self
    have hgs : WellFormedList m gs := fun g' hg' => h g' (List.mem_cons_of_mem g hg')
    simp only [List.reverse_cons, evalBits_append, evalBits_cons, evalBits_nil]
    rw [ih hgs, RevGate.evalStep_evalStep hg]

/-- Reversing a well-formed reversible circuit is a right inverse under `evalBits`. -/
theorem evalBits_cancel_reverse {m : ℕ} {gs : List RevGate} (h : WellFormedList m gs)
    (y : Fin m → Bool) :
    evalBits gs (evalBits gs.reverse y) = y := by
  have hrev := evalBits_reverse_cancel (wellFormedList_reverse h) y
  simpa only [List.reverse_reverse] using hrev

/-- **Quantum basis-state bridge**: executing the unitary quantum circuit `toCircuit m gs` on
computational basis state `|x⟩` produces `|evalBits gs x⟩` in `Cslib.Quantum.Qubits m`. -/
theorem toCircuit_eval_ket {m : ℕ} {gs : List RevGate} (h : WellFormedList m gs)
    (x : Fin m → Bool) :
    Cslib.Quantum.Circuit.eval (toCircuit m gs) (ket x) = ket (evalBits gs x) := by
  rw [toCircuit, Cslib.Quantum.Circuit.eval_ofCodes_ket (isClassical_toGateCodesList h),
    classicalRun_toGateCodesList h]

private theorem classicalUnrun_toGateCodesList {m : ℕ} {gs : List RevGate}
    (h : WellFormedList m gs) (y : Fin m → Bool) :
    classicalUnrun (toGateCodesList gs) y = evalBits gs.reverse y := by
  have hcl := isClassical_toGateCodesList h
  have h1 := classicalRun_classicalUnrun hcl y
  rw [classicalRun_toGateCodesList h] at h1
  have h2 := congrArg (evalBits gs.reverse) h1
  rw [evalBits_reverse_cancel h] at h2
  exact h2

/-- **Quantum unitary uncomputation theorem**: for every well-formed reversible circuit `gs` and
every quantum superposition `ψ : Cslib.Quantum.Qubits m`, applying `toCircuit m gs.reverse` after
`toCircuit m gs` recovers `ψ` identically. -/
theorem toCircuit_eval_reverse_cancel {m : ℕ} {gs : List RevGate} (h : WellFormedList m gs)
    (ψ : Qubits m) :
    Cslib.Quantum.Circuit.eval (toCircuit m gs.reverse)
      (Cslib.Quantum.Circuit.eval (toCircuit m gs) ψ) = ψ := by
  ext y
  rw [toCircuit, Cslib.Quantum.Circuit.eval_ofCodes_apply
    (isClassical_toGateCodesList (wellFormedList_reverse h))]
  rw [toCircuit, Cslib.Quantum.Circuit.eval_ofCodes_apply (isClassical_toGateCodesList h)]
  rw [classicalUnrun_toGateCodesList (wellFormedList_reverse h), List.reverse_reverse,
    classicalUnrun_toGateCodesList h, evalBits_reverse_cancel h]

/-! ### Wire-Embedding Frame Theorem (`mapWiresList`) -/

/-- Relabel every wire in a list of reversible gates by `f : ℕ → ℕ`. -/
@[expose] def mapWiresList (f : ℕ → ℕ) (gs : List RevGate) : List RevGate :=
  gs.map (RevGate.mapWires f)

@[simp] theorem mapWiresList_nil (f : ℕ → ℕ) : mapWiresList f [] = [] := rfl

@[simp] theorem mapWiresList_cons (f : ℕ → ℕ) (g : RevGate) (gs : List RevGate) :
    mapWiresList f (g :: gs) = g.mapWires f :: mapWiresList f gs := rfl

/-- `mapWiresList` distributes over list append. -/
theorem mapWiresList_append (f : ℕ → ℕ) (gs hs : List RevGate) :
    mapWiresList f (gs ++ hs) = mapWiresList f gs ++ mapWiresList f hs :=
  List.map_append

/-- `mapWiresList` commutes with list reversal. -/
theorem mapWiresList_reverse (f : ℕ → ℕ) (gs : List RevGate) :
    mapWiresList f gs.reverse = (mapWiresList f gs).reverse :=
  List.map_reverse

/-- Embedding a well-formed `k`-qubit circuit via a wire map `f` injective on `< k` into `< m`
produces a well-formed `m`-qubit circuit. -/
theorem wellFormedList_mapWiresList {k m : ℕ} {f : ℕ → ℕ}
    (hbound : ∀ i < k, f i < m)
    (hinj : ∀ i < k, ∀ j < k, f i = f j → i = j)
    {gs : List RevGate} (hgs : WellFormedList k gs) :
    WellFormedList m (mapWiresList f gs) := by
  intro g' hg'
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
  have hw := hgs g hg
  cases g with
  | not t => exact hbound t hw
  | cnot c t =>
    rcases hw with ⟨hc, ht, hne⟩
    exact ⟨hbound c hc, hbound t ht, fun h => hne (hinj c hc t ht h)⟩
  | ccnot c1 c2 t =>
    rcases hw with ⟨h1, h2, ht, h12, h1t, h2t⟩
    exact ⟨hbound c1 h1, hbound c2 h2, hbound t ht,
      fun h => h12 (hinj c1 h1 c2 h2 h),
      fun h => h1t (hinj c1 h1 t ht h),
      fun h => h2t (hinj c2 h2 t ht h)⟩
  | swap u v =>
    rcases hw with ⟨hu, hv, hne⟩
    exact ⟨hbound u hu, hbound v hv, fun h => hne (hinj u hu v hv h)⟩

private theorem evalStep_mapWires_read {k m : ℕ} {f : ℕ → ℕ}
    (hbound : ∀ i < k, f i < m)
    (hinj : ∀ i < k, ∀ j < k, f i = f j → i = j)
    {g : RevGate} (hg : g.WellFormed k) (x : Fin m → Bool) :
    (∀ i : Fin k,
      readBit ((g.mapWires f).evalStep x) (f i.val) =
        readBit (g.evalStep fun j : Fin k => readBit x (f j.val)) i.val) ∧
    (∀ q : ℕ, (∀ i < k, f i ≠ q) →
      readBit ((g.mapWires f).evalStep x) q = readBit x q) := by
  cases g with
  | not t =>
    have ht : t < k := hg
    constructor
    · intro i
      rw [RevGate.mapWires, RevGate.readBit_evalStep_not (hbound t ht),
        RevGate.readBit_evalStep_not ht, readBit_of_lt _ i.isLt]
      have heq : decide (f i.val = f t) = decide (i.val = t) :=
        decide_eq_decide.mpr ⟨fun h => hinj i.val i.isLt t ht h, fun h => congrArg f h⟩
      rw [heq]
    · intro q hq
      rw [RevGate.mapWires, RevGate.readBit_evalStep_not (hbound t ht)]
      have hne : q ≠ f t := (hq t ht).symm
      simp [hne]
  | cnot c t =>
    rcases hg with ⟨hc, ht, _⟩
    constructor
    · intro i
      rw [RevGate.mapWires, RevGate.readBit_evalStep_cnot (hbound t ht),
        RevGate.readBit_evalStep_cnot ht, readBit_of_lt _ i.isLt, readBit_of_lt _ hc]
      have heq : decide (f i.val = f t) = decide (i.val = t) :=
        decide_eq_decide.mpr ⟨fun h => hinj i.val i.isLt t ht h, fun h => congrArg f h⟩
      rw [heq]
    · intro q hq
      rw [RevGate.mapWires, RevGate.readBit_evalStep_cnot (hbound t ht)]
      have hne : q ≠ f t := (hq t ht).symm
      simp [hne]
  | ccnot c1 c2 t =>
    rcases hg with ⟨h1, h2, ht, _, _, _⟩
    constructor
    · intro i
      rw [RevGate.mapWires, RevGate.readBit_evalStep_ccnot (hbound t ht),
        RevGate.readBit_evalStep_ccnot ht, readBit_of_lt _ i.isLt,
        readBit_of_lt _ h1, readBit_of_lt _ h2]
      have heq : decide (f i.val = f t) = decide (i.val = t) :=
        decide_eq_decide.mpr ⟨fun h => hinj i.val i.isLt t ht h, fun h => congrArg f h⟩
      rw [heq]
    · intro q hq
      rw [RevGate.mapWires, RevGate.readBit_evalStep_ccnot (hbound t ht)]
      have hne : q ≠ f t := (hq t ht).symm
      simp [hne]
  | swap u v =>
    rcases hg with ⟨hu, hv, huv⟩
    constructor
    · intro i
      rw [RevGate.mapWires, RevGate.readBit_evalStep_swap (hbound u hu) (hbound v hv),
        RevGate.readBit_evalStep_swap hu hv, readBit_of_lt _ i.isLt,
        readBit_of_lt _ hu, readBit_of_lt _ hv]
      by_cases hiu : i.val = u
      · simp [hiu]
      · have hfiu : f i.val ≠ f u := fun h => hiu (hinj i.val i.isLt u hu h)
        by_cases hiv : i.val = v
        · have hfvu : f v ≠ f u := fun h => huv (hinj v hv u hu h).symm
          simp [hiv, huv.symm, hfvu]
        · have hfiv : f i.val ≠ f v := fun h => hiv (hinj i.val i.isLt v hv h)
          simp [hiu, hfiu, hiv, hfiv]
    · intro q hq
      rw [RevGate.mapWires, RevGate.readBit_evalStep_swap (hbound u hu) (hbound v hv)]
      have hqu : q ≠ f u := (hq u hu).symm
      have hqv : q ≠ f v := (hq v hv).symm
      simp [hqu, hqv]

/-- **Wire-embedding frame theorem**: executing `mapWiresList f gs` on an `m`-qubit bitstring `x`
computes `evalBits gs` on the embedded `k`-qubit slice `j ↦ x (f j)` and leaves every wire outside
the image of `f` on `< k` unchanged. -/
theorem evalBits_mapWiresList {k m : ℕ} {f : ℕ → ℕ}
    (hbound : ∀ i < k, f i < m)
    (hinj : ∀ i < k, ∀ j < k, f i = f j → i = j)
    {gs : List RevGate} (hgs : WellFormedList k gs) (x : Fin m → Bool) :
    (∀ i : Fin k,
      readBit (evalBits (mapWiresList f gs) x) (f i.val) =
        readBit (evalBits gs fun j : Fin k => readBit x (f j.val)) i.val) ∧
    (∀ q : ℕ, (∀ i < k, f i ≠ q) →
      readBit (evalBits (mapWiresList f gs) x) q = readBit x q) := by
  induction gs generalizing x with
  | nil =>
    constructor
    · intro i; simp [readBit_of_lt _ i.isLt]
    · intro q _; rfl
  | cons g gs ih =>
    have hg : g.WellFormed k := hgs g List.mem_cons_self
    have hrest : WellFormedList k gs := fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')
    have hstep := evalStep_mapWires_read hbound hinj hg x
    have hsub : (fun j : Fin k => readBit ((g.mapWires f).evalStep x) (f j.val)) =
        g.evalStep (fun j : Fin k => readBit x (f j.val)) := by
      funext j
      rw [hstep.1 j, readBit_of_lt _ j.isLt]
    have hih := ih hrest ((g.mapWires f).evalStep x)
    constructor
    · intro i
      simp only [mapWiresList_cons, evalBits_cons]
      rw [hih.1 i, hsub]
    · intro q hq
      simp only [mapWiresList_cons, evalBits_cons]
      rw [hih.2 q hq, hstep.2 q hq]

/-! ### Exact Resource Accounting & Parallel Circuit Depth -/

/-- Exact gate resource counts for a reversible quantum circuit (`main.tex:336, 377`). -/
@[ext] structure ResourceCounts where
  /-- Number of `NOT` (Pauli-`X`) gates. -/
  notCount : ℕ
  /-- Number of `CNOT` gates. -/
  cnotCount : ℕ
  /-- Number of `CCNOT` (Toffoli) gates. -/
  ccnotCount : ℕ
  /-- Number of `SWAP` gates. -/
  swapCount : ℕ
  deriving Repr

namespace ResourceCounts

/-- Computable decidable equality for `ResourceCounts`. -/
instance instDecidableEq : DecidableEq ResourceCounts := fun a b =>
  if h : a.notCount = b.notCount ∧ a.cnotCount = b.cnotCount ∧
      a.ccnotCount = b.ccnotCount ∧ a.swapCount = b.swapCount then
    isTrue (by cases a; cases b; simp_all)
  else
    isFalse (fun hab => h (by subst hab; exact ⟨rfl, rfl, rfl, rfl⟩))

/-- Zero resource counts. -/
@[expose] def zero : ResourceCounts := ⟨0, 0, 0, 0⟩

/-- Componentwise addition of resource counts. -/
@[expose] def add (a b : ResourceCounts) : ResourceCounts :=
  ⟨a.notCount + b.notCount, a.cnotCount + b.cnotCount,
   a.ccnotCount + b.ccnotCount, a.swapCount + b.swapCount⟩

/-- Scalar multiplication of resource counts by a natural number. -/
@[expose] def smul (k : ℕ) (a : ResourceCounts) : ResourceCounts :=
  ⟨k * a.notCount, k * a.cnotCount, k * a.ccnotCount, k * a.swapCount⟩

instance instZero : Zero ResourceCounts := ⟨zero⟩
instance instAdd : Add ResourceCounts := ⟨add⟩

/-- Total gate count `NOT + CNOT + CCNOT + SWAP` (`TOTAL` column of Table 3, `main.tex:336`). -/
@[expose] def totalGates (r : ResourceCounts) : ℕ :=
  r.notCount + r.cnotCount + r.ccnotCount + r.swapCount

/-- Baseline quantum cost `NOT + CNOT + 6 · CCNOT` using the Shende–Markov ancilla-free Toffoli
CNOT cost of 6 (`COST` column of Table 3, `main.tex:377`). -/
@[expose] def baselineCost (r : ResourceCounts) : ℕ :=
  r.notCount + r.cnotCount + 6 * r.ccnotCount

/-- SWAP-inclusive quantum cost `NOT + CNOT + 6 · CCNOT + 3 · SWAP` decomposing each `SWAP` into
three `CNOT`s (`COST♠` column of Table 3, `main.tex:370, 377`). -/
@[expose] def swapInclusiveCost (r : ResourceCounts) : ℕ :=
  r.baselineCost + 3 * r.swapCount

/-- Exact `ResourceCounts` of a single reversible gate. -/
@[expose] def ofGate : RevGate → ResourceCounts
  | .not _ => ⟨1, 0, 0, 0⟩
  | .cnot _ _ => ⟨0, 1, 0, 0⟩
  | .ccnot _ _ _ => ⟨0, 0, 1, 0⟩
  | .swap _ _ => ⟨0, 0, 0, 1⟩

/-- Gate counts of a single `NOT` gate. -/
theorem ofGate_not (t : ℕ) : ofGate (.not t) = ⟨1, 0, 0, 0⟩ := rfl

/-- Gate counts of a single `CNOT` gate. -/
theorem ofGate_cnot (c t : ℕ) : ofGate (.cnot c t) = ⟨0, 1, 0, 0⟩ := rfl

/-- Gate counts of a single `CCNOT` gate. -/
theorem ofGate_ccnot (c1 c2 t : ℕ) : ofGate (.ccnot c1 c2 t) = ⟨0, 0, 1, 0⟩ := rfl

/-- Gate counts of a single `SWAP` gate. -/
theorem ofGate_swap (u v : ℕ) : ofGate (.swap u v) = ⟨0, 0, 0, 1⟩ := rfl

/-- Total gates for a `ResourceCounts` record. -/
theorem totalGates_mk (a b c d : ℕ) : (⟨a, b, c, d⟩ : ResourceCounts).totalGates = a + b + c + d :=
  rfl

/-- Baseline cost for a `ResourceCounts` record. -/
theorem baselineCost_mk (a b c d : ℕ) :
    (⟨a, b, c, d⟩ : ResourceCounts).baselineCost = a + b + 6 * c := rfl

/-- SWAP-inclusive cost for a `ResourceCounts` record. -/
theorem swapInclusiveCost_mk (a b c d : ℕ) :
    (⟨a, b, c, d⟩ : ResourceCounts).swapInclusiveCost = a + b + 6 * c + 3 * d := rfl

@[simp] theorem notCount_zero : (0 : ResourceCounts).notCount = 0 := rfl
@[simp] theorem cnotCount_zero : (0 : ResourceCounts).cnotCount = 0 := rfl
@[simp] theorem ccnotCount_zero : (0 : ResourceCounts).ccnotCount = 0 := rfl
@[simp] theorem swapCount_zero : (0 : ResourceCounts).swapCount = 0 := rfl

@[simp] theorem notCount_add (a b : ResourceCounts) :
    (a + b).notCount = a.notCount + b.notCount := rfl

@[simp] theorem cnotCount_add (a b : ResourceCounts) :
    (a + b).cnotCount = a.cnotCount + b.cnotCount := rfl

@[simp] theorem ccnotCount_add (a b : ResourceCounts) :
    (a + b).ccnotCount = a.ccnotCount + b.ccnotCount := rfl

@[simp] theorem swapCount_add (a b : ResourceCounts) :
    (a + b).swapCount = a.swapCount + b.swapCount := rfl

@[simp] theorem add_zero (r : ResourceCounts) : r + 0 = r := by
  ext <;> simp

@[simp] theorem zero_add (r : ResourceCounts) : 0 + r = r := by
  ext <;> simp

theorem add_assoc (a b c : ResourceCounts) : a + b + c = a + (b + c) := by
  ext <;> simp [Nat.add_assoc]

theorem add_comm (a b : ResourceCounts) : a + b = b + a := by
  ext <;> simp [Nat.add_comm]

theorem totalGates_add (a b : ResourceCounts) :
    (a + b).totalGates = a.totalGates + b.totalGates := by
  simp only [totalGates, notCount_add, cnotCount_add, ccnotCount_add, swapCount_add]
  omega

theorem baselineCost_add (a b : ResourceCounts) :
    (a + b).baselineCost = a.baselineCost + b.baselineCost := by
  simp only [baselineCost, notCount_add, cnotCount_add, ccnotCount_add]
  omega

theorem swapInclusiveCost_add (a b : ResourceCounts) :
    (a + b).swapInclusiveCost = a.swapInclusiveCost + b.swapInclusiveCost := by
  simp only [swapInclusiveCost, baselineCost_add, swapCount_add]
  omega

end ResourceCounts

/-- Compute exact `ResourceCounts` directly from a concrete `List RevGate` circuit. -/
@[expose] def countsOf : List RevGate → ResourceCounts
  | [] => 0
  | g :: gs => ResourceCounts.ofGate g + countsOf gs

@[simp] theorem countsOf_nil : countsOf [] = 0 := rfl

@[simp] theorem countsOf_cons (g : RevGate) (gs : List RevGate) :
    countsOf (g :: gs) = ResourceCounts.ofGate g + countsOf gs := rfl

/-- Resource counts are additive under circuit concatenation. -/
theorem countsOf_append (gs hs : List RevGate) :
    countsOf (gs ++ hs) = countsOf gs + countsOf hs := by
  induction gs with
  | nil => simp
  | cons g gs ih => simp [ih, ResourceCounts.add_assoc]

/-- Reversing a circuit preserves all gate counts. -/
theorem countsOf_reverse (gs : List RevGate) : countsOf gs.reverse = countsOf gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.reverse_cons, countsOf_append, ih, countsOf_cons, countsOf_nil,
      ResourceCounts.add_zero, ResourceCounts.add_comm, countsOf_cons]

/-- Wire relabeling preserves all gate counts. -/
theorem countsOf_mapWiresList (f : ℕ → ℕ) (gs : List RevGate) :
    countsOf (mapWiresList f gs) = countsOf gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have hgate : ResourceCounts.ofGate (g.mapWires f) = ResourceCounts.ofGate g := by
      cases g <;> rfl
    simp only [mapWiresList_cons, countsOf_cons, hgate, ih]

/-- Resource counts over `List.flatMap`. -/
theorem countsOf_flatMap {α : Type*} (l : List α) (f : α → List RevGate) :
    countsOf (l.flatMap f) = (l.map fun a => countsOf (f a)).foldr (· + ·) 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons, countsOf_append, List.map_cons, List.foldr_cons, ih]

/-- Exact greedy wire-availability parallel circuit depth of a `List RevGate` on `m` qubits,
with `NOT`/`CNOT` taking depth `1`, `CCNOT` taking `ccnotWeight`, and `SWAP` taking `swapWeight`
(`main.tex:379`). -/
@[expose] def circuitDepth (ccnotWeight swapWeight m : ℕ) (gs : List RevGate) : ℕ :=
  let step (wd : Fin m → ℕ) (g : RevGate) : Fin m → ℕ :=
    let ws := g.wires
    let dur := match g with
      | .not _ => 1
      | .cnot _ _ => 1
      | .ccnot _ _ _ => ccnotWeight
      | .swap _ _ => swapWeight
    let prevMax := ws.foldl (fun acc w => if hw : w < m then max acc (wd ⟨w, hw⟩) else acc) 0
    fun q => if q.val ∈ ws then prevMax + dur else wd q
  let finalWd := gs.foldl step (fun _ => 0)
  (List.finRange m).foldl (fun acc q => max acc (finalWd q)) 0

/-! ### Parallel Cycle-Halving SWAP Network (`cycleSwapCircuit`) -/

/-- Helper splitting a cycle list into adjacent swap pairs and the halved continuation cycle. -/
@[expose] def pairSwapsAux : List ℕ → List (ℕ × ℕ) × List ℕ
  | [] => ([], [])
  | [a] => ([], [a])
  | a :: b :: rest =>
    let (sws, nxt) := pairSwapsAux rest
    ((a, b) :: sws, a :: nxt)

private theorem length_pairSwapsAux_snd_lt (l : List ℕ) (h : 1 < l.length) :
    (pairSwapsAux l).2.length < l.length := by
  match l with
  | [] => simp at h
  | [_] => simp at h
  | a :: b :: rest =>
    simp only [pairSwapsAux, List.length_cons]
    have hle : ∀ xs : List ℕ, (pairSwapsAux xs).2.length ≤ xs.length := by
      intro xs
      induction xs using pairSwapsAux.induct with
      | case1 => simp [pairSwapsAux]
      | case2 x => simp [pairSwapsAux]
      | case3 x y r ih => simp [pairSwapsAux]; omega
    have := hle rest
    omega

/-- Decompose a single cycle `cyc` into parallel layers of disjoint SWAP pairs via recursive
cycle-halving: a cycle of length `2^k` yields `k` parallel layers totaling `2^k - 1` SWAPs. -/
@[expose] def cycleSwapLayers (cyc : List ℕ) : List (List (ℕ × ℕ)) :=
  if _h : 1 < cyc.length then
    let p := pairSwapsAux cyc
    p.1 :: cycleSwapLayers p.2
  else
    []
termination_by cyc.length
decreasing_by exact length_pairSwapsAux_snd_lt cyc _h

/-- Flat `List RevGate` realization of `cycleSwapLayers cyc`. -/
@[expose] def cycleSwapCircuit (cyc : List ℕ) : List RevGate :=
  (cycleSwapLayers cyc).flatMap fun lyr => lyr.map fun p => RevGate.swap p.1 p.2

private theorem pairSwapsAux_len_sum (l : List ℕ) :
    (pairSwapsAux l).1.length + (pairSwapsAux l).2.length = l.length := by
  induction l using pairSwapsAux.induct with
  | case1 => rfl
  | case2 _ => rfl
  | case3 _ _ _ ih => simp only [pairSwapsAux, List.length_cons]; omega

private theorem pairSwapsAux_snd_pos (l : List ℕ) (h : 0 < l.length) :
    0 < (pairSwapsAux l).2.length := by
  match l with
  | [] => simp at h
  | [_] => simp [pairSwapsAux]
  | _ :: _ :: _ => simp [pairSwapsAux]

private theorem sum_length_cycleSwapLayers (cyc : List ℕ) (h : 0 < cyc.length) :
    ((cycleSwapLayers cyc).map List.length).sum = cyc.length - 1 := by
  induction hlen : cyc.length using Nat.strong_induction_on generalizing cyc with
  | ind n ih =>
    unfold cycleSwapLayers
    split_ifs with hgt
    · simp only [List.map_cons, List.sum_cons]
      have hlt : (pairSwapsAux cyc).2.length < n := hlen ▸ length_pairSwapsAux_snd_lt cyc hgt
      have hpos : 0 < (pairSwapsAux cyc).2.length := pairSwapsAux_snd_pos cyc h
      have hrec := ih _ hlt (pairSwapsAux cyc).2 hpos rfl
      have hsum := pairSwapsAux_len_sum cyc
      omega
    · simp only [List.map_nil, List.sum_nil]
      omega

private theorem countsOf_swap_map (lyr : List (ℕ × ℕ)) :
    countsOf (lyr.map fun p => RevGate.swap p.1 p.2) = ⟨0, 0, 0, lyr.length⟩ := by
  induction lyr with
  | nil => rfl
  | cons p t ih =>
    simp only [List.map_cons, countsOf_cons, ih, ResourceCounts.ofGate, List.length_cons]
    ext <;> simp [Nat.add_comm]

/-- `cycleSwapCircuit cyc` uses `0` NOT, `0` CNOT, `0` CCNOT, and exactly `cyc.length - 1` SWAP
gates for every nonempty cycle `cyc`. -/
theorem countsOf_cycleSwapCircuit (cyc : List ℕ) (h : 0 < cyc.length) :
    countsOf (cycleSwapCircuit cyc) = ⟨0, 0, 0, cyc.length - 1⟩ := by
  rw [cycleSwapCircuit, countsOf_flatMap]
  have hfold : ∀ (ls : List (List (ℕ × ℕ))),
      (ls.map fun lyr => countsOf (lyr.map fun p => RevGate.swap p.1 p.2)).foldr (· + ·) 0 =
        ⟨0, 0, 0, (ls.map List.length).sum⟩ := by
    intro ls
    induction ls with
    | nil => rfl
    | cons l t ih =>
      simp only [List.map_cons, List.foldr_cons, List.sum_cons]
      rw [countsOf_swap_map, ih]
      ext <;> simp
  rw [hfold, sum_length_cycleSwapLayers cyc h]

/-- Helper: cyclic-shift action of a `cycleSwapCircuit` on a wire list, proved by direct evaluation
for concrete cycles (`16`-bit shifts, `32`-bit `P`-layer 5-cycles, and `128`-bit key rotation). -/
@[expose] def evalSwapsOnPerm (sws : List RevGate) (q : ℕ) : ℕ :=
  sws.foldr (fun g idx => match g with
    | .swap u v => if idx = u then v else if idx = v then u else idx
    | _ => idx) q

/-- Computable predicate checking that a gate is a `SWAP` on wires below `m`. -/
@[expose] def RevGate.isSwapIn (m : ℕ) : RevGate → Bool
  | .swap u v => decide (u < m ∧ v < m)
  | _ => false

/-- Every circuit consisting solely of `SWAP` gates permutes bits by pulling back along
`evalSwapsOnPerm`. -/
theorem readBit_evalBits_of_swaps {m : ℕ} {gs : List RevGate}
    (hsw : ∀ g ∈ gs, g.isSwapIn m = true)
    (x : Fin m → Bool) (q : ℕ) :
    readBit (evalBits gs x) q = readBit x (evalSwapsOnPerm gs q) := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    have hg := hsw g List.mem_cons_self
    cases g with
    | not _ => simp [RevGate.isSwapIn] at hg
    | cnot _ _ => simp [RevGate.isSwapIn] at hg
    | ccnot _ _ _ => simp [RevGate.isSwapIn] at hg
    | swap u v =>
      simp only [RevGate.isSwapIn, decide_eq_true_eq] at hg
      rcases hg with ⟨hu, hv⟩
      have hrest : ∀ g' ∈ gs, g'.isSwapIn m = true :=
        fun g' hg' => hsw g' (List.mem_cons_of_mem _ hg')
      simp only [evalBits_cons]
      rw [ih hrest, RevGate.readBit_evalStep_swap hu hv]
      change (if evalSwapsOnPerm gs q = u then readBit x v
        else if evalSwapsOnPerm gs q = v then readBit x u else readBit x (evalSwapsOnPerm gs q)) =
        readBit x (if evalSwapsOnPerm gs q = u then v
          else if evalSwapsOnPerm gs q = v then u else evalSwapsOnPerm gs q)
      split_ifs <;> rfl

private theorem pairSwapsAux_snd_len : ∀ l : List ℕ,
    (pairSwapsAux l).2.length = (l.length + 1) / 2
  | [] => rfl
  | [_] => by simp [pairSwapsAux]
  | _ :: _ :: rest => by
    have ih := pairSwapsAux_snd_len rest
    simp only [pairSwapsAux, List.length_cons, ih]
    omega

/-- For any cycle of length `2 ^ k`, `cycleSwapLayers` produces exactly `k` parallel layers. -/
theorem length_cycleSwapLayers_pow2 (cyc : List ℕ) (k : ℕ) (h : cyc.length = 2 ^ k) :
    (cycleSwapLayers cyc).length = k := by
  induction k generalizing cyc with
  | zero =>
    unfold cycleSwapLayers
    have hle : ¬ (1 < cyc.length) := by rw [h]; decide
    simp [hle]
  | succ k ih =>
    unfold cycleSwapLayers
    have hgt : 1 < cyc.length := by
      have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [h, Nat.pow_succ]; omega
    simp only [hgt, ↓reduceDIte, List.length_cons]
    have hlen2 : (pairSwapsAux cyc).2.length = 2 ^ k := by
      rw [pairSwapsAux_snd_len, h, Nat.pow_succ]; omega
    rw [ih _ hlen2]

private theorem pairSwapsAux_fst_mem : ∀ (l : List ℕ) {p : ℕ × ℕ},
    p ∈ (pairSwapsAux l).1 → p.1 ∈ l ∧ p.2 ∈ l
  | [], _, hp => by simp [pairSwapsAux] at hp
  | [_], _, hp => by simp [pairSwapsAux] at hp
  | a :: b :: rest, _, hp => by
    simp only [pairSwapsAux, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact ⟨List.mem_cons_self, List.mem_cons_of_mem a List.mem_cons_self⟩
    · have ⟨h1, h2⟩ := pairSwapsAux_fst_mem rest hp'
      exact ⟨List.mem_cons_of_mem a (List.mem_cons_of_mem b h1),
        List.mem_cons_of_mem a (List.mem_cons_of_mem b h2)⟩

private theorem pairSwapsAux_fst_ne : ∀ {l : List ℕ}, l.Nodup → ∀ {p : ℕ × ℕ},
    p ∈ (pairSwapsAux l).1 → p.1 ≠ p.2
  | [], _, _, hp => by simp [pairSwapsAux] at hp
  | [_], _, _, hp => by simp [pairSwapsAux] at hp
  | a :: b :: rest, hnd, _, hp => by
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    simp only [pairSwapsAux, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact hnd.1.1
    · exact pairSwapsAux_fst_ne hnd.2.2 hp'

private theorem pairSwapsAux_snd_subset : ∀ (l : List ℕ) {x : ℕ},
    x ∈ (pairSwapsAux l).2 → x ∈ l
  | [], _, hx => by simp [pairSwapsAux] at hx
  | [a], _, hx => by
    simp only [pairSwapsAux, List.mem_singleton] at hx
    subst hx; exact List.mem_cons_self
  | a :: b :: rest, _, hx => by
    simp only [pairSwapsAux, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem a (List.mem_cons_of_mem b (pairSwapsAux_snd_subset rest hx'))

private theorem pairSwapsAux_snd_nodup : ∀ {l : List ℕ}, l.Nodup → (pairSwapsAux l).2.Nodup
  | [], _ => by simp [pairSwapsAux]
  | [_], _ => by simp [pairSwapsAux]
  | a :: b :: rest, hnd => by
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    simp only [pairSwapsAux, List.nodup_cons]
    exact ⟨fun ha => hnd.1.2 (pairSwapsAux_snd_subset rest ha), pairSwapsAux_snd_nodup hnd.2.2⟩

private theorem pairSwapsAux_snd_getElem : ∀ (l : List ℕ) (j : ℕ)
    (hj : j < (pairSwapsAux l).2.length),
    (pairSwapsAux l).2[j] = l[2 * j]'(by rw [pairSwapsAux_snd_len] at hj; omega)
  | [], _, hj => by simp [pairSwapsAux] at hj
  | [_], j, hj => by
    simp only [pairSwapsAux, List.length_singleton] at hj
    have hj0 : j = 0 := by omega
    subst hj0; rfl
  | _ :: _ :: _, 0, _ => rfl
  | _ :: _ :: rest, j + 1, hj => by
    simp only [pairSwapsAux, List.length_cons] at hj
    have hrec := pairSwapsAux_snd_getElem rest j (by omega)
    simpa [pairSwapsAux, Nat.mul_succ, Nat.add_assoc] using hrec

/-- Every gate in `cycleSwapCircuit cyc` is a well-formed `SWAP` on wires `< m` whenever `cyc` is
duplicate-free with entries `< m`. -/
theorem wellFormedList_cycleSwapCircuit {m : ℕ} {cyc : List ℕ}
    (hnd : cyc.Nodup) (hlt : ∀ x ∈ cyc, x < m) :
    WellFormedList m (cycleSwapCircuit cyc) ∧
    (∀ g ∈ cycleSwapCircuit cyc, g.isSwapIn m = true) := by
  suffices h : ∀ n (l : List ℕ), l.length = n → l.Nodup → (∀ x ∈ l, x < m) →
      WellFormedList m (cycleSwapCircuit l) ∧
      (∀ g ∈ cycleSwapCircuit l, g.isSwapIn m = true) by
    exact h cyc.length cyc rfl hnd hlt
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro l hlen hnd hlt
    rw [cycleSwapCircuit]
    unfold cycleSwapLayers
    split_ifs with hgt
    · simp only [List.flatMap_cons]
      have hlt_len : (pairSwapsAux l).2.length < n :=
        hlen ▸ length_pairSwapsAux_snd_lt l hgt
      have hnd2 := pairSwapsAux_snd_nodup hnd
      have hlt2 : ∀ x ∈ (pairSwapsAux l).2, x < m :=
        fun x hx => hlt x (pairSwapsAux_snd_subset l hx)
      have hrec := ih _ hlt_len (pairSwapsAux l).2 rfl hnd2 hlt2
      have hlayer_wf : WellFormedList m
          ((pairSwapsAux l).1.map fun p => RevGate.swap p.1 p.2) := by
        intro g hg
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
        have ⟨h1, h2⟩ := pairSwapsAux_fst_mem l hp
        exact ⟨hlt p.1 h1, hlt p.2 h2, pairSwapsAux_fst_ne hnd hp⟩
      have hlayer_sw : ∀ g ∈ (pairSwapsAux l).1.map fun p => RevGate.swap p.1 p.2,
          g.isSwapIn m = true := by
        intro g hg
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
        have ⟨h1, h2⟩ := pairSwapsAux_fst_mem l hp
        simp [RevGate.isSwapIn, hlt p.1 h1, hlt p.2 h2]
      refine ⟨wellFormedList_append.mpr ⟨hlayer_wf, hrec.1⟩, ?_⟩
      intro g hg
      rcases List.mem_append.mp hg with hg1 | hg2
      · exact hlayer_sw g hg1
      · exact hrec.2 g hg2
    · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩

/-- Empty SWAP list acts as the identity on wire indices. -/
theorem evalSwapsOnPerm_nil (q : ℕ) : evalSwapsOnPerm [] q = q := rfl

/-- Action of a single `SWAP` gate on a wire index. -/
theorem evalSwapsOnPerm_singleton_swap (u v q : ℕ) :
    evalSwapsOnPerm [.swap u v] q = if q = u then v else if q = v then u else q := rfl

/-- Composition law of `evalSwapsOnPerm` under circuit concatenation. -/
theorem evalSwapsOnPerm_append (gs hs : List RevGate) (q : ℕ) :
    evalSwapsOnPerm (gs ++ hs) q = evalSwapsOnPerm gs (evalSwapsOnPerm hs q) := by
  simp [evalSwapsOnPerm, List.foldr_append]

private theorem evalSwapsOnPerm_pairSwapsAux_fst : ∀ {l : List ℕ}, l.Nodup →
    let gs := (pairSwapsAux l).1.map fun p => RevGate.swap p.1 p.2
    (∀ j (hj : 2 * j + 1 < l.length),
      evalSwapsOnPerm gs l[2 * j] = l[2 * j + 1] ∧
      evalSwapsOnPerm gs l[2 * j + 1] = l[2 * j]) ∧
    (∀ k (hk : l.length = 2 * k + 1),
      evalSwapsOnPerm gs l[2 * k] = l[2 * k]) ∧
    (∀ q, q ∉ l → evalSwapsOnPerm gs q = q)
  | [], _ =>
    ⟨fun j hj => by simp at hj, fun k hk => by simp at hk, fun q _ => rfl⟩
  | [_], _ =>
    ⟨fun j hj => by simp at hj, fun k hk => by simp [pairSwapsAux, evalSwapsOnPerm], fun q _ => rfl⟩
  | a :: b :: rest, hnd => by
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    obtain ⟨⟨hab, ha_rest⟩, hb_rest, hnd_rest⟩ := hnd
    obtain ⟨ih_pair, ih_odd, ih_notin⟩ := evalSwapsOnPerm_pairSwapsAux_fst hnd_rest
    have hstep : ∀ q,
        evalSwapsOnPerm ((pairSwapsAux (a :: b :: rest)).1.map fun p => RevGate.swap p.1 p.2) q =
          let r := evalSwapsOnPerm ((pairSwapsAux rest).1.map fun p => RevGate.swap p.1 p.2) q
          if r = a then b else if r = b then a else r := fun _ => rfl
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      cases j with
      | zero =>
        simp only [Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero, List.getElem_cons_succ]
        rw [hstep a, hstep b]
        dsimp only
        rw [ih_notin a ha_rest, ih_notin b hb_rest]
        simp [Ne.symm hab]
      | succ j =>
        have h1 : (a :: b :: rest)[2 * (j + 1)]'(by omega) =
            rest[2 * j]'(by simp at hj; omega) := rfl
        have h2 : (a :: b :: rest)[2 * (j + 1) + 1]'hj =
            rest[2 * j + 1]'(by simp at hj; omega) := rfl
        rw [h1, h2, hstep, hstep]
        dsimp only
        have ⟨hp1, hp2⟩ := ih_pair j (by simp at hj; omega)
        rw [hp1, hp2]
        have hne1a : rest[2 * j + 1]'(by simp at hj; omega) ≠ a :=
          fun h => ha_rest (h ▸ List.getElem_mem _)
        have hne1b : rest[2 * j + 1]'(by simp at hj; omega) ≠ b :=
          fun h => hb_rest (h ▸ List.getElem_mem _)
        have hne2a : rest[2 * j]'(by simp at hj; omega) ≠ a :=
          fun h => ha_rest (h ▸ List.getElem_mem _)
        have hne2b : rest[2 * j]'(by simp at hj; omega) ≠ b :=
          fun h => hb_rest (h ▸ List.getElem_mem _)
        simp [hne1a, hne1b, hne2a, hne2b]
    · intro k hk
      cases k with
      | zero => simp at hk
      | succ k =>
        have hlen : rest.length = 2 * k + 1 := by simp at hk; omega
        have hget : (a :: b :: rest)[2 * (k + 1)]'(by omega) = rest[2 * k]'(by omega) := rfl
        rw [hget, hstep]
        dsimp only
        rw [ih_odd k hlen]
        have hnea : rest[2 * k]'(by omega) ≠ a := fun h => ha_rest (h ▸ List.getElem_mem _)
        have hneb : rest[2 * k]'(by omega) ≠ b := fun h => hb_rest (h ▸ List.getElem_mem _)
        simp [hnea, hneb]
    · intro q hq
      simp only [List.mem_cons, not_or] at hq
      rw [hstep]
      dsimp only
      rw [ih_notin q hq.2.2]
      simp [hq.1, hq.2.1]

/-- **General cyclic-shift correctness of `cycleSwapCircuit`**: for every duplicate-free cycle
`cyc`, `evalSwapsOnPerm (cycleSwapCircuit cyc)` shifts each cycle entry `cyc[i]` back by one step
(to `cyc[(i + cyc.length - 1) % cyc.length]`) and fixes every wire outside `cyc`. -/
theorem evalSwapsOnPerm_cycleSwapCircuit {cyc : List ℕ} (hnd : cyc.Nodup) :
    (∀ i (hi : i < cyc.length),
      evalSwapsOnPerm (cycleSwapCircuit cyc) cyc[i] =
        cyc[(i + cyc.length - 1) % cyc.length]'(Nat.mod_lt _ (by omega))) ∧
    (∀ q, q ∉ cyc → evalSwapsOnPerm (cycleSwapCircuit cyc) q = q) := by
  suffices h : ∀ n (l : List ℕ), l.length = n → l.Nodup →
      (∀ i (hi : i < l.length),
        evalSwapsOnPerm (cycleSwapCircuit l) l[i] =
          l[(i + l.length - 1) % l.length]'(Nat.mod_lt _ (by omega))) ∧
      (∀ q, q ∉ l → evalSwapsOnPerm (cycleSwapCircuit l) q = q) by
    exact h cyc.length cyc rfl hnd
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro l hlen hnd
    rw [cycleSwapCircuit]
    unfold cycleSwapLayers
    split_ifs with hgt
    · simp only [List.flatMap_cons, evalSwapsOnPerm_append]
      set nxt := (pairSwapsAux l).2
      have hfold_nxt :
          (cycleSwapLayers nxt).flatMap (fun lyr => lyr.map fun p => RevGate.swap p.1 p.2) =
            cycleSwapCircuit nxt := rfl
      rw [hfold_nxt]
      have hlt_len : nxt.length < n := hlen ▸ length_pairSwapsAux_snd_lt l hgt
      have hnd2 : nxt.Nodup := pairSwapsAux_snd_nodup hnd
      have ⟨ih_in, ih_out⟩ := ih _ hlt_len nxt rfl hnd2
      have ⟨hl_pair, hl_odd, hl_out⟩ := evalSwapsOnPerm_pairSwapsAux_fst hnd
      have hnxt_len : nxt.length = (l.length + 1) / 2 := pairSwapsAux_snd_len l
      have hnxt_eq : (pairSwapsAux l).2.length = nxt.length := rfl
      have hnxt_pos : 0 < nxt.length := by omega
      constructor
      · intro i hi
        by_cases hi0 : i = 0
        · subst hi0
          have h0 : l[0] = nxt[0]'hnxt_pos := (pairSwapsAux_snd_getElem l 0 hnxt_pos).symm
          rw [h0, ih_in 0 hnxt_pos]
          have hmod0 : (0 + nxt.length - 1) % nxt.length = nxt.length - 1 := by
            rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
          have hlast : nxt[(0 + nxt.length - 1) % nxt.length]'(Nat.mod_lt _ (by omega)) =
              l[2 * (nxt.length - 1)]'(by omega) := by
            simp only [hmod0]
            exact pairSwapsAux_snd_getElem l (nxt.length - 1) (by omega)
          rw [hlast]
          have hmod_cyc : (0 + l.length - 1) % l.length = l.length - 1 := by
            rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
          by_cases heven : l.length % 2 = 0
          · have hstep := (hl_pair (nxt.length - 1) (by omega)).1
            rw [hstep]
            congr 1; omega
          · have hstep := hl_odd (nxt.length - 1) (by omega)
            rw [hstep]
            congr 1; omega
        · by_cases heven : i % 2 = 0
          · have hj : i / 2 < nxt.length := by omega
            have hi_eq : l[i] = nxt[i / 2]'hj := by
              rw [pairSwapsAux_snd_getElem l (i / 2) hj]
              congr 1; omega
            rw [hi_eq, ih_in (i / 2) hj]
            have hprev_idx : (i / 2 + nxt.length - 1) % nxt.length = i / 2 - 1 := by
              have h1 : i / 2 + nxt.length - 1 = (i / 2 - 1) + nxt.length := by omega
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hprev : nxt[(i / 2 + nxt.length - 1) % nxt.length]'(Nat.mod_lt _ (by omega)) =
                l[2 * (i / 2 - 1)]'(by omega) := by
              simp only [hprev_idx]
              exact pairSwapsAux_snd_getElem l (i / 2 - 1) (by omega)
            rw [hprev, (hl_pair (i / 2 - 1) (by omega)).1]
            congr 1
            have : (i + l.length - 1) % l.length = i - 1 := by
              have h1 : i + l.length - 1 = (i - 1) + l.length := by omega
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            omega
          · have hnotin : l[i] ∉ nxt := by
              intro hmem
              obtain ⟨j, hj, heq⟩ := List.getElem_of_mem hmem
              rw [pairSwapsAux_snd_getElem l j hj] at heq
              have hidx : 2 * j = i := (List.Nodup.getElem_inj_iff hnd).mp heq
              omega
            rw [ih_out _ hnotin]
            have hi_eq : l[i] = l[2 * (i / 2) + 1]'(by omega) := by congr 1; omega
            rw [hi_eq, (hl_pair (i / 2) (by omega)).2]
            congr 1
            have : (i + l.length - 1) % l.length = i - 1 := by
              have h1 : i + l.length - 1 = (i - 1) + l.length := by omega
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            omega
      · intro q hq
        have hq2 : q ∉ nxt := fun h => hq (pairSwapsAux_snd_subset l h)
        rw [ih_out q hq2, hl_out q hq]
    · simp only [List.flatMap_nil]
      constructor
      · intro i hi
        have hi0 : i = 0 := by omega
        have hl1 : l.length = 1 := by omega
        subst hi0
        simp only [evalSwapsOnPerm, List.foldr_nil]
        congr 1; rw [hl1]
      · intro q _; rfl

end Papers.arxiv_2605_27443
