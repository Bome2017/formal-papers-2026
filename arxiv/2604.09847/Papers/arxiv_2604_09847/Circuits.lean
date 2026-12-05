module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fred Sun, Anton Borissov, "A
   Logarithmic-Depth Quantum Multiplier", arXiv:2604.09847, https://arxiv.org/abs/2604.09847.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.Code
public import CslibFrontier.Computability.Circuit.Quantum.Classical
public import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Layered Reversible Quantum Circuits and Binary Register Encodings

This module builds a layered representation of reversible (`CNOT` and `Toffoli`) quantum circuits
directly on top of `Cslib.Quantum.Circuit` and `Cslib.Quantum.GateCode`, together with unsigned
binary register encodings matching Section 2.1 (`Eq. (eq:MbitQubit)`) of Sun and Borissov
(`arXiv:2604.09847`).

## Main definitions

* `Papers.arxiv_2604_09847.RevGate`: a `CNOT` or `Toffoli` gate acting on wire indices.
* `Papers.arxiv_2604_09847.RevLayer`: a parallel layer of reversible gates.
* `Papers.arxiv_2604_09847.LayeredCircuit`: a sequence of parallel layers with explicit depth,
  Toffoli depth, gate count, and Toffoli count metrics, compiling directly to
  `Cslib.Quantum.Circuit`.
* `Papers.arxiv_2604_09847.readReg`: unsigned binary integer stored in a list of wire indices
  (least-significant bit at index `0`).

## Main results

* `Papers.arxiv_2604_09847.LayeredCircuit.Valid.eval_ket`: every valid layered circuit acts on
  computational basis states `ket x` via `LayeredCircuit.exec`.
* `Papers.arxiv_2604_09847.LayeredCircuit.Valid.exec_rev_exec`: reversing a layered circuit
  exact-inverts its basis action and unitary operator.
* `Papers.arxiv_2604_09847.LayeredCircuit.parMany_valid`,
  `Papers.arxiv_2604_09847.LayeredCircuit.exec_parMany_eq_foldl`: parallel composition of
  circuits on pairwise disjoint wire sets executes independently with depth equal to the maximum
  component depth.
-/

public section

namespace Papers.arxiv_2604_09847

open Cslib.Quantum Cslib.Quantum.GateCode

/-! ### Unsigned binary register encodings -/

/-- Read a list of wire indices as an unsigned binary natural number, with wire `reg[k]` carrying
weight `2 ^ k` (least-significant bit first, matching `Eq. (eq:MbitQubit)`). -/
def readReg {W : ℕ} (x : Fin W → Bool) : List ℕ → ℕ
  | [] => 0
  | w :: ws => (if readBit x w then 1 else 0) + 2 * readReg x ws

@[simp] theorem readReg_nil {W : ℕ} (x : Fin W → Bool) : readReg x [] = 0 := by
  rfl

@[simp] theorem readReg_cons {W : ℕ} (x : Fin W → Bool) (w : ℕ) (ws : List ℕ) :
    readReg x (w :: ws) = (if readBit x w then 1 else 0) + 2 * readReg x ws := by
  rfl

/-- Concatenating two registers shifts the upper register by `2 ^ r₁.length`. -/
theorem readReg_append {W : ℕ} (x : Fin W → Bool) (r₁ r₂ : List ℕ) :
    readReg x (r₁ ++ r₂) = readReg x r₁ + 2 ^ r₁.length * readReg x r₂ := by
  induction r₁ with
  | nil => simp
  | cons w ws ih =>
    simp only [List.cons_append, readReg_cons, ih, List.length_cons, pow_succ']
    ring

/-- The unsigned integer stored in a register of `m` wires is strictly less than `2 ^ m`. -/
theorem readReg_lt {W : ℕ} (x : Fin W → Bool) (r : List ℕ) : readReg x r < 2 ^ r.length := by
  induction r with
  | nil => simp
  | cons w ws ih =>
    simp only [readReg_cons, List.length_cons, pow_succ']
    cases readBit x w <;> simp <;> omega

/-- A register reads `0` iff every wire in the register reads `false`. -/
theorem readReg_eq_zero_iff {W : ℕ} (x : Fin W → Bool) (r : List ℕ) :
    readReg x r = 0 ↔ ∀ w ∈ r, readBit x w = false := by
  induction r with
  | nil => simp
  | cons w ws ih =>
    simp only [readReg_cons, List.mem_cons, forall_eq_or_imp]
    cases h : readBit x w
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, mul_eq_zero, OfNat.ofNat_ne_zero,
        false_or, true_and, ih]
    · simp

/-- Bit `k` of `readReg x r` is the `k`-th wire bit when `k < r.length` and `false` otherwise. -/
theorem testBit_readReg {W : ℕ} (x : Fin W → Bool) (r : List ℕ) (k : ℕ) :
    (readReg x r).testBit k = if h : k < r.length then readBit x r[k] else false := by
  induction r generalizing k with
  | nil => simp
  | cons w ws ih =>
    cases k with
    | zero =>
      simp only [readReg_cons, Nat.testBit_zero, Nat.add_mod, Nat.mul_mod_right, add_zero,
        List.length_cons, Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero]
      cases readBit x w <;> decide
    | succ k =>
      have hdiv : ((if readBit x w then 1 else 0) + 2 * readReg x ws) / 2 = readReg x ws := by
        cases readBit x w
        · simp
        · simp; omega
      rw [readReg_cons, Nat.testBit_succ, hdiv, ih k]
      simp only [List.length_cons, Nat.add_lt_add_iff_right, List.getElem_cons_succ]

/-- Two states agreeing on every wire of `r` yield the same `readReg`. -/
theorem readReg_congr {W : ℕ} {x y : Fin W → Bool} {r : List ℕ}
    (h : ∀ w ∈ r, readBit x w = readBit y w) : readReg x r = readReg y r := by
  induction r with
  | nil => rfl
  | cons w ws ih =>
    rw [readReg_cons, readReg_cons, h w (List.mem_cons_self ..),
      ih fun u hu => h u (List.mem_cons_of_mem _ hu)]

/-- If every wire `r[k]` stores `a.testBit k` and `a < 2 ^ r.length`, then `readReg x r = a`. -/
theorem readReg_eq_of_testBit {W : ℕ} (x : Fin W → Bool) (r : List ℕ) (a : ℕ)
    (ha : a < 2 ^ r.length) (hb : ∀ (k : ℕ) (hk : k < r.length), readBit x r[k] = a.testBit k) :
    readReg x r = a := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_readReg]
  split_ifs with hk
  · exact hb k hk
  · exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega)
      (not_lt.mp hk)))).symm

/-- Contiguous register of `len` wires starting at wire index `base`. -/
def regRange (base len : ℕ) : List ℕ := List.range' base len

@[simp] theorem regRange_zero (base : ℕ) : regRange base 0 = [] := by rfl

@[simp] theorem regRange_succ (base len : ℕ) :
    regRange base (len + 1) = base :: regRange (base + 1) len := by rfl

@[simp] theorem length_regRange (base len : ℕ) : (regRange base len).length = len :=
  List.length_range'

@[simp] theorem getElem_regRange (base len i : ℕ) (hi : i < (regRange base len).length) :
    (regRange base len)[i] = base + i := by
  simp [regRange]

theorem mem_regRange {base len w : ℕ} : w ∈ regRange base len ↔ base ≤ w ∧ w < base + len := by
  simp only [regRange, List.mem_range']
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · rintro ⟨h₁, h₂⟩; exact ⟨w - base, by omega, by omega⟩

theorem nodup_regRange (base len : ℕ) : (regRange base len).Nodup :=
  List.nodup_range'

theorem regRange_append (base a b : ℕ) :
    regRange base (a + b) = regRange base a ++ regRange (base + a) b := by
  simp [regRange]

/-! ### Reversible gates and parallel layers -/

/-- An elementary reversible gate in the `{CNOT, Toffoli}` gate set. -/
inductive RevGate where
  /-- Controlled-NOT gate flipping `targ` when `ctrl` is `1`. -/
  | cnot (ctrl targ : ℕ)
  /-- Toffoli (`CCNOT`) gate flipping `targ` when both `c₁` and `c₂` are `1`. -/
  | toffoli (c₁ c₂ targ : ℕ)
  deriving DecidableEq, Repr

namespace RevGate

/-- Convert a reversible gate to a `Cslib.Quantum.GateCode`. -/
def toGateCode : RevGate → GateCode
  | cnot c t => (false, t, [c])
  | toffoli c₁ c₂ t => (false, t, [c₁, c₂])

/-- The target wire of a reversible gate. -/
def target : RevGate → ℕ
  | cnot _ t => t
  | toffoli _ _ t => t

/-- The control wires of a reversible gate. -/
def controls : RevGate → List ℕ
  | cnot c _ => [c]
  | toffoli c₁ c₂ _ => [c₁, c₂]

/-- All wires touched by a reversible gate (target followed by controls). -/
def wires : RevGate → List ℕ
  | cnot c t => [t, c]
  | toffoli c₁ c₂ t => [t, c₁, c₂]

/-- Whether the gate is a Toffoli gate. -/
def isToffoli : RevGate → Bool
  | cnot _ _ => false
  | toffoli _ _ _ => true

@[simp] theorem target_cnot (c t : ℕ) : target (cnot c t) = t := by rfl
@[simp] theorem target_toffoli (c₁ c₂ t : ℕ) : target (toffoli c₁ c₂ t) = t := by rfl
@[simp] theorem controls_cnot (c t : ℕ) : controls (cnot c t) = [c] := by rfl
@[simp] theorem controls_toffoli (c₁ c₂ t : ℕ) : controls (toffoli c₁ c₂ t) = [c₁, c₂] := by rfl
@[simp] theorem wires_cnot (c t : ℕ) : wires (cnot c t) = [t, c] := by rfl
@[simp] theorem wires_toffoli (c₁ c₂ t : ℕ) : wires (toffoli c₁ c₂ t) = [t, c₁, c₂] := by rfl
@[simp] theorem isToffoli_cnot (c t : ℕ) : isToffoli (cnot c t) = false := by rfl
@[simp] theorem isToffoli_toffoli (c₁ c₂ t : ℕ) : isToffoli (toffoli c₁ c₂ t) = true := by rfl

/-- A reversible gate is well formed on `W` qubits when all its wires are distinct and `< W`. -/
def WellFormed (W : ℕ) (g : RevGate) : Prop :=
  g.wires.Nodup ∧ ∀ w ∈ g.wires, w < W

theorem wellFormed_iff {W : ℕ} {g : RevGate} :
    g.WellFormed W ↔ g.wires.Nodup ∧ ∀ w ∈ g.wires, w < W := Iff.rfl

@[simp] theorem toGateCode_target (g : RevGate) : g.toGateCode.target = g.target := by
  cases g <;> rfl

@[simp] theorem toGateCode_controls (g : RevGate) : g.toGateCode.controls = g.controls := by
  cases g <;> rfl

@[simp] theorem toGateCode_fst (g : RevGate) : g.toGateCode.1 = false := by
  cases g <;> rfl

theorem wires_eq (g : RevGate) : g.wires = g.target :: g.controls := by
  cases g <;> rfl

theorem WellFormed.toGateCode_wellFormed {W : ℕ} {g : RevGate} (h : g.WellFormed W) :
    GateCode.WellFormed W g.toGateCode := by
  cases g with
  | cnot c t =>
    exact ⟨by simp, h.1, h.2⟩
  | toffoli c₁ c₂ t =>
    exact ⟨by simp, h.1, h.2⟩

theorem WellFormed.target_lt {W : ℕ} {g : RevGate} (h : g.WellFormed W) : g.target < W :=
  h.2 g.target (by rw [wires_eq]; exact List.mem_cons_self ..)

theorem WellFormed.target_notMem_controls {W : ℕ} {g : RevGate} (h : g.WellFormed W) :
    g.target ∉ g.controls := by
  have hnd := h.1
  rw [wires_eq, List.nodup_cons] at hnd
  exact hnd.1

/-- Action of a single reversible gate on a computational basis string. -/
def step {W : ℕ} (g : RevGate) (x : Fin W → Bool) : Fin W → Bool :=
  classicalStep g.toGateCode x

theorem readBit_step {W : ℕ} (g : RevGate) (x : Fin W → Bool) (w : ℕ) :
    readBit (g.step x) w =
      (readBit x w ^^ (decide (w = g.target ∧ g.target < W) && g.controls.all (readBit x))) := by
  simp [step, readBit_classicalStep]

theorem readBit_step_cnot {W : ℕ} {c t : ℕ} (ht : t < W) (x : Fin W → Bool) (w : ℕ) :
    readBit ((cnot c t).step x) w =
      if w = t then readBit x t ^^ readBit x c else readBit x w := by
  rw [readBit_step]
  by_cases h : w = t
  · subst h
    simp [target, controls, ht]
  · simp [target, h]

theorem readBit_step_toffoli {W : ℕ} {c₁ c₂ t : ℕ} (ht : t < W) (x : Fin W → Bool) (w : ℕ) :
    readBit ((toffoli c₁ c₂ t).step x) w =
      if w = t then readBit x t ^^ (readBit x c₁ && readBit x c₂) else readBit x w := by
  rw [readBit_step]
  by_cases h : w = t
  · subst h
    simp [target, controls, ht]
  · simp [target, h]

theorem step_of_disjoint_comm {W : ℕ} {g₁ g₂ : RevGate}
    (hdisj : ∀ w ∈ g₁.wires, w ∉ g₂.wires) (x : Fin W → Bool) :
    g₁.step (g₂.step x) = g₂.step (g₁.step x) := by
  have ht₁c₂ : g₁.target ∉ g₂.controls := fun h =>
    hdisj g₁.target (by rw [wires_eq]; exact List.mem_cons_self ..)
      (by rw [wires_eq]; exact List.mem_cons_of_mem _ h)
  have ht₂c₁ : g₂.target ∉ g₁.controls := fun h =>
    hdisj g₂.target (by rw [wires_eq]; exact List.mem_cons_of_mem _ h)
      (by rw [wires_eq]; exact List.mem_cons_self ..)
  apply funext_readBit
  intro w
  rw [readBit_step, readBit_step, readBit_step, readBit_step]
  have hc₁ : g₁.controls.all (readBit (g₂.step x)) = g₁.controls.all (readBit x) := by
    simpa [step] using all_readBit_classicalStep (g := g₂.toGateCode) x g₁.controls
      (by simpa using ht₂c₁)
  have hc₂ : g₂.controls.all (readBit (g₁.step x)) = g₂.controls.all (readBit x) := by
    simpa [step] using all_readBit_classicalStep (g := g₁.toGateCode) x g₂.controls
      (by simpa using ht₁c₂)
  rw [hc₁, hc₂]
  simp only [Bool.xor_assoc]
  congr 1
  exact Bool.xor_comm _ _

end RevGate

/-- A parallel layer of reversible gates. -/
abbrev RevLayer := List RevGate

namespace RevLayer

/-- All wire indices appearing in any gate of the layer. -/
def wires (L : RevLayer) : List ℕ := L.flatMap RevGate.wires

@[simp] theorem wires_nil : wires [] = [] := by rfl
@[simp] theorem wires_cons (g : RevGate) (L : RevLayer) :
    wires (g :: L) = g.wires ++ wires L := by rfl
@[simp] theorem wires_append (L₁ L₂ : RevLayer) :
    wires (L₁ ++ L₂) = wires L₁ ++ wires L₂ := List.flatMap_append

theorem mem_wires_iff {L : RevLayer} {w : ℕ} : w ∈ wires L ↔ ∃ g ∈ L, w ∈ g.wires :=
  List.mem_flatMap

/-- Whether the layer contains at least one Toffoli gate. -/
def hasToffoli (L : RevLayer) : Bool := L.any RevGate.isToffoli

@[simp] theorem hasToffoli_cons (g : RevGate) (L : RevLayer) :
    hasToffoli (g :: L) = (g.isToffoli || hasToffoli L) := by rfl

/-- Number of Toffoli gates in the layer. -/
def toffoliCount (L : RevLayer) : ℕ := (L.filter RevGate.isToffoli).length

@[simp] theorem toffoliCount_cons (g : RevGate) (L : RevLayer) :
    toffoliCount (g :: L) = (if g.isToffoli then 1 else 0) + toffoliCount L := by
  simp only [toffoliCount, List.filter_cons]
  split_ifs
  · simp; omega
  · simp

/-- A parallel layer is valid on `W` qubits when every gate is well formed and all wires across
the layer are pairwise disjoint (`wires.Nodup`). -/
def Valid (W : ℕ) (L : RevLayer) : Prop :=
  L.wires.Nodup ∧ ∀ w ∈ L.wires, w < W

theorem valid_iff {W : ℕ} {L : RevLayer} :
    Valid W L ↔ (wires L).Nodup ∧ ∀ w ∈ wires L, w < W := Iff.rfl

theorem Valid.wires_nodup {W : ℕ} {L : RevLayer} (h : Valid W L) : (wires L).Nodup := h.1

theorem Valid.wires_lt {W : ℕ} {L : RevLayer} (h : Valid W L) {w : ℕ} (hw : w ∈ wires L) :
    w < W := h.2 w hw

theorem Valid.of_cons {W : ℕ} {g : RevGate} {gs : RevLayer} (h : Valid W (g :: gs)) :
    g.WellFormed W ∧ Valid W gs ∧ ∀ a ∈ g.wires, ∀ b ∈ wires gs, a ≠ b := by
  have hnd := h.1
  rw [wires_cons, List.nodup_append] at hnd
  refine ⟨⟨hnd.1, fun w hw => h.2 w (by rw [wires_cons]; exact List.mem_append_left _ hw)⟩,
    ⟨hnd.2.1, fun w hw => h.2 w (by rw [wires_cons]; exact List.mem_append_right _ hw)⟩,
    hnd.2.2⟩

theorem valid_nil (W : ℕ) : Valid W [] := by
  simp [Valid, wires]

theorem valid_singleton_iff {W : ℕ} {g : RevGate} : Valid W [g] ↔ g.WellFormed W := by
  simp [Valid, wires, RevGate.WellFormed]

theorem Valid.wellFormed_of_mem {W : ℕ} {L : RevLayer} (hL : Valid W L) {g : RevGate}
    (hg : g ∈ L) : g.WellFormed W := by
  refine ⟨?_, fun w hw => hL.2 w (List.mem_flatMap.mpr ⟨g, hg, hw⟩)⟩
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hg
  have hnd := hL.1
  simp only [wires, List.flatMap_append, List.flatMap_cons] at hnd
  exact (List.nodup_append.mp (List.nodup_append.mp hnd).2.1).1

theorem Valid.append {W : ℕ} {L₁ L₂ : RevLayer} (h₁ : Valid W L₁) (h₂ : Valid W L₂)
    (hdisj : ∀ w ∈ wires L₁, w ∉ wires L₂) : Valid W (L₁ ++ L₂) := by
  refine ⟨?_, ?_⟩
  · rw [wires, List.flatMap_append]
    exact List.nodup_append.mpr ⟨h₁.1, h₂.1, fun a ha b hb hab => hdisj a ha (hab ▸ hb)⟩
  · intro w hw
    rw [wires, List.flatMap_append, List.mem_append] at hw
    rcases hw with hw | hw
    · exact h₁.2 w hw
    · exact h₂.2 w hw

theorem Valid.reverse {W : ℕ} {L : RevLayer} (h : Valid W L) : Valid W L.reverse := by
  refine ⟨?_, ?_⟩
  · induction L with
    | nil => simp [wires]
    | cons g gs ih =>
      obtain ⟨hg, hgs, hdisj⟩ := h.of_cons
      rw [List.reverse_cons, wires, List.flatMap_append, List.flatMap_singleton, List.nodup_append]
      refine ⟨ih hgs, hg.1, fun a ha b hb hab => ?_⟩
      subst hab
      rw [List.mem_flatMap] at ha
      obtain ⟨g', hg', hw'⟩ := ha
      exact hdisj a hb a (List.mem_flatMap.mpr ⟨g', List.mem_reverse.mp hg', hw'⟩) rfl
  · intro w hw
    rw [wires, List.mem_flatMap] at hw
    obtain ⟨g, hg, hw'⟩ := hw
    exact h.2 w (List.mem_flatMap.mpr ⟨g, List.mem_reverse.mp hg, hw'⟩)

theorem Valid.isClassical {W : ℕ} {L : RevLayer} (h : Valid W L) :
    IsClassical W (L.map RevGate.toGateCode) := by
  intro gc hgc
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hgc
  exact ⟨g.toGateCode_fst, (h.wellFormed_of_mem hg).toGateCode_wellFormed⟩

theorem Valid.target_nodup {W : ℕ} {L : RevLayer} (h : Valid W L) :
    (L.map RevGate.target).Nodup := by
  induction L with
  | nil => simp
  | cons g gs ih =>
    obtain ⟨_, hgs, hdisj⟩ := h.of_cons
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hgs⟩
    intro hmem
    obtain ⟨g', hg', heq⟩ := List.mem_map.mp hmem
    have h1 : g.target ∈ g.wires := by rw [RevGate.wires_eq]; exact List.mem_cons_self ..
    have h2 : g.target ∈ wires gs :=
      List.mem_flatMap.mpr ⟨g', hg', by rw [← heq, RevGate.wires_eq]; exact List.mem_cons_self ..⟩
    exact hdisj g.target h1 g.target h2 rfl

theorem Valid.target_notMem_controls {W : ℕ} {L : RevLayer} (h : Valid W L)
    {g₁ g₂ : RevGate} (h₁ : g₁ ∈ L) (h₂ : g₂ ∈ L) : g₁.target ∉ g₂.controls := by
  induction L with
  | nil => simp at h₁
  | cons g gs ih =>
    obtain ⟨hg, hgs, hdisj⟩ := h.of_cons
    rcases List.mem_cons.mp h₁ with rfl | h₁' <;> rcases List.mem_cons.mp h₂ with rfl | h₂'
    · exact hg.target_notMem_controls
    · intro hmem
      have ha : g₁.target ∈ g₁.wires := by rw [RevGate.wires_eq]; exact List.mem_cons_self ..
      have hb : g₁.target ∈ wires gs :=
        List.mem_flatMap.mpr ⟨g₂, h₂', by rw [RevGate.wires_eq]; exact List.mem_cons_of_mem _ hmem⟩
      exact hdisj g₁.target ha g₁.target hb rfl
    · intro hmem
      have ha : g₁.target ∈ g₂.wires := by
        rw [RevGate.wires_eq]; exact List.mem_cons_of_mem _ hmem
      have hb : g₁.target ∈ wires gs :=
        List.mem_flatMap.mpr ⟨g₁, h₁', by rw [RevGate.wires_eq]; exact List.mem_cons_self ..⟩
      exact hdisj g₁.target ha g₁.target hb rfl
    · exact ih hgs h₁' h₂'

@[simp] theorem hasToffoli_nil : hasToffoli [] = false := by
  rfl

@[simp] theorem hasToffoli_append (L₁ L₂ : RevLayer) :
    hasToffoli (L₁ ++ L₂) = (hasToffoli L₁ || hasToffoli L₂) := by
  simp [hasToffoli]

@[simp] theorem hasToffoli_reverse (L : RevLayer) : hasToffoli L.reverse = hasToffoli L := by
  simp [hasToffoli]

@[simp] theorem toffoliCount_nil : toffoliCount [] = 0 := by
  rfl

@[simp] theorem toffoliCount_append (L₁ L₂ : RevLayer) :
    toffoliCount (L₁ ++ L₂) = toffoliCount L₁ + toffoliCount L₂ := by
  simp [toffoliCount, List.filter_append]

@[simp] theorem toffoliCount_reverse (L : RevLayer) :
    toffoliCount L.reverse = toffoliCount L := by
  simp [toffoliCount, List.filter_reverse]

theorem toffoliCount_le_length (L : RevLayer) : toffoliCount L ≤ L.length :=
  List.length_filter_le _ _

theorem hasToffoli_eq_any (L : RevLayer) : hasToffoli L = L.any RevGate.isToffoli := by
  rfl

theorem hasToffoli_eq_false_of_forall {L : RevLayer} (h : ∀ g ∈ L, g.isToffoli = false) :
    hasToffoli L = false := by
  simp only [hasToffoli, List.any_eq_false]
  intro g hg
  simp [h g hg]

end RevLayer

/-! ### Layered circuits and their quantum semantics -/

/-- A layered reversible quantum circuit: a list of parallel layers executed first to last. -/
abbrev LayeredCircuit := List RevLayer

namespace LayeredCircuit

/-- All wire indices appearing anywhere in the circuit. -/
def wires (C : LayeredCircuit) : List ℕ := C.flatMap RevLayer.wires

@[simp] theorem wires_nil : wires [] = [] := by rfl
@[simp] theorem wires_cons (L : RevLayer) (C : LayeredCircuit) :
    wires (L :: C) = RevLayer.wires L ++ wires C := by rfl
@[simp] theorem wires_append (C₁ C₂ : LayeredCircuit) :
    wires (C₁ ++ C₂) = wires C₁ ++ wires C₂ := List.flatMap_append

theorem mem_wires_iff {C : LayeredCircuit} {w : ℕ} :
    w ∈ wires C ↔ ∃ L ∈ C, w ∈ RevLayer.wires L :=
  List.mem_flatMap

/-- Total circuit depth (number of parallel layers). -/
def depth (C : LayeredCircuit) : ℕ := C.length

/-- Toffoli depth (number of parallel layers containing at least one Toffoli gate). -/
def toffoliDepth (C : LayeredCircuit) : ℕ := (C.filter RevLayer.hasToffoli).length

@[simp] theorem toffoliDepth_cons (L : RevLayer) (C : LayeredCircuit) :
    toffoliDepth (L :: C) = (if RevLayer.hasToffoli L then 1 else 0) + toffoliDepth C := by
  simp only [toffoliDepth, List.filter_cons]
  split_ifs
  · simp; omega
  · simp

/-- Total number of elementary (`CNOT` + `Toffoli`) gates in the circuit. -/
def gateCount (C : LayeredCircuit) : ℕ := (C.map List.length).sum

/-- Total number of Toffoli gates in the circuit. -/
def toffoliCount (C : LayeredCircuit) : ℕ := (C.map RevLayer.toffoliCount).sum

/-- A layered circuit is valid on `W` qubits when every layer is valid on `W` qubits. -/
def Valid (W : ℕ) (C : LayeredCircuit) : Prop :=
  ∀ L ∈ C, RevLayer.Valid W L

theorem valid_iff {W : ℕ} {C : LayeredCircuit} :
    Valid W C ↔ ∀ L ∈ C, RevLayer.Valid W L := Iff.rfl

theorem Valid.mem {W : ℕ} {C : LayeredCircuit} (h : Valid W C) {L : RevLayer} (hL : L ∈ C) :
    RevLayer.Valid W L := h L hL

/-- Flatten a layered circuit into a list of `Cslib.Quantum.GateCode`s. -/
def toGateCodes (C : LayeredCircuit) : List GateCode :=
  C.flatMap (List.map RevGate.toGateCode)

/-- Compile a layered circuit directly into a `Cslib.Quantum.Circuit` on `W` qubits. -/
noncomputable def toCircuit (W : ℕ) (C : LayeredCircuit) : Circuit W :=
  Circuit.ofCodes W (toGateCodes C)

/-- Classical basis-state action of a layered circuit on `Fin W → Bool`. -/
def exec {W : ℕ} (C : LayeredCircuit) (x : Fin W → Bool) : Fin W → Bool :=
  classicalRun (toGateCodes C) x

/-- Reverse (adjoint / inverse) of a layered circuit: reverse both layer order and gates in each
layer. Since every `CNOT` and `Toffoli` gate is self-inverse, `rev C` is the exact inverse of
`C`. -/
def rev (C : LayeredCircuit) : LayeredCircuit :=
  (C.map List.reverse).reverse

@[simp] theorem depth_nil : depth [] = 0 := by rfl
@[simp] theorem depth_cons (L : RevLayer) (C : LayeredCircuit) : depth (L :: C) = depth C + 1 := by
  rfl
theorem depth_eq_length (C : LayeredCircuit) : depth C = C.length := by rfl
theorem gateCount_eq_sum (C : LayeredCircuit) : gateCount C = (C.map List.length).sum := by rfl
theorem rev_cons (L : RevLayer) (C : LayeredCircuit) : rev (L :: C) = rev C ++ [L.reverse] := by
  simp [rev]
@[simp] theorem depth_append (C₁ C₂ : LayeredCircuit) :
    depth (C₁ ++ C₂) = depth C₁ + depth C₂ := List.length_append
@[simp] theorem depth_rev (C : LayeredCircuit) : depth (rev C) = depth C := by
  simp [rev, depth]

@[simp] theorem toffoliDepth_nil : toffoliDepth [] = 0 := by rfl
@[simp] theorem toffoliDepth_append (C₁ C₂ : LayeredCircuit) :
    toffoliDepth (C₁ ++ C₂) = toffoliDepth C₁ + toffoliDepth C₂ := by
  simp [toffoliDepth, List.filter_append]
@[simp] theorem toffoliDepth_rev (C : LayeredCircuit) : toffoliDepth (rev C) = toffoliDepth C := by
  simp only [rev, toffoliDepth, List.filter_reverse, List.length_reverse]
  induction C with
  | nil => rfl
  | cons L Cs ih =>
    simp only [List.map_cons, List.filter_cons, RevLayer.hasToffoli_reverse]
    split_ifs <;> simp [ih]

theorem toffoliDepth_le_depth (C : LayeredCircuit) : toffoliDepth C ≤ depth C :=
  List.length_filter_le _ _

@[simp] theorem gateCount_nil : gateCount [] = 0 := by rfl
@[simp] theorem gateCount_cons (L : RevLayer) (C : LayeredCircuit) :
    gateCount (L :: C) = L.length + gateCount C := by rfl
@[simp] theorem gateCount_append (C₁ C₂ : LayeredCircuit) :
    gateCount (C₁ ++ C₂) = gateCount C₁ + gateCount C₂ := by
  simp [gateCount]
@[simp] theorem gateCount_rev (C : LayeredCircuit) : gateCount (rev C) = gateCount C := by
  simp [rev, gateCount, List.map_reverse, List.sum_reverse, Function.comp_def]

@[simp] theorem toffoliCount_nil : toffoliCount [] = 0 := by rfl
@[simp] theorem toffoliCount_cons (L : RevLayer) (C : LayeredCircuit) :
    toffoliCount (L :: C) = RevLayer.toffoliCount L + toffoliCount C := by rfl
@[simp] theorem toffoliCount_append (C₁ C₂ : LayeredCircuit) :
    toffoliCount (C₁ ++ C₂) = toffoliCount C₁ + toffoliCount C₂ := by
  simp [toffoliCount]
@[simp] theorem toffoliCount_rev (C : LayeredCircuit) : toffoliCount (rev C) = toffoliCount C := by
  simp only [rev, toffoliCount, List.map_reverse, List.sum_reverse, List.map_map]
  congr 1
  exact List.map_congr_left fun L _ => RevLayer.toffoliCount_reverse L

theorem toffoliCount_le_gateCount (C : LayeredCircuit) : toffoliCount C ≤ gateCount C := by
  induction C with
  | nil => simp
  | cons L Cs ih =>
    simp only [toffoliCount_cons, gateCount_cons]
    exact Nat.add_le_add (RevLayer.toffoliCount_le_length L) ih

@[simp] theorem toGateCodes_nil : toGateCodes [] = [] := by rfl
@[simp] theorem toGateCodes_cons (L : RevLayer) (C : LayeredCircuit) :
    toGateCodes (L :: C) = L.map RevGate.toGateCode ++ toGateCodes C := by rfl
@[simp] theorem toGateCodes_append (C₁ C₂ : LayeredCircuit) :
    toGateCodes (C₁ ++ C₂) = toGateCodes C₁ ++ toGateCodes C₂ := List.flatMap_append

theorem toGateCodes_rev (C : LayeredCircuit) : toGateCodes (rev C) = (toGateCodes C).reverse := by
  induction C with
  | nil => rfl
  | cons L Cs ih =>
    simp only [rev, List.map_cons, List.reverse_cons, toGateCodes_append, toGateCodes_cons,
      toGateCodes_nil, List.append_nil, List.reverse_append, List.map_reverse] at ih ⊢
    rw [ih]

theorem Valid.nil (W : ℕ) : Valid W [] := fun _ h => by simp at h

theorem Valid.cons {W : ℕ} {L : RevLayer} {C : LayeredCircuit}
    (hL : RevLayer.Valid W L) (hC : Valid W C) : Valid W (L :: C) := by
  intro L' h'
  rcases List.mem_cons.mp h' with rfl | h'
  · exact hL
  · exact hC L' h'

theorem Valid.append {W : ℕ} {C₁ C₂ : LayeredCircuit} (h₁ : Valid W C₁) (h₂ : Valid W C₂) :
    Valid W (C₁ ++ C₂) := by
  intro L hL
  rcases List.mem_append.mp hL with hL | hL
  · exact h₁ L hL
  · exact h₂ L hL

theorem Valid.rev {W : ℕ} {C : LayeredCircuit} (h : Valid W C) : Valid W (rev C) := by
  intro L hL
  simp only [LayeredCircuit.rev, List.mem_reverse, List.mem_map] at hL
  obtain ⟨L', hL', rfl⟩ := hL
  exact (h L' hL').reverse

theorem Valid.isClassical {W : ℕ} {C : LayeredCircuit} (h : Valid W C) :
    IsClassical W (toGateCodes C) :=
  IsClassical.flatMap fun L hL => (h L hL).isClassical

@[simp] theorem exec_nil {W : ℕ} (x : Fin W → Bool) : exec [] x = x := by rfl

@[simp] theorem exec_singleton_nil {W : ℕ} (x : Fin W → Bool) : exec [[]] x = x := by rfl

theorem exec_append {W : ℕ} (C₁ C₂ : LayeredCircuit) (x : Fin W → Bool) :
    exec (C₁ ++ C₂) x = exec C₂ (exec C₁ x) := by
  simp [exec, toGateCodes_append, classicalRun_append]

theorem exec_cons {W : ℕ} (L : RevLayer) (C : LayeredCircuit) (x : Fin W → Bool) :
    exec (L :: C) x = exec C (exec [L] x) := by
  simpa using exec_append [L] C x

theorem exec_singleton_cons {W : ℕ} (g : RevGate) (gs : RevLayer) (x : Fin W → Bool) :
    exec [g :: gs] x = exec [gs] (g.step x) := by
  simp [exec, toGateCodes, RevGate.step]

theorem exec_singleton_append {W : ℕ} (L₁ L₂ : RevLayer) (x : Fin W → Bool) :
    exec [L₁ ++ L₂] x = exec [L₂] (exec [L₁] x) := by
  simp [exec, toGateCodes, List.map_append, classicalRun_append]

/-- Any wire not appearing in `wires C` is untouched by `exec C`. -/
theorem readBit_exec_of_notMem_wires {W : ℕ} {C : LayeredCircuit} {q : ℕ}
    (hq : q ∉ wires C) (x : Fin W → Bool) : readBit (exec C x) q = readBit x q := by
  refine readBit_classicalRun_of_forall_ne (fun gc hgc => ?_) x
  simp only [toGateCodes, List.mem_flatMap, List.mem_map] at hgc
  obtain ⟨L, hL, g, hg, rfl⟩ := hgc
  intro heq
  apply hq
  rw [wires, List.mem_flatMap]
  refine ⟨L, hL, List.mem_flatMap.mpr ⟨g, hg, ?_⟩⟩
  rw [RevGate.wires_eq, ← heq, RevGate.toGateCode_target]
  exact List.mem_cons_self ..

/-- A single valid layer flips every gate's target bit according to its controls on the input
state, and leaves every non-target wire unchanged. -/
theorem readBit_exec_singleton_of_mem {W : ℕ} {L : RevLayer} (hL : RevLayer.Valid W L)
    {g : RevGate} (hg : g ∈ L) (x : Fin W → Bool) :
    readBit (exec [L] x) g.target = (readBit x g.target ^^ g.controls.all (readBit x)) := by
  have hlt : ∀ gc ∈ L.map RevGate.toGateCode, gc.target < W := by
    intro gc hgc
    obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hgc
    simpa using (hL.wellFormed_of_mem hg').target_lt
  have hnd : ((L.map RevGate.toGateCode).map GateCode.target).Nodup := by
    simpa [List.map_map, Function.comp_def] using hL.target_nodup
  have hread : ∀ gc₁ ∈ L.map RevGate.toGateCode, ∀ gc₂ ∈ L.map RevGate.toGateCode,
      gc₁.target ∉ gc₂.controls := by
    intro gc₁ h₁ gc₂ h₂
    obtain ⟨g₁, hg₁, rfl⟩ := List.mem_map.mp h₁
    obtain ⟨g₂, hg₂, rfl⟩ := List.mem_map.mp h₂
    simpa using hL.target_notMem_controls hg₁ hg₂
  have hres := readBit_classicalRun_of_mem hlt hnd hread x
    (List.mem_map.mpr ⟨g, hg, rfl⟩)
  simpa [exec, toGateCodes] using hres

theorem readBit_exec_singleton_of_forall_ne {W : ℕ} {L : RevLayer} {q : ℕ}
    (h : ∀ g ∈ L, g.target ≠ q) (x : Fin W → Bool) :
    readBit (exec [L] x) q = readBit x q := by
  refine readBit_classicalRun_of_forall_ne (fun gc hgc => ?_) x
  simp only [toGateCodes, List.flatMap_singleton, List.mem_map] at hgc
  obtain ⟨g, hg, rfl⟩ := hgc
  simpa using h g hg

/-- **Quantum semantics**: a valid layered circuit maps computational basis state `|x⟩` to
`|exec C x⟩` inside `Cslib.Quantum.Qubits W`. -/
theorem Valid.eval_ket {W : ℕ} {C : LayeredCircuit} (h : Valid W C) (x : Fin W → Bool) :
    (toCircuit W C).eval (ket x) = ket (exec C x) :=
  Circuit.eval_ofCodes_ket h.isClassical x

/-- Running a valid layered circuit from basis state `|x⟩` produces `|exec C x⟩`. -/
theorem Valid.run {W : ℕ} {C : LayeredCircuit} (h : Valid W C) (x : Fin W → Bool) :
    (toCircuit W C).run x = ket (exec C x) :=
  h.eval_ket x

private theorem classicalRun_reverse_eq_classicalUnrun {W : ℕ} (gs : List GateCode)
    (x : Fin W → Bool) : classicalRun gs.reverse x = classicalUnrun gs x := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rw [List.reverse_cons, classicalRun_append, ih, classicalUnrun_cons, classicalRun_cons,
      classicalRun_nil]

/-- **Exact basis inversion**: running `rev C` after `C` restores the original basis string. -/
theorem Valid.exec_rev_exec {W : ℕ} {C : LayeredCircuit} (h : Valid W C) (x : Fin W → Bool) :
    exec (LayeredCircuit.rev C) (exec C x) = x := by
  simp only [exec, toGateCodes_rev, classicalRun_reverse_eq_classicalUnrun]
  exact classicalUnrun_classicalRun h.isClassical x

/-- Running `C` after `rev C` restores the original basis string. -/
theorem Valid.exec_exec_rev {W : ℕ} {C : LayeredCircuit} (h : Valid W C) (x : Fin W → Bool) :
    exec C (exec (LayeredCircuit.rev C) x) = x := by
  simp only [exec, toGateCodes_rev, classicalRun_reverse_eq_classicalUnrun]
  exact classicalRun_classicalUnrun h.isClassical x

/-- **Unitary inversion on all quantum states**: `(toCircuit W (rev C)).eval` is the exact left
inverse of `(toCircuit W C).eval` on `Qubits W`. -/
theorem Valid.eval_rev_eval {W : ℕ} {C : LayeredCircuit} (h : Valid W C) (ψ : Qubits W) :
    (toCircuit W (LayeredCircuit.rev C)).eval ((toCircuit W C).eval ψ) = ψ := by
  ext y
  rw [toCircuit, toCircuit, Circuit.eval_ofCodes_apply h.rev.isClassical,
    Circuit.eval_ofCodes_apply h.isClassical]
  have h1 : classicalUnrun (toGateCodes C)
      (classicalUnrun (toGateCodes (LayeredCircuit.rev C)) y) = y := by
    rw [← classicalRun_reverse_eq_classicalUnrun, ← classicalRun_reverse_eq_classicalUnrun,
      toGateCodes_rev, List.reverse_reverse, ← toGateCodes_rev]
    exact h.exec_rev_exec y
  rw [h1]

/-! ### Parallel composition of layered circuits on disjoint wires -/

/-- Parallel composition of two layered circuits, merging corresponding layers. -/
def parTwo : LayeredCircuit → LayeredCircuit → LayeredCircuit
  | [], C₂ => C₂
  | C₁, [] => C₁
  | L₁ :: C₁, L₂ :: C₂ => (L₁ ++ L₂) :: parTwo C₁ C₂

@[simp] theorem parTwo_nil_left (C : LayeredCircuit) : parTwo [] C = C := by rfl

@[simp] theorem parTwo_nil_right (C : LayeredCircuit) : parTwo C [] = C := by
  cases C <;> rfl

theorem depth_parTwo (C₁ C₂ : LayeredCircuit) :
    depth (parTwo C₁ C₂) = max (depth C₁) (depth C₂) := by
  induction C₁ generalizing C₂ with
  | nil => simp [depth]
  | cons L₁ C₁ ih =>
    cases C₂ with
    | nil => simp [depth]
    | cons L₂ C₂ =>
      simp only [parTwo, depth_cons, ih]
      omega

theorem gateCount_parTwo (C₁ C₂ : LayeredCircuit) :
    gateCount (parTwo C₁ C₂) = gateCount C₁ + gateCount C₂ := by
  induction C₁ generalizing C₂ with
  | nil => simp
  | cons L₁ C₁ ih =>
    cases C₂ with
    | nil => simp
    | cons L₂ C₂ =>
      simp only [parTwo, gateCount_cons, List.length_append, ih]
      ring

theorem toffoliCount_parTwo (C₁ C₂ : LayeredCircuit) :
    toffoliCount (parTwo C₁ C₂) = toffoliCount C₁ + toffoliCount C₂ := by
  induction C₁ generalizing C₂ with
  | nil => simp
  | cons L₁ C₁ ih =>
    cases C₂ with
    | nil => simp
    | cons L₂ C₂ =>
      simp only [parTwo, toffoliCount_cons, RevLayer.toffoliCount_append, ih]
      ring

theorem wires_parTwo_subset (C₁ C₂ : LayeredCircuit) :
    ∀ w ∈ wires (parTwo C₁ C₂), w ∈ wires C₁ ∨ w ∈ wires C₂ := by
  induction C₁ generalizing C₂ with
  | nil => intro w hw; exact Or.inr hw
  | cons L₁ C₁ ih =>
    cases C₂ with
    | nil => intro w hw; exact Or.inl hw
    | cons L₂ C₂ =>
      intro w hw
      simp only [parTwo, wires, List.flatMap_cons, RevLayer.wires, List.flatMap_append,
        List.mem_append] at hw ⊢
      rcases hw with (h | h) | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
      · rcases ih C₂ w h with h' | h'
        · exact Or.inl (Or.inr h')
        · exact Or.inr (Or.inr h')

theorem parTwo_valid {W : ℕ} {C₁ C₂ : LayeredCircuit} (h₁ : Valid W C₁) (h₂ : Valid W C₂)
    (hdisj : ∀ w ∈ wires C₁, w ∉ wires C₂) : Valid W (parTwo C₁ C₂) := by
  induction C₁ generalizing C₂ with
  | nil => exact h₂
  | cons L₁ C₁ ih =>
    cases C₂ with
    | nil => exact h₁
    | cons L₂ C₂ =>
      have hL₁ : RevLayer.Valid W L₁ := h₁ L₁ (List.mem_cons_self ..)
      have hL₂ : RevLayer.Valid W L₂ := h₂ L₂ (List.mem_cons_self ..)
      have hC₁ : Valid W C₁ := fun L hL => h₁ L (List.mem_cons_of_mem _ hL)
      have hC₂ : Valid W C₂ := fun L hL => h₂ L (List.mem_cons_of_mem _ hL)
      have hLdisj : ∀ w ∈ RevLayer.wires L₁, w ∉ RevLayer.wires L₂ := fun w hw₁ hw₂ =>
        hdisj w (by rw [wires, List.flatMap_cons]; exact List.mem_append_left _ hw₁)
          (by rw [wires, List.flatMap_cons]; exact List.mem_append_left _ hw₂)
      have hCdisj : ∀ w ∈ wires C₁, w ∉ wires C₂ := fun w hw₁ hw₂ =>
        hdisj w (by rw [wires, List.flatMap_cons]; exact List.mem_append_right _ hw₁)
          (by rw [wires, List.flatMap_cons]; exact List.mem_append_right _ hw₂)
      exact Valid.cons (hL₁.append hL₂ hLdisj) (ih hC₁ hC₂ hCdisj)

/-- Two layered circuits on disjoint wire sets commute under `exec`. -/
theorem exec_comm_of_disjoint {W : ℕ} {C₁ C₂ : LayeredCircuit}
    (hdisj : ∀ w ∈ wires C₁, w ∉ wires C₂) (x : Fin W → Bool) :
    exec C₁ (exec C₂ x) = exec C₂ (exec C₁ x) := by
  have hstep : ∀ g₁ ∈ C₁.flatten, ∀ g₂ ∈ C₂.flatten,
      ∀ y : Fin W → Bool, g₁.step (g₂.step y) = g₂.step (g₁.step y) := by
    intro g₁ hg₁ g₂ hg₂ y
    refine RevGate.step_of_disjoint_comm (fun w hw₁ hw₂ => ?_) y
    obtain ⟨L₁, hL₁, hg₁'⟩ := List.mem_flatten.mp hg₁
    obtain ⟨L₂, hL₂, hg₂'⟩ := List.mem_flatten.mp hg₂
    exact hdisj w (List.mem_flatMap.mpr ⟨L₁, hL₁, List.mem_flatMap.mpr ⟨g₁, hg₁', hw₁⟩⟩)
      (List.mem_flatMap.mpr ⟨L₂, hL₂, List.mem_flatMap.mpr ⟨g₂, hg₂', hw₂⟩⟩)
  have hflat (C : LayeredCircuit) : toGateCodes C = C.flatten.map RevGate.toGateCode := by
    induction C with
    | nil => rfl
    | cons L Cs ih => simp [toGateCodes_cons, List.map_append, ih]
  have hcomm_list : ∀ (l₁ l₂ : List RevGate),
      (∀ g₁ ∈ l₁, ∀ g₂ ∈ l₂, ∀ y : Fin W → Bool, g₁.step (g₂.step y) = g₂.step (g₁.step y)) →
      ∀ y : Fin W → Bool,
        classicalRun (l₁.map RevGate.toGateCode) (classicalRun (l₂.map RevGate.toGateCode) y) =
        classicalRun (l₂.map RevGate.toGateCode) (classicalRun (l₁.map RevGate.toGateCode) y) := by
    intro l₁
    induction l₁ with
    | nil => intro _ _ _; rfl
    | cons g₁ l₁ ih₁ =>
      intro l₂ hc y
      have hsingle : ∀ (l : List RevGate),
          (∀ g₂ ∈ l, ∀ z : Fin W → Bool, g₁.step (g₂.step z) = g₂.step (g₁.step z)) →
          ∀ z : Fin W → Bool,
            g₁.step (classicalRun (l.map RevGate.toGateCode) z) =
            classicalRun (l.map RevGate.toGateCode) (g₁.step z) := by
        intro l
        induction l with
        | nil => intro _ _; rfl
        | cons g₂ l ih₂ =>
          intro hc' z
          simp only [List.map_cons, classicalRun_cons]
          rw [ih₂ (fun g hg => hc' g (List.mem_cons_of_mem _ hg))]
          exact congrArg (classicalRun (l.map RevGate.toGateCode))
            (hc' g₂ (List.mem_cons_self ..) z)
      simp only [List.map_cons, classicalRun_cons]
      change classicalRun (l₁.map RevGate.toGateCode)
        (g₁.step (classicalRun (l₂.map RevGate.toGateCode) y)) = _
      rw [hsingle l₂ (fun g₂ hg₂ => hc g₁ (List.mem_cons_self ..) g₂ hg₂) y]
      exact ih₁ l₂ (fun g hg => hc g (List.mem_cons_of_mem _ hg)) (g₁.step y)
  simp only [exec, hflat]
  exact hcomm_list C₁.flatten C₂.flatten hstep x

/-- Executing `parTwo C₁ C₂` on disjoint wire sets equals executing `C₁` then `C₂`. -/
theorem exec_parTwo {W : ℕ} {C₁ C₂ : LayeredCircuit}
    (hdisj : ∀ w ∈ wires C₁, w ∉ wires C₂) (x : Fin W → Bool) :
    exec (parTwo C₁ C₂) x = exec C₂ (exec C₁ x) := by
  induction C₁ generalizing C₂ x with
  | nil => simp
  | cons L₁ C₁ ih =>
    cases C₂ with
    | nil => simp
    | cons L₂ C₂ =>
      have hCdisj : ∀ w ∈ wires C₁, w ∉ wires C₂ := fun w hw₁ hw₂ =>
        hdisj w (by rw [wires, List.flatMap_cons]; exact List.mem_append_right _ hw₁)
          (by rw [wires, List.flatMap_cons]; exact List.mem_append_right _ hw₂)
      have hL₂C₁ : ∀ w ∈ wires [L₂], w ∉ wires C₁ := fun w hw₂ hw₁ =>
        hdisj w (by rw [wires, List.flatMap_cons]; exact List.mem_append_right _ hw₁)
          (by rw [wires, List.flatMap_cons]; simp only [wires, List.flatMap_singleton] at hw₂
              exact List.mem_append_left _ hw₂)
      rw [parTwo, exec_cons, ih hCdisj, exec_cons L₁ C₁, exec_cons L₂ C₂]
      have hlayer : exec [L₁ ++ L₂] x = exec [L₂] (exec [L₁] x) := by
        simp [exec, toGateCodes, List.map_append, classicalRun_append]
      rw [hlayer]
      exact congrArg (exec C₂) (exec_comm_of_disjoint hL₂C₁ (exec [L₁] x)).symm

/-- If every Toffoli layer of `C` occurs strictly before index `T`, then `toffoliDepth C ≤ T`. -/
theorem toffoliDepth_le_of_forall_ge {C : LayeredCircuit} {T : ℕ}
    (h : ∀ i (hi : i < C.length), T ≤ i → RevLayer.hasToffoli C[i] = false) :
    toffoliDepth C ≤ T := by
  induction C generalizing T with
  | nil => simp
  | cons L Cs ih =>
    cases T with
    | zero =>
      have hL : RevLayer.hasToffoli L = false := h 0 (Nat.zero_lt_succ _) (Nat.zero_le _)
      have hCs : toffoliDepth Cs ≤ 0 :=
        ih fun i hi _ => h (i + 1) (Nat.succ_lt_succ hi) (Nat.zero_le _)
      simp only [toffoliDepth, List.filter_cons, hL, Bool.false_eq_true, ↓reduceIte]
      exact hCs
    | succ T =>
      have hCs : toffoliDepth Cs ≤ T :=
        ih fun i hi hTi => h (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_le_succ hTi)
      simp only [toffoliDepth, List.filter_cons]
      split_ifs
      · simp only [List.length_cons]
        exact Nat.succ_le_succ hCs
      · exact Nat.le_succ_of_le hCs

/-- All Toffoli layers of `parTwo C₁ C₂` occur before `T` if both `C₁` and `C₂` have that
property. -/
theorem hasToffoli_parTwo_eq_false {C₁ C₂ : LayeredCircuit} {T : ℕ}
    (h₁ : ∀ i (hi : i < C₁.length), T ≤ i → RevLayer.hasToffoli C₁[i] = false)
    (h₂ : ∀ i (hi : i < C₂.length), T ≤ i → RevLayer.hasToffoli C₂[i] = false) :
    ∀ i (hi : i < (parTwo C₁ C₂).length), T ≤ i →
      RevLayer.hasToffoli (parTwo C₁ C₂)[i] = false := by
  induction C₁ generalizing C₂ T with
  | nil => exact h₂
  | cons L₁ C₁ ih =>
    cases C₂ with
    | nil => exact h₁
    | cons L₂ C₂ =>
      intro i hi hTi
      cases i with
      | zero =>
        have hT0 : T = 0 := by omega
        subst hT0
        have ha : RevLayer.hasToffoli L₁ = false := h₁ 0 (Nat.zero_lt_succ _) (Nat.zero_le _)
        have hb : RevLayer.hasToffoli L₂ = false := h₂ 0 (Nat.zero_lt_succ _) (Nat.zero_le _)
        simp [parTwo, ha, hb]
      | succ i =>
        cases T with
        | zero =>
          exact ih (fun j hj _ => h₁ (j + 1) (Nat.succ_lt_succ hj) (Nat.zero_le _))
            (fun j hj _ => h₂ (j + 1) (Nat.succ_lt_succ hj) (Nat.zero_le _))
            i (by simpa [parTwo] using Nat.lt_of_succ_lt_succ hi) (Nat.zero_le _)
        | succ T =>
          exact ih (fun j hj hTj => h₁ (j + 1) (Nat.succ_lt_succ hj) (Nat.succ_le_succ hTj))
            (fun j hj hTj => h₂ (j + 1) (Nat.succ_lt_succ hj) (Nat.succ_le_succ hTj))
            i (by simpa [parTwo] using Nat.lt_of_succ_lt_succ hi) (Nat.le_of_succ_le_succ hTi)

/-- Parallel composition of a list of layered circuits. -/
def parMany : List LayeredCircuit → LayeredCircuit
  | [] => []
  | C :: Cs => parTwo C (parMany Cs)

@[simp] theorem parMany_nil : parMany [] = [] := by rfl
@[simp] theorem parMany_cons (C : LayeredCircuit) (Cs : List LayeredCircuit) :
    parMany (C :: Cs) = parTwo C (parMany Cs) := by rfl

theorem depth_parMany_le {Cs : List LayeredCircuit} {D : ℕ}
    (h : ∀ C ∈ Cs, depth C ≤ D) : depth (parMany Cs) ≤ D := by
  induction Cs with
  | nil => simp
  | cons C Cs ih =>
    rw [parMany_cons, depth_parTwo]
    exact max_le (h C (List.mem_cons_self ..)) (ih fun C' hC' => h C' (List.mem_cons_of_mem _ hC'))

theorem gateCount_parMany (Cs : List LayeredCircuit) :
    gateCount (parMany Cs) = (Cs.map gateCount).sum := by
  induction Cs with
  | nil => simp
  | cons C Cs ih => simp [gateCount_parTwo, ih]

theorem toffoliCount_parMany (Cs : List LayeredCircuit) :
    toffoliCount (parMany Cs) = (Cs.map toffoliCount).sum := by
  induction Cs with
  | nil => simp
  | cons C Cs ih => simp [toffoliCount_parTwo, ih]

theorem wires_parMany_subset (Cs : List LayeredCircuit) :
    ∀ w ∈ wires (parMany Cs), ∃ C ∈ Cs, w ∈ wires C := by
  induction Cs with
  | nil => intro w hw; simp [wires] at hw
  | cons C Cs ih =>
    intro w hw
    rcases wires_parTwo_subset C (parMany Cs) w hw with hC | hCs
    · exact ⟨C, List.mem_cons_self .., hC⟩
    · obtain ⟨C', hC', hw'⟩ := ih w hCs
      exact ⟨C', List.mem_cons_of_mem _ hC', hw'⟩

theorem parMany_valid {W : ℕ} {Cs : List LayeredCircuit}
    (hV : ∀ C ∈ Cs, Valid W C)
    (hdisj : Cs.Pairwise fun C₁ C₂ => ∀ w ∈ wires C₁, w ∉ wires C₂) :
    Valid W (parMany Cs) := by
  induction Cs with
  | nil => exact Valid.nil W
  | cons C Cs ih =>
    rw [List.pairwise_cons] at hdisj
    refine parTwo_valid (hV C (List.mem_cons_self ..))
      (ih (fun C' hC' => hV C' (List.mem_cons_of_mem _ hC')) hdisj.2) ?_
    intro w hw hmem
    obtain ⟨C', hC', hw'⟩ := wires_parMany_subset Cs w hmem
    exact hdisj.1 C' hC' w hw hw'

theorem exec_parMany_eq_foldl {W : ℕ} {Cs : List LayeredCircuit}
    (hdisj : Cs.Pairwise fun C₁ C₂ => ∀ w ∈ wires C₁, w ∉ wires C₂) (x : Fin W → Bool) :
    exec (parMany Cs) x = Cs.foldl (fun y C => exec C y) x := by
  induction Cs generalizing x with
  | nil => rfl
  | cons C Cs ih =>
    rw [List.pairwise_cons] at hdisj
    rw [parMany_cons, exec_parTwo, ih hdisj.2, List.foldl_cons]
    intro w hw hmem
    obtain ⟨C', hC', hw'⟩ := wires_parMany_subset Cs w hmem
    exact hdisj.1 C' hC' w hw hw'

theorem toffoliDepth_parMany_le {Cs : List LayeredCircuit} {T : ℕ}
    (h : ∀ C ∈ Cs, ∀ i (hi : i < C.length), T ≤ i → RevLayer.hasToffoli C[i] = false) :
    toffoliDepth (parMany Cs) ≤ T := by
  refine toffoliDepth_le_of_forall_ge ?_
  induction Cs with
  | nil => intro i hi _; simp at hi
  | cons C Cs ih =>
    exact hasToffoli_parTwo_eq_false (h C (List.mem_cons_self ..))
      (ih fun C' hC' => h C' (List.mem_cons_of_mem _ hC'))

/-- `parTwo` of a pure-CNOT circuit (`∀ L ∈ C₁, ¬L.hasToffoli`) with any circuit `C₂` preserves
`toffoliDepth C₂`. -/
theorem toffoliDepth_parTwo_of_pure_cnot_left {C₁ C₂ : LayeredCircuit}
    (h₁ : ∀ L ∈ C₁, RevLayer.hasToffoli L = false) :
    toffoliDepth (parTwo C₁ C₂) = toffoliDepth C₂ := by
  induction C₁ generalizing C₂ with
  | nil => rfl
  | cons L₁ C₁ ih =>
    have hL₁ : RevLayer.hasToffoli L₁ = false := h₁ L₁ (List.mem_cons_self ..)
    have hC₁ : ∀ L ∈ C₁, RevLayer.hasToffoli L = false :=
      fun L hL => h₁ L (List.mem_cons_of_mem _ hL)
    cases C₂ with
    | nil =>
      simp only [parTwo_nil_right, toffoliDepth, List.filter_cons, hL₁, Bool.false_eq_true,
        ↓reduceIte]
      simpa [toffoliDepth, parTwo_nil_right] using ih (C₂ := []) hC₁
    | cons L₂ C₂ =>
      simp only [parTwo, toffoliDepth, List.filter_cons, RevLayer.hasToffoli_append, hL₁,
        Bool.false_or]
      split_ifs
      · simp only [List.length_cons]
        exact congrArg Nat.succ (ih hC₁)
      · exact ih hC₁

end LayeredCircuit

end Papers.arxiv_2604_09847
