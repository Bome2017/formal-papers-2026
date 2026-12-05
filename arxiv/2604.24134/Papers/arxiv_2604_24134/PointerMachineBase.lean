module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivor van der Hoog, John Iacono, Eva
   Rotenberg, Daniel Rutschmann, "Near-Optimal Working-Set Heaps and Dijkstra on Pointer
   Machines", arXiv:2604.24134, https://arxiv.org/abs/2604.24134. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.PointerMachine.Assemble
public import CslibFrontier.Computability.PointerMachine.SymbolicExec
public import CslibFrontier.DataStructure.StateTransition.Amortized
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.WithBot

/-!
# Pointer-Machine Foundation, Heap Specification, and Working-Set Age

Formalizes the comparison-only pointer machine model (`main.tex:169-189`) on top of
`Cslib.PointerMachine`, together with Definition 1 (`main.tex:208-219`, heap operations
including optional meld) and Definition 2 (`main.tex:238-240`, element age `Γ(x_j)` and
working-set heap time bounds with zero-potential worst-case operations).

## Main definitions

* `Papers.arxiv_2604_24134.cmpModel`: comparison-only `Cslib.PointerMachine.Model` over
  `WithTop α` with zero data manipulation operations (`Op = Empty`) and strict `<` testing.
* `Papers.arxiv_2604_24134.pmLayout`: fixed constant-size layout (`24` pointer registers,
  `4` data registers, `12` pointer fields, `1` data field).
* `Papers.arxiv_2604_24134.HeapExtendsOutside`: disjoint-footprint heap preservation relation.
* `Papers.arxiv_2604_24134.AbstractHeap`: mathematical heap state tracking live data nodes,
  their keys in a linearly ordered universe `α`, total push count, and element ages `Γ(x_j)`.
* `Papers.arxiv_2604_24134.HeapOp`, `Papers.arxiv_2604_24134.heapSpec`:
  `Cslib.DataStructure.StateTransitionSpec` for Definition 1.
* `Papers.arxiv_2604_24134.AbstractHeap.meld`: optional `Meld` extension of Definition 1.
* `Papers.arxiv_2604_24134.ZeroPotentialAmortized`: amortized bound where designated
  worst-case operations satisfy both their worst-case instruction bound and `ΔΦ ≤ 0`.

## Main results

* Pointer-machine record & WP stepping helpers: `getElem?_append_blank_self`,
  `getElem?_modify_ne`, `getElem?_modify_self`, `deref_eq_of_getElem?`, `WP_seq_null`,
  `WP_seq_movePtr`, `WP_seq_create`, `WP_movePtr`, `WP_null`, `WP_seq_bind`,
  `WP_seq_movePtr_val`, `WP_movePtr_val`, `WP_create`, `heap_storePtr_eq`, `heap_storeData_eq`,
  plus semantic `heapPtr`/`heapData`/`setHeapPtr`/`setHeapData` accessors.
* `Papers.arxiv_2604_24134.AbstractHeap.age_pos`,
  `Papers.arxiv_2604_24134.AbstractHeap.age_push_self`,
  `Papers.arxiv_2604_24134.AbstractHeap.age_push_old`: fundamental properties of element age.
* `Papers.arxiv_2604_24134.ZeroPotentialAmortized.toAmortized`: telescoping into a standard
  `Cslib.DataStructure.Amortized` certificate over arbitrary adaptive clients.
-/

public section

namespace Papers.arxiv_2604_24134

open Cslib.PointerMachine Cslib.DataStructure

/-! ### Comparison-only Pointer Machine model (`main.tex:169-189`) -/

/-- Data comparison tests supported by `cmpModel`: strict `<` only. -/
inductive CmpTest : Type where
  /-- Strict less-than comparison (`a < b`). -/
  | lt
  deriving DecidableEq

/-- Pure comparison-only pointer machine model over a linearly ordered universe `α`
(`main.tex:170-188`). Data fields hold `WithTop α` (`⊤` encodes empty/sentinel `∞`),
data values cannot be manipulated (`Op := Empty`), and the sole data test compares `<`. -/
@[expose, reducible] def cmpModel (α : Type) [LinearOrder α] : Model where
  Value := WithTop α
  undefined := ⊤
  Op := Empty
  Test := CmpTest
  evalOp o := Empty.elim o
  evalTest
    | .lt, a, b => decide (a < b)

/-- The sole comparison test (`<`) of `cmpModel α`. -/
@[expose] def cmpLt {α : Type} [LinearOrder α] : (cmpModel α).Test := CmpTest.lt

/-- `cmpLt` evaluates strict `<` on `WithTop α`. -/
@[simp, pm_simps] theorem cmpModel_evalTest {α : Type} [LinearOrder α] (a b : WithTop α) :
    (cmpModel α).evalTest cmpLt a b = decide (a < b) := rfl

/-- Fixed constant-size pointer machine layout shared across all data structures:
`24` pointer registers, `4` data registers, `12` pointer fields, and `1` data field per record. -/
@[expose, reducible] def pmLayout : Layout where
  ptrRegs := 24
  dataRegs := 4
  ptrFields := 12
  dataFields := 1

/-- Read pointer field `f` of heap record `a`, returning `none` if `a` is out of bounds. -/
@[expose] def heapPtr {M : Model} {L : Layout} (h : List (Record M L)) (a : ℕ)
    (f : Fin L.ptrFields) : Pointer :=
  (h[a]?).bind fun r => r.ptr f

/-- Read data field `f` of heap record `a`, returning `M.undefined` if `a` is out of bounds. -/
@[expose] def heapData {M : Model} {L : Layout} (h : List (Record M L)) (a : ℕ)
    (f : Fin L.dataFields) : M.Value :=
  ((h[a]?).map fun r => r.data f).getD M.undefined

/-- `h₂` extends `h₁` without modifying any record at addresses outside `S`. -/
@[expose] def HeapExtendsOutside {M : Model} {L : Layout} (S : Set ℕ)
    (h₁ h₂ : List (Record M L)) : Prop :=
  h₁.length ≤ h₂.length ∧ ∀ a < h₁.length, a ∉ S → h₂[a]? = h₁[a]?

namespace HeapExtendsOutside

variable {M : Model} {L : Layout}

/-- Reflexivity of `HeapExtendsOutside`. -/
theorem refl (S : Set ℕ) (h : List (Record M L)) : HeapExtendsOutside S h h :=
  ⟨le_rfl, fun _ _ _ => rfl⟩

/-- Transitivity of `HeapExtendsOutside`. -/
theorem trans {S : Set ℕ} {h₁ h₂ h₃ : List (Record M L)}
    (h₁₂ : HeapExtendsOutside S h₁ h₂) (h₂₃ : HeapExtendsOutside S h₂ h₃) :
    HeapExtendsOutside S h₁ h₃ :=
  ⟨h₁₂.1.trans h₂₃.1, fun a ha hna =>
    (h₂₃.2 a (lt_of_lt_of_le ha h₁₂.1) hna).trans (h₁₂.2 a ha hna)⟩

/-- Monotonicity in the modifiable footprint `S`. -/
theorem mono {S₁ S₂ : Set ℕ} (hsub : S₁ ⊆ S₂) {h₁ h₂ : List (Record M L)}
    (h : HeapExtendsOutside S₁ h₁ h₂) : HeapExtendsOutside S₂ h₁ h₂ :=
  ⟨h.1, fun a ha hna => h.2 a ha fun ha1 => hna (hsub ha1)⟩

/-- Appending a newly created record preserves all previously allocated records. -/
theorem append_record (S : Set ℕ) (h : List (Record M L)) (r : Record M L) :
    HeapExtendsOutside S h (h ++ [r]) := by
  refine ⟨by simp, fun a ha _ => ?_⟩
  rw [List.getElem?_append_left ha]

/-- Modifying a record inside `S` preserves all records outside `S`. -/
theorem modify_mem {S : Set ℕ} (h : List (Record M L)) {a : ℕ} (ha : a ∈ S)
    (g : Record M L → Record M L) :
    HeapExtendsOutside S h (h.modify a g) := by
  refine ⟨by simp, fun b _ hnb => ?_⟩
  have hne : a ≠ b := fun heq => hnb (heq ▸ ha)
  simp [hne]

/-- Preserves `heapPtr` outside `S`. -/
theorem heapPtr_eq {S : Set ℕ} {h₁ h₂ : List (Record M L)}
    (hext : HeapExtendsOutside S h₁ h₂) {a : ℕ} (ha : a < h₁.length) (hna : a ∉ S)
    (f : Fin L.ptrFields) : heapPtr h₂ a f = heapPtr h₁ a f := by
  simp [heapPtr, hext.2 a ha hna]

/-- Preserves `heapData` outside `S`. -/
theorem heapData_eq {S : Set ℕ} {h₁ h₂ : List (Record M L)}
    (hext : HeapExtendsOutside S h₁ h₂) {a : ℕ} (ha : a < h₁.length) (hna : a ∉ S)
    (f : Fin L.dataFields) : heapData h₂ a f = heapData h₁ a f := by
  simp [heapData, hext.2 a ha hna]

end HeapExtendsOutside

/-! ### Pointer-machine record update lemmas -/

section HeapLemmas

variable {M : Model} {L : Layout}

/-- Reading a pointer field from an appended record list at an old address. -/
theorem getElem?_append_blank_lt (h : List (Record M L)) {a : ℕ} (ha : a < h.length) :
    (h ++ [Record.blank])[a]? = h[a]? :=
  List.getElem?_append_left ha

/-- Reading the newly allocated record at `h.length`. -/
theorem getElem?_append_blank_self (h : List (Record M L)) :
    (h ++ [Record.blank])[h.length]? = some Record.blank := by
  simp

/-- Modifying record `a` leaves every other address `b ≠ a` unchanged. -/
theorem getElem?_modify_ne (h : List (Record M L)) {a b : ℕ} (hne : a ≠ b)
    (g : Record M L → Record M L) : (h.modify a g)[b]? = h[b]? := by
  simp [hne]

/-- Modifying record `a` applies `g` at address `a`. -/
theorem getElem?_modify_self (h : List (Record M L)) (a : ℕ)
    (g : Record M L → Record M L) : (h.modify a g)[a]? = (h[a]?).map g := by
  simp

/-- `ExecWithin` on structured `Code` yields a halting flat `Executes` run within `T + 1`. -/
theorem execWithin_to_executes {c : Code M L} {x y : State M L} {T : ℕ}
    (h : ExecWithin c x y T) (hpc : x.pc = 0) :
    ∃ time ≤ T + 1, Executes c.program x { y with pc := c.size } time :=
  ExecWithin.executes h hpc

/-- `deref` resolves directly from register address and heap lookup. -/
theorem deref_eq_of_getElem? {x : State M L} {r : Fin L.ptrRegs} {a : ℕ} {rec : Record M L}
    (hp : x.ptr r = some a) (hg : x.heap[a]? = some rec) : x.deref r = some rec := by
  simp [State.deref, hp, hg]

/-- `heapPtr` depends only on the record at address `a`. -/
theorem heapPtr_congr {h₁ h₂ : List (Record M L)} {a : ℕ} {f : Fin L.ptrFields}
    (heq : h₁[a]? = h₂[a]?) : heapPtr h₁ a f = heapPtr h₂ a f := by
  simp [heapPtr, heq]

/-- Evaluating `heapPtr` at an allocated record `h[a]? = some r`. -/
theorem heapPtr_of_getElem?_some {h : List (Record M L)} {a : ℕ} {r : Record M L}
    (heq : h[a]? = some r) (f : Fin L.ptrFields) : heapPtr h a f = r.ptr f := by
  simp [heapPtr, heq]

/-- Evaluating `heapPtr` at an unallocated address `h[a]? = none`. -/
theorem heapPtr_of_getElem?_none {h : List (Record M L)} {a : ℕ}
    (heq : h[a]? = none) (f : Fin L.ptrFields) : heapPtr h a f = none := by
  simp [heapPtr, heq]

/-- Evaluating `heapPtr` after appending records at an existing address. -/
theorem heapPtr_append_left {h₁ h₂ : List (Record M L)} {a : ℕ} (ha : a < h₁.length)
    (f : Fin L.ptrFields) : heapPtr (h₁ ++ h₂) a f = heapPtr h₁ a f :=
  heapPtr_congr (List.getElem?_append_left ha)

/-- `heapData` depends only on the record at address `a`. -/
theorem heapData_congr {h₁ h₂ : List (Record M L)} {a : ℕ} {f : Fin L.dataFields}
    (heq : h₁[a]? = h₂[a]?) : heapData h₁ a f = heapData h₂ a f := by
  simp [heapData, heq]

/-- Evaluating `heapData` at an allocated record `h[a]? = some r`. -/
theorem heapData_of_getElem?_some {h : List (Record M L)} {a : ℕ} {r : Record M L}
    (heq : h[a]? = some r) (f : Fin L.dataFields) : heapData h a f = r.data f := by
  simp [heapData, heq]

/-- Evaluating `heapData` at an unallocated address `h[a]? = none`. -/
theorem heapData_of_getElem?_none {h : List (Record M L)} {a : ℕ}
    (heq : h[a]? = none) (f : Fin L.dataFields) : heapData h a f = M.undefined := by
  simp [heapData, heq]

/-- Evaluating `heapData` after appending records at an existing address. -/
theorem heapData_append_left {h₁ h₂ : List (Record M L)} {a : ℕ} (ha : a < h₁.length)
    (f : Fin L.dataFields) : heapData (h₁ ++ h₂) a f = heapData h₁ a f :=
  heapData_congr (List.getElem?_append_left ha)

/-- `heapPtr` after modifying a different address is unchanged. -/
theorem heapPtr_modify_ne (h : List (Record M L)) {a b : ℕ} (hne : a ≠ b)
    (g : Record M L → Record M L) (f : Fin L.ptrFields) :
    heapPtr (h.modify a g) b f = heapPtr h b f := by
  simp [heapPtr, hne]

/-- `heapPtr` after modifying the same address applies `g`. -/
theorem heapPtr_modify_self (h : List (Record M L)) {a : ℕ} {rec : Record M L}
    (hg : h[a]? = some rec) (g : Record M L → Record M L) (f : Fin L.ptrFields) :
    heapPtr (h.modify a g) a f = (g rec).ptr f := by
  simp [heapPtr, hg]

/-- `heapPtr` at an old address after appending a blank record is unchanged. -/
theorem heapPtr_append_blank_lt (h : List (Record M L)) {a : ℕ} (ha : a < h.length)
    (f : Fin L.ptrFields) : heapPtr (h ++ [Record.blank]) a f = heapPtr h a f := by
  simp [heapPtr, List.getElem?_append_left ha]

/-- `heapPtr` at the newly allocated blank record is `none`. -/
theorem heapPtr_append_blank_self (h : List (Record M L)) (f : Fin L.ptrFields) :
    heapPtr (h ++ [Record.blank]) h.length f = none := by
  simp [heapPtr, Record.blank]

/-- `heapData` after modifying a different address is unchanged. -/
theorem heapData_modify_ne (h : List (Record M L)) {a b : ℕ} (hne : a ≠ b)
    (g : Record M L → Record M L) (f : Fin L.dataFields) :
    heapData (h.modify a g) b f = heapData h b f := by
  simp [heapData, hne]

/-- `heapData` after modifying the same address applies `g`. -/
theorem heapData_modify_self (h : List (Record M L)) {a : ℕ} {rec : Record M L}
    (hg : h[a]? = some rec) (g : Record M L → Record M L) (f : Fin L.dataFields) :
    heapData (h.modify a g) a f = (g rec).data f := by
  simp [heapData, hg]

/-- `heapData` at an old address after appending a blank record is unchanged. -/
theorem heapData_append_blank_lt (h : List (Record M L)) {a : ℕ} (ha : a < h.length)
    (f : Fin L.dataFields) : heapData (h ++ [Record.blank]) a f = heapData h a f := by
  simp [heapData, List.getElem?_append_left ha]

/-- `heapData` at the newly allocated blank record is `M.undefined`. -/
theorem heapData_append_blank_self (h : List (Record M L)) (f : Fin L.dataFields) :
    heapData (h ++ [Record.blank]) h.length f = M.undefined := by
  simp [heapData, Record.blank]

/-- Repeat a structured pointer-machine code block `n` times in sequence. -/
@[expose] def repeatCode : ℕ → Code M L → Code M L
  | 0, _ => .skip
  | n + 1, c => .seq c (repeatCode n c)

/-- Repeating zero times is `.skip`. -/
@[simp] theorem repeatCode_zero (c : Code M L) : repeatCode 0 c = .skip := rfl

/-- Repeating `n + 1` times executes `c` followed by `repeatCode n c`. -/
@[simp] theorem repeatCode_succ (n : ℕ) (c : Code M L) :
    repeatCode (n + 1) c = .seq c (repeatCode n c) := rfl

/-- Weakest-precondition rule for `repeatCode n c` with a step-indexed invariant. -/
theorem WP_repeatCode {c : Code M L} {T : ℕ} (P : ℕ → State M L → Prop)
    (hstep : ∀ k x, P k x → WP c x fun y t => t ≤ T ∧ P (k + 1) y) :
    ∀ n k x, P k x → WP (repeatCode n c) x fun y t => t ≤ n * T ∧ P (k + n) y
  | 0, k, x, hx => Cslib.Program.WP.skip ⟨by simp, by simpa using hx⟩
  | n + 1, k, x, hx => by
    refine Cslib.Program.WP.seq ((hstep k x hx).mono fun y m ⟨hm, hy⟩ => ?_)
    refine (WP_repeatCode P hstep n (k + 1) y hy).mono fun z r ⟨hr, hz⟩ => ?_
    refine ⟨?_, ?_⟩
    · rw [Nat.succ_mul]; omega
    · rwa [show k + 1 + n = k + (n + 1) by omega] at hz

/-- Functional update of pointer field `f` at heap address `a`. -/
@[expose] def setHeapPtr (h : List (Record M L)) (a : ℕ) (f : Fin L.ptrFields) (p : Pointer) :
    List (Record M L) :=
  h.modify a fun n => { n with ptr := Function.update n.ptr f p }

/-- Functional update of data field `f` at heap address `a`. -/
@[expose] def setHeapData (h : List (Record M L)) (a : ℕ) (f : Fin L.dataFields) (v : M.Value) :
    List (Record M L) :=
  h.modify a fun n => { n with data := Function.update n.data f v }

/-- `setHeapPtr` preserves heap length. -/
@[simp] theorem length_setHeapPtr (h : List (Record M L)) (a : ℕ) (f : Fin L.ptrFields)
    (p : Pointer) : (setHeapPtr h a f p).length = h.length := by
  simp [setHeapPtr]

/-- `setHeapData` preserves heap length. -/
@[simp] theorem length_setHeapData (h : List (Record M L)) (a : ℕ) (f : Fin L.dataFields)
    (v : M.Value) : (setHeapData h a f v).length = h.length := by
  simp [setHeapData]

/-- `setHeapPtr` leaves records at every other address `b ≠ a` unchanged. -/
theorem getElem?_setHeapPtr_ne (h : List (Record M L)) {a b : ℕ} (hne : a ≠ b)
    (f : Fin L.ptrFields) (p : Pointer) : (setHeapPtr h a f p)[b]? = h[b]? := by
  simp [setHeapPtr, hne]

/-- `setHeapPtr` updates only field `f` of the record at address `a`. -/
theorem getElem?_setHeapPtr_self (h : List (Record M L)) (a : ℕ)
    (f : Fin L.ptrFields) (p : Pointer) :
    (setHeapPtr h a f p)[a]? =
      (h[a]?).map fun n => { n with ptr := Function.update n.ptr f p } := by
  simp [setHeapPtr]

/-- `setHeapData` leaves records at every other address `b ≠ a` unchanged. -/
theorem getElem?_setHeapData_ne (h : List (Record M L)) {a b : ℕ} (hne : a ≠ b)
    (f : Fin L.dataFields) (v : M.Value) : (setHeapData h a f v)[b]? = h[b]? := by
  simp [setHeapData, hne]

/-- `setHeapData` updates only field `f` of the record at address `a`. -/
theorem getElem?_setHeapData_self (h : List (Record M L)) (a : ℕ)
    (f : Fin L.dataFields) (v : M.Value) :
    (setHeapData h a f v)[a]? =
      (h[a]?).map fun n => { n with data := Function.update n.data f v } := by
  simp [setHeapData]

/-- Reading `heapPtr` after `setHeapPtr` at an allocated address. -/
theorem heapPtr_setHeapPtr (h : List (Record M L)) {a : ℕ} (ha : a < h.length)
    (b : ℕ) (f f' : Fin L.ptrFields) (p : Pointer) :
    heapPtr (setHeapPtr h a f p) b f' =
      if b = a ∧ f' = f then p else heapPtr h b f' := by
  by_cases hba : b = a
  · subst hba
    rw [setHeapPtr, heapPtr_modify_self h (List.getElem?_eq_getElem ha)]
    by_cases hff : f' = f
    · subst hff; simp
    · simp [hff, heapPtr, List.getElem?_eq_getElem ha]
  · rw [setHeapPtr, heapPtr_modify_ne h (Ne.symm hba)]
    simp [hba]

/-- Reading `heapPtr` at the same address and field after `setHeapPtr`. -/
theorem heapPtr_setHeapPtr_self (h : List (Record M L)) {a : ℕ} (ha : a < h.length)
    (f : Fin L.ptrFields) (p : Pointer) :
    heapPtr (setHeapPtr h a f p) a f = p := by
  simp [heapPtr_setHeapPtr h ha]

/-- Reading `heapPtr` at a different address after `setHeapPtr`. -/
theorem heapPtr_setHeapPtr_ne_addr (h : List (Record M L)) {a b : ℕ} (hne : b ≠ a)
    (f f' : Fin L.ptrFields) (p : Pointer) :
    heapPtr (setHeapPtr h a f p) b f' = heapPtr h b f' :=
  heapPtr_modify_ne h (Ne.symm hne) _ f'

/-- Reading `heapPtr` at a different field after `setHeapPtr`. -/
theorem heapPtr_setHeapPtr_ne_field (h : List (Record M L)) (a b : ℕ)
    {f f' : Fin L.ptrFields} (hne : f' ≠ f) (p : Pointer) :
    heapPtr (setHeapPtr h a f p) b f' = heapPtr h b f' := by
  by_cases hba : b = a
  · subst hba
    cases hg : h[b]? with
    | none => simp [setHeapPtr, heapPtr, hg]
    | some rec => simp [setHeapPtr, heapPtr, hg, hne]
  · exact heapPtr_setHeapPtr_ne_addr h hba f f' p

/-- `setHeapPtr` preserves `heapData` everywhere. -/
@[simp] theorem heapData_setHeapPtr (h : List (Record M L)) (a b : ℕ) (f : Fin L.ptrFields)
    (p : Pointer) (df : Fin L.dataFields) :
    heapData (setHeapPtr h a f p) b df = heapData h b df := by
  by_cases hba : b = a
  · subst hba
    cases hg : h[b]? with
    | none => simp [setHeapPtr, heapData, hg]
    | some rec => simp [setHeapPtr, heapData, hg]
  · exact heapData_modify_ne h (Ne.symm hba) _ df

/-- `setHeapData` preserves `heapPtr` everywhere. -/
@[simp] theorem heapPtr_setHeapData (h : List (Record M L)) (a b : ℕ) (f : Fin L.dataFields)
    (v : M.Value) (pf : Fin L.ptrFields) :
    heapPtr (setHeapData h a f v) b pf = heapPtr h b pf := by
  by_cases hba : b = a
  · subst hba
    cases hg : h[b]? with
    | none => simp [setHeapData, heapPtr, hg]
    | some rec => simp [setHeapData, heapPtr, hg]
  · exact heapPtr_modify_ne h (Ne.symm hba) _ pf

/-- Reading `heapData` after `setHeapData` at an allocated address. -/
theorem heapData_setHeapData (h : List (Record M L)) {a : ℕ} (ha : a < h.length)
    (b : ℕ) (f f' : Fin L.dataFields) (v : M.Value) :
    heapData (setHeapData h a f v) b f' =
      if b = a ∧ f' = f then v else heapData h b f' := by
  by_cases hba : b = a
  · subst hba
    rw [setHeapData, heapData_modify_self h (List.getElem?_eq_getElem ha)]
    by_cases hff : f' = f
    · subst hff; simp
    · simp [hff, heapData, List.getElem?_eq_getElem ha]
  · rw [setHeapData, heapData_modify_ne h (Ne.symm hba)]
    simp [hba]

/-- `setHeapPtr` at an address inside `S` extends `h` outside `S`. -/
theorem HeapExtendsOutside.setHeapPtr_mem {S : Set ℕ} (h : List (Record M L)) {a : ℕ}
    (ha : a ∈ S) (f : Fin L.ptrFields) (p : Pointer) :
    HeapExtendsOutside S h (setHeapPtr h a f p) :=
  HeapExtendsOutside.modify_mem h ha _

/-- `setHeapData` at an address inside `S` extends `h` outside `S`. -/
theorem HeapExtendsOutside.setHeapData_mem {S : Set ℕ} (h : List (Record M L)) {a : ℕ}
    (ha : a ∈ S) (f : Fin L.dataFields) (v : M.Value) :
    HeapExtendsOutside S h (setHeapData h a f v) :=
  HeapExtendsOutside.modify_mem h ha _

/-- `Op.loadPtr` on an allocated register reads `heapPtr`. -/
theorem Op.effect_loadPtr_eq {x : State M L} {r base : Fin L.ptrRegs} {f : Fin L.ptrFields}
    {a : ℕ} (hp : x.ptr base = some a) (ha : a < x.heap.length) :
    (Op.loadPtr r f base).effect x = x.setPtr r (heapPtr x.heap a f) := by
  simp [Op.effect_loadPtr, State.deref, hp, heapPtr, List.getElem?_eq_getElem ha]

/-- `Op.loadData` on an allocated register reads `heapData`. -/
theorem Op.effect_loadData_eq {x : State M L} {s : Fin L.dataRegs} {base : Fin L.ptrRegs}
    {f : Fin L.dataFields} {a : ℕ} (hp : x.ptr base = some a) (ha : a < x.heap.length) :
    (Op.loadData s f base).effect x = x.setData s (heapData x.heap a f) := by
  simp [Op.effect_loadData, State.deref, hp, heapData, List.getElem?_eq_getElem ha]

/-- `Op.storePtr` on a non-null register updates the heap via `setHeapPtr`. -/
theorem Op.effect_storePtr_eq {x : State M L} {f : Fin L.ptrFields} {base r : Fin L.ptrRegs}
    {a : ℕ} (hp : x.ptr base = some a) :
    (Op.storePtr f base r).effect x = { x with heap := setHeapPtr x.heap a f (x.ptr r) } := by
  simp [Op.effect_storePtr, State.modify, setHeapPtr, hp]

/-- `Op.storeData` on a non-null register updates the heap via `setHeapData`. -/
theorem Op.effect_storeData_eq {x : State M L} {f : Fin L.dataFields} {base : Fin L.ptrRegs}
    {s : Fin L.dataRegs} {a : ℕ} (hp : x.ptr base = some a) :
    (Op.storeData f base s).effect x = { x with heap := setHeapData x.heap a f (x.data s) } := by
  simp [Op.effect_storeData, State.modify, setHeapData, hp]

/-- Step a `seq (.op (.null r)) c` in `WP`. -/
theorem WP_seq_null {r : Fin L.ptrRegs} {c : Code M L} {x : State M L}
    {Q : State M L → ℕ → Prop} (h : WP c (x.setPtr r none) fun y n => Q y (n + 1)) :
    WP (.seq (.op (.null r)) c) x Q :=
  Cslib.Program.WP.seq (WP.op h)

/-- Step a `seq (.op (.movePtr r r')) c` in `WP`. -/
theorem WP_seq_movePtr {r r' : Fin L.ptrRegs} {c : Code M L} {x : State M L}
    {Q : State M L → ℕ → Prop} (h : WP c (x.setPtr r (x.ptr r')) fun y n => Q y (n + 1)) :
    WP (.seq (.op (.movePtr r r')) c) x Q :=
  Cslib.Program.WP.seq (WP.op h)

/-- Step a `seq (.op (.loadPtr r f base)) c` in `WP` when `base` is allocated. -/
theorem WP_seq_loadPtr {r base : Fin L.ptrRegs} {f : Fin L.ptrFields} {c : Code M L}
    {x : State M L} {a : ℕ} {Q : State M L → ℕ → Prop}
    (hp : x.ptr base = some a) (ha : a < x.heap.length)
    (h : WP c (x.setPtr r (heapPtr x.heap a f)) fun y n => Q y (n + 1)) :
    WP (.seq (.op (.loadPtr r f base)) c) x Q :=
  Cslib.Program.WP.seq (WP.op (by rwa [Op.effect_loadPtr_eq hp ha]))

/-- Step a `seq (.op (.storePtr f base r)) c` in `WP` when `base` is non-null. -/
theorem WP_seq_storePtr {f : Fin L.ptrFields} {base r : Fin L.ptrRegs} {c : Code M L}
    {x : State M L} {a : ℕ} {Q : State M L → ℕ → Prop} (hp : x.ptr base = some a)
    (h : WP c { x with heap := setHeapPtr x.heap a f (x.ptr r) } fun y n => Q y (n + 1)) :
    WP (.seq (.op (.storePtr f base r)) c) x Q :=
  Cslib.Program.WP.seq (WP.op (by rwa [Op.effect_storePtr_eq hp]))

/-- Step a `seq (.op (.loadData s f base)) c` in `WP` when `base` is allocated. -/
theorem WP_seq_loadData {s : Fin L.dataRegs} {f : Fin L.dataFields} {base : Fin L.ptrRegs}
    {c : Code M L} {x : State M L} {a : ℕ} {Q : State M L → ℕ → Prop}
    (hp : x.ptr base = some a) (ha : a < x.heap.length)
    (h : WP c (x.setData s (heapData x.heap a f)) fun y n => Q y (n + 1)) :
    WP (.seq (.op (.loadData s f base)) c) x Q :=
  Cslib.Program.WP.seq (WP.op (by rwa [Op.effect_loadData_eq hp ha]))

/-- Step a `seq (.op (.storeData f base s)) c` in `WP` when `base` is non-null. -/
theorem WP_seq_storeData {f : Fin L.dataFields} {base : Fin L.ptrRegs} {s : Fin L.dataRegs}
    {c : Code M L} {x : State M L} {a : ℕ} {Q : State M L → ℕ → Prop} (hp : x.ptr base = some a)
    (h : WP c { x with heap := setHeapData x.heap a f (x.data s) } fun y n => Q y (n + 1)) :
    WP (.seq (.op (.storeData f base s)) c) x Q :=
  Cslib.Program.WP.seq (WP.op (by rwa [Op.effect_storeData_eq hp]))

/-- Step a `seq (.op (.create r)) c` in `WP`. -/
theorem WP_seq_create {r : Fin L.ptrRegs} {c : Code M L} {x : State M L}
    {Q : State M L → ℕ → Prop}
    (h : WP c { x.setPtr r (some x.heap.length) with heap := x.heap ++ [Record.blank] }
      fun y n => Q y (n + 1)) :
    WP (.seq (.op (.create r)) c) x Q :=
  Cslib.Program.WP.seq (WP.op h)

/-- Terminal `loadPtr` in `WP` when `base` is allocated. -/
theorem WP_loadPtr {r base : Fin L.ptrRegs} {f : Fin L.ptrFields} {x : State M L} {a : ℕ}
    {Q : State M L → ℕ → Prop} (hp : x.ptr base = some a) (ha : a < x.heap.length)
    (h : Q (x.setPtr r (heapPtr x.heap a f)) 1) :
    WP (.op (.loadPtr r f base)) x Q :=
  WP.op (by rwa [Op.effect_loadPtr_eq hp ha])

/-- Terminal `storePtr` in `WP` when `base` is non-null. -/
theorem WP_storePtr {f : Fin L.ptrFields} {base r : Fin L.ptrRegs} {x : State M L} {a : ℕ}
    {Q : State M L → ℕ → Prop} (hp : x.ptr base = some a)
    (h : Q { x with heap := setHeapPtr x.heap a f (x.ptr r) } 1) :
    WP (.op (.storePtr f base r)) x Q :=
  WP.op (by rwa [Op.effect_storePtr_eq hp])

/-- Terminal `storeData` in `WP` when `base` is non-null. -/
theorem WP_storeData {f : Fin L.dataFields} {base : Fin L.ptrRegs} {s : Fin L.dataRegs}
    {x : State M L} {a : ℕ} {Q : State M L → ℕ → Prop} (hp : x.ptr base = some a)
    (h : Q { x with heap := setHeapData x.heap a f (x.data s) } 1) :
    WP (.op (.storeData f base s)) x Q :=
  WP.op (by rwa [Op.effect_storeData_eq hp])

/-- Terminal `movePtr` in `WP`. -/
theorem WP_movePtr {r r' : Fin L.ptrRegs} {x : State M L} {Q : State M L → ℕ → Prop}
    (h : Q (x.setPtr r (x.ptr r')) 1) : WP (.op (.movePtr r r')) x Q :=
  WP.op h

/-- Terminal `null` in `WP`. -/
theorem WP_null {r : Fin L.ptrRegs} {x : State M L} {Q : State M L → ℕ → Prop}
    (h : Q (x.setPtr r none) 1) : WP (.op (.null r)) x Q :=
  WP.op h

/-- Reading a distinct data register after `State.setData`. -/
@[simp] theorem data_setData_ne {x : State M L} {s s' : Fin L.dataRegs} {v : M.Value}
    (hne : s' ≠ s) : (x.setData s v).data s' = x.data s' := by
  simp [State.setData, Function.update_of_ne hne]

/-- Reading the updated data register after `State.setData`. -/
@[simp] theorem data_setData_self {x : State M L} {s : Fin L.dataRegs} {v : M.Value} :
    (x.setData s v).data s = v := by
  simp [State.setData]

/-- Two-premise sequencing combinator for `WP`. -/
theorem WP_seq_bind {c₁ c₂ : Code M L} {x : State M L} {Q₁ Q : State M L → ℕ → Prop}
    (h₁ : WP c₁ x Q₁) (h₂ : ∀ y m, Q₁ y m → WP c₂ y fun z n => Q z (n + m)) :
    WP (.seq c₁ c₂) x Q :=
  Cslib.Program.WP.seq (h₁.mono h₂)

/-- Value-substituted `seq (.op (.storePtr ...))` in `WP`. -/
theorem WP_seq_storePtr_val {f : Fin L.ptrFields} {base r : Fin L.ptrRegs} {a : ℕ} {v : Pointer}
    {c : Code M L} {x : State M L} {Q : State M L → ℕ → Prop}
    (hp : x.ptr base = some a) (hv : x.ptr r = v)
    (h : WP c { x with heap := setHeapPtr x.heap a f v } fun y n => Q y (n + 1)) :
    WP (.seq (.op (.storePtr f base r)) c) x Q :=
  WP_seq_storePtr hp (by rwa [hv])

/-- Value-substituted `seq (.op (.loadPtr ...))` in `WP`. -/
theorem WP_seq_loadPtr_val {r base : Fin L.ptrRegs} {f : Fin L.ptrFields} {a : ℕ} {v : Pointer}
    {c : Code M L} {x : State M L} {Q : State M L → ℕ → Prop}
    (hp : x.ptr base = some a) (ha : a < x.heap.length) (hv : heapPtr x.heap a f = v)
    (h : WP c (x.setPtr r v) fun y n => Q y (n + 1)) :
    WP (.seq (.op (.loadPtr r f base)) c) x Q :=
  WP_seq_loadPtr hp ha (by rwa [hv])

/-- Value-substituted `seq (.op (.movePtr ...))` in `WP`. -/
theorem WP_seq_movePtr_val {r r' : Fin L.ptrRegs} {v : Pointer}
    {c : Code M L} {x : State M L} {Q : State M L → ℕ → Prop} (hv : x.ptr r' = v)
    (h : WP c (x.setPtr r v) fun y n => Q y (n + 1)) :
    WP (.seq (.op (.movePtr r r')) c) x Q :=
  WP_seq_movePtr (by rwa [hv])

/-- Value-substituted `seq (.op (.loadData ...))` in `WP`. -/
theorem WP_seq_loadData_val {s : Fin L.dataRegs} {f : Fin L.dataFields} {base : Fin L.ptrRegs}
    {a : ℕ} {v : M.Value} {c : Code M L} {x : State M L} {Q : State M L → ℕ → Prop}
    (hp : x.ptr base = some a) (ha : a < x.heap.length) (hv : heapData x.heap a f = v)
    (h : WP c (x.setData s v) fun y n => Q y (n + 1)) :
    WP (.seq (.op (.loadData s f base)) c) x Q :=
  WP_seq_loadData hp ha (by rwa [hv])

/-- Value-substituted `seq (.op (.storeData ...))` in `WP`. -/
theorem WP_seq_storeData_val {f : Fin L.dataFields} {base : Fin L.ptrRegs} {s : Fin L.dataRegs}
    {a : ℕ} {v : M.Value} {c : Code M L} {x : State M L} {Q : State M L → ℕ → Prop}
    (hp : x.ptr base = some a) (hv : x.data s = v)
    (h : WP c { x with heap := setHeapData x.heap a f v } fun y n => Q y (n + 1)) :
    WP (.seq (.op (.storeData f base s)) c) x Q :=
  WP_seq_storeData hp (by rwa [hv])

/-- Value-substituted terminal `loadPtr` in `WP`. -/
theorem WP_loadPtr_val {r base : Fin L.ptrRegs} {f : Fin L.ptrFields} {a : ℕ} {v : Pointer}
    {x : State M L} {Q : State M L → ℕ → Prop}
    (hp : x.ptr base = some a) (ha : a < x.heap.length) (hv : heapPtr x.heap a f = v)
    (h : Q (x.setPtr r v) 1) : WP (.op (.loadPtr r f base)) x Q :=
  WP_loadPtr hp ha (by rwa [hv])

/-- Value-substituted terminal `storePtr` in `WP`. -/
theorem WP_storePtr_val {f : Fin L.ptrFields} {base r : Fin L.ptrRegs} {a : ℕ} {v : Pointer}
    {x : State M L} {Q : State M L → ℕ → Prop} (hp : x.ptr base = some a) (hv : x.ptr r = v)
    (h : Q { x with heap := setHeapPtr x.heap a f v } 1) :
    WP (.op (.storePtr f base r)) x Q :=
  WP_storePtr hp (by rwa [hv])

/-- Value-substituted terminal `movePtr` in `WP`. -/
theorem WP_movePtr_val {r r' : Fin L.ptrRegs} {v : Pointer} {x : State M L}
    {Q : State M L → ℕ → Prop} (hv : x.ptr r' = v) (h : Q (x.setPtr r v) 1) :
    WP (.op (.movePtr r r')) x Q :=
  WP_movePtr (by rwa [hv])

/-- Value-substituted terminal `loadData` in `WP`. -/
theorem WP_loadData_val {s : Fin L.dataRegs} {f : Fin L.dataFields} {base : Fin L.ptrRegs}
    {a : ℕ} {v : M.Value} {x : State M L} {Q : State M L → ℕ → Prop}
    (hp : x.ptr base = some a) (ha : a < x.heap.length) (hv : heapData x.heap a f = v)
    (h : Q (x.setData s v) 1) : WP (.op (.loadData s f base)) x Q :=
  WP.op (by rwa [Op.effect_loadData_eq hp ha, hv])

/-- Value-substituted terminal `storeData` in `WP`. -/
theorem WP_storeData_val {f : Fin L.dataFields} {base : Fin L.ptrRegs} {s : Fin L.dataRegs}
    {a : ℕ} {v : M.Value} {x : State M L} {Q : State M L → ℕ → Prop}
    (hp : x.ptr base = some a) (hv : x.data s = v)
    (h : Q { x with heap := setHeapData x.heap a f v } 1) :
    WP (.op (.storeData f base s)) x Q :=
  WP_storeData hp (by rwa [hv])

/-- Terminal `create` in `WP`. -/
theorem WP_create {r : Fin L.ptrRegs} {x : State M L} {Q : State M L → ℕ → Prop}
    (h : Q { x.setPtr r (some x.heap.length) with heap := x.heap ++ [Record.blank] } 1) :
    WP (.op (.create r)) x Q :=
  WP.op h

/-- Helper for `State.modify` preserving records outside the modified address. -/
theorem heap_storePtr_eq {x : State M L} {f : Fin L.ptrFields} {base r : Fin L.ptrRegs} {a : ℕ}
    (hp : x.ptr base = some a) :
    ((Op.storePtr f base r).effect x).heap =
      x.heap.modify a fun n => { n with ptr := Function.update n.ptr f (x.ptr r) } := by
  simp [Op.effect, Op.instr, Instr.effect, State.modify, hp]

/-- Helper for `State.modify` on `storeData`. -/
theorem heap_storeData_eq {x : State M L} {f : Fin L.dataFields} {base : Fin L.ptrRegs}
    {s : Fin L.dataRegs} {a : ℕ} (hp : x.ptr base = some a) :
    ((Op.storeData f base s).effect x).heap =
      x.heap.modify a fun n => { n with data := Function.update n.data f (x.data s) } := by
  simp [Op.effect, Op.instr, Instr.effect, State.modify, hp]

/-- Pointer fields written by an `Op`. -/
@[expose] def opPtrFieldDest : Op M L → Option (Fin L.ptrFields)
  | .storePtr f _ _ => some f
  | _ => none

/-- Whether an `Op` writes any data field of an existing record. -/
@[expose] def opWritesData : Op M L → Bool
  | .storeData _ _ _ => true
  | _ => false

/-- Every `Op` never shrinks `heap.length`. -/
theorem op_length_le (o : Op M L) (x : State M L) : x.heap.length ≤ (o.effect x).heap.length :=
  (Instr.effect_length (i := o.instr) (x := x)).1

/-- Reading a distinct pointer register after `State.setPtr`. -/
@[simp] theorem ptr_setPtr_ne {x : State M L} {r r' : Fin L.ptrRegs} {p : Pointer} (hne : r' ≠ r) :
    (x.setPtr r p).ptr r' = x.ptr r' := by
  simp [State.setPtr, Function.update_of_ne hne]

/-- Reading the updated pointer register after `State.setPtr`. -/
@[simp] theorem ptr_setPtr_self {x : State M L} {r : Fin L.ptrRegs} {p : Pointer} :
    (x.setPtr r p).ptr r = p := by
  simp [State.setPtr]

/-- Every structured execution never shrinks `heap.length`. -/
theorem exec_heap_length_le {c : Code M L} {x y : State M L} {n : ℕ} (h : Exec c x y n) :
    x.heap.length ≤ y.heap.length :=
  Cslib.Program.Exec.invariant_ops (I := instructionSet M L)
    (fun z => x.heap.length ≤ z.heap.length) h
    (fun o _ a _ hab ha => Option.some.inj hab ▸ ha.trans (op_length_le o a)) le_rfl

/-- Every `ExecWithin` never shrinks `heap.length`. -/
theorem execWithin_heap_length_le {c : Code M L} {x y : State M L} {T : ℕ}
    (h : ExecWithin c x y T) : x.heap.length ≤ y.heap.length :=
  let ⟨_, _, he⟩ := h
  exec_heap_length_le he

/-- An `Op` that does not store to pointer field `f` preserves `heapPtr` at every previously
allocated address `a < x.heap.length`. -/
theorem op_heapPtr_keep {o : Op M L} {f : Fin L.ptrFields}
    (hf : opPtrFieldDest o ≠ some f) (x : State M L) {a : ℕ} (ha : a < x.heap.length) :
    heapPtr (o.effect x).heap a f = heapPtr x.heap a f := by
  cases o with
  | null _ | movePtr _ _ | moveData _ _ | op _ _ _ _ => rfl
  | loadPtr _ _ base | loadData _ _ base =>
    simp only [Op.effect, Op.instr, Instr.effect]
    cases x.deref base <;> rfl
  | storePtr f' base r =>
    simp only [opPtrFieldDest, ne_eq, Option.some.injEq] at hf
    cases hp : x.ptr base with
    | none => simp [Op.effect, Op.instr, Instr.effect, State.modify, hp]
    | some b =>
      rw [Op.effect_storePtr_eq hp]
      exact heapPtr_setHeapPtr_ne_field x.heap b a (Ne.symm hf) (x.ptr r)
  | storeData f' base s =>
    cases hp : x.ptr base with
    | none => simp [Op.effect, Op.instr, Instr.effect, State.modify, hp]
    | some b =>
      rw [Op.effect_storeData_eq hp]
      exact heapPtr_setHeapData x.heap b a f' (x.data s) f
  | create r =>
    simpa [Op.effect_create] using heapPtr_append_blank_lt x.heap ha f

/-- Syntactic pointer-field frame theorem: if no op of `c` writes pointer field `f`, every
execution of `c` preserves `heapPtr` on field `f` at every address `a < x.heap.length`. -/
theorem exec_ptrField_keep {c : Code M L} {x y : State M L} {n : ℕ} (h : Exec c x y n)
    {f : Fin L.ptrFields} (hf : ∀ o ∈ c.ops, opPtrFieldDest o ≠ some f)
    {a : ℕ} (ha : a < x.heap.length) :
    heapPtr y.heap a f = heapPtr x.heap a f :=
  (Cslib.Program.Exec.invariant_ops (I := instructionSet M L)
    (fun z => a < z.heap.length ∧ heapPtr z.heap a f = heapPtr x.heap a f) h
    (fun o ho s _ hs ⟨hsa, hsp⟩ => Option.some.inj hs ▸
      ⟨lt_of_lt_of_le hsa (op_length_le o s), (op_heapPtr_keep (hf o ho) s hsa).trans hsp⟩)
    ⟨ha, rfl⟩).2

/-- `ExecWithin` version of `exec_ptrField_keep`. -/
theorem execWithin_ptrField_keep {c : Code M L} {x y : State M L} {T : ℕ}
    (h : ExecWithin c x y T) {f : Fin L.ptrFields}
    (hf : ∀ o ∈ c.ops, opPtrFieldDest o ≠ some f)
    {a : ℕ} (ha : a < x.heap.length) : heapPtr y.heap a f = heapPtr x.heap a f :=
  let ⟨_, _, he⟩ := h
  exec_ptrField_keep he hf ha

/-- Syntactic data-field frame theorem (allocation-tolerant): if no op of `c` executes
`storeData`, every execution of `c` preserves `heapData` at every address `a < x.heap.length`. -/
theorem exec_dataField_keep_old {c : Code M L} {x y : State M L} {n : ℕ} (h : Exec c x y n)
    (hw : ∀ o ∈ c.ops, opWritesData o = false) {a : ℕ} (ha : a < x.heap.length)
    (df : Fin L.dataFields) : heapData y.heap a df = heapData x.heap a df := by
  refine (Cslib.Program.Exec.invariant_ops (I := instructionSet M L)
    (fun z => a < z.heap.length ∧ heapData z.heap a df = heapData x.heap a df) h
    (fun o ho s _ hs ⟨hsa, hsd⟩ => Option.some.inj hs ▸
      ⟨lt_of_lt_of_le hsa (op_length_le o s), ?_⟩)
    ⟨ha, rfl⟩).2
  have hwo := hw o ho
  cases o with
  | null _ | movePtr _ _ | moveData _ _ | op _ _ _ _ => exact hsd
  | loadPtr _ _ base | loadData _ _ base =>
    simp only [Op.effect, Op.instr, Instr.effect]
    cases s.deref base <;> exact hsd
  | storePtr f' base r =>
    cases hp : s.ptr base with
    | none => simpa [Op.effect, Op.instr, Instr.effect, State.modify, hp] using hsd
    | some b =>
      rw [Op.effect_storePtr_eq hp, heapData_setHeapPtr]; exact hsd
  | storeData _ _ _ => simp [opWritesData] at hwo
  | create r =>
    simpa [Op.effect_create, heapData_append_blank_lt s.heap hsa df] using hsd

/-- `ExecWithin` version of `exec_dataField_keep_old`. -/
theorem execWithin_dataField_keep_old {c : Code M L} {x y : State M L} {T : ℕ}
    (h : ExecWithin c x y T) (hw : ∀ o ∈ c.ops, opWritesData o = false)
    {a : ℕ} (ha : a < x.heap.length) (df : Fin L.dataFields) :
    heapData y.heap a df = heapData x.heap a df :=
  let ⟨_, _, he⟩ := h
  exec_dataField_keep_old he hw ha df

/-- Pointer field written by a single `Op`, if any. -/
@[expose] def opPtrFieldWritten : Op M L → Option (Fin L.ptrFields)
  | .storePtr f _ _ => some f
  | _ => none

/-- `storePtr` writes field `f`. -/
@[simp] theorem opPtrFieldWritten_storePtr (f : Fin L.ptrFields) (base r : Fin L.ptrRegs) :
    opPtrFieldWritten (M := M) (L := L) (.storePtr f base r) = some f := rfl

/-- `null` writes no pointer field. -/
@[simp] theorem opPtrFieldWritten_null (r : Fin L.ptrRegs) :
    opPtrFieldWritten (M := M) (L := L) (.null r) = none := rfl

/-- `movePtr` writes no pointer field. -/
@[simp] theorem opPtrFieldWritten_movePtr (r r' : Fin L.ptrRegs) :
    opPtrFieldWritten (M := M) (L := L) (.movePtr r r') = none := rfl

/-- `moveData` writes no pointer field. -/
@[simp] theorem opPtrFieldWritten_moveData (s s' : Fin L.dataRegs) :
    opPtrFieldWritten (M := M) (L := L) (.moveData s s') = none := rfl

/-- `op` writes no pointer field. -/
@[simp] theorem opPtrFieldWritten_op (o : M.Op) (s s₁ s₂ : Fin L.dataRegs) :
    opPtrFieldWritten (M := M) (L := L) (.op o s s₁ s₂) = none := rfl

/-- `loadPtr` writes no pointer field. -/
@[simp] theorem opPtrFieldWritten_loadPtr (r : Fin L.ptrRegs) (f : Fin L.ptrFields)
    (base : Fin L.ptrRegs) :
    opPtrFieldWritten (M := M) (L := L) (.loadPtr r f base) = none := rfl

/-- `loadData` writes no pointer field. -/
@[simp] theorem opPtrFieldWritten_loadData (s : Fin L.dataRegs) (f : Fin L.dataFields)
    (base : Fin L.ptrRegs) :
    opPtrFieldWritten (M := M) (L := L) (.loadData s f base) = none := rfl

/-- `create` writes no pointer field. -/
@[simp] theorem opPtrFieldWritten_create (r : Fin L.ptrRegs) :
    opPtrFieldWritten (M := M) (L := L) (.create r) = none := rfl

/-- `storeData` writes no pointer field. -/
@[simp] theorem opPtrFieldWritten_storeData (f : Fin L.dataFields) (base : Fin L.ptrRegs)
    (s : Fin L.dataRegs) :
    opPtrFieldWritten (M := M) (L := L) (.storeData f base s) = none := rfl

/-- Data field written by a single `Op`, if any. -/
@[expose] def opDataFieldWritten : Op M L → Option (Fin L.dataFields)
  | .storeData f _ _ => some f
  | _ => none

/-- `storeData` writes data field `f`. -/
@[simp] theorem opDataFieldWritten_storeData (f : Fin L.dataFields) (base : Fin L.ptrRegs)
    (s : Fin L.dataRegs) :
    opDataFieldWritten (M := M) (L := L) (.storeData f base s) = some f := rfl

/-- `null` writes no data field. -/
@[simp] theorem opDataFieldWritten_null (r : Fin L.ptrRegs) :
    opDataFieldWritten (M := M) (L := L) (.null r) = none := rfl

/-- `movePtr` writes no data field. -/
@[simp] theorem opDataFieldWritten_movePtr (r r' : Fin L.ptrRegs) :
    opDataFieldWritten (M := M) (L := L) (.movePtr r r') = none := rfl

/-- `moveData` writes no data field. -/
@[simp] theorem opDataFieldWritten_moveData (s s' : Fin L.dataRegs) :
    opDataFieldWritten (M := M) (L := L) (.moveData s s') = none := rfl

/-- `op` writes no data field. -/
@[simp] theorem opDataFieldWritten_op (o : M.Op) (s s₁ s₂ : Fin L.dataRegs) :
    opDataFieldWritten (M := M) (L := L) (.op o s s₁ s₂) = none := rfl

/-- `loadPtr` writes no data field. -/
@[simp] theorem opDataFieldWritten_loadPtr (r : Fin L.ptrRegs) (f : Fin L.ptrFields)
    (base : Fin L.ptrRegs) :
    opDataFieldWritten (M := M) (L := L) (.loadPtr r f base) = none := rfl

/-- `loadData` writes no data field. -/
@[simp] theorem opDataFieldWritten_loadData (s : Fin L.dataRegs) (f : Fin L.dataFields)
    (base : Fin L.ptrRegs) :
    opDataFieldWritten (M := M) (L := L) (.loadData s f base) = none := rfl

/-- `create` writes no data field. -/
@[simp] theorem opDataFieldWritten_create (r : Fin L.ptrRegs) :
    opDataFieldWritten (M := M) (L := L) (.create r) = none := rfl

/-- `storePtr` writes no data field. -/
@[simp] theorem opDataFieldWritten_storePtr (f : Fin L.ptrFields) (base r : Fin L.ptrRegs) :
    opDataFieldWritten (M := M) (L := L) (.storePtr f base r) = none := rfl

/-- All pointer fields written anywhere in structured `Code`. -/
@[expose] def codePtrFieldsWritten (c : Code M L) : List (Fin L.ptrFields) :=
  c.ops.filterMap opPtrFieldWritten

/-- All data fields written anywhere in structured `Code`. -/
@[expose] def codeDataFieldsWritten (c : Code M L) : List (Fin L.dataFields) :=
  c.ops.filterMap opDataFieldWritten

/-- `skip` writes no pointer fields. -/
@[simp] theorem codePtrFieldsWritten_skip :
    codePtrFieldsWritten (Cslib.Program.Code.skip : Code M L) = [] := rfl

/-- Pointer fields written by a single `Op`. -/
@[simp] theorem codePtrFieldsWritten_op (o : Op M L) :
    codePtrFieldsWritten (.op o : Code M L) = (opPtrFieldWritten o).toList := by
  cases h : opPtrFieldWritten o <;> simp [codePtrFieldsWritten, h]

/-- Pointer fields written by sequential composition. -/
@[simp] theorem codePtrFieldsWritten_seq (c₁ c₂ : Code M L) :
    codePtrFieldsWritten (.seq c₁ c₂) =
      codePtrFieldsWritten c₁ ++ codePtrFieldsWritten c₂ := by
  simp [codePtrFieldsWritten, List.filterMap_append]

/-- Pointer fields written by a branch. -/
@[simp] theorem codePtrFieldsWritten_branch (t : Test M L) (c₁ c₂ : Code M L) :
    codePtrFieldsWritten (.branch t c₁ c₂) =
      codePtrFieldsWritten c₁ ++ codePtrFieldsWritten c₂ := by
  simp [codePtrFieldsWritten, List.filterMap_append]

/-- Pointer fields written by a `loop`. -/
@[simp] theorem codePtrFieldsWritten_loop (t : Test M L) (body : Code M L) :
    codePtrFieldsWritten (.loop t body) = codePtrFieldsWritten body := rfl

/-- Pointer fields written by a `loopUntil`. -/
@[simp] theorem codePtrFieldsWritten_loopUntil (t : Test M L) (body : Code M L) :
    codePtrFieldsWritten (.loopUntil t body) = codePtrFieldsWritten body := rfl

/-- `skip` writes no data fields. -/
@[simp] theorem codeDataFieldsWritten_skip :
    codeDataFieldsWritten (Cslib.Program.Code.skip : Code M L) = [] := rfl

/-- Data fields written by a single `Op`. -/
@[simp] theorem codeDataFieldsWritten_op (o : Op M L) :
    codeDataFieldsWritten (.op o : Code M L) = (opDataFieldWritten o).toList := by
  cases h : opDataFieldWritten o <;> simp [codeDataFieldsWritten, h]

/-- Data fields written by sequential composition. -/
@[simp] theorem codeDataFieldsWritten_seq (c₁ c₂ : Code M L) :
    codeDataFieldsWritten (.seq c₁ c₂) =
      codeDataFieldsWritten c₁ ++ codeDataFieldsWritten c₂ := by
  simp [codeDataFieldsWritten, List.filterMap_append]

/-- Data fields written by a branch. -/
@[simp] theorem codeDataFieldsWritten_branch (t : Test M L) (c₁ c₂ : Code M L) :
    codeDataFieldsWritten (.branch t c₁ c₂) =
      codeDataFieldsWritten c₁ ++ codeDataFieldsWritten c₂ := by
  simp [codeDataFieldsWritten, List.filterMap_append]

/-- Data fields written by a `loop`. -/
@[simp] theorem codeDataFieldsWritten_loop (t : Test M L) (body : Code M L) :
    codeDataFieldsWritten (.loop t body) = codeDataFieldsWritten body := rfl

/-- Data fields written by a `loopUntil`. -/
@[simp] theorem codeDataFieldsWritten_loopUntil (t : Test M L) (body : Code M L) :
    codeDataFieldsWritten (.loopUntil t body) = codeDataFieldsWritten body := rfl

private theorem op_effect_frame (o : Op M L) (x : State M L) :
    x.heap.length ≤ (o.effect x).heap.length ∧
    (∀ f, opPtrFieldWritten o ≠ some f → ∀ b < x.heap.length,
      heapPtr (o.effect x).heap b f = heapPtr x.heap b f) ∧
    (∀ df, opDataFieldWritten o ≠ some df → ∀ b < x.heap.length,
      heapData (o.effect x).heap b df = heapData x.heap b df) := by
  cases o with
  | null r => simp [Op.effect_null]
  | movePtr r r' => simp [Op.effect_movePtr]
  | moveData s s' => simp [Op.effect_moveData]
  | op o s s₁ s₂ => simp [Op.effect_op]
  | loadPtr r f base => rw [Op.effect_loadPtr]; cases x.deref base <;> simp
  | loadData s f base => rw [Op.effect_loadData]; cases x.deref base <;> simp
  | create r =>
    rw [Op.effect_create]
    exact ⟨by simp, fun f _ b hb => heapPtr_append_blank_lt x.heap hb f,
      fun df _ b hb => heapData_append_blank_lt x.heap hb df⟩
  | storePtr f base r =>
    cases hp : x.ptr base with
    | none =>
      have heq : (Op.storePtr f base r).effect x = x := by
        simp [Op.effect_storePtr, State.modify, hp]
      rw [heq]; exact ⟨le_rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
    | some a =>
      rw [Op.effect_storePtr_eq hp]
      refine ⟨by simp, fun f' hf' b _ => ?_, fun df _ b _ => ?_⟩
      · have hne : f' ≠ f := fun heq => hf' (by simp [heq])
        exact heapPtr_setHeapPtr_ne_field x.heap a b hne (x.ptr r)
      · exact heapData_setHeapPtr x.heap a b f (x.ptr r) df
  | storeData df base s =>
    cases hp : x.ptr base with
    | none =>
      have heq : (Op.storeData df base s).effect x = x := by
        simp [Op.effect_storeData, State.modify, hp]
      rw [heq]; exact ⟨le_rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
    | some a =>
      rw [Op.effect_storeData_eq hp]
      refine ⟨by simp, fun f _ b _ => ?_, fun df' hdf' b _ => ?_⟩
      · exact heapPtr_setHeapData x.heap a b df (x.data s) f
      · have hne : df' ≠ df := fun heq => hdf' (by simp [heq])
        by_cases hba : b = a
        · subst hba
          cases hg : x.heap[b]? with
          | none => simp [setHeapData, heapData, hg]
          | some rec => simp [setHeapData, heapData, hg, hne]
        · exact heapData_modify_ne x.heap (Ne.symm hba) _ df'

/-- Any `WP` derivation preserves `x.heap.length ≤ y.heap.length`. -/
theorem wp_heap_length_le {c : Code M L} {x : State M L} {Q : State M L → ℕ → Prop}
    (h : WP c x Q) : WP c x fun y t => Q y t ∧ x.heap.length ≤ y.heap.length := by
  obtain ⟨y, n, hrun, hq⟩ := h
  refine ⟨y, n, hrun, hq, ?_⟩
  exact Cslib.Program.Exec.invariant (I := instructionSet M L)
    (fun z => x.heap.length ≤ z.heap.length)
    (fun o a _ hab ha => Option.some.inj hab ▸ le_trans ha (op_effect_frame o a).1) hrun le_rfl

/-- Any `WP` derivation preserves every pointer field `f ∉ codePtrFieldsWritten c` on all
pre-existing heap addresses. -/
theorem wp_ptrField_keep {c : Code M L} {x : State M L} {Q : State M L → ℕ → Prop}
    (h : WP c x Q) {f : Fin L.ptrFields} (hf : f ∉ codePtrFieldsWritten c) :
    WP c x fun y t => Q y t ∧ ∀ b < x.heap.length, heapPtr y.heap b f = heapPtr x.heap b f := by
  obtain ⟨y, n, hrun, hq⟩ := h
  refine ⟨y, n, hrun, hq, ?_⟩
  have hinv := Cslib.Program.Exec.invariant_ops (I := instructionSet M L)
    (fun z => x.heap.length ≤ z.heap.length ∧
      ∀ b < x.heap.length, heapPtr z.heap b f = heapPtr x.heap b f)
    hrun
    (fun o ho a _ hab ⟨hlen, hptr⟩ => by
      have hne : opPtrFieldWritten o ≠ some f := fun hEq =>
        hf (List.mem_filterMap.mpr ⟨o, ho, hEq⟩)
      have hz := Option.some.inj hab
      subst hz
      exact ⟨le_trans hlen (op_effect_frame o a).1, fun b hb =>
        ((op_effect_frame o a).2.1 f hne b (lt_of_lt_of_le hb hlen)).trans (hptr b hb)⟩)
    ⟨le_rfl, fun _ _ => rfl⟩
  exact hinv.2

/-- Any `WP` derivation preserves every data field `df ∉ codeDataFieldsWritten c` on all
pre-existing heap addresses. -/
theorem wp_dataField_keep {c : Code M L} {x : State M L} {Q : State M L → ℕ → Prop}
    (h : WP c x Q) {df : Fin L.dataFields} (hdf : df ∉ codeDataFieldsWritten c) :
    WP c x fun y t => Q y t ∧ ∀ b < x.heap.length, heapData y.heap b df = heapData x.heap b df := by
  obtain ⟨y, n, hrun, hq⟩ := h
  refine ⟨y, n, hrun, hq, ?_⟩
  have hinv := Cslib.Program.Exec.invariant_ops (I := instructionSet M L)
    (fun z => x.heap.length ≤ z.heap.length ∧
      ∀ b < x.heap.length, heapData z.heap b df = heapData x.heap b df)
    hrun
    (fun o ho a _ hab ⟨hlen, hdata⟩ => by
      have hne : opDataFieldWritten o ≠ some df := fun hEq =>
        hdf (List.mem_filterMap.mpr ⟨o, ho, hEq⟩)
      have hz := Option.some.inj hab
      subst hz
      exact ⟨le_trans hlen (op_effect_frame o a).1, fun b hb =>
        ((op_effect_frame o a).2.2 df hne b (lt_of_lt_of_le hb hlen)).trans (hdata b hb)⟩)
    ⟨le_rfl, fun _ _ => rfl⟩
  exact hinv.2

/-- Any `WP` derivation preserves every pointer register `r ∉ c.ptrDests`. -/
theorem wp_ptrReg_keep {c : Code M L} {x : State M L} {Q : State M L → ℕ → Prop}
    (h : WP c x Q) {r : Fin L.ptrRegs} (hr : r ∉ c.ptrDests) :
    WP c x fun y t => Q y t ∧ y.ptr r = x.ptr r := by
  obtain ⟨y, n, hrun, hq⟩ := h
  exact ⟨y, n, hrun, hq, ExecWithin.ptr_keep hrun.within c.ptrDests (fun _ ha => ha) hr⟩

/-- Any `WP` derivation preserves every data register `s ∉ c.dataDests`. -/
theorem wp_dataReg_keep {c : Code M L} {x : State M L} {Q : State M L → ℕ → Prop}
    (h : WP c x Q) {s : Fin L.dataRegs} (hs : s ∉ c.dataDests) :
    WP c x fun y t => Q y t ∧ y.data s = x.data s := by
  obtain ⟨y, n, hrun, hq⟩ := h
  exact ⟨y, n, hrun, hq, ExecWithin.data_keep hrun.within c.dataDests (fun _ ha => ha) hs⟩

/-- `repeatCode n c` only writes pointer fields in `codePtrFieldsWritten c`. -/
theorem mem_codePtrFieldsWritten_repeatCode {c : Code M L} {f : Fin L.ptrFields} :
    ∀ n, f ∈ codePtrFieldsWritten (repeatCode n c) → f ∈ codePtrFieldsWritten c
  | 0, h => by simp [repeatCode, codePtrFieldsWritten] at h
  | n + 1, h => by
    simp only [repeatCode, codePtrFieldsWritten, Cslib.Program.Code.ops, List.filterMap_append,
      List.mem_append] at h
    exact h.elim id (mem_codePtrFieldsWritten_repeatCode n)

/-- `repeatCode n c` only writes pointer registers in `c.ptrDests`. -/
theorem mem_ptrDests_repeatCode {c : Code M L} {r : Fin L.ptrRegs} :
    ∀ n, r ∈ (repeatCode n c).ptrDests → r ∈ c.ptrDests
  | 0, h => by simp [repeatCode, Code.ptrDests_skip] at h
  | n + 1, h => by
    simp only [repeatCode, Code.ptrDests_seq, List.mem_append] at h
    exact h.elim id (mem_ptrDests_repeatCode n)

end HeapLemmas

/-! ### Abstract Heap & Working-Set Age (Definitions 1 & 2, `main.tex:208-240`) -/

/-- Mathematical state of a heap storing labeled data nodes with values in a linearly ordered
universe `α` (Definition 1, `main.tex:208-219`), together with push-history metadata defining
each element's age `Γ(x_j)` (Definition 2, `main.tex:238-240`). -/
@[ext] structure AbstractHeap (α : Type*) where
  /-- Set of currently live data-node identifiers (handles). -/
  live : Finset ℕ
  /-- Current key stored at each live data node (`none` if absent). -/
  key : ℕ → Option α
  /-- Total number of `Push` operations performed since `MakeHeap`. -/
  pushCount : ℕ
  /-- The 1-indexed push timestamp at which each handle was inserted (`0` if never pushed). -/
  birth : ℕ → ℕ
  /-- Next fresh handle identifier to allocate on `Push`. -/
  nextHandle : ℕ
  /-- Live handles are strictly below `nextHandle`. -/
  live_lt : ∀ x ∈ live, x < nextHandle
  /-- `key x` is `some _` iff `x ∈ live`. -/
  key_isSome_iff : ∀ x, (key x).isSome ↔ x ∈ live
  /-- Every live handle has `1 ≤ birth x ≤ pushCount`. -/
  birth_bounds : ∀ x ∈ live, 1 ≤ birth x ∧ birth x ≤ pushCount

namespace AbstractHeap

variable {α : Type*}

/-- The empty heap created by `MakeHeap`. -/
@[expose, simps] def empty : AbstractHeap α where
  live := ∅
  key _ := none
  pushCount := 0
  birth _ := 0
  nextHandle := 0
  live_lt _ h := (Finset.notMem_empty _ h).elim
  key_isSome_iff x := by simp
  birth_bounds _ h := (Finset.notMem_empty _ h).elim

/-- Current number of data nodes `n` stored in the heap. -/
@[expose] def size (H : AbstractHeap α) : ℕ := H.live.card

/-- The size of a heap equals the cardinality of its live handle set. -/
theorem size_eq_card (H : AbstractHeap α) : H.size = H.live.card := rfl

/-- **Element age `Γ(x_j)`** (Definition 2, `main.tex:238-240`): the number of elements that
were pushed onto the heap after `x_j`, including `x_j` itself.
For a live node `x ∈ H.live`, `age H x = H.pushCount - H.birth x + 1`. -/
@[expose] def age (H : AbstractHeap α) (x : ℕ) : ℕ :=
  if x ∈ H.live then H.pushCount - H.birth x + 1 else 0

/-- Age of a live element `x ∈ H.live`. -/
theorem age_of_mem (H : AbstractHeap α) {x : ℕ} (hx : x ∈ H.live) :
    H.age x = H.pushCount - H.birth x + 1 := by
  simp [age, hx]

/-- Age of a non-live handle `x ∉ H.live` is `0`. -/
theorem age_of_notMem (H : AbstractHeap α) {x : ℕ} (hx : x ∉ H.live) : H.age x = 0 := by
  simp [age, hx]

/-- Every live element has positive age `Γ(x) ≥ 1`. -/
theorem age_pos (H : AbstractHeap α) {x : ℕ} (hx : x ∈ H.live) : 1 ≤ H.age x := by
  simp [age, hx]

/-- Push a new data node with value `v` onto `H`, allocating handle `H.nextHandle`. -/
@[expose, simps] def push (H : AbstractHeap α) (v : α) : AbstractHeap α where
  live := insert H.nextHandle H.live
  key := Function.update H.key H.nextHandle (some v)
  pushCount := H.pushCount + 1
  birth := Function.update H.birth H.nextHandle (H.pushCount + 1)
  nextHandle := H.nextHandle + 1
  live_lt x hx := by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · omega
    · have := H.live_lt x hx'; omega
  key_isSome_iff x := by
    by_cases h : x = H.nextHandle
    · subst h; simp
    · simp [H.key_isSome_iff, h]
  birth_bounds x hx := by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · simp
    · have hne : x ≠ H.nextHandle := Nat.ne_of_lt (H.live_lt x hx')
      have hb := H.birth_bounds x hx'
      simp only [Function.update_of_ne hne]
      omega

/-- A newly pushed element has age `1`. -/
theorem age_push_self (H : AbstractHeap α) (v : α) :
    (H.push v).age H.nextHandle = 1 := by
  simp [age, push]

/-- Pushing a new element increments the age of every previously live element by `1`. -/
theorem age_push_old (H : AbstractHeap α) (v : α) {x : ℕ} (hx : x ∈ H.live) :
    (H.push v).age x = H.age x + 1 := by
  have hne : x ≠ H.nextHandle := Nat.ne_of_lt (H.live_lt x hx)
  have hb := H.birth_bounds x hx
  simp only [age, push, Finset.mem_insert_of_mem hx, ↓reduceIte, hx, Function.update_of_ne hne]
  omega

/-- The key value of a live handle, totalized to `⊤` for absent handles. -/
@[expose] def keyWithTop (H : AbstractHeap α) (x : ℕ) : WithTop α :=
  match H.key x with
  | none => ⊤
  | some v => (v : WithTop α)

/-- Minimum key value predicate (for `Peek` and `Pop`): `v` is the minimum value on `H` iff
some live node has key `v` and every live node has key `≥ v`. -/
@[expose] def IsMinVal [LinearOrder α] (H : AbstractHeap α) (res : WithTop α) : Prop :=
  match res with
  | ⊤ => H.live = ∅
  | (v : α) => (∃ x ∈ H.live, H.key x = some v) ∧
      ∀ y ∈ H.live, ∀ w, H.key y = some w → v ≤ w

/-- Minimum element predicate for `Pop`: handle `x` is live with key `v`, and every live
element has key `≥ v`. -/
@[expose] def IsMinNode [LinearOrder α] (H : AbstractHeap α) (x : ℕ) (v : α) : Prop :=
  x ∈ H.live ∧ H.key x = some v ∧ ∀ y ∈ H.live, ∀ w, H.key y = some w → v ≤ w

/-- Characterization of `AbstractHeap.IsMinNode`. -/
theorem isMinNode_iff [LinearOrder α] {H : AbstractHeap α} {x : ℕ} {v : α} :
    H.IsMinNode x v ↔
      x ∈ H.live ∧ H.key x = some v ∧ ∀ y ∈ H.live, ∀ w, H.key y = some w → v ≤ w :=
  Iff.rfl

/-- Remove handle `x` from `H` (used by `Pop`). -/
@[expose, simps] def erase (H : AbstractHeap α) (x : ℕ) : AbstractHeap α where
  live := H.live.erase x
  key := Function.update H.key x none
  pushCount := H.pushCount
  birth := H.birth
  nextHandle := H.nextHandle
  live_lt y hy := H.live_lt y (Finset.mem_of_mem_erase hy)
  key_isSome_iff y := by
    by_cases h : y = x
    · subst h; simp
    · simp [H.key_isSome_iff, h]
  birth_bounds y hy := H.birth_bounds y (Finset.mem_of_mem_erase hy)

/-- Removing an element preserves the age of every other live element. -/
theorem age_erase_of_ne (H : AbstractHeap α) {x y : ℕ} (hne : y ≠ x) :
    (H.erase x).age y = H.age y := by
  simp [age, erase, hne]

/-- Decrease the key of a live handle `x` to `v`. -/
@[expose, simps] def decreaseKey (H : AbstractHeap α) (x : ℕ) (hx : x ∈ H.live) (v : α)
  : AbstractHeap α where
  live := H.live
  key := Function.update H.key x (some v)
  pushCount := H.pushCount
  birth := H.birth
  nextHandle := H.nextHandle
  live_lt := H.live_lt
  key_isSome_iff y := by
    by_cases h : y = x
    · subst h; simp [hx]
    · simp [Function.update_of_ne h, H.key_isSome_iff]
  birth_bounds := H.birth_bounds

/-- Decreasing a key preserves every element's age. -/
theorem age_decreaseKey (H : AbstractHeap α) {x : ℕ} (hx : x ∈ H.live) (v : α) (y : ℕ) :
    (H.decreaseKey x hx v).age y = H.age y := by
  rfl

/-- Optional `Meld` of two disjoint heaps (Definition 1, `main.tex:217`).
Given two heaps with disjoint live handle sets, produces a heap containing their union. -/
@[expose] def meld (H₁ H₂ : AbstractHeap α) : AbstractHeap α where
  live := H₁.live ∪ H₂.live
  key x := if x ∈ H₁.live then H₁.key x else H₂.key x
  pushCount := max H₁.pushCount H₂.pushCount
  birth x := if x ∈ H₁.live then H₁.birth x else H₂.birth x
  nextHandle := max H₁.nextHandle H₂.nextHandle
  live_lt x hx := by
    rcases Finset.mem_union.mp hx with h1 | h2
    · exact lt_of_lt_of_le (H₁.live_lt x h1) (le_max_left _ _)
    · exact lt_of_lt_of_le (H₂.live_lt x h2) (le_max_right _ _)
  key_isSome_iff x := by
    by_cases h1 : x ∈ H₁.live
    · simp [h1, (H₁.key_isSome_iff x).mpr h1]
    · simp [h1, H₂.key_isSome_iff]
  birth_bounds x hx := by
    by_cases h1 : x ∈ H₁.live
    · have hb := H₁.birth_bounds x h1
      simp only [h1, ↓reduceIte]
      exact ⟨hb.1, hb.2.trans (le_max_left _ _)⟩
    · have h2 : x ∈ H₂.live := (Finset.mem_union.mp hx).resolve_left h1
      have hb := H₂.birth_bounds x h2
      simp only [h1, ↓reduceIte]
      exact ⟨hb.1, hb.2.trans (le_max_right _ _)⟩

/-- Melding two disjoint heaps sums their sizes. -/
theorem size_meld {H₁ H₂ : AbstractHeap α} (hdisj : Disjoint H₁.live H₂.live) :
    (H₁.meld H₂).size = H₁.size + H₂.size :=
  Finset.card_union_of_disjoint hdisj

end AbstractHeap

/-! ### State-Transition Specification for Heaps (Definition 1) -/

/-- Operations of a heap data structure over linearly ordered keys `α`
(Definition 1, `main.tex:208-219`). -/
inductive HeapOp (α : Type) where
  /-- Create a new empty heap. -/
  | makeHeap
  /-- Push a new data node with value `v`, returning its handle. -/
  | push (v : α)
  /-- Return the minimum key value (`⊤` if empty). -/
  | peek
  /-- Remove and return a minimum-key `(handle, value)` pair (`none` if empty). -/
  | pop
  /-- Decrease the key of live data node `x` to `v`. -/
  | decreaseKey (x : ℕ) (v : α)

/-- Result type of each heap operation. -/
@[expose] def HeapOp.Result {α : Type} : HeapOp α → Type
  | .makeHeap => Unit
  | .push _ => ℕ
  | .peek => WithTop α
  | .pop => Option (ℕ × α)
  | .decreaseKey _ _ => Unit

/-- Relational `Cslib.DataStructure.StateTransitionSpec` for a heap over `[LinearOrder α]`
(Definition 1, `main.tex:208-219`). Equal-key ties in `Pop` may return any minimum node. -/
@[expose] def heapSpec (α : Type) [LinearOrder α] : StateTransitionSpec where
  State := AbstractHeap α
  Op := HeapOp α
  Result := HeapOp.Result
  valid H
    | .makeHeap => True
    | .push _ => True
    | .peek => True
    | .pop => True
    | .decreaseKey x v => ∃ cur, H.key x = some cur ∧ v ≤ cur
  step H
    | .makeHeap, H', _ => H' = AbstractHeap.empty
    | .push v, H', h => H' = H.push v ∧ h = H.nextHandle
    | .peek, H', res => H' = H ∧ H.IsMinVal res
    | .pop, H', res =>
        match res with
        | none => H.live = ∅ ∧ H' = H
        | some (x, v) => H.IsMinNode x v ∧ H' = H.erase x
    | .decreaseKey x v, H', _ =>
        ∃ hx : x ∈ H.live, H' = H.decreaseKey x hx v

/-- Whether a heap operation is one of the worst-case operations (`MakeHeap`, `Peek`, `Pop`)
that must build zero amortized potential (`main.tex:259`, `main.tex:552`). -/
@[expose] def HeapOp.isWorstCase {α : Type} : HeapOp α → Bool
  | .makeHeap | .peek | .pop => true
  | .push _ | .decreaseKey _ _ => false

/-- `MakeHeap` is a worst-case operation. -/
@[simp] theorem HeapOp.isWorstCase_makeHeap {α : Type} :
    (HeapOp.makeHeap (α := α)).isWorstCase = true := rfl

/-- `Push` is an amortized operation. -/
@[simp] theorem HeapOp.isWorstCase_push {α : Type} (v : α) :
    (HeapOp.push v).isWorstCase = false := rfl

/-- `Peek` is a worst-case operation. -/
@[simp] theorem HeapOp.isWorstCase_peek {α : Type} :
    (HeapOp.peek (α := α)).isWorstCase = true := rfl

/-- `Pop` is a worst-case operation. -/
@[simp] theorem HeapOp.isWorstCase_pop {α : Type} :
    (HeapOp.pop (α := α)).isWorstCase = true := rfl

/-- `DecreaseKey` is an amortized operation. -/
@[simp] theorem HeapOp.isWorstCase_decreaseKey {α : Type} (x : ℕ) (v : α) :
    (HeapOp.decreaseKey x v).isWorstCase = false := rfl

/-! ### Zero-potential worst-case + amortized resource certificate -/

/-- A strengthened amortized certificate matching `main.tex:259` & `main.tex:552`:
* Every operation satisfies the potential inequality `cost + Φ' ≤ charge + Φ`.
* Every designated worst-case operation (`isWC op = true`) additionally satisfies the
  standalone worst-case bound `cost ≤ charge` AND builds zero potential (`Φ' ≤ Φ`). -/
structure ZeroPotentialAmortized {D : StateTransitionSpec} {C Trace : Type}
    {exec : Execution D C Trace} (R : StateTransitionImpl D exec)
    (weight : Trace → ℕ) (potential : D.State → C → ℕ)
    (isWC : D.Op → Bool) (charge : D.State → (o : D.Op) → D.Result o → ℕ) : Prop where
  /-- Every operation preserves representation, respects the spec, satisfies the amortized
  potential bound, and if `isWC o = true` satisfies `weight trace ≤ charge` and `Φ' ≤ Φ`. -/
  step : ∀ {s c o a c' trace}, R.rep s c → D.valid s o → exec c o a c' trace →
    ∃ s', D.step s o s' a ∧ R.rep s' c' ∧
      weight trace + potential s' c' ≤ charge s o a + potential s c ∧
      (isWC o = true → weight trace ≤ charge s o a ∧ potential s' c' ≤ potential s c)

/-- Every `ZeroPotentialAmortized` certificate whose charge depends only on `(s, o)` induces
a standard `Cslib.DataStructure.Amortized` certificate. -/
theorem ZeroPotentialAmortized.toAmortized {D : StateTransitionSpec} {C Trace : Type}
    {exec : Execution D C Trace} {R : StateTransitionImpl D exec}
    {weight : Trace → ℕ} {potential : D.State → C → ℕ}
    {isWC : D.Op → Bool} {charge : D.State → D.Op → ℕ}
    (Z : ZeroPotentialAmortized R weight potential isWC (fun s o _ => charge s o)) :
    Amortized R weight potential charge where
  step hr hv he := by
    obtain ⟨s', hstep, hr', ham, _⟩ := Z.step hr hv he
    exact ⟨s', hstep, hr', ham⟩

/-- Telescoping bound along any demonically admissible execution for outcome-dependent charges
(such as `Pop` returning element `x_j` with charge `O(1 + log Γ(x_j))`). -/
theorem ZeroPotentialAmortized.demonic {D : StateTransitionSpec} {C Trace : Type}
    {exec : Execution D C Trace} {R : StateTransitionImpl D exec}
    {weight : Trace → ℕ} {potential : D.State → C → ℕ}
    {isWC : D.Op → Bool} {charge : D.State → (o : D.Op) → D.Result o → ℕ}
    (Z : ZeroPotentialAmortized R weight potential isWC charge)
    {β : Type} {p : D.Client β} {s : D.State} {c c' : C} {a : β} {traces : List Trace}
    (hr : R.rep s c) (hv : D.DemonicValid s p) (he : Executes exec p c a c' traces) :
    ∃ s' tr, D.ClientRun s p a s' tr ∧ R.rep s' c' ∧
      traces.length = tr.length ∧
      total weight traces + potential s' c' ≤
        (List.zipWith (fun step sPrev => charge sPrev step.op step.result)
          tr (s :: tr.map (·.nextState))).sum + potential s c := by
  induction he generalizing s with
  | pure a c =>
    exact ⟨s, [], .pure s a, hr, rfl, le_rfl⟩
  | @call o k c res c₁ trace b c₂ traces ho hes ih =>
    obtain ⟨hv_o, hv_k⟩ := (D.demonicValid_liftBind_iff s o k).mp hv
    obtain ⟨s₁, hstep, hr₁, hpot₁, _⟩ := Z.step hr hv_o ho
    obtain ⟨s₂, tr, hrun, hr₂, hlen, hpot₂⟩ := ih hr₁ (hv_k s₁ res hstep)
    refine ⟨s₂, ⟨o, res, s₁⟩ :: tr, .liftBind o k res hv_o hstep hrun, hr₂,
      congrArg (· + 1) hlen, ?_⟩
    simp only [total_cons, List.map_cons, List.zipWith_cons_cons, List.sum_cons]
    omega

end Papers.arxiv_2604_24134
