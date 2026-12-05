module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rosemary U. Adejoh, Andreas Jakoby, Sneha
   Mohanty, Christian Schindelhauer, "The 2D Ray Tracing Problem using ABCD Lenses and Mirrors
   is Turing Complete", arXiv:2606.24218, https://arxiv.org/abs/2606.24218. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.TuringMachine.Tape
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for 2D ABCD Ray Tracing Turing Completeness

This module defines the four mathematical models studied in Adejoh, Jakoby, Mohanty, and
Schindelhauer (`arXiv:2606.24218`):

1. One-tape alternating quadruple-form Reversible Turing Machines (`QuadRTM`) over the canonical
   Mathlib two-way tape `Turing.Tape RTMSymbol` (Definition 4, `05-2LRFC-Completeness.tex:8-33`),
   together with the base-4 rational tape encoding `encodeTape`.
2. Two-Variable Linear Reversible Flowcharts (`TwoLRFC`, Definition 2,
   `04-TuringCompleteSystem.tex:41-52`) and Reduced Two-Variable Linear Reversible Flowcharts
   (`Red2LRFC`, Definition 3, `04-TuringCompleteSystem.tex:68-79`).
3. Geometric 2D paraxial ray tracing systems with thin lenses (`T_f`) and 45-degree plane mirrors
   (`GridRaySystem2D`, Definition 1, `03-Problemdefinition.tex:13-15` and Section 6.2,
   `062-LensScape.tex:5-83`).
-/

namespace Papers.arxiv_2606_24218

public section

/-! ## Section 1: Reversible Turing Machines in Quadruple Form -/

/-- The ternary tape alphabet `Σ = {0, 1, β}` of a reversible Turing machine, with blank symbol
`β` as default (`05-2LRFC-Completeness.tex:11`). -/
inductive RTMSymbol : Type
  | zero
  | one
  | blank
  deriving DecidableEq, Repr

instance : Inhabited RTMSymbol := ⟨.blank⟩

instance : Fintype RTMSymbol where
  elems := {.zero, .one, .blank}
  complete s := by cases s <;> simp

/-- Base-4 digit encoding `v(0) = 0`, `v(1) = 1`, `v(β) = 2`
(`05-2LRFC-Completeness.tex:56`). -/
@[expose] def RTMSymbol.val : RTMSymbol → ℕ
  | .zero => 0
  | .one => 1
  | .blank => 2

@[simp] lemma RTMSymbol.val_zero : RTMSymbol.zero.val = 0 := by rfl
@[simp] lemma RTMSymbol.val_one : RTMSymbol.one.val = 1 := by rfl
@[simp] lemma RTMSymbol.val_blank : RTMSymbol.blank.val = 2 := by rfl

/-- Head movement directions `d ∈ {-1, 0, +1}` (`05-2LRFC-Completeness.tex:19`). -/
inductive RTMDir : Type
  | left
  | stay
  | right
  deriving DecidableEq, Repr

/-- Opposite head movement direction for reversing a head-moving transition. -/
@[expose] def RTMDir.opp : RTMDir → RTMDir
  | .left => .right
  | .stay => .stay
  | .right => .left

/-- Apply a head movement direction to a Mathlib `Turing.Tape`. -/
def RTMDir.applyTape (d : RTMDir) (T : Turing.Tape RTMSymbol) : Turing.Tape RTMSymbol :=
  match d with
  | .left => T.move Turing.Dir.left
  | .stay => T
  | .right => T.move Turing.Dir.right

@[simp] lemma RTMDir.applyTape_left (T : Turing.Tape RTMSymbol) :
    RTMDir.left.applyTape T = T.move Turing.Dir.left := by rfl

@[simp] lemma RTMDir.applyTape_stay (T : Turing.Tape RTMSymbol) :
    RTMDir.stay.applyTape T = T := by rfl

@[simp] lemma RTMDir.applyTape_right (T : Turing.Tape RTMSymbol) :
    RTMDir.right.applyTape T = T.move Turing.Dir.right := by rfl

lemma RTMDir.applyTape_opp_cancel (d : RTMDir) (T : Turing.Tape RTMSymbol) :
    d.opp.applyTape (d.applyTape T) = T := by
  cases d <;> simp [applyTape, opp]

/-- A quadruple transition of a reversible Turing machine: either a computing transition
`[p, x, z, q]` or a head-moving transition `[p, □, d, q]` (`05-2LRFC-Completeness.tex:14-20`). -/
inductive RTMTrans (Q : Type*) : Type _
  | comp (p : Q) (read write : RTMSymbol) (q : Q)
  | move (p : Q) (dir : RTMDir) (q : Q)
  deriving DecidableEq, Repr

/-- Source state of an RTM transition. -/
@[expose] def RTMTrans.src {Q : Type*} : RTMTrans Q → Q
  | .comp p _ _ _ => p
  | .move p _ _ => p

/-- Target state of an RTM transition. -/
@[expose] def RTMTrans.dst {Q : Type*} : RTMTrans Q → Q
  | .comp _ _ _ q => q
  | .move _ _ q => q

/-- One-tape alternating reversible Turing machine in quadruple form
(Definition 4, `05-2LRFC-Completeness.tex:8-33`). -/
@[ext] structure QuadRTM (Q : Type*) where
  /-- Initial state `q₀`. -/
  q0 : Q
  /-- Final (halting) state `q_f`. -/
  qf : Q
  /-- Partition of states into computing (`true`) and head-moving (`false`) states. -/
  isCompState : Q → Bool
  /-- Finite transition relation `δ` as a duplicate-free list of quadruples. -/
  rules : List (RTMTrans Q)
  /-- Transition list has no duplicate quadruples. -/
  nodup : rules.Nodup
  /-- Computing transitions go from computing to head-moving states and vice versa. -/
  alternating : ∀ r ∈ rules, match r with
    | .comp p _ _ q => isCompState p = true ∧ isCompState q = false
    | .move p _ q => isCompState p = false ∧ isCompState q = true
  /-- Forward determinism: distinct rules from the same state must be computing rules with
  distinct read symbols. -/
  forwardDet : ∀ r₁ ∈ rules, ∀ r₂ ∈ rules, r₁ ≠ r₂ → r₁.src = r₂.src →
    ∃ p x₁ z₁ q₁ x₂ z₂ q₂, r₁ = .comp p x₁ z₁ q₁ ∧ r₂ = .comp p x₂ z₂ q₂ ∧ x₁ ≠ x₂
  /-- Backward determinism: distinct rules into the same state must be computing rules with
  distinct written symbols. -/
  backwardDet : ∀ r₁ ∈ rules, ∀ r₂ ∈ rules, r₁ ≠ r₂ → r₁.dst = r₂.dst →
    ∃ p₁ x₁ z₁ q p₂ x₂ z₂, r₁ = .comp p₁ x₁ z₁ q ∧ r₂ = .comp p₂ x₂ z₂ q ∧ z₁ ≠ z₂
  /-- The final state `q_f` has no outgoing transitions. -/
  halt_no_out : ∀ r ∈ rules, r.src ≠ qf
  /-- Start and halt states are distinct. -/
  start_ne_halt : q0 ≠ qf

/-- Instantaneous configuration `(state, tape)` of a `QuadRTM`. -/
abbrev RTMConfig (Q : Type*) := Q × Turing.Tape RTMSymbol

/-- Check whether a single quadruple transition fires on configuration `c`. -/
def RTMTrans.applyConfig {Q : Type*} [DecidableEq Q] (r : RTMTrans Q) (c : RTMConfig Q) :
    Option (RTMConfig Q) :=
  match r with
  | .comp p x z q => if c.1 = p ∧ c.2.head = x then some (q, c.2.write z) else none
  | .move p d q => if c.1 = p then some (q, d.applyTape c.2) else none

@[simp] lemma RTMTrans.applyConfig_comp {Q : Type*} [DecidableEq Q]
    (p q : Q) (x z : RTMSymbol) (c : RTMConfig Q) :
    (RTMTrans.comp p x z q).applyConfig c =
      if c.1 = p ∧ c.2.head = x then some (q, c.2.write z) else none := by rfl

@[simp] lemma RTMTrans.applyConfig_move {Q : Type*} [DecidableEq Q]
    (p q : Q) (d : RTMDir) (c : RTMConfig Q) :
    (RTMTrans.move p d q).applyConfig c =
      if c.1 = p then some (q, d.applyTape c.2) else none := by rfl

/-- Check whether the inverse of a quadruple transition fires backward on configuration `c`. -/
def RTMTrans.applyConfigBack {Q : Type*} [DecidableEq Q] (r : RTMTrans Q) (c : RTMConfig Q) :
    Option (RTMConfig Q) :=
  match r with
  | .comp p x z q => if c.1 = q ∧ c.2.head = z then some (p, c.2.write x) else none
  | .move p d q => if c.1 = q then some (p, d.opp.applyTape c.2) else none

@[simp] lemma RTMTrans.applyConfigBack_comp {Q : Type*} [DecidableEq Q]
    (p q : Q) (x z : RTMSymbol) (c : RTMConfig Q) :
    (RTMTrans.comp p x z q).applyConfigBack c =
      if c.1 = q ∧ c.2.head = z then some (p, c.2.write x) else none := by rfl

@[simp] lemma RTMTrans.applyConfigBack_move {Q : Type*} [DecidableEq Q]
    (p q : Q) (d : RTMDir) (c : RTMConfig Q) :
    (RTMTrans.move p d q).applyConfigBack c =
      if c.1 = q then some (p, d.opp.applyTape c.2) else none := by rfl

/-- Single forward step of a `QuadRTM`. -/
def QuadRTM.step {Q : Type*} [DecidableEq Q] (M : QuadRTM Q) (c : RTMConfig Q) :
    Option (RTMConfig Q) :=
  M.rules.findSome? (fun r => r.applyConfig c)

lemma QuadRTM.step_eq_findSome {Q : Type*} [DecidableEq Q] (M : QuadRTM Q) (c : RTMConfig Q) :
    M.step c = M.rules.findSome? (fun r => r.applyConfig c) := by rfl

/-- Single backward step of a `QuadRTM`. -/
def QuadRTM.stepBack {Q : Type*} [DecidableEq Q] (M : QuadRTM Q) (c : RTMConfig Q) :
    Option (RTMConfig Q) :=
  M.rules.findSome? (fun r => r.applyConfigBack c)

lemma QuadRTM.stepBack_eq_findSome {Q : Type*} [DecidableEq Q] (M : QuadRTM Q) (c : RTMConfig Q) :
    M.stepBack c = M.rules.findSome? (fun r => r.applyConfigBack c) := by rfl

/-- Multi-step execution of a `QuadRTM`. -/
def QuadRTM.evalSteps {Q : Type*} [DecidableEq Q] (M : QuadRTM Q) :
    ℕ → RTMConfig Q → Option (RTMConfig Q)
  | 0, c => some c
  | n + 1, c => (M.evalSteps n c).bind M.step

@[simp] lemma QuadRTM.evalSteps_zero {Q : Type*} [DecidableEq Q] (M : QuadRTM Q)
    (c : RTMConfig Q) : M.evalSteps 0 c = some c := by rfl

@[simp] lemma QuadRTM.evalSteps_succ {Q : Type*} [DecidableEq Q] (M : QuadRTM Q) (n : ℕ)
    (c : RTMConfig Q) : M.evalSteps (n + 1) c = (M.evalSteps n c).bind M.step := by rfl

/-- `M` halts from initial tape `T₀` with final tape `T₁` at state `M.qf`. -/
def QuadRTM.HaltsWith {Q : Type*} [DecidableEq Q] (M : QuadRTM Q)
    (T₀ T₁ : Turing.Tape RTMSymbol) : Prop :=
  ∃ n, M.evalSteps n (M.q0, T₀) = some (M.qf, T₁)

lemma QuadRTM.haltsWith_iff {Q : Type*} [DecidableEq Q] (M : QuadRTM Q)
    (T₀ T₁ : Turing.Tape RTMSymbol) :
    M.HaltsWith T₀ T₁ ↔ ∃ n, M.evalSteps n (M.q0, T₀) = some (M.qf, T₁) := by rfl

/-- `M` halts from initial tape `T₀`. -/
def QuadRTM.Halts {Q : Type*} [DecidableEq Q] (M : QuadRTM Q)
    (T₀ : Turing.Tape RTMSymbol) : Prop :=
  ∃ T₁, M.HaltsWith T₀ T₁

lemma QuadRTM.halts_iff {Q : Type*} [DecidableEq Q] (M : QuadRTM Q)
    (T₀ : Turing.Tape RTMSymbol) :
    M.Halts T₀ ↔ ∃ T₁, M.HaltsWith T₀ T₁ := by rfl

/-! ## Section 2: Base-4 Rational Tape Encoding -/

/-- Recursive base-4 encoding of a finite list of tape symbols with infinite blank tail
(`05-2LRFC-Completeness.tex:58-62`). -/
def encodeHalfList : List RTMSymbol → ℚ
  | [] => 2 / 3
  | s :: l => ((s.val : ℚ) + encodeHalfList l) / 4

@[simp] lemma encodeHalfList_nil : encodeHalfList [] = 2 / 3 := by rfl

@[simp] lemma encodeHalfList_cons (s : RTMSymbol) (l : List RTMSymbol) :
    encodeHalfList (s :: l) = ((s.val : ℚ) + encodeHalfList l) / 4 := by rfl

private lemma encodeHalfList_append_replicate_blank (l : List RTMSymbol) (n : ℕ) :
    encodeHalfList (l ++ List.replicate n default) = encodeHalfList l := by
  induction l with
  | nil =>
    simp only [List.nil_append]
    induction n with
    | zero => rfl
    | succ k ih =>
      simp only [List.replicate_succ, encodeHalfList_cons, ih]
      change ((2 : ℚ) + 2 / 3) / 4 = 2 / 3
      norm_num
  | cons s t ih =>
    simp only [List.cons_append, encodeHalfList_cons, ih]

private lemma encodeHalfList_respects (l₁ l₂ : List RTMSymbol)
    (h : Turing.BlankExtends l₁ l₂) : encodeHalfList l₁ = encodeHalfList l₂ := by
  rcases h with ⟨n, rfl⟩
  exact (encodeHalfList_append_replicate_blank l₁ n).symm

/-- Base-4 rational encoding `∑_{i=0}^∞ v(s_i) 4^{-i-1}` of a `Turing.ListBlank RTMSymbol`. -/
def encodeHalf (l : Turing.ListBlank RTMSymbol) : ℚ :=
  l.liftOn encodeHalfList encodeHalfList_respects

@[simp] lemma encodeHalf_mk (l : List RTMSymbol) :
    encodeHalf (Turing.ListBlank.mk l) = encodeHalfList l := by rfl

@[simp] lemma encodeHalf_empty : encodeHalf (∅ : Turing.ListBlank RTMSymbol) = 2 / 3 := by rfl

@[simp] lemma encodeHalf_cons (s : RTMSymbol) (l : Turing.ListBlank RTMSymbol) :
    encodeHalf (l.cons s) = ((s.val : ℚ) + encodeHalf l) / 4 := by
  refine Quotient.inductionOn l (fun a => ?_)
  change encodeHalf (Turing.ListBlank.cons s (Turing.ListBlank.mk a)) = _
  rw [Turing.ListBlank.cons_mk]
  rfl

lemma encodeHalf_head_tail (l : Turing.ListBlank RTMSymbol) :
    encodeHalf l = ((l.head.val : ℚ) + encodeHalf l.tail) / 4 := by
  conv_lhs => rw [← Turing.ListBlank.cons_head_tail l]
  exact encodeHalf_cons l.head l.tail

/-- Two-variable rational encoding `(y, θ)` of a two-way tape `T`
(`05-2LRFC-Completeness.tex:58-60`): `y` encodes head + right half, `θ` encodes left half. -/
def encodeTape (T : Turing.Tape RTMSymbol) : ℚ × ℚ :=
  (encodeHalf (T.right.cons T.head), encodeHalf T.left)

@[simp] lemma encodeTape_fst (T : Turing.Tape RTMSymbol) :
    (encodeTape T).1 = ((T.head.val : ℚ) + encodeHalf T.right) / 4 := by
  change encodeHalf (T.right.cons T.head) = _
  exact encodeHalf_cons T.head T.right

@[simp] lemma encodeTape_snd (T : Turing.Tape RTMSymbol) :
    (encodeTape T).2 = encodeHalf T.left := by rfl

/-! ## Section 3: Two-Variable Linear Reversible Flowcharts (`2-LRFC` and `Red-2-LRFC`) -/

/-- An invertible rational affine transformation `(y, θ) ↦ M (y, θ) + (c₁, c₂)` with
`det M = a*d - b*c ≠ 0` (Definition 2, `04-TuringCompleteSystem.tex:45-48`). -/
@[ext] structure AffineOp2 where
  /-- Matrix entry `(0, 0)`. -/
  a : ℚ
  /-- Matrix entry `(0, 1)`. -/
  b : ℚ
  /-- Matrix entry `(1, 0)`. -/
  c : ℚ
  /-- Matrix entry `(1, 1)`. -/
  d : ℚ
  /-- Translation in `y`. -/
  c₁ : ℚ
  /-- Translation in `θ`. -/
  c₂ : ℚ
  /-- Invertibility condition `a * d - b * c ≠ 0`. -/
  det_ne_zero : a * d - b * c ≠ 0

/-- Apply an invertible affine operation to `(y, θ) ∈ ℚ²`. -/
def AffineOp2.apply (op : AffineOp2) (p : ℚ × ℚ) : ℚ × ℚ :=
  (op.a * p.1 + op.b * p.2 + op.c₁, op.c * p.1 + op.d * p.2 + op.c₂)

@[simp] lemma AffineOp2.apply_fst (op : AffineOp2) (p : ℚ × ℚ) :
    (op.apply p).1 = op.a * p.1 + op.b * p.2 + op.c₁ := by rfl

@[simp] lemma AffineOp2.apply_snd (op : AffineOp2) (p : ℚ × ℚ) :
    (op.apply p).2 = op.c * p.1 + op.d * p.2 + op.c₂ := by rfl

/-- Explicit inverse of an invertible rational affine operation. -/
def AffineOp2.inv (op : AffineOp2) : AffineOp2 where
  a := op.d / (op.a * op.d - op.b * op.c)
  b := -op.b / (op.a * op.d - op.b * op.c)
  c := -op.c / (op.a * op.d - op.b * op.c)
  d := op.a / (op.a * op.d - op.b * op.c)
  c₁ := -(op.d * op.c₁ - op.b * op.c₂) / (op.a * op.d - op.b * op.c)
  c₂ := -(-op.c * op.c₁ + op.a * op.c₂) / (op.a * op.d - op.b * op.c)
  det_ne_zero := by
    have hdet := op.det_ne_zero
    have hEq : op.d / (op.a * op.d - op.b * op.c) * (op.a / (op.a * op.d - op.b * op.c)) -
        -op.b / (op.a * op.d - op.b * op.c) * (-op.c / (op.a * op.d - op.b * op.c)) =
        (op.a * op.d - op.b * op.c)⁻¹ := by
      field_simp [hdet]
    rw [hEq]
    exact inv_ne_zero hdet

@[simp] lemma AffineOp2.inv_apply (op : AffineOp2) (p : ℚ × ℚ) :
    op.inv.apply (op.apply p) = p := by
  have hdet := op.det_ne_zero
  rcases p with ⟨y, θ⟩
  ext
  · dsimp [apply, inv]
    have h1 : (op.d * (op.a * y + op.b * θ + op.c₁) - op.b * (op.c * y + op.d * θ + op.c₂) -
        (op.d * op.c₁ - op.b * op.c₂)) / (op.a * op.d - op.b * op.c) = y := by
      rw [div_eq_iff hdet]; ring
    refine Eq.trans ?_ h1
    ring
  · dsimp [apply, inv]
    have h2 : (-op.c * (op.a * y + op.b * θ + op.c₁) + op.a * (op.c * y + op.d * θ + op.c₂) -
        (-op.c * op.c₁ + op.a * op.c₂)) / (op.a * op.d - op.b * op.c) = θ := by
      rw [div_eq_iff hdet]; ring
    refine Eq.trans ?_ h2
    ring

@[simp] lemma AffineOp2.apply_inv (op : AffineOp2) (p : ℚ × ℚ) :
    op.apply (op.inv.apply p) = p := by
  have hdet := op.det_ne_zero
  rcases p with ⟨y, θ⟩
  ext
  · dsimp [apply, inv]
    have h1 : (op.a * (op.d * y - op.b * θ - (op.d * op.c₁ - op.b * op.c₂)) +
        op.b * (-op.c * y + op.a * θ - (-op.c * op.c₁ + op.a * op.c₂))) /
        (op.a * op.d - op.b * op.c) + op.c₁ = y := by
      have h' : (op.a * (op.d * y - op.b * θ - (op.d * op.c₁ - op.b * op.c₂)) +
          op.b * (-op.c * y + op.a * θ - (-op.c * op.c₁ + op.a * op.c₂))) /
          (op.a * op.d - op.b * op.c) = y - op.c₁ := by
        rw [div_eq_iff hdet]; ring
      rw [h']; ring
    refine Eq.trans ?_ h1
    ring
  · dsimp [apply, inv]
    have h2 : (op.c * (op.d * y - op.b * θ - (op.d * op.c₁ - op.b * op.c₂)) +
        op.d * (-op.c * y + op.a * θ - (-op.c * op.c₁ + op.a * op.c₂))) /
        (op.a * op.d - op.b * op.c) + op.c₂ = θ := by
      have h' : (op.c * (op.d * y - op.b * θ - (op.d * op.c₁ - op.b * op.c₂)) +
          op.d * (-op.c * y + op.a * θ - (-op.c * op.c₁ + op.a * op.c₂))) /
          (op.a * op.d - op.b * op.c) = θ - op.c₂ := by
        rw [div_eq_iff hdet]; ring
      rw [h']; ring
    refine Eq.trans ?_ h2
    ring

/-- A linear half-space condition `a * y + b * θ ≤ c` (Definition 2,
`04-TuringCompleteSystem.tex:49-50`). -/
@[ext] structure LinearCond2 where
  /-- Coefficient of `y`. -/
  a : ℚ
  /-- Coefficient of `θ`. -/
  b : ℚ
  /-- Right-hand threshold `c`. -/
  c : ℚ

/-- Evaluate a linear condition `a * y + b * θ ≤ c`. -/
def LinearCond2.eval (e : LinearCond2) (p : ℚ × ℚ) : Bool :=
  decide (e.a * p.1 + e.b * p.2 ≤ e.c)

lemma LinearCond2.eval_eq_decide (e : LinearCond2) (p : ℚ × ℚ) :
    e.eval p = decide (e.a * p.1 + e.b * p.2 ≤ e.c) := by rfl

/-- The four primitive Step operations of a Reduced 2-Variable Linear Reversible Flowchart
(Definition 3, `04-TuringCompleteSystem.tex:70-78`). -/
inductive RedOp : Type
  | shiftUp
  | shiftDown
  | mult
  | switch
  deriving DecidableEq, Repr

/-- Apply a reduced step operation scaled by `ε > 0` (`ε = 1` gives Definition 3; general `ε > 0`
gives the scaled flowchart of Section 6.2, `062-LensScape.tex:62-67`). -/
def RedOp.applyScaled (ε : ℚ) (op : RedOp) (p : ℚ × ℚ) : ℚ × ℚ :=
  match op with
  | .shiftUp => (p.1 + ε, p.2)
  | .shiftDown => (p.1 - ε, p.2)
  | .mult => (2 * p.1, p.2 / 2)
  | .switch => (p.2, -p.1)

@[simp] lemma RedOp.applyScaled_shiftUp (ε : ℚ) (p : ℚ × ℚ) :
    RedOp.shiftUp.applyScaled ε p = (p.1 + ε, p.2) := by rfl

@[simp] lemma RedOp.applyScaled_shiftDown (ε : ℚ) (p : ℚ × ℚ) :
    RedOp.shiftDown.applyScaled ε p = (p.1 - ε, p.2) := by rfl

@[simp] lemma RedOp.applyScaled_mult (ε : ℚ) (p : ℚ × ℚ) :
    RedOp.mult.applyScaled ε p = (2 * p.1, p.2 / 2) := by rfl

@[simp] lemma RedOp.applyScaled_switch (ε : ℚ) (p : ℚ × ℚ) :
    RedOp.switch.applyScaled ε p = (p.2, -p.1) := by rfl

/-- Embed a `RedOp` (scaled by `ε`) as an `AffineOp2`. -/
def RedOp.toAffineOp2 (ε : ℚ) : RedOp → AffineOp2
  | .shiftUp => ⟨1, 0, 0, 1, ε, 0, by norm_num⟩
  | .shiftDown => ⟨1, 0, 0, 1, -ε, 0, by norm_num⟩
  | .mult => ⟨2, 0, 0, 1 / 2, 0, 0, by norm_num⟩
  | .switch => ⟨0, 1, -1, 0, 0, 0, by norm_num⟩

lemma RedOp.toAffineOp2_apply (ε : ℚ) (op : RedOp) (p : ℚ × ℚ) :
    (op.toAffineOp2 ε).apply p = op.applyScaled ε p := by
  cases op <;> rcases p with ⟨y, θ⟩
  · ext <;> simp [toAffineOp2, AffineOp2.apply, applyScaled]
  · ext
    · simp [toAffineOp2, AffineOp2.apply, applyScaled]; ring
    · simp [toAffineOp2, AffineOp2.apply, applyScaled]
  · ext
    · simp [toAffineOp2, AffineOp2.apply, applyScaled]
    · simp [toAffineOp2, AffineOp2.apply, applyScaled]; ring
  · ext <;> simp [toAffineOp2, AffineOp2.apply, applyScaled]

/-- Node kinds of a reversible flowchart
(`04-TuringCompleteSystem.tex:16`, `fig/cs-rflowchart.pdf`). -/
inductive FlowNodeKind (Op Cond : Type*) : Type _
  | start
  | halt
  | step (op : Op)
  | test (cond : Cond)
  | assert (cond : Cond)

/-- Input port index type of a flowchart node kind. -/
@[expose] def FlowNodeKind.InIdx {Op Cond : Type*} : FlowNodeKind Op Cond → Type
  | .start => Empty
  | .halt => Unit
  | .step _ => Unit
  | .test _ => Unit
  | .assert _ => Bool

/-- Output port index type of a flowchart node kind. -/
@[expose] def FlowNodeKind.OutIdx {Op Cond : Type*} : FlowNodeKind Op Cond → Type
  | .start => Unit
  | .halt => Empty
  | .step _ => Unit
  | .test _ => Bool
  | .assert _ => Unit

/-- Input ports of a flowchart with node labeling `kind`. -/
abbrev FlowInPort {V Op Cond : Type*} (kind : V → FlowNodeKind Op Cond) :=
  Σ v : V, (kind v).InIdx

/-- Output ports of a flowchart with node labeling `kind`. -/
abbrev FlowOutPort {V Op Cond : Type*} (kind : V → FlowNodeKind Op Cond) :=
  Σ v : V, (kind v).OutIdx

/-- Parametric reversible flowchart over vertex set `V`, step operations `Op`, and test/assertion
conditions `Cond` (`04-TuringCompleteSystem.tex:15-35`). -/
structure RevFlowchart (V Op Cond : Type*) where
  /-- Kind of each vertex. -/
  kind : V → FlowNodeKind Op Cond
  /-- Unique Start node. -/
  start : V
  /-- Unique Halt node. -/
  halt : V
  /-- `start` has kind `.start`. -/
  kind_start : kind start = .start
  /-- `halt` has kind `.halt`. -/
  kind_halt : kind halt = .halt
  /-- `start` is the unique Start node. -/
  unique_start : ∀ v, kind v = .start → v = start
  /-- `halt` is the unique Halt node. -/
  unique_halt : ∀ v, kind v = .halt → v = halt
  /-- Directed edges as a bijection from output ports to input ports. -/
  wire : FlowOutPort kind ≃ FlowInPort kind

/-- A 2-Variable Linear Reversible Flowchart (`2-LRFC`, Definition 2,
`04-TuringCompleteSystem.tex:41-52`). -/
abbrev TwoLRFC (V : Type*) := RevFlowchart V AffineOp2 LinearCond2

/-- A Reduced 2-Variable Linear Reversible Flowchart (`Red-2-LRFC`, Definition 3,
`04-TuringCompleteSystem.tex:68-79`), where every test/assertion uses condition `y < 1`
(or `y < ε` under scaling). -/
abbrev Red2LRFC (V : Type*) := RevFlowchart V RedOp Unit

/-- The unique outgoing port of `F.start`. -/
def RevFlowchart.startOutPort {V Op Cond : Type*} (F : RevFlowchart V Op Cond) :
    FlowOutPort F.kind :=
  ⟨F.start, cast (by rw [F.kind_start]; rfl) ()⟩

lemma RevFlowchart.startOutPort_eq {V Op Cond : Type*} (F : RevFlowchart V Op Cond) :
    F.startOutPort = ⟨F.start, cast (by rw [F.kind_start]; rfl) ()⟩ := by rfl

/-- The unique incoming port of `F.halt`. -/
def RevFlowchart.haltInPort {V Op Cond : Type*} (F : RevFlowchart V Op Cond) :
    FlowInPort F.kind :=
  ⟨F.halt, cast (by rw [F.kind_halt]; rfl) ()⟩

lemma RevFlowchart.haltInPort_eq {V Op Cond : Type*} (F : RevFlowchart V Op Cond) :
    F.haltInPort = ⟨F.halt, cast (by rw [F.kind_halt]; rfl) ()⟩ := by rfl

/-- Token configuration `(inPort, (y, θ))` of a reversible flowchart. -/
abbrev FlowConfig {V Op Cond : Type*} (F : RevFlowchart V Op Cond) :=
  FlowInPort F.kind × (ℚ × ℚ)

private def RevFlowchart.stepNode {V Op Cond : Type*} (F : RevFlowchart V Op Cond)
    (evalOp : Op → ℚ × ℚ → ℚ × ℚ) (evalCond : Cond → ℚ × ℚ → Bool) :
    (k : FlowNodeKind Op Cond) → k.InIdx → (k.OutIdx → FlowOutPort F.kind) → ℚ × ℚ →
      Option (FlowConfig F)
  | .start, inp, _, _ => Empty.elim inp
  | .halt, _, _, _ => none
  | .step op, _, mkOut, p => some (F.wire (mkOut ()), evalOp op p)
  | .test cond, _, mkOut, p => some (F.wire (mkOut (evalCond cond p)), p)
  | .assert cond, b, mkOut, p =>
    let b' : Bool := b
    if evalCond cond p = b' then some (F.wire (mkOut ()), p) else none

/-- Single forward execution step of a reversible flowchart. Returns `none` at the Halt node or
on an assertion violation. -/
def RevFlowchart.step {V Op Cond : Type*} (F : RevFlowchart V Op Cond)
    (evalOp : Op → ℚ × ℚ → ℚ × ℚ) (evalCond : Cond → ℚ × ℚ → Bool)
    (cfg : FlowConfig F) : Option (FlowConfig F) :=
  F.stepNode evalOp evalCond (F.kind cfg.1.1) cfg.1.2 (fun o => ⟨cfg.1.1, o⟩) cfg.2

lemma RevFlowchart.step_halt {V Op Cond : Type*} (F : RevFlowchart V Op Cond)
    (evalOp : Op → ℚ × ℚ → ℚ × ℚ) (evalCond : Cond → ℚ × ℚ → Bool)
    (p : ℚ × ℚ) :
    F.step evalOp evalCond (F.haltInPort, p) = none := by
  dsimp [step, haltInPort]
  have haux : ∀ (k : FlowNodeKind Op Cond) (_ : k = .halt)
      (i : k.InIdx) (mkOut : k.OutIdx → FlowOutPort F.kind),
      F.stepNode evalOp evalCond k i mkOut p = none := by
    rintro k rfl i mkOut
    rfl
  exact haux (F.kind F.halt) F.kind_halt _ (fun o => ⟨F.halt, o⟩)

lemma RevFlowchart.step_step {V Op Cond : Type*} (F : RevFlowchart V Op Cond)
    (evalOp : Op → ℚ × ℚ → ℚ × ℚ) (evalCond : Cond → ℚ × ℚ → Bool)
    (v : V) (op : Op) (hv : F.kind v = .step op)
    (inp : (F.kind v).InIdx) (p : ℚ × ℚ) :
    F.step evalOp evalCond (⟨v, inp⟩, p) =
      some (F.wire ⟨v, cast (by rw [hv]; rfl) ()⟩, evalOp op p) := by
  dsimp [step]
  have haux : ∀ (k : FlowNodeKind Op Cond) (h : k = .step op)
      (i : k.InIdx) (mkOut : k.OutIdx → FlowOutPort F.kind),
      F.stepNode evalOp evalCond k i mkOut p =
        some (F.wire (mkOut (cast (by rw [h]; rfl) ())), evalOp op p) := by
    rintro k rfl i mkOut
    rfl
  exact haux (F.kind v) hv inp (fun o => ⟨v, o⟩)

lemma RevFlowchart.step_test {V Op Cond : Type*} (F : RevFlowchart V Op Cond)
    (evalOp : Op → ℚ × ℚ → ℚ × ℚ) (evalCond : Cond → ℚ × ℚ → Bool)
    (v : V) (cond : Cond) (hv : F.kind v = .test cond)
    (inp : (F.kind v).InIdx) (p : ℚ × ℚ) :
    F.step evalOp evalCond (⟨v, inp⟩, p) =
      some (F.wire ⟨v, cast (by rw [hv]; rfl) (evalCond cond p)⟩, p) := by
  dsimp [step]
  have haux : ∀ (k : FlowNodeKind Op Cond) (h : k = .test cond)
      (i : k.InIdx) (mkOut : k.OutIdx → FlowOutPort F.kind),
      F.stepNode evalOp evalCond k i mkOut p =
        some (F.wire (mkOut (cast (by rw [h]; rfl) (evalCond cond p))), p) := by
    rintro k rfl i mkOut
    rfl
  exact haux (F.kind v) hv inp (fun o => ⟨v, o⟩)

lemma RevFlowchart.step_assert {V Op Cond : Type*} (F : RevFlowchart V Op Cond)
    (evalOp : Op → ℚ × ℚ → ℚ × ℚ) (evalCond : Cond → ℚ × ℚ → Bool)
    (v : V) (cond : Cond) (hv : F.kind v = .assert cond)
    (b : Bool) (p : ℚ × ℚ) :
    F.step evalOp evalCond (⟨v, cast (by rw [hv]; rfl) b⟩, p) =
      if evalCond cond p = b then
        some (F.wire ⟨v, cast (by rw [hv]; rfl) ()⟩, p)
      else none := by
  dsimp [step]
  have haux : ∀ (k : FlowNodeKind Op Cond) (h : k = .assert cond)
      (mkOut : k.OutIdx → FlowOutPort F.kind),
      F.stepNode evalOp evalCond k (cast (by rw [h]; rfl) b) mkOut p =
        if evalCond cond p = b then
          some (F.wire (mkOut (cast (by rw [h]; rfl) ())), p)
        else none := by
    rintro k rfl mkOut
    rfl
  exact haux (F.kind v) hv (fun o => ⟨v, o⟩)

/-- Multi-step execution of a reversible flowchart. -/
def RevFlowchart.evalSteps {V Op Cond : Type*} (F : RevFlowchart V Op Cond)
    (evalOp : Op → ℚ × ℚ → ℚ × ℚ) (evalCond : Cond → ℚ × ℚ → Bool) :
    ℕ → FlowConfig F → Option (FlowConfig F)
  | 0, cfg => some cfg
  | n + 1, cfg => (F.evalSteps evalOp evalCond n cfg).bind (F.step evalOp evalCond)

@[simp] lemma RevFlowchart.evalSteps_zero {V Op Cond : Type*} (F : RevFlowchart V Op Cond)
    (evalOp : Op → ℚ × ℚ → ℚ × ℚ) (evalCond : Cond → ℚ × ℚ → Bool) (cfg : FlowConfig F) :
    F.evalSteps evalOp evalCond 0 cfg = some cfg := by rfl

@[simp] lemma RevFlowchart.evalSteps_succ {V Op Cond : Type*} (F : RevFlowchart V Op Cond)
    (evalOp : Op → ℚ × ℚ → ℚ × ℚ) (evalCond : Cond → ℚ × ℚ → Bool) (n : ℕ)
    (cfg : FlowConfig F) :
    F.evalSteps evalOp evalCond (n + 1) cfg =
      (F.evalSteps evalOp evalCond n cfg).bind (F.step evalOp evalCond) := by rfl

lemma RevFlowchart.evalSteps_add {V Op Cond : Type*} (F : RevFlowchart V Op Cond)
    (evalOp : Op → ℚ × ℚ → ℚ × ℚ) (evalCond : Cond → ℚ × ℚ → Bool) (m n : ℕ)
    (cfg : FlowConfig F) :
    F.evalSteps evalOp evalCond (m + n) cfg =
      (F.evalSteps evalOp evalCond m cfg).bind (F.evalSteps evalOp evalCond n) := by
  induction n with
  | zero =>
    simp only [Nat.add_zero, evalSteps_zero]
    cases F.evalSteps evalOp evalCond m cfg <;> rfl
  | succ k ih =>
    rw [← Nat.add_assoc, evalSteps_succ, ih]
    cases F.evalSteps evalOp evalCond m cfg <;> rfl

/-- Initial token configuration immediately after the Start node. -/
def RevFlowchart.initConfig {V Op Cond : Type*} (F : RevFlowchart V Op Cond) (p : ℚ × ℚ) :
    FlowConfig F :=
  (F.wire F.startOutPort, p)

lemma RevFlowchart.initConfig_eq {V Op Cond : Type*} (F : RevFlowchart V Op Cond) (p : ℚ × ℚ) :
    F.initConfig p = (F.wire F.startOutPort, p) := by rfl

/-- `F` halts on input `p₀` with output `p₁` at the Halt node. -/
def RevFlowchart.HaltsWith {V Op Cond : Type*} (F : RevFlowchart V Op Cond)
    (evalOp : Op → ℚ × ℚ → ℚ × ℚ) (evalCond : Cond → ℚ × ℚ → Bool)
    (p₀ p₁ : ℚ × ℚ) : Prop :=
  ∃ n, F.evalSteps evalOp evalCond n (F.initConfig p₀) = some (F.haltInPort, p₁)

lemma RevFlowchart.haltsWith_iff {V Op Cond : Type*} (F : RevFlowchart V Op Cond)
    (evalOp : Op → ℚ × ℚ → ℚ × ℚ) (evalCond : Cond → ℚ × ℚ → Bool) (p₀ p₁ : ℚ × ℚ) :
    F.HaltsWith evalOp evalCond p₀ p₁ ↔
      ∃ n, F.evalSteps evalOp evalCond n (F.initConfig p₀) = some (F.haltInPort, p₁) := by rfl

/-- `F` halts on input `p₀`. -/
def RevFlowchart.Halts {V Op Cond : Type*} (F : RevFlowchart V Op Cond)
    (evalOp : Op → ℚ × ℚ → ℚ × ℚ) (evalCond : Cond → ℚ × ℚ → Bool)
    (p₀ : ℚ × ℚ) : Prop :=
  ∃ p₁, F.HaltsWith evalOp evalCond p₀ p₁

lemma RevFlowchart.halts_iff {V Op Cond : Type*} (F : RevFlowchart V Op Cond)
    (evalOp : Op → ℚ × ℚ → ℚ × ℚ) (evalCond : Cond → ℚ × ℚ → Bool) (p₀ : ℚ × ℚ) :
    F.Halts evalOp evalCond p₀ ↔ ∃ p₁, F.HaltsWith evalOp evalCond p₀ p₁ := by rfl

/-- Standard execution step of a `TwoLRFC`. -/
def TwoLRFC.step {V : Type*} (F : TwoLRFC V) : FlowConfig F → Option (FlowConfig F) :=
  RevFlowchart.step F AffineOp2.apply LinearCond2.eval

lemma TwoLRFC.step_eq {V : Type*} (F : TwoLRFC V) (cfg : FlowConfig F) :
    F.step cfg = RevFlowchart.step F AffineOp2.apply LinearCond2.eval cfg := by rfl

/-- Standard halting predicate of a `TwoLRFC`. -/
def TwoLRFC.HaltsWith {V : Type*} (F : TwoLRFC V) (p₀ p₁ : ℚ × ℚ) : Prop :=
  RevFlowchart.HaltsWith F AffineOp2.apply LinearCond2.eval p₀ p₁

lemma TwoLRFC.haltsWith_iff {V : Type*} (F : TwoLRFC V) (p₀ p₁ : ℚ × ℚ) :
    F.HaltsWith p₀ p₁ ↔ RevFlowchart.HaltsWith F AffineOp2.apply LinearCond2.eval p₀ p₁ := by rfl

/-- Scaled execution step of a `Red2LRFC` with scale `ε` (`ε = 1` is Definition 3). -/
def Red2LRFC.stepScaled {V : Type*} (ε : ℚ) (F : Red2LRFC V) :
    FlowConfig F → Option (FlowConfig F) :=
  RevFlowchart.step F (RedOp.applyScaled ε) (fun _ p => decide (p.1 < ε))

lemma Red2LRFC.stepScaled_eq {V : Type*} (ε : ℚ) (F : Red2LRFC V) (cfg : FlowConfig F) :
    F.stepScaled ε cfg =
      RevFlowchart.step F (RedOp.applyScaled ε) (fun _ p => decide (p.1 < ε)) cfg := by rfl

/-- Scaled halting predicate of a `Red2LRFC` with scale `ε`. -/
def Red2LRFC.HaltsWithScaled {V : Type*} (ε : ℚ) (F : Red2LRFC V) (p₀ p₁ : ℚ × ℚ) : Prop :=
  RevFlowchart.HaltsWith F (RedOp.applyScaled ε) (fun _ p => decide (p.1 < ε)) p₀ p₁

lemma Red2LRFC.haltsWithScaled_iff {V : Type*} (ε : ℚ) (F : Red2LRFC V) (p₀ p₁ : ℚ × ℚ) :
    F.HaltsWithScaled ε p₀ p₁ ↔
      RevFlowchart.HaltsWith F (RedOp.applyScaled ε) (fun _ p => decide (p.1 < ε)) p₀ p₁ := by
  rfl

/-- Standard (`ε = 1`) halting predicate of a `Red2LRFC`. -/
def Red2LRFC.HaltsWith {V : Type*} (F : Red2LRFC V) (p₀ p₁ : ℚ × ℚ) : Prop :=
  F.HaltsWithScaled 1 p₀ p₁

lemma Red2LRFC.haltsWith_iff {V : Type*} (F : Red2LRFC V) (p₀ p₁ : ℚ × ℚ) :
    F.HaltsWith p₀ p₁ ↔ F.HaltsWithScaled 1 p₀ p₁ := by rfl

/-! ## Section 4: Geometric 2D Ray Tracing with ABCD Thin Lenses and Plane Mirrors -/

/-- The four cardinal propagation directions in the 2D plane (`062-LensScape.tex:18`). -/
inductive CardinalDir : Type
  | east
  | north
  | west
  | south
  deriving DecidableEq, Repr

/-- Unit direction vector `e_d ∈ ℚ²` of a cardinal direction. -/
@[expose] def CardinalDir.vec : CardinalDir → ℚ × ℚ
  | .east => (1, 0)
  | .north => (0, 1)
  | .west => (-1, 0)
  | .south => (0, -1)

/-- Integer grid step vector `Δp ∈ ℤ²` of a cardinal direction. -/
@[expose] def CardinalDir.stepZ : CardinalDir → ℤ × ℤ
  | .east => (1, 0)
  | .north => (0, 1)
  | .west => (-1, 0)
  | .south => (0, -1)

/-- Counterclockwise 90-degree normal vector `e_d^⊥ ∈ ℚ²`. -/
@[expose] def CardinalDir.leftNormal : CardinalDir → ℚ × ℚ
  | .east => (0, 1)
  | .north => (-1, 0)
  | .west => (0, -1)
  | .south => (1, 0)

/-- Orientation of a 45-degree plane mirror: `posOne` has slope `+1` (`X - Y = c`, Householder
`H_+`), `negOne` has slope `-1` (`X + Y = c`, Householder `H_-`). -/
inductive MirrorSlope : Type
  | posOne
  | negOne
  deriving DecidableEq, Repr

/-- Householder reflection of a 2D vector across a 45-degree mirror of slope `±1`. -/
@[expose] def MirrorSlope.reflectVec : MirrorSlope → ℚ × ℚ → ℚ × ℚ
  | .posOne, (x, y) => (y, x)
  | .negOne, (x, y) => (-y, -x)

/-- Reflection of a cardinal direction across a 45-degree plane mirror (angle of incidence equals
angle of reflection, `03-Problemdefinition.tex:17`). -/
@[expose] def MirrorSlope.reflectDir : MirrorSlope → CardinalDir → CardinalDir
  | .posOne, .east => .north
  | .posOne, .north => .east
  | .posOne, .west => .south
  | .posOne, .south => .west
  | .negOne, .east => .south
  | .negOne, .south => .east
  | .negOne, .west => .north
  | .negOne, .north => .west

lemma MirrorSlope.reflectVec_dir (s : MirrorSlope) (d : CardinalDir) :
    s.reflectVec d.vec = (s.reflectDir d).vec := by
  cases s <;> cases d <;> rfl

/-- A 2D paraxial light ray specified by a reference axis point `origin ∈ ℚ²`, propagation axis
`dir`, transverse normal sign `normalSign` (`true` = `+leftNormal`, `false` = `-leftNormal`),
height offset `y`, and paraxial angle `θ` (`03-Problemdefinition.tex:37`, `061-ABCDmodel.tex:8`). -/
@[ext] structure ParaxialRay2D where
  /-- Reference point on the optical axis in `ℚ²`. -/
  origin : ℚ × ℚ
  /-- Cardinal optical axis direction. -/
  dir : CardinalDir
  /-- Transverse normal orientation (`true` = `+dir.leftNormal`, `false` = `-dir.leftNormal`). -/
  normalSign : Bool
  /-- Height offset `y` along the transverse normal. -/
  y : ℚ
  /-- Paraxial angle `θ` relative to the optical axis. -/
  θ : ℚ
  deriving DecidableEq

/-- The unit transverse normal vector `n̂ ∈ ℚ²` of a paraxial ray. -/
def ParaxialRay2D.normalVec (r : ParaxialRay2D) : ℚ × ℚ :=
  let n := r.dir.leftNormal
  if r.normalSign then n else (-n.1, -n.2)

lemma ParaxialRay2D.normalVec_eq (r : ParaxialRay2D) :
    r.normalVec = if r.normalSign then r.dir.leftNormal
      else (-r.dir.leftNormal.1, -r.dir.leftNormal.2) := by rfl

/-- Physical 2D position `origin + y • n̂ ∈ ℚ²` of the ray at its current reference plane. -/
def ParaxialRay2D.point2D (r : ParaxialRay2D) : ℚ × ℚ :=
  let n := r.normalVec
  (r.origin.1 + r.y * n.1, r.origin.2 + r.y * n.2)

lemma ParaxialRay2D.point2D_eq (r : ParaxialRay2D) :
    r.point2D = (r.origin.1 + r.y * r.normalVec.1, r.origin.2 + r.y * r.normalVec.2) := by rfl

/-- Propagate a ray through free space of length `d` along its optical axis (ABCD matrix `S_d`,
`061-ABCDmodel.tex:15-20`). -/
def ParaxialRay2D.propagateFreeSpace (d : ℚ) (r : ParaxialRay2D) : ParaxialRay2D :=
  let v := r.dir.vec
  { r with
    origin := (r.origin.1 + d * v.1, r.origin.2 + d * v.2)
    y := r.y + d * r.θ }

@[simp] lemma ParaxialRay2D.propagateFreeSpace_eq (d : ℚ) (r : ParaxialRay2D) :
    r.propagateFreeSpace d =
      ⟨(r.origin.1 + d * r.dir.vec.1, r.origin.2 + d * r.dir.vec.2),
        r.dir, r.normalSign, r.y + d * r.θ, r.θ⟩ := by rfl

/-- Refract a ray through a thin lens of focal length `f ≠ 0` (ABCD matrix `T_f`,
`061-ABCDmodel.tex:89-91`). -/
def ParaxialRay2D.refractThinLens (f : ℚ) (r : ParaxialRay2D) : ParaxialRay2D :=
  { r with θ := r.θ - r.y / f }

@[simp] lemma ParaxialRay2D.refractThinLens_eq (f : ℚ) (r : ParaxialRay2D) :
    r.refractThinLens f = ⟨r.origin, r.dir, r.normalSign, r.y, r.θ - r.y / f⟩ := by rfl

/-- Reflect a ray across a 45-degree plane mirror of slope `s` passing through `r.origin`.
Because a mirror reflection is an orientation-reversing isometry (`det H = -1`), it flips
`normalSign` while preserving `(y, θ)` relative to the reflected frame `(H e, H n)`. -/
def ParaxialRay2D.reflectMirror (s : MirrorSlope) (r : ParaxialRay2D) : ParaxialRay2D :=
  { r with
    dir := s.reflectDir r.dir
    normalSign := !r.normalSign }

@[simp] lemma ParaxialRay2D.reflectMirror_eq (s : MirrorSlope) (r : ParaxialRay2D) :
    r.reflectMirror s = ⟨r.origin, s.reflectDir r.dir, !r.normalSign, r.y, r.θ⟩ := by rfl

lemma ParaxialRay2D.reflectMirror_normalVec (s : MirrorSlope) (r : ParaxialRay2D) :
    (r.reflectMirror s).normalVec = s.reflectVec r.normalVec := by
  cases s <;> cases r with
  | mk orig d sg y θ =>
    cases d <;> cases sg <;> rfl

/-- Propagate a ray through a 4-mirror periscope of horizontal span `span`, optical path length
`pathLen`, and baseline height shift `shift` (`062-LensScape.tex:69-71`, `fig/cs-edge-ops.pdf`).
Four 45-degree reflections preserve the orientation frame (`normalSign`), advance the axis
origin by `span • dir.vec`, apply `S_{pathLen}`, and shift height by `shift`. -/
def ParaxialRay2D.propagatePeriscope (span pathLen shift : ℚ) (r : ParaxialRay2D) :
    ParaxialRay2D :=
  let v := r.dir.vec
  { r with
    origin := (r.origin.1 + span * v.1, r.origin.2 + span * v.2)
    y := r.y + pathLen * r.θ + shift }

@[simp] lemma ParaxialRay2D.propagatePeriscope_eq (span pathLen shift : ℚ) (r : ParaxialRay2D) :
    r.propagatePeriscope span pathLen shift =
      ⟨(r.origin.1 + span * r.dir.vec.1, r.origin.2 + span * r.dir.vec.2),
        r.dir, r.normalSign, r.y + pathLen * r.θ + shift, r.θ⟩ := by rfl

/-- Elementary optical step inside an edge gadget of length `g = 8`. -/
inductive OpticalPrimitive : Type
  | freeSpace (d : ℚ)
  | thinLens (f : ℚ)
  | periscope (span pathLen shift : ℚ)

/-- Execute a single optical primitive on a 2D paraxial ray. -/
def OpticalPrimitive.apply : OpticalPrimitive → ParaxialRay2D → ParaxialRay2D
  | .freeSpace d, r => r.propagateFreeSpace d
  | .thinLens f, r => r.refractThinLens f
  | .periscope span pathLen shift, r => r.propagatePeriscope span pathLen shift

@[simp] lemma OpticalPrimitive.apply_freeSpace (d : ℚ) (r : ParaxialRay2D) :
    (OpticalPrimitive.freeSpace d).apply r = r.propagateFreeSpace d := by rfl

@[simp] lemma OpticalPrimitive.apply_thinLens (f : ℚ) (r : ParaxialRay2D) :
    (OpticalPrimitive.thinLens f).apply r = r.refractThinLens f := by rfl

@[simp] lemma OpticalPrimitive.apply_periscope (span pathLen shift : ℚ) (r : ParaxialRay2D) :
    (OpticalPrimitive.periscope span pathLen shift).apply r =
      r.propagatePeriscope span pathLen shift := by rfl

/-- Execute a sequence of optical primitives left-to-right in propagation order. -/
def applyPrimitives (ops : List OpticalPrimitive) (r : ParaxialRay2D) : ParaxialRay2D :=
  ops.foldl (fun acc op => op.apply acc) r

@[simp] lemma applyPrimitives_nil (r : ParaxialRay2D) : applyPrimitives [] r = r := by rfl

@[simp] lemma applyPrimitives_cons (op : OpticalPrimitive) (ops : List OpticalPrimitive)
    (r : ParaxialRay2D) :
    applyPrimitives (op :: ops) r = applyPrimitives ops (op.apply r) := by rfl

/-- The five edge gadgets of grid span `g = 8` (`062-LensScape.tex:54-71`,
`fig/cs-edge-ops.pdf`), built solely from `T_1` lenses, positive free space, and 4-mirror
periscopes. -/
inductive EdgeGadget : Type
  | wire
  | mult
  | switch
  | shiftUp (ε : ℚ)
  | shiftDown (ε : ℚ)

/-- Concrete optical assembly of each edge gadget (`062-LensScape.tex:54-71`). For `shiftUp` and
`shiftDown`, the asymmetric 4-mirror periscope is placed in the initial `S_2` segment (horizontal
span `1`, optical path `2`, arms `(1 ± ε)/2`, followed by unfolded `S_3`), giving total horizontal
span `8` and exact height shift `±ε` without angle perturbation. -/
def EdgeGadget.primitives : EdgeGadget → List OpticalPrimitive
  | .wire =>
    [ .freeSpace 2, .thinLens 1, .periscope 2 3 0, .thinLens 1,
      .freeSpace 3, .thinLens 1, .freeSpace 1 ]
  | .mult =>
    [ .freeSpace (3 / 2), .thinLens 1, .periscope 3 4 0, .thinLens 1,
      .freeSpace (5 / 2), .thinLens 1, .freeSpace 1 ]
  | .switch =>
    [ .freeSpace 2, .thinLens 1, .periscope 2 4 0, .thinLens 1,
      .periscope 2 3 0, .thinLens 1, .periscope 2 3 0 ]
  | .shiftUp ε =>
    [ .periscope 1 2 ε, .thinLens 1, .freeSpace 3, .thinLens 1,
      .freeSpace 3, .thinLens 1, .freeSpace 1 ]
  | .shiftDown ε =>
    [ .periscope 1 2 (-ε), .thinLens 1, .freeSpace 3, .thinLens 1,
      .freeSpace 3, .thinLens 1, .freeSpace 1 ]

@[simp] lemma EdgeGadget.primitives_wire :
    EdgeGadget.wire.primitives =
      [ .freeSpace 2, .thinLens 1, .periscope 2 3 0, .thinLens 1,
        .freeSpace 3, .thinLens 1, .freeSpace 1 ] := by rfl

@[simp] lemma EdgeGadget.primitives_mult :
    EdgeGadget.mult.primitives =
      [ .freeSpace (3 / 2), .thinLens 1, .periscope 3 4 0, .thinLens 1,
        .freeSpace (5 / 2), .thinLens 1, .freeSpace 1 ] := by rfl

@[simp] lemma EdgeGadget.primitives_switch :
    EdgeGadget.switch.primitives =
      [ .freeSpace 2, .thinLens 1, .periscope 2 4 0, .thinLens 1,
        .periscope 2 3 0, .thinLens 1, .periscope 2 3 0 ] := by rfl

@[simp] lemma EdgeGadget.primitives_shiftUp (ε : ℚ) :
    (EdgeGadget.shiftUp ε).primitives =
      [ .periscope 1 2 ε, .thinLens 1, .freeSpace 3, .thinLens 1,
        .freeSpace 3, .thinLens 1, .freeSpace 1 ] := by rfl

@[simp] lemma EdgeGadget.primitives_shiftDown (ε : ℚ) :
    (EdgeGadget.shiftDown ε).primitives =
      [ .periscope 1 2 (-ε), .thinLens 1, .freeSpace 3, .thinLens 1,
        .freeSpace 3, .thinLens 1, .freeSpace 1 ] := by rfl

/-- Node gadgets at vertices of the `g = 8` ray-tracing grid (`062-LensScape.tex:5-8, 75-78`,
`fig/cs-node-ops.pdf`). -/
inductive NodeGadget : Type
  | empty
  | mirror (slope : MirrorSlope)
  | test (inDir : CardinalDir) (slope : MirrorSlope) (ε : ℚ)
  | assert (straightDir reflectInDir : CardinalDir) (slope : MirrorSlope) (ε : ℚ)

/-- Apply a node gadget to a ray arriving at the grid vertex.
For `test` and `assert`, the physical 45-degree half-mirror ending at `y = ε` reflects rays with
`y < ε` and lets rays with `y > ε` pass straight through (exact for all `|θ| < 1`). Returns
`none` if a ray hits a half-mirror boundary `y = ε` or violates an assertion port condition. -/
def NodeGadget.apply (g : NodeGadget) (r : ParaxialRay2D) : Option ParaxialRay2D :=
  match g with
  | .empty => some r
  | .mirror s => some (r.reflectMirror s)
  | .test inDir s ε =>
    if r.dir = inDir then
      if r.y < ε then some (r.reflectMirror s)
      else if ε < r.y then some r
      else none
    else none
  | .assert straightDir reflectInDir s ε =>
    if r.dir = straightDir then
      if ε < r.y then some r else none
    else if r.dir = reflectInDir then
      if r.y < ε then some (r.reflectMirror s) else none
    else none

@[simp] lemma NodeGadget.apply_empty (r : ParaxialRay2D) :
    NodeGadget.empty.apply r = some r := by rfl

@[simp] lemma NodeGadget.apply_mirror (s : MirrorSlope) (r : ParaxialRay2D) :
    (NodeGadget.mirror s).apply r = some (r.reflectMirror s) := by rfl

lemma NodeGadget.apply_test (inDir : CardinalDir) (s : MirrorSlope) (ε : ℚ) (r : ParaxialRay2D) :
    (NodeGadget.test inDir s ε).apply r =
      if r.dir = inDir then
        if r.y < ε then some (r.reflectMirror s)
        else if ε < r.y then some r
        else none
      else none := by rfl

lemma NodeGadget.apply_assert (straightDir reflectInDir : CardinalDir) (s : MirrorSlope) (ε : ℚ)
    (r : ParaxialRay2D) :
    (NodeGadget.assert straightDir reflectInDir s ε).apply r =
      if r.dir = straightDir then
        if ε < r.y then some r else none
      else if r.dir = reflectInDir then
        if r.y < ε then some (r.reflectMirror s) else none
      else none := by rfl

/-- A finite 2D ray-tracing system on a grid of spacing `g = 8` equipped with `T_1` thin-lens
edge gadgets, 45-degree plane mirrors, a start ray pose, and a finishing line
(Definition 1, `03-Problemdefinition.tex:13-15`; Section 6.2, `062-LensScape.tex:5-83`).
Every non-empty node gadget, non-wire edge gadget, start node, finish node, and valid ray
trajectory is confined to the finite set `activeNodes`. -/
structure GridRaySystem2D where
  /-- Finite set of active grid nodes `(i, j) ∈ ℤ²` (physical coordinates `(8i, 8j)`). -/
  activeNodes : Finset (ℤ × ℤ)
  /-- Mirror/crossing gadget placed at each grid vertex. -/
  nodeAt : ℤ × ℤ → NodeGadget
  /-- Three-lens `T_1` + periscope gadget placed along each directed grid edge. -/
  edgeAt : ℤ × ℤ → CardinalDir → EdgeGadget
  /-- Starting grid vertex. -/
  startNode : ℤ × ℤ
  /-- Initial ray propagation direction. -/
  startDir : CardinalDir
  /-- Initial transverse frame sign. -/
  startSign : Bool
  /-- Target finishing line grid vertex. -/
  finishNode : ℤ × ℤ
  /-- Start and finish vertices are distinct. -/
  start_ne_finish : startNode ≠ finishNode
  /-- Starting vertex lies in the finite optical grid `activeNodes`. -/
  start_mem : startNode ∈ activeNodes
  /-- Finishing vertex lies in the finite optical grid `activeNodes`. -/
  finish_mem : finishNode ∈ activeNodes
  /-- Every non-empty mirror/test/assert node lies in `activeNodes`. -/
  nodeAt_support : ∀ p, nodeAt p ≠ .empty → p ∈ activeNodes
  /-- Every non-wire edge gadget starts at a vertex in `activeNodes`. -/
  edgeAt_support : ∀ p d, edgeAt p d ≠ .wire → p ∈ activeNodes

/-- Physical 2D coordinates `(8 * i, 8 * j) ∈ ℚ²` of a grid vertex `(i, j) ∈ ℤ²`. -/
@[expose] def gridPoint (p : ℤ × ℤ) : ℚ × ℚ :=
  ((8 * p.1 : ℤ), (8 * p.2 : ℤ))

/-- State of a ray at a grid vertex `(pos, dir, normalSign, y, θ)`. -/
@[ext] structure GridRayState where
  /-- Current grid vertex `(i, j) ∈ ℤ²`. -/
  pos : ℤ × ℤ
  /-- Current propagation direction. -/
  dir : CardinalDir
  /-- Current transverse frame sign. -/
  normalSign : Bool
  /-- Height offset `y` relative to the optical axis. -/
  y : ℚ
  /-- Paraxial angle `θ` relative to the optical axis. -/
  θ : ℚ
  deriving DecidableEq

/-- Convert a `GridRayState` to its physical `ParaxialRay2D` at `gridPoint s.pos`. -/
def GridRayState.toParaxialRay (s : GridRayState) : ParaxialRay2D :=
  ⟨gridPoint s.pos, s.dir, s.normalSign, s.y, s.θ⟩

@[simp] lemma GridRayState.toParaxialRay_eq (s : GridRayState) :
    s.toParaxialRay = ⟨gridPoint s.pos, s.dir, s.normalSign, s.y, s.θ⟩ := by rfl

/-- Single grid-edge propagation + destination-node mirror step in a `GridRaySystem2D`.
Halts (`none`) upon reaching `S.finishNode` or exiting the finite optical grid `S.activeNodes`. -/
def GridRaySystem2D.traceStep (S : GridRaySystem2D) (s : GridRayState) : Option GridRayState :=
  let nextPos : ℤ × ℤ := (s.pos.1 + s.dir.stepZ.1, s.pos.2 + s.dir.stepZ.2)
  if s.pos = S.finishNode ∨ s.pos ∉ S.activeNodes ∨ nextPos ∉ S.activeNodes then
    none
  else
    let rAfterEdge := applyPrimitives (S.edgeAt s.pos s.dir).primitives s.toParaxialRay
    (S.nodeAt nextPos).apply rAfterEdge |>.map fun r' =>
      ⟨nextPos, r'.dir, r'.normalSign, r'.y, r'.θ⟩

lemma GridRaySystem2D.traceStep_of_eq_finish (S : GridRaySystem2D) (s : GridRayState)
    (h : s.pos = S.finishNode) : S.traceStep s = none := by
  simp [traceStep, h]

lemma GridRaySystem2D.traceStep_of_ne_finish (S : GridRaySystem2D) (s : GridRayState)
    (h : s.pos ≠ S.finishNode) (hpos : s.pos ∈ S.activeNodes)
    (hnext : (s.pos.1 + s.dir.stepZ.1, s.pos.2 + s.dir.stepZ.2) ∈ S.activeNodes) :
    S.traceStep s =
      ((S.nodeAt (s.pos.1 + s.dir.stepZ.1, s.pos.2 + s.dir.stepZ.2)).apply
        (applyPrimitives (S.edgeAt s.pos s.dir).primitives s.toParaxialRay)).map fun r' =>
        ⟨(s.pos.1 + s.dir.stepZ.1, s.pos.2 + s.dir.stepZ.2),
          r'.dir, r'.normalSign, r'.y, r'.θ⟩ := by
  simp [traceStep, h, hpos, hnext]

/-- Multi-step ray tracing in a `GridRaySystem2D`. -/
def GridRaySystem2D.traceSteps (S : GridRaySystem2D) : ℕ → GridRayState → Option GridRayState
  | 0, s => some s
  | n + 1, s => (S.traceSteps n s).bind S.traceStep

@[simp] lemma GridRaySystem2D.traceSteps_zero (S : GridRaySystem2D) (s : GridRayState) :
    S.traceSteps 0 s = some s := by rfl

@[simp] lemma GridRaySystem2D.traceSteps_succ (S : GridRaySystem2D) (n : ℕ) (s : GridRayState) :
    S.traceSteps (n + 1) s = (S.traceSteps n s).bind S.traceStep := by rfl

lemma GridRaySystem2D.traceSteps_add (S : GridRaySystem2D) (m n : ℕ) (s : GridRayState) :
    S.traceSteps (m + n) s = (S.traceSteps m s).bind (S.traceSteps n) := by
  induction n with
  | zero =>
    simp only [Nat.add_zero, traceSteps_zero]
    cases S.traceSteps m s <;> rfl
  | succ k ih =>
    rw [← Nat.add_assoc, traceSteps_succ, ih]
    cases S.traceSteps m s <;> rfl

/-- Initial ray state launched from `S.startNode` with offset `y₀` and angle `θ₀`. -/
def GridRaySystem2D.initRay (S : GridRaySystem2D) (y₀ θ₀ : ℚ) : GridRayState :=
  ⟨S.startNode, S.startDir, S.startSign, y₀, θ₀⟩

@[simp] lemma GridRaySystem2D.initRay_eq (S : GridRaySystem2D) (y₀ θ₀ : ℚ) :
    S.initRay y₀ θ₀ = ⟨S.startNode, S.startDir, S.startSign, y₀, θ₀⟩ := by rfl

/-- `S` reaches its finishing line from initial ray `(y₀, θ₀)` with exiting parameters
`(y₁, θ₁)`. -/
def GridRaySystem2D.ReachesFinishWith (S : GridRaySystem2D) (y₀ θ₀ y₁ θ₁ : ℚ) : Prop :=
  ∃ n s, S.traceSteps n (S.initRay y₀ θ₀) = some s ∧
    s.pos = S.finishNode ∧ s.y = y₁ ∧ s.θ = θ₁

lemma GridRaySystem2D.reachesFinishWith_iff (S : GridRaySystem2D) (y₀ θ₀ y₁ θ₁ : ℚ) :
    S.ReachesFinishWith y₀ θ₀ y₁ θ₁ ↔
      ∃ n s, S.traceSteps n (S.initRay y₀ θ₀) = some s ∧
        s.pos = S.finishNode ∧ s.y = y₁ ∧ s.θ = θ₁ := by rfl

/-- The 2D ray tracing decision problem: whether the ray starting at `(y₀, θ₀)` passes the
finishing line (Definition 1, `03-Problemdefinition.tex:13-15`). -/
def GridRaySystem2D.ReachesFinish (S : GridRaySystem2D) (y₀ θ₀ : ℚ) : Prop :=
  ∃ y₁ θ₁, S.ReachesFinishWith y₀ θ₀ y₁ θ₁

lemma GridRaySystem2D.reachesFinish_iff (S : GridRaySystem2D) (y₀ θ₀ : ℚ) :
    S.ReachesFinish y₀ θ₀ ↔ ∃ y₁ θ₁, S.ReachesFinishWith y₀ θ₀ y₁ θ₁ := by rfl

end

end Papers.arxiv_2606_24218
