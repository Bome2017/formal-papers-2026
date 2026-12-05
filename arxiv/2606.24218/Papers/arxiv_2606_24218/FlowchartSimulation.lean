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

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Prod
public import Papers.arxiv_2606_24218.FlowchartEncoding
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Reversible Flowchart Simulation of Alternating Quadruple RTMs (Theorem 1)

Proves Theorem 1 (`t:2LRC-Complete`, `04-TuringCompleteSystem.tex:63-65`,
`05-2LRFC-Completeness.tex:38-113`) on standard Lean axioms: every alternating quadruple-form
reversible Turing machine (`QuadRTM`) with in-degree 0 initial state `q₀` is faithfully simulated
by an explicit finite `Red2LRFC` (and hence by a `TwoLRFC`), keeping every reachable coordinate
strictly inside `(-2, 2)²` and avoiding all integer values.
-/

namespace Papers.arxiv_2606_24218

public section

private lemma list_findSome_of_unique {α β : Type*} {l : List α} (hnd : l.Nodup)
    (f : α → Option β) (y : β)
    (huniq : ∀ a₁ ∈ l, ∀ a₂ ∈ l, a₁ ≠ a₂ → (f a₁).isSome → f a₂ = none) :
    l.findSome? f = some y ↔ ∃ a ∈ l, f a = some y := by
  rw [List.findSome?_eq_some_iff]
  refine ⟨fun ⟨l₁, a, l₂, hEq, ha, _⟩ => ⟨a, by rw [hEq]; simp, ha⟩, fun ⟨a, hmem, ha⟩ => ?_⟩
  rcases List.append_of_mem hmem with ⟨l₁, l₂, hEq⟩
  refine ⟨l₁, a, l₂, hEq, ha, fun a' ha' => ?_⟩
  have hne : a ≠ a' := by
    rw [hEq, List.nodup_append] at hnd
    rintro rfl; exact hnd.2.2 a ha' a (List.mem_cons_self ..) rfl
  exact huniq a hmem a' (by rw [hEq]; exact List.mem_append_left _ ha') hne (by simp [ha])

/-! ## Section 4: Explicit `Red-2-LRFC` Simulation of Any `QuadRTM` (Theorem 1) -/

/-- Identifies whether a read/write tree belongs to a computing transition, left-move gadget, or
right-move gadget of a state `q : Q`. -/
inductive GadgetTag (Q : Type*) : Type _
  | comp (q : Q) | moveL (q : Q) | moveR (q : Q)
  deriving DecidableEq, Repr

instance {Q : Type*} [Fintype Q] [DecidableEq Q] : Fintype (GadgetTag Q) where
  elems := Finset.univ.image .comp ∪ Finset.univ.image .moveL ∪ Finset.univ.image .moveR
  complete x := by cases x <;> simp

/-- Nodes of a 7-vertex base-4 symbol read-and-erase tree (`fig/cs-computtransition.pdf`). -/
inductive ReadNode : Type
  | mult1 | test1 | shiftBlank | multBlank | mult2 | test2 | shiftOne
  deriving DecidableEq, Repr

instance : Fintype ReadNode where
  elems := {.mult1, .test1, .shiftBlank, .multBlank, .mult2, .test2, .shiftOne}
  complete x := by cases x <;> simp

/-- Nodes of a 19-vertex base-4 symbol write-and-merge tree (`fig/cs-computtransition.pdf`). -/
inductive WriteNode : Type
  | blankDiv (i : Fin 5) | blankShift | oneShift | assert1
  | midDiv (i : Fin 5) | assert2 | endDiv (i : Fin 5)
  deriving DecidableEq, Repr

instance : Fintype WriteNode where
  elems := Finset.univ.image .blankDiv ∪ {.blankShift, .oneShift, .assert1, .assert2} ∪
    Finset.univ.image .midDiv ∪ Finset.univ.image .endDiv
  complete x := by cases x <;> simp

/-- External output boundary slots of the RTM simulation gadgets. -/
inductive ExtOut (Q : Type*) : Type _
  | start | hub (q : Q) | read (q : Q) (x : RTMSymbol)
  | write (q : Q) | moveL (q : Q) | moveR (q : Q)
  deriving DecidableEq, Repr

instance {Q : Type*} [Fintype Q] [DecidableEq Q] : Fintype (ExtOut Q) where
  elems := {.start} ∪ Finset.univ.image .hub ∪
    (Finset.univ.image fun p : Q × RTMSymbol => .read p.1 p.2) ∪
    Finset.univ.image .write ∪ Finset.univ.image .moveL ∪ Finset.univ.image .moveR
  complete x := by cases x <;> simp

/-- External input boundary slots of the RTM simulation gadgets. -/
inductive ExtIn (Q : Type*) : Type _
  | halt | hub (q : Q) | read (q : Q) | write (q : Q) (z : RTMSymbol)
  | moveL (q : Q) | moveR (q : Q)
  deriving DecidableEq, Repr

instance {Q : Type*} [Fintype Q] [DecidableEq Q] : Fintype (ExtIn Q) where
  elems := {.halt} ∪ Finset.univ.image .hub ∪ Finset.univ.image .read ∪
    (Finset.univ.image fun p : Q × RTMSymbol => .write p.1 p.2) ∪
    Finset.univ.image .moveL ∪ Finset.univ.image .moveR
  complete x := by cases x <;> simp

/-- Explicit finite vertex type of `simRed2LRFC M` for any finite state type `Q`. -/
inductive SimVertex (Q : Type*) : Type _
  | start | halt | hub (q : Q) (i : Fin 4)
  | read (tag : GadgetTag Q) (r : ReadNode)
  | write (tag : GadgetTag Q) (w : WriteNode)
  | moveLPre (q : Q)
  | moveLMid (q : Q) (s : RTMSymbol) (i : Fin 5)
  | moveRMid (q : Q) (s : RTMSymbol) (i : Fin 3)
  | moveRPost (q : Q) (i : Fin 3)
  | sink (o : ExtOut Q) | src (i : ExtIn Q)
  deriving DecidableEq, Repr

instance {Q : Type*} [Fintype Q] [DecidableEq Q] : Fintype (SimVertex Q) where
  elems := {.start, .halt} ∪
    (Finset.univ.image fun p : Q × Fin 4 => .hub p.1 p.2) ∪
    (Finset.univ.image fun p : GadgetTag Q × ReadNode => .read p.1 p.2) ∪
    (Finset.univ.image fun p : GadgetTag Q × WriteNode => .write p.1 p.2) ∪
    Finset.univ.image .moveLPre ∪
    (Finset.univ.image fun p : Q × RTMSymbol × Fin 5 => .moveLMid p.1 p.2.1 p.2.2) ∪
    (Finset.univ.image fun p : Q × RTMSymbol × Fin 3 => .moveRMid p.1 p.2.1 p.2.2) ∪
    (Finset.univ.image fun p : Q × Fin 3 => .moveRPost p.1 p.2) ∪
    Finset.univ.image .sink ∪ Finset.univ.image .src
  complete x := by cases x <;> simp

/-- Node kind assignment for `SimVertex Q` (independent of `M`, reducing definitionally on every
constructor so port indices need no casts even for polymorphic `Fin` indices). -/
@[expose] def simKind (Q : Type*) : SimVertex Q → FlowNodeKind RedOp Unit
  | .start => .start | .halt => .halt | .hub _ _ => .step .switch
  | .read _ .mult1 => .step .mult | .read _ .test1 => .test ()
  | .read _ .shiftBlank => .step .shiftDown | .read _ .multBlank => .step .mult
  | .read _ .mult2 => .step .mult | .read _ .test2 => .test ()
  | .read _ .shiftOne => .step .shiftDown
  | .write _ (.blankDiv i) => .step (if i.1 = 3 then .mult else .switch)
  | .write _ .blankShift => .step .shiftUp | .write _ .oneShift => .step .shiftUp
  | .write _ .assert1 => .assert ()
  | .write _ (.midDiv i) => .step (if i.1 = 3 then .mult else .switch)
  | .write _ .assert2 => .assert ()
  | .write _ (.endDiv i) => .step (if i.1 = 3 then .mult else .switch)
  | .moveLPre _ => .step .switch
  | .moveLMid _ _ i => .step (if 3 ≤ i.1 then .mult else .switch)
  | .moveRMid _ _ i => .step (if i.1 = 0 then .switch else .mult)
  | .moveRPost _ _ => .step .switch | .sink _ => .assert () | .src _ => .test ()

private def stateOutSlot {Q : Type*} [DecidableEq Q] (M : QuadRTM Q) (q : Q) : ExtOut Q :=
  if q = M.q0 then .start else .hub q

private def stateInSlot {Q : Type*} [DecidableEq Q] (M : QuadRTM Q) (q : Q) : ExtIn Q :=
  if q = M.qf then .halt else .hub q

private def findCompFwd {Q : Type*} [DecidableEq Q] (M : QuadRTM Q)
    (p : Q) (x : RTMSymbol) : Option (Q × RTMSymbol) :=
  M.rules.findSome? fun
    | .comp p' x' z q => if p' = p ∧ x' = x ∧ q ≠ M.q0 then some (q, z) else none
    | .move _ _ _ => none

private def findCompBwd {Q : Type*} [DecidableEq Q] (M : QuadRTM Q)
    (q : Q) (z : RTMSymbol) : Option (Q × RTMSymbol) :=
  M.rules.findSome? fun
    | .comp p x z' q' => if q' = q ∧ z' = z ∧ q ≠ M.q0 then some (p, x) else none
    | .move _ _ _ => none

private def findMoveFwd {Q : Type*} [DecidableEq Q] (M : QuadRTM Q) (p : Q) : Option (RTMDir × Q) :=
  M.rules.findSome? fun
    | .move p' d q => if p' = p ∧ q ≠ M.q0 then some (d, q) else none
    | .comp _ _ _ _ => none

private def findMoveBwd {Q : Type*} [DecidableEq Q] (M : QuadRTM Q) (q : Q) : Option (RTMDir × Q) :=
  M.rules.findSome? fun
    | .move p d q' => if q' = q ∧ q ≠ M.q0 then some (d, p) else none
    | .comp _ _ _ _ => none

private lemma findCompFwd_eq_some_iff {Q : Type*} [DecidableEq Q] (M : QuadRTM Q)
    (p q : Q) (x z : RTMSymbol) :
    findCompFwd M p x = some (q, z) ↔ RTMTrans.comp p x z q ∈ M.rules ∧ q ≠ M.q0 := by
  rw [findCompFwd, list_findSome_of_unique M.nodup]
  · refine ⟨fun ⟨r, hm, hr⟩ => ?_, fun ⟨hm, hq0⟩ => ⟨.comp p x z q, hm, by simp [hq0]⟩⟩
    cases r with
    | move _ _ _ => cases hr
    | comp p' x' z' q' =>
      dsimp at hr; split_ifs at hr with hc; rcases hc with ⟨rfl, rfl, hq0⟩
      rcases Prod.mk.inj (Option.some.inj hr) with ⟨rfl, rfl⟩; exact ⟨hm, hq0⟩
  · intro r₁ h₁ r₂ h₂ hne hs; cases r₁ with
    | move _ _ _ => simp at hs
    | comp p₁ x₁ z₁ q₁ =>
      dsimp at hs; split_ifs at hs with hc1
      · cases r₂ with
        | move _ _ _ => rfl
        | comp p₂ x₂ z₂ q₂ =>
          dsimp; split_ifs with hc2
          · rcases M.forwardDet _ h₁ _ h₂ hne (hc1.1.trans hc2.1.symm) with
              ⟨_, _, _, _, _, _, _, e1, e2, hxne⟩
            cases e1; cases e2; exact absurd (hc1.2.1.trans hc2.2.1.symm) hxne
          · rfl
      · simp at hs

private lemma findCompBwd_eq_some_iff {Q : Type*} [DecidableEq Q] (M : QuadRTM Q)
    (p q : Q) (x z : RTMSymbol) :
    findCompBwd M q z = some (p, x) ↔ RTMTrans.comp p x z q ∈ M.rules ∧ q ≠ M.q0 := by
  rw [findCompBwd, list_findSome_of_unique M.nodup]
  · refine ⟨fun ⟨r, hm, hr⟩ => ?_, fun ⟨hm, hq0⟩ => ⟨.comp p x z q, hm, by simp [hq0]⟩⟩
    cases r with
    | move _ _ _ => cases hr
    | comp p' x' z' q' =>
      dsimp at hr; split_ifs at hr with hc; rcases hc with ⟨rfl, rfl, hq0⟩
      rcases Prod.mk.inj (Option.some.inj hr) with ⟨rfl, rfl⟩; exact ⟨hm, hq0⟩
  · intro r₁ h₁ r₂ h₂ hne hs; cases r₁ with
    | move _ _ _ => simp at hs
    | comp p₁ x₁ z₁ q₁ =>
      dsimp at hs; split_ifs at hs with hc1
      · cases r₂ with
        | move _ _ _ => rfl
        | comp p₂ x₂ z₂ q₂ =>
          dsimp; split_ifs with hc2
          · rcases M.backwardDet _ h₁ _ h₂ hne (hc1.1.trans hc2.1.symm) with
              ⟨_, _, _, _, _, _, _, e1, e2, hzne⟩
            cases e1; cases e2; exact absurd (hc1.2.1.trans hc2.2.1.symm) hzne
          · rfl
      · simp at hs

private lemma findMoveFwd_eq_some_iff {Q : Type*} [DecidableEq Q] (M : QuadRTM Q)
    (p q : Q) (d : RTMDir) :
    findMoveFwd M p = some (d, q) ↔ RTMTrans.move p d q ∈ M.rules ∧ q ≠ M.q0 := by
  rw [findMoveFwd, list_findSome_of_unique M.nodup]
  · refine ⟨fun ⟨r, hm, hr⟩ => ?_, fun ⟨hm, hq0⟩ => ⟨.move p d q, hm, by simp [hq0]⟩⟩
    cases r with
    | comp _ _ _ _ => cases hr
    | move p' d' q' =>
      dsimp at hr; split_ifs at hr with hc; rcases hc with ⟨rfl, hq0⟩
      rcases Prod.mk.inj (Option.some.inj hr) with ⟨rfl, rfl⟩; exact ⟨hm, hq0⟩
  · intro r₁ h₁ r₂ h₂ hne hs; cases r₁ with
    | comp _ _ _ _ => simp at hs
    | move p₁ d₁ q₁ =>
      dsimp at hs; split_ifs at hs with hc1
      · cases r₂ with
        | comp _ _ _ _ => rfl
        | move p₂ d₂ q₂ =>
          dsimp; split_ifs with hc2
          · rcases M.forwardDet _ h₁ _ h₂ hne (hc1.1.trans hc2.1.symm) with
              ⟨_, _, _, _, _, _, _, e1, _, _⟩
            cases e1
          · rfl
      · simp at hs

private lemma findMoveBwd_eq_some_iff {Q : Type*} [DecidableEq Q] (M : QuadRTM Q)
    (p q : Q) (d : RTMDir) :
    findMoveBwd M q = some (d, p) ↔ RTMTrans.move p d q ∈ M.rules ∧ q ≠ M.q0 := by
  rw [findMoveBwd, list_findSome_of_unique M.nodup]
  · refine ⟨fun ⟨r, hm, hr⟩ => ?_, fun ⟨hm, hq0⟩ => ⟨.move p d q, hm, by simp [hq0]⟩⟩
    cases r with
    | comp _ _ _ _ => cases hr
    | move p' d' q' =>
      dsimp at hr; split_ifs at hr with hc; rcases hc with ⟨rfl, hq0⟩
      rcases Prod.mk.inj (Option.some.inj hr) with ⟨rfl, rfl⟩; exact ⟨hm, hq0⟩
  · intro r₁ h₁ r₂ h₂ hne hs; cases r₁ with
    | comp _ _ _ _ => simp at hs
    | move p₁ d₁ q₁ =>
      dsimp at hs; split_ifs at hs with hc1
      · cases r₂ with
        | comp _ _ _ _ => rfl
        | move p₂ d₂ q₂ =>
          dsimp; split_ifs with hc2
          · rcases M.backwardDet _ h₁ _ h₂ hne (hc1.1.trans hc2.1.symm) with
              ⟨_, _, _, _, _, _, _, e1, _, _⟩
            cases e1
          · rfl
      · simp at hs

private def extFwdState {Q : Type*} [DecidableEq Q] (M : QuadRTM Q) (p : Q) : Option (ExtIn Q) :=
  if M.isCompState p then some (.read p)
  else match findMoveFwd M p with
    | some (.left, _) => some (.moveL p) | some (.right, _) => some (.moveR p)
    | some (.stay, q') => some (stateInSlot M q') | none => none

private def extBwdState {Q : Type*} [DecidableEq Q] (M : QuadRTM Q) (q : Q) : Option (ExtOut Q) :=
  if M.isCompState q = false then some (.write q)
  else match findMoveBwd M q with
    | some (.left, p) => some (.moveL p) | some (.right, p) => some (.moveR p)
    | some (.stay, p) => some (stateOutSlot M p) | none => none

private def extFwd {Q : Type*} [DecidableEq Q] (M : QuadRTM Q) : ExtOut Q → Option (ExtIn Q)
  | .start => extFwdState M M.q0
  | .hub p => if p = M.q0 ∨ p = M.qf then none else extFwdState M p
  | .read p x => (findCompFwd M p x).map fun ⟨q, z⟩ => .write q z
  | .write q => if M.isCompState q = false ∧ q ≠ M.q0 then some (stateInSlot M q) else none
  | .moveL p => match findMoveFwd M p with | some (.left, q) => some (stateInSlot M q) | _ => none
  | .moveR p => match findMoveFwd M p with | some (.right, q) => some (stateInSlot M q) | _ => none

private def extBwd {Q : Type*} [DecidableEq Q] (M : QuadRTM Q) : ExtIn Q → Option (ExtOut Q)
  | .halt => extBwdState M M.qf
  | .hub q => if q = M.q0 ∨ q = M.qf then none else extBwdState M q
  | .read p => if M.isCompState p = true ∧ p ≠ M.qf then some (stateOutSlot M p) else none
  | .write q z => (findCompBwd M q z).map fun ⟨p, x⟩ => .read p x
  | .moveL p => match findMoveFwd M p with | some (.left, _) => some (stateOutSlot M p) | _ => none
  | .moveR p => match findMoveFwd M p with | some (.right, _) => some (stateOutSlot M p) | _ => none

private lemma extFwd_stateOutSlot {Q : Type*} [DecidableEq Q] (M : QuadRTM Q)
    (p : Q) (hp : p ≠ M.qf) : extFwd M (stateOutSlot M p) = extFwdState M p := by
  unfold stateOutSlot; split_ifs with h0
  · subst h0; rfl
  · simp [extFwd, h0, hp]

private lemma extBwd_stateInSlot {Q : Type*} [DecidableEq Q] (M : QuadRTM Q)
    (q : Q) (hq : q ≠ M.q0) : extBwd M (stateInSlot M q) = extBwdState M q := by
  unfold stateInSlot; split_ifs with hf
  · subst hf; rfl
  · simp [extBwd, hq, hf]

private lemma extFwd_iff_extBwd {Q : Type*} [DecidableEq Q] (M : QuadRTM Q)
    (o : ExtOut Q) (i : ExtIn Q) : extFwd M o = some i ↔ extBwd M i = some o := by
  have hMP : ∀ p d q, findMoveFwd M p = some (d, q) →
      M.isCompState p = false ∧ p ≠ M.qf ∧ M.isCompState q = true ∧ q ≠ M.q0 := by
    intro p d q h; rcases (findMoveFwd_eq_some_iff M p q d).mp h with ⟨hm, hq0⟩
    exact ⟨(M.alternating _ hm).1, M.halt_no_out _ hm, (M.alternating _ hm).2, hq0⟩
  have hFwdState : ∀ p (_ : p ≠ M.qf),
      extFwdState M p = some i → extBwd M i = some (stateOutSlot M p) := by
    intro p hpf h; unfold extFwdState at h; split_ifs at h with hc
    · cases h; simp [extBwd, hc, hpf]
    · cases hm : findMoveFwd M p with
      | none => rw [hm] at h; cases h
      | some dq =>
        rcases dq with ⟨d, q'⟩; rw [hm] at h; rcases hMP p d q' hm with ⟨_, _, hqC, hq0⟩
        have hb := (findMoveBwd_eq_some_iff M p q' d).mpr ((findMoveFwd_eq_some_iff M p q' d).mp hm)
        cases d with
        | left => cases h; simp [extBwd, hm]
        | right => cases h; simp [extBwd, hm]
        | stay => cases h; rw [extBwd_stateInSlot M q' hq0]; simp [extBwdState, hqC, hb]
  have hBwdState : ∀ q (_ : q ≠ M.q0),
      extBwdState M q = some o → extFwd M o = some (stateInSlot M q) := by
    intro q hq0 h; unfold extBwdState at h; split_ifs at h with hc
    · cases h; simp [extFwd, hc, hq0]
    · cases hm : findMoveBwd M q with
      | none => rw [hm] at h; cases h
      | some dp =>
        rcases dp with ⟨d, p⟩; rw [hm] at h
        have hf := (findMoveFwd_eq_some_iff M p q d).mpr ((findMoveBwd_eq_some_iff M p q d).mp hm)
        rcases hMP p d q hf with ⟨hpC, hpf, _, _⟩
        cases d with
        | left => cases h; simp [extFwd, hf]
        | right => cases h; simp [extFwd, hf]
        | stay => cases h; rw [extFwd_stateOutSlot M p hpf]; simp [extFwdState, hpC, hf]
  constructor
  · intro h; cases o with
    | start => simpa [stateOutSlot] using hFwdState M.q0 M.start_ne_halt h
    | hub p =>
      simp only [extFwd] at h; split_ifs at h with hp0f
      simpa [stateOutSlot, show p ≠ M.q0 from fun he => hp0f (Or.inl he)] using
        hFwdState p (fun he => hp0f (Or.inr he)) h
    | read p x =>
      simp only [extFwd, Option.map_eq_some_iff] at h; rcases h with ⟨⟨q, z⟩, hc, rfl⟩
      have hb := (findCompBwd_eq_some_iff M p q x z).mpr ((findCompFwd_eq_some_iff M p q x z).mp hc)
      simp [extBwd, hb]
    | write q =>
      simp only [extFwd] at h; split_ifs at h with hq; cases h
      rw [extBwd_stateInSlot M q hq.2]; simp [extBwdState, hq.1]
    | moveL p =>
      simp only [extFwd] at h; cases hm : findMoveFwd M p with
      | none => rw [hm] at h; cases h
      | some dq =>
        rcases dq with ⟨d, q⟩; rw [hm] at h; cases d <;> cases h
        rcases hMP p .left q hm with ⟨_, _, hqC, hq0⟩
        rw [extBwd_stateInSlot M q hq0]
        simp [extBwdState, hqC,
          (findMoveBwd_eq_some_iff M p q .left).mpr ((findMoveFwd_eq_some_iff M p q .left).mp hm)]
    | moveR p =>
      simp only [extFwd] at h; cases hm : findMoveFwd M p with
      | none => rw [hm] at h; cases h
      | some dq =>
        rcases dq with ⟨d, q⟩; rw [hm] at h; cases d <;> cases h
        rcases hMP p .right q hm with ⟨_, _, hqC, hq0⟩
        rw [extBwd_stateInSlot M q hq0]
        simp [extBwdState, hqC,
          (findMoveBwd_eq_some_iff M p q .right).mpr ((findMoveFwd_eq_some_iff M p q .right).mp hm)]
  · intro h; cases i with
    | halt => simpa [stateInSlot] using hBwdState M.qf M.start_ne_halt.symm h
    | hub q =>
      simp only [extBwd] at h; split_ifs at h with hq0f
      simpa [stateInSlot, show q ≠ M.qf from fun he => hq0f (Or.inr he)] using
        hBwdState q (fun he => hq0f (Or.inl he)) h
    | read p =>
      simp only [extBwd] at h; split_ifs at h with hp; cases h
      rw [extFwd_stateOutSlot M p hp.2]; simp [extFwdState, hp.1]
    | write q z =>
      simp only [extBwd, Option.map_eq_some_iff] at h; rcases h with ⟨⟨p, x⟩, hc, rfl⟩
      have hf := (findCompFwd_eq_some_iff M p q x z).mpr ((findCompBwd_eq_some_iff M p q x z).mp hc)
      simp [extFwd, hf]
    | moveL p =>
      simp only [extBwd] at h; cases hm : findMoveFwd M p with
      | none => rw [hm] at h; cases h
      | some dq =>
        rcases dq with ⟨d, q⟩; rw [hm] at h; cases d <;> cases h
        rcases hMP p .left q hm with ⟨hpC, hpf, _, _⟩
        rw [extFwd_stateOutSlot M p hpf]; simp [extFwdState, hpC, hm]
    | moveR p =>
      simp only [extBwd] at h; cases hm : findMoveFwd M p with
      | none => rw [hm] at h; cases h
      | some dq =>
        rcases dq with ⟨d, q⟩; rw [hm] at h; cases d <;> cases h
        rcases hMP p .right q hm with ⟨hpC, hpf, _, _⟩
        rw [extFwd_stateOutSlot M p hpf]; simp [extFwdState, hpC, hm]

private def writeTreeIn {Q : Type*} (t : GadgetTag Q) : RTMSymbol → FlowInPort (simKind Q)
  | .blank => ⟨.write t (.blankDiv 0), ()⟩ | .one => ⟨.write t .oneShift, ()⟩
  | .zero => ⟨.write t .assert1, true⟩

private def extInPort {Q : Type*} : ExtIn Q → FlowInPort (simKind Q)
  | .halt => ⟨.halt, ()⟩ | .hub q => ⟨.hub q 0, ()⟩ | .read q => ⟨.read (.comp q) .mult1, ()⟩
  | .write q z => writeTreeIn (.comp q) z | .moveL q => ⟨.moveLPre q, ()⟩
  | .moveR q => ⟨.read (.moveR q) .mult1, ()⟩

private def extOutPort {Q : Type*} : ExtOut Q → FlowOutPort (simKind Q)
  | .start => ⟨.start, ()⟩ | .hub q => ⟨.hub q 3, ()⟩
  | .read q .blank => ⟨.read (.comp q) .multBlank, ()⟩
  | .read q .one => ⟨.read (.comp q) .shiftOne, ()⟩
  | .read q .zero => ⟨.read (.comp q) .test2, true⟩
  | .write q => ⟨.write (.comp q) (.endDiv 4), ()⟩
  | .moveL q => ⟨.write (.moveL q) (.endDiv 4), ()⟩ | .moveR q => ⟨.moveRPost q 2, ()⟩

private def matchExtFwd {Q : Type*} [DecidableEq Q] (M : QuadRTM Q) (o : ExtOut Q) :
    FlowInPort (simKind Q) :=
  match extFwd M o with | some i => extInPort i | none => ⟨.sink o, false⟩

private def matchExtBwd {Q : Type*} [DecidableEq Q] (M : QuadRTM Q) (i : ExtIn Q) :
    FlowOutPort (simKind Q) :=
  match extBwd M i with | some o => extOutPort o | none => ⟨.src i, false⟩

private def matchSrcOut {Q : Type*} [DecidableEq Q] (M : QuadRTM Q) (i : ExtIn Q) :
    FlowInPort (simKind Q) :=
  match extBwd M i with | some o => ⟨.sink o, false⟩ | none => extInPort i

private def matchSinkIn {Q : Type*} [DecidableEq Q] (M : QuadRTM Q) (o : ExtOut Q) :
    FlowOutPort (simKind Q) :=
  match extFwd M o with | some i => ⟨.src i, false⟩ | none => extOutPort o

private def readTagExit {Q : Type*} [DecidableEq Q] (M : QuadRTM Q)
    (t : GadgetTag Q) (x : RTMSymbol) : FlowInPort (simKind Q) :=
  match t with
  | .comp q => matchExtFwd M (.read q x)
  | .moveL q => ⟨.moveLMid q x 0, ()⟩ | .moveR q => ⟨.moveRMid q x 0, ()⟩

private def writeTagEntry {Q : Type*} [DecidableEq Q] (M : QuadRTM Q)
    (t : GadgetTag Q) (z : RTMSymbol) : FlowOutPort (simKind Q) :=
  match t with
  | .comp q => matchExtBwd M (.write q z)
  | .moveL q => ⟨.moveLMid q z 4, ()⟩ | .moveR q => ⟨.moveRMid q z 2, ()⟩

private def simWireFwd {Q : Type*} [DecidableEq Q] (M : QuadRTM Q) :
    FlowOutPort (simKind Q) → FlowInPort (simKind Q)
  | ⟨.start, ()⟩ => matchExtFwd M .start | ⟨.halt, o⟩ => Empty.elim o
  | ⟨.hub q i, ()⟩ =>
    if h : i.1 < 3 then ⟨.hub q ⟨i.1 + 1, by omega⟩, ()⟩ else matchExtFwd M (.hub q)
  | ⟨.read t .mult1, ()⟩ => ⟨.read t .test1, ()⟩
  | ⟨.read t .test1, true⟩ => ⟨.read t .mult2, ()⟩
  | ⟨.read t .test1, false⟩ => ⟨.read t .shiftBlank, ()⟩
  | ⟨.read t .shiftBlank, ()⟩ => ⟨.read t .multBlank, ()⟩
  | ⟨.read t .multBlank, ()⟩ => readTagExit M t .blank
  | ⟨.read t .mult2, ()⟩ => ⟨.read t .test2, ()⟩
  | ⟨.read t .test2, true⟩ => readTagExit M t .zero
  | ⟨.read t .test2, false⟩ => ⟨.read t .shiftOne, ()⟩
  | ⟨.read t .shiftOne, ()⟩ => readTagExit M t .one
  | ⟨.write t (.blankDiv i), ()⟩ =>
    if h : i.1 < 4 then ⟨.write t (.blankDiv ⟨i.1 + 1, by omega⟩), ()⟩
    else ⟨.write t .blankShift, ()⟩
  | ⟨.write t .blankShift, ()⟩ => ⟨.write t .assert2, false⟩
  | ⟨.write t .oneShift, ()⟩ => ⟨.write t .assert1, false⟩
  | ⟨.write t .assert1, ()⟩ => ⟨.write t (.midDiv 0), ()⟩
  | ⟨.write t (.midDiv i), ()⟩ =>
    if h : i.1 < 4 then ⟨.write t (.midDiv ⟨i.1 + 1, by omega⟩), ()⟩
    else ⟨.write t .assert2, true⟩
  | ⟨.write t .assert2, ()⟩ => ⟨.write t (.endDiv 0), ()⟩
  | ⟨.write t (.endDiv i), ()⟩ =>
    if h : i.1 < 4 then ⟨.write t (.endDiv ⟨i.1 + 1, by omega⟩), ()⟩
    else match t with
      | .comp q => matchExtFwd M (.write q) | .moveL q => matchExtFwd M (.moveL q)
      | .moveR q => ⟨.moveRPost q 0, ()⟩
  | ⟨.moveLPre q, ()⟩ => ⟨.read (.moveL q) .mult1, ()⟩
  | ⟨.moveLMid q s i, ()⟩ =>
    if h : i.1 < 4 then ⟨.moveLMid q s ⟨i.1 + 1, by omega⟩, ()⟩ else writeTreeIn (.moveL q) s
  | ⟨.moveRMid q s i, ()⟩ =>
    if h : i.1 < 2 then ⟨.moveRMid q s ⟨i.1 + 1, by omega⟩, ()⟩ else writeTreeIn (.moveR q) s
  | ⟨.moveRPost q i, ()⟩ =>
    if h : i.1 < 2 then ⟨.moveRPost q ⟨i.1 + 1, by omega⟩, ()⟩ else matchExtFwd M (.moveR q)
  | ⟨.sink o, ()⟩ => ⟨.sink o, true⟩
  | ⟨.src i, true⟩ => ⟨.src i, ()⟩ | ⟨.src i, false⟩ => matchSrcOut M i

private def simWireBwd {Q : Type*} [DecidableEq Q] (M : QuadRTM Q) :
    FlowInPort (simKind Q) → FlowOutPort (simKind Q)
  | ⟨.start, inp⟩ => Empty.elim inp | ⟨.halt, ()⟩ => matchExtBwd M .halt
  | ⟨.hub q i, ()⟩ =>
    if h : 0 < i.1 then ⟨.hub q ⟨i.1 - 1, by omega⟩, ()⟩ else matchExtBwd M (.hub q)
  | ⟨.read (.comp q) .mult1, ()⟩ => matchExtBwd M (.read q)
  | ⟨.read (.moveL q) .mult1, ()⟩ => ⟨.moveLPre q, ()⟩
  | ⟨.read (.moveR q) .mult1, ()⟩ => matchExtBwd M (.moveR q)
  | ⟨.read t .test1, ()⟩ => ⟨.read t .mult1, ()⟩
  | ⟨.read t .shiftBlank, ()⟩ => ⟨.read t .test1, false⟩
  | ⟨.read t .multBlank, ()⟩ => ⟨.read t .shiftBlank, ()⟩
  | ⟨.read t .mult2, ()⟩ => ⟨.read t .test1, true⟩
  | ⟨.read t .test2, ()⟩ => ⟨.read t .mult2, ()⟩
  | ⟨.read t .shiftOne, ()⟩ => ⟨.read t .test2, false⟩
  | ⟨.write t (.blankDiv i), ()⟩ =>
    if h : 0 < i.1 then ⟨.write t (.blankDiv ⟨i.1 - 1, by omega⟩), ()⟩
    else writeTagEntry M t .blank
  | ⟨.write t .blankShift, ()⟩ => ⟨.write t (.blankDiv 4), ()⟩
  | ⟨.write t .oneShift, ()⟩ => writeTagEntry M t .one
  | ⟨.write t .assert1, true⟩ => writeTagEntry M t .zero
  | ⟨.write t .assert1, false⟩ => ⟨.write t .oneShift, ()⟩
  | ⟨.write t (.midDiv i), ()⟩ =>
    if h : 0 < i.1 then ⟨.write t (.midDiv ⟨i.1 - 1, by omega⟩), ()⟩ else ⟨.write t .assert1, ()⟩
  | ⟨.write t .assert2, true⟩ => ⟨.write t (.midDiv 4), ()⟩
  | ⟨.write t .assert2, false⟩ => ⟨.write t .blankShift, ()⟩
  | ⟨.write t (.endDiv i), ()⟩ =>
    if h : 0 < i.1 then ⟨.write t (.endDiv ⟨i.1 - 1, by omega⟩), ()⟩ else ⟨.write t .assert2, ()⟩
  | ⟨.moveLPre q, ()⟩ => matchExtBwd M (.moveL q)
  | ⟨.moveLMid q s i, ()⟩ =>
    if h : 0 < i.1 then ⟨.moveLMid q s ⟨i.1 - 1, by omega⟩, ()⟩
    else match s with
      | .blank => ⟨.read (.moveL q) .multBlank, ()⟩ | .one => ⟨.read (.moveL q) .shiftOne, ()⟩
      | .zero => ⟨.read (.moveL q) .test2, true⟩
  | ⟨.moveRMid q s i, ()⟩ =>
    if h : 0 < i.1 then ⟨.moveRMid q s ⟨i.1 - 1, by omega⟩, ()⟩
    else match s with
      | .blank => ⟨.read (.moveR q) .multBlank, ()⟩ | .one => ⟨.read (.moveR q) .shiftOne, ()⟩
      | .zero => ⟨.read (.moveR q) .test2, true⟩
  | ⟨.moveRPost q i, ()⟩ =>
    if h : 0 < i.1 then ⟨.moveRPost q ⟨i.1 - 1, by omega⟩, ()⟩
    else ⟨.write (.moveR q) (.endDiv 4), ()⟩
  | ⟨.sink o, true⟩ => ⟨.sink o, ()⟩ | ⟨.sink o, false⟩ => matchSinkIn M o
  | ⟨.src i, ()⟩ => ⟨.src i, true⟩

private lemma simWireBwd_extInPort {Q : Type*} [DecidableEq Q] (M : QuadRTM Q) (i : ExtIn Q) :
    simWireBwd M (extInPort i) = matchExtBwd M i := by
  cases i with | write _ z => cases z <;> rfl | _ => rfl

private lemma simWireFwd_extOutPort {Q : Type*} [DecidableEq Q] (M : QuadRTM Q) (o : ExtOut Q) :
    simWireFwd M (extOutPort o) = matchExtFwd M o := by
  cases o with | read _ x => cases x <;> rfl | _ => rfl

private lemma simWireBwd_matchExtFwd {Q : Type*} [DecidableEq Q] (M : QuadRTM Q) (o : ExtOut Q) :
    simWireBwd M (matchExtFwd M o) = extOutPort o := by
  unfold matchExtFwd; cases h : extFwd M o with
  | none => simp only [simWireBwd, matchSinkIn, h]
  | some i => rw [simWireBwd_extInPort]; simp [matchExtBwd, (extFwd_iff_extBwd M o i).mp h]

private lemma simWireBwd_matchSrcOut {Q : Type*} [DecidableEq Q] (M : QuadRTM Q) (i : ExtIn Q) :
    simWireBwd M (matchSrcOut M i) = ⟨.src i, false⟩ := by
  unfold matchSrcOut; cases h : extBwd M i with
  | none => rw [simWireBwd_extInPort]; simp [matchExtBwd, h]
  | some o => simp [simWireBwd, matchSinkIn, (extFwd_iff_extBwd M o i).mpr h]

private lemma simWireFwd_matchExtBwd {Q : Type*} [DecidableEq Q] (M : QuadRTM Q) (i : ExtIn Q) :
    simWireFwd M (matchExtBwd M i) = extInPort i := by
  unfold matchExtBwd; cases h : extBwd M i with
  | none => simp only [simWireFwd, matchSrcOut, h]
  | some o => rw [simWireFwd_extOutPort]; simp [matchExtFwd, (extFwd_iff_extBwd M o i).mpr h]

private lemma simWireFwd_matchSinkIn {Q : Type*} [DecidableEq Q] (M : QuadRTM Q) (o : ExtOut Q) :
    simWireFwd M (matchSinkIn M o) = ⟨.sink o, false⟩ := by
  unfold matchSinkIn; cases h : extFwd M o with
  | none => rw [simWireFwd_extOutPort]; simp [matchExtFwd, h]
  | some i => simp [simWireFwd, matchSrcOut, (extFwd_iff_extBwd M o i).mp h]

private lemma simWire_left_inv {Q : Type*} [DecidableEq Q] (M : QuadRTM Q)
    (p : FlowOutPort (simKind Q)) : simWireBwd M (simWireFwd M p) = p := by
  rcases p with ⟨v, o⟩; cases v with
  | start => cases o; exact simWireBwd_matchExtFwd M .start
  | halt => exact Empty.elim o
  | hub q i =>
    cases o; fin_cases i <;> (first | rfl | exact simWireBwd_matchExtFwd M (.hub q))
  | read t r =>
    cases r with
    | multBlank =>
      cases o; cases t <;> (first | rfl | exact simWireBwd_matchExtFwd M (.read _ .blank))
    | shiftOne =>
      cases o; cases t <;> (first | rfl | exact simWireBwd_matchExtFwd M (.read _ .one))
    | test2 =>
      cases o
      · cases t <;> rfl
      · cases t <;> (first | rfl | exact simWireBwd_matchExtFwd M (.read _ .zero))
    | _ => cases o <;> cases t <;> rfl
  | write t w =>
    cases w with
    | blankDiv i | midDiv i => cases o; fin_cases i <;> rfl
    | endDiv i =>
      cases o; fin_cases i <;> try rfl
      cases t with
      | comp q => exact simWireBwd_matchExtFwd M (.write q)
      | moveL q => exact simWireBwd_matchExtFwd M (.moveL q)
      | moveR _ => rfl
    | _ => cases o; rfl
  | moveLPre _ => cases o; rfl
  | moveLMid _ s i => cases s <;> cases o <;> fin_cases i <;> rfl
  | moveRMid _ s i => cases s <;> cases o <;> fin_cases i <;> rfl
  | moveRPost q i =>
    cases o; fin_cases i <;> (first | rfl | exact simWireBwd_matchExtFwd M (.moveR q))
  | sink _ => cases o; rfl
  | src x =>
    cases o
    · exact simWireBwd_matchSrcOut M x
    · rfl

private lemma simWire_right_inv {Q : Type*} [DecidableEq Q] (M : QuadRTM Q)
    (p : FlowInPort (simKind Q)) : simWireFwd M (simWireBwd M p) = p := by
  rcases p with ⟨v, i⟩; cases v with
  | start => exact Empty.elim i
  | halt => cases i; exact simWireFwd_matchExtBwd M .halt
  | hub q j =>
    cases i; fin_cases j <;> (first | rfl | exact simWireFwd_matchExtBwd M (.hub q))
  | read t r =>
    cases r with
    | mult1 =>
      cases i; cases t with
      | comp q => exact simWireFwd_matchExtBwd M (.read q)
      | moveL _ => rfl
      | moveR q => exact simWireFwd_matchExtBwd M (.moveR q)
    | _ => cases i; cases t <;> rfl
  | write t w =>
    cases w with
    | blankDiv j =>
      cases i; fin_cases j <;> try rfl
      cases t <;> (first | rfl | exact simWireFwd_matchExtBwd M (.write _ .blank))
    | oneShift =>
      cases i; cases t <;> (first | rfl | exact simWireFwd_matchExtBwd M (.write _ .one))
    | assert1 =>
      cases i
      · rfl
      · cases t <;> (first | rfl | exact simWireFwd_matchExtBwd M (.write _ .zero))
    | midDiv j | endDiv j => cases i; fin_cases j <;> rfl
    | blankShift => cases i; rfl
    | assert2 => cases i <;> rfl
  | moveLPre q => cases i; exact simWireFwd_matchExtBwd M (.moveL q)
  | moveLMid _ s j => cases s <;> cases i <;> fin_cases j <;> rfl
  | moveRMid _ s j => cases s <;> cases i <;> fin_cases j <;> rfl
  | moveRPost _ j => cases i; fin_cases j <;> rfl
  | sink o =>
    cases i
    · exact simWireFwd_matchSinkIn M o
    · rfl
  | src _ => cases i; rfl

/-- Explicit finite `Red-2-LRFC` simulating an alternating quadruple-form reversible Turing
machine `M` (`05-2LRFC-Completeness.tex:38-113`). -/
def simRed2LRFC {Q : Type*} [DecidableEq Q] (M : QuadRTM Q) : Red2LRFC (SimVertex Q) where
  kind := simKind Q
  start := .start
  halt := .halt
  kind_start := rfl
  kind_halt := rfl
  unique_start v hv := by
    cases v with
    | start => rfl | read _ r => cases r <;> cases hv | write _ w => cases w <;> cases hv
    | _ => cases hv
  unique_halt v hv := by
    cases v with
    | halt => rfl | read _ r => cases r <;> cases hv | write _ w => cases w <;> cases hv
    | _ => cases hv
  wire := ⟨simWireFwd M, simWireBwd M, simWire_left_inv M, simWire_right_inv M⟩

/-! ### Safety Invariants, Macro-Step Simulation, and Theorem 1 -/

private def NotInt (x : ℚ) : Prop := ∀ n : ℤ, x ≠ n

private lemma NotInt.neg {x : ℚ} (h : NotInt x) : NotInt (-x) :=
  fun n heq => h (-n) (by push_cast; linarith)

private lemma NotInt.add_one {x : ℚ} (h : NotInt x) : NotInt (x + 1) :=
  fun n heq => h (n - 1) (by push_cast; linarith)

private lemma NotInt.div_two {x : ℚ} (h : NotInt x) : NotInt (x / 2) :=
  fun n heq => h (2 * n) (by push_cast; linarith)

private lemma NotInt.div_four {x : ℚ} (h : NotInt x) : NotInt (x / 4) :=
  fun n heq => h (4 * n) (by push_cast; linarith)

/-- Boundedness and non-integrality invariant satisfied by every reachable configuration of
`simRed2LRFC M` (`05-2LRFC-Completeness.tex:36`). -/
def SafeCoord (p : ℚ × ℚ) : Prop :=
  -2 < p.1 ∧ p.1 < 2 ∧ -2 < p.2 ∧ p.2 < 2 ∧ (∀ n : ℤ, p.1 ≠ n) ∧ (∀ n : ℤ, p.2 ≠ n)

private lemma safeCoord_encodeTape (T : Turing.Tape RTMSymbol) : SafeCoord (encodeTape T) := by
  have h1p := encodeHalf_pos (T.right.cons T.head); have h1l := encodeHalf_le (T.right.cons T.head)
  have h2p := encodeHalf_pos T.left; have h2l := encodeHalf_le T.left
  rw [← encodeTape_fst_eq_cons] at h1p h1l; rw [← encodeTape_snd] at h2p h2l
  exact ⟨by linarith, by linarith, by linarith, by linarith,
    by rw [encodeTape_fst_eq_cons]; exact encodeHalf_not_int _,
    by rw [encodeTape_snd]; exact encodeHalf_not_int _⟩

private def SafeEval {V : Type*} (F : Red2LRFC V) (c₁ : FlowConfig F)
    (res : Option (FlowConfig F)) (k : ℕ) : Prop :=
  F.evalSteps (RedOp.applyScaled 1) (fun _ p => decide (p.1 < 1)) k c₁ = res ∧
  ∀ j < k, ∃ c,
    F.evalSteps (RedOp.applyScaled 1) (fun _ p => decide (p.1 < 1)) j c₁ = some c ∧
    c.1 ≠ F.haltInPort ∧ SafeCoord c.2

private lemma SafeEval.refl {V : Type*} (F : Red2LRFC V) (c : FlowConfig F) :
    SafeEval F c (some c) 0 :=
  ⟨by simp [RevFlowchart.evalSteps_zero], fun _ hj => absurd hj (Nat.not_lt_zero _)⟩

private lemma SafeEval.single {V : Type*} (F : Red2LRFC V) {c₁ : FlowConfig F}
    {res : Option (FlowConfig F)} (hstep : F.stepScaled 1 c₁ = res)
    (hne : c₁.1 ≠ F.haltInPort) (hsafe : SafeCoord c₁.2) : SafeEval F c₁ res 1 := by
  refine ⟨by simpa [RevFlowchart.evalSteps_succ, RevFlowchart.evalSteps_zero,
    Red2LRFC.stepScaled_eq] using hstep, fun j hj => ?_⟩
  have hj0 : j = 0 := Nat.lt_one_iff.mp hj; subst hj0
  exact ⟨c₁, by simp [RevFlowchart.evalSteps_zero], hne, hsafe⟩

private lemma SafeEval.trans {V : Type*} (F : Red2LRFC V) {c₁ c₂ : FlowConfig F}
    {res : Option (FlowConfig F)} {k₁ k₂ : ℕ}
    (h₁ : SafeEval F c₁ (some c₂) k₁) (h₂ : SafeEval F c₂ res k₂) :
    SafeEval F c₁ res (k₁ + k₂) := by
  refine ⟨by rw [RevFlowchart.evalSteps_add, h₁.1]; exact h₂.1, fun j hj => ?_⟩
  by_cases hlt : j < k₁
  · exact h₁.2 j hlt
  · rcases h₂.2 (j - k₁) (by omega) with ⟨c, hc, hne, hs⟩
    exact ⟨c, by rw [show j = k₁ + (j - k₁) by omega, RevFlowchart.evalSteps_add, h₁.1]; exact hc,
      hne, hs⟩

private lemma port_ne_halt {V : Type*} (F : Red2LRFC V) (v : V) (hv : v ≠ F.halt)
    (i : (F.kind v).InIdx) : (⟨v, i⟩ : FlowInPort F.kind) ≠ F.haltInPort := by
  rw [RevFlowchart.haltInPort_eq]; exact fun h => hv (congrArg Sigma.fst h)

private lemma stepSafe {V : Type*} (F : Red2LRFC V) (v : V) (op : RedOp)
    (hv : F.kind v = .step op) (hne : v ≠ F.halt) (w : FlowInPort F.kind) (p q : ℚ × ℚ)
    (hw : F.wire ⟨v, cast (by rw [hv]; rfl) ()⟩ = w) (hpq : op.applyScaled 1 p = q)
    (hs : SafeCoord p) : SafeEval F (⟨v, cast (by rw [hv]; rfl) ()⟩, p) (some (w, q)) 1 := by
  refine SafeEval.single F ?_ (port_ne_halt F v hne _) hs
  rw [Red2LRFC.stepScaled_eq, RevFlowchart.step_step F _ _ v op hv, hw, hpq]

private lemma testSafe {V : Type*} (F : Red2LRFC V) (v : V) (hv : F.kind v = .test ())
    (hne : v ≠ F.halt) (b : Bool) (w : FlowInPort F.kind) (p : ℚ × ℚ)
    (hb : decide (p.1 < 1) = b) (hw : F.wire ⟨v, cast (by rw [hv]; rfl) b⟩ = w)
    (hs : SafeCoord p) : SafeEval F (⟨v, cast (by rw [hv]; rfl) ()⟩, p) (some (w, p)) 1 := by
  refine SafeEval.single F ?_ (port_ne_halt F v hne _) hs
  rw [Red2LRFC.stepScaled_eq, RevFlowchart.step_test F _ _ v () hv, hb, hw]

private lemma assertSafe {V : Type*} (F : Red2LRFC V) (v : V) (hv : F.kind v = .assert ())
    (hne : v ≠ F.halt) (b : Bool) (w : FlowInPort F.kind) (p : ℚ × ℚ)
    (hb : decide (p.1 < 1) = b) (hw : F.wire ⟨v, cast (by rw [hv]; rfl) ()⟩ = w)
    (hs : SafeCoord p) : SafeEval F (⟨v, cast (by rw [hv]; rfl) b⟩, p) (some (w, p)) 1 := by
  refine SafeEval.single F ?_ (port_ne_halt F v hne _) hs
  rw [Red2LRFC.stepScaled_eq, RevFlowchart.step_assert F _ _ v () hv b p, hb, hw]
  simp

private lemma switch3_safe {V : Type*} (F : Red2LRFC V) (v₀ v₁ v₂ : V)
    (h₀ : F.kind v₀ = .step .switch) (h₁ : F.kind v₁ = .step .switch)
    (h₂ : F.kind v₂ = .step .switch) (n₀ : v₀ ≠ F.halt) (n₁ : v₁ ≠ F.halt) (n₂ : v₂ ≠ F.halt)
    (w₀ : F.wire ⟨v₀, cast (by rw [h₀]; rfl) ()⟩ = ⟨v₁, cast (by rw [h₁]; rfl) ()⟩)
    (w₁ : F.wire ⟨v₁, cast (by rw [h₁]; rfl) ()⟩ = ⟨v₂, cast (by rw [h₂]; rfl) ()⟩)
    (w₂ : FlowInPort F.kind) (hw₂ : F.wire ⟨v₂, cast (by rw [h₂]; rfl) ()⟩ = w₂)
    (y θ : ℚ) (hs : SafeCoord (y, θ)) :
    SafeEval F (⟨v₀, cast (by rw [h₀]; rfl) ()⟩, (y, θ)) (some (w₂, (-θ, y))) 3 := by
  rcases hs with ⟨hy1, hy2, hθ1, hθ2, hyN, hθN⟩
  have s0 := stepSafe F v₀ .switch h₀ n₀ _ (y, θ) (θ, -y) w₀ (RedOp.applyScaled_switch 1 _)
    ⟨hy1, hy2, hθ1, hθ2, hyN, hθN⟩
  have s1 := stepSafe F v₁ .switch h₁ n₁ _ (θ, -y) (-y, -θ) w₁ (RedOp.applyScaled_switch 1 _)
    ⟨hθ1, hθ2, by linarith, by linarith, hθN, NotInt.neg hyN⟩
  have s2 := stepSafe F v₂ .switch h₂ n₂ w₂ (-y, -θ) (-θ, y) hw₂
    (by simp [RedOp.applyScaled_switch])
    ⟨by linarith, by linarith, by linarith, by linarith, NotInt.neg hyN, NotInt.neg hθN⟩
  exact (s0.trans F s1).trans F s2

private lemma divChain_safe {V : Type*} (F : Red2LRFC V) (f : Fin 5 → V)
    (h0 : F.kind (f 0) = .step .switch) (h1 : F.kind (f 1) = .step .switch)
    (h2 : F.kind (f 2) = .step .switch) (h3 : F.kind (f 3) = .step .mult)
    (h4 : F.kind (f 4) = .step .switch) (hne : ∀ i, f i ≠ F.halt)
    (w0 : F.wire ⟨f 0, cast (by rw [h0]; rfl) ()⟩ = ⟨f 1, cast (by rw [h1]; rfl) ()⟩)
    (w1 : F.wire ⟨f 1, cast (by rw [h1]; rfl) ()⟩ = ⟨f 2, cast (by rw [h2]; rfl) ()⟩)
    (w2 : F.wire ⟨f 2, cast (by rw [h2]; rfl) ()⟩ = ⟨f 3, cast (by rw [h3]; rfl) ()⟩)
    (w3 : F.wire ⟨f 3, cast (by rw [h3]; rfl) ()⟩ = ⟨f 4, cast (by rw [h4]; rfl) ()⟩)
    (y θ : ℚ) (hy1 : -2 < y) (hy2 : y < 2) (hθ1 : -1 < θ) (hθ2 : θ < 1)
    (hyN : NotInt y) (hθN : NotInt θ) (h2θN : NotInt (2 * θ)) :
    SafeEval F (⟨f 0, cast (by rw [h0]; rfl) ()⟩, (y, θ))
      (some (F.wire ⟨f 4, cast (by rw [h4]; rfl) ()⟩, (y / 2, 2 * θ))) 5 := by
  have s012 := switch3_safe F (f 0) (f 1) (f 2) h0 h1 h2 (hne 0) (hne 1) (hne 2) w0 w1 _ w2
    y θ ⟨hy1, hy2, by linarith, by linarith, hyN, hθN⟩
  have s3 := stepSafe F (f 3) .mult h3 (hne 3) _ (-θ, y) (-2 * θ, y / 2) w3
    (by rw [RedOp.applyScaled_mult]; ext <;> ring) ⟨by linarith, by linarith, hy1, hy2, hθN.neg,
      hyN⟩
  have hneg2θ : NotInt (-2 * θ) := by
    have : -2 * θ = -(2 * θ) := by ring
    rw [this]; exact h2θN.neg
  have s4 := stepSafe F (f 4) .switch h4 (hne 4) _ (-2 * θ, y / 2) (y / 2, 2 * θ) rfl
    (by rw [RedOp.applyScaled_switch]; ext <;> ring)
    ⟨by linarith, by linarith, by linarith, by linarith, hneg2θ, hyN.div_two⟩
  exact (s012.trans F s3).trans F s4

private lemma readTree_safe {Q : Type*} [DecidableEq Q] (M : QuadRTM Q)
    (t : GadgetTag Q) (l : Turing.ListBlank RTMSymbol) (θ : ℚ)
    (hθ1 : -2 / 3 ≤ θ) (hθ2 : θ ≤ 2 / 3) (hθN : NotInt θ) :
    ∃ k > 0, SafeEval (simRed2LRFC M) (⟨.read t .mult1, ()⟩, (encodeHalf l, θ))
      (some (readTagExit M t l.head, (encodeHalf l.tail, θ / 4))) k := by
  set F := simRed2LRFC M
  have hyP := encodeHalf_pos l; have hyL := encodeHalf_le l
  have htP := encodeHalf_pos l.tail; have htL := encodeHalf_le l.tail
  have hht := encodeHalf_head_tail l
  have s0 := stepSafe F (.read t .mult1) .mult rfl (by simp [F, simRed2LRFC]) _
    (encodeHalf l, θ) (2 * encodeHalf l, θ / 2) rfl (RedOp.applyScaled_mult 1 _)
    ⟨by linarith, by linarith, by linarith, by linarith, encodeHalf_not_int l, hθN⟩
  have hsMid : SafeCoord (2 * encodeHalf l, θ / 2) :=
    ⟨by linarith, by linarith, by linarith, by linarith, two_mul_encodeHalf_not_int l, hθN.div_two⟩
  cases hh : l.head with
  | blank =>
    rw [hh] at hht; simp only [RTMSymbol.val_blank] at hht
    have s1 := testSafe F (.read t .test1) rfl (by simp [F, simRed2LRFC]) false _
      (2 * encodeHalf l, θ / 2) (by rw [decide_eq_false_iff_not]; linarith) rfl hsMid
    have s2 := stepSafe F (.read t .shiftBlank) .shiftDown rfl (by simp [F, simRed2LRFC]) _
      (2 * encodeHalf l, θ / 2) (encodeHalf l.tail / 2, θ / 2) rfl
      (by rw [RedOp.applyScaled_shiftDown]; ext <;> linarith) hsMid
    have s3 := stepSafe F (.read t .multBlank) .mult rfl (by simp [F, simRed2LRFC]) _
      (encodeHalf l.tail / 2, θ / 2) (encodeHalf l.tail, θ / 4) rfl
      (by rw [RedOp.applyScaled_mult]; ext <;> ring)
      ⟨by linarith, by linarith, by linarith, by linarith,
        NotInt.div_two (encodeHalf_not_int l.tail), hθN.div_two⟩
    exact ⟨4, by omega, ((s0.trans F s1).trans F s2).trans F s3⟩
  | one =>
    rw [hh] at hht; simp only [RTMSymbol.val_one] at hht
    have h1N : NotInt (1 + encodeHalf l.tail) := by
      have : 1 + encodeHalf l.tail = encodeHalf l.tail + 1 := by ring
      rw [this]; exact NotInt.add_one (encodeHalf_not_int l.tail)
    have hs1 : SafeCoord (1 + encodeHalf l.tail, θ / 4) :=
      ⟨by linarith, by linarith, by linarith, by linarith, h1N, hθN.div_four⟩
    have s1 := testSafe F (.read t .test1) rfl (by simp [F, simRed2LRFC]) true _
      (2 * encodeHalf l, θ / 2) (by rw [decide_eq_true_eq]; linarith) rfl hsMid
    have s2 := stepSafe F (.read t .mult2) .mult rfl (by simp [F, simRed2LRFC]) _
      (2 * encodeHalf l, θ / 2) (1 + encodeHalf l.tail, θ / 4) rfl
      (by rw [RedOp.applyScaled_mult]; ext <;> linarith) hsMid
    have s3 := testSafe F (.read t .test2) rfl (by simp [F, simRed2LRFC]) false _
      (1 + encodeHalf l.tail, θ / 4) (by rw [decide_eq_false_iff_not]; linarith) rfl hs1
    have s4 := stepSafe F (.read t .shiftOne) .shiftDown rfl (by simp [F, simRed2LRFC]) _
      (1 + encodeHalf l.tail, θ / 4) (encodeHalf l.tail, θ / 4) rfl
      (by rw [RedOp.applyScaled_shiftDown]; ext <;> ring) hs1
    exact ⟨5, by omega, (((s0.trans F s1).trans F s2).trans F s3).trans F s4⟩
  | zero =>
    rw [hh] at hht; simp only [RTMSymbol.val_zero] at hht
    have s1 := testSafe F (.read t .test1) rfl (by simp [F, simRed2LRFC]) true _
      (2 * encodeHalf l, θ / 2) (by rw [decide_eq_true_eq]; linarith) rfl hsMid
    have s2 := stepSafe F (.read t .mult2) .mult rfl (by simp [F, simRed2LRFC]) _
      (2 * encodeHalf l, θ / 2) (encodeHalf l.tail, θ / 4) rfl
      (by rw [RedOp.applyScaled_mult]; ext <;> linarith) hsMid
    have s3 := testSafe F (.read t .test2) rfl (by simp [F, simRed2LRFC]) true _
      (encodeHalf l.tail, θ / 4) (by rw [decide_eq_true_eq]; linarith) rfl
      ⟨by linarith, by linarith, by linarith, by linarith, encodeHalf_not_int l.tail, hθN.div_four⟩
    exact ⟨4, by omega, ((s0.trans F s1).trans F s2).trans F s3⟩

private lemma writeTree_safe {Q : Type*} [DecidableEq Q] (M : QuadRTM Q)
    (t : GadgetTag Q) (z : RTMSymbol) (y θ : ℚ) (hyP : 0 < y) (hyL : y ≤ 2 / 3)
    (hθ1 : -1 / 6 ≤ θ) (hθ2 : θ ≤ 1 / 6) (hyN : NotInt y) (h4θN : NotInt (4 * θ)) :
    ∃ k > 0, SafeEval (simRed2LRFC M) (writeTreeIn t z, (y, θ))
      (some (simWireFwd M ⟨.write t (.endDiv 4), ()⟩, (((z.val : ℚ) + y) / 4, 4 * θ))) k := by
  set F := simRed2LRFC M
  have h2θN : NotInt (2 * θ) := by
    have : 2 * θ = (4 * θ) / 2 := by ring
    rw [this]; exact h4θN.div_two
  have hθN : NotInt θ := by
    have : θ = (4 * θ) / 4 := by ring
    rw [this]; exact h4θN.div_four
  have h22θN : NotInt (2 * (2 * θ)) := by
    have : 2 * (2 * θ) = 4 * θ := by ring
    rw [this]; exact h4θN
  have hEnd : ∀ (u : ℚ) (b : Bool), -2 < u → u < 2 → decide (u < 1) = b → NotInt u →
      SafeEval F (⟨.write t .assert2, b⟩, (u, 2 * θ))
        (some (simWireFwd M ⟨.write t (.endDiv 4), ()⟩, (u / 2, 4 * θ))) 6 := by
    intro u b hu1 hu2 hb huN
    have sA := assertSafe F (.write t .assert2) rfl (by simp [F, simRed2LRFC]) b _ (u, 2 * θ) hb rfl
      ⟨hu1, hu2, by linarith, by linarith, huN, h2θN⟩
    have d2 := divChain_safe F (fun i => .write t (.endDiv i)) rfl rfl rfl rfl rfl
      (fun _ => by simp [F, simRed2LRFC]) rfl rfl rfl rfl u (2 * θ)
      hu1 hu2 (by linarith) (by linarith) huN h2θN h22θN
    have h4eq : (u / 2, 2 * (2 * θ)) = (u / 2, 4 * θ) := by ext <;> ring
    rw [h4eq] at d2; exact sA.trans F d2
  cases z with
  | blank =>
    have d1 := divChain_safe F (fun i => .write t (.blankDiv i)) rfl rfl rfl rfl rfl
      (fun _ => by simp [F, simRed2LRFC]) rfl rfl rfl rfl
      y θ (by linarith) (by linarith) (by linarith) (by linarith) hyN hθN h2θN
    have sS := stepSafe F (.write t .blankShift) .shiftUp rfl (by simp [F, simRed2LRFC]) _
      (y / 2, 2 * θ) (y / 2 + 1, 2 * θ) rfl (RedOp.applyScaled_shiftUp 1 _)
      ⟨by linarith, by linarith, by linarith, by linarith, hyN.div_two, h2θN⟩
    have sE := hEnd (y / 2 + 1) false (by linarith) (by linarith)
      (by rw [decide_eq_false_iff_not]; linarith) hyN.div_two.add_one
    have hEq : ((y / 2 + 1) / 2, 4 * θ) = (((RTMSymbol.blank.val : ℚ) + y) / 4, 4 * θ) := by
      simp only [RTMSymbol.val_blank]; ext <;> ring
    rw [hEq] at sE; exact ⟨12, by omega, (d1.trans F sS).trans F sE⟩
  | one =>
    have sS := stepSafe F (.write t .oneShift) .shiftUp rfl (by simp [F, simRed2LRFC]) _
      (y, θ) (y + 1, θ) rfl (RedOp.applyScaled_shiftUp 1 _)
      ⟨by linarith, by linarith, by linarith, by linarith, hyN, hθN⟩
    have sA1 := assertSafe F (.write t .assert1) rfl (by simp [F, simRed2LRFC]) false _
      (y + 1, θ) (by rw [decide_eq_false_iff_not]; linarith) rfl
      ⟨by linarith, by linarith, by linarith, by linarith, hyN.add_one, hθN⟩
    have d1 := divChain_safe F (fun i => .write t (.midDiv i)) rfl rfl rfl rfl rfl
      (fun _ => by simp [F, simRed2LRFC]) rfl rfl rfl rfl (y + 1) θ
      (by linarith) (by linarith) (by linarith) (by linarith) hyN.add_one hθN h2θN
    have sE := hEnd ((y + 1) / 2) true (by linarith) (by linarith)
      (by rw [decide_eq_true_eq]; linarith) hyN.add_one.div_two
    have hEq : ((y + 1) / 2 / 2, 4 * θ) = (((RTMSymbol.one.val : ℚ) + y) / 4, 4 * θ) := by
      simp only [RTMSymbol.val_one]; ext <;> ring
    rw [hEq] at sE; exact ⟨13, by omega, ((sS.trans F sA1).trans F d1).trans F sE⟩
  | zero =>
    have sA1 := assertSafe F (.write t .assert1) rfl (by simp [F, simRed2LRFC]) true _
      (y, θ) (by rw [decide_eq_true_eq]; linarith) rfl
      ⟨by linarith, by linarith, by linarith, by linarith, hyN, hθN⟩
    have d1 := divChain_safe F (fun i => .write t (.midDiv i)) rfl rfl rfl rfl rfl
      (fun _ => by simp [F, simRed2LRFC]) rfl rfl rfl rfl y θ
      (by linarith) (by linarith) (by linarith) (by linarith) hyN hθN h2θN
    have sE := hEnd (y / 2) true (by linarith) (by linarith)
      (by rw [decide_eq_true_eq]; linarith) hyN.div_two
    have hEq : (y / 2 / 2, 4 * θ) = (((RTMSymbol.zero.val : ℚ) + y) / 4, 4 * θ) := by
      simp only [RTMSymbol.val_zero]; ext <;> ring
    rw [hEq] at sE; exact ⟨12, by omega, (sA1.trans F d1).trans F sE⟩

private lemma hub_safe {Q : Type*} [DecidableEq Q] (M : QuadRTM Q)
    (q : Q) (T : Turing.Tape RTMSymbol) :
    SafeEval (simRed2LRFC M) (⟨.hub q 0, ()⟩, encodeTape T)
      (some (matchExtFwd M (.hub q), encodeTape T)) 4 := by
  set F := simRed2LRFC M; have hs := safeCoord_encodeTape T
  have s012 := switch3_safe F (.hub q 0) (.hub q 1) (.hub q 2) rfl rfl rfl
    (by simp [F, simRed2LRFC]) (by simp [F, simRed2LRFC]) (by simp [F, simRed2LRFC])
    rfl rfl _ rfl (encodeTape T).1 (encodeTape T).2 hs
  have s3 := stepSafe F (.hub q 3) .switch rfl (by simp [F, simRed2LRFC]) (matchExtFwd M (.hub q))
    (-(encodeTape T).2, (encodeTape T).1) (encodeTape T) rfl
    (by rw [RedOp.applyScaled_switch]; ext <;> simp)
    ⟨by linarith [hs.2.2.2.1], by linarith [hs.2.2.1], hs.1, hs.2.1,
      NotInt.neg hs.2.2.2.2.2, hs.2.2.2.2.1⟩
  exact s012.trans F s3

private lemma moveLeftGadget_safe {Q : Type*} [DecidableEq Q] (M : QuadRTM Q)
    (p : Q) (T : Turing.Tape RTMSymbol) :
    ∃ k > 0, SafeEval (simRed2LRFC M) (⟨.moveLPre p, ()⟩, encodeTape T)
      (some (matchExtFwd M (.moveL p), encodeTape (T.move Turing.Dir.left))) k := by
  set F := simRed2LRFC M; set y := encodeHalf (T.right.cons T.head)
  set θ := encodeHalf T.left; set θ' := encodeHalf T.left.tail; set s := T.left.head
  have hEncT : encodeTape T = (y, θ) := Prod.ext (encodeTape_fst_eq_cons T) (encodeTape_snd T)
  have hyP := encodeHalf_pos (T.right.cons T.head); have hyL := encodeHalf_le (T.right.cons T.head)
  have hθP := encodeHalf_pos T.left; have hθL := encodeHalf_le T.left
  have hθ'P := encodeHalf_pos T.left.tail; have hθ'L := encodeHalf_le T.left.tail
  have hyN : NotInt y := encodeHalf_not_int _; have hθN : NotInt θ := encodeHalf_not_int _
  have hθ'N : NotInt θ' := encodeHalf_not_int _
  have sPre := stepSafe F (.moveLPre p) .switch rfl (by simp [F, simRed2LRFC]) _ (y, θ) (θ, -y)
    rfl (RedOp.applyScaled_switch 1 _) ⟨by linarith, by linarith, by linarith, by linarith, hyN,
      hθN⟩
  rcases readTree_safe M (.moveL p) T.left (-y) (by linarith) (by linarith) hyN.neg with ⟨kr, hkr,
    sR⟩
  have sM02 := switch3_safe F (.moveLMid p s 0) (.moveLMid p s 1) (.moveLMid p s 2) rfl rfl rfl
    (by simp [F, simRed2LRFC]) (by simp [F, simRed2LRFC]) (by simp [F, simRed2LRFC]) rfl rfl _ rfl
    θ' (-y / 4) ⟨by linarith, by linarith, by linarith, by linarith, hθ'N, hyN.neg.div_four⟩
  have hneg : -(-y / 4) = y / 4 := by ring
  rw [hneg] at sM02
  have sM3 := stepSafe F (.moveLMid p s 3) .mult rfl (by simp [F, simRed2LRFC]) _
    (y / 4, θ') (y / 2, θ' / 2) rfl (by rw [RedOp.applyScaled_mult]; ext <;> ring)
    ⟨by linarith, by linarith, by linarith, by linarith, hyN.div_four, hθ'N⟩
  have sM4 := stepSafe F (.moveLMid p s 4) .mult rfl (by simp [F, simRed2LRFC])
    (writeTreeIn (.moveL p) s) (y / 2, θ' / 2) (y, θ' / 4) rfl
    (by rw [RedOp.applyScaled_mult]; ext <;> ring)
    ⟨by linarith, by linarith, by linarith, by linarith, hyN.div_two, hθ'N.div_two⟩
  have h4θ'N : NotInt (4 * (θ' / 4)) := by
    have : 4 * (θ' / 4) = θ' := by ring
    rw [this]; exact hθ'N
  rcases writeTree_safe M (.moveL p) s y (θ' / 4) hyP hyL (by linarith) (by linarith) hyN h4θ'N with
    ⟨kw, hkw, sW⟩
  have hOutEq : (((s.val : ℚ) + y) / 4, 4 * (θ' / 4)) = encodeTape (T.move Turing.Dir.left) := by
    rw [encodeTape_move_left, hEncT]; have hht := encodeHalf_head_tail T.left
    ext; · change ((s.val : ℚ) + y) / 4 = (y + (s.val : ℚ)) / 4; ring
    · change 4 * (θ' / 4) = 4 * θ - (s.val : ℚ); linarith
  rw [hOutEq] at sW; rw [hEncT]
  exact ⟨1 + kr + 3 + 1 + 1 + kw, by omega,
    ((((sPre.trans F sR).trans F sM02).trans F sM3).trans F sM4).trans F sW⟩

private lemma moveRightGadget_safe {Q : Type*} [DecidableEq Q] (M : QuadRTM Q)
    (p : Q) (T : Turing.Tape RTMSymbol) :
    ∃ k > 0, SafeEval (simRed2LRFC M) (⟨.read (.moveR p) .mult1, ()⟩, encodeTape T)
      (some (matchExtFwd M (.moveR p), encodeTape (T.move Turing.Dir.right))) k := by
  set F := simRed2LRFC M; set lR := T.right.cons T.head
  set y' := encodeHalf T.right; set θ := encodeHalf T.left; set s := T.head
  have hEncT : encodeTape T = (encodeHalf lR, θ) :=
    Prod.ext (encodeTape_fst_eq_cons T) (encodeTape_snd T)
  have hy'P := encodeHalf_pos T.right; have hy'L := encodeHalf_le T.right
  have hθP := encodeHalf_pos T.left; have hθL := encodeHalf_le T.left
  have hy'N : NotInt y' := encodeHalf_not_int T.right; have hθN : NotInt θ :=
    encodeHalf_not_int T.left
  rcases readTree_safe M (.moveR p) lR θ (by linarith) (by linarith) hθN with ⟨kr, hkr, sR⟩
  rw [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons] at sR
  have sM0 := stepSafe F (.moveRMid p s 0) .switch rfl (by simp [F, simRed2LRFC]) _
    (y', θ / 4) (θ / 4, -y') rfl (RedOp.applyScaled_switch 1 _)
    ⟨by linarith, by linarith, by linarith, by linarith, hy'N, hθN.div_four⟩
  have sM1 := stepSafe F (.moveRMid p s 1) .mult rfl (by simp [F, simRed2LRFC]) _
    (θ / 4, -y') (θ / 2, -y' / 2) rfl (by rw [RedOp.applyScaled_mult]; ext <;> ring)
    ⟨by linarith, by linarith, by linarith, by linarith, hθN.div_four, hy'N.neg⟩
  have sM2 := stepSafe F (.moveRMid p s 2) .mult rfl (by simp [F, simRed2LRFC])
    (writeTreeIn (.moveR p) s) (θ / 2, -y' / 2) (θ, -y' / 4) rfl
    (by rw [RedOp.applyScaled_mult]; ext <;> ring)
    ⟨by linarith, by linarith, by linarith, by linarith, hθN.div_two, hy'N.neg.div_two⟩
  have h4yN : NotInt (4 * (-y' / 4)) := by
    have : 4 * (-y' / 4) = -y' := by ring
    rw [this]; exact hy'N.neg
  rcases writeTree_safe M (.moveR p) s θ (-y' / 4) hθP hθL (by linarith) (by linarith) hθN h4yN with
    ⟨kw, hkw, sW⟩
  set θNew := ((s.val : ℚ) + θ) / 4
  have hθNewEq : θNew = encodeHalf (T.left.cons s) := (encodeHalf_cons s T.left).symm
  have hθNewP : 0 < θNew := by rw [hθNewEq]; exact encodeHalf_pos _
  have hθNewL : θNew ≤ 2 / 3 := by rw [hθNewEq]; exact encodeHalf_le _
  have hθNewN : NotInt θNew := by rw [hθNewEq]; exact encodeHalf_not_int _
  have h4y : 4 * (-y' / 4) = -y' := by ring
  rw [h4y] at sW
  have sP := switch3_safe F (.moveRPost p 0) (.moveRPost p 1) (.moveRPost p 2) rfl rfl rfl
    (by simp [F, simRed2LRFC]) (by simp [F, simRed2LRFC]) (by simp [F, simRed2LRFC]) rfl rfl
    (matchExtFwd M (.moveR p)) rfl θNew (-y')
    ⟨by linarith, by linarith, by linarith, by linarith, hθNewN, hy'N.neg⟩
  have hOutEq : (- -y', θNew) = encodeTape (T.move Turing.Dir.right) := by
    rw [encodeTape_move_right]; ext
    · rw [encodeTape_fst]; ring
    · rw [encodeTape_snd]; ring
  rw [hOutEq] at sP; rw [hEncT]
  exact ⟨kr + 1 + 1 + 1 + kw + 3, by omega,
    ((((sR.trans F sM0).trans F sM1).trans F sM2).trans F sW).trans F sP⟩

private def stateEntryCfg {Q : Type*} [DecidableEq Q] (M : QuadRTM Q)
    (q : Q) (T : Turing.Tape RTMSymbol) : FlowConfig (simRed2LRFC M) :=
  if q = M.q0 then (simRed2LRFC M).initConfig (encodeTape T)
  else (extInPort (stateInSlot M q), encodeTape T)

private lemma stateEntry_to_out {Q : Type*} [DecidableEq Q] (M : QuadRTM Q)
    (q : Q) (hqf : q ≠ M.qf) (T : Turing.Tape RTMSymbol) :
    ∃ k, (q ≠ M.q0 → 0 < k) ∧ SafeEval (simRed2LRFC M) (stateEntryCfg M q T)
      (some (matchExtFwd M (stateOutSlot M q), encodeTape T)) k := by
  unfold stateEntryCfg stateOutSlot
  by_cases hq0 : q = M.q0
  · subst hq0
    have hInit : (simRed2LRFC M).initConfig (encodeTape T) =
      (matchExtFwd M .start, encodeTape T) := by
      rw [RevFlowchart.initConfig_eq, RevFlowchart.startOutPort_eq]; dsimp only [simRed2LRFC]; rfl
    refine ⟨0, fun h => absurd rfl h, ?_⟩
    simp only [↓reduceIte, hInit]; exact SafeEval.refl _ _
  · simp only [hq0, ↓reduceIte, stateInSlot, hqf, extInPort]
    exact ⟨4, fun _ => by omega, hub_safe M q T⟩

private lemma sink_stops {Q : Type*} [DecidableEq Q] (M : QuadRTM Q)
    (o : ExtOut Q) (p : ℚ × ℚ) (hplt : p.1 < 1) (hsafe : SafeCoord p) :
    SafeEval (simRed2LRFC M) (⟨.sink o, false⟩, p) none 1 := by
  refine SafeEval.single (simRed2LRFC M) ?_
    (port_ne_halt (simRed2LRFC M) _ (by simp [simRed2LRFC]) _) hsafe
  rw [Red2LRFC.stepScaled_eq]
  have h := RevFlowchart.step_assert (simRed2LRFC M) (RedOp.applyScaled 1)
    (fun _ x => decide (x.1 < 1)) (.sink o) () rfl false p
  rw [decide_eq_true hplt] at h
  exact h

private lemma simRed2LRFC_macroStep {Q : Type*} [DecidableEq Q] (M : QuadRTM Q)
    (h_start : ∀ r ∈ M.rules, r.dst ≠ M.q0)
    (q : Q) (hqf : q ≠ M.qf) (T : Turing.Tape RTMSymbol) :
    (∀ q' T', M.step (q, T) = some (q', T') →
      ∃ k, (q ≠ M.q0 → 0 < k) ∧ q' ≠ M.q0 ∧
        SafeEval (simRed2LRFC M) (stateEntryCfg M q T) (some (stateEntryCfg M q' T')) k) ∧
    (M.step (q, T) = none → ∃ k > 0, SafeEval (simRed2LRFC M) (stateEntryCfg M q T) none k) := by
  set F := simRed2LRFC M
  rcases stateEntry_to_out M q hqf T with ⟨k₀, hk₀Pos, hEntry⟩
  have hSlot := extFwd_stateOutSlot M q hqf
  have hEncT : encodeTape T = (encodeHalf (T.right.cons T.head), encodeHalf T.left) :=
    Prod.ext (encodeTape_fst_eq_cons T) (encodeTape_snd T)
  constructor
  · intro q' T' hstep
    rcases (QuadRTM.step_eq_some_iff M (q, T) (q', T')).mp hstep with ⟨r, hrMem, hrApply⟩
    have hq'0 : q' ≠ M.q0 := by
      have hd := h_start r hrMem
      cases r <;> simp only [RTMTrans.applyConfig_comp, RTMTrans.applyConfig_move] at hrApply
      · split_ifs at hrApply; rcases Prod.mk.inj (Option.some.inj hrApply) with ⟨rfl, rfl⟩; exact hd
      · split_ifs at hrApply; rcases Prod.mk.inj (Option.some.inj hrApply) with ⟨rfl, rfl⟩; exact hd
    have hEntryQ' : stateEntryCfg M q' T' = (extInPort (stateInSlot M q'), encodeTape T') := by
      unfold stateEntryCfg; simp only [hq'0, ↓reduceIte]; rfl
    cases r with
    | comp p x z q_dst =>
      simp only [RTMTrans.applyConfig_comp] at hrApply; split_ifs at hrApply with hc
      rcases hc with ⟨rfl, hx⟩; rcases Prod.mk.inj (Option.some.inj hrApply) with ⟨hqe, hTe⟩
      subst hqe; subst hTe; have halt := M.alternating _ hrMem
      have hCompFwd := (findCompFwd_eq_some_iff M q q_dst x z).mpr ⟨hrMem, hq'0⟩
      have hExt1 : matchExtFwd M (stateOutSlot M q) = ⟨.read (.comp q) .mult1, ()⟩ := by
        simp [matchExtFwd, hSlot, extFwdState, halt.1, extInPort]
      rw [hExt1, hEncT] at hEntry
      rcases readTree_safe M (.comp q) (T.right.cons T.head) (encodeHalf T.left)
          (by linarith [encodeHalf_pos T.left]) (encodeHalf_le T.left)
            (encodeHalf_not_int T.left) with
        ⟨kr, hkr, sRead⟩
      rw [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons] at sRead
      have hReadOut : readTagExit M (.comp q) T.head = writeTreeIn (.comp q_dst) z := by
        rw [hx]; cases z <;> simp [readTagExit, matchExtFwd, extFwd, hCompFwd, extInPort,
          writeTreeIn]
      rw [hReadOut] at sRead
      have h4L : NotInt (4 * (encodeHalf T.left / 4)) := by
        have : 4 * (encodeHalf T.left / 4) = encodeHalf T.left := by ring
        rw [this]; exact encodeHalf_not_int T.left
      rcases writeTree_safe M (.comp q_dst) z (encodeHalf T.right) (encodeHalf T.left / 4)
          (encodeHalf_pos T.right) (encodeHalf_le T.right)
          (by linarith [encodeHalf_pos T.left]) (by linarith [encodeHalf_le T.left])
          (encodeHalf_not_int T.right) h4L with ⟨kw, hkw, sWrite⟩
      have hWriteOut : simWireFwd M ⟨.write (.comp q_dst) (.endDiv 4), ()⟩ =
          extInPort (stateInSlot M q_dst) := by
        change matchExtFwd M (.write q_dst) = _; simp [matchExtFwd, extFwd, halt.2, hq'0]
      have hTapeEq : (((z.val : ℚ) + encodeHalf T.right) / 4, 4 * (encodeHalf T.left / 4)) =
          encodeTape (T.write z) := by
        rw [encodeTape_write]; ext
        · rw [encodeTape_fst]; ring
        · rw [encodeTape_snd]; ring
      rw [hWriteOut, hTapeEq] at sWrite
      exact ⟨k₀ + kr + kw, fun _ => by omega, hq'0,
        by rw [hEntryQ']; exact (hEntry.trans F sRead).trans F sWrite⟩
    | move p d q_dst =>
      simp only [RTMTrans.applyConfig_move] at hrApply; split_ifs at hrApply with hc; subst hc
      rcases Prod.mk.inj (Option.some.inj hrApply) with ⟨hqe, hTe⟩; subst hqe; subst hTe
      have halt := M.alternating _ hrMem
      have hMoveFwd := (findMoveFwd_eq_some_iff M q q_dst d).mpr ⟨hrMem, hq'0⟩
      cases d with
      | left =>
        have hExt1 : matchExtFwd M (stateOutSlot M q) = ⟨.moveLPre q, ()⟩ := by
          simp [matchExtFwd, hSlot, extFwdState, halt.1, hMoveFwd, extInPort]
        rw [hExt1] at hEntry
        rcases moveLeftGadget_safe M q T with ⟨km, hkm, sMove⟩
        have hExt2 : matchExtFwd M (.moveL q) = extInPort (stateInSlot M q_dst) := by
          simp [matchExtFwd, extFwd, hMoveFwd]
        rw [hExt2] at sMove
        exact ⟨k₀ + km, fun _ => by omega, hq'0,
          by rw [hEntryQ', RTMDir.applyTape_left]; exact hEntry.trans F sMove⟩
      | right =>
        have hExt1 : matchExtFwd M (stateOutSlot M q) = ⟨.read (.moveR q) .mult1, ()⟩ := by
          simp [matchExtFwd, hSlot, extFwdState, halt.1, hMoveFwd, extInPort]
        rw [hExt1] at hEntry
        rcases moveRightGadget_safe M q T with ⟨km, hkm, sMove⟩
        have hExt2 : matchExtFwd M (.moveR q) = extInPort (stateInSlot M q_dst) := by
          simp [matchExtFwd, extFwd, hMoveFwd]
        rw [hExt2] at sMove
        exact ⟨k₀ + km, fun _ => by omega, hq'0,
          by rw [hEntryQ', RTMDir.applyTape_right]; exact hEntry.trans F sMove⟩
      | stay =>
        have hExt1 : matchExtFwd M (stateOutSlot M q) = extInPort (stateInSlot M q_dst) := by
          simp [matchExtFwd, hSlot, extFwdState, halt.1, hMoveFwd]
        rw [hExt1] at hEntry
        exact ⟨k₀, hk₀Pos, hq'0, by rw [hEntryQ', RTMDir.applyTape_stay]; exact hEntry⟩
  · intro hnone
    cases hcomp : M.isCompState q with
    | true =>
      have hExt1 : matchExtFwd M (stateOutSlot M q) = ⟨.read (.comp q) .mult1, ()⟩ := by
        simp [matchExtFwd, hSlot, extFwdState, hcomp, extInPort]
      rw [hExt1, hEncT] at hEntry
      rcases readTree_safe M (.comp q) (T.right.cons T.head) (encodeHalf T.left)
          (by linarith [encodeHalf_pos T.left]) (encodeHalf_le T.left)
            (encodeHalf_not_int T.left) with
        ⟨kr, hkr, sRead⟩
      rw [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons] at sRead
      have hCompNone : findCompFwd M q T.head = none := by
        cases h : findCompFwd M q T.head with
        | none => rfl
        | some qz =>
          rcases qz with ⟨q', z⟩
          rcases (findCompFwd_eq_some_iff M q q' T.head z).mp h with ⟨hmem, _⟩
          have hst := (QuadRTM.step_eq_some_iff M (q, T) (q', T.write z)).mpr
            ⟨.comp q T.head z q', hmem, by simp⟩
          rw [hst] at hnone; cases hnone
      have hReadOut : readTagExit M (.comp q) T.head = ⟨.sink (.read q T.head), false⟩ := by
        simp [readTagExit, matchExtFwd, extFwd, hCompNone]
      rw [hReadOut] at sRead
      have hStop := sink_stops M (.read q T.head) (encodeHalf T.right, encodeHalf T.left / 4)
        (by linarith [encodeHalf_le T.right])
        ⟨by linarith [encodeHalf_pos T.right], by linarith [encodeHalf_le T.right],
          by linarith [encodeHalf_pos T.left], by linarith [encodeHalf_le T.left],
          encodeHalf_not_int T.right, NotInt.div_four (encodeHalf_not_int T.left)⟩
      exact ⟨k₀ + kr + 1, by omega, (hEntry.trans F sRead).trans F hStop⟩
    | false =>
      have hMoveNone : findMoveFwd M q = none := by
        cases h : findMoveFwd M q with
        | none => rfl
        | some dq =>
          rcases dq with ⟨d, q'⟩
          rcases (findMoveFwd_eq_some_iff M q q' d).mp h with ⟨hmem, _⟩
          have hst := (QuadRTM.step_eq_some_iff M (q, T) (q', d.applyTape T)).mpr
            ⟨.move q d q', hmem, by simp⟩
          rw [hst] at hnone; cases hnone
      have hExt1 : matchExtFwd M (stateOutSlot M q) = ⟨.sink (stateOutSlot M q), false⟩ := by
        simp [matchExtFwd, hSlot, extFwdState, hcomp, hMoveNone]
      rw [hExt1] at hEntry
      have hStop := sink_stops M (stateOutSlot M q) (encodeTape T)
        (by rw [encodeTape_fst_eq_cons]; linarith [encodeHalf_le (T.right.cons T.head)])
        (safeCoord_encodeTape T)
      exact ⟨k₀ + 1, by omega, hEntry.trans F hStop⟩

private lemma quadRTM_evalSteps_succ_left {Q : Type*} [DecidableEq Q] (M : QuadRTM Q)
    (j : ℕ) (a : RTMConfig Q) : M.evalSteps (j + 1) a = (M.step a).bind (M.evalSteps j) := by
  induction j with
  | zero =>
    rw [QuadRTM.evalSteps_succ, QuadRTM.evalSteps_zero]
    cases h : M.step a <;> simp [QuadRTM.evalSteps_zero, h]
  | succ k ih =>
    rw [QuadRTM.evalSteps_succ, ih]
    cases M.step a <;> simp [QuadRTM.evalSteps_succ]

private lemma simRed2LRFC_forward_steps {Q : Type*} [DecidableEq Q] (M : QuadRTM Q)
    (h_start : ∀ r ∈ M.rules, r.dst ≠ M.q0) (T₀ : Turing.Tape RTMSymbol) :
    ∀ n q T, M.evalSteps n (M.q0, T₀) = some (q, T) →
      ∃ m, (simRed2LRFC M).evalSteps (RedOp.applyScaled 1) (fun _ p => decide (p.1 < 1)) m
        ((simRed2LRFC M).initConfig (encodeTape T₀)) = some (stateEntryCfg M q T) := by
  intro n; induction n with
  | zero =>
    intro q T h; rw [QuadRTM.evalSteps_zero] at h
    rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
    exact ⟨0, by simp [stateEntryCfg, RevFlowchart.evalSteps_zero]⟩
  | succ k ih =>
    intro q' T' h; rw [QuadRTM.evalSteps_succ] at h
    cases hk : M.evalSteps k (M.q0, T₀) with
    | none => rw [hk] at h; cases h
    | some c =>
      rcases c with ⟨q, T⟩; rw [hk] at h
      have hqf : q ≠ M.qf := by
        rcases (QuadRTM.step_eq_some_iff M (q, T) (q', T')).mp h with ⟨r, hrMem, hrApply⟩
        have hne := M.halt_no_out r hrMem
        cases r <;> simp only [RTMTrans.applyConfig_comp, RTMTrans.applyConfig_move] at hrApply
        · split_ifs at hrApply with hc; rw [hc.1]; exact hne
        · split_ifs at hrApply with hc; rw [hc]; exact hne
      rcases ih q T hk with ⟨m₁, hm₁⟩
      rcases (simRed2LRFC_macroStep M h_start q hqf T).1 q' T' h with ⟨m₂, _, _, hReaches⟩
      exact ⟨m₁ + m₂, by rw [RevFlowchart.evalSteps_add, hm₁]; exact hReaches.1⟩

private lemma stateEntryCfg_qf {Q : Type*} [DecidableEq Q] (M : QuadRTM Q)
    (T : Turing.Tape RTMSymbol) :
    stateEntryCfg M M.qf T = ((simRed2LRFC M).haltInPort, encodeTape T) := by
  rw [stateEntryCfg, ite_eq_right_iff.mpr (fun h => absurd h M.start_ne_halt.symm),
    RevFlowchart.haltInPort_eq]
  simp [stateInSlot, extInPort]; rfl

private lemma simRed2LRFC_backward {Q : Type*} [DecidableEq Q] (M : QuadRTM Q)
    (h_start : ∀ r ∈ M.rules, r.dst ≠ M.q0) :
    ∀ μ n q (T : Turing.Tape RTMSymbol) (cfg : FlowConfig (simRed2LRFC M)),
      2 * n + (if q = M.q0 then 1 else 0) = μ →
      (simRed2LRFC M).evalSteps (RedOp.applyScaled 1) (fun _ p => decide (p.1 < 1)) n
          (stateEntryCfg M q T) = some cfg →
        SafeCoord cfg.2 ∧
        (cfg.1 = (simRed2LRFC M).haltInPort →
          ∃ m T₁, M.evalSteps m (q, T) = some (M.qf, T₁) ∧ cfg.2 = encodeTape T₁) := by
  intro μ; induction μ using Nat.strong_induction_on with
  | _ μ ih =>
    intro n q T cfg hμ hcfg
    by_cases hqf : q = M.qf
    · subst hqf; rw [stateEntryCfg_qf] at hcfg
      cases n with
      | zero =>
        rw [RevFlowchart.evalSteps_zero] at hcfg; cases hcfg
        exact ⟨safeCoord_encodeTape T, fun _ => ⟨0, T, by simp [QuadRTM.evalSteps_zero], rfl⟩⟩
      | succ k =>
        rw [show k + 1 = 1 + k by omega, RevFlowchart.evalSteps_add] at hcfg
        have h1 : (simRed2LRFC M).evalSteps (RedOp.applyScaled 1) (fun _ p => decide (p.1 < 1)) 1
            ((simRed2LRFC M).haltInPort, encodeTape T) = none := by
          simpa [RevFlowchart.evalSteps_succ, RevFlowchart.evalSteps_zero] using
            (simRed2LRFC M).step_halt (RedOp.applyScaled 1) (fun _ p => decide (p.1 < 1))
              (encodeTape T)
        rw [h1] at hcfg; cases hcfg
    · cases hstep : M.step (q, T) with
      | none =>
        rcases (simRed2LRFC_macroStep M h_start q hqf T).2 hstep with ⟨k, _, hStop⟩
        by_cases hlt : n < k
        · rcases hStop.2 n hlt with ⟨c, hc, hne, hs⟩; rw [hc] at hcfg; cases hcfg
          exact ⟨hs, fun hh => absurd hh hne⟩
        · rw [show n =
          k + (n - k) by omega, RevFlowchart.evalSteps_add, hStop.1] at hcfg; cases hcfg
      | some c' =>
        rcases c' with ⟨q', T'⟩
        rcases (simRed2LRFC_macroStep M h_start q hqf T).1 q' T' hstep with ⟨k, hkPos, hq'0, hReach⟩
        by_cases hlt : n < k
        · rcases hReach.2 n hlt with ⟨c, hc, hne, hs⟩; rw [hc] at hcfg; cases hcfg
          exact ⟨hs, fun hh => absurd hh hne⟩
        · have hltμ : 2 * (n - k) + (if q' = M.q0 then 1 else 0) < μ := by
            simp only [hq'0, ↓reduceIte]; by_cases hq0 : q = M.q0
            · simp only [hq0, ↓reduceIte] at hμ; omega
            · have := hkPos hq0; simp only [hq0, ↓reduceIte] at hμ; omega
          rw [show n = k + (n - k) by omega, RevFlowchart.evalSteps_add, hReach.1] at hcfg
          rcases ih _ hltμ (n - k) q' T' cfg rfl hcfg with ⟨hs, hHalt⟩
          exact ⟨hs, fun hh => by
            rcases hHalt hh with ⟨m, T₁, hm, hp⟩
            exact ⟨m + 1, T₁, by rw [quadRTM_evalSteps_succ_left, hstep]; exact hm, hp⟩⟩

/-- Every reachable configuration of `simRed2LRFC M` starting from `encodeTape T₀` stays strictly
inside `(-2, 2) × (-2, 2)` and avoids all integer coordinates (`05-2LRFC-Completeness.tex:36`). -/
theorem simRed2LRFC_reachable_bounds {Q : Type*} [DecidableEq Q] (M : QuadRTM Q)
    (h_start : ∀ r ∈ M.rules, r.dst ≠ M.q0) (T₀ : Turing.Tape RTMSymbol)
    (n : ℕ) (cfg : FlowConfig (simRed2LRFC M))
    (hcfg : (simRed2LRFC M).evalSteps (RedOp.applyScaled 1) (fun _ p => decide (p.1 < 1)) n
      ((simRed2LRFC M).initConfig (encodeTape T₀)) = some cfg) :
    -2 < cfg.2.1 ∧ cfg.2.1 < 2 ∧ -2 < cfg.2.2 ∧ cfg.2.2 < 2 ∧
      (∀ z : ℤ, cfg.2.1 ≠ z) ∧ (∀ z : ℤ, cfg.2.2 ≠ z) :=
  (simRed2LRFC_backward M h_start _ n M.q0 T₀ cfg rfl (by simpa [stateEntryCfg] using hcfg)).1

/-- Exact halting-with-output simulation equivalence for `simRed2LRFC M`. -/
theorem simRed2LRFC_haltsWith_iff {Q : Type*} [DecidableEq Q] (M : QuadRTM Q)
    (h_start : ∀ r ∈ M.rules, r.dst ≠ M.q0) (T₀ T₁ : Turing.Tape RTMSymbol) :
    (simRed2LRFC M).HaltsWith (encodeTape T₀) (encodeTape T₁) ↔ M.HaltsWith T₀ T₁ := by
  rw [Red2LRFC.haltsWith_iff, Red2LRFC.haltsWithScaled_iff, RevFlowchart.haltsWith_iff,
    QuadRTM.haltsWith_iff]
  constructor
  · rintro ⟨n, hn⟩
    rcases (simRed2LRFC_backward M h_start _ n M.q0 T₀ _ rfl
      (by simpa [stateEntryCfg] using hn)).2 rfl with ⟨m, T₁', hm, hEq⟩
    have hT : T₁ = T₁' := encodeTape_injective hEq; subst hT; exact ⟨m, hm⟩
  · rintro ⟨n, hn⟩
    rcases simRed2LRFC_forward_steps M h_start T₀ n M.qf T₁ hn with ⟨m, hm⟩
    rw [stateEntryCfg_qf] at hm; exact ⟨m, hm⟩

/-- Exact halting decision equivalence for `simRed2LRFC M`. -/
theorem simRed2LRFC_halts_iff {Q : Type*} [DecidableEq Q] (M : QuadRTM Q)
    (h_start : ∀ r ∈ M.rules, r.dst ≠ M.q0) (T₀ : Turing.Tape RTMSymbol) :
    (simRed2LRFC M).Halts (RedOp.applyScaled 1) (fun _ p => decide (p.1 < 1)) (encodeTape T₀) ↔
      M.Halts T₀ := by
  rw [RevFlowchart.halts_iff, QuadRTM.halts_iff]
  constructor
  · rintro ⟨p₁, hp₁⟩
    rcases (RevFlowchart.haltsWith_iff ..).mp hp₁ with ⟨n, hn⟩
    rcases (simRed2LRFC_backward M h_start _ n M.q0 T₀ _ rfl
      (by simpa [stateEntryCfg] using hn)).2 rfl with ⟨m, T₁, hm, _⟩
    exact ⟨T₁, (QuadRTM.haltsWith_iff M T₀ T₁).mpr ⟨m, hm⟩⟩
  · rintro ⟨T₁, hHalt⟩
    exact ⟨encodeTape T₁, (Red2LRFC.haltsWithScaled_iff ..).mp
      ((Red2LRFC.haltsWith_iff ..).mp ((simRed2LRFC_haltsWith_iff M h_start T₀ T₁).mpr hHalt))⟩

/-- Theorem 1 (`t:2LRC-Complete`, `04-TuringCompleteSystem.tex:63-65`,
`05-2LRFC-Completeness.tex:38-113`): every alternating quadruple-form reversible Turing machine
(with in-degree 0 initial state `q₀`) is faithfully simulated by an explicit `Red2LRFC` over
`SimVertex Q` (finite whenever `[Fintype Q]`) and hence by a `TwoLRFC`, keeping all reachable
coordinates strictly in `(-2, 2)²` and avoiding all integer values. -/
theorem theorem_2lrfc_reversible_turing_complete {Q : Type*} [DecidableEq Q]
    (M : QuadRTM Q) (h_start : ∀ r ∈ M.rules, r.dst ≠ M.q0) :
    ∃ (F : Red2LRFC (SimVertex Q)),
      (∀ T₀ T₁, F.HaltsWith (encodeTape T₀) (encodeTape T₁) ↔ M.HaltsWith T₀ T₁) ∧
      (∀ T₀ T₁, F.toTwoLRFC.HaltsWith (encodeTape T₀) (encodeTape T₁) ↔ M.HaltsWith T₀ T₁) ∧
      (∀ T₀, F.Halts (RedOp.applyScaled 1) (fun _ p => decide (p.1 < 1)) (encodeTape T₀) ↔
        M.Halts T₀) ∧
      (∀ T₀ n cfg, F.evalSteps (RedOp.applyScaled 1) (fun _ p => decide (p.1 < 1)) n
        (F.initConfig (encodeTape T₀)) = some cfg → SafeCoord cfg.2) :=
  ⟨simRed2LRFC M,
    fun T₀ T₁ => simRed2LRFC_haltsWith_iff M h_start T₀ T₁,
    fun T₀ T₁ => (Red2LRFC.toTwoLRFC_haltsWith_iff (simRed2LRFC M) _ _).trans
      (simRed2LRFC_haltsWith_iff M h_start T₀ T₁),
    fun T₀ => simRed2LRFC_halts_iff M h_start T₀,
    fun T₀ n cfg h => simRed2LRFC_reachable_bounds M h_start T₀ n cfg h⟩

/-! ### Unconditional Non-Vacuity Witness -/

/-- Explicit nontrivial 4-state `QuadRTM (Fin 4)` that writes `1` over `β`, moves right, and
halts. -/
def witnessRTM : QuadRTM (Fin 4) where
  q0 := 0
  qf := 2
  isCompState q := decide (q = 0 ∨ q = 2)
  rules := [.comp 0 .blank .one 1, .move 1 .right 2]
  nodup := by simp
  alternating r hr := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> decide
  forwardDet r₁ hr₁ r₂ hr₂ hne hsrc := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr₁ hr₂
    rcases hr₁ with rfl | rfl <;> rcases hr₂ with rfl | rfl
    · exact absurd rfl hne
    · exact absurd hsrc (by decide)
    · exact absurd hsrc (by decide)
    · exact absurd rfl hne
  backwardDet r₁ hr₁ r₂ hr₂ hne hdst := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr₁ hr₂
    rcases hr₁ with rfl | rfl <;> rcases hr₂ with rfl | rfl
    · exact absurd rfl hne
    · exact absurd hdst (by decide)
    · exact absurd hdst (by decide)
    · exact absurd rfl hne
  halt_no_out r hr := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> decide
  start_ne_halt := by decide

/-- `witnessRTM` satisfies the initial-state in-degree 0 condition. -/
theorem witnessRTM_start_no_in : ∀ r ∈ witnessRTM.rules, r.dst ≠ witnessRTM.q0 := by
  intro r hr; simp only [witnessRTM, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> decide

/-- `witnessRTM` halts in 2 steps from the blank tape, yielding
`(default.write .one).move .right`. -/
theorem witnessRTM_haltsWith :
    witnessRTM.HaltsWith default ((default : Turing.Tape RTMSymbol).write .one |>.move .right) := by
  rw [QuadRTM.haltsWith_iff]; refine ⟨2, ?_⟩
  have hdef : (default : Turing.Tape RTMSymbol).head = .blank := rfl
  have h1 : witnessRTM.step (0, default) = some (1, (default : Turing.Tape RTMSymbol).write .one) :=
    (QuadRTM.step_eq_some_iff witnessRTM _ _).mpr
      ⟨.comp 0 .blank .one 1, by simp [witnessRTM], by simp [hdef]⟩
  have h2 : witnessRTM.step (1, (default : Turing.Tape RTMSymbol).write .one) =
      some (2, ((default : Turing.Tape RTMSymbol).write .one).move .right) :=
    (QuadRTM.step_eq_some_iff witnessRTM _ _).mpr
      ⟨.move 1 .right 2, by simp [witnessRTM], by simp⟩
  simp only [QuadRTM.evalSteps_succ, QuadRTM.evalSteps_zero, Option.bind_some]
  change (witnessRTM.step (0, default)).bind witnessRTM.step = _
  rw [h1]; exact h2

/-- Both `simRed2LRFC witnessRTM` and `(simRed2LRFC witnessRTM).toTwoLRFC` halt on `(2/3, 2/3)`
with exact output `(2/3, 5/12)`. -/
theorem simRed2LRFC_witnessRTM_haltsWith :
    (simRed2LRFC witnessRTM).HaltsWith (2 / 3, 2 / 3) (2 / 3, 5 / 12) ∧
      (simRed2LRFC witnessRTM).toTwoLRFC.HaltsWith (2 / 3, 2 / 3) (2 / 3, 5 / 12) := by
  have hEnc : encodeTape (((default : Turing.Tape RTMSymbol).write .one).move .right) =
      (2 / 3, 5 / 12) := by
    rw [encodeTape_move_right, encodeTape_write, encodeTape_default]
    have hhead : ((default : Turing.Tape RTMSymbol).write .one).head = .one := rfl
    have hdef : (default : Turing.Tape RTMSymbol).head = .blank := rfl
    rw [hhead, hdef]; ext <;> (simp only [RTMSymbol.val_one, RTMSymbol.val_blank]; norm_num)
  have hRed : (simRed2LRFC witnessRTM).HaltsWith (2 / 3, 2 / 3) (2 / 3, 5 / 12) := by
    rw [← encodeTape_default, ← hEnc]
    exact (simRed2LRFC_haltsWith_iff witnessRTM witnessRTM_start_no_in _ _).mpr witnessRTM_haltsWith
  exact ⟨hRed, (Red2LRFC.toTwoLRFC_haltsWith_iff _ _ _).mpr hRed⟩

end

end Papers.arxiv_2606_24218
