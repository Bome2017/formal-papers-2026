module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Carmosino, Ngu Dang, Tim Jackman,
   "Convergent Gate Elimination and Constructive Circuit Lower Bounds", arXiv:2602.17942,
   https://arxiv.org/abs/2602.17942. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_17942.NormDAG
import Mathlib.Tactic.SplitIfs

/-!
# Single-Variable Restriction and Schnorr–CDJ 3-Gate Elimination on `NormDAG`

This module defines constructive single-variable restriction `restrictNormDAG` (applying `R_B`
simplification via `smartBin` followed by live-gate garbage collection `gcNormDAG`) and proves
the **Schnorr–CDJ 3-Gate Elimination Lemma** (`restrictNormDAG_three_gate_elimination`), which
powers the constructive polynomial-time parity refuter in `ParityRefuter.lean` and
`ParityRefuterPolyTime.lean`.
-/

public section

namespace Papers.arxiv_2602_17942

open Cslib

/-! ## 1. Live-Gate Garbage Collection (`gcNormDAG`) -/

/-- Test whether `r : NormRef n bound` references gate `d`. -/
@[expose] def NormRef.isGateEq {n bound : ℕ} (r : NormRef n bound) (d : ℕ) : Bool :=
  match r with
  | .input _ => false
  | .gate j => decide (j.val = d)

/-- Input references never equal a gate index. -/
@[simp] theorem NormRef.isGateEq_input {n bound : ℕ} (i : Fin n) (d : ℕ) :
    (NormRef.input i : NormRef n bound).isGateEq d = false := rfl

/-- Gate reference `j` equals gate `d` iff `j.val = d`. -/
@[simp] theorem NormRef.isGateEq_gate {n bound : ℕ} (j : Fin bound) (d : ℕ) :
    (NormRef.gate j : NormRef n bound).isGateEq d = decide (j.val = d) := rfl

/-- Proposition that `r` does not reference dead gate index `d`. -/
@[expose] def NormRef.NotDead {n bound : ℕ} (r : NormRef n bound) (d : ℕ) : Prop :=
  match r with
  | .input _ => True
  | .gate j => j.val ≠ d

/-- Boolean-to-Prop bridge for `NormRef.isGateEq`. -/
theorem NormRef.notDead_of_isGateEq_false {n bound : ℕ} {r : NormRef n bound} {d : ℕ}
    (h : r.isGateEq d = false) : r.NotDead d := by
  cases r with
  | input _ => trivial
  | gate j =>
    dsimp only [NormRef.isGateEq, NormRef.NotDead] at h ⊢
    exact of_decide_eq_false h

/-- Test whether `v : NormVal n bound` directly references gate `d`. -/
@[expose] def NormVal.readsGate {n bound : ℕ} (v : NormVal n bound) (d : ℕ) : Bool :=
  match v with
  | .constVal _ => false
  | .lit l => l.ref.isGateEq d

/-- Constant values never read a gate. -/
@[simp] theorem NormVal.readsGate_constVal {n bound : ℕ} (c : Bool) (d : ℕ) :
    (NormVal.constVal c : NormVal n bound).readsGate d = false := rfl

/-- Literal values read gate `d` iff their reference equals `d`. -/
@[simp] theorem NormVal.readsGate_lit {n bound : ℕ} (l : NormLit n bound) (d : ℕ) :
    (NormVal.lit l).readsGate d = l.ref.isGateEq d := rfl

/-- Test whether `g : NormGate n bound` reads gate `d` on either operand. -/
@[expose] def NormGate.readsGate {n bound : ℕ} (g : NormGate n bound) (d : ℕ) : Bool :=
  g.lhs.ref.isGateEq d || g.rhs.ref.isGateEq d

/-- Decomposition of `NormGate.readsGate`. -/
theorem NormGate.readsGate_eq_or {n bound : ℕ} (g : NormGate n bound) (d : ℕ) :
    g.readsGate d = (g.lhs.ref.isGateEq d || g.rhs.ref.isGateEq d) := rfl

/-- A gate bounded by `bound ≤ d` never reads gate `d`. -/
theorem NormGate.readsGate_eq_false_of_le {n bound : ℕ} (g : NormGate n bound) {d : ℕ}
    (hd : bound ≤ d) : g.readsGate d = false := by
  unfold NormGate.readsGate
  have h1 : g.lhs.ref.isGateEq d = false := by
    cases g.lhs.ref with | input _ => rfl | gate j => have := j.isLt; simp [show j.val ≠ d by omega]
  have h2 : g.rhs.ref.isGateEq d = false := by
    cases g.rhs.ref with | input _ => rfl | gate j => have := j.isLt; simp [show j.val ≠ d by omega]
  rw [h1, h2]; rfl

/-- Test whether gate `d` has at least one reader (the circuit output or a later gate). -/
@[expose] def NormDAG.gateHasReader {n : ℕ} (D : NormDAG n) (d : Fin D.numGates) : Bool :=
  D.output.readsGate d.val ||
  (List.finRange D.numGates).any (fun g ↦ decide (d.val < g.val) && (D.gates g).readsGate d.val)

/-- Decomposition of `NormDAG.gateHasReader`. -/
theorem NormDAG.gateHasReader_eq_or {n : ℕ} (D : NormDAG n) (d : Fin D.numGates) :
    D.gateHasReader d = (D.output.readsGate d.val ||
      (List.finRange D.numGates).any
        (fun g ↦ decide (d.val < g.val) && (D.gates g).readsGate d.val)) := rfl

/-- A `NormDAG` is **trim** (garbage-collected) iff every gate is read either by `output`
or by some strictly later gate `g > d`. -/
def NormDAG.IsTrim {n : ℕ} (D : NormDAG n) : Prop :=
  ∀ d : Fin D.numGates, D.gateHasReader d = true

/-- Characterization of `NormDAG.IsTrim`. -/
theorem NormDAG.isTrim_iff {n : ℕ} (D : NormDAG n) :
    D.IsTrim ↔ ∀ d : Fin D.numGates, D.gateHasReader d = true := by rfl

private def shiftRefDead {n bound bound' : ℕ} (d : ℕ)
    (h_lt : ∀ j : Fin bound, j.val ≠ d → (if j.val < d then j.val else j.val - 1) < bound') :
    (r : NormRef n bound) → r.NotDead d → NormRef n bound'
  | .input i, _ => .input i
  | .gate j, hne => .gate ⟨if j.val < d then j.val else j.val - 1, h_lt j hne⟩

private theorem shiftRefDead_inj {n bound bound' : ℕ} (d : ℕ)
    (h_lt : ∀ j : Fin bound, j.val ≠ d → (if j.val < d then j.val else j.val - 1) < bound')
    (r₁ r₂ : NormRef n bound) (h₁ : r₁.NotDead d) (h₂ : r₂.NotDead d)
    (heq : shiftRefDead d h_lt r₁ h₁ = shiftRefDead d h_lt r₂ h₂) : r₁ = r₂ := by
  cases r₁ with
  | input i₁ =>
    cases r₂ with
    | input i₂ => injection heq with h; subst h; rfl
    | gate _ => cases heq
  | gate j₁ =>
    cases r₂ with
    | input _ => cases heq
    | gate j₂ =>
      dsimp only [shiftRefDead] at heq
      injection heq with hfin
      have hv : (if j₁.val < d then j₁.val else j₁.val - 1) =
          (if j₂.val < d then j₂.val else j₂.val - 1) := congrArg Fin.val hfin
      have hne1 : j₁.val ≠ d := h₁
      have hne2 : j₂.val ≠ d := h₂
      congr 1
      apply Fin.ext
      split_ifs at hv <;> omega

private theorem deadGate_no_readers {n : ℕ} (D : NormDAG n) (d : Fin D.numGates)
    (hdead : D.gateHasReader d = false) :
    D.output.readsGate d.val = false ∧
    ∀ g : Fin D.numGates, d.val < g.val → (D.gates g).readsGate d.val = false := by
  unfold NormDAG.gateHasReader at hdead
  rw [Bool.or_eq_false_iff] at hdead
  refine ⟨hdead.1, fun g hdg ↦ ?_⟩
  cases hrg : (D.gates g).readsGate d.val with
  | false => rfl
  | true =>
    exfalso
    have hmem : List.any (List.finRange D.numGates)
        (fun x ↦ decide (d.val < x.val) && (D.gates x).readsGate d.val) = true :=
      List.any_eq_true.mpr ⟨g, List.mem_finRange g, by simp [hdg, hrg]⟩
    rw [hmem] at hdead
    cases hdead.2

private def origGateIdx {N : ℕ} (d : Fin N) (k : Fin (N - 1)) : Fin N :=
  ⟨if k.val < d.val then k.val else k.val + 1, by
    have := d.isLt; have := k.isLt; split_ifs <;> omega⟩

private theorem shiftBound_origGateIdx {N : ℕ} (d : Fin N) (k : Fin (N - 1))
    (j : Fin (origGateIdx d k).val) (hjne : j.val ≠ d.val) :
    (if j.val < d.val then j.val else j.val - 1) < k.val := by
  have hji := j.isLt
  dsimp only [origGateIdx] at hji
  split_ifs at hji ⊢ <;> omega

private theorem gateOperands_notDead {n : ℕ} (D : NormDAG n) (d : Fin D.numGates)
    (hdead : D.gateHasReader d = false) (k : Fin (D.numGates - 1)) :
    (D.gates (origGateIdx d k)).lhs.ref.NotDead d.val ∧
    (D.gates (origGateIdx d k)).rhs.ref.NotDead d.val := by
  rcases deadGate_no_readers D d hdead with ⟨_, hgate_no⟩
  by_cases hkd : k.val < d.val
  · have horig_eq : (origGateIdx d k).val = k.val := by simp [origGateIdx, hkd]
    constructor
    · cases hr : (D.gates (origGateIdx d k)).lhs.ref with
      | input _ => trivial
      | gate j =>
        have hlt : j.val < k.val := lt_of_lt_of_eq j.isLt horig_eq
        change j.val ≠ d.val
        omega
    · cases hr : (D.gates (origGateIdx d k)).rhs.ref with
      | input _ => trivial
      | gate j =>
        have hlt : j.val < k.val := lt_of_lt_of_eq j.isLt horig_eq
        change j.val ≠ d.val
        omega
  · have hd_lt : d.val < (origGateIdx d k).val := by
      simp only [origGateIdx, hkd, ↓reduceIte]; omega
    have hno := hgate_no (origGateIdx d k) hd_lt
    unfold NormGate.readsGate at hno
    rw [Bool.or_eq_false_iff] at hno
    exact ⟨NormRef.notDead_of_isGateEq_false hno.1, NormRef.notDead_of_isGateEq_false hno.2⟩

private def shiftValDead {n N : ℕ} (d : Fin N) :
    (v : NormVal n N) → v.readsGate d.val = false → NormVal n (N - 1)
  | .constVal b, _ => .constVal b
  | .lit ⟨.input i, neg⟩, _ => .lit ⟨.input i, neg⟩
  | .lit ⟨.gate j, neg⟩, hout_no =>
    have hjne : j.val ≠ d.val :=
      NormRef.notDead_of_isGateEq_false (r := (.gate j : NormRef n N)) hout_no
    .lit ⟨.gate ⟨if j.val < d.val then j.val else j.val - 1,
      by have := j.isLt; have := d.isLt; split_ifs <;> omega⟩, neg⟩

private def removeDeadGate {n : ℕ} (D : NormDAG n) (d : Fin D.numGates)
    (hdead : D.gateHasReader d = false) : NormDAG n where
  numGates := D.numGates - 1
  gates := fun k ↦
    let gOrig := D.gates (origGateIdx d k)
    let hnot := gateOperands_notDead D d hdead k
    let hbnd := shiftBound_origGateIdx d k
    { isOr := gOrig.isOr
      lhs := ⟨shiftRefDead d.val hbnd gOrig.lhs.ref hnot.1, gOrig.lhs.neg⟩
      rhs := ⟨shiftRefDead d.val hbnd gOrig.rhs.ref hnot.2, gOrig.rhs.neg⟩
      distinct := fun heq ↦
        gOrig.distinct (shiftRefDead_inj d.val hbnd gOrig.lhs.ref gOrig.rhs.ref hnot.1 hnot.2 heq) }
  output := shiftValDead d D.output (deadGate_no_readers D d hdead).1

private theorem removeDeadGate_spec {n : ℕ} (D : NormDAG n) (d : Fin D.numGates)
    (hdead : D.gateHasReader d = false) :
    (removeDeadGate D d hdead).numGates < D.numGates ∧
    (removeDeadGate D d hdead).depth = D.depth ∧
    (removeDeadGate D d hdead).eval = D.eval := by
  let D' := removeDeadGate D d hdead
  have hlt : D'.numGates < D.numGates := by
    change D.numGates - 1 < D.numGates
    have := d.isLt; omega
  have hgd : ∀ (k_out : Fin (D.numGates - 1)),
      D'.gateDepths D'.numGates le_rfl k_out =
        D.gateDepths D.numGates le_rfl (origGateIdx d k_out) := by
    have hind : ∀ (m : ℕ) (hm : m < D.numGates - 1),
        D'.gateDepths D'.numGates le_rfl ⟨m, hm⟩ =
          D.gateDepths D.numGates le_rfl (origGateIdx d ⟨m, hm⟩) := by
      intro m
      refine Nat.strong_induction_on m fun k ih hk ↦ ?_
      rw [NormDAG.gateDepths_eq D', NormDAG.gateDepths_eq D]
      let kFin : Fin (D.numGates - 1) := ⟨k, hk⟩
      have href : ∀ (r : NormRef n (origGateIdx d kFin).val) (hne : r.NotDead d.val),
          (shiftRefDead d.val (shiftBound_origGateIdx d kFin) r hne).depthWith
            (fun j : Fin k ↦ D'.gateDepths D'.numGates le_rfl ⟨j.val, Nat.lt_trans j.isLt hk⟩) =
          r.depthWith
            (fun j : Fin (origGateIdx d kFin).val ↦
              D.gateDepths D.numGates le_rfl
                ⟨j.val, Nat.lt_trans j.isLt (origGateIdx d kFin).isLt⟩) := by
        intro r hne
        cases r with
        | input _ => rfl
        | gate j =>
          dsimp only [shiftRefDead]
          rw [NormRef.depthWith_gate, NormRef.depthWith_gate]
          let idx' := if j.val < d.val then j.val else j.val - 1
          have hidx'_lt : idx' < k := shiftBound_origGateIdx d kFin j hne
          rw [ih idx' hidx'_lt (Nat.lt_trans hidx'_lt hk)]
          congr 1
          apply Fin.ext
          have hjne : j.val ≠ d.val := hne
          change (if idx' < d.val then idx' else idx' + 1) = j.val
          dsimp only [idx']
          split_ifs <;> omega
      have hDgates : D'.gates kFin =
          { isOr := (D.gates (origGateIdx d kFin)).isOr
            lhs := ⟨shiftRefDead d.val (shiftBound_origGateIdx d kFin)
              (D.gates (origGateIdx d kFin)).lhs.ref (gateOperands_notDead D d hdead kFin).1,
              (D.gates (origGateIdx d kFin)).lhs.neg⟩
            rhs := ⟨shiftRefDead d.val (shiftBound_origGateIdx d kFin)
              (D.gates (origGateIdx d kFin)).rhs.ref (gateOperands_notDead D d hdead kFin).2,
              (D.gates (origGateIdx d kFin)).rhs.neg⟩
            distinct := _ } := rfl
      change (D'.gates kFin).depthWith _ = _
      rw [hDgates, NormGate.depthWith_eq, NormGate.depthWith_eq]
      dsimp only
      rw [href, href]
    intro k_out
    exact hind k_out.val k_out.isLt
  have hdepth : D'.depth = D.depth := by
    change (shiftValDead d D.output (deadGate_no_readers D d hdead).1).depthWith
        (D'.gateDepths D'.numGates le_rfl) =
      D.output.depthWith (D.gateDepths D.numGates le_rfl)
    have hshift_dep : ∀ (outv : NormVal n D.numGates) (hout_no : outv.readsGate d.val = false),
        (shiftValDead d outv hout_no).depthWith (D'.gateDepths D'.numGates le_rfl) =
          outv.depthWith (D.gateDepths D.numGates le_rfl) := by
      intro outv hout_no
      cases outv with
      | constVal _ => rfl
      | lit l =>
        rcases l with ⟨r, neg⟩
        cases r with
        | input _ => rfl
        | gate j =>
          have hjne : j.val ≠ d.val :=
            NormRef.notDead_of_isGateEq_false (r := (.gate j : NormRef n D.numGates)) hout_no
          have hidx_lt : (if j.val < d.val then j.val else j.val - 1) < D.numGates - 1 := by
            have := j.isLt; have := d.isLt; split_ifs <;> omega
          have hgd_eq := hgd ⟨if j.val < d.val then j.val else j.val - 1, hidx_lt⟩
          refine hgd_eq.trans ?_
          congr 1
          apply Fin.ext
          dsimp only [origGateIdx]
          split_ifs <;> omega
    exact hshift_dep D.output (deadGate_no_readers D d hdead).1
  refine ⟨hlt, hdepth, funext fun x ↦ ?_⟩
  have hgv : ∀ (k_out : Fin (D.numGates - 1)),
      D'.gateVals x D'.numGates le_rfl k_out =
        D.gateVals x D.numGates le_rfl (origGateIdx d k_out) := by
    have hind : ∀ (m : ℕ) (hm : m < D.numGates - 1),
        D'.gateVals x D'.numGates le_rfl ⟨m, hm⟩ =
          D.gateVals x D.numGates le_rfl (origGateIdx d ⟨m, hm⟩) := by
      intro m
      refine Nat.strong_induction_on m fun k ih hk ↦ ?_
      rw [NormDAG.gateVals_eq D', NormDAG.gateVals_eq D]
      let kFin : Fin (D.numGates - 1) := ⟨k, hk⟩
      have href : ∀ (r : NormRef n (origGateIdx d kFin).val) (hne : r.NotDead d.val),
          (shiftRefDead d.val (shiftBound_origGateIdx d kFin) r hne).evalWith x
            (fun j : Fin k ↦ D'.gateVals x D'.numGates le_rfl ⟨j.val, Nat.lt_trans j.isLt hk⟩) =
          r.evalWith x
            (fun j : Fin (origGateIdx d kFin).val ↦
              D.gateVals x D.numGates le_rfl
                ⟨j.val, Nat.lt_trans j.isLt (origGateIdx d kFin).isLt⟩) := by
        intro r hne
        cases r with
        | input _ => rfl
        | gate j =>
          dsimp only [shiftRefDead]
          rw [NormRef.evalWith_gate, NormRef.evalWith_gate]
          let idx' := if j.val < d.val then j.val else j.val - 1
          have hidx'_lt : idx' < k := shiftBound_origGateIdx d kFin j hne
          rw [ih idx' hidx'_lt (Nat.lt_trans hidx'_lt hk)]
          congr 1
          apply Fin.ext
          have hjne : j.val ≠ d.val := hne
          change (if idx' < d.val then idx' else idx' + 1) = j.val
          dsimp only [idx']
          split_ifs <;> omega
      have hDgates : D'.gates kFin =
          { isOr := (D.gates (origGateIdx d kFin)).isOr
            lhs := ⟨shiftRefDead d.val (shiftBound_origGateIdx d kFin)
              (D.gates (origGateIdx d kFin)).lhs.ref (gateOperands_notDead D d hdead kFin).1,
              (D.gates (origGateIdx d kFin)).lhs.neg⟩
            rhs := ⟨shiftRefDead d.val (shiftBound_origGateIdx d kFin)
              (D.gates (origGateIdx d kFin)).rhs.ref (gateOperands_notDead D d hdead kFin).2,
              (D.gates (origGateIdx d kFin)).rhs.neg⟩
            distinct := _ } := rfl
      change (D'.gates kFin).evalWith x _ = _
      rw [hDgates, NormGate.evalWith_eq, NormGate.evalWith_eq,
        NormLit.evalWith_eq, NormLit.evalWith_eq, NormLit.evalWith_eq, NormLit.evalWith_eq]
      dsimp only
      rw [href, href]
    intro k_out
    exact hind k_out.val k_out.isLt
  have hshift_out : ∀ (outv : NormVal n D.numGates) (hout_no : outv.readsGate d.val = false),
      (shiftValDead d outv hout_no).evalWith x (D'.gateVals x D'.numGates le_rfl) =
        outv.evalWith x (D.gateVals x D.numGates le_rfl) := by
    intro outv hout_no
    cases outv with
    | constVal _ => rfl
    | lit l =>
      rcases l with ⟨r, neg⟩
      cases r with
      | input _ => rfl
      | gate j =>
        have hjne : j.val ≠ d.val :=
          NormRef.notDead_of_isGateEq_false (r := (.gate j : NormRef n D.numGates)) hout_no
        have hidx_lt : (if j.val < d.val then j.val else j.val - 1) < D.numGates - 1 := by
          have := j.isLt; have := d.isLt; split_ifs <;> omega
        have hgv_eq := hgv ⟨if j.val < d.val then j.val else j.val - 1, hidx_lt⟩
        refine (congrArg (· ^^ neg) hgv_eq).trans ?_
        congr 2
        apply Fin.ext
        dsimp only [origGateIdx]
        split_ifs <;> omega
  exact hshift_out D.output (deadGate_no_readers D d hdead).1

/-- Eliminate one dead gate from `D` if one exists. -/
def gcStepNext {n : ℕ} (D : NormDAG n) : Option (NormDAG n) :=
  match (List.finRange D.numGates).find? (fun d ↦ !D.gateHasReader d) with
  | none => none
  | some d =>
    if hd : D.gateHasReader d = false then
      some (removeDeadGate D d hd)
    else
      none

private def gcLoop {n : ℕ} : ℕ → NormDAG n → NormDAG n
  | 0, D => D
  | fuel + 1, D =>
    match gcStepNext D with
    | none => D
    | some D' => gcLoop fuel D'

/-- **Live-gate garbage collection (`gcNormDAG`)**: removes all unreachable binary gates in at
most `D.numGates` steps, preserving evaluation and binary depth and yielding a trim `NormDAG`. -/
def gcNormDAG {n : ℕ} (D : NormDAG n) : NormDAG n :=
  gcLoop D.numGates D

/-- `gcStepNext` returns `none` when no dead gate exists. -/
theorem gcStepNext_eq_none {n : ℕ} (D : NormDAG n)
    (h : (List.finRange D.numGates).find? (fun d ↦ !D.gateHasReader d) = none) :
    gcStepNext D = none := by
  unfold gcStepNext; rw [h]

/-- `r'` is the dead-gate shift of `r` after deleting gate `d`. -/
@[expose] def NormRef.ShiftedBy {n b b' : ℕ} (d : ℕ) : NormRef n b → NormRef n b' → Prop
  | .input i, .input i' => i = i'
  | .gate j, .gate j' => j'.val = (if j.val < d then j.val else j.val - 1)
  | _, _ => False

/-- Input case of `NormRef.ShiftedBy`. -/
theorem NormRef.shiftedBy_input_iff {n b b' : ℕ} (d : ℕ) (i i' : Fin n) :
    (NormRef.input i : NormRef n b).ShiftedBy d (NormRef.input i' : NormRef n b') ↔ i = i' :=
  Iff.rfl

/-- Gate case of `NormRef.ShiftedBy`. -/
theorem NormRef.shiftedBy_gate_iff {n b b' : ℕ} (d : ℕ) (j : Fin b) (j' : Fin b') :
    (NormRef.gate j : NormRef n b).ShiftedBy d (NormRef.gate j' : NormRef n b') ↔
      j'.val = (if j.val < d then j.val else j.val - 1) := Iff.rfl

/-- `v'` is the dead-gate shift of `v` after deleting gate `d`. -/
@[expose] def NormVal.ShiftedBy {n b b' : ℕ} (d : ℕ) : NormVal n b → NormVal n b' → Prop
  | .constVal c, .constVal c' => c = c'
  | .lit l, .lit l' => l.ref.ShiftedBy d l'.ref ∧ l.neg = l'.neg
  | _, _ => False

/-- Constant case of `NormVal.ShiftedBy`. -/
theorem NormVal.shiftedBy_constVal_iff {n b b' : ℕ} (d : ℕ) (c c' : Bool) :
    (NormVal.constVal c : NormVal n b).ShiftedBy d (NormVal.constVal c' : NormVal n b') ↔
      c = c' := Iff.rfl

/-- Exact gate-list and output characterization of a single `gcStepNext` deletion of dead gate `d`.
-/
theorem gcStepNext_eq_some {n : ℕ} (D : NormDAG n) (d : Fin D.numGates)
    (h : (List.finRange D.numGates).find? (fun g ↦ !D.gateHasReader g) = some d) :
    ∃ D' : NormDAG n, gcStepNext D = some D' ∧
      ∃ hnum : D'.numGates = D.numGates - 1,
      (∀ k : Fin (D.numGates - 1),
        let gNew := D'.gates ⟨k.val, hnum.symm ▸ k.isLt⟩
        let orig : Fin D.numGates :=
          ⟨if k.val < d.val then k.val else k.val + 1, by
            have := d.isLt; have := k.isLt; split_ifs <;> omega⟩
        let gOld := D.gates orig
        gNew.isOr = gOld.isOr ∧ gNew.lhs.neg = gOld.lhs.neg ∧ gNew.rhs.neg = gOld.rhs.neg ∧
        gOld.lhs.ref.ShiftedBy d.val gNew.lhs.ref ∧
        gOld.rhs.ref.ShiftedBy d.val gNew.rhs.ref) ∧
      D.output.ShiftedBy d.val D'.output := by
  have hfind := List.find?_some h
  have hd : D.gateHasReader d = false := Bool.not_eq_true' _ |>.mp hfind
  refine ⟨removeDeadGate D d hd, by unfold gcStepNext; rw [h]; simp only [hd, ↓reduceDIte],
    rfl, fun k ↦ ?_, ?_⟩
  · have href : ∀ (r : NormRef n (origGateIdx d k).val) (hp : r.NotDead d.val),
        r.ShiftedBy d.val (shiftRefDead d.val (shiftBound_origGateIdx d k) r hp) := by
      intro r hp; cases r <;> rfl
    exact ⟨rfl, rfl, rfl, href _ (gateOperands_notDead D d hd k).1,
      href _ (gateOperands_notDead D d hd k).2⟩
  · have hval : ∀ (v : NormVal n D.numGates) (hv : v.readsGate d.val = false),
        v.ShiftedBy d.val (shiftValDead d v hv) := by
      intro v hv
      cases v with
      | constVal _ => rfl
      | lit l => rcases l with ⟨r, neg⟩; cases r <;> exact ⟨rfl, rfl⟩
    exact hval D.output (deadGate_no_readers D d hd).1

/-- `gcNormDAG` equals iterating one step of `(gcStepNext ·).getD ·` `D.numGates` times. -/
theorem gcNormDAG_eq_iterate {n : ℕ} (D : NormDAG n) :
    gcNormDAG D = (fun D' ↦ (gcStepNext D').getD D')^[D.numGates] D := by
  have hloop : ∀ (f : ℕ) (A : NormDAG n),
      gcLoop f A = (fun D' ↦ (gcStepNext D').getD D')^[f] A := by
    intro f
    induction f with
    | zero => intro _; rfl
    | succ f ih =>
      intro A
      rw [Function.iterate_succ_apply]
      unfold gcLoop
      cases h : gcStepNext A with
      | none =>
        dsimp only [Option.getD]
        clear ih
        induction f with
        | zero => rfl
        | succ f' ih' => rw [Function.iterate_succ_apply, h]; exact ih'
      | some A' => exact ih A'
  exact hloop D.numGates D

/-- Specification of `gcNormDAG`: never increases gate count, preserves depth and semantics, and
produces a trim DAG. -/
theorem gcNormDAG_spec {n : ℕ} (D : NormDAG n) :
    (gcNormDAG D).numGates ≤ D.numGates ∧
    (gcNormDAG D).depth = D.depth ∧
    (gcNormDAG D).eval = D.eval ∧
    (gcNormDAG D).IsTrim := by
  have hstep : ∀ a b : NormDAG n, gcStepNext a = some b →
      b.numGates < a.numGates ∧ b.depth = a.depth ∧ b.eval = a.eval := by
    intro a b hnx
    unfold gcStepNext at hnx
    cases hf : (List.finRange a.numGates).find? (fun d ↦ !a.gateHasReader d) with
    | none => rw [hf] at hnx; cases hnx
    | some d =>
      rw [hf] at hnx
      dsimp only at hnx
      by_cases hd : a.gateHasReader d = false
      · simp only [hd, ↓reduceDIte, Option.some.injEq] at hnx
        subst hnx
        exact removeDeadGate_spec a d hd
      · simp only [hd] at hnx; cases hnx
  have hnf : ∀ a : NormDAG n, gcStepNext a = none → a.IsTrim := by
    intro a hnx d
    unfold gcStepNext at hnx
    cases hf : (List.finRange a.numGates).find? (fun x ↦ !a.gateHasReader x) with
    | none =>
      have hall := List.find?_eq_none.mp hf d (List.mem_finRange d)
      cases h : a.gateHasReader d <;> simp_all
    | some d₀ =>
      rw [hf] at hnx
      dsimp only at hnx
      have hp := List.find?_some hf
      have hd₀ : a.gateHasReader d₀ = false := by
        cases h : a.gateHasReader d₀ <;> simp_all
      simp only [hd₀, ↓reduceDIte] at hnx
      cases hnx
  have hrun : ∀ (fuel : ℕ) (a : NormDAG n), a.numGates ≤ fuel →
      (gcLoop fuel a).numGates ≤ a.numGates ∧
      (gcLoop fuel a).depth = a.depth ∧
      (gcLoop fuel a).eval = a.eval ∧
      (gcLoop fuel a).IsTrim := by
    intro fuel
    induction fuel with
    | zero =>
      intro a ha
      refine ⟨le_rfl, rfl, rfl, fun d ↦ ?_⟩
      have : d.val < 0 := Nat.lt_of_lt_of_le d.isLt ha
      omega
    | succ fuel ih =>
      intro a ha
      dsimp only [gcLoop]
      cases hnx : gcStepNext a with
      | none => exact ⟨le_rfl, rfl, rfl, hnf a hnx⟩
      | some b =>
        rcases hstep a b hnx with ⟨hlt, hdep, hev⟩
        rcases ih b (by omega) with ⟨hle', hdep', hev', htrim'⟩
        exact ⟨le_trans hle' (Nat.le_of_lt hlt), hdep'.trans hdep, hev'.trans hev, htrim'⟩
  exact hrun D.numGates D le_rfl

private theorem NormDAG.trim_last_read_by_output {n : ℕ} {D : NormDAG n} (htrim : D.IsTrim)
    (hpos : 0 < D.numGates) : D.output.readsGate (D.numGates - 1) = true := by
  let lastG : Fin D.numGates := ⟨D.numGates - 1, by omega⟩
  have hlast := htrim lastG
  unfold NormDAG.gateHasReader at hlast
  have hno_later : List.any (List.finRange D.numGates)
      (fun g ↦ decide (lastG.val < g.val) && (D.gates g).readsGate lastG.val) = false := by
    rw [List.any_eq_false]
    intro g _; have := g.isLt; simp [lastG, show ¬ (D.numGates - 1 < g.val) by omega]
  rw [hno_later, Bool.or_false] at hlast
  exact hlast

/-- In any trim `NormDAG`, if `output` references `.gate g_out`, then `g_out` is the last gate
(`g_out.val + 1 = D.numGates`) and no gate reads `g_out`. -/
theorem NormDAG.trim_output_gate_is_last {n : ℕ} {D : NormDAG n} (htrim : D.IsTrim)
    {g_out : Fin D.numGates} {neg : Bool}
    (hout : D.output = .lit ⟨.gate g_out, neg⟩) :
    g_out.val + 1 = D.numGates ∧
    ∀ g : Fin D.numGates, (D.gates g).readsGate g_out.val = false := by
  have hpos : 0 < D.numGates := Nat.lt_of_le_of_lt (Nat.zero_le _) g_out.isLt
  have hlast := NormDAG.trim_last_read_by_output htrim hpos
  rw [hout] at hlast
  simp only [NormVal.readsGate_lit, NormRef.isGateEq_gate, decide_eq_true_eq] at hlast
  have heq : g_out.val + 1 = D.numGates := by omega
  exact ⟨heq, fun g ↦ (D.gates g).readsGate_eq_false_of_le (by have := g.isLt; omega)⟩

/-- Any trim `NormDAG` whose output is a constant `.constVal c` has `0` gates. -/
theorem NormDAG.trim_const_output_zero_gates {n : ℕ} {D : NormDAG n} (htrim : D.IsTrim)
    {c : Bool} (hout : D.output = .constVal c) : D.numGates = 0 := by
  refine Decidable.byContradiction fun hne ↦ ?_
  have hlast := NormDAG.trim_last_read_by_output htrim (Nat.pos_of_ne_zero hne)
  rw [hout] at hlast; cases hlast

/-- Any trim `NormDAG` with `0 < D.numGates` has output pointing to its last gate. -/
theorem NormDAG.trim_pos_output_is_last_gate {n : ℕ} {D : NormDAG n} (htrim : D.IsTrim)
    (hpos : 0 < D.numGates) :
    ∃ (g_out : Fin D.numGates) (neg : Bool),
      D.output = .lit ⟨.gate g_out, neg⟩ ∧ g_out.val + 1 = D.numGates := by
  have hlast := NormDAG.trim_last_read_by_output htrim hpos
  cases hout : D.output with
  | constVal c => rw [hout] at hlast; cases hlast
  | lit l =>
    rcases l with ⟨r, neg⟩
    cases r with
    | input i => rw [hout] at hlast; cases hlast
    | gate g_out =>
      rw [hout] at hlast
      simp only [NormVal.readsGate_lit, NormRef.isGateEq_gate, decide_eq_true_eq] at hlast
      exact ⟨g_out, neg, rfl, by omega⟩

/-- Garbage-collecting a `NormDAG` with constant output leaves `0` gates. -/
theorem gcNormDAG_const_output_zero_gates {n : ℕ} (D : NormDAG n) {c : Bool}
    (hout : D.output = .constVal c) : (gcNormDAG D).numGates = 0 := by
  have hpres : ∀ (fuel : ℕ) (a : NormDAG n), a.output = .constVal c →
      (gcLoop fuel a).output = .constVal c := by
    intro fuel
    induction fuel with
    | zero => intro a ha; exact ha
    | succ fuel ih =>
      intro a ha
      dsimp only [gcLoop]
      cases hnx : gcStepNext a with
      | none => exact ha
      | some b =>
        apply ih b
        unfold gcStepNext at hnx
        cases hf : (List.finRange a.numGates).find? (fun d ↦ !a.gateHasReader d) with
        | none => rw [hf] at hnx; cases hnx
        | some d =>
          rw [hf] at hnx; dsimp only at hnx
          by_cases hd : a.gateHasReader d = false
          · simp only [hd, ↓reduceDIte, Option.some.injEq] at hnx
            subst hnx
            have hsc : ∀ (outv : NormVal n a.numGates) (hno : outv.readsGate d.val = false),
                outv = .constVal c → shiftValDead d outv hno = .constVal c := by
              rintro _ _ rfl; rfl
            exact hsc a.output (deadGate_no_readers a d hd).1 ha
          · simp only [hd] at hnx; cases hnx
  have hout_gc : (gcNormDAG D).output = .constVal c := hpres D.numGates D hout
  exact NormDAG.trim_const_output_zero_gates (gcNormDAG_spec D).2.2.2 hout_gc


/-! ## 2. Single-Variable Restriction and 3-Gate Elimination -/

/-- Accumulator for bottom-up input restriction `x_p := b` of a `NormDAG (m + 1)`. -/
structure RestrictAcc (m k : ℕ) : Type where
  /-- Emitted restricted binary-gate prefix. -/
  pref : DAGPrefix m
  /-- Mapping from original gate indices `< k` to restricted normalized values. -/
  gateMap : Fin k → NormVal m pref.numGates

/-- Map a reference through restriction `x_p := b` and accumulator `st`. -/
@[expose] def mapRestrictRef {m k : ℕ} (p : Fin (m + 1)) (b : Bool) (st : RestrictAcc m k) :
    NormRef (m + 1) k → NormVal m st.pref.numGates
  | .input i =>
    if h : i = p then .constVal b
    else .lit ⟨.input (compressFin p i h), false⟩
  | .gate j => st.gateMap j

/-- Restricting the target input `p` yields `.constVal b`. -/
@[simp] theorem mapRestrictRef_input_self {m k : ℕ} (p : Fin (m + 1)) (b : Bool)
    (st : RestrictAcc m k) : mapRestrictRef p b st (.input p) = .constVal b := by
  simp [mapRestrictRef]

/-- Restricting a distinct input `i ≠ p` shifts its index via `compressFin`. -/
theorem mapRestrictRef_input_ne {m k : ℕ} (p : Fin (m + 1)) (b : Bool) (st : RestrictAcc m k)
    {i : Fin (m + 1)} (h : i ≠ p) :
    mapRestrictRef p b st (.input i) = .lit ⟨.input (compressFin p i h), false⟩ := by
  simp [mapRestrictRef, h]

/-- Restricting a gate reference looks up `st.gateMap`. -/
@[simp] theorem mapRestrictRef_gate {m k : ℕ} (p : Fin (m + 1)) (b : Bool) (st : RestrictAcc m k)
    (j : Fin k) : mapRestrictRef p b st (.gate j) = st.gateMap j := rfl

/-- Map a literal through restriction `x_p := b` and accumulator `st`. -/
@[expose] def mapRestrictLit {m k : ℕ} (p : Fin (m + 1)) (b : Bool) (st : RestrictAcc m k)
    (l : NormLit (m + 1) k) : NormVal m st.pref.numGates :=
  let v := mapRestrictRef p b st l.ref
  if l.neg then v.negate else v

/-- Equation for `mapRestrictLit`. -/
theorem mapRestrictLit_eq {m k : ℕ} (p : Fin (m + 1)) (b : Bool) (st : RestrictAcc m k)
    (l : NormLit (m + 1) k) :
    mapRestrictLit p b st l =
      if l.neg then (mapRestrictRef p b st l.ref).negate else mapRestrictRef p b st l.ref := rfl

/-- Map a normalized value through restriction `x_p := b` and accumulator `st`. -/
@[expose] def mapRestrictVal {m k : ℕ} (p : Fin (m + 1)) (b : Bool) (st : RestrictAcc m k) :
    NormVal (m + 1) k → NormVal m st.pref.numGates
  | .constVal c => .constVal c
  | .lit l => mapRestrictLit p b st l

/-- Restricting a constant value leaves it unchanged. -/
@[simp] theorem mapRestrictVal_constVal {m k : ℕ} (p : Fin (m + 1)) (b c : Bool)
    (st : RestrictAcc m k) :
    mapRestrictVal p b st (.constVal c) = .constVal c := rfl

/-- Restricting a literal value delegates to `mapRestrictLit`. -/
@[simp] theorem mapRestrictVal_lit {m k : ℕ} (p : Fin (m + 1)) (b : Bool) (st : RestrictAcc m k)
    (l : NormLit (m + 1) k) :
    mapRestrictVal p b st (.lit l) = mapRestrictLit p b st l := rfl

/-- Process one gate under restriction `x_p := b` using `smartBin`. -/
@[expose] def restrictStep {m k : ℕ} (p : Fin (m + 1)) (b : Bool) (st : RestrictAcc m k)
    (ng : NormGate (m + 1) k) : RestrictAcc m (k + 1) :=
  let u := mapRestrictLit p b st ng.lhs
  let v := mapRestrictLit p b st ng.rhs
  let sb := smartBin st.pref ng.isOr u v
  have hle : st.pref.numGates ≤ sb.pref.numGates := by rw [smartBin_numGates]; omega
  { pref := sb.pref
    gateMap := fun j ↦
      if hj : j.val < k then (st.gateMap ⟨j.val, hj⟩).castLE hle else sb.val }

/-- Prefix projection of `restrictStep`. -/
theorem restrictStep_pref {m k : ℕ} (p : Fin (m + 1)) (b : Bool) (st : RestrictAcc m k)
    (ng : NormGate (m + 1) k) :
    (restrictStep p b st ng).pref =
      (smartBin st.pref ng.isOr (mapRestrictLit p b st ng.lhs)
        (mapRestrictLit p b st ng.rhs)).pref := rfl

/-- Earlier gate-map entry after `restrictStep`. -/
theorem restrictStep_gateMap_castSucc {m k : ℕ} (p : Fin (m + 1)) (b : Bool) (st : RestrictAcc m k)
    (ng : NormGate (m + 1) k) (j : Fin k) :
    ∃ hle : st.pref.numGates ≤ (restrictStep p b st ng).pref.numGates,
      (restrictStep p b st ng).gateMap j.castSucc = (st.gateMap j).castLE hle :=
  ⟨by dsimp only [restrictStep]; rw [smartBin_numGates]; omega, by
    dsimp only [restrictStep]; simp only [Fin.val_castSucc, j.isLt, ↓reduceDIte]⟩

/-- Newly added gate-map entry after `restrictStep`. -/
theorem restrictStep_gateMap_last {m k : ℕ} (p : Fin (m + 1)) (b : Bool) (st : RestrictAcc m k)
    (ng : NormGate (m + 1) k) :
    (restrictStep p b st ng).gateMap (Fin.last k) =
      (smartBin st.pref ng.isOr (mapRestrictLit p b st ng.lhs)
        (mapRestrictLit p b st ng.rhs)).val := by
  dsimp only [restrictStep]; simp only [Fin.val_last, lt_irrefl, ↓reduceDIte]

/-- Bottom-up restriction of the first `k` gates of `D : NormDAG (m + 1)`. -/
@[expose] def restrictPrefix {m : ℕ} (D : NormDAG (m + 1)) (p : Fin (m + 1)) (b : Bool) :
    (k : ℕ) → k ≤ D.numGates → RestrictAcc m k :=
  Nat.rec
    (fun _ ↦ { pref := ⟨0, fun g ↦ g.elim0⟩, gateMap := fun j ↦ j.elim0 })
    (fun k ih hk ↦ restrictStep p b (ih (Nat.le_of_succ_le hk)) (D.gates ⟨k, hk⟩))

private theorem restrictPrefix_succ {m : ℕ} (D : NormDAG (m + 1)) (p : Fin (m + 1)) (b : Bool)
    (k : ℕ) (hk : k + 1 ≤ D.numGates) :
    restrictPrefix D p b (k + 1) hk =
      restrictStep p b (restrictPrefix D p b k (Nat.le_of_succ_le hk)) (D.gates ⟨k, hk⟩) := rfl

private def gateEmittedAt {m : ℕ} (D : NormDAG (m + 1)) (p : Fin (m + 1)) (b : Bool)
    (g : Fin D.numGates) : Bool :=
  let st := restrictPrefix D p b g.val (Nat.le_of_succ_le g.isLt)
  let ng := D.gates g
  (smartBin st.pref ng.isOr (mapRestrictLit p b st ng.lhs) (mapRestrictLit p b st ng.rhs)).emitted

/-- Restricted `NormDAG` prior to dead-gate garbage collection. -/
@[expose] def restrictRawDAG {m : ℕ} (D : NormDAG (m + 1)) (p : Fin (m + 1)) (b : Bool) :
    NormDAG m :=
  let st := restrictPrefix D p b D.numGates le_rfl
  st.pref.toNormDAG (mapRestrictVal p b st D.output)

/-- Equation for `restrictRawDAG`. -/
theorem restrictRawDAG_eq {m : ℕ} (D : NormDAG (m + 1)) (p : Fin (m + 1)) (b : Bool) :
    restrictRawDAG D p b =
      (restrictPrefix D p b D.numGates le_rfl).pref.toNormDAG
        (mapRestrictVal p b (restrictPrefix D p b D.numGates le_rfl) D.output) := rfl

/-- Restrict input `x_p := b` in `D : NormDAG (m + 1)`, apply convergent `R_B` gate simplification,
and garbage-collect dead gates (`gcNormDAG`). -/
@[expose] def restrictNormDAG {m : ℕ} (D : NormDAG (m + 1)) (p : Fin (m + 1)) (b : Bool) :
    NormDAG m :=
  gcNormDAG (restrictRawDAG D p b)

/-- Equation for `restrictNormDAG`. -/
theorem restrictNormDAG_eq {m : ℕ} (D : NormDAG (m + 1)) (p : Fin (m + 1)) (b : Bool) :
    restrictNormDAG D p b = gcNormDAG (restrictRawDAG D p b) := rfl

private theorem restrictRawDAG_spec {m : ℕ} (D : NormDAG (m + 1)) (p : Fin (m + 1)) (b : Bool) :
    (restrictRawDAG D p b).numGates =
      ((List.finRange D.numGates).filter (gateEmittedAt D p b)).length ∧
    ∀ y : BitString m, (restrictRawDAG D p b).eval y = D.eval (insertBit p b y) := by
  have hcast_old : ∀ {k : ℕ} (st₀ : RestrictAcc m k) (isOr : Bool)
      (u v : NormVal m st₀.pref.numGates) (y : BitString m) (val₀ : NormVal m st₀.pref.numGates)
      (hle : st₀.pref.numGates ≤ (smartBin st₀.pref isOr u v).pref.numGates),
      (val₀.castLE hle).evalWith y ((smartBin st₀.pref isOr u v).pref.gateVals y) =
        val₀.evalWith y (st₀.pref.gateVals y) := by
    intro k st₀ isOr u v y val₀ hle
    cases val₀ with
    | constVal _ => rfl
    | lit l =>
      rcases l with ⟨r, neg⟩
      cases r with
      | input _ => rfl
      | gate j =>
        simp [NormLit.evalWith_eq, smartBin_old_gateVals st₀.pref isOr u v y j hle]
  have hpref : ∀ (k : ℕ) (hk : k ≤ D.numGates),
      let st := restrictPrefix D p b k hk
      st.pref.numGates =
        ((List.finRange k).filter fun j : Fin k ↦
          gateEmittedAt D p b ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩).length ∧
      ∀ (y : BitString m) (j : Fin k),
        (st.gateMap j).evalWith y (st.pref.gateVals y) =
          D.gateVals (insertBit p b y) D.numGates le_rfl
            ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine ⟨by simp [restrictPrefix], fun _ j ↦ j.elim0⟩
    | succ k ih =>
      intro hk
      rcases ih (Nat.le_of_succ_le hk) with ⟨hcnt, hev⟩
      dsimp only
      rw [restrictPrefix_succ]
      set st₀ := restrictPrefix D p b k (Nat.le_of_succ_le hk)
      set ng := D.gates ⟨k, hk⟩
      have hfin_split : ((List.finRange (k + 1)).filter fun j : Fin (k + 1) ↦
          gateEmittedAt D p b ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩).length =
          ((List.finRange k).filter fun j : Fin k ↦
            gateEmittedAt D p b
              ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hk)⟩).length +
          (if gateEmittedAt D p b ⟨k, hk⟩ then 1 else 0) := by
        rw [List.finRange_succ_last, List.filter_append, List.length_append, List.filter_map]
        congr 1
        · rw [List.length_map]; rfl
        · simp only [List.filter, Fin.last]
          cases gateEmittedAt D p b ⟨k, hk⟩ <;> rfl
      have hlit : ∀ (y : BitString m) (l : NormLit (m + 1) k),
          (mapRestrictLit p b st₀ l).evalWith y (st₀.pref.gateVals y) =
            l.evalWith (insertBit p b y)
              (fun j : Fin k ↦ D.gateVals (insertBit p b y) D.numGates le_rfl
                ⟨j.val, Nat.lt_trans j.isLt hk⟩) := by
        intro y l
        rcases l with ⟨r, neg⟩
        have href : (mapRestrictRef p b st₀ r).evalWith y (st₀.pref.gateVals y) =
            r.evalWith (insertBit p b y)
              (fun j : Fin k ↦ D.gateVals (insertBit p b y) D.numGates le_rfl
                ⟨j.val, Nat.lt_trans j.isLt hk⟩) := by
          cases r with
          | input i =>
            dsimp only [mapRestrictRef]
            rw [NormRef.evalWith_input]
            by_cases hip : i = p
            · subst hip; simp only [↓reduceDIte, insertBit_same]; rfl
            · simp only [hip, ↓reduceDIte, insertBit_ne p i b y hip, NormVal.evalWith_lit,
                NormLit.evalWith_eq, NormRef.evalWith_input, Bool.xor_false]
          | gate j => exact hev y j
        dsimp only [mapRestrictLit]
        rw [NormLit.evalWith_eq]
        cases neg
        · simp only [Bool.false_eq_true, ↓reduceIte, href, Bool.xor_false]
        · simp only [↓reduceIte, NormVal.evalWith_negate, href, Bool.xor_true]
      dsimp only [restrictStep]
      refine ⟨?_, fun y j ↦ ?_⟩
      · rw [smartBin_numGates, hcnt, hfin_split]
        rfl
      · by_cases hj : j.val < k
        · simp only [hj, ↓reduceDIte, hcast_old]
          exact hev y ⟨j.val, hj⟩
        · have hjk : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp only; have := j.isLt; omega)
          subst hjk
          simp only [lt_irrefl, ↓reduceDIte, smartBin_eval, hlit y ng.lhs, hlit y ng.rhs,
            NormDAG.gateVals_eq D (insertBit p b y) ⟨k, hk⟩]
          rfl
  rcases hpref D.numGates le_rfl with ⟨hcnt, hev⟩
  refine ⟨hcnt, fun y ↦ ?_⟩
  let st := restrictPrefix D p b D.numGates le_rfl
  change (mapRestrictVal p b st D.output).evalWith y (st.pref.gateVals y) =
    D.output.evalWith (insertBit p b y) (D.gateVals (insertBit p b y) D.numGates le_rfl)
  cases D.output with
  | constVal _ => rfl
  | lit l =>
    rcases l with ⟨r, neg⟩
    have href : (mapRestrictRef p b st r).evalWith y (st.pref.gateVals y) =
        r.evalWith (insertBit p b y) (D.gateVals (insertBit p b y) D.numGates le_rfl) := by
      cases r with
      | input i =>
        dsimp only [mapRestrictRef]
        rw [NormRef.evalWith_input]
        by_cases hip : i = p
        · subst hip; simp only [↓reduceDIte, insertBit_same]; rfl
        · simp only [hip, ↓reduceDIte, insertBit_ne p i b y hip, NormVal.evalWith_lit,
            NormLit.evalWith_eq, NormRef.evalWith_input, Bool.xor_false]
      | gate j => exact hev y j
    dsimp only [mapRestrictVal, mapRestrictLit]
    cases neg
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [href, NormVal.evalWith_lit, NormLit.evalWith_eq]
      exact (Bool.xor_false _).symm
    · simp only [↓reduceIte]
      rw [NormVal.evalWith_negate, href, NormVal.evalWith_lit, NormLit.evalWith_eq]
      exact (Bool.xor_true _).symm

/-- Specification of `restrictNormDAG`: never increases gate count, implements restriction
`x_p := b`, and yields a trim `NormDAG`. -/
theorem restrictNormDAG_spec {m : ℕ} (D : NormDAG (m + 1)) (p : Fin (m + 1)) (b : Bool) :
    (restrictNormDAG D p b).numGates ≤ D.numGates ∧
    (∀ y : BitString m, (restrictNormDAG D p b).eval y = D.eval (insertBit p b y)) ∧
    (restrictNormDAG D p b).IsTrim := by
  rcases restrictRawDAG_spec D p b with ⟨hraw_cnt, hraw_ev⟩
  rcases gcNormDAG_spec (restrictRawDAG D p b) with ⟨hgc_cnt, _, hgc_ev, hgc_trim⟩
  have hraw_le : (restrictRawDAG D p b).numGates ≤ D.numGates := by
    rw [hraw_cnt]
    exact le_trans (List.length_filter_le _ _) (by simp)
  exact ⟨le_trans hgc_cnt hraw_le, fun y ↦ (congrFun hgc_ev y).trans (hraw_ev y), hgc_trim⟩

/-- Test whether `r : NormRef n bound` is the primary input `p`. -/
@[expose] def NormRef.isInputEq {n bound : ℕ} (r : NormRef n bound) (p : Fin n) : Bool :=
  match r with
  | .input i => decide (i = p)
  | .gate _ => false

/-- Input reference `i` matches input `p` iff `i = p`. -/
@[simp] theorem NormRef.isInputEq_input {n bound : ℕ} (i p : Fin n) :
    (NormRef.input i : NormRef n bound).isInputEq p = decide (i = p) := rfl

/-- Gate references never match a primary input. -/
@[simp] theorem NormRef.isInputEq_gate {n bound : ℕ} (j : Fin bound) (p : Fin n) :
    (NormRef.gate j : NormRef n bound).isInputEq p = false := rfl

/-- Test whether `g : NormGate n bound` reads primary input `p` on either operand. -/
@[expose] def NormGate.readsInput {n bound : ℕ} (g : NormGate n bound) (p : Fin n) : Bool :=
  g.lhs.ref.isInputEq p || g.rhs.ref.isInputEq p

/-- Decomposition of `NormGate.readsInput`. -/
theorem NormGate.readsInput_eq_or {n bound : ℕ} (g : NormGate n bound) (p : Fin n) :
    g.readsInput p = (g.lhs.ref.isInputEq p || g.rhs.ref.isInputEq p) := rfl

/-- Value `b : Bool` of `x_p` that fixes a gate `g` reading `.input p` to its absorbing constant
`g.isOr`. -/
@[expose] def fixingValForInput {n bound : ℕ} (g : NormGate n bound) (p : Fin n) : Bool :=
  if g.lhs.ref.isInputEq p then xor g.isOr g.lhs.neg
  else xor g.isOr g.rhs.neg

/-- Equation for `fixingValForInput`. -/
theorem fixingValForInput_eq_if {n bound : ℕ} (g : NormGate n bound) (p : Fin n) :
    fixingValForInput g p =
      if g.lhs.ref.isInputEq p then xor g.isOr g.lhs.neg else xor g.isOr g.rhs.neg := rfl

private theorem NormLit.ext_ref {n bound : ℕ} (l : NormLit n bound) {r : NormRef n bound}
    (h : l.ref = r) : l = ⟨r, l.neg⟩ := by
  cases l; dsimp only at h; subst h; rfl

private theorem mapRestrictLit_input_eq {m k : ℕ} (p : Fin (m + 1)) (b : Bool)
    (st : RestrictAcc m k) (neg : Bool) :
    mapRestrictLit p b st ⟨.input p, neg⟩ = .constVal (xor b neg) := by
  simp only [mapRestrictLit, mapRestrictRef, ↓reduceDIte]
  cases neg <;> cases b <;> rfl

private theorem gateEmittedAt_false_of_readsInput {m : ℕ} (D : NormDAG (m + 1))
    (p : Fin (m + 1)) (b : Bool) (g : Fin D.numGates)
    (hrd : (D.gates g).readsInput p = true) :
    gateEmittedAt D p b g = false := by
  unfold NormGate.readsInput at hrd
  rw [Bool.or_eq_true] at hrd
  unfold gateEmittedAt
  dsimp only
  rcases hrd with hl | hr
  · cases hl_ref : (D.gates g).lhs.ref with
    | gate _ => rw [hl_ref] at hl; cases hl
    | input i =>
      rw [hl_ref] at hl
      simp only [NormRef.isInputEq, decide_eq_true_eq] at hl
      subst hl
      rw [NormLit.ext_ref (D.gates g).lhs hl_ref, mapRestrictLit_input_eq]
      exact smartBin_const_left_not_emitted _ _ _ _
  · cases hr_ref : (D.gates g).rhs.ref with
    | gate _ => rw [hr_ref] at hr; cases hr
    | input i =>
      rw [hr_ref] at hr
      simp only [NormRef.isInputEq, decide_eq_true_eq] at hr
      subst hr
      rw [NormLit.ext_ref (D.gates g).rhs hr_ref, mapRestrictLit_input_eq]
      exact smartBin_const_right_not_emitted _ _ _ _

private theorem restrictPrefix_absorbs_fixed_gate {m : ℕ} (D : NormDAG (m + 1))
    (p : Fin (m + 1)) (f : Fin D.numGates) (hrd : (D.gates f).readsInput p = true) :
    let b := fixingValForInput (D.gates f) p
    ∀ (k : ℕ) (hk : k ≤ D.numGates) (hfk : f.val < k),
      (restrictPrefix D p b k hk).gateMap ⟨f.val, hfk⟩ = .constVal (D.gates f).isOr := by
  intro b
  have hval_at_f :
      let st_f := restrictPrefix D p b f.val (Nat.le_of_succ_le f.isLt)
      let ng := D.gates f
      (smartBin st_f.pref ng.isOr (mapRestrictLit p b st_f ng.lhs)
        (mapRestrictLit p b st_f ng.rhs)).val = .constVal ng.isOr := by
    dsimp only
    set st_f := restrictPrefix D p b f.val (Nat.le_of_succ_le f.isLt)
    by_cases hl : (D.gates f).lhs.ref.isInputEq p = true
    · have hb_eq : b = xor (D.gates f).isOr (D.gates f).lhs.neg := by
        simp only [b, fixingValForInput, hl, ↓reduceIte]
      cases hl_ref : (D.gates f).lhs.ref with
      | gate _ => rw [hl_ref] at hl; cases hl
      | input i =>
        rw [hl_ref] at hl
        simp only [NormRef.isInputEq, decide_eq_true_eq] at hl
        subst hl
        have hxor : xor b (D.gates f).lhs.neg = (D.gates f).isOr := by
          rw [hb_eq]; cases (D.gates f).isOr <;> cases (D.gates f).lhs.neg <;> rfl
        rw [NormLit.ext_ref (D.gates f).lhs hl_ref, mapRestrictLit_input_eq, hxor]
        exact smartBin_absorb_left _ _ _
    · have hl_f : (D.gates f).lhs.ref.isInputEq p = false := by
        cases h : (D.gates f).lhs.ref.isInputEq p <;> simp_all
      have hr : (D.gates f).rhs.ref.isInputEq p = true := by
        unfold NormGate.readsInput at hrd
        rw [hl_f, Bool.false_or] at hrd
        exact hrd
      have hb_eq : b = xor (D.gates f).isOr (D.gates f).rhs.neg := by
        simp only [b, fixingValForInput, hl_f, Bool.false_eq_true, ↓reduceIte]
      cases hr_ref : (D.gates f).rhs.ref with
      | gate _ => rw [hr_ref] at hr; cases hr
      | input i =>
        rw [hr_ref] at hr
        simp only [NormRef.isInputEq, decide_eq_true_eq] at hr
        subst hr
        have hxor : xor b (D.gates f).rhs.neg = (D.gates f).isOr := by
          rw [hb_eq]; cases (D.gates f).isOr <;> cases (D.gates f).rhs.neg <;> rfl
        rw [NormLit.ext_ref (D.gates f).rhs hr_ref, mapRestrictLit_input_eq, hxor]
        exact smartBin_absorb_right _ _ _
  intro k
  induction k with
  | zero => intro _ hfk; omega
  | succ k ih =>
    intro hk hfk
    rw [restrictPrefix_succ]
    dsimp only [restrictStep]
    by_cases hlt : f.val < k
    · simp only [hlt, ↓reduceDIte, ih (Nat.le_of_succ_le hk) hlt]; rfl
    · have hfk_eq : f = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
      subst hfk_eq
      simp only [lt_irrefl, ↓reduceDIte]
      exact hval_at_f

private theorem filter_length_add_three_le {α : Type*} (l : List α)
    (pred : α → Bool) (a b c : α)
    (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (pa : pred a = false) (pb : pred b = false) (pc : pred c = false) :
    (l.filter pred).length + 3 ≤ l.length := by
  have hpart : ∀ xs : List α,
      (xs.filter pred).length + (xs.filter (fun x ↦ !pred x)).length = xs.length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x tl ih =>
      rw [List.filter_cons, List.filter_cons]
      cases pred x <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte,
        Bool.false_eq_true, List.length_cons] <;> omega
  let bad := l.filter (fun x ↦ !pred x)
  have hma : a ∈ bad := List.mem_filter.mpr ⟨ha, by rw [pa]; rfl⟩
  have hmb : b ∈ bad := List.mem_filter.mpr ⟨hb, by rw [pb]; rfl⟩
  have hmc : c ∈ bad := List.mem_filter.mpr ⟨hc, by rw [pc]; rfl⟩
  have h3 : 3 ≤ bad.length := by
    rcases bad with _ | ⟨x, _ | ⟨y, _ | ⟨z, rest⟩⟩⟩
    · cases hma
    · cases hma with
      | head =>
        cases hmb with
        | head => exact False.elim (hab rfl)
        | tail _ h2 => cases h2
      | tail _ h1 => cases h1
    · have mem2 : ∀ {u : α}, u ∈ [x, y] → u = x ∨ u = y := by
        intro u hu
        cases hu with
        | head => exact Or.inl rfl
        | tail _ h2 =>
          cases h2 with
          | head => exact Or.inr rfl
          | tail _ h3 => cases h3
      rcases mem2 hma with rfl | rfl <;> rcases mem2 hmb with rfl | rfl <;>
        rcases mem2 hmc with rfl | rfl <;>
        first | exact False.elim (hab rfl) | exact False.elim (hac rfl) | exact False.elim (hbc rfl)
    · exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _)))
  have hp := hpart l
  change (l.filter pred).length + bad.length = l.length at hp
  omega

/-- **Schnorr–CDJ 3-Gate Elimination Lemma**:
In a trim `NormDAG (m + 1)` with `0 < D.numGates`, if gate `0` reads `.input p` and a later gate
`f > 0` also reads `.input p`, then restricting `x_p := fixingValForInput (D.gates f) p`
either collapses the entire circuit to `0` gates (when `D.output` reads `f`) or eliminates
all three distinct gates `0 < f < f'` (`(restrictNormDAG D p b).numGates + 3 ≤ D.numGates`). -/
theorem restrictNormDAG_three_gate_elimination {m : ℕ} {D : NormDAG (m + 1)}
    (htrim : D.IsTrim) (hpos : 0 < D.numGates) (p : Fin (m + 1))
    (hrd0 : (D.gates ⟨0, hpos⟩).readsInput p = true)
    (f : Fin D.numGates) (hf_pos : 0 < f.val)
    (hrdf : (D.gates f).readsInput p = true) :
    let b := fixingValForInput (D.gates f) p
    (restrictNormDAG D p b).numGates = 0 ∨
    (restrictNormDAG D p b).numGates + 3 ≤ D.numGates := by
  intro b
  have habs := restrictPrefix_absorbs_fixed_gate D p f hrdf
  have htr_f := (NormDAG.isTrim_iff D).mp htrim f
  unfold NormDAG.gateHasReader at htr_f
  by_cases hout_f : D.output.readsGate f.val = true
  · left
    cases hout : D.output with
    | constVal _ => rw [hout] at hout_f; cases hout_f
    | lit l =>
      rcases l with ⟨r, neg⟩
      cases r with
      | input _ => rw [hout] at hout_f; cases hout_f
      | gate j =>
        rw [hout] at hout_f
        simp only [NormVal.readsGate, NormRef.isGateEq, decide_eq_true_eq] at hout_f
        have hjf : j = f := Fin.ext hout_f
        subst hjf
        have hraw_const : (restrictRawDAG D p b).output =
            .constVal (xor (D.gates j).isOr neg) := by
          unfold restrictRawDAG
          rw [DAGPrefix.toNormDAG_output, hout]
          dsimp only [mapRestrictVal, mapRestrictLit, mapRestrictRef]
          rw [habs D.numGates le_rfl j.isLt]
          cases neg <;> cases (D.gates j).isOr <;> rfl
        exact gcNormDAG_const_output_zero_gates (restrictRawDAG D p b) hraw_const
  · right
    have hout_f_false : D.output.readsGate f.val = false := by
      cases h : D.output.readsGate f.val <;> simp_all
    rw [hout_f_false, Bool.false_or, List.any_eq_true] at htr_f
    rcases htr_f with ⟨f', _, hff'_and⟩
    rw [Bool.and_eq_true, decide_eq_true_eq] at hff'_and
    rcases hff'_and with ⟨hff', hrdf'⟩
    have hem0 : gateEmittedAt D p b ⟨0, hpos⟩ = false :=
      gateEmittedAt_false_of_readsInput D p b ⟨0, hpos⟩ hrd0
    have hemf : gateEmittedAt D p b f = false :=
      gateEmittedAt_false_of_readsInput D p b f hrdf
    have hemf' : gateEmittedAt D p b f' = false := by
      unfold gateEmittedAt
      dsimp only
      set st' := restrictPrefix D p b f'.val (Nat.le_of_succ_le f'.isLt)
      have hf_const : st'.gateMap ⟨f.val, hff'⟩ = .constVal (D.gates f).isOr :=
        habs f'.val (Nat.le_of_succ_le f'.isLt) hff'
      unfold NormGate.readsGate at hrdf'
      rw [Bool.or_eq_true] at hrdf'
      rcases hrdf' with hl | hr
      · cases hl_ref : (D.gates f').lhs.ref with
        | input _ => rw [hl_ref] at hl; cases hl
        | gate j =>
          rw [hl_ref] at hl
          simp only [NormRef.isGateEq, decide_eq_true_eq] at hl
          have hj_eq : j = ⟨f.val, hff'⟩ := Fin.ext hl
          rw [NormLit.ext_ref (D.gates f').lhs (hl_ref.trans (congrArg NormRef.gate hj_eq))]
          dsimp only [mapRestrictLit, mapRestrictRef]
          rw [hf_const]
          cases (D.gates f').lhs.neg
          · exact smartBin_const_left_not_emitted _ _ _ _
          · exact smartBin_const_left_not_emitted _ _ _ _
      · cases hr_ref : (D.gates f').rhs.ref with
        | input _ => rw [hr_ref] at hr; cases hr
        | gate j =>
          rw [hr_ref] at hr
          simp only [NormRef.isGateEq, decide_eq_true_eq] at hr
          have hj_eq : j = ⟨f.val, hff'⟩ := Fin.ext hr
          rw [NormLit.ext_ref (D.gates f').rhs (hr_ref.trans (congrArg NormRef.gate hj_eq))]
          dsimp only [mapRestrictLit, mapRestrictRef]
          rw [hf_const]
          cases (D.gates f').rhs.neg
          · exact smartBin_const_right_not_emitted _ _ _ _
          · exact smartBin_const_right_not_emitted _ _ _ _
    have hraw_3 : (restrictRawDAG D p b).numGates + 3 ≤ D.numGates := by
      rw [(restrictRawDAG_spec D p b).1]
      exact le_trans
        (filter_length_add_three_le (List.finRange D.numGates) (gateEmittedAt D p b)
          ⟨0, hpos⟩ f f'
          (List.mem_finRange _) (List.mem_finRange _) (List.mem_finRange _)
          (fun h ↦ by have hv := congrArg Fin.val h; dsimp only at hv; omega)
          (fun h ↦ by have hv := congrArg Fin.val h; dsimp only at hv; omega)
          (fun h ↦ by have hv := congrArg Fin.val h; omega)
          hem0 hemf hemf')
        (by simp)
    have hgc_le := (gcNormDAG_spec (restrictRawDAG D p b)).1
    unfold restrictNormDAG
    omega

end Papers.arxiv_2602_17942
