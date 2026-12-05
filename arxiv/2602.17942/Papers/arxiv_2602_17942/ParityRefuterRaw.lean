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

public import Papers.arxiv_2602_17942.ParityRefuter
public import CslibFrontier.Computability.Circuit.Encoding.Basic
import Mathlib.Tactic.SplitIfs

/-!
# Raw List-Based Representation and Simulation of the Constructive Parity Refuter

This module implements a plain tuple/list representation (`RawVal`, `RawGate`, `RawDAG`,
`RawState`) of the constructive gate-elimination parity refuter `refuteParity` (Algorithm 2 of
`05-XOR-lower-bounds.tex`) operating on raw circuit codes
`ℕ × (List (Boolean.Op × List ℕ) × List ℕ)`:
1. `NormVal.toRaw`, `NormGate.toRaw`, `NormDAG.toRaw`: canonical erasure to raw tuples.
2. Pure list-based operations `rawCompile`, `rawGcStep`, `rawGc`, `rawRestrict`, `rawEval`,
   `rawRefuteBase2`, `rawRefuteStep`, `rawUnwind`, and `rawRefuteParity`.
3. **Exact simulation theorems**:
   - `rawCompile_eq_toRaw`, `rawGc_eq_toRaw`, `rawRestrict_eq_toRaw`, `rawEval_eq_eval`, and
     **`rawRefuteParity_eq_refuteParity`**: for every De Morgan circuit `C`,
     `rawRefuteParity (n, C.code) = List.ofFn (refuteParity C)`.
4. **Polynomial size and index invariants** (`RawVal.Bounded`, `RawGate.Bounded`, `RawDAG.Bounded`,
   `RawState.Bounded`) used in `ParityRefuterPolyTime` to prove `ComputableInPolyTime`.
-/

public section

namespace Papers.arxiv_2602_17942

open Cslib Cslib.Circuits

/-! ## 1. Raw Data Types and Canonical Erasure `toRaw` -/

/-- Raw encoding of a `NormVal`: `(isConst, isGate, idx, negOrConst)`. -/
abbrev RawVal : Type := Bool × (Bool × (ℕ × Bool))

/-- Raw encoding of a `NormGate`: `(isOr, lhs, rhs)`. -/
abbrev RawGate : Type := Bool × (RawVal × RawVal)

/-- Raw encoding of a `NormDAG`: `(numInputs, gates, output)`. -/
abbrev RawDAG : Type := ℕ × (List RawGate × RawVal)

/-- Raw loop state for iterative execution of Algorithm 2:
`(done, ans, sign, dag, stack)`. -/
abbrev RawState : Type := Bool × (List Bool × (Bool × (RawDAG × List (ℕ × Bool))))

/-- Default raw value `(const false)`. -/
@[expose] def defaultRawVal : RawVal := (true, false, 0, false)

/-- Default raw gate. -/
@[expose] def defaultRawGate : RawGate := (false, defaultRawVal, defaultRawVal)

/-- Erase a `NormVal` to a `RawVal`. -/
@[expose] def NormVal.toRaw {n bound : ℕ} : NormVal n bound → RawVal
  | .constVal c => (true, false, 0, c)
  | .lit ⟨.input i, neg⟩ => (false, false, i.val, neg)
  | .lit ⟨.gate j, neg⟩ => (false, true, j.val, neg)

/-- Erase a `NormLit` to a `RawVal`. -/
@[expose] def NormLit.toRaw {n bound : ℕ} (l : NormLit n bound) : RawVal :=
  (NormVal.lit l).toRaw

/-- Erase a `NormGate` to a `RawGate`. -/
@[expose] def NormGate.toRaw {n bound : ℕ} (g : NormGate n bound) : RawGate :=
  (g.isOr, g.lhs.toRaw, g.rhs.toRaw)

/-- Erase a `DAGPrefix` to a `List RawGate`. -/
@[expose] def DAGPrefix.toRaw {n : ℕ} (P : DAGPrefix n) : List RawGate :=
  (List.finRange P.numGates).map fun g ↦ (P.gates g).toRaw

/-- Erase a `NormDAG` to a `RawDAG`. -/
@[expose] def NormDAG.toRaw {n : ℕ} (D : NormDAG n) : RawDAG :=
  (n, (List.finRange D.numGates).map (fun g ↦ (D.gates g).toRaw), D.output.toRaw)

private theorem getD_eq_getElem_of_lt {α : Type*} (l : List α) (d : α) {i : ℕ}
    (hi : i < l.length) : l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

private theorem getD_eq_default_of_le {α : Type*} (l : List α) (d : α) {i : ℕ}
    (hi : l.length ≤ i) : l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]; rfl

private theorem getD_map_finRange {α : Type*} {n : ℕ} (f : Fin n → α) (d : α) (j : Fin n) :
    ((List.finRange n).map f).getD j.val d = f j := by
  rw [getD_eq_getElem_of_lt _ _ (by simp), List.getElem_map, List.getElem_finRange]
  exact congrArg f (Fin.ext rfl)

private theorem list_any_congr {α : Type*} {l : List α} {p q : α → Bool}
    (h : ∀ a ∈ l, p a = q a) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp [h x List.mem_cons_self, ih fun a ha ↦ h a (List.mem_cons_of_mem x ha)]

private theorem nat_beq_eq_decide (a b : ℕ) : (a == b) = decide (a = b) :=
  Bool.eq_iff_iff.mpr (by simp)

/-- `NormVal.castLE` does not change `toRaw`. -/
theorem NormVal.toRaw_castLE {n a b : ℕ} (h : a ≤ b) (v : NormVal n a) :
    (v.castLE h).toRaw = v.toRaw := by
  cases v with
  | constVal _ => rfl
  | lit l => rcases l with ⟨r, _⟩; cases r <;> rfl

/-- Appending a gate to `DAGPrefix` appends its `toRaw` to `P.toRaw`. -/
theorem DAGPrefix.toRaw_appendGate {n : ℕ} (P : DAGPrefix n) (ng : NormGate n P.numGates) :
    (P.appendGate ng).toRaw = P.toRaw ++ [ng.toRaw] := by
  refine List.ext_getElem (by simp [DAGPrefix.toRaw]) fun i h1 h2 ↦ ?_
  have hi : i < P.numGates + 1 := by simpa [DAGPrefix.toRaw] using h1
  dsimp only [DAGPrefix.toRaw] at h1 h2 ⊢
  rw [List.getElem_map, List.getElem_finRange]
  have hcast : ∀ (g : Fin (P.appendGate ng).numGates), g.val = i →
      ((P.appendGate ng).gates g).toRaw =
        (List.map (fun g ↦ (P.gates g).toRaw) (List.finRange P.numGates) ++ [ng.toRaw])[i] := by
    rintro ⟨gv, glt⟩ hg
    dsimp only at hg
    subst hg
    by_cases hlt : gv < P.numGates
    · rw [List.getElem_append_left (by simp [hlt]), List.getElem_map, List.getElem_finRange]
      have hg' : (P.appendGate ng).gates ⟨gv, glt⟩ = P.gates ⟨gv, hlt⟩ :=
        P.appendGate_gates_lt ng hlt
      rw [hg']
      exact congrArg (fun x ↦ (P.gates x).toRaw) (Fin.ext rfl)
    · have heq : gv = P.numGates := by
        rw [DAGPrefix.appendGate_numGates] at glt; omega
      subst heq
      rw [List.getElem_append_right (by simp)]
      simp only [List.length_map, List.length_finRange, Nat.sub_self, List.getElem_singleton]
      have hg' : (P.appendGate ng).gates ⟨P.numGates, glt⟩ = ng :=
        P.appendGate_gates_last ng
      rw [hg']
  exact hcast _ rfl

/-! ## 2. Raw Operations Mirroring `NormDAG`, `NormDAGRestrict`, and `ParityRefuter` -/

/-- Negate a `RawVal`. -/
@[expose] def rawNegVal (v : RawVal) : RawVal :=
  (v.1, v.2.1, v.2.2.1, !v.2.2.2)

/-- `rawNegVal` matches `NormVal.negate`. -/
theorem rawNegVal_toRaw {n bound : ℕ} (v : NormVal n bound) :
    rawNegVal v.toRaw = v.negate.toRaw := by
  cases v with
  | constVal _ => rfl
  | lit l => rcases l with ⟨r, _⟩; cases r <;> rfl

/-- Raw `R_B` smart binary-gate builder mirroring `smartBin`. -/
@[expose] def rawSmartBin (gates : List RawGate) (isOr : Bool) (u v : RawVal) :
    List RawGate × RawVal :=
  if u.1 then
    if u.2.2.2 == isOr then (gates, (true, false, 0, isOr))
    else (gates, v)
  else if v.1 then
    if v.2.2.2 == isOr then (gates, (true, false, 0, isOr))
    else (gates, u)
  else if (u.2.1 == v.2.1) && (u.2.2.1 == v.2.2.1) then
    if u.2.2.2 == v.2.2.2 then (gates, u)
    else (gates, (true, false, 0, isOr))
  else
    (gates ++ [(isOr, u, v)], (false, true, gates.length, false))

/-- `rawSmartBin` matches `smartBin` identically under `toRaw`. -/
theorem rawSmartBin_toRaw {n : ℕ} (P : DAGPrefix n) (isOr : Bool)
    (u v : NormVal n P.numGates) :
    rawSmartBin P.toRaw isOr u.toRaw v.toRaw =
      ((smartBin P isOr u v).pref.toRaw, (smartBin P isOr u v).val.toRaw) := by
  cases u with
  | constVal bu =>
    rw [smartBin_const_left]
    cases bu <;> cases isOr <;> simp [rawSmartBin, NormVal.toRaw]
  | lit lu =>
    cases v with
    | constVal bv =>
      rw [smartBin_lit_const]
      rcases lu with ⟨ru, negu⟩
      cases ru <;> cases bv <;> cases isOr <;> simp [rawSmartBin, NormVal.toRaw]
    | lit lv =>
      rcases lu with ⟨ru, negu⟩
      rcases lv with ⟨rv, negv⟩
      by_cases h : ru = rv
      · subst h
        rw [smartBin_same_ref]
        cases ru <;> cases negu <;> cases negv <;> simp [rawSmartBin, NormVal.toRaw]
      · have hcond : ((NormVal.lit ⟨ru, negu⟩).toRaw.2.1 == (NormVal.lit ⟨rv, negv⟩).toRaw.2.1 &&
            ((NormVal.lit ⟨ru, negu⟩).toRaw.2.2.1 == (NormVal.lit ⟨rv, negv⟩).toRaw.2.2.1)) =
            false := by
          cases ru with
          | input iu =>
            cases rv with
            | input iv =>
              have hne : iu.val ≠ iv.val := fun hv ↦ h (congrArg NormRef.input (Fin.ext hv))
              simp [NormVal.toRaw, hne]
            | gate _ => simp [NormVal.toRaw]
          | gate ju =>
            cases rv with
            | input _ => simp [NormVal.toRaw]
            | gate jv =>
              have hne : ju.val ≠ jv.val := fun hv ↦ h (congrArg NormRef.gate (Fin.ext hv))
              simp [NormVal.toRaw, hne]
        have hlen : P.toRaw.length = P.numGates := by simp [DAGPrefix.toRaw]
        rw [smartBin_diff_ref P isOr ⟨ru, negu⟩ ⟨rv, negv⟩ h, DAGPrefix.toRaw_appendGate]
        unfold rawSmartBin
        have hu1 : (NormVal.lit ⟨ru, negu⟩).toRaw.1 = false := by cases ru <;> rfl
        have hv1 : (NormVal.lit ⟨rv, negv⟩).toRaw.1 = false := by cases rv <;> rfl
        simp only [hu1, hv1, Bool.false_eq_true, ↓reduceIte, hcond, hlen]
        rfl

/-- Look up a wire number `w` (input `< n`, gate `≥ n`) in `wireMap`. -/
@[expose] def rawMapWire (n : ℕ) (wireMap : List RawVal) (w : ℕ) : RawVal :=
  if w < n then (false, false, w, false)
  else wireMap.getD (w - n) defaultRawVal

/-- One step of bottom-up compilation of a raw De Morgan gate line. -/
@[expose] def rawCompileStep (n : ℕ) (acc : List RawGate × List RawVal)
    (line : Boolean.Op × List ℕ) : List RawGate × List RawVal :=
  match line.1 with
  | .const b => (acc.1, acc.2 ++ [(true, false, 0, b)])
  | .not =>
    let v := rawNegVal (rawMapWire n acc.2 (line.2.getD 0 0))
    (acc.1, acc.2 ++ [v])
  | .and =>
    let u := rawMapWire n acc.2 (line.2.getD 0 0)
    let v := rawMapWire n acc.2 (line.2.getD 1 0)
    let sb := rawSmartBin acc.1 false u v
    (sb.1, acc.2 ++ [sb.2])
  | .or =>
    let u := rawMapWire n acc.2 (line.2.getD 0 0)
    let v := rawMapWire n acc.2 (line.2.getD 1 0)
    let sb := rawSmartBin acc.1 true u v
    (sb.1, acc.2 ++ [sb.2])

/-- Compile a raw De Morgan circuit code `(n, (gates, outs))` into a `RawDAG`. -/
@[expose] def rawCompile (n : ℕ) (gates : List (Boolean.Op × List ℕ)) (outs : List ℕ) : RawDAG :=
  let acc := gates.foldl (rawCompileStep n) ([], [])
  (n, acc.1, rawMapWire n acc.2 (outs.getD 0 0))

/-- `rawCompile` matches `compileCircuitToNormDAG` identically under `toRaw`. -/
theorem rawCompile_eq_toRaw {n : ℕ} (C : Circuit Boolean.signature n 1) :
    rawCompile n C.code.1 C.code.2 = (compileCircuitToNormDAG C).toRaw := by
  have hprog : ∀ {g : ℕ} (p : Program Boolean.signature n g),
      p.code.foldl (rawCompileStep n) ([], []) =
        ((compileProgram p).pref.toRaw,
          (List.finRange g).map fun j ↦ ((compileProgram p).wireMap j).toRaw) := by
    intro g p
    induction p with
    | empty => rfl
    | @gate k p line ih =>
      rw [Program.code_gate, List.foldl_append, ih, compileProgram_gate]
      dsimp only [List.foldl]
      set st := compileProgram p
      have hmap : ∀ w : Wire n k,
          rawMapWire n ((List.finRange k).map fun j ↦ (st.wireMap j).toRaw) w.toNat =
            (mapCslibWire st w).toRaw := by
        intro w
        cases w with
        | input i =>
          simp only [Wire.toNat_input, rawMapWire, i.isLt, ↓reduceIte, mapCslibWire_input,
            NormVal.toRaw]
        | gate j =>
          simp only [Wire.toNat_gate, rawMapWire, show ¬(n + j.val < n) by omega, ↓reduceIte,
            Nat.add_sub_cancel_left, mapCslibWire_gate]
          exact getD_map_finRange (fun j ↦ (st.wireMap j).toRaw) defaultRawVal j
      rcases line with ⟨op, w⟩
      cases op with
      | const b =>
        dsimp only [rawCompileStep, Line.code]
        rw [compileLine_const]
        congr 1
        rw [List.finRange_succ_last, List.map_append, List.map_cons, List.map_nil, List.map_map]
        congr 1
        · exact List.map_congr_left fun j _ ↦ by simp [Fin.lastCases_castSucc]
        · simp [Fin.lastCases_last, NormVal.toRaw]
      | not =>
        dsimp only [rawCompileStep, Line.code]
        rw [compileLine_not]
        have h0 : (List.ofFn fun a : Fin 1 ↦ (w a).toNat).getD 0 0 = (w 0).toNat := by
          simp [List.getD_eq_getElem?_getD]
        rw [h0, hmap (w 0), rawNegVal_toRaw]
        congr 1
        rw [List.finRange_succ_last, List.map_append, List.map_cons, List.map_nil, List.map_map]
        congr 1
        · exact List.map_congr_left fun j _ ↦ by simp [Fin.lastCases_castSucc]
        · simp [Fin.lastCases_last]
      | and =>
        dsimp only [rawCompileStep, Line.code]
        rcases compileLine_and st w with ⟨hpref, hcast, hlast⟩
        have h0 : (List.ofFn fun a : Fin 2 ↦ (w a).toNat).getD 0 0 = (w 0).toNat := by
          simp [List.getD_eq_getElem?_getD]
        have h1 : (List.ofFn fun a : Fin 2 ↦ (w a).toNat).getD 1 0 = (w 1).toNat := by
          simp [List.getD_eq_getElem?_getD]
        rw [h0, h1, hmap (w 0), hmap (w 1), rawSmartBin_toRaw]
        apply Prod.ext
        · exact congrArg DAGPrefix.toRaw hpref.symm
        · dsimp only
          rw [List.finRange_succ_last, List.map_append, List.map_cons, List.map_nil, List.map_map]
          congr 1
          · refine List.map_congr_left fun j _ ↦ ?_
            rcases hcast j with ⟨hle, hjeq⟩
            dsimp only [Function.comp_apply]
            rw [hjeq, NormVal.toRaw_castLE]
          · simp only [List.cons.injEq, and_true]
            rw [hlast]
            rfl
      | or =>
        dsimp only [rawCompileStep, Line.code]
        rcases compileLine_or st w with ⟨hpref, hcast, hlast⟩
        have h0 : (List.ofFn fun a : Fin 2 ↦ (w a).toNat).getD 0 0 = (w 0).toNat := by
          simp [List.getD_eq_getElem?_getD]
        have h1 : (List.ofFn fun a : Fin 2 ↦ (w a).toNat).getD 1 0 = (w 1).toNat := by
          simp [List.getD_eq_getElem?_getD]
        rw [h0, h1, hmap (w 0), hmap (w 1), rawSmartBin_toRaw]
        apply Prod.ext
        · exact congrArg DAGPrefix.toRaw hpref.symm
        · dsimp only
          rw [List.finRange_succ_last, List.map_append, List.map_cons, List.map_nil, List.map_map]
          congr 1
          · refine List.map_congr_left fun j _ ↦ ?_
            rcases hcast j with ⟨hle, hjeq⟩
            dsimp only [Function.comp_apply]
            rw [hjeq, NormVal.toRaw_castLE]
          · simp only [List.cons.injEq, and_true]
            rw [hlast]
            rfl
  unfold rawCompile
  rw [compileCircuitToNormDAG_eq]
  change (n, (C.program.code.foldl (rawCompileStep n) ([], [])).1,
    rawMapWire n (C.program.code.foldl (rawCompileStep n) ([], [])).2
      ((List.ofFn fun j : Fin 1 ↦ (C.outputs j).toNat).getD 0 0)) = _
  rw [hprog C.program]
  have hout0 : (List.ofFn fun j : Fin 1 ↦ (C.outputs j).toNat).getD 0 0 = (C.outputs 0).toNat := by
    simp [List.getD_eq_getElem?_getD]
  rw [hout0]
  dsimp only [NormDAG.toRaw, DAGPrefix.toRaw]
  simp only [DAGPrefix.toNormDAG_numGates, DAGPrefix.toNormDAG_gates, DAGPrefix.toNormDAG_output]
  congr 1; congr 1
  cases h : C.outputs 0 with
  | input i =>
    simp only [Wire.toNat_input, rawMapWire, i.isLt, ↓reduceIte, mapCslibWire_input, NormVal.toRaw]
  | gate j =>
    simp only [Wire.toNat_gate, rawMapWire, show ¬(n + j.val < n) by omega, ↓reduceIte,
      Nat.add_sub_cancel_left, mapCslibWire_gate]
    exact getD_map_finRange (fun j ↦ ((compileProgram C.program).wireMap j).toRaw) defaultRawVal j

/-- Check whether a `RawVal` reads gate index `d`. -/
@[expose] def rawValReadsGate (v : RawVal) (d : ℕ) : Bool :=
  !v.1 && v.2.1 && (v.2.2.1 == d)

/-- Check whether a `RawGate` reads gate index `d`. -/
@[expose] def rawGateReadsGate (g : RawGate) (d : ℕ) : Bool :=
  rawValReadsGate g.2.1 d || rawValReadsGate g.2.2 d

/-- Check whether gate `d` has any reader in a `RawDAG`. -/
@[expose] def rawGateHasReader (D : RawDAG) (d : ℕ) : Bool :=
  rawValReadsGate D.2.2 d || D.2.1.any fun g ↦ rawGateReadsGate g d

/-- Shift gate indices `> d` down by `1` in a `RawVal`. -/
@[expose] def rawShiftVal (d : ℕ) (v : RawVal) : RawVal :=
  if !v.1 && v.2.1 then
    (false, true, if v.2.2.1 < d then v.2.2.1 else v.2.2.1 - 1, v.2.2.2)
  else v

/-- Shift gate indices `> d` down by `1` in a `RawGate`. -/
@[expose] def rawShiftGate (d : ℕ) (g : RawGate) : RawGate :=
  (g.1, rawShiftVal d g.2.1, rawShiftVal d g.2.2)

/-- One garbage-collection step on a `RawDAG`: remove the first dead gate if one exists. -/
@[expose] def rawGcStep (D : RawDAG) : RawDAG :=
  match (List.range D.2.1.length).find? (fun d ↦ !rawGateHasReader D d) with
  | none => D
  | some d =>
    let gates' := (List.range (D.2.1.length - 1)).map fun k ↦
      rawShiftGate d (D.2.1.getD (if k < d then k else k + 1) defaultRawGate)
    (D.1, gates', rawShiftVal d D.2.2)

/-- Full live-gate garbage collection on a `RawDAG`. -/
@[expose] def rawGc (D : RawDAG) : RawDAG :=
  rawGcStep^[D.2.1.length] D

private theorem rawValReadsGate_toRaw {n bound : ℕ} (v : NormVal n bound) (d : ℕ) :
    rawValReadsGate v.toRaw d = v.readsGate d := by
  cases v with
  | constVal _ => rfl
  | lit l =>
    rcases l with ⟨r, _⟩
    cases r with
    | input _ => rfl
    | gate j =>
      simp only [rawValReadsGate, NormVal.toRaw, NormVal.readsGate_lit, NormRef.isGateEq_gate,
        Bool.not_false, Bool.and_self, Bool.true_and, nat_beq_eq_decide]

private theorem rawGateHasReader_toRaw {n : ℕ} (D : NormDAG n) (d : Fin D.numGates) :
    rawGateHasReader D.toRaw d.val = D.gateHasReader d := by
  unfold rawGateHasReader
  rw [NormDAG.gateHasReader_eq_or]
  dsimp only [NormDAG.toRaw]
  rw [rawValReadsGate_toRaw]
  congr 1
  rw [List.any_map]
  refine list_any_congr fun g _ ↦ ?_
  have hrg : rawGateReadsGate (D.gates g).toRaw d.val = (D.gates g).readsGate d.val := by
    unfold rawGateReadsGate
    rw [NormGate.readsGate_eq_or]
    exact congrArg₂ (· || ·) (rawValReadsGate_toRaw (.lit (D.gates g).lhs) d.val)
      (rawValReadsGate_toRaw (.lit (D.gates g).rhs) d.val)
  dsimp only [Function.comp_apply]
  rw [hrg]
  by_cases hdg : d.val < g.val
  · simp [hdg]
  · simp only [hdg, decide_false, Bool.false_and]
    exact (D.gates g).readsGate_eq_false_of_le (by omega)

private theorem find_range_eq_find_finRange {N : ℕ} (p : ℕ → Bool) :
    (List.range N).find? p = ((List.finRange N).find? (fun i ↦ p i.val)).map Fin.val := by
  have hmap : List.range N = (List.finRange N).map Fin.val := by
    refine List.ext_getElem (by simp) fun i h₁ h₂ ↦ by simp
  rw [hmap, List.find?_map]
  rfl

private theorem rawShiftVal_of_shifted {n b b' : ℕ} {d : ℕ}
    {v : NormVal n b} {v' : NormVal n b'} (h : v.ShiftedBy d v') :
    rawShiftVal d v.toRaw = v'.toRaw := by
  cases v with
  | constVal c =>
    cases v' with
    | constVal c' => rw [NormVal.shiftedBy_constVal_iff] at h; subst h; rfl
    | lit _ => cases h
  | lit l =>
    cases v' with
    | constVal _ => cases h
    | lit l' =>
      rcases l with ⟨r, neg⟩; rcases l' with ⟨r', neg'⟩
      rcases h with ⟨hr, hneg⟩; subst hneg
      cases r with
      | input i =>
        cases r' with
        | input i' => rw [NormRef.shiftedBy_input_iff] at hr; subst hr; rfl
        | gate _ => cases hr
      | gate j =>
        cases r' with
        | input _ => cases hr
        | gate j' =>
          rw [NormRef.shiftedBy_gate_iff] at hr
          simp only [rawShiftVal, NormVal.toRaw, Bool.not_false, Bool.and_self, ↓reduceIte, hr]
          rfl

/-- `rawGcStep` matches `(gcStepNext D).getD D` identically under `toRaw`. -/
theorem rawGcStep_toRaw {n : ℕ} (D : NormDAG n) :
    rawGcStep D.toRaw = ((gcStepNext D).getD D).toRaw := by
  unfold rawGcStep
  have hlen : D.toRaw.2.1.length = D.numGates := by simp [NormDAG.toRaw]
  rw [hlen, find_range_eq_find_finRange]
  have hfn : (fun i : Fin D.numGates ↦ !rawGateHasReader D.toRaw i.val) =
      (fun i : Fin D.numGates ↦ !D.gateHasReader i) := by
    funext i; rw [rawGateHasReader_toRaw]
  rw [hfn]
  cases hf : (List.finRange D.numGates).find? (fun i ↦ !D.gateHasReader i) with
  | none =>
    rw [gcStepNext_eq_none D hf]; rfl
  | some d =>
    rcases gcStepNext_eq_some D d hf with ⟨D', hstep, hnum, hgates, hout⟩
    rw [hstep]
    dsimp only [Option.map, Option.getD]
    refine Prod.ext rfl (Prod.ext ?_ (rawShiftVal_of_shifted hout))
    refine List.ext_getElem (by simp [NormDAG.toRaw, hnum]) fun k hk1 hk2 ↦ ?_
    have hk : k < D.numGates - 1 := by simpa using hk1
    dsimp only [NormDAG.toRaw] at hk1 hk2 ⊢
    rw [List.getElem_map, List.getElem_range, List.getElem_map, List.getElem_finRange]
    have horig_lt : (if k < d.val then k else k + 1) < D.numGates := by
      have := d.isLt; split_ifs <;> omega
    have hget : ((List.finRange D.numGates).map fun g ↦ (D.gates g).toRaw).getD
        (if k < d.val then k else k + 1) defaultRawGate =
        (D.gates ⟨if k < d.val then k else k + 1, horig_lt⟩).toRaw :=
      getD_map_finRange (fun g ↦ (D.gates g).toRaw) defaultRawGate ⟨_, horig_lt⟩
    rw [hget]
    rcases hgates ⟨k, hk⟩ with ⟨hisOr, hlneg, hrneg, hlref, hrref⟩
    have hgoal : ∀ (g : Fin D'.numGates), g.val = k →
        rawShiftGate d.val (D.gates ⟨if k < d.val then k else k + 1, horig_lt⟩).toRaw =
          (D'.gates g).toRaw := by
      intro g hg
      rw [show g = ⟨k, hnum.symm ▸ hk⟩ from Fin.ext hg]
      unfold rawShiftGate NormGate.toRaw NormLit.toRaw
      refine Prod.ext hisOr.symm (Prod.ext ?_ ?_)
      · exact rawShiftVal_of_shifted (v := .lit _) (v' := .lit _) ⟨hlref, hlneg.symm⟩
      · exact rawShiftVal_of_shifted (v := .lit _) (v' := .lit _) ⟨hrref, hrneg.symm⟩
    exact hgoal _ rfl

/-- `rawGc` matches `gcNormDAG` identically under `toRaw`. -/
theorem rawGc_eq_toRaw {n : ℕ} (D : NormDAG n) :
    rawGc D.toRaw = (gcNormDAG D).toRaw := by
  rw [gcNormDAG_eq_iterate]
  unfold rawGc
  have hlen : D.toRaw.2.1.length = D.numGates := by simp [NormDAG.toRaw]
  rw [hlen]
  have hiter : ∀ (k : ℕ) (A : NormDAG n),
      rawGcStep^[k] A.toRaw = ((fun D' ↦ (gcStepNext D').getD D')^[k] A).toRaw := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro A
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, rawGcStep_toRaw, ih]
  exact hiter D.numGates D

/-- Map a `RawVal` through restriction `x_p := b` and `gateMap`. -/
@[expose] def rawRestrictVal (p : ℕ) (b : Bool) (gateMap : List RawVal) (v : RawVal) : RawVal :=
  if v.1 then v
  else if v.2.1 then
    let w := gateMap.getD v.2.2.1 defaultRawVal
    if v.2.2.2 then rawNegVal w else w
  else
    let w : RawVal :=
      if v.2.2.1 == p then (true, false, 0, b)
      else (false, false, if v.2.2.1 < p then v.2.2.1 else v.2.2.1 - 1, false)
    if v.2.2.2 then rawNegVal w else w

/-- Process one gate under raw restriction `x_p := b`. -/
@[expose] def rawRestrictStep (p : ℕ) (b : Bool) (acc : List RawGate × List RawVal)
    (g : RawGate) : List RawGate × List RawVal :=
  let u := rawRestrictVal p b acc.2 g.2.1
  let v := rawRestrictVal p b acc.2 g.2.2
  let sb := rawSmartBin acc.1 g.1 u v
  (sb.1, acc.2 ++ [sb.2])

/-- Raw restriction prior to dead-gate garbage collection. -/
@[expose] def rawRestrictRaw (D : RawDAG) (p : ℕ) (b : Bool) : RawDAG :=
  let acc := D.2.1.foldl (rawRestrictStep p b) ([], [])
  (D.1 - 1, acc.1, rawRestrictVal p b acc.2 D.2.2)

/-- Raw input restriction `x_p := b` followed by `rawGc`. -/
@[expose] def rawRestrict (D : RawDAG) (p : ℕ) (b : Bool) : RawDAG :=
  rawGc (rawRestrictRaw D p b)

/-- `rawRestrict` matches `restrictNormDAG` identically under `toRaw`. -/
theorem rawRestrict_eq_toRaw {m : ℕ} (D : NormDAG (m + 1)) (p : Fin (m + 1)) (b : Bool) :
    rawRestrict D.toRaw p.val b = (restrictNormDAG D p b).toRaw := by
  have hval : ∀ {k : ℕ} (st : RestrictAcc m k) (v : NormVal (m + 1) k),
      rawRestrictVal p.val b ((List.finRange k).map fun j ↦ (st.gateMap j).toRaw) v.toRaw =
        (mapRestrictVal p b st v).toRaw := by
    intro k st v
    cases v with
    | constVal _ => rfl
    | lit l =>
      rcases l with ⟨r, neg⟩
      cases r with
      | input i =>
        dsimp only [rawRestrictVal]
        rw [mapRestrictVal_lit, mapRestrictLit_eq]
        by_cases hip : i = p
        · subst hip
          rw [mapRestrictRef_input_self]
          cases neg <;> simp [rawNegVal, NormVal.toRaw]
        · have hne : i.val ≠ p.val := fun hv ↦ hip (Fin.ext hv)
          have hbeq : (i.val == p.val) = false := by simp [hne]
          rw [mapRestrictRef_input_ne p b st hip]
          dsimp only [NormVal.toRaw]
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
          cases neg
          · rfl
          · simp only [↓reduceIte]
            exact rawNegVal_toRaw (.lit { ref := .input (compressFin p i hip), neg := false })
      | gate j =>
        dsimp only [rawRestrictVal]
        rw [mapRestrictVal_lit, mapRestrictLit_eq, mapRestrictRef_gate]
        change (if neg = true then
            rawNegVal (((List.finRange k).map fun j ↦ (st.gateMap j).toRaw).getD
              j.val defaultRawVal)
          else ((List.finRange k).map fun j ↦ (st.gateMap j).toRaw).getD j.val defaultRawVal) =
          (if neg = true then (st.gateMap j).negate else st.gateMap j).toRaw
        rw [getD_map_finRange (fun j ↦ (st.gateMap j).toRaw) defaultRawVal j]
        cases neg
        · rfl
        · exact rawNegVal_toRaw (st.gateMap j)
  have hpref : ∀ (k : ℕ) (hk : k ≤ D.numGates),
      (((List.finRange k).map fun j : Fin k ↦
          (D.gates ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩).toRaw).foldl
        (rawRestrictStep p.val b) ([], [])) =
      ((restrictPrefix D p b k hk).pref.toRaw,
        (List.finRange k).map fun j ↦ ((restrictPrefix D p b k hk).gateMap j).toRaw) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [List.finRange_succ_last, List.map_append, List.map_cons, List.map_nil, List.foldl_append]
      have hsub : ((List.finRange k).map Fin.castSucc).map
          (fun j : Fin (k + 1) ↦ (D.gates ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩).toRaw) =
          (List.finRange k).map (fun j : Fin k ↦
            (D.gates ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hk)⟩).toRaw) := by
        rw [List.map_map]; rfl
      rw [hsub, ih (Nat.le_of_succ_le hk)]
      dsimp only [List.foldl, rawRestrictStep, NormGate.toRaw, NormLit.toRaw]
      simp only [Fin.val_last]
      set st := restrictPrefix D p b k (Nat.le_of_succ_le hk)
      rw [hval st (.lit (D.gates ⟨k, hk⟩).lhs), hval st (.lit (D.gates ⟨k, hk⟩).rhs),
        mapRestrictVal_lit, mapRestrictVal_lit, rawSmartBin_toRaw]
      change (_, _) = ((restrictStep p b st (D.gates ⟨k, hk⟩)).pref.toRaw, _)
      rw [restrictStep_pref]
      congr 1
      rw [List.map_append, List.map_cons, List.map_nil, List.map_map]
      congr 1
      · refine List.map_congr_left fun j _ ↦ ?_
        change (st.gateMap j).toRaw =
          ((restrictStep p b st (D.gates ⟨k, hk⟩)).gateMap j.castSucc).toRaw
        rcases restrictStep_gateMap_castSucc p b st (D.gates ⟨k, hk⟩) j with ⟨hle, hjeq⟩
        rw [hjeq, NormVal.toRaw_castLE]
      · simp only [List.cons.injEq, and_true]
        change _ = ((restrictStep p b st (D.gates ⟨k, hk⟩)).gateMap (Fin.last k)).toRaw
        rw [restrictStep_gateMap_last]
        rfl
  have hraw : rawRestrictRaw D.toRaw p.val b = (restrictRawDAG D p b).toRaw := by
    unfold rawRestrictRaw
    rw [restrictRawDAG_eq]
    dsimp only [NormDAG.toRaw]
    simp only [DAGPrefix.toNormDAG_numGates, DAGPrefix.toNormDAG_gates, DAGPrefix.toNormDAG_output]
    have hgates : (List.finRange D.numGates).map (fun g ↦ (D.gates g).toRaw) =
        (List.finRange D.numGates).map fun j ↦ (D.gates ⟨j.val, j.isLt⟩).toRaw := rfl
    rw [hgates, hpref D.numGates le_rfl, hval _ D.output]
    rfl
  unfold rawRestrict
  rw [restrictNormDAG_eq, hraw, rawGc_eq_toRaw]

/-- Evaluate a `RawVal` on input bit list `x` and computed gate bit list `vals`. -/
@[expose] def rawEvalVal (x vals : List Bool) (v : RawVal) : Bool :=
  if v.1 then v.2.2.2
  else
    let base :=
      if v.2.1 then vals.getD (min vals.length v.2.2.1) false
      else x.getD (min x.length v.2.2.1) false
    xor base v.2.2.2

/-- Evaluate a `RawDAG` on bit list `x : List Bool`. -/
@[expose] def rawEval (D : RawDAG) (x : List Bool) : Bool :=
  let vals := D.2.1.foldl (fun acc g ↦
    let a := rawEvalVal x acc g.2.1
    let b := rawEvalVal x acc g.2.2
    acc ++ [if g.1 then a || b else a && b]) []
  rawEvalVal x vals D.2.2

private theorem list_getD_min_length (l : List Bool) (i : ℕ) :
    l.getD (min l.length i) false = l.getD i false := by
  by_cases h : i < l.length
  · rw [Nat.min_eq_right (Nat.le_of_lt h)]
  · rw [Nat.min_eq_left (Nat.le_of_not_lt h)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h)]

/-- `rawEval` matches `NormDAG.eval` identically under `toRaw` and `List.ofFn`. -/
theorem rawEval_eq_eval {n : ℕ} (D : NormDAG n) (x : BitString n) :
    rawEval D.toRaw (List.ofFn x) = D.eval x := by
  have hval : ∀ (k : ℕ) (hk : k ≤ D.numGates) (v : NormVal n k),
      rawEvalVal (List.ofFn x) (List.ofFn (D.gateVals x k hk)) v.toRaw =
        v.evalWith x (D.gateVals x k hk) := by
    intro k hk v
    cases v with
    | constVal _ => rfl
    | lit l =>
      rcases l with ⟨r, neg⟩
      cases r with
      | input i =>
        dsimp only [rawEvalVal, NormVal.toRaw]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [list_getD_min_length, getD_eq_getElem_of_lt _ _ (by simp), List.getElem_ofFn]
        rfl
      | gate j =>
        dsimp only [rawEvalVal, NormVal.toRaw]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [list_getD_min_length, getD_eq_getElem_of_lt _ _ (by simp), List.getElem_ofFn]
        rfl
  have hfold : ∀ (k : ℕ) (hk : k ≤ D.numGates),
      (((List.finRange k).map fun g : Fin k ↦
          (D.gates ⟨g.val, Nat.lt_of_lt_of_le g.isLt hk⟩).toRaw).foldl
        (fun acc g ↦
          let a := rawEvalVal (List.ofFn x) acc g.2.1
          let b := rawEvalVal (List.ofFn x) acc g.2.2
          acc ++ [if g.1 then a || b else a && b]) []) =
      List.ofFn (D.gateVals x k hk) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [List.finRange_succ_last, List.map_append, List.map_cons, List.map_nil, List.foldl_append]
      have hsub : ((List.finRange k).map Fin.castSucc).map
          (fun g : Fin (k + 1) ↦ (D.gates ⟨g.val, Nat.lt_of_lt_of_le g.isLt hk⟩).toRaw) =
          (List.finRange k).map (fun g : Fin k ↦
            (D.gates ⟨g.val, Nat.lt_of_lt_of_le g.isLt (Nat.le_of_succ_le hk)⟩).toRaw) := by
        rw [List.map_map]; rfl
      rw [hsub, ih (Nat.le_of_succ_le hk)]
      dsimp only [List.foldl, NormGate.toRaw, NormLit.toRaw]
      simp only [Fin.val_last]
      rw [hval k (Nat.le_of_succ_le hk) (.lit (D.gates ⟨k, hk⟩).lhs),
        hval k (Nat.le_of_succ_le hk) (.lit (D.gates ⟨k, hk⟩).rhs)]
      rw [List.ofFn_succ']
      simp only [List.concat_eq_append]
      congr 1
      · refine congrArg List.ofFn (funext fun j ↦ ?_)
        exact (D.gateVals_succ_castSucc x k hk j).symm
      · simp only [List.cons.injEq, and_true]
        rw [D.gateVals_succ_last x k hk, NormGate.evalWith_eq, evalBinBool_eq_if]
        rfl
  unfold rawEval
  rw [NormDAG.eval_eq_output]
  dsimp only [NormDAG.toRaw]
  have hgates : (List.finRange D.numGates).map (fun g ↦ (D.gates g).toRaw) =
      (List.finRange D.numGates).map fun j ↦ (D.gates ⟨j.val, j.isLt⟩).toRaw := rfl
  rw [hgates, hfold D.numGates le_rfl, hval D.numGates le_rfl D.output]

/-- Parity of a bit list `x : List Bool`. -/
@[expose] def rawParity (x : List Bool) : Bool :=
  x.foldl xor false

/-- `rawParity` matches `Cslib.parity`. -/
theorem rawParity_ofFn {n : ℕ} (x : BitString n) :
    rawParity (List.ofFn x) = parity n x := by
  have h := Cslib.foldl_bne_eq_parity (List.ofFn x)
  have hlen : (List.ofFn x).length = n := List.length_ofFn
  have hbne : (List.ofFn x).foldl bne false = rawParity (List.ofFn x) := rfl
  rw [← hbne, h]
  have heq : ∀ (m : ℕ) (hm : m = n) (f : BitString m),
      (∀ i : Fin m, f i = x ⟨i.val, hm ▸ i.isLt⟩) → parity m f = parity n x := by
    rintro _ rfl f hf; exact congrArg (parity _) (funext hf)
  exact heq (List.ofFn x).length hlen _ fun i ↦ by simp

/-- Insert bit `b` at index `p` into a bit list `xs`. -/
@[expose] def rawInsertBit (p : ℕ) (b : Bool) (xs : List Bool) : List Bool :=
  (List.range (xs.length + 1)).map fun i ↦
    if i == p then b else xs.getD (if i < p then i else i - 1) false

/-- Length of `rawInsertBit p b xs` is `xs.length + 1`. -/
@[simp] theorem rawInsertBit_length (p : ℕ) (b : Bool) (xs : List Bool) :
    (rawInsertBit p b xs).length = xs.length + 1 := by
  simp [rawInsertBit]

/-- `rawInsertBit` matches `insertBit`. -/
theorem rawInsertBit_ofFn {m : ℕ} (p : Fin (m + 1)) (b : Bool) (y : BitString m) :
    rawInsertBit p.val b (List.ofFn y) = List.ofFn (insertBit p b y) := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ ↦ ?_
  have hi : i < m + 1 := by simpa using h₂
  simp only [rawInsertBit, List.length_ofFn, List.getElem_map, List.getElem_range,
    List.getElem_ofFn]
  by_cases hip : (⟨i, hi⟩ : Fin (m + 1)) = p
  · rw [hip, insertBit_same]
    have hv : i = p.val := congrArg Fin.val hip
    simp [hv]
  · rw [insertBit_ne p ⟨i, hi⟩ b y hip]
    have hv : i ≠ p.val := fun h ↦ hip (Fin.ext h)
    have hbeq : (i == p.val) = false := by simp [hv]
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    have hlt : (if i < p.val then i else i - 1) < m := by have := p.isLt; split_ifs <;> omega
    rw [getD_eq_getElem_of_lt _ _ (by simp [hlt]), List.getElem_ofFn]
    exact congrArg y (Fin.ext (compressFin_val p ⟨i, hi⟩ hip).symm)

/-- Flip bit at index `p` in a bit list `xs`. -/
@[expose] def rawFlipBit (xs : List Bool) (p : ℕ) : List Bool :=
  (List.range xs.length).map fun i ↦
    if i == p then !(xs.getD i false) else xs.getD i false

/-- `rawFlipBit` matches `flipBit`. -/
theorem rawFlipBit_ofFn {n : ℕ} (x : BitString n) (p : Fin n) :
    rawFlipBit (List.ofFn x) p.val = List.ofFn (flipBit x p) := by
  refine List.ext_getElem (by simp [rawFlipBit]) fun i h₁ h₂ ↦ ?_
  have hi : i < n := by simpa using h₂
  simp only [rawFlipBit, List.length_ofFn, List.getElem_map, List.getElem_range,
    List.getElem_ofFn]
  rw [getD_eq_getElem_of_lt _ _ (by simp [hi]), List.getElem_ofFn]
  by_cases hip : (⟨i, hi⟩ : Fin n) = p
  · rw [hip, flipBit_self]
    have hv : i = p.val := congrArg Fin.val hip; simp [hv]
  · rw [flipBit_ne x hip]
    have hv : i ≠ p.val := fun h ↦ hip (Fin.ext h); simp [hv]

/-- Check whether a `RawVal` is primary input `p`. -/
@[expose] def rawValIsInput (v : RawVal) (p : ℕ) : Bool :=
  !v.1 && !v.2.1 && (v.2.2.1 == p)

/-- Check whether a `RawGate` reads primary input `p`. -/
@[expose] def rawGateReadsInput (g : RawGate) (p : ℕ) : Bool :=
  rawValIsInput g.2.1 p || rawValIsInput g.2.2 p

/-- Fixing value for input `p` in a `RawGate`, matching `fixingValForInput`. -/
@[expose] def rawFixingVal (g : RawGate) (p : ℕ) : Bool :=
  if rawValIsInput g.2.1 p then xor g.1 g.2.1.2.2.2
  else xor g.1 g.2.2.2.2.2

/-- Raw 4-point base-case refuter at `n = 2`, matching `refuteBase2`. -/
@[expose] def rawRefuteBase2 (sign : Bool) (D : RawDAG) : List Bool :=
  let c00 := [false, false]
  let c01 := [false, true]
  let c10 := [true, false]
  let c11 := [true, true]
  if rawEval D c00 != xor sign (rawParity c00) then c00
  else if rawEval D c01 != xor sign (rawParity c01) then c01
  else if rawEval D c10 != xor sign (rawParity c10) then c10
  else c11

/-- `rawRefuteBase2` matches `refuteBase2`. -/
theorem rawRefuteBase2_toRaw (sign : Bool) (D : NormDAG 2) :
    rawRefuteBase2 sign D.toRaw = List.ofFn (refuteBase2 sign D) := by
  have hc00 : List.ofFn cand2_00 = [false, false] := by decide
  have hc01 : List.ofFn cand2_01 = [false, true] := by decide
  have hc10 : List.ofFn cand2_10 = [true, false] := by decide
  have hc11 : List.ofFn cand2_11 = [true, true] := by decide
  unfold rawRefuteBase2
  rw [refuteBase2_eq]
  dsimp only
  rw [← hc00, ← hc01, ← hc10, ← hc11,
    rawEval_eq_eval, rawEval_eq_eval, rawEval_eq_eval,
    rawParity_ofFn, rawParity_ofFn, rawParity_ofFn]
  split_ifs <;> rfl

/-- One iteration of Algorithm 2 on `RawState`, matching `stepRefute`. -/
@[expose] def rawRefuteStep (st : RawState) : RawState :=
  let (done, ans, sign, D, stack) := st
  if done then st
  else
    let Dt := rawGc D
    if Dt.2.1.isEmpty then
      (false, ans, sign, rawRestrict Dt 0 false, (0, false) :: stack)
    else
      let g0 := Dt.2.1.headD defaultRawGate
      let p := min Dt.1 g0.2.1.2.2.1
      let q := min Dt.1 g0.2.2.2.2.1
      let later := ((List.range Dt.2.1.length).filter (fun g ↦ decide (0 < g))).find?
        (fun g ↦ rawGateReadsInput (Dt.2.1.getD g defaultRawGate) p)
      match later with
      | some f =>
        let bp := rawFixingVal (Dt.2.1.getD f defaultRawGate) p
        (false, ans, xor sign bp, rawRestrict Dt p bp, (p, bp) :: stack)
      | none =>
        let bq := xor g0.1 g0.2.2.2.2.2
        let x0 := (List.range Dt.1).map fun i ↦ (i == q) && bq
        let res :=
          if rawEval Dt x0 != xor sign (rawParity x0) then x0
          else rawFlipBit x0 p
        (true, res, sign, Dt, stack)

/-- Unwind the restriction stack onto the base bit string. -/
@[expose] def rawUnwind (stack : List (ℕ × Bool)) (base : List Bool) : List Bool :=
  stack.foldl (fun acc pb ↦ rawInsertBit pb.1 pb.2 acc) base

/-- Full raw list-based Algorithm 2 parity refuter on `(n, (gates, outs))`. -/
@[expose] def rawRefuteParity (input : ℕ × (List (Boolean.Op × List ℕ) × List ℕ)) : List Bool :=
  let n := input.1
  let D0 := rawCompile n input.2.1 input.2.2
  if n == 0 then []
  else if n == 1 then
    let x0 := [false]
    if rawEval D0 x0 != rawParity x0 then x0 else [true]
  else
    let init : RawState := (false, [], false, D0, [])
    let fin := rawRefuteStep^[n - 2] init
    let base := if fin.1 then fin.2.1 else rawRefuteBase2 fin.2.2.1 fin.2.2.2.1
    rawUnwind fin.2.2.2.2 base

private theorem rawUnwind_cons (pb : ℕ × Bool) (stack : List (ℕ × Bool)) (base : List Bool) :
    rawUnwind (pb :: stack) base = rawUnwind stack (rawInsertBit pb.1 pb.2 base) := rfl

private theorem rawRefuteStep_done (ans : List Bool) (sign : Bool) (D : RawDAG)
    (stack : List (ℕ × Bool)) (k : ℕ) :
    rawRefuteStep^[k] (true, ans, sign, D, stack) = (true, ans, sign, D, stack) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih

private theorem rawValIsInput_toRaw {n bound : ℕ} (l : NormLit n bound) (p : Fin n) :
    rawValIsInput l.toRaw p.val = l.ref.isInputEq p := by
  rcases l with ⟨r, neg⟩
  cases r with
  | input i =>
    simp only [rawValIsInput, NormLit.toRaw, NormVal.toRaw, NormRef.isInputEq_input,
      Bool.not_false, Bool.and_self, Bool.true_and, nat_beq_eq_decide, Fin.ext_iff]
  | gate _ => rfl

private theorem rawGateReadsInput_toRaw {n bound : ℕ} (g : NormGate n bound) (p : Fin n) :
    rawGateReadsInput g.toRaw p.val = g.readsInput p :=
  congrArg₂ (· || ·) (rawValIsInput_toRaw g.lhs p) (rawValIsInput_toRaw g.rhs p)

private theorem rawFixingVal_toRaw {n bound : ℕ} (g : NormGate n bound) (p : Fin n) :
    rawFixingVal g.toRaw p.val = fixingValForInput g p := by
  unfold rawFixingVal
  rw [fixingValForInput_eq_if]
  change (if rawValIsInput g.lhs.toRaw p.val then xor g.isOr g.lhs.toRaw.2.2.2
    else xor g.isOr g.rhs.toRaw.2.2.2) = _
  rw [rawValIsInput_toRaw]
  have hl : g.lhs.toRaw.2.2.2 = g.lhs.neg := by rcases g.lhs with ⟨r, neg⟩; cases r <;> rfl
  have hr2 : g.rhs.toRaw.2.2.2 = g.rhs.neg := by rcases g.rhs with ⟨r, neg⟩; cases r <;> rfl
  rw [hl, hr2]

private theorem normLit_toRaw_idx_input {n bound : ℕ} (l : NormLit n bound) (p : Fin n)
    (h : l.ref = .input p) : l.toRaw.2.2.1 = p.val := by
  rcases l with ⟨r, neg⟩; dsimp only at h; subst h; rfl

private theorem normLit_toRaw_neg {n bound : ℕ} (l : NormLit n bound) :
    l.toRaw.2.2.2 = l.neg := by
  rcases l with ⟨r, neg⟩; cases r <;> rfl

private theorem rawRefute_iter_spec (d : ℕ) :
    ∀ (sign : Bool) (D : NormDAG (d + 2)) (stack : List (ℕ × Bool)),
      let fin := rawRefuteStep^[d] (false, [], sign, D.toRaw, stack)
      let base := if fin.1 then fin.2.1 else rawRefuteBase2 fin.2.2.1 fin.2.2.2.1
      rawUnwind fin.2.2.2.2 base =
        rawUnwind stack (List.ofFn (refuteSignedParity (d + 2) sign D)) := by
  induction d with
  | zero =>
    intro sign D stack
    change rawUnwind stack (rawRefuteBase2 sign D.toRaw) = _
    rw [refuteSignedParity_two, rawRefuteBase2_toRaw]
  | succ d ih =>
    intro sign D stack
    dsimp only
    rw [Function.iterate_succ_apply, refuteSignedParity_succ_add_two]
    set Dt := gcNormDAG D
    have hgc : rawGc D.toRaw = Dt.toRaw := rawGc_eq_toRaw D
    have hlen : Dt.toRaw.2.1.length = Dt.numGates := by simp [NormDAG.toRaw]
    by_cases hpos : 0 < Dt.numGates
    · rw [stepRefute_pos _ sign D hpos]
      have hempty : Dt.toRaw.2.1.isEmpty = false := by
        rw [List.isEmpty_eq_false_iff_exists_mem]
        exact ⟨(Dt.gates ⟨0, hpos⟩).toRaw,
          List.mem_map.mpr ⟨⟨0, hpos⟩, List.mem_finRange _, rfl⟩⟩
      have hhead : Dt.toRaw.2.1.headD defaultRawGate = (Dt.gates ⟨0, hpos⟩).toRaw := by
        have hhd : ∀ (l : List RawGate), l.headD defaultRawGate = l.getD 0 defaultRawGate := by
          intro l; cases l <;> rfl
        rw [hhd]
        exact getD_map_finRange (fun g ↦ (Dt.gates g).toRaw) defaultRawGate ⟨0, hpos⟩
      set g0 := Dt.gates ⟨0, hpos⟩
      set p := normRefZeroInput g0.lhs.ref
      set q := normRefZeroInput g0.rhs.ref
      have hp_eq : min Dt.toRaw.1 g0.toRaw.2.1.2.2.1 = p.val := by
        rw [show g0.toRaw.2.1.2.2.1 = p.val from
          normLit_toRaw_idx_input g0.lhs p (normRefZeroInput_spec g0.lhs.ref)]
        exact Nat.min_eq_right (Nat.le_of_lt p.isLt)
      have hq_eq : min Dt.toRaw.1 g0.toRaw.2.2.2.2.1 = q.val := by
        rw [show g0.toRaw.2.2.2.2.1 = q.val from
          normLit_toRaw_idx_input g0.rhs q (normRefZeroInput_spec g0.rhs.ref)]
        exact Nat.min_eq_right (Nat.le_of_lt q.isLt)
      have hfilter :
          ((List.range Dt.numGates).filter (fun g ↦ decide (0 < g))).find?
            (fun g ↦ rawGateReadsInput (Dt.toRaw.2.1.getD g defaultRawGate) p.val) =
          (((List.finRange Dt.numGates).filter (fun g ↦ decide (0 < g.val))).find?
            (fun g ↦ (Dt.gates g).readsInput p)).map Fin.val := by
        have hrmap : (List.range Dt.numGates).filter (fun g ↦ decide (0 < g)) =
            ((List.finRange Dt.numGates).filter (fun g ↦ decide (0 < g.val))).map Fin.val := by
          have hr : List.range Dt.numGates = (List.finRange Dt.numGates).map Fin.val :=
            List.ext_getElem (by simp) fun i _ _ ↦ by simp
          rw [hr, List.filter_map]; rfl
        rw [hrmap, List.find?_map]
        congr 1
        refine List.find?_congr fun g _ ↦ ?_
        dsimp only [Function.comp_apply, NormDAG.toRaw]
        rw [getD_map_finRange (fun g ↦ (Dt.gates g).toRaw) defaultRawGate g]
        exact rawGateReadsInput_toRaw (Dt.gates g) p
      cases hlat : ((List.finRange Dt.numGates).filter (fun g ↦ decide (0 < g.val))).find?
          (fun g ↦ (Dt.gates g).readsInput p) with
      | some f =>
        have hf_get : Dt.toRaw.2.1.getD f.val defaultRawGate = (Dt.gates f).toRaw :=
          getD_map_finRange (fun g ↦ (Dt.gates g).toRaw) defaultRawGate f
        have hstep_eq : rawRefuteStep (false, [], sign, D.toRaw, stack) =
            (false, [], xor sign (fixingValForInput (Dt.gates f) p),
              (restrictNormDAG Dt p (fixingValForInput (Dt.gates f) p)).toRaw,
              (p.val, fixingValForInput (Dt.gates f) p) :: stack) := by
          unfold rawRefuteStep
          simp only [Bool.false_eq_true, ↓reduceIte, hgc, hempty, hhead, hp_eq,
            hlen, hfilter, hlat, Option.map, hf_get, rawFixingVal_toRaw, rawRestrict_eq_toRaw]
        rw [hstep_eq]
        rw [ih (xor sign (fixingValForInput (Dt.gates f) p))
          (restrictNormDAG Dt p (fixingValForInput (Dt.gates f) p))
          ((p.val, fixingValForInput (Dt.gates f) p) :: stack)]
        rw [rawUnwind_cons, rawInsertBit_ofFn]
      | none =>
        set bq := xor g0.isOr g0.rhs.neg
        set x0 : BitString (d + 3) := fun i ↦ if i = q then bq else false
        have hx0_eq :
            (List.range Dt.toRaw.1).map
                (fun i ↦ (i == q.val) && xor g0.toRaw.1 g0.toRaw.2.2.2.2.2) =
              List.ofFn x0 := by
          have hneg : g0.toRaw.2.2.2.2.2 = g0.rhs.neg := normLit_toRaw_neg g0.rhs
          rw [show g0.toRaw.1 = g0.isOr from rfl, hneg]
          refine List.ext_getElem (by simp [NormDAG.toRaw]) fun i h₁ h₂ ↦ ?_
          have hi : i < d + 3 := by simpa [NormDAG.toRaw] using h₁
          simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, x0]
          by_cases hiq : (⟨i, hi⟩ : Fin (d + 3)) = q
          · have hv : i = q.val := congrArg Fin.val hiq; simp [hv, bq]
          · have hv : i ≠ q.val := fun h ↦ hiq (Fin.ext h); simp [hiq, hv]
        have hstep_eq : rawRefuteStep (false, [], sign, D.toRaw, stack) =
            (true,
              if Dt.eval x0 != xor sign (parity (d + 3) x0) then List.ofFn x0
              else List.ofFn (flipBit x0 p),
              sign, Dt.toRaw, stack) := by
          unfold rawRefuteStep
          simp only [Bool.false_eq_true, ↓reduceIte, hgc, hempty, hhead, hp_eq, hq_eq,
            hlen, hfilter, hlat, Option.map, hx0_eq, rawEval_eq_eval, rawParity_ofFn,
            rawFlipBit_ofFn]
        rw [hstep_eq, rawRefuteStep_done]
        dsimp only
        simp only [↓reduceIte]
        split_ifs <;> rfl
    · rw [stepRefute_zero _ sign D hpos]
      have hzero : Dt.numGates = 0 := by omega
      have hempty : Dt.toRaw.2.1.isEmpty = true := by
        rw [List.isEmpty_iff_length_eq_zero, hlen, hzero]
      have hstep_eq : rawRefuteStep (false, [], sign, D.toRaw, stack) =
          (false, [], sign, (restrictNormDAG Dt ⟨0, Nat.zero_lt_succ _⟩ false).toRaw,
            (0, false) :: stack) := by
        unfold rawRefuteStep
        simp only [Bool.false_eq_true, ↓reduceIte, hgc, hempty]
        rw [rawRestrict_eq_toRaw (p := ⟨0, Nat.zero_lt_succ _⟩)]
      rw [hstep_eq]
      rw [ih sign (restrictNormDAG Dt ⟨0, Nat.zero_lt_succ _⟩ false) ((0, false) :: stack)]
      rw [rawUnwind_cons]
      exact congrArg (rawUnwind stack) (rawInsertBit_ofFn (⟨0, Nat.zero_lt_succ _⟩) false _)

/-- **Exact Simulation Theorem (`rawRefuteParity_eq_refuteParity`)**:
for every `n`-input De Morgan `Cslib.Circuits.Circuit`, `rawRefuteParity (n, C.code)` computes
the exact bit list `List.ofFn (refuteParity C)`. -/
theorem rawRefuteParity_eq_refuteParity (c : Σ n, Circuit Boolean.signature n 1) :
    rawRefuteParity (c.1, c.2.code) = List.ofFn (refuteParity c.2) := by
  rcases c with ⟨n, C⟩
  unfold rawRefuteParity
  rw [refuteParity_eq]
  dsimp only
  rw [rawCompile_eq_toRaw C]
  match n with
  | 0 =>
    simp only [beq_self_eq_true, ↓reduceIte, refuteSignedParity_zero]
    rfl
  | 1 =>
    simp only [Nat.one_ne_zero, beq_iff_eq, ↓reduceIte, refuteSignedParity_one]
    have hx0 : ([false] : List Bool) = List.ofFn (fun _ : Fin 1 ↦ false) := by decide
    have hx1 : ([true] : List Bool) = List.ofFn (fun _ : Fin 1 ↦ true) := by decide
    rw [hx0, rawEval_eq_eval, rawParity_ofFn, Bool.false_xor]
    split_ifs
    · rfl
    · exact hx1
  | d + 2 =>
    have h0 : (d + 2 == 0) = false := by simp
    have h1 : (d + 2 == 1) = false := by simp
    simp only [h0, h1, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
    have h := rawRefute_iter_spec d false (compileCircuitToNormDAG C) []
    simpa only [rawUnwind, List.foldl_nil] using h

/-! ## 3. Size & Index Invariants for Polynomial-Time Bounds -/

/-- Index bound for a `RawVal`. -/
@[expose] def RawVal.Bounded (B : ℕ) (v : RawVal) : Prop := v.2.2.1 ≤ B

/-- Index bound for a `RawGate`. -/
@[expose] def RawGate.Bounded (B : ℕ) (g : RawGate) : Prop :=
  g.2.1.Bounded B ∧ g.2.2.Bounded B

/-- Joint size and index bound for a `RawDAG`: `numInputs ≤ M`, `gates.length ≤ S`, and every
wire index is `≤ B`. -/
@[expose] def RawDAG.Bounded (M S B : ℕ) (D : RawDAG) : Prop :=
  D.1 ≤ M ∧ D.2.1.length ≤ S ∧ (∀ g ∈ D.2.1, g.Bounded B) ∧ D.2.2.Bounded B

/-- Joint invariant for `RawState` across `k` iterations of `rawRefuteStep`. -/
@[expose] def RawState.Bounded (M S B : ℕ) (st : RawState) : Prop :=
  st.2.1.length ≤ M ∧ st.2.2.2.1.Bounded M S B ∧
  st.2.2.2.2.length ≤ M ∧ ∀ pb ∈ st.2.2.2.2, pb.1 ≤ M

/-- `rawNegVal` preserves `RawVal.Bounded`. -/
theorem rawNegVal_bounded {B : ℕ} {v : RawVal} (hv : v.Bounded B) :
    (rawNegVal v).Bounded B := hv

/-- `rawSmartBin` increases gate count by at most `1` and keeps indices `≤ B`. -/
theorem rawSmartBin_bounded {B : ℕ} {gates : List RawGate} {isOr : Bool} {u v : RawVal}
    (hg : ∀ g ∈ gates, g.Bounded B) (hu : u.Bounded B) (hv : v.Bounded B)
    (hlen : gates.length ≤ B) :
    (rawSmartBin gates isOr u v).1.length ≤ gates.length + 1 ∧
    (∀ g ∈ (rawSmartBin gates isOr u v).1, g.Bounded B) ∧
    (rawSmartBin gates isOr u v).2.Bounded B := by
  unfold rawSmartBin
  split_ifs
  · exact ⟨Nat.le_succ _, hg, Nat.zero_le _⟩
  · exact ⟨Nat.le_succ _, hg, hv⟩
  · exact ⟨Nat.le_succ _, hg, Nat.zero_le _⟩
  · exact ⟨Nat.le_succ _, hg, hu⟩
  · exact ⟨Nat.le_succ _, hg, hu⟩
  · exact ⟨Nat.le_succ _, hg, Nat.zero_le _⟩
  · refine ⟨by simp, fun g hmem ↦ ?_, hlen⟩
    rcases List.mem_append.mp hmem with h1 | h2
    · exact hg g h1
    · rw [List.mem_singleton] at h2; subst h2; exact ⟨hu, hv⟩

/-- `rawShiftVal` preserves `RawVal.Bounded`. -/
theorem rawShiftVal_bounded {B : ℕ} (d : ℕ) {v : RawVal} (hv : v.Bounded B) :
    (rawShiftVal d v).Bounded B := by
  rcases v with ⟨isC, isG, idx, neg⟩
  unfold RawVal.Bounded at hv ⊢
  dsimp only at hv
  unfold rawShiftVal
  dsimp only
  split_ifs <;> dsimp only <;> omega

/-- `rawShiftGate` preserves `RawGate.Bounded`. -/
theorem rawShiftGate_bounded {B : ℕ} (d : ℕ) {g : RawGate} (hg : g.Bounded B) :
    (rawShiftGate d g).Bounded B :=
  ⟨rawShiftVal_bounded d hg.1, rawShiftVal_bounded d hg.2⟩

/-- `rawGcStep` preserves any downward-closed index predicate without increasing gate count. -/
theorem rawGcStep_preserve_index_pred (P : ℕ → Prop)
    (hmono : ∀ a b, a ≤ b → P b → P a) {M S : ℕ} {D : RawDAG}
    (hM : D.1 ≤ M) (hS : D.2.1.length ≤ S)
    (hG : ∀ g ∈ D.2.1, P g.2.1.2.2.1 ∧ P g.2.2.2.2.1) (hO : P D.2.2.2.2.1) :
    (rawGcStep D).1 ≤ M ∧ (rawGcStep D).2.1.length ≤ S ∧
    (∀ g ∈ (rawGcStep D).2.1, P g.2.1.2.2.1 ∧ P g.2.2.2.2.1) ∧
    P (rawGcStep D).2.2.2.2.1 := by
  have h0 : P 0 := hmono 0 D.2.2.2.2.1 (Nat.zero_le _) hO
  have hshiftVal : ∀ d (v : RawVal), P v.2.2.1 → P (rawShiftVal d v).2.2.1 := by
    intro d ⟨isC, isG, idx, neg⟩ hv
    unfold rawShiftVal
    dsimp only
    split_ifs <;> dsimp only
    · exact hv
    · exact hmono _ _ (Nat.sub_le idx 1) hv
    · exact hv
  have hshiftGate : ∀ d (g : RawGate),
      P g.2.1.2.2.1 ∧ P g.2.2.2.2.1 →
      P (rawShiftGate d g).2.1.2.2.1 ∧ P (rawShiftGate d g).2.2.2.2.1 :=
    fun d g hg ↦ ⟨hshiftVal d g.2.1 hg.1, hshiftVal d g.2.2 hg.2⟩
  unfold rawGcStep
  cases (List.range D.2.1.length).find? (fun d ↦ !rawGateHasReader D d) with
  | none => exact ⟨hM, hS, hG, hO⟩
  | some d =>
    refine ⟨hM, by simp; omega, fun g' hg' ↦ ?_, hshiftVal d D.2.2 hO⟩
    rcases List.mem_map.mp hg' with ⟨k, _, rfl⟩
    refine hshiftGate d _ ?_
    set idx := if k < d then k else k + 1
    by_cases hidx : idx < D.2.1.length
    · rw [getD_eq_getElem_of_lt _ _ hidx]; exact hG _ (List.getElem_mem hidx)
    · rw [getD_eq_default_of_le _ _ (Nat.le_of_not_lt hidx)]; exact ⟨h0, h0⟩

/-- `rawGcStep` preserves `RawDAG.Bounded` without increasing gate count. -/
theorem rawGcStep_bounded {M S B : ℕ} {D : RawDAG} (hD : D.Bounded M S B) :
    (rawGcStep D).Bounded M S B :=
  rawGcStep_preserve_index_pred (· ≤ B) (fun _ _ hab hb ↦ hab.trans hb)
    hD.1 hD.2.1 hD.2.2.1 hD.2.2.2

/-- `rawGc` preserves `RawDAG.Bounded`. -/
theorem rawGc_bounded {M S B : ℕ} {D : RawDAG} (hD : D.Bounded M S B) :
    (rawGc D).Bounded M S B := by
  unfold rawGc
  have hiter : ∀ k, (rawGcStep^[k] D).Bounded M S B := by
    intro k
    induction k with
    | zero => exact hD
    | succ k ih => rw [Function.iterate_succ_apply']; exact rawGcStep_bounded ih
  exact hiter D.2.1.length

/-- `rawRestrictVal` preserves `RawVal.Bounded`. -/
theorem rawRestrictVal_bounded {B : ℕ} (p : ℕ) (b : Bool) {gm : List RawVal} {v : RawVal}
    (hgm : ∀ w ∈ gm, w.Bounded B) (hv : v.Bounded B) :
    (rawRestrictVal p b gm v).Bounded B := by
  rcases v with ⟨isC, isG, idx, neg⟩
  unfold rawRestrictVal
  dsimp only
  cases isC with
  | true => exact hv
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases isG with
    | true =>
      simp only [↓reduceIte]
      have hw : (gm.getD idx defaultRawVal).Bounded B := by
        by_cases h : idx < gm.length
        · rw [getD_eq_getElem_of_lt _ _ h]; exact hgm _ (List.getElem_mem h)
        · rw [getD_eq_default_of_le _ _ (Nat.le_of_not_lt h)]; exact Nat.zero_le _
      cases neg with
      | true => exact rawNegVal_bounded hw
      | false => exact hw
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hw : RawVal.Bounded B (if idx == p then (true, false, 0, b)
          else (false, false, if idx < p then idx else idx - 1, false)) := by
        unfold RawVal.Bounded at hv ⊢
        dsimp only at hv
        split_ifs <;> dsimp only <;> omega
      cases neg with
      | true => exact rawNegVal_bounded hw
      | false => exact hw

/-- Folding `rawRestrictStep` preserves any downward-closed index predicate satisfied on `[0, L]`
and keeps both accumulated lists bounded by `L`. -/
theorem rawRestrictStep_foldl_preserve_index_pred (P : ℕ → Prop)
    (hmono : ∀ a b, a ≤ b → P b → P a) {L : ℕ} (hsmall : ∀ k, k ≤ L → P k)
    (p : ℕ) (b : Bool) (l : List RawGate) (hlen : l.length ≤ L)
    (hl : ∀ g ∈ l, P g.2.1.2.2.1 ∧ P g.2.2.2.2.1) :
    let res := l.foldl (rawRestrictStep p b) ([], [])
    res.1.length ≤ L ∧ res.2.length ≤ L ∧
    (∀ g ∈ res.1, P g.2.1.2.2.1 ∧ P g.2.2.2.2.1) ∧
    (∀ v ∈ res.2, P v.2.2.1) := by
  have h0 : P 0 := hsmall 0 (Nat.zero_le L)
  have hrv : ∀ {gm : List RawVal} {v : RawVal},
      (∀ w ∈ gm, P w.2.2.1) → P v.2.2.1 → P (rawRestrictVal p b gm v).2.2.1 := by
    intro gm ⟨isC, isG, idx, neg⟩ hgm hv
    unfold rawRestrictVal
    dsimp only
    cases isC with
    | true => exact hv
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases isG with
      | true =>
        simp only [↓reduceIte]
        have hw : P (gm.getD idx defaultRawVal).2.2.1 := by
          by_cases h : idx < gm.length
          · rw [getD_eq_getElem_of_lt _ _ h]; exact hgm _ (List.getElem_mem h)
          · rw [getD_eq_default_of_le _ _ (Nat.le_of_not_lt h)]; exact h0
        cases neg <;> exact hw
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hw : P (if idx == p then (true, false, 0, b)
            else (false, false, if idx < p then idx else idx - 1, false)).2.2.1 := by
          split_ifs <;> dsimp only
          · exact h0
          · exact hv
          · exact hmono _ _ (Nat.sub_le idx 1) hv
        cases neg <;> exact hw
  have hsb : ∀ {gs : List RawGate} {isOr : Bool} {u v : RawVal},
      (∀ g ∈ gs, P g.2.1.2.2.1 ∧ P g.2.2.2.2.1) → P u.2.2.1 → P v.2.2.1 →
      gs.length ≤ L →
      let r := rawSmartBin gs isOr u v
      r.1.length ≤ gs.length + 1 ∧
      (∀ g ∈ r.1, P g.2.1.2.2.1 ∧ P g.2.2.2.2.1) ∧ P r.2.2.2.1 := by
    intro gs isOr u v hgs hu hv hlen_gs
    unfold rawSmartBin
    split_ifs
    · exact ⟨Nat.le_succ _, hgs, h0⟩
    · exact ⟨Nat.le_succ _, hgs, hv⟩
    · exact ⟨Nat.le_succ _, hgs, h0⟩
    · exact ⟨Nat.le_succ _, hgs, hu⟩
    · exact ⟨Nat.le_succ _, hgs, hu⟩
    · exact ⟨Nat.le_succ _, hgs, h0⟩
    · refine ⟨by simp, fun g hg ↦ ?_, hsmall gs.length hlen_gs⟩
      rcases List.mem_append.mp hg with h1 | h2
      · exact hgs g h1
      · rw [List.mem_singleton] at h2; subst h2; exact ⟨hu, hv⟩
  have hfold : ∀ (ls : List RawGate), (∀ g ∈ ls, P g.2.1.2.2.1 ∧ P g.2.2.2.2.1) →
      ∀ acc : List RawGate × List RawVal,
        acc.1.length + ls.length ≤ L → acc.2.length + ls.length ≤ L →
        (∀ g ∈ acc.1, P g.2.1.2.2.1 ∧ P g.2.2.2.2.1) →
        (∀ w ∈ acc.2, P w.2.2.1) →
        let res := ls.foldl (rawRestrictStep p b) acc
        res.1.length ≤ L ∧ res.2.length ≤ L ∧
        (∀ g ∈ res.1, P g.2.1.2.2.1 ∧ P g.2.2.2.2.1) ∧ (∀ w ∈ res.2, P w.2.2.1) := by
    intro ls
    induction ls with
    | nil =>
      intro _ acc hl1 hl2 hga hwa
      simp only [List.length_nil, Nat.add_zero] at hl1 hl2
      exact ⟨hl1, hl2, hga, hwa⟩
    | cons hd tl ih =>
      intro hls acc hl1 hl2 hga hwa
      dsimp only [List.foldl, rawRestrictStep]
      have hhd := hls hd List.mem_cons_self
      have hacc_le : acc.1.length ≤ L := by simp only [List.length_cons] at hl1; omega
      rcases hsb hga (hrv hwa hhd.1) (hrv hwa hhd.2) hacc_le with ⟨hsb_len, hsb_g, hsb_v⟩
      refine ih (fun g hg ↦ hls g (List.mem_cons_of_mem hd hg)) _
        (by dsimp only; simp only [List.length_cons] at hl1; omega)
        (by dsimp only; simp only [List.length_append, List.length_cons,
          List.length_nil] at hl2 ⊢; omega)
        hsb_g fun w hw ↦ ?_
      rcases List.mem_append.mp hw with h1 | h2
      · exact hwa w h1
      · rw [List.mem_singleton] at h2; subst h2; exact hsb_v
  exact hfold l hl ([], []) (by simpa using hlen) (by simpa using hlen) (by simp) (by simp)

/-- `rawRestrict` preserves `RawDAG.Bounded` whenever `S ≤ B`. -/
theorem rawRestrict_bounded {M S B : ℕ} (hSB : S ≤ B) {D : RawDAG} (hD : D.Bounded M S B)
    (p : ℕ) (b : Bool) : (rawRestrict D p b).Bounded M S B := by
  rcases hD with ⟨hm, hs, hg, hout⟩
  rcases rawRestrictStep_foldl_preserve_index_pred (· ≤ B) (fun _ _ hab hb ↦ hab.trans hb)
      (fun _ hk ↦ hk.trans hSB) p b D.2.1 hs hg with ⟨h1, _, h2, h3⟩
  exact rawGc_bounded ⟨by dsimp only [rawRestrictRaw]; omega, h1, h2,
    rawRestrictVal_bounded p b h3 hout⟩

private theorem rawMapWire_bounded {n B : ℕ} (hn : n ≤ B) {wm : List RawVal} (w : ℕ)
    (hwm : ∀ v ∈ wm, v.Bounded B) : (rawMapWire n wm w).Bounded B := by
  unfold rawMapWire
  split_ifs with hwn
  · dsimp only [RawVal.Bounded]; omega
  · by_cases hlt : w - n < wm.length
    · rw [getD_eq_getElem_of_lt _ _ hlt]; exact hwm _ (List.getElem_mem hlt)
    · rw [getD_eq_default_of_le _ _ (Nat.le_of_not_lt hlt)]; exact Nat.zero_le _

private theorem rawCompile_foldl_bounded (n S B : ℕ) (hn : n ≤ B) (hSB : S ≤ B)
    (l : List (Boolean.Op × List ℕ)) (hl : l.length ≤ S) :
    let res := l.foldl (rawCompileStep n) ([], [])
    res.1.length ≤ S ∧ res.2.length ≤ S ∧
    (∀ g ∈ res.1, g.Bounded B) ∧ (∀ v ∈ res.2, v.Bounded B) := by
  have hfold : ∀ (ls : List (Boolean.Op × List ℕ)) (acc : List RawGate × List RawVal),
      acc.1.length + ls.length ≤ S → acc.2.length + ls.length ≤ S →
      (∀ g ∈ acc.1, g.Bounded B) → (∀ v ∈ acc.2, v.Bounded B) →
      let res := ls.foldl (rawCompileStep n) acc
      res.1.length ≤ S ∧ res.2.length ≤ S ∧
      (∀ g ∈ res.1, g.Bounded B) ∧ (∀ v ∈ res.2, v.Bounded B) := by
    intro ls
    induction ls with
    | nil =>
      intro acc hl1 hl2 hga hwa
      simp only [List.length_nil, Nat.add_zero] at hl1 hl2
      exact ⟨hl1, hl2, hga, hwa⟩
    | cons hd tl ih =>
      intro acc hl1 hl2 hga hwa
      dsimp only [List.foldl, rawCompileStep]
      have hacc_le : acc.1.length ≤ B := by simp only [List.length_cons] at hl1; omega
      have h2 : acc.2.length + 1 + tl.length ≤ S := by
        simp only [List.length_cons] at hl2; omega
      rcases hd with ⟨op, args⟩
      dsimp only
      cases op with
      | const b =>
        refine ih _ (by dsimp only; simp only [List.length_cons] at hl1; omega)
          (by simpa [List.length_append] using h2) hga fun v hv ↦ ?_
        rcases List.mem_append.mp hv with ha | hb
        · exact hwa v ha
        · rw [List.mem_singleton] at hb; subst hb; exact Nat.zero_le _
      | not =>
        refine ih _ (by dsimp only; simp only [List.length_cons] at hl1; omega)
          (by simpa [List.length_append] using h2) hga fun v hv ↦ ?_
        rcases List.mem_append.mp hv with ha | hb
        · exact hwa v ha
        · rw [List.mem_singleton] at hb; subst hb
          exact rawNegVal_bounded (rawMapWire_bounded hn _ hwa)
      | and =>
        rcases rawSmartBin_bounded hga (rawMapWire_bounded hn _ hwa)
            (rawMapWire_bounded hn _ hwa) hacc_le with ⟨hsb_len, hsb_g, hsb_v⟩
        refine ih _ (by dsimp only; simp only [List.length_cons] at hl1; omega)
          (by simpa [List.length_append] using h2) hsb_g fun v hv ↦ ?_
        rcases List.mem_append.mp hv with ha | hb
        · exact hwa v ha
        · rw [List.mem_singleton] at hb; subst hb; exact hsb_v
      | or =>
        rcases rawSmartBin_bounded hga (rawMapWire_bounded hn _ hwa)
            (rawMapWire_bounded hn _ hwa) hacc_le with ⟨hsb_len, hsb_g, hsb_v⟩
        refine ih _ (by dsimp only; simp only [List.length_cons] at hl1; omega)
          (by simpa [List.length_append] using h2) hsb_g fun v hv ↦ ?_
        rcases List.mem_append.mp hv with ha | hb
        · exact hwa v ha
        · rw [List.mem_singleton] at hb; subst hb; exact hsb_v
  exact hfold l ([], []) (by simpa using hl) (by simpa using hl) (by simp) (by simp)

/-- Prefix bound for folding `rawCompileStep`: after `i` steps of `gates`
(with `n, gates.length ≤ L`), both lists have length `≤ L` and indices are bounded by `2 * L`. -/
theorem rawCompile_take_bounded (n L : ℕ) (hn : n ≤ L)
    (gates : List (Boolean.Op × List ℕ)) (hg : gates.length ≤ L) (i : ℕ) :
    let res := (gates.take i).foldl (rawCompileStep n) ([], [])
    res.1.length ≤ L ∧ res.2.length ≤ L ∧
    (∀ g ∈ res.1, g.Bounded (2 * L)) ∧ (∀ v ∈ res.2, v.Bounded (2 * L)) :=
  rawCompile_foldl_bounded n L (2 * L) (by omega) (by omega) (gates.take i)
    (by rw [List.length_take]; exact (Nat.min_le_right _ _).trans hg)

/-- `rawCompile` satisfies `RawDAG.Bounded n gates.length (n + gates.length)`. -/
theorem rawCompile_bounded (n : ℕ) (gates : List (Boolean.Op × List ℕ)) (outs : List ℕ) :
    (rawCompile n gates outs).Bounded n gates.length (n + gates.length) := by
  rcases rawCompile_foldl_bounded n gates.length (n + gates.length)
      (Nat.le_add_right _ _) (Nat.le_add_left _ _) gates le_rfl with ⟨h1, _, h2, h3⟩
  exact ⟨le_rfl, h1, h2, rawMapWire_bounded (Nat.le_add_right _ _) _ h3⟩

/-- `rawRefuteStep` preserves `RawState.Bounded` while incrementing stack length by at most `1`. -/
theorem rawRefuteStep_bounded {M S B k : ℕ} (hSB : S ≤ B) {st : RawState}
    (hst : st.2.1.length ≤ M ∧ st.2.2.2.1.Bounded M S B ∧
      st.2.2.2.2.length ≤ k ∧ ∀ pb ∈ st.2.2.2.2, pb.1 ≤ M) :
    let st' := rawRefuteStep st
    st'.2.1.length ≤ M ∧ st'.2.2.2.1.Bounded M S B ∧
    st'.2.2.2.2.length ≤ k + 1 ∧ ∀ pb ∈ st'.2.2.2.2, pb.1 ≤ M := by
  rcases st with ⟨done, ans, sign, D, stack⟩
  rcases hst with ⟨hans, hD, hstk_len, hstk_mem⟩
  unfold rawRefuteStep
  dsimp only
  cases done with
  | true =>
    exact ⟨hans, hD, Nat.le_succ_of_le hstk_len, hstk_mem⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hDt := rawGc_bounded hD
    set Dt := rawGc D
    cases hemp : Dt.2.1.isEmpty with
    | true =>
      simp only [↓reduceIte]
      refine ⟨hans, rawRestrict_bounded hSB hDt 0 false, by simp [hstk_len], fun pb hpb ↦ ?_⟩
      rcases List.mem_cons.mp hpb with rfl | htl
      · exact Nat.zero_le _
      · exact hstk_mem pb htl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      set g0 := Dt.2.1.headD defaultRawGate
      set p := min Dt.1 g0.2.1.2.2.1
      have hp_le : p ≤ M := le_trans (Nat.min_le_left _ _) hDt.1
      cases ((List.range Dt.2.1.length).filter (fun g ↦ decide (0 < g))).find?
          (fun g ↦ rawGateReadsInput (Dt.2.1.getD g defaultRawGate) p) with
      | some f =>
        refine ⟨hans, rawRestrict_bounded hSB hDt p _, by simp [hstk_len], fun pb hpb ↦ ?_⟩
        rcases List.mem_cons.mp hpb with rfl | htl
        · exact hp_le
        · exact hstk_mem pb htl
      | none =>
        have hlen_res :
            (let x0 := (List.range Dt.1).map fun i ↦
              (i == min Dt.1 g0.2.2.2.2.1) && xor g0.1 g0.2.2.2.2.2
             if rawEval Dt x0 != xor sign (rawParity x0) then x0
             else rawFlipBit x0 p).length ≤ M := by
          dsimp only
          split_ifs
          · simpa using hDt.1
          · simpa [rawFlipBit] using hDt.1
        exact ⟨hlen_res, hDt, Nat.le_succ_of_le hstk_len, hstk_mem⟩

/-- `rawGcStep` is a no-op when no dead gate is found. -/
theorem rawGcStep_of_find_none {D : RawDAG}
    (h : (List.range D.2.1.length).find? (fun d ↦ !rawGateHasReader D d) = none) :
    rawGcStep D = D := by
  unfold rawGcStep; rw [h]

/-- `rawGcStep` deletes gate `d` when `find?` returns `some d`. -/
theorem rawGcStep_of_find_some {D : RawDAG} {d : ℕ}
    (h : (List.range D.2.1.length).find? (fun d ↦ !rawGateHasReader D d) = some d) :
    rawGcStep D = (D.1,
      (List.range (D.2.1.length - 1)).map fun k ↦
        rawShiftGate d (D.2.1.getD (if k < d then k else k + 1) defaultRawGate),
      rawShiftVal d D.2.2) := by
  unfold rawGcStep; rw [h]

/-- `rawRefuteStep` leaves a finished state (`done = true`) unchanged. -/
theorem rawRefuteStep_done_true (ans : List Bool) (sign : Bool) (D : RawDAG)
    (stack : List (ℕ × Bool)) :
    rawRefuteStep (true, ans, sign, D, stack) = (true, ans, sign, D, stack) := rfl

/-- `rawRefuteStep` when `done = false` and `(rawGc D).2.1` is empty. -/
theorem rawRefuteStep_empty (ans : List Bool) (sign : Bool) (D : RawDAG)
    (stack : List (ℕ × Bool)) (hemp : (rawGc D).2.1.isEmpty = true) :
    rawRefuteStep (false, ans, sign, D, stack) =
      (false, ans, sign, rawRestrict (rawGc D) 0 false, (0, false) :: stack) := by
  unfold rawRefuteStep; simp only [Bool.false_eq_true, ↓reduceIte, hemp]

/-- `rawRefuteStep` when `done = false`, `(rawGc D).2.1` is nonempty, and a later gate reads `p`. -/
theorem rawRefuteStep_some (ans : List Bool) (sign : Bool) (D : RawDAG)
    (stack : List (ℕ × Bool)) (hemp : (rawGc D).2.1.isEmpty = false) {f : ℕ}
    (hfind : ((List.range (rawGc D).2.1.length).filter (fun g ↦ decide (0 < g))).find?
      (fun g ↦ rawGateReadsInput ((rawGc D).2.1.getD g defaultRawGate)
        (min (rawGc D).1 ((rawGc D).2.1.headD defaultRawGate).2.1.2.2.1)) = some f) :
    let Dt := rawGc D
    let p := min Dt.1 (Dt.2.1.headD defaultRawGate).2.1.2.2.1
    let bp := rawFixingVal (Dt.2.1.getD f defaultRawGate) p
    rawRefuteStep (false, ans, sign, D, stack) =
      (false, ans, xor sign bp, rawRestrict Dt p bp, (p, bp) :: stack) := by
  unfold rawRefuteStep; simp only [Bool.false_eq_true, ↓reduceIte, hemp, hfind]

/-- `rawRefuteStep` when `done = false`, `(rawGc D).2.1` is nonempty, and no later gate reads `p`.
-/
theorem rawRefuteStep_none (ans : List Bool) (sign : Bool) (D : RawDAG)
    (stack : List (ℕ × Bool)) (hemp : (rawGc D).2.1.isEmpty = false)
    (hfind : ((List.range (rawGc D).2.1.length).filter (fun g ↦ decide (0 < g))).find?
      (fun g ↦ rawGateReadsInput ((rawGc D).2.1.getD g defaultRawGate)
        (min (rawGc D).1 ((rawGc D).2.1.headD defaultRawGate).2.1.2.2.1)) = none) :
    let Dt := rawGc D
    let g0 := Dt.2.1.headD defaultRawGate
    let p := min Dt.1 g0.2.1.2.2.1
    let q := min Dt.1 g0.2.2.2.2.1
    let bq := xor g0.1 g0.2.2.2.2.2
    let x0 := (List.range Dt.1).map fun i ↦ (i == q) && bq
    let res := if rawEval Dt x0 != xor sign (rawParity x0) then x0 else rawFlipBit x0 p
    rawRefuteStep (false, ans, sign, D, stack) = (true, res, sign, Dt, stack) := by
  unfold rawRefuteStep; simp only [Bool.false_eq_true, ↓reduceIte, hemp, hfind]

end Papers.arxiv_2602_17942
