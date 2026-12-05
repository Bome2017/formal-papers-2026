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

public import Papers.arxiv_2602_17942.BasesAndEquivalence
import Cslib.Computability.Circuit.Depth

/-!
# Simultaneous Size and Depth Equivalence Between `B_2` and `{∧, ⊕, ¬, 0, 1}`

This module completes Lemma `\label{lem:demorgan-u2-equivalence}`
(`b-equivalence-of-demorgan-u2.tex`) for the full binary basis `B_2` and the `{∧, ⊕, ¬, 0, 1}`
basis with free `¬`, `0`, `1`:
1. `b2ToXorBasis` & `b2ToXorBasis_spec`: every `B_2` circuit compiles into `{∧, ⊕, ¬, 0, 1}`
   with binary cost `≤ B.size` and binary depth `≤ B.depth`.
2. **`b2_xorBasis_size_depth_iff`**: for every non-constant Boolean function `f` other than a
   single negated input `x ↦ !(x i)`, simultaneous size and depth complexity in `B_2` equals
   binary gate cost and binary depth in `{∧, ⊕, ¬, 0, 1}`.
-/

public section

namespace Papers.arxiv_2602_17942

open Cslib Cslib.Circuits

private theorem fin2_sup_eq_xor (f : Fin 2 → ℕ) : Finset.univ.sup f = max (f 0) (f 1) := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun a _ ↦ ?_
    have ha : a = 0 ∨ a = 1 := by
      rcases Nat.lt_succ_iff_lt_or_eq.mp a.isLt with h0 | h1
      · exact Or.inl (Fin.ext (Nat.lt_one_iff.mp h0))
      · exact Or.inr (Fin.ext h1)
    rcases ha with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (Finset.le_sup (Finset.mem_univ (0 : Fin 2)))
      (Finset.le_sup (Finset.mem_univ (1 : Fin 2)))

private theorem line_depth_b2_xor {n k : ℕ} (op : B2Op) (w : Fin 2 → Wire n k)
    (ds : Wire n k → ℕ) :
    (⟨op, w⟩ : Line b2Signature n k).depth ds = max (ds (w 0)) (ds (w 1)) + 1 := by
  rw [← Line.depthWith_one, Line.depthWith_eq_sup]
  simp only [Pi.one_apply]
  exact congrArg (· + 1) (fin2_sup_eq_xor (fun a : Fin 2 ↦ ds (w a)))

private theorem program_depths_gate_castSucc_xor {σ : Signature.{0}} {n g : ℕ}
    (p : Program σ n g) (line : Line σ n g) (j : Fin g) :
    (p.gate line).depths j.castSucc = p.depths j := by
  rw [← Program.depthsWith_one, Program.depthsWith_gate_castSucc, Program.depthsWith_one]

private theorem program_depths_gate_last_xor {σ : Signature.{0}} {n g : ℕ}
    (p : Program σ n g) (line : Line σ n g) :
    (p.gate line).depths (Fin.last g) = line.depth p.wireDepths := by
  rw [← Program.depthsWith_one, Program.depthsWith_gate_last, Program.wireDepthsWith_one,
    Line.depthWith_one]

private theorem circuit_depth_one_output_xor {σ : Signature.{0}} {n : ℕ} (c : Circuit σ n 1) :
    c.depth = c.program.wireDepths (c.outputs 0) := by
  have h1 : c.depth = c.depthWith 1 := (Circuit.depthWith_one c).symm
  rw [h1, Circuit.depthWith_eq_sup]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun j _ ↦ ?_
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj; simp
  · have hle := Finset.le_sup (f := fun j : Fin 1 ↦ c.program.wireDepthsWith 1 (c.outputs j))
      (Finset.mem_univ (0 : Fin 1))
    simpa only [Program.wireDepthsWith_one] using hle

private theorem circuit_depthWith_one_output_xor {σ : Signature.{0}} {n : ℕ} (cost : σ.Op → ℕ)
    (c : Circuit σ n 1) :
    c.depthWith cost = c.program.wireDepthsWith cost (c.outputs 0) := by
  rw [Circuit.depthWith_eq_sup]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun j _ ↦ ?_
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj; exact le_rfl
  · exact Finset.le_sup (f := fun j : Fin 1 ↦ c.program.wireDepthsWith cost (c.outputs j))
      (Finset.mem_univ (0 : Fin 1))

private def programTakeXor {σ : Signature.{0}} {n : ℕ} :
    ∀ {g : ℕ}, Program σ n g → (k : ℕ) → k ≤ g → Program σ n k
  | 0, .empty, 0, _ => .empty
  | g + 1, .gate p line, k, hk =>
    if h : k = g + 1 then
      h ▸ Program.gate p line
    else
      programTakeXor p k (by omega)

private theorem programTakeXor_eval {σ : Signature.{0}} {n : ℕ} (i : Interpretation σ Bool)
    (x : BitString n) :
    ∀ {g : ℕ} (p : Program σ n g) (k : ℕ) (hk : k ≤ g) (j : Fin k),
      (programTakeXor p k hk).eval i x j = p.eval i x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩
  | 0, .empty, 0, _, j => j.elim0
  | g + 1, .gate p line, k, hk, j => by
    unfold programTakeXor
    by_cases h : k = g + 1
    · subst h; simp only [↓reduceDIte]
    · simp only [h, ↓reduceDIte]
      have hlt : j.val < g := by have := j.isLt; omega
      have hcast : (⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ : Fin (g + 1)) =
          (⟨j.val, hlt⟩ : Fin g).castSucc := rfl
      rw [hcast, Program.eval_gate_castSucc]
      exact programTakeXor_eval i x p k (by omega) j

private theorem programTakeXor_depths {σ : Signature.{0}} {n : ℕ} :
    ∀ {g : ℕ} (p : Program σ n g) (k : ℕ) (hk : k ≤ g) (j : Fin k),
      (programTakeXor p k hk).depths j = p.depths ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩
  | 0, .empty, 0, _, j => j.elim0
  | g + 1, .gate p line, k, hk, j => by
    unfold programTakeXor
    by_cases h : k = g + 1
    · subst h; simp only [↓reduceDIte]
    · simp only [h, ↓reduceDIte]
      have hlt : j.val < g := by have := j.isLt; omega
      have hcast : (⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ : Fin (g + 1)) =
          (⟨j.val, hlt⟩ : Fin g).castSucc := rfl
      rw [hcast, program_depths_gate_castSucc_xor]
      exact programTakeXor_depths p k (by omega) j

private def wireCastLEXor {n a b : ℕ} (h : a ≤ b) : Wire n a → Wire n b
  | .input i => .input i
  | .gate j => .gate ⟨j.val, Nat.lt_of_lt_of_le j.isLt h⟩

private theorem trace_wireCastLEXor_succ {σ : Signature.{0}} {n g : ℕ} (i : Interpretation σ Bool)
    (p : Program σ n g) (line : Line σ n g) (x : BitString n) (w : Wire n g) :
    (p.gate line).trace i x (wireCastLEXor (Nat.le_succ _) w) = p.trace i x w := by
  cases w with
  | input _ => rfl
  | gate j => exact Program.eval_gate_castSucc p line i x j

private theorem wireDepthsWith_wireCastLEXor_succ {σ : Signature.{0}} {n g : ℕ} (cost : σ.Op → ℕ)
    (p : Program σ n g) (line : Line σ n g) (w : Wire n g) :
    (p.gate line).wireDepthsWith cost (wireCastLEXor (Nat.le_succ _) w) =
      p.wireDepthsWith cost w := by
  cases w with
  | input _ => rfl
  | gate j => exact Program.depthsWith_gate_castSucc cost p line j

private structure XorState (n : ℕ) : Type where
  numGates : ℕ
  prog : Program xorBasisSignature n numGates

private structure XorMapAcc (n k : ℕ) : Type where
  st : XorState n
  wireMap : Fin k → Wire n st.numGates

private def xorMapWire {n k : ℕ} (acc : XorMapAcc n k) : Wire n k → Wire n acc.st.numGates
  | .input i => .input i
  | .gate j => acc.wireMap j

private def xorAppend {n : ℕ} (st : XorState n) (line : Line xorBasisSignature n st.numGates) :
    XorState n :=
  ⟨st.numGates + 1, st.prog.gate line⟩

private structure XorMaybeNotOut (n m : ℕ) : Type where
  st : XorState n
  hle : m ≤ st.numGates
  wire : Wire n st.numGates

private def xorMaybeNot {n : ℕ} (st : XorState n) (neg : Bool) (w : Wire n st.numGates) :
    XorMaybeNotOut n st.numGates :=
  if neg then
    ⟨xorAppend st ⟨.not, fun _ ↦ w⟩, Nat.le_succ _, .gate (Fin.last st.numGates)⟩
  else
    ⟨st, le_rfl, w⟩

private theorem xor_line_depthWith_not {n k : ℕ} (w : Wire n k) (ds : Wire n k → ℕ) :
    (⟨XorBasisOp.not, fun _ ↦ w⟩ : Line xorBasisSignature n k).depthWith xorBasisBinaryCost ds =
      ds w := by
  rw [Line.depthWith_eq_sup]
  simp only [xorBasisBinaryCost_not, Nat.add_zero]
  exact le_antisymm
    (Finset.sup_le fun _ _ ↦ le_rfl)
    (Finset.le_sup (f := fun _ : Fin 1 ↦ ds w) (Finset.mem_univ (0 : Fin 1)))

private theorem xor_line_depthWith_bin {n k : ℕ} (isXor : Bool) (w0 w1 : Wire n k)
    (ds : Wire n k → ℕ) :
    (⟨if isXor then XorBasisOp.xor else XorBasisOp.and,
      fun a ↦ if a.val = 0 then w0 else w1⟩ : Line xorBasisSignature n k).depthWith
        xorBasisBinaryCost ds = max (ds w0) (ds w1) + 1 := by
  cases isXor
  · rw [Line.depthWith_eq_sup]
    simp only [Bool.false_eq_true, ↓reduceIte, xorBasisBinaryCost_and]
    exact congrArg (· + 1) (fin2_sup_eq_xor (fun a : Fin 2 ↦ ds (if a.val = 0 then w0 else w1)))
  · rw [Line.depthWith_eq_sup]
    simp only [↓reduceIte, xorBasisBinaryCost_xor]
    exact congrArg (· + 1) (fin2_sup_eq_xor (fun a : Fin 2 ↦ ds (if a.val = 0 then w0 else w1)))

private def xorPushConst {n k : ℕ} (acc : XorMapAcc n k) (b : Bool) : XorMapAcc n (k + 1) :=
  let st' := xorAppend acc.st ⟨.const b, Fin.elim0⟩
  { st := st'
    wireMap := Fin.lastCases (.gate (Fin.last acc.st.numGates))
      (fun j ↦ wireCastLEXor (Nat.le_succ _) (acc.wireMap j)) }

private def xorPushSigned {n k : ℕ} (acc : XorMapAcc n k) (isXor negL negR negOut : Bool)
    (wu wv : Wire n acc.st.numGates) : XorMapAcc n (k + 1) :=
  let r1 := xorMaybeNot acc.st negL wu
  let r2 := xorMaybeNot r1.st negR (wireCastLEXor r1.hle wv)
  let line : Line xorBasisSignature n r2.st.numGates :=
    ⟨if isXor then .xor else .and,
      fun a ↦ if a.val = 0 then wireCastLEXor r2.hle r1.wire else r2.wire⟩
  let st3 := xorAppend r2.st line
  let r4 := xorMaybeNot st3 negOut (.gate (Fin.last r2.st.numGates))
  have hle : acc.st.numGates ≤ r4.st.numGates :=
    le_trans r1.hle (le_trans r2.hle (le_trans (Nat.le_succ _) r4.hle))
  { st := r4.st
    wireMap := Fin.lastCases r4.wire (fun j ↦ wireCastLEXor hle (acc.wireMap j)) }

private def compileB2Line {n k : ℕ} (acc : XorMapAcc n k) (line : Line b2Signature n k) :
    XorMapAcc n (k + 1) :=
  let wu := xorMapWire acc (line.wires 0)
  let wv := xorMapWire acc (line.wires 1)
  match line.op with
  | ⟨true, true, true, true⟩ => xorPushConst acc true
  | ⟨false, false, false, false⟩ => xorPushConst acc false
  | ⟨true, true, false, false⟩ => { st := acc.st, wireMap := Fin.lastCases wu acc.wireMap }
  | ⟨false, false, true, true⟩ =>
    let st1 := xorAppend acc.st ⟨.not, fun _ ↦ wu⟩
    { st := st1
      wireMap := Fin.lastCases (.gate (Fin.last acc.st.numGates))
        (fun j ↦ wireCastLEXor (Nat.le_succ _) (acc.wireMap j)) }
  | ⟨true, false, true, false⟩ => { st := acc.st, wireMap := Fin.lastCases wv acc.wireMap }
  | ⟨false, true, false, true⟩ =>
    let st1 := xorAppend acc.st ⟨.not, fun _ ↦ wv⟩
    { st := st1
      wireMap := Fin.lastCases (.gate (Fin.last acc.st.numGates))
        (fun j ↦ wireCastLEXor (Nat.le_succ _) (acc.wireMap j)) }
  | ⟨true, false, false, false⟩ => xorPushSigned acc false false false false wu wv
  | ⟨false, true, false, false⟩ => xorPushSigned acc false false true false wu wv
  | ⟨false, false, true, false⟩ => xorPushSigned acc false true false false wu wv
  | ⟨false, false, false, true⟩ => xorPushSigned acc false true true false wu wv
  | ⟨false, true, true, true⟩ => xorPushSigned acc false false false true wu wv
  | ⟨true, false, true, true⟩ => xorPushSigned acc false false true true wu wv
  | ⟨true, true, false, true⟩ => xorPushSigned acc false true false true wu wv
  | ⟨true, true, true, false⟩ => xorPushSigned acc false true true true wu wv
  | ⟨false, true, true, false⟩ => xorPushSigned acc true false false false wu wv
  | ⟨true, false, false, true⟩ => xorPushSigned acc true false false true wu wv

private def compileB2Program {n : ℕ} :
    ∀ {g : ℕ}, Program b2Signature n g → XorMapAcc n g
  | _, .empty => { st := ⟨0, .empty⟩, wireMap := Fin.elim0 }
  | _, .gate p line => compileB2Line (compileB2Program p) line

/-- Translate any `B_2` circuit into a `{∧, ⊕, ¬, 0, 1}` circuit using at most `1` binary
`{∧, ⊕}` gate per `B_2` gate and without increasing binary depth. -/
def b2ToXorBasis {n : ℕ} (B : Circuit b2Signature n 1) : Circuit xorBasisSignature n 1 :=
  let acc := compileB2Program B.program
  { size := acc.st.numGates
    program := acc.st.prog
    outputs := fun _ ↦ xorMapWire acc (B.outputs 0) }

/-- Specification of `b2ToXorBasis`: preserves semantics, binary cost `≤ B.size`, and binary
depth `≤ B.depth`. -/
theorem b2ToXorBasis_spec {n : ℕ} (B : Circuit b2Signature n 1) :
    (b2ToXorBasis B).program.cost xorBasisBinaryCost ≤ B.size ∧
    (b2ToXorBasis B).depthWith xorBasisBinaryCost ≤ B.depth ∧
    ∀ x : BitString n,
      (b2ToXorBasis B).eval xorBasisInterpretation x 0 = B.eval b2Interpretation x 0 := by
  have hmaybe : ∀ (st : XorState n) (neg : Bool) (w : Wire n st.numGates),
      let r := xorMaybeNot st neg w
      r.st.prog.cost xorBasisBinaryCost = st.prog.cost xorBasisBinaryCost ∧
      (∀ (x : BitString n) (w₀ : Wire n st.numGates),
        r.st.prog.trace xorBasisInterpretation x (wireCastLEXor r.hle w₀) =
          st.prog.trace xorBasisInterpretation x w₀) ∧
      (∀ w₀ : Wire n st.numGates,
        r.st.prog.wireDepthsWith xorBasisBinaryCost (wireCastLEXor r.hle w₀) =
          st.prog.wireDepthsWith xorBasisBinaryCost w₀) ∧
      (∀ x : BitString n,
        r.st.prog.trace xorBasisInterpretation x r.wire =
          xor (st.prog.trace xorBasisInterpretation x w) neg) ∧
      r.st.prog.wireDepthsWith xorBasisBinaryCost r.wire =
        st.prog.wireDepthsWith xorBasisBinaryCost w := by
    intro st neg w
    cases neg with
    | false =>
      dsimp only [xorMaybeNot, Bool.false_eq_true, ↓reduceIte]
      refine ⟨rfl, fun x w₀ ↦ ?_, fun w₀ ↦ ?_, fun x ↦ by simp, rfl⟩
      · cases w₀ <;> rfl
      · cases w₀ <;> rfl
    | true =>
      dsimp only [xorMaybeNot, ↓reduceIte]
      refine ⟨by simp [xorAppend, Program.cost_gate],
        fun x w₀ ↦ trace_wireCastLEXor_succ xorBasisInterpretation st.prog _ x w₀,
        fun w₀ ↦ wireDepthsWith_wireCastLEXor_succ xorBasisBinaryCost st.prog _ w₀,
        fun x ↦ ?_, ?_⟩
      · change (st.prog.gate _).eval xorBasisInterpretation x (Fin.last st.numGates) = _
        rw [Program.eval_gate_last]
        simp [Line.eval, Program.trace]
      · change (st.prog.gate _).depthsWith xorBasisBinaryCost (Fin.last st.numGates) = _
        rw [Program.depthsWith_gate_last]
        exact xor_line_depthWith_not w _
  have hprog : ∀ {g : ℕ} (p : Program b2Signature n g),
      let acc := compileB2Program p
      acc.st.prog.cost xorBasisBinaryCost ≤ g ∧
      (∀ (x : BitString n) (j : Fin g),
        acc.st.prog.trace xorBasisInterpretation x (acc.wireMap j) =
          p.eval b2Interpretation x j) ∧
      (∀ j : Fin g,
        acc.st.prog.wireDepthsWith xorBasisBinaryCost (acc.wireMap j) ≤ p.depths j) := by
    intro g p
    induction p with
    | empty => exact ⟨le_rfl, fun _ j ↦ j.elim0, fun j ↦ j.elim0⟩
    | @gate k p line ih =>
      rcases ih with ⟨hcnt, hev, hdep⟩
      dsimp only [compileB2Program]
      set acc₀ := compileB2Program p
      have hw_ev : ∀ (x : BitString n) (w : Wire n k),
          acc₀.st.prog.trace xorBasisInterpretation x (xorMapWire acc₀ w) =
            Wire.elim x (p.eval b2Interpretation x) w := by
        intro x w; cases w with | input _ => rfl | gate j => exact hev x j
      have hw_dep : ∀ (w : Wire n k),
          acc₀.st.prog.wireDepthsWith xorBasisBinaryCost (xorMapWire acc₀ w) ≤ p.wireDepths w := by
        intro w; cases w with | input _ => exact le_rfl | gate j => exact hdep j
      have hdep_last : (p.gate line).depths (Fin.last k) =
          max (p.wireDepths (line.wires 0)) (p.wireDepths (line.wires 1)) + 1 := by
        rw [program_depths_gate_last_xor]
        rcases line with ⟨op, w⟩
        exact line_depth_b2_xor op w p.wireDepths
      have hdep_cast : ∀ j : Fin k, (p.gate line).depths j.castSucc = p.depths j :=
        program_depths_gate_castSucc_xor p line
      have finish_signed : ∀ (isXor negL negR negOut : Bool),
          (∀ a b, xor (if isXor then xor (xor a negL) (xor b negR)
              else (xor a negL) && (xor b negR)) negOut = line.op.eval a b) →
          let acc1 := xorPushSigned acc₀ isXor negL negR negOut
            (xorMapWire acc₀ (line.wires 0)) (xorMapWire acc₀ (line.wires 1))
          acc1.st.prog.cost xorBasisBinaryCost ≤ k + 1 ∧
          (∀ (x : BitString n) (j : Fin (k + 1)),
            acc1.st.prog.trace xorBasisInterpretation x (acc1.wireMap j) =
              (p.gate line).eval b2Interpretation x j) ∧
          (∀ j : Fin (k + 1), acc1.st.prog.wireDepthsWith xorBasisBinaryCost (acc1.wireMap j) ≤
            (p.gate line).depths j) := by
        intro isXor negL negR negOut heq_op
        dsimp only [xorPushSigned]
        set wu := xorMapWire acc₀ (line.wires 0)
        set wv := xorMapWire acc₀ (line.wires 1)
        set r1 := xorMaybeNot acc₀.st negL wu
        set r2 := xorMaybeNot r1.st negR (wireCastLEXor r1.hle wv)
        set l3 : Line xorBasisSignature n r2.st.numGates :=
          ⟨if isXor then .xor else .and,
            fun a ↦ if a.val = 0 then wireCastLEXor r2.hle r1.wire else r2.wire⟩
        set st3 := xorAppend r2.st l3
        set r4 := xorMaybeNot st3 negOut (.gate (Fin.last r2.st.numGates))
        rcases hmaybe acc₀.st negL wu with ⟨hc1, hev1, hdp1, hv1, hd1⟩
        rcases hmaybe r1.st negR (wireCastLEXor r1.hle wv) with ⟨hc2, hev2, hdp2, hv2, hd2⟩
        rcases hmaybe st3 negOut (.gate (Fin.last r2.st.numGates)) with ⟨hc4, hev4, hdp4, hv4, hd4⟩
        have hcost4 : r4.st.prog.cost xorBasisBinaryCost =
            acc₀.st.prog.cost xorBasisBinaryCost + 1 := by
          rw [hc4]; dsimp only [st3, xorAppend]; rw [Program.cost_gate, hc2, hc1]
          cases isXor <;> rfl
        refine ⟨by rw [hcost4]; omega, fun x j ↦ ?_, fun j ↦ ?_⟩
        · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
          · simp only [Fin.lastCases_last, Program.eval_gate_last]
            rw [hv4]
            have h3 : st3.prog.trace xorBasisInterpretation x (.gate (Fin.last r2.st.numGates)) =
                if isXor then
                  xor (xor (Wire.elim x (p.eval b2Interpretation x) (line.wires 0)) negL)
                      (xor (Wire.elim x (p.eval b2Interpretation x) (line.wires 1)) negR)
                else
                  xor (Wire.elim x (p.eval b2Interpretation x) (line.wires 0)) negL &&
                  xor (Wire.elim x (p.eval b2Interpretation x) (line.wires 1)) negR := by
              change (r2.st.prog.gate l3).eval xorBasisInterpretation x
                (Fin.last r2.st.numGates) = _
              rw [Program.eval_gate_last]
              have harg0 :
                  r2.st.prog.trace xorBasisInterpretation x (wireCastLEXor r2.hle r1.wire) =
                    xor (Wire.elim x (p.eval b2Interpretation x) (line.wires 0)) negL := by
                rw [hev2, hv1, hw_ev]
              have harg1 : r2.st.prog.trace xorBasisInterpretation x r2.wire =
                  xor (Wire.elim x (p.eval b2Interpretation x) (line.wires 1)) negR := by
                rw [hv2, hev1, hw_ev]
              cases isXor
              · change (r2.st.prog.trace xorBasisInterpretation x (wireCastLEXor r2.hle r1.wire) &&
                  r2.st.prog.trace xorBasisInterpretation x r2.wire) = _
                rw [harg0, harg1]; rfl
              · change xor
                  (r2.st.prog.trace xorBasisInterpretation x (wireCastLEXor r2.hle r1.wire))
                  (r2.st.prog.trace xorBasisInterpretation x r2.wire) = _
                rw [harg0, harg1]; rfl
            rw [h3, heq_op]; rfl
          · simp only [Fin.lastCases_castSucc, Program.eval_gate_castSucc]
            have hw_eq : wireCastLEXor
                (le_trans r1.hle (le_trans r2.hle (le_trans (Nat.le_succ _) r4.hle)))
                (acc₀.wireMap j₀) =
                wireCastLEXor r4.hle (wireCastLEXor (Nat.le_succ _)
                  (wireCastLEXor r2.hle (wireCastLEXor r1.hle (acc₀.wireMap j₀)))) := by
              cases acc₀.wireMap j₀ <;> rfl
            rw [hw_eq, hev4]
            dsimp only [st3, xorAppend]
            rw [trace_wireCastLEXor_succ, hev2, hev1]
            exact hev x j₀
        · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
          · simp only [Fin.lastCases_last, hdep_last]
            rw [hd4]
            change (r2.st.prog.gate l3).depthsWith xorBasisBinaryCost (Fin.last r2.st.numGates) ≤ _
            rw [Program.depthsWith_gate_last, xor_line_depthWith_bin, hdp2, hd1, hd2, hdp1]
            exact Nat.add_le_add_right
              (max_le_max (hw_dep (line.wires 0)) (hw_dep (line.wires 1))) 1
          · simp only [Fin.lastCases_castSucc, hdep_cast]
            have hw_eq : wireCastLEXor
                (le_trans r1.hle (le_trans r2.hle (le_trans (Nat.le_succ _) r4.hle)))
                (acc₀.wireMap j₀) =
                wireCastLEXor r4.hle (wireCastLEXor (Nat.le_succ _)
                  (wireCastLEXor r2.hle (wireCastLEXor r1.hle (acc₀.wireMap j₀)))) := by
              cases acc₀.wireMap j₀ <;> rfl
            rw [hw_eq, hdp4]
            dsimp only [st3, xorAppend]
            rw [wireDepthsWith_wireCastLEXor_succ, hdp2, hdp1]
            exact hdep j₀
      rcases line with ⟨⟨tt, tf, ft, ff⟩, w⟩
      cases tt <;> cases tf <;> cases ft <;> cases ff
      · -- const false
        dsimp only [compileB2Line, xorPushConst, xorAppend]
        refine ⟨by rw [Program.cost_gate]; simp only [xorBasisBinaryCost_const]; omega,
          fun x j ↦ ?_, fun j ↦ ?_⟩
        · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
          · simp only [Fin.lastCases_last, Program.trace, Wire.elim, Program.eval_gate_last]
            change false = B2Op.eval ⟨false, false, false, false⟩
              (Wire.elim x (p.eval b2Interpretation x) (w 0))
              (Wire.elim x (p.eval b2Interpretation x) (w 1))
            cases Wire.elim x (p.eval b2Interpretation x) (w 0) <;>
              cases Wire.elim x (p.eval b2Interpretation x) (w 1) <;> rfl
          · simp only [Fin.lastCases_castSucc, Program.eval_gate_castSucc]
            rw [trace_wireCastLEXor_succ]; exact hev x j₀
        · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
          · simp only [Fin.lastCases_last, Program.wireDepthsWith_gateWire,
              Program.depthsWith_gate_last]
            rw [Line.depthWith_eq_sup]; simp only [xorBasisBinaryCost_const, Nat.add_zero]
            exact Nat.zero_le _
          · simp only [Fin.lastCases_castSucc, hdep_cast]
            rw [wireDepthsWith_wireCastLEXor_succ]; exact hdep j₀
      · exact finish_signed false true true false (fun a b ↦ by cases a <;> cases b <;> rfl)
      · exact finish_signed false true false false (fun a b ↦ by cases a <;> cases b <;> rfl)
      · -- notFst
        dsimp only [compileB2Line]
        refine ⟨by dsimp only [xorAppend]; rw [Program.cost_gate]; simp; omega,
          fun x j ↦ ?_, fun j ↦ ?_⟩
        · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
          · simp only [Fin.lastCases_last, xorAppend]
            change (acc₀.st.prog.gate _).eval xorBasisInterpretation x
              (Fin.last acc₀.st.numGates) = _
            rw [Program.eval_gate_last, Program.eval_gate_last]
            change (!(acc₀.st.prog.trace xorBasisInterpretation x (xorMapWire acc₀ (w 0)))) =
              B2Op.eval ⟨false, false, true, true⟩
                (Wire.elim x (p.eval b2Interpretation x) (w 0))
                (Wire.elim x (p.eval b2Interpretation x) (w 1))
            rw [hw_ev]
            cases Wire.elim x (p.eval b2Interpretation x) (w 0) <;>
              cases Wire.elim x (p.eval b2Interpretation x) (w 1) <;> rfl
          · simp only [Fin.lastCases_castSucc, Program.eval_gate_castSucc, xorAppend]
            rw [trace_wireCastLEXor_succ]; exact hev x j₀
        · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
          · simp only [Fin.lastCases_last, hdep_last, xorAppend, Program.wireDepthsWith_gateWire,
              Program.depthsWith_gate_last, xor_line_depthWith_not]
            exact Nat.le_succ_of_le (le_trans (hw_dep (w 0)) (le_max_left _ _))
          · simp only [Fin.lastCases_castSucc, hdep_cast, xorAppend]
            rw [wireDepthsWith_wireCastLEXor_succ]; exact hdep j₀
      · exact finish_signed false false true false (fun a b ↦ by cases a <;> cases b <;> rfl)
      · -- notSnd
        dsimp only [compileB2Line]
        refine ⟨by dsimp only [xorAppend]; rw [Program.cost_gate]; simp; omega,
          fun x j ↦ ?_, fun j ↦ ?_⟩
        · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
          · simp only [Fin.lastCases_last, xorAppend]
            change (acc₀.st.prog.gate _).eval xorBasisInterpretation x
              (Fin.last acc₀.st.numGates) = _
            rw [Program.eval_gate_last, Program.eval_gate_last]
            change (!(acc₀.st.prog.trace xorBasisInterpretation x (xorMapWire acc₀ (w 1)))) =
              B2Op.eval ⟨false, true, false, true⟩
                (Wire.elim x (p.eval b2Interpretation x) (w 0))
                (Wire.elim x (p.eval b2Interpretation x) (w 1))
            rw [hw_ev]
            cases Wire.elim x (p.eval b2Interpretation x) (w 0) <;>
              cases Wire.elim x (p.eval b2Interpretation x) (w 1) <;> rfl
          · simp only [Fin.lastCases_castSucc, Program.eval_gate_castSucc, xorAppend]
            rw [trace_wireCastLEXor_succ]; exact hev x j₀
        · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
          · simp only [Fin.lastCases_last, hdep_last, xorAppend, Program.wireDepthsWith_gateWire,
              Program.depthsWith_gate_last, xor_line_depthWith_not]
            exact Nat.le_succ_of_le (le_trans (hw_dep (w 1)) (le_max_right _ _))
          · simp only [Fin.lastCases_castSucc, hdep_cast, xorAppend]
            rw [wireDepthsWith_wireCastLEXor_succ]; exact hdep j₀
      · exact finish_signed true false false false (fun a b ↦ by cases a <;> cases b <;> rfl)
      · exact finish_signed false false false true (fun a b ↦ by cases a <;> cases b <;> rfl)
      · exact finish_signed false false false false (fun a b ↦ by cases a <;> cases b <;> rfl)
      · exact finish_signed true false false true (fun a b ↦ by cases a <;> cases b <;> rfl)
      · -- snd
        dsimp only [compileB2Line]
        refine ⟨by omega, fun x j ↦ ?_, fun j ↦ ?_⟩
        · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
          · simp only [Fin.lastCases_last, Program.eval_gate_last, hw_ev, Line.eval,
              b2Interpretation_eval, Function.comp_apply]
            cases Wire.elim x (p.eval b2Interpretation x) (w 0) <;>
              cases Wire.elim x (p.eval b2Interpretation x) (w 1) <;> rfl
          · simp only [Fin.lastCases_castSucc, Program.eval_gate_castSucc]; exact hev x j₀
        · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
          · simp only [Fin.lastCases_last, hdep_last]
            exact Nat.le_succ_of_le (le_trans (hw_dep (w 1)) (le_max_right _ _))
          · simp only [Fin.lastCases_castSucc, hdep_cast]; exact hdep j₀
      · exact finish_signed false false true true (fun a b ↦ by cases a <;> cases b <;> rfl)
      · -- fst
        dsimp only [compileB2Line]
        refine ⟨by omega, fun x j ↦ ?_, fun j ↦ ?_⟩
        · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
          · simp only [Fin.lastCases_last, Program.eval_gate_last, hw_ev, Line.eval,
              b2Interpretation_eval, Function.comp_apply]
            cases Wire.elim x (p.eval b2Interpretation x) (w 0) <;>
              cases Wire.elim x (p.eval b2Interpretation x) (w 1) <;> rfl
          · simp only [Fin.lastCases_castSucc, Program.eval_gate_castSucc]; exact hev x j₀
        · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
          · simp only [Fin.lastCases_last, hdep_last]
            exact Nat.le_succ_of_le (le_trans (hw_dep (w 0)) (le_max_left _ _))
          · simp only [Fin.lastCases_castSucc, hdep_cast]; exact hdep j₀
      · exact finish_signed false true false true (fun a b ↦ by cases a <;> cases b <;> rfl)
      · exact finish_signed false true true true (fun a b ↦ by cases a <;> cases b <;> rfl)
      · -- const true
        dsimp only [compileB2Line, xorPushConst, xorAppend]
        refine ⟨by rw [Program.cost_gate]; simp only [xorBasisBinaryCost_const]; omega,
          fun x j ↦ ?_, fun j ↦ ?_⟩
        · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
          · simp only [Fin.lastCases_last, Program.trace, Wire.elim, Program.eval_gate_last]
            change true = B2Op.eval ⟨true, true, true, true⟩
              (Wire.elim x (p.eval b2Interpretation x) (w 0))
              (Wire.elim x (p.eval b2Interpretation x) (w 1))
            cases Wire.elim x (p.eval b2Interpretation x) (w 0) <;>
              cases Wire.elim x (p.eval b2Interpretation x) (w 1) <;> rfl
          · simp only [Fin.lastCases_castSucc, Program.eval_gate_castSucc]
            rw [trace_wireCastLEXor_succ]; exact hev x j₀
        · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
          · simp only [Fin.lastCases_last, Program.wireDepthsWith_gateWire,
              Program.depthsWith_gate_last]
            rw [Line.depthWith_eq_sup]; simp only [xorBasisBinaryCost_const, Nat.add_zero]
            exact Nat.zero_le _
          · simp only [Fin.lastCases_castSucc, hdep_cast]
            rw [wireDepthsWith_wireCastLEXor_succ]; exact hdep j₀
  rcases hprog B.program with ⟨hcnt, hev, hdep⟩
  refine ⟨hcnt, ?_, fun x ↦ ?_⟩
  · rw [circuit_depthWith_one_output_xor, circuit_depth_one_output_xor]
    dsimp only [b2ToXorBasis]
    cases B.outputs 0 with
    | input _ => exact le_rfl
    | gate j => exact hdep j
  · unfold b2ToXorBasis Circuit.eval
    dsimp only [Function.comp_apply]
    cases B.outputs 0 with
    | input _ => rfl
    | gate j => exact hev x j

private inductive SignValXor (n bound : ℕ) : Type
  | constVal (b : Bool) : SignValXor n bound
  | wire (w : Wire n bound) (neg : Bool) : SignValXor n bound

private def SignValXor.negate {n bound : ℕ} : SignValXor n bound → SignValXor n bound
  | .constVal b => .constVal (!b)
  | .wire w neg => .wire w (!neg)

private def SignValXor.castLE {n a b : ℕ} (h : a ≤ b) : SignValXor n a → SignValXor n b
  | .constVal c => .constVal c
  | .wire w neg => .wire (wireCastLEXor h w) neg

private def SignValXor.evalWith {n bound : ℕ} (p : Program b2Signature n bound) (x : BitString n) :
    SignValXor n bound → Bool
  | .constVal b => b
  | .wire w neg => xor (p.trace b2Interpretation x w) neg

private def SignValXor.depthWith {n bound : ℕ} (p : Program b2Signature n bound) :
    SignValXor n bound → ℕ
  | .constVal _ => 0
  | .wire w _ => p.wireDepths w

private theorem SignValXor.evalWith_negate {n bound : ℕ} (p : Program b2Signature n bound)
    (x : BitString n) (v : SignValXor n bound) :
    v.negate.evalWith p x = !(v.evalWith p x) := by
  cases v with
  | constVal b => cases b <;> rfl
  | wire w neg =>
    dsimp only [SignValXor.negate, SignValXor.evalWith]
    cases p.trace b2Interpretation x w <;> cases neg <;> rfl

private theorem SignValXor.depthWith_negate {n bound : ℕ} (p : Program b2Signature n bound)
    (v : SignValXor n bound) :
    v.negate.depthWith p = v.depthWith p := by
  cases v <;> rfl

private structure B2Acc (n k : ℕ) : Type where
  numGates : ℕ
  prog : Program b2Signature n numGates
  wireMap : Fin k → SignValXor n numGates

private def b2MapWire {n k : ℕ} (acc : B2Acc n k) : Wire n k → SignValXor n acc.numGates
  | .input i => .wire (.input i) false
  | .gate j => acc.wireMap j

private def signedAndB2Op (negL negR : Bool) : B2Op :=
  ⟨xor true negL && xor true negR, xor true negL && xor false negR,
   xor false negL && xor true negR, xor false negL && xor false negR⟩

private def signedXorB2Op (negL negR : Bool) : B2Op :=
  ⟨xor (xor true negL) (xor true negR), xor (xor true negL) (xor false negR),
   xor (xor false negL) (xor true negR), xor (xor false negL) (xor false negR)⟩

private def b2EmitAnd {n k : ℕ} (acc : B2Acc n k) (u v : SignValXor n acc.numGates) :
    B2Acc n (k + 1) :=
  match u, v with
  | .constVal b, v =>
    let res := if b then v else .constVal false
    { numGates := acc.numGates, prog := acc.prog, wireMap := Fin.lastCases res acc.wireMap }
  | .wire wu nu, .constVal b =>
    let res := if b then .wire wu nu else .constVal false
    { numGates := acc.numGates, prog := acc.prog, wireMap := Fin.lastCases res acc.wireMap }
  | .wire wu nu, .wire wv nv =>
    let line : Line b2Signature n acc.numGates :=
      ⟨signedAndB2Op nu nv, fun a ↦ if a.val = 0 then wu else wv⟩
    { numGates := acc.numGates + 1
      prog := acc.prog.gate line
      wireMap := Fin.lastCases (.wire (.gate (Fin.last acc.numGates)) false)
        (fun j ↦ (acc.wireMap j).castLE (Nat.le_succ _)) }

private def b2EmitXor {n k : ℕ} (acc : B2Acc n k) (u v : SignValXor n acc.numGates) :
    B2Acc n (k + 1) :=
  match u, v with
  | .constVal b, v =>
    let res := if b then v.negate else v
    { numGates := acc.numGates, prog := acc.prog, wireMap := Fin.lastCases res acc.wireMap }
  | .wire wu nu, .constVal b =>
    let res := if b then SignValXor.wire wu (!nu) else .wire wu nu
    { numGates := acc.numGates, prog := acc.prog, wireMap := Fin.lastCases res acc.wireMap }
  | .wire wu nu, .wire wv nv =>
    let line : Line b2Signature n acc.numGates :=
      ⟨signedXorB2Op nu nv, fun a ↦ if a.val = 0 then wu else wv⟩
    { numGates := acc.numGates + 1
      prog := acc.prog.gate line
      wireMap := Fin.lastCases (.wire (.gate (Fin.last acc.numGates)) false)
        (fun j ↦ (acc.wireMap j).castLE (Nat.le_succ _)) }

private def xorToB2Program {n : ℕ} :
    ∀ {g : ℕ}, Program xorBasisSignature n g → B2Acc n g
  | _, .empty => { numGates := 0, prog := .empty, wireMap := Fin.elim0 }
  | _, .gate p line =>
    let acc := xorToB2Program p
    match line with
    | ⟨.const b, _⟩ =>
      { numGates := acc.numGates, prog := acc.prog,
        wireMap := Fin.lastCases (.constVal b) acc.wireMap }
    | ⟨.not, w⟩ =>
      { numGates := acc.numGates, prog := acc.prog,
        wireMap := Fin.lastCases (b2MapWire acc (w 0)).negate acc.wireMap }
    | ⟨.and, w⟩ => b2EmitAnd acc (b2MapWire acc (w 0)) (b2MapWire acc (w 1))
    | ⟨.xor, w⟩ => b2EmitXor acc (b2MapWire acc (w 0)) (b2MapWire acc (w 1))

private def b2NegLast {n : ℕ} : ∀ {g : ℕ}, Program b2Signature n (g + 1) →
    Program b2Signature n (g + 1)
  | _, .gate p ⟨op, w⟩ => .gate p ⟨op.negate, w⟩

private theorem b2NegLast_eval {n g : ℕ} (p : Program b2Signature n (g + 1)) (x : BitString n) :
    (b2NegLast p).eval b2Interpretation x (Fin.last g) =
      !(p.eval b2Interpretation x (Fin.last g)) := by
  cases p with
  | gate p₀ line =>
    rcases line with ⟨op, w⟩
    simp only [b2NegLast, Program.eval_gate_last, Line.eval, b2Interpretation_eval,
      Function.comp_apply, B2Op.eval_negate]

private theorem b2NegLast_depth {n g : ℕ} (p : Program b2Signature n (g + 1)) :
    (b2NegLast p).depths (Fin.last g) = p.depths (Fin.last g) := by
  cases p with
  | gate p₀ line =>
    rcases line with ⟨op, w⟩
    change (p₀.gate ⟨op.negate, w⟩).depths (Fin.last g) = (p₀.gate ⟨op, w⟩).depths (Fin.last g)
    rw [program_depths_gate_last_xor, program_depths_gate_last_xor, line_depth_b2_xor,
      line_depth_b2_xor]

/-- **Lemma `\label{lem:demorgan-u2-equivalence}` (`{∧, ⊕, ¬, 0, 1}` ↔ `B_2`,
`b-equivalence-of-demorgan-u2.tex:6-8`)**:
For every non-constant Boolean function `f : BitString n → Bool` other than a single negated
input `x ↦ !(x i)`, `f` is computable by a `B_2` circuit of size `≤ s` and depth `≤ d` iff
`f` is computable by a `{∧, ⊕, ¬, 0, 1}` circuit of binary gate cost `≤ s` and binary depth `≤ d`.
-/
theorem b2_xorBasis_size_depth_iff {n : ℕ} (f : BitString n → Bool)
    (h_nonconst : ∀ b : Bool, f ≠ fun _ ↦ b)
    (h_not_negInput : ∀ i : Fin n, f ≠ fun x ↦ !(x i)) (s d : ℕ) :
    (∃ B : Circuit b2Signature n 1,
      B.size ≤ s ∧ B.depth ≤ d ∧ ∀ x, B.eval b2Interpretation x 0 = f x) ↔
    (∃ C : Circuit xorBasisSignature n 1,
      C.program.cost xorBasisBinaryCost ≤ s ∧
      C.depthWith xorBasisBinaryCost ≤ d ∧
      ∀ x, C.eval xorBasisInterpretation x 0 = f x) := by
  constructor
  · rintro ⟨B, hBs, hBd, hBev⟩
    rcases b2ToXorBasis_spec B with ⟨hcs, hcd, hcev⟩
    exact ⟨b2ToXorBasis B, le_trans hcs hBs, le_trans hcd hBd, fun x ↦ (hcev x).trans (hBev x)⟩
  · rintro ⟨C, hCs, hCd, hCev⟩
    have hprog : ∀ {g : ℕ} (p : Program xorBasisSignature n g),
        let acc := xorToB2Program p
        acc.numGates ≤ p.cost xorBasisBinaryCost ∧
        (∀ (x : BitString n) (j : Fin g),
          (acc.wireMap j).evalWith acc.prog x = p.eval xorBasisInterpretation x j) ∧
        (∀ j : Fin g, (acc.wireMap j).depthWith acc.prog ≤ p.depthsWith xorBasisBinaryCost j) := by
      intro g p
      induction p with
      | empty => exact ⟨le_rfl, fun _ j ↦ j.elim0, fun j ↦ j.elim0⟩
      | @gate k p line ih =>
        rcases ih with ⟨hcnt, hev, hdep⟩
        dsimp only [xorToB2Program]
        set acc₀ := xorToB2Program p
        have hw_ev : ∀ (x : BitString n) (w : Wire n k),
            (b2MapWire acc₀ w).evalWith acc₀.prog x =
              Wire.elim x (p.eval xorBasisInterpretation x) w := by
          intro x w
          cases w with
          | input i => exact Bool.xor_false (x i)
          | gate j => exact hev x j
        have hw_dep : ∀ (w : Wire n k),
            (b2MapWire acc₀ w).depthWith acc₀.prog ≤ p.wireDepthsWith xorBasisBinaryCost w := by
          intro w
          cases w with
          | input _ => exact le_rfl
          | gate j => exact hdep j
        have hcast_wire : ∀ (line' : Line b2Signature n acc₀.numGates) (j : Fin k),
            (∀ x, ((acc₀.wireMap j).castLE (Nat.le_succ _)).evalWith (acc₀.prog.gate line') x =
              (acc₀.wireMap j).evalWith acc₀.prog x) ∧
            ((acc₀.wireMap j).castLE (Nat.le_succ _)).depthWith (acc₀.prog.gate line') =
              (acc₀.wireMap j).depthWith acc₀.prog := by
          intro line' j
          cases acc₀.wireMap j with
          | constVal _ => exact ⟨fun _ ↦ rfl, rfl⟩
          | wire wj nj =>
            cases wj with
            | input _ => exact ⟨fun _ ↦ rfl, rfl⟩
            | gate g₀ =>
              refine ⟨fun x ↦ ?_, ?_⟩
              · dsimp only [SignValXor.castLE, wireCastLEXor, SignValXor.evalWith, Program.trace,
                  Wire.elim]
                exact congrArg (xor · nj)
                  (Program.eval_gate_castSucc acc₀.prog line' b2Interpretation x g₀)
              · dsimp only [SignValXor.castLE, wireCastLEXor, SignValXor.depthWith,
                  Program.wireDepths, Wire.elim]
                exact program_depths_gate_castSucc_xor acc₀.prog line' g₀
        rcases line with ⟨op, w⟩
        cases op with
        | const b =>
          simp only [Program.cost_gate, xorBasisBinaryCost_const, Nat.add_zero]
          refine ⟨hcnt, fun x j ↦ ?_, fun j ↦ ?_⟩
          · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
            · simp only [Fin.lastCases_last, Program.eval_gate_last]; rfl
            · simp only [Fin.lastCases_castSucc, Program.eval_gate_castSucc]; exact hev x j₀
          · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
            · simp only [Fin.lastCases_last, SignValXor.depthWith, Nat.zero_le]
            · simp only [Fin.lastCases_castSucc, Program.depthsWith_gate_castSucc]; exact hdep j₀
        | not =>
          simp only [Program.cost_gate, xorBasisBinaryCost_not, Nat.add_zero]
          refine ⟨hcnt, fun x j ↦ ?_, fun j ↦ ?_⟩
          · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
            · simp only [Fin.lastCases_last, Program.eval_gate_last, SignValXor.evalWith_negate,
                hw_ev]; rfl
            · simp only [Fin.lastCases_castSucc, Program.eval_gate_castSucc]; exact hev x j₀
          · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
            · simp only [Fin.lastCases_last, Program.depthsWith_gate_last,
                SignValXor.depthWith_negate]
              have hln : (⟨XorBasisOp.not, w⟩ : Line xorBasisSignature n k).depthWith
                  xorBasisBinaryCost (p.wireDepthsWith xorBasisBinaryCost) =
                  p.wireDepthsWith xorBasisBinaryCost (w 0) := by
                rw [Line.depthWith_eq_sup]
                simp only [xorBasisBinaryCost_not, Nat.add_zero]
                exact le_antisymm
                  (Finset.sup_le fun a _ ↦ by
                    have ha : a = 0 := Subsingleton.elim a 0; subst ha; exact le_rfl)
                  (Finset.le_sup (f := fun a : Fin 1 ↦ p.wireDepthsWith xorBasisBinaryCost (w a))
                    (Finset.mem_univ (0 : Fin 1)))
              rw [hln]; exact hw_dep (w 0)
            · simp only [Fin.lastCases_castSucc, Program.depthsWith_gate_castSucc]; exact hdep j₀
        | and =>
          simp only [Program.cost_gate, xorBasisBinaryCost_and]
          have hem : let acc1 := b2EmitAnd acc₀ (b2MapWire acc₀ (w 0)) (b2MapWire acc₀ (w 1))
              acc1.numGates ≤ acc₀.numGates + 1 ∧
              (∀ (x : BitString n) (j : Fin k),
                (acc1.wireMap j.castSucc).evalWith acc1.prog x =
                  (acc₀.wireMap j).evalWith acc₀.prog x) ∧
              (∀ x : BitString n,
                (acc1.wireMap (Fin.last k)).evalWith acc1.prog x =
                  ((b2MapWire acc₀ (w 0)).evalWith acc₀.prog x &&
                   (b2MapWire acc₀ (w 1)).evalWith acc₀.prog x)) ∧
              (∀ j : Fin k, (acc1.wireMap j.castSucc).depthWith acc1.prog =
                (acc₀.wireMap j).depthWith acc₀.prog) ∧
              (acc1.wireMap (Fin.last k)).depthWith acc1.prog ≤
                max ((b2MapWire acc₀ (w 0)).depthWith acc₀.prog)
                  ((b2MapWire acc₀ (w 1)).depthWith acc₀.prog) + 1 := by
            generalize hu : b2MapWire acc₀ (w 0) = u
            generalize hv : b2MapWire acc₀ (w 1) = v
            cases u with
            | constVal b =>
              dsimp only [b2EmitAnd]
              refine ⟨Nat.le_succ _, fun _ _ ↦ by simp only [Fin.lastCases_castSucc], fun x ↦ ?_,
                fun _ ↦ by simp only [Fin.lastCases_castSucc], ?_⟩
              · simp only [Fin.lastCases_last]; cases b <;> simp [SignValXor.evalWith]
              · simp only [Fin.lastCases_last]
                cases b
                · exact Nat.zero_le _
                · exact Nat.le_succ_of_le (le_max_right _ _)
            | wire wu nu =>
              cases v with
              | constVal b =>
                dsimp only [b2EmitAnd]
                refine ⟨Nat.le_succ _, fun _ _ ↦ by simp only [Fin.lastCases_castSucc], fun x ↦ ?_,
                  fun _ ↦ by simp only [Fin.lastCases_castSucc], ?_⟩
                · simp only [Fin.lastCases_last]; cases b <;> simp [SignValXor.evalWith]
                · simp only [Fin.lastCases_last]
                  cases b
                  · exact Nat.zero_le _
                  · exact Nat.le_succ_of_le (le_max_left _ _)
              | wire wv nv =>
                dsimp only [b2EmitAnd]
                refine ⟨le_rfl,
                  fun x j ↦ by simp only [Fin.lastCases_castSucc]; exact (hcast_wire _ j).1 x,
                  fun x ↦ ?_,
                  fun j ↦ by simp only [Fin.lastCases_castSucc]; exact (hcast_wire _ j).2, ?_⟩
                · simp only [Fin.lastCases_last, SignValXor.evalWith, Bool.xor_false]
                  change (acc₀.prog.gate _).eval b2Interpretation x (Fin.last acc₀.numGates) = _
                  rw [Program.eval_gate_last]
                  simp only [Line.eval, b2Interpretation_eval, Function.comp_apply, signedAndB2Op,
                    Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero, Program.trace]
                  cases Wire.elim x (acc₀.prog.eval b2Interpretation x) wu <;>
                    cases Wire.elim x (acc₀.prog.eval b2Interpretation x) wv <;>
                    cases nu <;> cases nv <;> rfl
                · simp only [Fin.lastCases_last, SignValXor.depthWith, Program.wireDepths,
                    Wire.elim]
                  rw [program_depths_gate_last_xor, line_depth_b2_xor]
                  exact le_rfl
          rcases hem with ⟨hc, hev_old, hev_last, hdp_old, hdp_last⟩
          refine ⟨by omega, fun x j ↦ ?_, fun j ↦ ?_⟩
          · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
            · rw [Program.eval_gate_last, hev_last, hw_ev, hw_ev]; rfl
            · rw [Program.eval_gate_castSucc, hev_old]; exact hev x j₀
          · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
            · rw [Program.depthsWith_gate_last, Line.depthWith_eq_sup, xorBasisBinaryCost_and,
                fin2_sup_eq_xor]
              exact le_trans hdp_last
                (Nat.add_le_add_right (max_le_max (hw_dep (w 0)) (hw_dep (w 1))) 1)
            · rw [Program.depthsWith_gate_castSucc, hdp_old]; exact hdep j₀
        | xor =>
          simp only [Program.cost_gate, xorBasisBinaryCost_xor]
          have hem : let acc1 := b2EmitXor acc₀ (b2MapWire acc₀ (w 0)) (b2MapWire acc₀ (w 1))
              acc1.numGates ≤ acc₀.numGates + 1 ∧
              (∀ (x : BitString n) (j : Fin k),
                (acc1.wireMap j.castSucc).evalWith acc1.prog x =
                  (acc₀.wireMap j).evalWith acc₀.prog x) ∧
              (∀ x : BitString n,
                (acc1.wireMap (Fin.last k)).evalWith acc1.prog x =
                  xor ((b2MapWire acc₀ (w 0)).evalWith acc₀.prog x)
                    ((b2MapWire acc₀ (w 1)).evalWith acc₀.prog x)) ∧
              (∀ j : Fin k, (acc1.wireMap j.castSucc).depthWith acc1.prog =
                (acc₀.wireMap j).depthWith acc₀.prog) ∧
              (acc1.wireMap (Fin.last k)).depthWith acc1.prog ≤
                max ((b2MapWire acc₀ (w 0)).depthWith acc₀.prog)
                  ((b2MapWire acc₀ (w 1)).depthWith acc₀.prog) + 1 := by
            generalize hu : b2MapWire acc₀ (w 0) = u
            generalize hv : b2MapWire acc₀ (w 1) = v
            cases u with
            | constVal b =>
              dsimp only [b2EmitXor]
              refine ⟨Nat.le_succ _, fun _ _ ↦ by simp only [Fin.lastCases_castSucc], fun x ↦ ?_,
                fun _ ↦ by simp only [Fin.lastCases_castSucc], ?_⟩
              · simp only [Fin.lastCases_last]
                cases b
                · simp [SignValXor.evalWith]
                · simp only [↓reduceIte]
                  rw [SignValXor.evalWith_negate]
                  simp [SignValXor.evalWith]
              · simp only [Fin.lastCases_last]
                cases b
                · exact Nat.le_succ_of_le (le_max_right _ _)
                · simp only [↓reduceIte, SignValXor.depthWith_negate]
                  exact Nat.le_succ_of_le (le_max_right _ _)
            | wire wu nu =>
              cases v with
              | constVal b =>
                dsimp only [b2EmitXor]
                refine ⟨Nat.le_succ _, fun _ _ ↦ by simp only [Fin.lastCases_castSucc], fun x ↦ ?_,
                  fun _ ↦ by simp only [Fin.lastCases_castSucc], ?_⟩
                · simp only [Fin.lastCases_last]
                  cases b <;> cases acc₀.prog.trace b2Interpretation x wu <;> cases nu <;>
                    simp [SignValXor.evalWith]
                · simp only [Fin.lastCases_last]
                  cases b <;> exact Nat.le_succ_of_le (le_max_left _ _)
              | wire wv nv =>
                dsimp only [b2EmitXor]
                refine ⟨le_rfl,
                  fun x j ↦ by simp only [Fin.lastCases_castSucc]; exact (hcast_wire _ j).1 x,
                  fun x ↦ ?_,
                  fun j ↦ by simp only [Fin.lastCases_castSucc]; exact (hcast_wire _ j).2, ?_⟩
                · simp only [Fin.lastCases_last, SignValXor.evalWith, Bool.xor_false]
                  change (acc₀.prog.gate _).eval b2Interpretation x (Fin.last acc₀.numGates) = _
                  rw [Program.eval_gate_last]
                  simp only [Line.eval, b2Interpretation_eval, Function.comp_apply, signedXorB2Op,
                    Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero, Program.trace]
                  cases Wire.elim x (acc₀.prog.eval b2Interpretation x) wu <;>
                    cases Wire.elim x (acc₀.prog.eval b2Interpretation x) wv <;>
                    cases nu <;> cases nv <;> rfl
                · simp only [Fin.lastCases_last, SignValXor.depthWith, Program.wireDepths,
                    Wire.elim]
                  rw [program_depths_gate_last_xor, line_depth_b2_xor]
                  exact le_rfl
          rcases hem with ⟨hc, hev_old, hev_last, hdp_old, hdp_last⟩
          refine ⟨by omega, fun x j ↦ ?_, fun j ↦ ?_⟩
          · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
            · rw [Program.eval_gate_last, hev_last, hw_ev, hw_ev]; rfl
            · rw [Program.eval_gate_castSucc, hev_old]; exact hev x j₀
          · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
            · rw [Program.depthsWith_gate_last, Line.depthWith_eq_sup, xorBasisBinaryCost_xor,
                fin2_sup_eq_xor]
              exact le_trans hdp_last
                (Nat.add_le_add_right (max_le_max (hw_dep (w 0)) (hw_dep (w 1))) 1)
            · rw [Program.depthsWith_gate_castSucc, hdp_old]; exact hdep j₀
    rcases hprog C.program with ⟨hcnt, hev, hdep⟩
    set acc := xorToB2Program C.program
    have hout_ev : ∀ x : BitString n,
        (b2MapWire acc (C.outputs 0)).evalWith acc.prog x = f x := by
      intro x
      rw [← hCev x]
      cases h : C.outputs 0 with
      | input i => simp [b2MapWire, SignValXor.evalWith, Circuit.eval, Program.trace, h]
      | gate j => simpa [b2MapWire, Circuit.eval, Program.trace, h] using hev x j
    have hout_dep : (b2MapWire acc (C.outputs 0)).depthWith acc.prog ≤ d := by
      refine le_trans ?_ hCd
      rw [circuit_depthWith_one_output_xor]
      cases h : C.outputs 0 with
      | input _ => exact le_rfl
      | gate j => exact hdep j
    cases hout : b2MapWire acc (C.outputs 0) with
    | constVal b =>
      exfalso
      apply h_nonconst b
      funext x
      have hx := hout_ev x
      rw [hout] at hx
      exact hx.symm
    | wire w neg =>
      cases w with
      | input i =>
        cases neg with
        | false =>
          refine ⟨{ size := 0, program := .empty, outputs := fun _ ↦ .input i },
            Nat.zero_le _, Nat.zero_le _, fun x ↦ ?_⟩
          have hx := hout_ev x
          rw [hout] at hx
          simpa [Circuit.eval, Program.trace, SignValXor.evalWith] using hx
        | true =>
          exfalso
          apply h_not_negInput i
          funext x
          have hx := hout_ev x
          rw [hout] at hx
          simpa [SignValXor.evalWith, Program.trace] using hx.symm
      | gate g_out =>
        let p_take : Program b2Signature n (g_out.val + 1) :=
          programTakeXor acc.prog (g_out.val + 1) g_out.isLt
        let p_final : Program b2Signature n (g_out.val + 1) :=
          if neg then b2NegLast p_take else p_take
        let B : Circuit b2Signature n 1 :=
          { size := g_out.val + 1
            program := p_final
            outputs := fun _ ↦ .gate (Fin.last g_out.val) }
        refine ⟨B, by change g_out.val + 1 ≤ s; have := g_out.isLt; omega, ?_, fun x ↦ ?_⟩
        · rw [circuit_depth_one_output_xor]
          dsimp only [B, p_final, Program.wireDepths, Wire.elim]
          have hdep_take : p_take.depths (Fin.last g_out.val) = acc.prog.depths g_out :=
            programTakeXor_depths acc.prog (g_out.val + 1) g_out.isLt (Fin.last g_out.val)
          have hdep_out : acc.prog.depths g_out ≤ d := by
            simpa [hout, SignValXor.depthWith, Program.wireDepths] using hout_dep
          cases neg
          · simp only [Bool.false_eq_true, ↓reduceIte, hdep_take]; exact hdep_out
          · simp only [↓reduceIte, b2NegLast_depth, hdep_take]; exact hdep_out
        · have hx := hout_ev x
          rw [hout] at hx
          dsimp only [B, p_final, Circuit.eval, Function.comp_apply, Program.trace, Wire.elim]
          have hev_take : p_take.eval b2Interpretation x (Fin.last g_out.val) =
              acc.prog.eval b2Interpretation x g_out :=
            programTakeXor_eval b2Interpretation x acc.prog (g_out.val + 1) g_out.isLt
              (Fin.last g_out.val)
          cases neg
          · simp only [Bool.false_eq_true, ↓reduceIte, hev_take]
            simpa [SignValXor.evalWith, Program.trace] using hx
          · simp only [↓reduceIte, b2NegLast_eval, hev_take]
            simpa [SignValXor.evalWith, Program.trace] using hx

end Papers.arxiv_2602_17942
