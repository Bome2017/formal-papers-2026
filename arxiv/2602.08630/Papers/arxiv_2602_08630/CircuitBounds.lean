module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonah Brown-Cohen, Geoffrey Irving, Simon
   C. Marshall, Ilan Newman, Georgios Piliouras, Mario Szegedy, "Debate is efficient with your
   time", arXiv:2602.08630, https://arxiv.org/abs/2602.08630. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Computability.Circuit.Boolean.Complexity
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded
public import CslibFrontier.Computability.Complexity.Classes.NP
public import Papers.arxiv_2602_08630.BasicBounds
import CslibFrontier.Computability.Complexity.Classes.Alternation.Game
import CslibFrontier.Computability.Complexity.Classes.Alternation.Savitch
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Circuit Upper Bounds and the Cross-Examination Lemma

Formalization of Sections 3 and 4.1 of arXiv:2602.08630 (*Debate is efficient with your time*):

* **Theorem `thm:depth-upper-bound`** (`dqc_le_depth_add_one`): for any De Morgan circuit `C`
  computing `f`, `dqc f ≤ C.depth + 1`. Also includes formalization-note counterexamples showing
  that the literal wording "over any basis" in `main.tex:316` fails for unbounded fan-in
  (`unbounded_basis_depth_counterexample`) and fan-in-3 bases (`fanIn3_basis_depth_counterexample`).
* **Lemma `lma:cross-examination`** (`dqc_le_clog_size_add_three_of_debate`,
  `dqc_le_logb_size_add_three_of_debate_pow2`): if a `k`-round debate verifier `V` for `f` is
  computed by a fan-in-2 circuit `C`, then `dqc f ≤ Nat.clog 2 C.size + 3` (and
  `dqc f ≤ Real.logb 2 C.size + 3` when `C.size` is a power of 2).
* **Theorem `thm:size-upper-bound`** (`dqc_le_clog_size_add_three`,
  `dqc_le_logb_size_add_three_of_pow2`): `dqc f ≤ Nat.clog 2 C.size + 3` for any fan-in-2 circuit
  `C` computing `f` (the `k = 0` specialization of cross-examination).
* **Corollary `cor:circuit-lower-bounds`**: deriving circuit-size lower bounds (`> 4 * n`,
  `≥ 8 * n` under the Section 3 power-of-2 convention, or `> 8 * n` from `log₂ n + 7`) from DQC
  lower bounds.
-/

public section

namespace Papers.arxiv_2602_08630

open Cslib Cslib.Circuits Cslib.Complexity Turing.MultiTapeTM

/-! ### Section 3.1: Depth Upper Bound (`thm:depth-upper-bound`) -/

private theorem wireDepths_le_of_arg_aux {σ : Signature} {n : ℕ} :
    ∀ {g : ℕ} (p : Program σ n g) (gate : Fin g) (L : Line σ n g), L = p.lines gate →
      ∀ a : Fin (σ.Arity L.op), p.wireDepths (L.wires a) + 1 ≤ p.wireDepths (.gate gate)
  | _, .empty, gate, _, _, _ => Fin.elim0 gate
  | _, .gate p line, gate, L, hL, a => by
      have hcast : ∀ w : Wire n _, (p.gate line).wireDepths w.castSucc = p.wireDepths w := by
        intro w
        cases w <;> simp [Program.wireDepths, Program.depths]
      revert L hL a
      refine Fin.lastCases ?_ (fun prior => ?_) gate
      · intro L hL a
        rw [Program.lines_gate_last] at hL
        subst hL
        rw [show (line.mapWires Wire.Renaming.castSucc.apply).wires a =
            (line.wires a).castSucc from rfl, hcast]
        simp only [Program.wireDepths, Program.depths, Wire.elim_gate, Fin.lastCases_last]
        unfold Line.depth
        have hfold : ∀ (m : ℕ) (f : Fin m → ℕ) (acc : ℕ) (k : Fin m),
            f k ≤ Fin.foldl m (fun d i => max d (f i)) acc := by
          intro m f
          induction m with
          | zero => intro _ k; exact Fin.elim0 k
          | succ m ihm =>
              intro acc k
              rw [Fin.foldl_succ]
              cases k using Fin.cases with
              | zero =>
                  have hge : ∀ (r : ℕ) (h : Fin r → ℕ) (a : ℕ),
                      a ≤ Fin.foldl r (fun d i => max d (h i)) a := by
                    intro r h
                    induction r with
                    | zero => intro _; exact le_rfl
                    | succ r ihr =>
                        intro a
                        rw [Fin.foldl_succ]
                        exact (le_max_left a _).trans (ihr (fun i => h i.succ) (max a (h 0)))
                  exact (le_max_right acc (f 0)).trans (hge m (fun i => f i.succ) (max acc (f 0)))
              | succ k => exact ihm (fun i => f i.succ) _ k
        exact Nat.succ_le_succ (hfold _ (fun i => p.wireDepths (line.wires i)) 0 a)
      · intro L hL a
        rw [Program.lines_gate_castSucc] at hL
        subst hL
        rw [show ((p.lines prior).mapWires Wire.Renaming.castSucc.apply).wires a =
            ((p.lines prior).wires a).castSucc from rfl, hcast]
        simp only [Program.wireDepths, Program.depths, Wire.elim_gate, Fin.lastCases_castSucc]
        exact wireDepths_le_of_arg_aux p prior (p.lines prior) rfl a

private theorem wireDepths_le_of_arg {σ : Signature} {n g : ℕ}
    (p : Program σ n g) (gate : Fin g) (arg : Fin (σ.Arity (p.lines gate).op)) :
    p.wireDepths ((p.lines gate).wires arg) + 1 ≤ p.wireDepths (.gate gate) :=
  wireDepths_le_of_arg_aux p gate (p.lines gate) rfl arg

private theorem outputDepths_le_depth {σ : Signature} {n m : ℕ}
    (c : Circuit σ n m) (j : Fin m) :
    c.outputDepths j ≤ c.depth := by
  unfold Circuit.depth
  have hfold : ∀ (r : ℕ) (f : Fin r → ℕ) (acc : ℕ) (k : Fin r),
      f k ≤ Fin.foldl r (fun d i => max d (f i)) acc := by
    intro r f
    induction r with
    | zero => intro _ k; exact Fin.elim0 k
    | succ r ihr =>
        intro acc k
        rw [Fin.foldl_succ]
        cases k using Fin.cases with
        | zero =>
            have hge : ∀ (s : ℕ) (h : Fin s → ℕ) (a : ℕ),
                a ≤ Fin.foldl s (fun d i => max d (h i)) a := by
              intro s h
              induction s with
              | zero => intro _; exact le_rfl
              | succ s ihs =>
                  intro a
                  rw [Fin.foldl_succ]
                  exact (le_max_left a _).trans (ihs (fun i => h i.succ) (max a (h 0)))
            exact (le_max_right acc (f 0)).trans (hge r (fun i => f i.succ) (max acc (f 0)))
        | succ k => exact ihr (fun i => f i.succ) _ k
  exact hfold m c.outputDepths 0 j

private theorem wireDepths_gate_pos {σ : Signature} {n g : ℕ}
    (p : Program σ n g) (gate : Fin g) :
    0 < p.wireDepths (.gate gate) := by
  induction p with
  | empty => exact Fin.elim0 gate
  | @gate g₀ p line ih =>
      refine Fin.lastCases ?_ (fun prior => ?_) gate
      · simp only [Program.wireDepths, Program.depths, Wire.elim_gate, Fin.lastCases_last]
        exact Nat.succ_pos _
      · simp only [Program.wireDepths, Program.depths, Wire.elim_gate, Fin.lastCases_castSucc]
        exact ih prior

/-- Recursive Karchmer–Wigderson debate verifier for a De Morgan circuit `c` descending from wire
`w` with remaining depth budget `r ≤ d` and polarity flag `flipped`. -/
private def deMorganDepthTree {n : ℕ} (c : Circuit Boolean.signature n 1) (d : ℕ) :
    (r : ℕ) → r ≤ d → Bool → Wire n c.size → DecisionTree (Fin (n + 2 * d)) Bool
  | 0, _, flipped, .input i => .node (inputWire i) (.leaf flipped) (.leaf (!flipped))
  | 0, _, flipped, .gate _ => .leaf flipped
  | r + 1, hr, flipped, .input i => .node (inputWire i) (.leaf flipped) (.leaf (!flipped))
  | r + 1, hr, flipped, .gate g =>
      let line := c.program.lines g
      let j : Fin d := ⟨d - (r + 1), by omega⟩
      match line with
      | ⟨.const b, _⟩ => .leaf (b ^^ flipped)
      | ⟨.not, wires⟩ =>
          deMorganDepthTree c d r (Nat.le_of_succ_le hr) (!flipped) (wires 0)
      | ⟨.and, wires⟩ =>
          let t0 := deMorganDepthTree c d r (Nat.le_of_succ_le hr) flipped (wires 0)
          let t1 := deMorganDepthTree c d r (Nat.le_of_succ_le hr) flipped (wires 1)
          if flipped then .node (prover1Wire j) t0 t1
          else .node (prover0Wire j) t0 t1
      | ⟨.or, wires⟩ =>
          let t0 := deMorganDepthTree c d r (Nat.le_of_succ_le hr) flipped (wires 0)
          let t1 := deMorganDepthTree c d r (Nat.le_of_succ_le hr) flipped (wires 1)
          if flipped then .node (prover0Wire j) t0 t1
          else .node (prover1Wire j) t0 t1

private theorem depth_deMorganDepthTree {n : ℕ} (c : Circuit Boolean.signature n 1) (d : ℕ) :
    ∀ (r : ℕ) (hr : r ≤ d) (flipped : Bool) (w : Wire n c.size),
      (deMorganDepthTree c d r hr flipped w).depth ≤ r + 1
  | 0, _, flipped, .input _ => by simp [deMorganDepthTree]
  | 0, _, flipped, .gate _ => by simp [deMorganDepthTree]
  | r + 1, hr, flipped, .input _ => by simp [deMorganDepthTree]
  | r + 1, hr, flipped, .gate g => by
      simp only [deMorganDepthTree]
      rcases c.program.lines g with ⟨op, wires⟩
      cases op with
      | const b => simp
      | not => exact (depth_deMorganDepthTree c d r _ _ _).trans (Nat.le_succ _)
      | and =>
          cases flipped
          · simp only [Bool.false_eq_true, ↓reduceIte, DecisionTree.depth_node]
            have h0 := depth_deMorganDepthTree c d r (Nat.le_of_succ_le hr) false (wires 0)
            have h1 := depth_deMorganDepthTree c d r (Nat.le_of_succ_le hr) false (wires 1)
            omega
          · simp only [↓reduceIte, DecisionTree.depth_node]
            have h0 := depth_deMorganDepthTree c d r (Nat.le_of_succ_le hr) true (wires 0)
            have h1 := depth_deMorganDepthTree c d r (Nat.le_of_succ_le hr) true (wires 1)
            omega
      | or =>
          cases flipped
          · simp only [Bool.false_eq_true, ↓reduceIte, DecisionTree.depth_node]
            have h0 := depth_deMorganDepthTree c d r (Nat.le_of_succ_le hr) false (wires 0)
            have h1 := depth_deMorganDepthTree c d r (Nat.le_of_succ_le hr) false (wires 1)
            omega
          · simp only [↓reduceIte, DecisionTree.depth_node]
            have h0 := depth_deMorganDepthTree c d r (Nat.le_of_succ_le hr) true (wires 0)
            have h1 := depth_deMorganDepthTree c d r (Nat.le_of_succ_le hr) true (wires 1)
            omega

private theorem alternation_deMorganDepthTree {n : ℕ} (c : Circuit Boolean.signature n 1) (d : ℕ)
    (x : BitString n) :
    ∀ (r : ℕ) (hr : r ≤ d) (flipped : Bool) (w : Wire n c.size)
      (_hw : c.program.wireDepths w ≤ r) (pre : List Bool) (_hpre : pre.length = 2 * (d - r)),
      Alternation false (List.replicate (2 * r) 1) (fun suf =>
        (deMorganDepthTree c d r hr flipped w).eval
          (Fin.append x (listToBitString (2 * d) (pre ++ suf))) = true) ↔
        (c.program.trace Boolean.interpretation x w ^^ flipped) = true
  | 0, hr, flipped, .input i, _, pre, _ => by
      simp only [Nat.mul_zero, List.replicate_zero, alternation_nil, deMorganDepthTree,
        DecisionTree.eval_node, DecisionTree.eval_leaf, fin_append_inputWire,
        Program.trace_input]
      cases x i <;> cases flipped <;> decide
  | 0, _, _, .gate g, hw, _, _ => by
      have hpos := wireDepths_gate_pos c.program g
      omega
  | r + 1, hr, flipped, .input i, _, pre, _ => by
      have hval (suf : List Bool) :
          (deMorganDepthTree c d (r + 1) hr flipped (.input i)).eval
            (Fin.append x (listToBitString (2 * d) (pre ++ suf))) =
            (x i ^^ flipped) := by
        simp only [deMorganDepthTree, DecisionTree.eval_node, DecisionTree.eval_leaf,
          fin_append_inputWire]
        cases x i <;> cases flipped <;> rfl
      simp only [hval, alternation_const, Program.trace_input]
  | r + 1, hr, flipped, .gate g, hw, pre, hpre => by
      have hstep : ∀ (R : List Bool → Prop),
          Alternation false (List.replicate (2 * (r + 1)) 1) R ↔
            ∀ a : Bool, ∃ b : Bool,
              Alternation false (List.replicate (2 * r) 1)
                (fun suf => R (a :: b :: suf)) := fun R => by
        rw [show 2 * (r + 1) = 2 * r + 1 + 1 by ring, List.replicate_succ,
          alternation_false_one_cons]
        simp only [List.replicate_succ, alternation_true_one_cons]
      have hpre_succ (a b : Bool) : (pre ++ [a, b]).length = 2 * (d - r) := by
        rw [List.length_append, hpre]; simp; omega
      have hget0 (a b : Bool) (suf : List Bool) :
          Fin.append x (listToBitString (2 * d) (pre ++ a :: b :: suf))
            (prover0Wire ⟨d - (r + 1), by omega⟩) = a := by
        rw [fin_append_prover0Wire, listToBitString_eq, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by dsimp only; omega)]
        simp [hpre]
      have hget1 (a b : Bool) (suf : List Bool) :
          Fin.append x (listToBitString (2 * d) (pre ++ a :: b :: suf))
            (prover1Wire ⟨d - (r + 1), by omega⟩) = b := by
        rw [fin_append_prover1Wire, listToBitString_eq, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by dsimp only; omega)]
        have hidx : 2 * (d - (r + 1)) + 1 - pre.length = 1 := by omega
        simp [hidx]
      have hgate_eval : c.program.trace Boolean.interpretation x (.gate g) =
          (c.program.lines g).eval Boolean.interpretation x
            (c.program.eval Boolean.interpretation x) :=
        (c.program.lines_eval Boolean.interpretation x g).symm
      rw [hgate_eval, Line.eval]
      simp only [deMorganDepthTree]
      have harg_le (arg : Fin (Boolean.signature.Arity (c.program.lines g).op)) :
          c.program.wireDepths ((c.program.lines g).wires arg) ≤ r := by
        have := wireDepths_le_of_arg c.program g arg
        omega
      rcases hline : c.program.lines g with ⟨op, wires⟩
      rw [hline] at harg_le
      cases op with
      | const b =>
          simp only [alternation_const, DecisionTree.eval_leaf]
          rfl
      | not =>
          have hw0 : c.program.wireDepths (wires 0) ≤ r := harg_le 0
          rw [hstep]
          have hinner (a b : Bool) :
              Alternation false (List.replicate (2 * r) 1) (fun suf =>
                (deMorganDepthTree c d r (Nat.le_of_succ_le hr) (!flipped) (wires 0)).eval
                  (Fin.append x (listToBitString (2 * d) (pre ++ a :: b :: suf))) = true) ↔
                (c.program.trace Boolean.interpretation x (wires 0) ^^ !flipped) = true := by
            have heq : (fun suf =>
                (deMorganDepthTree c d r (Nat.le_of_succ_le hr) (!flipped) (wires 0)).eval
                  (Fin.append x (listToBitString (2 * d) (pre ++ a :: b :: suf))) = true) =
                (fun suf =>
                (deMorganDepthTree c d r (Nat.le_of_succ_le hr) (!flipped) (wires 0)).eval
                  (Fin.append x (listToBitString (2 * d) ((pre ++ [a, b]) ++ suf))) = true) :=
              funext fun suf => by simp
            rw [heq]
            exact alternation_deMorganDepthTree c d x r (Nat.le_of_succ_le hr) (!flipped)
              (wires 0) hw0 (pre ++ [a, b]) (hpre_succ a b)
          simp only [hinner]
          change (∀ _ : Bool, ∃ _ : Bool,
            (c.program.trace Boolean.interpretation x (wires 0) ^^ !flipped) = true) ↔
            (!(c.program.trace Boolean.interpretation x (wires 0)) ^^ flipped) = true
          have hxor : ∀ u : Bool, (u ^^ !flipped) = (!u ^^ flipped) := fun u => by
            cases u <;> cases flipped <;> rfl
          rw [hxor]
          exact ⟨fun h => (h false).choose_spec, fun h _ => ⟨false, h⟩⟩
      | and =>
          have hw0 : c.program.wireDepths (wires 0) ≤ r := harg_le 0
          have hw1 : c.program.wireDepths (wires 1) ≤ r := harg_le 1
          change Alternation false (List.replicate (2 * (r + 1)) 1) _ ↔
            ((c.program.trace Boolean.interpretation x (wires 0) &&
              c.program.trace Boolean.interpretation x (wires 1)) ^^ flipped) = true
          rw [hstep]
          have hih0 (a b : Bool) :
              Alternation false (List.replicate (2 * r) 1) (fun suf =>
                (deMorganDepthTree c d r (Nat.le_of_succ_le hr) flipped (wires 0)).eval
                  (Fin.append x (listToBitString (2 * d) (pre ++ a :: b :: suf))) = true) ↔
                (c.program.trace Boolean.interpretation x (wires 0) ^^ flipped) = true := by
            have heq : (fun suf =>
                (deMorganDepthTree c d r (Nat.le_of_succ_le hr) flipped (wires 0)).eval
                  (Fin.append x (listToBitString (2 * d) (pre ++ a :: b :: suf))) = true) =
                (fun suf =>
                (deMorganDepthTree c d r (Nat.le_of_succ_le hr) flipped (wires 0)).eval
                  (Fin.append x (listToBitString (2 * d) ((pre ++ [a, b]) ++ suf))) = true) :=
              funext fun suf => by simp
            rw [heq]
            exact alternation_deMorganDepthTree c d x r (Nat.le_of_succ_le hr) flipped
              (wires 0) hw0 (pre ++ [a, b]) (hpre_succ a b)
          have hih1 (a b : Bool) :
              Alternation false (List.replicate (2 * r) 1) (fun suf =>
                (deMorganDepthTree c d r (Nat.le_of_succ_le hr) flipped (wires 1)).eval
                  (Fin.append x (listToBitString (2 * d) (pre ++ a :: b :: suf))) = true) ↔
                (c.program.trace Boolean.interpretation x (wires 1) ^^ flipped) = true := by
            have heq : (fun suf =>
                (deMorganDepthTree c d r (Nat.le_of_succ_le hr) flipped (wires 1)).eval
                  (Fin.append x (listToBitString (2 * d) (pre ++ a :: b :: suf))) = true) =
                (fun suf =>
                (deMorganDepthTree c d r (Nat.le_of_succ_le hr) flipped (wires 1)).eval
                  (Fin.append x (listToBitString (2 * d) ((pre ++ [a, b]) ++ suf))) = true) :=
              funext fun suf => by simp
            rw [heq]
            exact alternation_deMorganDepthTree c d x r (Nat.le_of_succ_le hr) flipped
              (wires 1) hw1 (pre ++ [a, b]) (hpre_succ a b)
          cases flipped
          · simp only [Bool.false_eq_true, ↓reduceIte, DecisionTree.eval_node, hget0,
              Bool.xor_false]
            constructor
            · intro h
              have hfalse := (h false).choose_spec
              have htrue := (h true).choose_spec
              simp only [Bool.cond_false] at hfalse
              simp only [Bool.cond_true] at htrue
              rw [hih0] at hfalse
              rw [hih1] at htrue
              simp only [Bool.xor_false] at hfalse htrue
              simp [hfalse, htrue]
            · intro h a
              simp only [Bool.and_eq_true] at h
              refine ⟨false, ?_⟩
              cases a
              · simp only [Bool.cond_false]; rw [hih0]; simp [h.1]
              · simp only [Bool.cond_true]; rw [hih1]; simp [h.2]
          · simp only [↓reduceIte, DecisionTree.eval_node, hget1, Bool.xor_true]
            constructor
            · intro h
              obtain ⟨b, hb⟩ := h false
              cases b
              · simp only [Bool.cond_false] at hb
                rw [hih0] at hb
                simp only [Bool.xor_true, Bool.not_eq_true'] at hb
                simp [hb]
              · simp only [Bool.cond_true] at hb
                rw [hih1] at hb
                simp only [Bool.xor_true, Bool.not_eq_true'] at hb
                simp [hb]
            · intro h a
              simp only [Bool.not_eq_true', Bool.and_eq_false_iff] at h
              rcases h with h0 | h1
              · refine ⟨false, ?_⟩
                simp only [Bool.cond_false]; rw [hih0]; simp [h0]
              · refine ⟨true, ?_⟩
                simp only [Bool.cond_true]; rw [hih1]; simp [h1]
      | or =>
          have hw0 : c.program.wireDepths (wires 0) ≤ r := harg_le 0
          have hw1 : c.program.wireDepths (wires 1) ≤ r := harg_le 1
          change Alternation false (List.replicate (2 * (r + 1)) 1) _ ↔
            ((c.program.trace Boolean.interpretation x (wires 0) ||
              c.program.trace Boolean.interpretation x (wires 1)) ^^ flipped) = true
          rw [hstep]
          have hih0 (a b : Bool) :
              Alternation false (List.replicate (2 * r) 1) (fun suf =>
                (deMorganDepthTree c d r (Nat.le_of_succ_le hr) flipped (wires 0)).eval
                  (Fin.append x (listToBitString (2 * d) (pre ++ a :: b :: suf))) = true) ↔
                (c.program.trace Boolean.interpretation x (wires 0) ^^ flipped) = true := by
            have heq : (fun suf =>
                (deMorganDepthTree c d r (Nat.le_of_succ_le hr) flipped (wires 0)).eval
                  (Fin.append x (listToBitString (2 * d) (pre ++ a :: b :: suf))) = true) =
                (fun suf =>
                (deMorganDepthTree c d r (Nat.le_of_succ_le hr) flipped (wires 0)).eval
                  (Fin.append x (listToBitString (2 * d) ((pre ++ [a, b]) ++ suf))) = true) :=
              funext fun suf => by simp
            rw [heq]
            exact alternation_deMorganDepthTree c d x r (Nat.le_of_succ_le hr) flipped
              (wires 0) hw0 (pre ++ [a, b]) (hpre_succ a b)
          have hih1 (a b : Bool) :
              Alternation false (List.replicate (2 * r) 1) (fun suf =>
                (deMorganDepthTree c d r (Nat.le_of_succ_le hr) flipped (wires 1)).eval
                  (Fin.append x (listToBitString (2 * d) (pre ++ a :: b :: suf))) = true) ↔
                (c.program.trace Boolean.interpretation x (wires 1) ^^ flipped) = true := by
            have heq : (fun suf =>
                (deMorganDepthTree c d r (Nat.le_of_succ_le hr) flipped (wires 1)).eval
                  (Fin.append x (listToBitString (2 * d) (pre ++ a :: b :: suf))) = true) =
                (fun suf =>
                (deMorganDepthTree c d r (Nat.le_of_succ_le hr) flipped (wires 1)).eval
                  (Fin.append x (listToBitString (2 * d) ((pre ++ [a, b]) ++ suf))) = true) :=
              funext fun suf => by simp
            rw [heq]
            exact alternation_deMorganDepthTree c d x r (Nat.le_of_succ_le hr) flipped
              (wires 1) hw1 (pre ++ [a, b]) (hpre_succ a b)
          cases flipped
          · simp only [Bool.false_eq_true, ↓reduceIte, DecisionTree.eval_node, hget1,
              Bool.xor_false]
            constructor
            · intro h
              obtain ⟨b, hb⟩ := h false
              cases b
              · simp only [Bool.cond_false] at hb
                rw [hih0] at hb
                simp only [Bool.xor_false] at hb
                simp [hb]
              · simp only [Bool.cond_true] at hb
                rw [hih1] at hb
                simp only [Bool.xor_false] at hb
                simp [hb]
            · intro h a
              simp only [Bool.or_eq_true] at h
              rcases h with h0 | h1
              · refine ⟨false, ?_⟩
                simp only [Bool.cond_false]; rw [hih0]; simp [h0]
              · refine ⟨true, ?_⟩
                simp only [Bool.cond_true]; rw [hih1]; simp [h1]
          · simp only [↓reduceIte, DecisionTree.eval_node, hget0, Bool.xor_true]
            constructor
            · intro h
              have hfalse := (h false).choose_spec
              have htrue := (h true).choose_spec
              simp only [Bool.cond_false] at hfalse
              simp only [Bool.cond_true] at htrue
              rw [hih0] at hfalse
              rw [hih1] at htrue
              simp only [Bool.xor_true, Bool.not_eq_true'] at hfalse htrue
              simp [hfalse, htrue]
            · intro h a
              simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at h
              refine ⟨false, ?_⟩
              cases a
              · simp only [Bool.cond_false]; rw [hih0]; simp [h.1]
              · simp only [Bool.cond_true]; rw [hih1]; simp [h.2]

/-- **Theorem `thm:depth-upper-bound`** (`main.tex:316-321`, over the De Morgan basis of Section 3,
`main.tex:310`): for any fan-in-2 De Morgan circuit `c` computing `f`,
`dqc f ≤ c.depth + 1`. -/
theorem dqc_le_depth_add_one {n : ℕ} {f : BooleanFunction n}
    (c : Circuit Boolean.signature n 1) (hc : c.Computes Boolean.interpretation (single f)) :
    dqc f ≤ c.depth + 1 := by
  let M := deMorganDepthTree c c.depth c.depth le_rfl false (c.outputs 0)
  refine dqc_le_of_valid (k := c.depth)
    (isValidDebate_of_verifierAccepts M
      (depth_deMorganDepthTree c c.depth c.depth le_rfl false _) ?_)
  intro x
  rw [verifierAccepts_iff]
  have hout : c.program.wireDepths (c.outputs 0) ≤ c.depth := outputDepths_le_depth c 0
  have hiff := alternation_deMorganDepthTree c c.depth x c.depth le_rfl false (c.outputs 0) hout
    [] (by simp)
  have heval : c.program.trace Boolean.interpretation x (c.outputs 0) = f x :=
    congrFun (hc x) 0
  simpa only [List.nil_append, Bool.xor_false, heval] using hiff.symm

/-! ### Formalization Note counterexamples to "over any basis" in `thm:depth-upper-bound` -/

/-- Counterexample 1 to the literal wording "over any basis" in `thm:depth-upper-bound`
(`main.tex:316`): over the unbounded fan-in Boolean basis `Cslib.Circuits.Boolean.Unbounded`,
the 4-input conjunction has a depth-1 circuit, yet `dqc > 1 + 1 = 2`. -/
theorem unbounded_basis_depth_counterexample :
    ∃ (f : BooleanFunction 4) (c : Circuit Boolean.Unbounded.signature 4 1),
      c.Computes Boolean.Unbounded.interpretation (single f) ∧ c.depth + 1 < dqc f := by
  let f : BooleanFunction 4 := fun x => x 0 && x 1 && x 2 && x 3
  let line : Line Boolean.Unbounded.signature 4 0 :=
    ⟨.and 4, fun i => .input i⟩
  let c : Circuit Boolean.Unbounded.signature 4 1 :=
    ⟨.gate .empty line, fun _ => .gate 0⟩
  have hc : c.Computes Boolean.Unbounded.interpretation (single f) := by
    intro x
    funext j
    fin_cases j
    change Boolean.Unbounded.interpretation (.and 4) x = f x
    rw [Bool.eq_iff_iff]
    simp only [Boolean.Unbounded.interpretation, f, decide_eq_true_iff, Fin.forall_fin_succ,
      Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, IsEmpty.forall_iff, and_true,
      Bool.and_eq_true, and_assoc]
    rfl
  have hdepth : c.depth = 1 := rfl
  have hdep : DependsOnAll f := dependsOnAll_iff.mpr fun i => dependsOnCoord_iff.mpr <| by
    refine ⟨fun _ => true, ?_⟩
    fin_cases i <;> decide
  have hlb := lt_two_pow_dqc_of_dependsOnAll hdep
  have h3 : 3 ≤ dqc f := by
    by_contra hlt
    have hle : dqc f ≤ 2 := by omega
    have : 2 ^ dqc f ≤ 2 ^ 2 := Nat.pow_le_pow_right Nat.two_pos hle
    omega
  exact ⟨f, c, hc, by omega⟩

/-- A minimal fan-in-3 Boolean signature with a single ternary AND gate, used to show that
`dqc f ≤ depth(C) + 1` fails even for bounded fan-in `> 2`. -/
inductive TernaryAndOp where
  | and3
  deriving DecidableEq

/-- Signature with a single fan-in-3 AND operation. -/
abbrev ternaryAndSig : Signature where
  Op := TernaryAndOp
  Arity | .and3 => 3

/-- Boolean interpretation of `ternaryAndSig`. -/
def ternaryAndInterp : Interpretation ternaryAndSig Bool
  | .and3, x => x 0 && x 1 && x 2

/-- Counterexample 2 to "over any basis" in `thm:depth-upper-bound` (`main.tex:316`): even over a
bounded fan-in-3 basis (`ternaryAndSig`), the 9-input conjunction has a depth-2 circuit, yet
`dqc > 2 + 1 = 3`. -/
theorem fanIn3_basis_depth_counterexample :
    ∃ (f : BooleanFunction 9) (c : Circuit ternaryAndSig 9 1),
      c.Computes ternaryAndInterp (single f) ∧ c.depth + 1 < dqc f := by
  let f : BooleanFunction 9 := fun x =>
    (x 0 && x 1 && x 2) && (x 3 && x 4 && x 5) && (x 6 && x 7 && x 8)
  let l0 : Line ternaryAndSig 9 0 := ⟨.and3, ![.input 0, .input 1, .input 2]⟩
  let l1 : Line ternaryAndSig 9 1 := ⟨.and3, ![.input 3, .input 4, .input 5]⟩
  let l2 : Line ternaryAndSig 9 2 := ⟨.and3, ![.input 6, .input 7, .input 8]⟩
  let l3 : Line ternaryAndSig 9 3 := ⟨.and3, ![.gate 0, .gate 1, .gate 2]⟩
  let prog : Program ternaryAndSig 9 4 :=
    (((Program.empty.gate l0).gate l1).gate l2).gate l3
  let c : Circuit ternaryAndSig 9 1 := ⟨prog, fun _ => .gate 3⟩
  have hc : c.Computes ternaryAndInterp (single f) := by
    intro x
    funext j
    fin_cases j
    rfl
  have hdepth : c.depth = 2 := rfl
  have hdep : DependsOnAll f := dependsOnAll_iff.mpr fun i => dependsOnCoord_iff.mpr <| by
    refine ⟨fun _ => true, ?_⟩
    fin_cases i <;> decide
  have hlb := lt_two_pow_dqc_of_dependsOnAll hdep
  have h4 : 4 ≤ dqc f := by
    by_contra hlt
    have hle : dqc f ≤ 3 := by omega
    have : 2 ^ dqc f ≤ 2 ^ 3 := Nat.pow_le_pow_right Nat.two_pos hle
    omega
  exact ⟨f, c, hc, by omega⟩

/-! ### Section 4.1: Cross-Examination Lemma (`lma:cross-examination`) and Size Upper Bound -/

/-- Read `b` Boolean wires as a `b`-bit little-endian natural number `< 2 ^ b`, then continue with
`cont`. -/
private def readBitsTree {ι : Type*} :
    (b : ℕ) → (Fin b → ι) → (ℕ → DecisionTree ι Bool) → DecisionTree ι Bool
  | 0, _, cont => cont 0
  | b + 1, wires, cont =>
      .node (wires 0)
        (readBitsTree b (fun i => wires i.succ) (fun v => cont (2 * v)))
        (readBitsTree b (fun i => wires i.succ) (fun v => cont (2 * v + 1)))

private def bitsToNat : {b : ℕ} → BitString b → ℕ
  | 0, _ => 0
  | b + 1, v => 2 * bitsToNat (fun i : Fin b => v i.succ) + (v 0).toNat

private theorem bitsToNat_lt : ∀ {b : ℕ} (v : BitString b), bitsToNat v < 2 ^ b
  | 0, _ => Nat.zero_lt_one
  | b + 1, v => by
      have ih := bitsToNat_lt (fun i : Fin b => v i.succ)
      simp only [bitsToNat, pow_succ]
      cases v 0 <;> simp <;> omega

private theorem exists_bitsToNat_eq : ∀ {b m : ℕ}, m < 2 ^ b → ∃ v : BitString b, bitsToNat v = m
  | 0, m, hm => ⟨Fin.elim0, by simp [bitsToNat]; omega⟩
  | b + 1, m, hm => by
      have hdiv : m / 2 < 2 ^ b := by
        rw [pow_succ] at hm; omega
      obtain ⟨v, hv⟩ := exists_bitsToNat_eq hdiv
      refine ⟨Fin.cons (decide (m % 2 = 1)) v, ?_⟩
      simp only [bitsToNat, Fin.cons_zero, Fin.cons_succ, hv]
      by_cases hmod : m % 2 = 1
      · simp [hmod]; omega
      · simp [hmod]; omega

private theorem eval_readBitsTree {ι : Type*} :
    ∀ (b : ℕ) (wires : Fin b → ι) (cont : ℕ → DecisionTree ι Bool) (z : ι → Bool),
      (readBitsTree b wires cont).eval z = (cont (bitsToNat (z ∘ wires))).eval z
  | 0, _, _, _ => rfl
  | b + 1, wires, cont, z => by
      simp only [readBitsTree, DecisionTree.eval_node, bitsToNat, Function.comp_apply]
      cases hz : z (wires 0)
      · simp only [Bool.cond_false, Bool.toNat_false, Nat.add_zero]
        exact eval_readBitsTree b (fun i => wires i.succ) (fun v => cont (2 * v)) z
      · simp only [Bool.cond_true, Bool.toNat_true]
        exact eval_readBitsTree b (fun i => wires i.succ) (fun v => cont (2 * v + 1)) z

private theorem depth_readBitsTree_le {ι : Type*} :
    ∀ (b : ℕ) (wires : Fin b → ι) (cont : ℕ → DecisionTree ι Bool) {D : ℕ},
      (∀ v, (cont v).depth ≤ D) → (readBitsTree b wires cont).depth ≤ b + D
  | 0, _, cont, _, hD => by simpa [readBitsTree] using hD 0
  | b + 1, wires, cont, D, hD => by
      simp only [readBitsTree, DecisionTree.depth_node]
      have h0 := depth_readBitsTree_le b (fun i => wires i.succ) (fun v => cont (2 * v))
        (fun v => hD (2 * v))
      have h1 := depth_readBitsTree_le b (fun i => wires i.succ) (fun v => cont (2 * v + 1))
        (fun v => hD (2 * v + 1))
      omega

/-- Read `a` wires and apply `cont` to the resulting `Fin a → Bool` tuple. -/
private def readTupleTree {ι : Type*} :
    (a : ℕ) → (Fin a → ι) → ((Fin a → Bool) → Bool) → DecisionTree ι Bool
  | 0, _, cont => .leaf (cont Fin.elim0)
  | a + 1, wires, cont =>
      .node (wires 0)
        (readTupleTree a (fun i => wires i.succ) (fun v => cont (Fin.cons false v)))
        (readTupleTree a (fun i => wires i.succ) (fun v => cont (Fin.cons true v)))

private theorem eval_readTupleTree {ι : Type*} :
    ∀ (a : ℕ) (wires : Fin a → ι) (cont : (Fin a → Bool) → Bool) (z : ι → Bool),
      (readTupleTree a wires cont).eval z = cont (z ∘ wires)
  | 0, wires, cont, z => by
      simp only [readTupleTree, DecisionTree.eval_leaf]
      exact congrArg cont (Subsingleton.elim _ _)
  | a + 1, wires, cont, z => by
      simp only [readTupleTree, DecisionTree.eval_node]
      have hcons (b : Bool) (hz : z (wires 0) = b) :
          Fin.cons b (z ∘ fun i : Fin a => wires i.succ) = z ∘ wires := by
        funext i
        cases i using Fin.cases with
        | zero => simpa using hz.symm
        | succ i => rfl
      cases hz : z (wires 0)
      · simp only [Bool.cond_false]
        rw [eval_readTupleTree, hcons false hz]
      · simp only [Bool.cond_true]
        rw [eval_readTupleTree, hcons true hz]

private theorem depth_readTupleTree {ι : Type*} :
    ∀ (a : ℕ) (wires : Fin a → ι) (cont : (Fin a → Bool) → Bool),
      (readTupleTree a wires cont).depth = a
  | 0, _, _ => rfl
  | a + 1, wires, cont => by
      simp only [readTupleTree, DecisionTree.depth_node, depth_readTupleTree, max_self]

/-- Extract Prover 0's `m` bits (even positions) from a `(2 * m)`-bit block. -/
private def evenBlockBits (m : ℕ) (w : List Bool) : BitString m :=
  fun i => w.getD (2 * i.val) false

/-- Extract Prover 1's `b` bits (odd positions) from a `(2 * b)`-bit block. -/
private def oddBlockBits (b : ℕ) (w : List Bool) : BitString b :=
  fun i => w.getD (2 * i.val + 1) false

/-- A block of `m` rounds where only Prover 0's bits matter acts as `∀ γ : BitString m`. -/
private theorem alternation_false_evenBlock :
    ∀ (m : ℕ) (tail : List ℕ) (Q : BitString m → List Bool → Prop),
      Alternation false (List.replicate (2 * m) 1 ++ tail)
          (fun w => Q (evenBlockBits m w) (w.drop (2 * m))) ↔
        ∀ γ : BitString m, Alternation false tail (Q γ)
  | 0, tail, Q => by
      simp only [Nat.mul_zero, List.replicate_zero, List.nil_append, List.drop_zero]
      constructor
      · intro h γ
        exact alternation_congr (fun w => by rw [Subsingleton.elim γ (evenBlockBits 0 w)]) |>.mp h
      · intro h
        exact alternation_congr (fun w => by rw [Subsingleton.elim (evenBlockBits 0 w) Fin.elim0])
          |>.mpr (h Fin.elim0)
  | m + 1, tail, Q => by
      have hrep : List.replicate (2 * (m + 1)) 1 = 1 :: 1 :: List.replicate (2 * m) 1 := by
        rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, List.replicate_succ, List.replicate_succ]
      rw [hrep, List.cons_append, List.cons_append, alternation_false_one_cons]
      simp only [alternation_true_one_cons]
      have hstep (a b : Bool) :
          Alternation false (List.replicate (2 * m) 1 ++ tail)
              (fun v =>
                Q (evenBlockBits (m + 1) (a :: b :: v)) ((a :: b :: v).drop (2 * (m + 1)))) ↔
            ∀ γ' : BitString m, Alternation false tail (Q (Fin.cons a γ')) := by
        have hcongr (v : List Bool) :
            Q (evenBlockBits (m + 1) (a :: b :: v)) ((a :: b :: v).drop (2 * (m + 1))) ↔
              Q (Fin.cons a (evenBlockBits m v)) (v.drop (2 * m)) := by
          have hev : evenBlockBits (m + 1) (a :: b :: v) = Fin.cons a (evenBlockBits m v) := by
            funext i
            cases i using Fin.cases with
            | zero => rfl
            | succ i =>
                simp only [evenBlockBits, Fin.val_succ, Fin.cons_succ,
                  show 2 * (i.val + 1) = (2 * i.val) + 1 + 1 by ring, List.getD_cons_succ]
          have hdrop : (a :: b :: v).drop (2 * (m + 1)) = v.drop (2 * m) := by
            rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, List.drop_succ_cons, List.drop_succ_cons]
          rw [hev, hdrop]
        rw [alternation_congr hcongr]
        exact alternation_false_evenBlock m tail (fun γ' u => Q (Fin.cons a γ') u)
      simp only [hstep]
      constructor
      · intro h γ
        have h0 := (h (γ 0)).choose_spec (fun i => γ i.succ)
        have hcons : Fin.cons (γ 0) (fun i : Fin m => γ i.succ) = γ := Fin.cons_self_tail γ
        rwa [hcons] at h0
      · intro h a
        exact ⟨false, fun γ' => h (Fin.cons a γ')⟩

/-- A trailing block of `b` rounds where only Prover 1's bits matter acts as `∃ δ : BitString b`. -/
private theorem alternation_false_oddBlock :
    ∀ (b : ℕ) (R : BitString b → Prop),
      Alternation false (List.replicate (2 * b) 1) (fun w => R (oddBlockBits b w)) ↔
        ∃ δ : BitString b, R δ
  | 0, R => by
      simp only [Nat.mul_zero, List.replicate_zero, alternation_nil]
      exact ⟨fun h => ⟨Fin.elim0, by
          simpa [Subsingleton.elim Fin.elim0 (oddBlockBits 0 [])] using h⟩,
        fun ⟨δ, hδ⟩ => by simpa [Subsingleton.elim (oddBlockBits 0 []) δ] using hδ⟩
  | b + 1, R => by
      rw [show 2 * (b + 1) = 2 * b + 1 + 1 by ring, List.replicate_succ, List.replicate_succ,
        alternation_false_one_cons]
      simp only [alternation_true_one_cons]
      have hstep (a c : Bool) :
          Alternation false (List.replicate (2 * b) 1)
              (fun v => R (oddBlockBits (b + 1) (a :: c :: v))) ↔
            ∃ δ' : BitString b, R (Fin.cons c δ') := by
        have hcongr (v : List Bool) :
            R (oddBlockBits (b + 1) (a :: c :: v)) ↔ R (Fin.cons c (oddBlockBits b v)) := by
          have hodd : oddBlockBits (b + 1) (a :: c :: v) = Fin.cons c (oddBlockBits b v) := by
            funext i
            cases i using Fin.cases with
            | zero => rfl
            | succ i =>
                simp [oddBlockBits, show 2 * (i.val + 1) + 1 = (2 * i.val + 1) + 1 + 1 by ring]
          rw [hodd]
        rw [alternation_congr hcongr]
        exact alternation_false_oddBlock b (fun δ' => R (Fin.cons c δ'))
      simp only [hstep]
      constructor
      · intro h
        obtain ⟨c, δ', hR⟩ := h false
        exact ⟨Fin.cons c δ', hR⟩
      · rintro ⟨δ, hδ⟩ _
        refine ⟨δ 0, fun i => δ i.succ, ?_⟩
        convert hδ using 1
        exact Fin.cons_self_tail δ

/-- Splitting `Alternation false` across a prefix of `2 * k` single-bit moves and a suffix
`tail`. -/
private theorem alternation_false_append_even :
    ∀ (k : ℕ) (tail : List ℕ) (P : List Bool → Prop),
      Alternation false (List.replicate (2 * k) 1 ++ tail) P ↔
        Alternation false (List.replicate (2 * k) 1) (fun u =>
          Alternation false tail (fun v => P (u ++ v)))
  | 0, tail, P => by
      simp only [Nat.mul_zero, List.replicate_zero, List.nil_append, alternation_nil]
  | k + 1, tail, P => by
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, List.replicate_succ, List.replicate_succ,
        List.cons_append, List.cons_append, alternation_false_one_cons,
        alternation_false_one_cons]
      simp only [alternation_true_one_cons]
      refine forall_congr' fun a => exists_congr fun b => ?_
      exact alternation_false_append_even k tail (fun w => P (a :: b :: w))

/-- **Cross-Examination Lemma (`lma:cross-examination`, `main.tex:395-403`)** in general
fan-in-2 form: if `f` has a `k`-round debate verifier `V` computed by a fan-in-2 circuit `c` over
any Boolean signature `σ`, then `dqc f ≤ Nat.clog 2 c.size + 3`. -/
theorem dqc_le_clog_size_add_three_of_verifier {σ : Signature} {n k : ℕ}
    {I : Interpretation σ Bool} {f : BooleanFunction n} {V : BitString (n + 2 * k) → Bool}
    (hV : ∀ x : BitString n, f x = true ↔ VerifierAccepts V x)
    (c : Circuit σ (n + 2 * k) 1) (hfan : c.FanInAtMost 2) (hc : c.Computes I (single V)) :
    dqc f ≤ Nat.clog 2 c.size + 3 := by
  rcases hout : c.outputs 0 with w_in | g_out
  · -- Output is directly an input wire: a 1-query decision tree computes `V`.
    let M : DecisionTree (Fin (n + 2 * k)) Bool := .node w_in (.leaf false) (.leaf true)
    have hMeval : M.eval = V := by
      funext z
      have hcz := congrFun (hc z) 0
      simp only [Circuit.eval, Function.comp_apply, hout, Program.trace_input, single_apply] at hcz
      simp only [M, DecisionTree.eval_node, DecisionTree.eval_leaf, ← hcz]
      cases z w_in <;> rfl
    refine (dqc_le_of_valid (k := k) (ℓ := 1)
      (isValidDebate_of_verifierAccepts M le_rfl (fun x => by simpa [hMeval] using hV x))).trans
      (by omega)
  · -- Output is internal gate `g_out : Fin c.size`, so `0 < c.size`.
    let m := c.size
    let b := Nat.clog 2 m
    let K := k + m + b
    have hm_pos : 0 < m := Fin.pos g_out
    let hwire_map : Wire (n + 2 * k) m → Fin (n + 2 * K) := fun w =>
      match w with
      | .input u => Fin.castLE (by omega) u
      | .gate h => prover0Wire (n := n) (k := K) ⟨k + h.val, by omega⟩
    have harity_le : ∀ g : Fin m, σ.Arity (c.program.lines g).op ≤ 2 := by
      -- Pull `FanInAtMost 2` down to each widened line of `c.program`.
      have hprog : ∀ {gCount : ℕ} (p : Program σ (n + 2 * k) gCount),
          p.FanInAtMost 2 → ∀ g : Fin gCount, σ.Arity (p.lines g).op ≤ 2 := by
        intro gCount p
        induction p with
        | empty => intro _ g; exact Fin.elim0 g
        | @gate g₀ p line ih =>
            rintro ⟨hp, hline⟩ g
            refine Fin.lastCases ?_ (fun prior => ?_) g
            · simpa using hline
            · simpa using ih hp prior
      exact hprog c.program hfan
    let checkGate : Fin m → DecisionTree (Fin (n + 2 * K)) Bool := fun g =>
      let line := c.program.lines g
      let gWire : Fin (n + 2 * K) := prover0Wire (n := n) (k := K) ⟨k + g.val, by omega⟩
      .node gWire
        (readTupleTree (σ.Arity line.op) (fun arg => hwire_map (line.wires arg))
          (fun args => decide (false ≠ I line.op args)))
        (readTupleTree (σ.Arity line.op) (fun arg => hwire_map (line.wires arg))
          (fun args => decide (true ≠ I line.op args) || decide (g = g_out)))
    have hcheck_depth (g : Fin m) : (checkGate g).depth ≤ 3 := by
      simp only [checkGate, DecisionTree.depth_node, depth_readTupleTree, max_self]
      have := harity_le g
      omega
    let idxWires : Fin b → Fin (n + 2 * K) := fun r =>
      prover1Wire (n := n) (k := K) ⟨k + m + r.val, by omega⟩
    let M : DecisionTree (Fin (n + 2 * K)) Bool :=
      readBitsTree b idxWires fun idx =>
        checkGate (if h : idx < m then ⟨idx, h⟩ else g_out)
    have hM_depth : M.depth ≤ b + 3 :=
      depth_readBitsTree_le b idxWires _ fun idx => hcheck_depth _
    refine dqc_le_of_valid (k := K) (isValidDebate_of_verifierAccepts M hM_depth ?_)
    intro x
    rw [hV x, verifierAccepts_iff, verifierAccepts_iff]
    have hsplit : List.replicate (2 * K) 1 =
        List.replicate (2 * k) 1 ++ (List.replicate (2 * m) 1 ++ List.replicate (2 * b) 1) := by
      rw [← List.replicate_add, ← List.replicate_add]
      congr 1; omega
    rw [hsplit, alternation_false_append_even]
    refine alternation_congr_of_length fun w_orig hw_orig => ?_
    rw [sum_replicate_one] at hw_orig
    let z : BitString (n + 2 * k) := Fin.append x (listToBitString (2 * k) w_orig)
    have hcomb (γ : BitString m) (δ : BitString b) (w_rest : List Bool)
        (hrest : w_rest.length = 2 * m + 2 * b)
        (hγ : evenBlockBits m w_rest = γ)
        (hδ : oddBlockBits b (w_rest.drop (2 * m)) = δ) :
        let full := Fin.append x (listToBitString (2 * K) (w_orig ++ w_rest))
        (∀ u : Fin (n + 2 * k), full (Fin.castLE (by omega) u) = z u) ∧
        (∀ g : Fin m, full (prover0Wire ⟨k + g.val, by omega⟩) = γ g) ∧
        (∀ r : Fin b, full (idxWires r) = δ r) := by
      refine ⟨?_, ?_, ?_⟩
      · intro u
        refine Fin.addCases (fun i => ?_) (fun j => ?_) u
        · have hl : (Fin.castLE (by omega) (Fin.castAdd (2 * k) i) : Fin (n + 2 * K)) =
              Fin.castAdd (2 * K) i := Fin.ext rfl
          dsimp only [z]
          rw [hl, Fin.append_left, Fin.append_left]
        · have hr : (Fin.castLE (by omega) (Fin.natAdd n j) : Fin (n + 2 * K)) =
              Fin.natAdd n ⟨j.val, by omega⟩ := Fin.ext rfl
          dsimp only [z]
          rw [hr, Fin.append_right, Fin.append_right]
          simp only [listToBitString_eq, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_left (by omega)]
      · intro g
        rw [fin_append_prover0Wire, listToBitString_eq, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by dsimp only; omega)]
        have hidx : 2 * (k + g.val) - w_orig.length = 2 * g.val := by omega
        rw [hidx, ← hγ]
        simp [evenBlockBits, List.getD_eq_getElem?_getD]
      · intro r
        simp only [idxWires, fin_append_prover1Wire, listToBitString_eq,
          List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by omega)]
        have hidx : 2 * (k + m + r.val) + 1 - w_orig.length = 2 * m + (2 * r.val + 1) := by omega
        rw [hidx, ← hδ]
        simp [oddBlockBits, List.getD_eq_getElem?_getD, List.getElem?_drop]
    have hinner :
        Alternation false (List.replicate (2 * m) 1 ++ List.replicate (2 * b) 1)
          (fun w_rest =>
            M.eval (Fin.append x (listToBitString (2 * K) (w_orig ++ w_rest))) = true) ↔
        ∀ γ : BitString m, ∃ δ : BitString b,
          let g : Fin m := if h : bitsToNat δ < m then ⟨bitsToNat δ, h⟩ else g_out
          (γ g ≠ (c.program.lines g).eval I z γ) ∨ (g = g_out ∧ γ g = true) := by
      have hcongr_rest :
          Alternation false (List.replicate (2 * m) 1 ++ List.replicate (2 * b) 1)
            (fun w_rest =>
              M.eval (Fin.append x (listToBitString (2 * K) (w_orig ++ w_rest))) = true) ↔
          Alternation false (List.replicate (2 * m) 1 ++ List.replicate (2 * b) 1)
            (fun w_rest =>
              let γ := evenBlockBits m w_rest
              let δ := oddBlockBits b (w_rest.drop (2 * m))
              let g : Fin m := if h : bitsToNat δ < m then ⟨bitsToNat δ, h⟩ else g_out
              (γ g ≠ (c.program.lines g).eval I z γ) ∨ (g = g_out ∧ γ g = true)) := by
        refine alternation_congr_of_length fun w_rest hw_rest => ?_
        rw [List.sum_append, sum_replicate_one, sum_replicate_one] at hw_rest
        obtain ⟨hu, hγ, hδ⟩ := hcomb (evenBlockBits m w_rest) (oddBlockBits b (w_rest.drop (2 * m)))
          w_rest hw_rest rfl rfl
        simp only [M, eval_readBitsTree]
        have hcomp_idx : Fin.append x (listToBitString (2 * K) (w_orig ++ w_rest)) ∘ idxWires =
            oddBlockBits b (w_rest.drop (2 * m)) := funext hδ
        rw [hcomp_idx]
        set g : Fin m := if h : bitsToNat (oddBlockBits b (w_rest.drop (2 * m))) < m
          then ⟨bitsToNat (oddBlockBits b (w_rest.drop (2 * m))), h⟩ else g_out
        simp only [checkGate, DecisionTree.eval_node, hγ g]
        have hargs : (fun arg => Fin.append x (listToBitString (2 * K) (w_orig ++ w_rest))
            (hwire_map ((c.program.lines g).wires arg))) =
            Wire.elim z (evenBlockBits m w_rest) ∘ (c.program.lines g).wires := by
          funext arg
          simp only [Function.comp_apply]
          cases hw' : (c.program.lines g).wires arg with
          | input u => exact hu u
          | gate h => exact hγ h
        cases hval : evenBlockBits m w_rest g
        · simp only [Bool.cond_false, eval_readTupleTree, Line.eval]
          change (decide (false ≠ I (c.program.lines g).op _) = true) ↔ _
          rw [show (Fin.append x (listToBitString (2 * K) (w_orig ++ w_rest)) ∘
              fun arg => hwire_map ((c.program.lines g).wires arg)) =
              Wire.elim z (evenBlockBits m w_rest) ∘ (c.program.lines g).wires from hargs]
          simp
        · simp only [Bool.cond_true, eval_readTupleTree, Line.eval]
          change ((decide (true ≠ I (c.program.lines g).op _) || decide (g = g_out)) = true) ↔ _
          rw [show (Fin.append x (listToBitString (2 * K) (w_orig ++ w_rest)) ∘
              fun arg => hwire_map ((c.program.lines g).wires arg)) =
              Wire.elim z (evenBlockBits m w_rest) ∘ (c.program.lines g).wires from hargs]
          simp
      rw [hcongr_rest]
      rw [alternation_false_evenBlock m (List.replicate (2 * b) 1)
        (fun γ v =>
          let δ := oddBlockBits b v
          let g : Fin m := if h : bitsToNat δ < m then ⟨bitsToNat δ, h⟩ else g_out
          (γ g ≠ (c.program.lines g).eval I z γ) ∨ (g = g_out ∧ γ g = true))]
      refine forall_congr' fun γ => ?_
      exact alternation_false_oddBlock b fun δ =>
        let g : Fin m := if h : bitsToNat δ < m then ⟨bitsToNat δ, h⟩ else g_out
        (γ g ≠ (c.program.lines g).eval I z γ) ∨ (g = g_out ∧ γ g = true)
    rw [hinner]
    have hVz : V z = c.program.eval I z g_out := by
      have hcz := congrFun (hc z) 0
      simpa only [Circuit.eval, Function.comp_apply, hout, Program.trace_gateWire,
        Program.gateFunction_apply, single_apply] using hcz.symm
    change V z = true ↔ _
    rw [hVz]
    constructor
    · intro htrue γ
      by_cases hall : ∀ g : Fin m, (c.program.lines g).eval I z γ = γ g
      · have heq := c.program.eq_eval_of_forall_lines_eval I z γ hall
        have hg_lt : g_out.val < 2 ^ b :=
          Nat.lt_of_lt_of_le g_out.isLt (Nat.le_pow_clog Nat.one_lt_two m)
        obtain ⟨δ, hδ⟩ := exists_bitsToNat_eq hg_lt
        refine ⟨δ, Or.inr ⟨?_, ?_⟩⟩
        · simp [hδ]
        · simp [hδ, heq, htrue]
      · push Not at hall
        obtain ⟨g, hg⟩ := hall
        have hg_lt : g.val < 2 ^ b :=
          Nat.lt_of_lt_of_le g.isLt (Nat.le_pow_clog Nat.one_lt_two m)
        obtain ⟨δ, hδ⟩ := exists_bitsToNat_eq hg_lt
        refine ⟨δ, Or.inl ?_⟩
        simp only [hδ, g.isLt, ↓reduceDIte]
        exact hg.symm
    · intro h
      obtain ⟨δ, hδ⟩ := h (c.program.eval I z)
      set g : Fin m := if h' : bitsToNat δ < m then ⟨bitsToNat δ, h'⟩ else g_out
      rcases hδ with hne | ⟨hg_eq, htrue⟩
      · exact absurd (c.program.lines_eval I z g).symm hne
      · rwa [← hg_eq]

/-- **Cross-Examination Lemma (`lma:cross-examination`, `main.tex:395-403`)**: if `D` is a valid
`k`-round debate for `f` whose verifier function is computed by a fan-in-2 De Morgan circuit `c`,
then `dqc f ≤ Nat.clog 2 c.size + 3`. -/
theorem dqc_le_clog_size_add_three_of_debate {n k : ℕ} {f : BooleanFunction n}
    (D : ValidDebateSystem f k) (c : Circuit Boolean.signature (n + 2 * k) 1)
    (hc : c.Computes Boolean.interpretation (single D.verifierEval)) :
    dqc f ≤ Nat.clog 2 c.size + 3 := by
  have heq : D.verifierEval = D.verifier.eval := funext D.verifierEval_eq
  rw [heq] at hc
  exact dqc_le_clog_size_add_three_of_verifier
    ((nonempty_validDebateSystem_iff D.verifier).mp ⟨D, rfl⟩) c c.fanInAtMost_two hc

/-- Power-of-2 specialization of **Lemma `lma:cross-examination`** matching the Section 3
power-of-2 convention (`main.tex:310,401`). -/
theorem dqc_le_logb_size_add_three_of_debate_pow2 {n k r : ℕ} {f : BooleanFunction n}
    (D : ValidDebateSystem f k) (c : Circuit Boolean.signature (n + 2 * k) 1)
    (hc : c.Computes Boolean.interpretation (single D.verifierEval))
    (hpow : c.size = 2 ^ r) :
    (dqc f : ℝ) ≤ Real.logb 2 (c.size : ℝ) + 3 := by
  have h1 := dqc_le_clog_size_add_three_of_debate D c hc
  rw [hpow, Nat.clog_pow _ _ Nat.one_lt_two] at h1
  have hreal : (dqc f : ℝ) ≤ (r : ℝ) + 3 := by exact_mod_cast h1
  rw [hpow, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  exact hreal

/-! ### Section 3.2: Size Upper Bound (`thm:size-upper-bound`) and Circuit Lower Bounds -/

/-- **Theorem `thm:size-upper-bound`** (`main.tex:348-350`): for any fan-in-2 De Morgan circuit
`c` computing `f`, `dqc f ≤ Nat.clog 2 c.size + 3`. -/
theorem dqc_le_clog_size_add_three {n : ℕ} {f : BooleanFunction n}
    (c : Circuit Boolean.signature n 1) (hc : c.Computes Boolean.interpretation (single f)) :
    dqc f ≤ Nat.clog 2 c.size + 3 := by
  have hV : ∀ x : BitString n, f x = true ↔ VerifierAccepts (k := 0) (fun z => f z) x := by
    intro x
    rw [verifierAccepts_iff]
    simp only [Nat.mul_zero, List.replicate_zero, alternation_nil]
    have heq : Fin.append x (listToBitString 0 []) = x := by
      funext i
      exact Fin.append_left x (listToBitString 0 []) i
    rw [heq]
  exact dqc_le_clog_size_add_three_of_verifier (k := 0) hV c c.fanInAtMost_two hc

/-- Power-of-2 specialization of **Theorem `thm:size-upper-bound`** (`main.tex:310,349`). -/
theorem dqc_le_logb_size_add_three_of_pow2 {n r : ℕ} {f : BooleanFunction n}
    (c : Circuit Boolean.signature n 1) (hc : c.Computes Boolean.interpretation (single f))
    (hpow : c.size = 2 ^ r) :
    (dqc f : ℝ) ≤ Real.logb 2 (c.size : ℝ) + 3 := by
  have h1 := dqc_le_clog_size_add_three c hc
  rw [hpow, Nat.clog_pow _ _ Nat.one_lt_two] at h1
  have hreal : (dqc f : ℝ) ≤ (r : ℝ) + 3 := by exact_mod_cast h1
  rw [hpow, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  exact hreal

/-- Unconditional circuit-size consequence of **Corollary `cor:circuit-lower-bounds`**
(`main.tex:367-384`): if `dqc f ≥ log₂ n + 6` (with `0 < n`), then `f` requires De Morgan circuit
size strictly greater than `4 * n`. -/
theorem four_mul_lt_complexity_of_dqc_ge {n : ℕ} {f : BooleanFunction n} (hn : 0 < n)
    (hdqc : Real.logb 2 (n : ℝ) + 6 ≤ (dqc f : ℝ)) :
    4 * n < complexity Boolean.interpretation (single f) := by
  obtain ⟨c, hc, hsize⟩ := exists_computes_size_eq_complexity
    (I := Boolean.interpretation) (f := single f)
  rw [← hsize]
  have hub := dqc_le_clog_size_add_three c hc
  have hclog_ge : Real.logb 2 (n : ℝ) + 3 ≤ (Nat.clog 2 c.size : ℝ) := by
    have hub_r : (dqc f : ℝ) ≤ (Nat.clog 2 c.size : ℝ) + 3 := by exact_mod_cast hub
    linarith
  have hclog_pos : 0 < Nat.clog 2 c.size := by
    have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_nonneg one_lt_two (by exact_mod_cast hn)
    have : (0 : ℝ) < (Nat.clog 2 c.size : ℝ) := by linarith
    exact_mod_cast this
  have hlt_size : 2 ^ (Nat.clog 2 c.size - 1) < c.size := by
    have hgt1 : 1 < c.size := by
      by_contra hle
      have : Nat.clog 2 c.size = 0 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.not_lt.mp hle) with h0 | h1
        · simp [h0]
        · simp [h1]
      omega
    exact Nat.pow_pred_clog_lt_self 2 hgt1
  have hpow_ge : (4 * n : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 c.size - 1) := by
    have hlog_le : Real.logb 2 (4 * n : ℝ) ≤ ((Nat.clog 2 c.size - 1 : ℕ) : ℝ) := by
      have h4 : Real.logb 2 (4 * (n : ℝ)) = 2 + Real.logb 2 (n : ℝ) := by
        rw [Real.logb_mul (by norm_num) (by positivity),
          show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
          Real.logb_self_eq_one one_lt_two, mul_one, Nat.cast_ofNat]
      rw [h4, Nat.cast_sub (Nat.succ_le_of_lt hclog_pos), Nat.cast_one]
      linarith
    have h2 : (2 : ℝ) ^ Real.logb 2 (4 * n : ℝ) ≤ (2 : ℝ) ^ ((Nat.clog 2 c.size - 1 : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog_le
    rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity), Real.rpow_natCast] at h2
    exact h2
  have hpow_nat : 4 * n ≤ 2 ^ (Nat.clog 2 c.size - 1) := by exact_mod_cast hpow_ge
  omega

/-- Exact `8 * n` bound of **Corollary `cor:circuit-lower-bounds`** (`main.tex:367-384`) under
Section 3's power-of-2 circuit-size convention (`main.tex:310`). -/
theorem eight_mul_le_size_of_isPow2_of_dqc_ge {n r : ℕ} {f : BooleanFunction n} (hn : 0 < n)
    (hdqc : Real.logb 2 (n : ℝ) + 6 ≤ (dqc f : ℝ))
    (c : Circuit Boolean.signature n 1) (hc : c.Computes Boolean.interpretation (single f))
    (hpow : c.size = 2 ^ r) :
    8 * n ≤ c.size := by
  have hub := dqc_le_logb_size_add_three_of_pow2 c hc hpow
  have hlog : Real.logb 2 (8 * (n : ℝ)) ≤ Real.logb 2 (c.size : ℝ) := by
    rw [Real.logb_mul (by norm_num) (by positivity),
      show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two, mul_one, Nat.cast_ofNat]
    linarith
  have hcpos : (0 : ℝ) < c.size := by rw [hpow]; positivity
  have hle : (8 * (n : ℝ)) ≤ (c.size : ℝ) :=
    le_of_not_gt fun hlt => (Real.logb_lt_logb one_lt_two hcpos hlt).not_ge hlog
  exact_mod_cast hle

/-- Unconditional `8 * n` circuit-size bound (without power-of-2 restriction) when
`dqc f ≥ log₂ n + 7`. -/
theorem eight_mul_lt_complexity_of_dqc_ge_add_seven {n : ℕ} {f : BooleanFunction n} (hn : 0 < n)
    (hdqc : Real.logb 2 (n : ℝ) + 7 ≤ (dqc f : ℝ)) :
    8 * n < complexity Boolean.interpretation (single f) := by
  obtain ⟨c, hc, hsize⟩ := exists_computes_size_eq_complexity
    (I := Boolean.interpretation) (f := single f)
  rw [← hsize]
  have hub := dqc_le_clog_size_add_three c hc
  have hclog_ge : Real.logb 2 (n : ℝ) + 4 ≤ (Nat.clog 2 c.size : ℝ) := by
    have hub_r : (dqc f : ℝ) ≤ (Nat.clog 2 c.size : ℝ) + 3 := by exact_mod_cast hub
    linarith
  have hclog_pos : 0 < Nat.clog 2 c.size := by
    have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_nonneg one_lt_two (by exact_mod_cast hn)
    have : (0 : ℝ) < (Nat.clog 2 c.size : ℝ) := by linarith
    exact_mod_cast this
  have hlt_size : 2 ^ (Nat.clog 2 c.size - 1) < c.size := by
    have hgt1 : 1 < c.size := by
      by_contra hle
      have : Nat.clog 2 c.size = 0 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.not_lt.mp hle) with h0 | h1
        · simp [h0]
        · simp [h1]
      omega
    exact Nat.pow_pred_clog_lt_self 2 hgt1
  have hpow_ge : (8 * n : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 c.size - 1) := by
    have hlog_le : Real.logb 2 (8 * n : ℝ) ≤ ((Nat.clog 2 c.size - 1 : ℕ) : ℝ) := by
      have h8 : Real.logb 2 (8 * (n : ℝ)) = 3 + Real.logb 2 (n : ℝ) := by
        rw [Real.logb_mul (by norm_num) (by positivity),
          show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow,
          Real.logb_self_eq_one one_lt_two, mul_one, Nat.cast_ofNat]
      rw [h8, Nat.cast_sub (Nat.succ_le_of_lt hclog_pos), Nat.cast_one]
      linarith
    have h2 : (2 : ℝ) ^ Real.logb 2 (8 * n : ℝ) ≤ (2 : ℝ) ^ ((Nat.clog 2 c.size - 1 : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog_le
    rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity), Real.rpow_natCast] at h2
    exact h2
  have hpow_nat : 8 * n ≤ 2 ^ (Nat.clog 2 c.size - 1) := by exact_mod_cast hpow_ge
  omega

/-- **Corollary `cor:circuit-lower-bounds`** (`main.tex:367-369`): existential `NP` formulation
translating a DQC lower bound for a language in `NP` into a circuit-size lower bound for the same
`NP` language (both `> 4 * n` unconditionally and `≥ 8 * n` for power-of-2-sized circuits). -/
theorem exists_np_circuit_lower_bound_of_dqc_lower_bound {n : ℕ} (hn : 0 < n)
    (h : ∃ L : Language Bool, (L : Set (List Bool)) ∈ NP encBits ∧
      Real.logb 2 (n : ℝ) + 6 ≤ (dqc (L.slice n) : ℝ)) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ NP encBits ∧
      4 * n < complexity Boolean.interpretation (single (L.slice n)) ∧
      ∀ (r : ℕ) (c : Circuit Boolean.signature n 1),
        c.Computes Boolean.interpretation (single (L.slice n)) →
        c.size = 2 ^ r → 8 * n ≤ c.size := by
  obtain ⟨L, hNP, hdqc⟩ := h
  exact ⟨L, hNP, four_mul_lt_complexity_of_dqc_ge hn hdqc,
    fun r c hc hpow => eight_mul_le_size_of_isPow2_of_dqc_ge hn hdqc c hc hpow⟩

end Papers.arxiv_2602_08630

end
