module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Gao, Gang Quan, Scott Piersall, Qian
   Lou, Dongdong Wang, Liqiang Wang, "GoldenRetriever: Non-Interactive Homomorphic Encrypted
   Retrieval for Privacy-Preserving RAG", arXiv:2607.29019, https://arxiv.org/abs/2607.29019.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Papers.arxiv_2607_29019.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2607_29019.Polarization

/-!
# GoldenRetriever: Multiplicative Depth and Computational Complexity Analysis

Formalization of the CKKS multiplicative-depth claim in Section 4.4 (`main.tex`, line 307) and
the complete computational complexity analysis in Section 5.1 (`main.tex`, lines 361–393) of
`arXiv:2607.29019`, built on `Cslib.Computability.Circuit.Basic` and Mathlib's `Asymptotics`.

## Main definitions

- `Papers.arxiv_2607_29019.CkksArithOp`, `ckksSignature`, `ckksRealInterp`, `ckksPolyInterp`:
  arithmetic circuit basis with free ciphertext–plaintext affine combinations and binary
  ciphertext–ciphertext multiplications.
- `Papers.arxiv_2607_29019.ckksCircuitMulDepth`: multiplicative depth of a `CkksArithOp`
  circuit.
- `Papers.arxiv_2607_29019.polarizationCircuit`: concrete 5-gate, multiplicative-depth-3
  arithmetic circuit evaluating `f(x) = x^4 (35 - 84x + 70x^2 - 20x^3)`.

## Main results

- `Papers.arxiv_2607_29019.polarizationCircuit_eval`,
  `Papers.arxiv_2607_29019.polarizationCircuit_mulDepth`,
  `Papers.arxiv_2607_29019.mulDepth_ge_three_of_computes_polarizationPoly`:
  exact optimality of multiplicative depth `3` for evaluating the degree-7 polarization polynomial
  under CKKS.
- `Papers.arxiv_2607_29019.totalOps_le`,
  `Papers.arxiv_2607_29019.totalOps_isBigO_B_mul_D_add_T`,
  `Papers.arxiv_2607_29019.totalOps_isBigO_corpus_size`:
  stage-by-stage and overall `O(BD + B + BT) = O(B(D + T))` linear corpus-size scaling.
- `Papers.arxiv_2607_29019.totalOps_isLittleO_pairwiseRankingOps`,
  `Papers.arxiv_2607_29019.totalOps_lt_pairwiseRankingOps`:
  strict asymptotic and concrete separation from quadratic `Θ(B^2)` pairwise ranking-based
  encrypted retrieval.
-/

public section

namespace Papers.arxiv_2607_29019

open Asymptotics Cslib.Circuits Filter Polynomial

/-! ### Section 4.4: Optimal Multiplicative Depth 3 for Degree-7 Mask Polarization -/

/-- CKKS arithmetic gate operations: arbitrary ciphertext–plaintext affine linear combinations
(depth cost `0`) and binary ciphertext–ciphertext multiplication (depth cost `1`). -/
inductive CkksArithOp : Type
  /-- Plaintext-weighted affine combination `∑_i a_i x_i + b` (no ciphertext–ciphertext mult). -/
  | affine (k : ℕ) (a : Fin k → ℝ) (b : ℝ)
  /-- Binary ciphertext–ciphertext multiplication `x_0 * x_1`. -/
  | ctMul

/-- Gate arity for `CkksArithOp`. -/
abbrev CkksArithOp.arity : CkksArithOp → ℕ
  | .affine k _ _ => k
  | .ctMul => 2

/-- Circuit signature for CKKS polynomial evaluation (`Cslib.Circuits.Signature`). -/
abbrev ckksSignature : Signature.{0} where
  Op := CkksArithOp
  Arity := CkksArithOp.arity

/-- Real-valued interpretation of `ckksSignature`. -/
def ckksRealInterp : Interpretation ckksSignature ℝ
  | .affine _ a b, x => (∑ i, a i * x i) + b
  | .ctMul, x => x 0 * x 1

/-- Formal univariate polynomial interpretation of `ckksSignature` in `ℝ[X]`. -/
noncomputable def ckksPolyInterp : Interpretation ckksSignature ℝ[X]
  | .affine _ a b, x => (∑ i, C (a i) * x i) + C b
  | .ctMul, x => x 0 * x 1

/-- Evaluation at `x : ℝ` is a circuit interpretation homomorphism from `ckksPolyInterp` to
`ckksRealInterp`. -/
private def ckksEvalHom (x : ℝ) : Homomorphism ckksPolyInterp ckksRealInterp where
  map := Polynomial.eval x
  homomorphic op args := by
    cases op with
    | affine k a b =>
      simp [ckksPolyInterp, ckksRealInterp, eval_finsetSum, Function.comp_apply]
    | ctMul =>
      simp [ckksPolyInterp, ckksRealInterp]

/-- Multiplicative depth of a single gate line given the multiplicative depths of available wires:
affine gates preserve the maximum input depth, while `.ctMul` increments it by `1`. -/
def ckksLineMulDepth {inputCount gateCount : ℕ}
    (line : Line ckksSignature inputCount gateCount)
    (wireDepths : Wire inputCount gateCount → ℕ) : ℕ :=
  match line with
  | ⟨.affine k _ _, wires⟩ =>
    Fin.foldl k (fun d i => max d (wireDepths (wires i))) 0
  | ⟨.ctMul, wires⟩ =>
    max (wireDepths (wires 0)) (wireDepths (wires 1)) + 1

/-- Multiplicative depth of every gate in a `ckksSignature` program. -/
def ckksProgramMulDepths {inputCount gateCount : ℕ}
    (p : Program ckksSignature inputCount gateCount) : Fin gateCount → ℕ :=
  match p with
  | .empty => Fin.elim0
  | .gate q line =>
    let prior := ckksProgramMulDepths q
    let wDepths := Wire.elim (fun _ => 0) prior
    Fin.lastCases (ckksLineMulDepth line wDepths) prior

/-- Multiplicative depth of every input or gate wire in a `ckksSignature` program. -/
def ckksWireMulDepths {inputCount gateCount : ℕ}
    (p : Program ckksSignature inputCount gateCount) : Wire inputCount gateCount → ℕ :=
  Wire.elim (fun _ => 0) (ckksProgramMulDepths p)

/-- Multiplicative depth of a `ckksSignature` circuit: maximum multiplicative depth among its
designated output wires. -/
def ckksCircuitMulDepth {inputCount outputCount : ℕ}
    (c : Circuit ckksSignature inputCount outputCount) : ℕ :=
  Fin.foldl outputCount (fun d k => max d (ckksWireMulDepths c.program (c.outputs k))) 0

/-- Helper: `Fin.foldl` taking maxima upper-bounds every element and the initial accumulator. -/
private theorem le_fin_foldl_max {n : ℕ} (f : Fin n → ℕ) (init : ℕ) :
    init ≤ Fin.foldl n (fun acc i => max acc (f i)) init ∧
      ∀ i : Fin n, f i ≤ Fin.foldl n (fun acc i => max acc (f i)) init := by
  induction n generalizing init with
  | zero =>
    exact ⟨le_rfl, fun i => Fin.elim0 i⟩
  | succ n ih =>
    rw [Fin.foldl_succ]
    have hrest := ih (fun j => f j.succ) (max init (f 0))
    refine ⟨(le_max_left _ _).trans hrest.1, fun i => ?_⟩
    cases i using Fin.cases with
    | zero => exact (le_max_right _ _).trans hrest.1
    | succ j => exact hrest.2 j

/-- Every wire in a `ckksSignature` single-input program evaluates to a formal polynomial whose
degree is at most `2 ^ depth`. -/
theorem ckksProgram_natDegree_le_two_pow {gateCount : ℕ}
    (p : Program ckksSignature 1 gateCount) (w : Wire 1 gateCount) :
    (p.trace ckksPolyInterp (fun _ => X) w).natDegree ≤ 2 ^ (ckksWireMulDepths p w) := by
  induction p with
  | empty =>
    cases w with
    | input i => simp [Program.trace, ckksWireMulDepths]
    | gate g => exact Fin.elim0 g
  | gate q line ih =>
    cases w with
    | input i => simp [Program.trace, ckksWireMulDepths]
    | gate g =>
      cases g using Fin.lastCases with
      | cast j =>
        simpa [Program.trace, ckksWireMulDepths, ckksProgramMulDepths] using ih (.gate j)
      | last =>
        rcases line with ⟨op, wires⟩
        simp only [Program.trace, Wire.elim_gate, Program.eval_gate_last, ckksWireMulDepths,
          ckksProgramMulDepths, Fin.lastCases_last]
        cases op with
        | affine m a b =>
          simp only [Line.eval, ckksPolyInterp, ckksLineMulDepth, Function.comp_apply]
          have hbound : ∀ i : Fin m,
              ckksWireMulDepths q (wires i) ≤
                Fin.foldl m (fun d j => max d (ckksWireMulDepths q (wires j))) 0 :=
            (le_fin_foldl_max (fun j => ckksWireMulDepths q (wires j)) 0).2
          refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
          · refine (natDegree_sum_le _ _).trans ?_
            rw [Finset.fold_max_le]
            refine ⟨Nat.zero_le _, fun i _ => ?_⟩
            simp only [Function.comp_apply]
            have hi : (C (a i) * q.trace ckksPolyInterp (fun _ => X) (wires i)).natDegree ≤
                (q.trace ckksPolyInterp (fun _ => X) (wires i)).natDegree :=
              natDegree_C_mul_le _ _
            have hdeg := (hi.trans (ih (wires i))).trans
              (Nat.pow_le_pow_right (by omega) (hbound i))
            exact hdeg
          · rw [natDegree_C]
            exact Nat.zero_le _
        | ctMul =>
          simp only [Line.eval, ckksPolyInterp, ckksLineMulDepth, Function.comp_apply]
          have h0 : (q.trace ckksPolyInterp (fun _ => X) (wires 0)).natDegree ≤
              2 ^ ckksWireMulDepths q (wires 0) := ih (wires 0)
          have h1 : (q.trace ckksPolyInterp (fun _ => X) (wires 1)).natDegree ≤
              2 ^ ckksWireMulDepths q (wires 1) := ih (wires 1)
          have hm0 : 2 ^ ckksWireMulDepths q (wires 0) ≤
              2 ^ max (ckksWireMulDepths q (wires 0)) (ckksWireMulDepths q (wires 1)) :=
            Nat.pow_le_pow_right (by omega) (le_max_left _ _)
          have hm1 : 2 ^ ckksWireMulDepths q (wires 1) ≤
              2 ^ max (ckksWireMulDepths q (wires 0)) (ckksWireMulDepths q (wires 1)) :=
            Nat.pow_le_pow_right (by omega) (le_max_right _ _)
          have hmul : (q.trace ckksPolyInterp (fun _ => X) (wires 0) *
              q.trace ckksPolyInterp (fun _ => X) (wires 1)).natDegree ≤
              (q.trace ckksPolyInterp (fun _ => X) (wires 0)).natDegree +
              (q.trace ckksPolyInterp (fun _ => X) (wires 1)).natDegree :=
            natDegree_mul_le
          change (q.trace ckksPolyInterp (fun _ => X) (wires 0) *
              q.trace ckksPolyInterp (fun _ => X) (wires 1)).natDegree ≤
              2 ^ (max (ckksWireMulDepths q (wires 0)) (ckksWireMulDepths q (wires 1)) + 1)
          rw [pow_succ, mul_two]
          omega

/-- **Multiplicative depth lower bound (`main.tex`, Section 4.4, line 307)**:
every CKKS arithmetic circuit computing `polarizationPoly` requires multiplicative depth at
least `3` (since depth `2` can compute polynomials of degree at most `2^2 = 4 < 7`). -/
theorem mulDepth_ge_three_of_computes_polarizationPoly
    (c : Circuit ckksSignature 1 1)
    (heval : ∀ x : ℝ, c.eval ckksRealInterp (fun _ => x) 0 = polarizationPoly.eval x) :
    3 ≤ ckksCircuitMulDepth c := by
  let P : ℝ[X] := c.eval ckksPolyInterp (fun _ => X) 0
  have hP_eval : ∀ x : ℝ, P.eval x = polarizationPoly.eval x := by
    intro x
    have hmap := congrFun (c.map_eval (ckksEvalHom x) (fun _ => X)) 0
    have hX : (ckksEvalHom x).map ∘ (fun _ : Fin 1 => (X : ℝ[X])) = fun _ => x := by
      funext _; simp [ckksEvalHom]
    rw [hX] at hmap
    simpa [P, ckksEvalHom, heval x] using hmap
  have hP_eq : P = polarizationPoly := by
    apply Polynomial.funext
    exact hP_eval
  have hdeg : 7 ≤ 2 ^ (ckksWireMulDepths c.program (c.outputs 0)) := by
    rw [← polarizationPoly_natDegree, ← hP_eq]
    exact ckksProgram_natDegree_le_two_pow c.program (c.outputs 0)
  have hcd : ckksWireMulDepths c.program (c.outputs 0) ≤ ckksCircuitMulDepth c :=
    (le_fin_foldl_max (fun k => ckksWireMulDepths c.program (c.outputs k)) 0).2 0
  have hpow : 7 ≤ 2 ^ ckksCircuitMulDepth c := hdeg.trans (Nat.pow_le_pow_right (by omega) hcd)
  by_contra hlt
  push Not at hlt
  have hle2 : ckksCircuitMulDepth c ≤ 2 := by omega
  have : 2 ^ ckksCircuitMulDepth c ≤ 4 := (Nat.pow_le_pow_right (by omega) hle2).trans (by norm_num)
  omega

/-- Concrete 5-gate CKKS circuit evaluating `f(x) = x^4 * (35 - 84x + 70x^2 - 20x^3)` with
optimal multiplicative depth `3`:
- Gate 0 (depth 1): `x^2 = x * x`
- Gate 1 (depth 2): `x^3 = x^2 * x`
- Gate 2 (depth 2): `x^4 = x^2 * x^2`
- Gate 3 (depth 2): `35 - 84 x + 70 x^2 - 20 x^3` (affine combination)
- Gate 4 (depth 3): `x^4 * (35 - 84 x + 70 x^2 - 20 x^3)`. -/
def polarizationCircuit : Circuit ckksSignature 1 1 where
  size := 5
  program :=
    let p0 : Program ckksSignature 1 0 := .empty
    let l0 : Line ckksSignature 1 0 := ⟨.ctMul, ![.input 0, .input 0]⟩
    let p1 := p0.gate l0
    let l1 : Line ckksSignature 1 1 := ⟨.ctMul, ![.gate 0, .input 0]⟩
    let p2 := p1.gate l1
    let l2 : Line ckksSignature 1 2 := ⟨.ctMul, ![.gate 0, .gate 0]⟩
    let p3 := p2.gate l2
    let l3 : Line ckksSignature 1 3 :=
      ⟨.affine 3 ![-84, 70, -20] 35, ![.input 0, .gate 0, .gate 1]⟩
    let p4 := p3.gate l3
    let l4 : Line ckksSignature 1 4 := ⟨.ctMul, ![.gate 2, .gate 3]⟩
    p4.gate l4
  outputs := fun _ => .gate 4

/-- `polarizationCircuit` faithfully evaluates `polarizationPoly` on every real input `x`. -/
theorem polarizationCircuit_eval (x : ℝ) :
    polarizationCircuit.eval ckksRealInterp (fun _ => x) 0 = polarizationPoly.eval x := by
  rw [eval_polarizationPoly]
  let inp : Fin 1 → ℝ := fun _ => x
  let p0 : Program ckksSignature 1 0 := .empty
  let l0 : Line ckksSignature 1 0 := ⟨.ctMul, ![.input 0, .input 0]⟩
  let p1 := p0.gate l0
  let l1 : Line ckksSignature 1 1 := ⟨.ctMul, ![.gate 0, .input 0]⟩
  let p2 := p1.gate l1
  let l2 : Line ckksSignature 1 2 := ⟨.ctMul, ![.gate 0, .gate 0]⟩
  let p3 := p2.gate l2
  let l3 : Line ckksSignature 1 3 :=
    ⟨.affine 3 ![-84, 70, -20] 35, ![.input 0, .gate 0, .gate 1]⟩
  let p4 := p3.gate l3
  let l4 : Line ckksSignature 1 4 := ⟨.ctMul, ![.gate 2, .gate 3]⟩
  let p5 := p4.gate l4
  have h10 : p1.eval ckksRealInterp inp 0 = x * x := by
    simpa [p1, l0, inp, Line.eval, ckksRealInterp] using
      Program.eval_gate_last p0 l0 ckksRealInterp inp
  have h20 : p2.eval ckksRealInterp inp 0 = x * x := by
    simpa [p2] using (Program.eval_gate_castSucc p1 l1 ckksRealInterp inp 0).trans h10
  have h21 : p2.eval ckksRealInterp inp 1 = (x * x) * x := by
    have h := Program.eval_gate_last p1 l1 ckksRealInterp inp
    simpa [p2, l1, inp, Line.eval, ckksRealInterp, h10] using h
  have h30 : p3.eval ckksRealInterp inp 0 = x * x := by
    simpa [p3] using (Program.eval_gate_castSucc p2 l2 ckksRealInterp inp 0).trans h20
  have h31 : p3.eval ckksRealInterp inp 1 = (x * x) * x := by
    simpa [p3] using (Program.eval_gate_castSucc p2 l2 ckksRealInterp inp 1).trans h21
  have h32 : p3.eval ckksRealInterp inp 2 = (x * x) * (x * x) := by
    have h := Program.eval_gate_last p2 l2 ckksRealInterp inp
    simpa [p3, l2, inp, Line.eval, ckksRealInterp, h20] using h
  have h42 : p4.eval ckksRealInterp inp 2 = (x * x) * (x * x) := by
    simpa [p4] using (Program.eval_gate_castSucc p3 l3 ckksRealInterp inp 2).trans h32
  have h43 : p4.eval ckksRealInterp inp 3 =
      (-84 * x + 70 * (x * x) + -20 * ((x * x) * x)) + 35 := by
    have h := Program.eval_gate_last p3 l3 ckksRealInterp inp
    simpa [p4, l3, inp, Line.eval, ckksRealInterp, Fin.sum_univ_three, h30, h31] using h
  have h54 : p5.eval ckksRealInterp inp 4 =
      ((x * x) * (x * x)) * ((-84 * x + 70 * (x * x) + -20 * ((x * x) * x)) + 35) := by
    have h := Program.eval_gate_last p4 l4 ckksRealInterp inp
    simpa [p5, l4, inp, Line.eval, ckksRealInterp, h42, h43] using h
  change p5.eval ckksRealInterp inp 4 = _
  rw [h54]
  ring

/-- `polarizationCircuit` achieves the exact optimal multiplicative depth `3` (`main.tex`,
Section 4.4, line 307 and Section 5.1, line 378). -/
theorem polarizationCircuit_mulDepth : ckksCircuitMulDepth polarizationCircuit = 3 := by
  rfl

/-! ### Section 5.1: Stage-by-Stage and Overall Computational Complexity -/

/-- Similarity computation performs at most `2 * B * D` operations (`main.tex`, Section 5.1). -/
theorem similarityOps_le (B D : ℕ) : similarityOps B D ≤ 2 * (B * D) := by
  rw [similarityOps_eq]
  have hsub : B * (D - 1) ≤ B * D := Nat.mul_le_mul_left B (Nat.sub_le D 1)
  omega

/-- Exact lower bound `B * (D + T) ≤ totalOps cost B D T`. -/
theorem totalOps_ge (cost : GoldenRetrieverCost) (B D T : ℕ) :
    B * (D + T) ≤ totalOps cost B D T := by
  rw [totalOps_eq, similarityOps_eq, extractionOps_eq, mul_add]
  omega

/-- Exact linear-in-`B(D + T)` upper bound for `D + T ≥ 1` (`main.tex`, Section 5.1, line 388). -/
theorem totalOps_le (cost : GoldenRetrieverCost) (B D T : ℕ) (hDT : 1 ≤ D + T) :
    totalOps cost B D T ≤ (2 + cost.cInd + cost.cPol) * (B * (D + T)) := by
  rw [totalOps_eq, thresholdOps_eq, polarizationOps_eq, extractionOps_eq]
  have hsim := similarityOps_le B D
  have hB : B ≤ B * (D + T) := Nat.le_mul_of_pos_right B (by omega)
  have h1 : cost.cInd * B ≤ cost.cInd * (B * (D + T)) := Nat.mul_le_mul_left _ hB
  have h2 : cost.cPol * B ≤ cost.cPol * (B * (D + T)) := Nat.mul_le_mul_left _ hB
  have h3 : 2 * (B * D) + B * T ≤ 2 * (B * (D + T)) := by
    have : B * D + B * T = B * (D + T) := (mul_add B D T).symm
    omega
  nlinarith

/-- Similarity computation complexity is `O(BD)` (`main.tex`, Section 5.1, line 370). -/
theorem similarityOps_isBigO :
    (fun p : ℕ × ℕ => (similarityOps p.1 p.2 : ℝ)) =O[⊤] (fun p => ((p.1 * p.2 : ℕ) : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2, Filter.Eventually.of_forall fun p => ?_⟩
  simp only [Real.norm_natCast]
  exact_mod_cast similarityOps_le p.1 p.2

/-- Threshold-based selection complexity is `O(B)` (`main.tex`, Section 5.1, line 374). -/
theorem thresholdOps_isBigO (cost : GoldenRetrieverCost) :
    (fun B : ℕ => (thresholdOps cost B : ℝ)) =O[⊤] (fun B => (B : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨(cost.cInd : ℝ), Filter.Eventually.of_forall fun B => ?_⟩
  rw [thresholdOps_eq, Real.norm_natCast, Real.norm_natCast, Nat.cast_mul]

/-- Mask polarization complexity is `O(B)` (`main.tex`, Section 5.1, line 378). -/
theorem polarizationOps_isBigO (cost : GoldenRetrieverCost) :
    (fun B : ℕ => (polarizationOps cost B : ℝ)) =O[⊤] (fun B => (B : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨(cost.cPol : ℝ), Filter.Eventually.of_forall fun B => ?_⟩
  rw [polarizationOps_eq, Real.norm_natCast, Real.norm_natCast, Nat.cast_mul]

/-- Masked token extraction complexity is `O(BT)` (`main.tex`, Section 5.1, line 382). -/
theorem extractionOps_isBigO :
    (fun p : ℕ × ℕ => (extractionOps p.1 p.2 : ℝ)) =O[⊤] (fun p => ((p.1 * p.2 : ℕ) : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, Filter.Eventually.of_forall fun p => ?_⟩
  simp only [Real.norm_natCast, extractionOps_eq, one_mul]
  exact le_rfl

/-- **Overall complexity `O(BD + B + BT) = O(B(D + T))` (`main.tex`, Section 5.1, line 388)**
uniformly over all `(B, D, T)` with `D + T ≥ 1`. -/
theorem totalOps_isBigO_B_mul_D_add_T (cost : GoldenRetrieverCost) :
    (fun p : ℕ × ℕ × ℕ => (totalOps cost p.1 p.2.1 p.2.2 : ℝ)) =O[
        𝓟 {p : ℕ × ℕ × ℕ | 1 ≤ p.2.1 + p.2.2}]
      (fun p => ((p.1 * (p.2.1 + p.2.2) : ℕ) : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨((2 + cost.cInd + cost.cPol : ℕ) : ℝ), ?_⟩
  rw [Filter.eventually_principal]
  intro p hp
  simp only [Real.norm_natCast]
  exact_mod_cast totalOps_le cost p.1 p.2.1 p.2.2 hp

/-- **Linear scaling in corpus size `B` (`main.tex`, Section 5.1, lines 386–390)**:
for any fixed embedding dimension `D` and token length `T`, `totalOps cost B D T = O(B)`. -/
theorem totalOps_isBigO_corpus_size (cost : GoldenRetrieverCost) (D T : ℕ) :
    (fun B : ℕ => (totalOps cost B D T : ℝ)) =O[atTop] (fun B => (B : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨((2 * D + cost.cInd + cost.cPol + T : ℕ) : ℝ),
    Filter.Eventually.of_forall fun B => ?_⟩
  simp only [Real.norm_natCast]
  have hle : totalOps cost B D T ≤ (2 * D + cost.cInd + cost.cPol + T) * B := by
    rw [totalOps_eq, thresholdOps_eq, polarizationOps_eq, extractionOps_eq]
    have hsim := similarityOps_le B D
    nlinarith
  exact_mod_cast hle

/-! ### Comparison with Quadratic Pairwise Top-`k` Ranking (`main.tex`, Sections 1 and 5.1) -/

/-- Exact formula `pairwiseRankingOps B = B * (B - 1) / 2`. -/
theorem pairwiseRankingOps_eq_div (B : ℕ) : pairwiseRankingOps B = B * (B - 1) / 2 := by
  rw [pairwiseRankingOps_eq, Nat.choose_two_right]

/-- Quadratic lower bound `B^2 / 4 ≤ pairwiseRankingOps B` for `B ≥ 2`. -/
theorem sq_le_four_mul_pairwiseRankingOps {B : ℕ} (hB : 2 ≤ B) :
    B * B ≤ 4 * pairwiseRankingOps B := by
  rw [pairwiseRankingOps_eq_div]
  have heven : 2 ∣ B * (B - 1) := Nat.even_mul_pred_self B |>.two_dvd
  have hmul : 2 * (B * (B - 1) / 2) = B * (B - 1) := Nat.mul_div_cancel' heven
  have h2 : B ≤ 2 * (B - 1) := by omega
  have h3 : B * B ≤ B * (2 * (B - 1)) := Nat.mul_le_mul_left B h2
  nlinarith

/-- **Concrete crossover theorem**: for corpus size `B ≥ 2 * (2 + cInd + cPol) * (D + T) + 2`
(with `D + T ≥ 1`), GoldenRetriever's total operation count is strictly smaller than the
`C(B, 2)` pairwise comparisons alone of ranking-based encrypted top-`k` retrieval. -/
theorem totalOps_lt_pairwiseRankingOps (cost : GoldenRetrieverCost) {B D T : ℕ}
    (hDT : 1 ≤ D + T) (hB : 2 * (2 + cost.cInd + cost.cPol) * (D + T) + 2 ≤ B) :
    totalOps cost B D T < pairwiseRankingOps B := by
  have hle := totalOps_le cost B D T hDT
  rw [pairwiseRankingOps_eq_div]
  have heven : 2 ∣ B * (B - 1) := Nat.even_mul_pred_self B |>.two_dvd
  have := Nat.mul_div_cancel' heven
  have hassoc : 2 * (2 + cost.cInd + cost.cPol) * (D + T) =
      2 * ((2 + cost.cInd + cost.cPol) * (D + T)) := mul_assoc _ _ _
  have hstep : 2 * ((2 + cost.cInd + cost.cPol) * (D + T)) < B - 1 := by omega
  have hstrict : 2 * ((2 + cost.cInd + cost.cPol) * (B * (D + T))) < B * (B - 1) := by
    have hre : 2 * ((2 + cost.cInd + cost.cPol) * (B * (D + T))) =
        B * (2 * ((2 + cost.cInd + cost.cPol) * (D + T))) := by ring
    rw [hre]
    exact Nat.mul_lt_mul_of_pos_left hstep (by omega)
  omega

/-- **Asymptotic separation (`main.tex`, Abstract, Section 1 line 93, Section 5.1)**:
for any fixed `(D, T)` and per-document indicator/polarization costs, GoldenRetriever's linear
complexity is strictly `o(C(B, 2))` compared with quadratic pairwise ranking as `B → ∞`. -/
theorem totalOps_isLittleO_pairwiseRankingOps (cost : GoldenRetrieverCost) (D T : ℕ) :
    (fun B : ℕ => (totalOps cost B D T : ℝ)) =o[atTop]
      (fun B : ℕ => (pairwiseRankingOps B : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set K : ℕ := 2 * D + cost.cInd + cost.cPol + T
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * (K : ℝ) / c)
  filter_upwards [Filter.eventually_ge_atTop (max 2 N)] with B hB
  have hB2 : 2 ≤ B := (le_max_left 2 N).trans hB
  have hBN : N ≤ B := (le_max_right 2 N).trans hB
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  simp only [Real.norm_natCast]
  have htot : totalOps cost B D T ≤ K * B := by
    rw [totalOps_eq, thresholdOps_eq, polarizationOps_eq, extractionOps_eq]
    have hsim := similarityOps_le B D
    dsimp only [K]
    nlinarith
  have htotR : (totalOps cost B D T : ℝ) ≤ (K : ℝ) * (B : ℝ) := by exact_mod_cast htot
  have hpairR : ((B : ℝ) * (B : ℝ)) ≤ 4 * (pairwiseRankingOps B : ℝ) := by
    exact_mod_cast sq_le_four_mul_pairwiseRankingOps hB2
  have hKB : 4 * (K : ℝ) < c * (B : ℝ) := by
    have h1 : 4 * (K : ℝ) / c < (B : ℝ) := hN.trans_le (Nat.cast_le.mpr hBN)
    have h1' := (div_lt_iff₀ hc).mp h1
    linarith
  have h2 : 4 * ((K : ℝ) * (B : ℝ)) ≤ c * ((B : ℝ) * (B : ℝ)) := by nlinarith [hBpos]
  nlinarith

end Papers.arxiv_2607_29019
