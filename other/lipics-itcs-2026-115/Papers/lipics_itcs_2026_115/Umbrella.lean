/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalPapers Contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pratik Shastri, "Lower Bounds for
   Noncommutative Circuits with Low Syntactic Degree", lipics-itcs-2026-115, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2026.115. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2026_115.SyntacticDegree
public import Papers.lipics_itcs_2026_115.PalindromeXY
public import Papers.lipics_itcs_2026_115.LowerBound
public import Papers.lipics_itcs_2026_115.OrderedSymmetric
import CslibFrontier.Computability.Circuit.Program

/-!
# Lower Bounds for Noncommutative Circuits with Low Syntactic Degree

Root module for the Lean 4 formalization of Pratik Shastri, *Lower Bounds for Noncommutative
Circuits with Low Syntactic Degree* (`lipics-itcs-2026-115`, ITCS 2026).

## Modules

* `Papers.«lipics-itcs-2026-115».SyntacticDegree`: wire syntactic degree, the set `D_Ψ` of
  distinct syntactic degrees, polynomial degree upper bounds, and the `log₂ d` distinct-degree
  path bound.
* `Papers.«lipics-itcs-2026-115».PalindromeXY`: the two-alphabet palindrome polynomial
  `Pal_{n, d}(X, Y)`, the five-part `X, Y`-separated word decomposition, `Y`-coefficient
  extraction `coeffY`, and the `FreeAlgebra` dimension lower bound.
* `Papers.«lipics-itcs-2026-115».LowerBound`: Claim 7, Theorem 6, Corollary 8 (Theorem 2),
  Corollary 10 (Theorem 3), and Corollary 11 (Theorem 4).
* `Papers.«lipics-itcs-2026-115».OrderedSymmetric`: ordered symmetric polynomials `OS_n^m`,
  their explicit `O(n log² n)`-size algebraic-FFT circuit family `osCircuit` of syntactic degree
  `2^k`, and exact evaluation/degree proofs.
* This umbrella module additionally provides constructive non-vacuity witnesses (`palXYCircuit`
  and Section 4–5 witness theorems) jointly inhabiting every headline theorem's hypotheses.
-/

public section

namespace Papers.lipics_itcs_2026_115

open Cslib.Circuits FreeAlgebra Asymptotics Filter

section NonVacuityWitnesses

private theorem palXY_zero (K : Type*) [CommSemiring K] (n : ℕ) :
    palXY K n 0 = 1 := by
  rw [palXY_eq_sum_lift]
  simp [Finset.univ_unique]

private theorem palXY_succ (K : Type*) [CommSemiring K] (n d : ℕ) :
    palXY K n (d + 1) =
      ∑ i : Fin n, ι K (Sum.inl i) * palXY K n d * ι K (Sum.inr i) := by
  rw [palXY_eq_sum_lift, palXY_eq_sum_lift, ← (Fin.consEquiv fun _ => Fin n).sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hL : (Sum.inl : Fin n → Fin n ⊕ Fin n) ∘ Fin.cons i u =
      Fin.cons (Sum.inl i) (Sum.inl ∘ u) := by
    ext j; induction j using Fin.cases <;> rfl
  have hR : (Sum.inr : Fin n → Fin n ⊕ Fin n) ∘ (Fin.cons i u ∘ Fin.rev) =
      Fin.cons (Sum.inr i) (Sum.inr ∘ u) ∘ Fin.rev := by
    ext j; simp only [Function.comp_apply]; induction Fin.rev j using Fin.cases <;> rfl
  rw [Fin.consEquiv_apply, hL, hR, FreeMonoid.ofFn_cons, FreeMonoid.ofFn_cons_comp_rev]
  simp only [map_mul, FreeMonoid.lift_eval_of, mul_assoc, Function.comp_assoc]

private theorem fin_append_zero {U : Type*} (u v : Fin 1 → U) :
    Fin.append u v 0 = u 0 := rfl

private theorem fin_append_one {U : Type*} (u v : Fin 1 → U) :
    Fin.append u v 1 = v 0 := rfl

private def oneGateK {K : Type*} {n : ℕ} (op : ArithOp K)
    (args : Fin (ArithOp.arity K op) → Fin n) : Circuit (arithSignature K) n 1 :=
  ⟨.gate .empty ⟨op, fun a => .input (args a)⟩, fun _ => .gate 0⟩

private theorem eval_oneGateK {K U : Type*} (I : Interpretation (arithSignature K) U) {n : ℕ}
    (op : ArithOp K) (args : Fin (ArithOp.arity K op) → Fin n) (x : Fin n → U) (j : Fin 1) :
    (oneGateK op args).eval I x j = I op fun a => x (args a) :=
  rfl

private theorem synDeg_oneGateK {K : Type*} {n : ℕ} (op : ArithOp K)
    (args : Fin (ArithOp.arity K op) → Fin n) (init : Fin n → ℕ) (D : ℕ)
    (hinit : ∀ i, init i ≤ D) (hgate : synDegInterpretation K op (fun a => init (args a)) ≤ D)
    (w : Wire n (oneGateK op args).size) :
    (oneGateK op args).program.trace (synDegInterpretation K) init w ≤ D := by
  cases w with
  | input i => exact hinit i
  | gate j => fin_cases j; exact hgate

private theorem synDeg_wiring {K : Type*} {n m : ℕ} (f : Fin m → Fin n)
    (init : Fin n → ℕ) (D : ℕ) (hinit : ∀ i, init i ≤ D)
    (w : Wire n (Circuit.wiring (arithSignature K) f).size) :
    (Circuit.wiring (arithSignature K) f).program.trace (synDegInterpretation K) init w ≤ D := by
  cases w with
  | input i => exact hinit i
  | gate j => exact j.elim0

private theorem synDeg_append {K : Type*} {n m₁ m₂ : ℕ}
    {c₁ : Circuit (arithSignature K) n m₁} {c₂ : Circuit (arithSignature K) n m₂}
    {init : Fin n → ℕ} {D : ℕ}
    (h1 : ∀ w, c₁.program.trace (synDegInterpretation K) init w ≤ D)
    (h2 : ∀ w, c₂.program.trace (synDegInterpretation K) init w ≤ D)
    (w : Wire n (c₁.append c₂).size) :
    (c₁.append c₂).program.trace (synDegInterpretation K) init w ≤ D := by
  cases w with
  | input i => rw [Program.trace_input]; exact h1 (.input i)
  | gate j =>
    induction j using Fin.addCases with
    | left j₁ =>
      change (c₁.program.append Wire.input c₂.program).trace (synDegInterpretation K) init
        ((Wire.gate j₁).castAdd c₂.size) ≤ D
      rw [Program.trace_append_castAdd]
      exact h1 (.gate j₁)
    | right j₂ =>
      change (c₁.program.append Wire.input c₂.program).trace (synDegInterpretation K) init
        (Program.appendedWire Wire.input (.gate j₂)) ≤ D
      rw [Program.trace_append_appendedWire]
      exact h2 (.gate j₂)

private theorem synDeg_comp {K : Type*} {n k m : ℕ}
    {c₁ : Circuit (arithSignature K) n k} {c₂ : Circuit (arithSignature K) k m}
    {init : Fin n → ℕ} {D : ℕ}
    (h1 : ∀ w, c₁.program.trace (synDegInterpretation K) init w ≤ D)
    (h2 : ∀ w, c₂.program.trace (synDegInterpretation K)
      (c₁.eval (synDegInterpretation K) init) w ≤ D)
    (w : Wire n (c₂.comp c₁).size) :
    (c₂.comp c₁).program.trace (synDegInterpretation K) init w ≤ D := by
  cases w with
  | input i => rw [Program.trace_input]; exact h1 (.input i)
  | gate j =>
    induction j using Fin.addCases with
    | left j₁ =>
      change (c₁.program.append c₁.outputs c₂.program).trace (synDegInterpretation K) init
        ((Wire.gate j₁).castAdd c₂.size) ≤ D
      rw [Program.trace_append_castAdd]
      exact h1 (.gate j₁)
    | right j₂ =>
      change (c₁.program.append c₁.outputs c₂.program).trace (synDegInterpretation K) init
        (Program.appendedWire c₁.outputs (.gate j₂)) ≤ D
      rw [Program.trace_append_appendedWire]
      exact h2 (.gate j₂)

private def palStepCircuit (K : Type*) [Zero K] (n : ℕ) :
    (k : ℕ) → (Fin k → Fin n) → Circuit (arithSignature K) (1 + (n + n)) 1
  | 0, _ => oneGateK (.const 0) Fin.elim0
  | k + 1, sel =>
    let prev := palStepCircuit K n k (sel ∘ Fin.castSucc)
    let xSel : Circuit (arithSignature K) (1 + (n + n)) 1 :=
      Circuit.wiring _ fun _ => Fin.natAdd 1 (finSumFinEquiv (Sum.inl (sel (Fin.last k))))
    let ySel : Circuit (arithSignature K) (1 + (n + n)) 1 :=
      Circuit.wiring _ fun _ => Fin.natAdd 1 (finSumFinEquiv (Sum.inr (sel (Fin.last k))))
    let pWire : Circuit (arithSignature K) (1 + (n + n)) 1 :=
      Circuit.wiring _ fun _ => Fin.castAdd (n + n) 0
    let left := (oneGateK .mul id).comp (xSel.append pWire)
    let term := (oneGateK .mul id).comp (left.append ySel)
    (oneGateK .add id).comp (prev.append term)

private theorem eval_palStepCircuit {K R : Type*} [Zero K] [Semiring R] (c : K → R)
    (hc : c 0 = 0) (n : ℕ) {k : ℕ} (sel : Fin k → Fin n) (y : Fin (1 + (n + n)) → R) :
    (palStepCircuit K n k sel).eval (arithInterpretationWith K c) y 0 =
      ∑ i : Fin k, y (Fin.natAdd 1 (finSumFinEquiv (Sum.inl (sel i)))) *
        y (Fin.castAdd (n + n) 0) * y (Fin.natAdd 1 (finSumFinEquiv (Sum.inr (sel i)))) := by
  induction k with
  | zero =>
    simp [palStepCircuit, eval_oneGateK, arithInterpretationWith, hc]
  | succ k ih =>
    rw [palStepCircuit, Circuit.eval_comp, eval_oneGateK, Fin.sum_univ_castSucc]
    simp only [arithInterpretationWith, id_eq, Circuit.eval_append, Circuit.eval_comp,
      Circuit.eval_wiring, fin_append_zero, fin_append_one]
    rw [ih]
    rfl

private theorem synDeg_palStepCircuit (K : Type*) [Zero K] (n : ℕ) {k : ℕ} (sel : Fin k → Fin n)
    (init : Fin (1 + (n + n)) → ℕ) (d : ℕ)
    (h0 : init (Fin.castAdd (n + n) 0) ≤ 2 * d)
    (hxy : ∀ i, init (Fin.natAdd 1 i) ≤ 1) :
    (∀ w, (palStepCircuit K n k sel).program.trace (synDegInterpretation K) init w ≤
        2 * (d + 1)) ∧
      (palStepCircuit K n k sel).eval (synDegInterpretation K) init 0 ≤ 2 * (d + 1) := by
  have hinit_le : ∀ i, init i ≤ 2 * (d + 1) := fun i => by
    induction i using Fin.addCases with
    | left l => fin_cases l; exact h0.trans (by omega)
    | right r => exact (hxy r).trans (by omega)
  induction k with
  | zero =>
    refine ⟨synDeg_oneGateK (K := K) (.const 0) Fin.elim0 init (2 * (d + 1)) hinit_le (by simp),
      ?_⟩
    simp [palStepCircuit, eval_oneGateK]
  | succ k ih =>
    rcases ih (sel ∘ Fin.castSucc) with ⟨ih_all, ih_out⟩
    set xSel : Circuit (arithSignature K) (1 + (n + n)) 1 :=
      Circuit.wiring _ fun _ => Fin.natAdd 1 (finSumFinEquiv (Sum.inl (sel (Fin.last k))))
    set ySel : Circuit (arithSignature K) (1 + (n + n)) 1 :=
      Circuit.wiring _ fun _ => Fin.natAdd 1 (finSumFinEquiv (Sum.inr (sel (Fin.last k))))
    set pWire : Circuit (arithSignature K) (1 + (n + n)) 1 :=
      Circuit.wiring _ fun _ => Fin.castAdd (n + n) 0
    set left := (oneGateK (K := K) .mul id).comp (xSel.append pWire)
    set term := (oneGateK (K := K) .mul id).comp (left.append ySel)
    have hleft_out : left.eval (synDegInterpretation K) init 0 ≤ 2 * d + 1 := by
      simp only [left, Circuit.eval_comp, eval_oneGateK, synDegInterpretation_mul, id_eq,
        Circuit.eval_append, fin_append_zero, fin_append_one, xSel, pWire, Circuit.eval_wiring]
      exact (Nat.add_le_add (hxy _) h0).trans (by omega)
    have hleft_all : ∀ w, left.program.trace (synDegInterpretation K) init w ≤ 2 * (d + 1) :=
      synDeg_comp
        (synDeg_append (synDeg_wiring _ _ _ hinit_le) (synDeg_wiring _ _ _ hinit_le))
        (synDeg_oneGateK .mul id _ _
          (fun a => by
            fin_cases a
            · simp only [Circuit.eval_append, xSel, Circuit.eval_wiring]
              exact (hxy _).trans (by omega)
            · simp only [Circuit.eval_append, pWire, Circuit.eval_wiring]
              exact h0.trans (by omega))
          (by simpa [left, Circuit.eval_comp, eval_oneGateK, id_eq] using
            hleft_out.trans (by omega)))
    have hterm_out : term.eval (synDegInterpretation K) init 0 ≤ 2 * (d + 1) := by
      simp only [term, Circuit.eval_comp, eval_oneGateK, synDegInterpretation_mul, id_eq,
        Circuit.eval_append, fin_append_zero, fin_append_one, ySel, Circuit.eval_wiring]
      exact (Nat.add_le_add hleft_out (hxy _)).trans (by omega)
    have hterm_all : ∀ w, term.program.trace (synDegInterpretation K) init w ≤ 2 * (d + 1) :=
      synDeg_comp
        (synDeg_append hleft_all (synDeg_wiring _ _ _ hinit_le))
        (synDeg_oneGateK .mul id _ _
          (fun a => by
            fin_cases a
            · simp only [Circuit.eval_append]
              exact hleft_out.trans (by omega)
            · simp only [Circuit.eval_append, ySel, Circuit.eval_wiring]
              exact (hxy _).trans (by omega))
          (by simpa [term, Circuit.eval_comp, eval_oneGateK, id_eq] using hterm_out))
    refine ⟨?_, ?_⟩
    · exact synDeg_comp (synDeg_append ih_all hterm_all)
        (synDeg_oneGateK .add id _ _
          (fun a => by
            fin_cases a
            · simp only [Circuit.eval_append]; exact ih_out
            · simp only [Circuit.eval_append]; exact hterm_out)
          (by
            simp only [synDegInterpretation_add, id_eq, Circuit.eval_append]
            exact max_le ih_out hterm_out))
    · simp only [palStepCircuit, Circuit.eval_comp, eval_oneGateK, synDegInterpretation_add, id_eq,
        Circuit.eval_append]
      exact max_le ih_out hterm_out

/-- Constructive linear-size circuit computing `Pal_{n, d}(X, Y)` with syntactic degree at most
`2 * d` (for `d ≥ 1`, and every gate `0` at `d = 0`). -/
def palXYCircuit (K : Type*) [Zero K] [One K] (n : ℕ) :
    ℕ → Circuit (arithSignature K) (n + n) 1
  | 0 => oneGateK (.const 1) Fin.elim0
  | d + 1 =>
    (palStepCircuit K n n id).comp
      ((palXYCircuit K n d).append (Circuit.wiring (arithSignature K) id))

/-- `palXYCircuit K n d` has size `(3 * n + 1) * d + 1` (each step uses `3 * n + 1` gates). -/
theorem size_palXYCircuit (K : Type*) [Zero K] [One K] (n d : ℕ) :
    (palXYCircuit K n d).size = (3 * n + 1) * d + 1 := by
  have hstep : ∀ (k : ℕ) (sel : Fin k → Fin n),
      (palStepCircuit K n k sel).size = 3 * k + 1 := by
    intro k sel
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [palStepCircuit, Circuit.size_comp, Circuit.size_append, Circuit.size_wiring,
        oneGateK, ih]
      omega
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [palXYCircuit, Circuit.size_comp, Circuit.size_append, Circuit.size_wiring, ih, hstep]
    ring

/-- Every `palXYCircuit K n d` computes `Pal_{n, d}(X, Y)`. -/
theorem computesPalXY_palXYCircuit (K : Type*) [CommSemiring K] (n d : ℕ) :
    ComputesPalXY (palXYCircuit K n d) d := by
  rw [computesPalXY_iff_liftFinSum, liftFinSum_noncommPolynomial]
  induction d with
  | zero =>
    simp [palXYCircuit, eval_oneGateK, arithInterpretationWith, palXY_zero]
  | succ d ih =>
    rw [palXYCircuit, Circuit.eval_comp, eval_palStepCircuit _ (map_zero _) n id, palXY_succ]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Circuit.eval_append, Circuit.eval_wiring, Fin.append_left, Fin.append_right,
      Function.comp_apply, id_eq, ih, Equiv.symm_apply_apply]

/-- Wire syntactic degree upper bound for `palXYCircuit K n d`. -/
theorem wireSynDeg_palXYCircuit_le (K : Type*) [Zero K] [One K] (n d : ℕ) :
    (∀ w, wireSynDeg (palXYCircuit K n d).program w ≤ max 1 (2 * d)) ∧
      wireSynDeg (palXYCircuit K n d).program ((palXYCircuit K n d).outputs 0) ≤ 2 * d := by
  induction d with
  | zero =>
    refine ⟨synDeg_oneGateK (K := K) (.const 1) Fin.elim0 _ 1 (fun _ => le_rfl) (by simp), ?_⟩
    exact Nat.zero_le _
  | succ d ih =>
    rcases ih with ⟨ih_all, ih_out⟩
    set prev := (palXYCircuit K n d).append (Circuit.wiring (arithSignature K) id)
    have hprev_all : ∀ w, wireSynDeg prev.program w ≤ 2 * (d + 1) :=
      synDeg_append (fun w => (ih_all w).trans (by omega))
        (synDeg_wiring _ _ _ (fun _ => by omega))
    have hprev_out0 : prev.eval (synDegInterpretation K) (fun _ => 1) (Fin.castAdd (n + n) 0) ≤
        2 * d := by
      simp only [prev, Circuit.eval_append, Fin.append_left]
      exact ih_out
    have hprev_out_xy : ∀ i,
        prev.eval (synDegInterpretation K) (fun _ => 1) (Fin.natAdd 1 i) ≤ 1 := by
      intro i
      simp [prev, Circuit.eval_append, Fin.append_right]
    obtain ⟨hstep_all, hstep_out⟩ :=
      synDeg_palStepCircuit K n id (prev.eval (synDegInterpretation K) (fun _ => 1)) d
        hprev_out0 hprev_out_xy
    have hout_eq :
        wireSynDeg (palXYCircuit K n (d + 1)).program ((palXYCircuit K n (d + 1)).outputs 0) =
          (palStepCircuit K n n id).eval (synDegInterpretation K)
            (prev.eval (synDegInterpretation K) (fun _ => 1)) 0 := by
      change (palXYCircuit K n (d + 1)).eval (synDegInterpretation K) (fun _ => 1) 0 = _
      rw [palXYCircuit, Circuit.eval_comp]
    refine ⟨fun w => (synDeg_comp hprev_all hstep_all w).trans (by omega), ?_⟩
    rw [hout_eq]
    exact hstep_out

/-- For `d ≥ 1`, `palXYCircuit K n d` has syntactic degree at most `2 * d`. -/
theorem circuitSyntacticDegree_palXYCircuit_le (K : Type*) [Zero K] [One K] (n d : ℕ)
    (hd : 1 ≤ d) : circuitSyntacticDegree (palXYCircuit K n d) ≤ 2 * d :=
  circuitSyntacticDegree_le _ fun w => by
    have h := (wireSynDeg_palXYCircuit_le K n d).1 w
    omega

/-- Joint non-vacuity witness for **Theorem 6** on `palXYCircuit ℚ 2 2`. -/
theorem witness_theorem_6 :
    ∃ (n d : ℕ) (c : Circuit (arithSignature ℚ) (n + n) 1),
      1 ≤ n ∧ 1 ≤ d ∧ ComputesPalXY c d ∧
        2 ≤ (circuitSyntacticDegrees c).card ∧
          (((circuitSyntacticDegrees c).card : ℝ) - 1) *
              (n : ℝ) ^ (((d : ℝ) - 2) / (((circuitSyntacticDegrees c).card : ℝ) - 1)) -
            2 * ((circuitSyntacticDegrees c).card : ℝ) + 2 ≤ (c.size : ℝ) := by
  refine ⟨2, 2, palXYCircuit ℚ 2 2, by omega, by omega, computesPalXY_palXYCircuit ℚ 2 2, ?_⟩
  exact theorem_6 (K := ℚ) (by omega) (by omega) (palXYCircuit ℚ 2 2)
    (computesPalXY_palXYCircuit ℚ 2 2)

private theorem palXY_isLittleO_deg :
    (fun n : ℕ => (circuitSyntacticDegree (palXYCircuit ℚ n n) : ℝ)) =o[atTop]
      (fun n : ℕ => (n : ℝ) * Real.log (n : ℝ)) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [hlog.eventually (eventually_gt_atTop (3 / ε)), eventually_ge_atTop 2] with
    n hn_log hn2
  have hn1 : 1 ≤ n := by omega
  have hdeg_le : (circuitSyntacticDegree (palXYCircuit ℚ n n) : ℝ) ≤ 2 * (n : ℝ) := by
    exact_mod_cast circuitSyntacticDegree_palXYCircuit_le ℚ n n hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have h3_lt : 3 < ε * Real.log (n : ℝ) := (div_lt_iff₀' hε).mp hn_log
  have hmul : 2 * (n : ℝ) ≤ ε * ((n : ℝ) * Real.log (n : ℝ)) := by
    nlinarith
  have hlog_ge0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact hdeg_le.trans hmul

private theorem palXY_isLittleO_card :
    (fun n : ℕ => ((circuitSyntacticDegrees (palXYCircuit ℚ n n)).card : ℝ)) =o[atTop]
      (fun n : ℕ => (n : ℝ) * Real.log (n : ℝ)) := by
  have hone : (fun _ : ℕ => (1 : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) * Real.log (n : ℝ)) := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [eventually_ge_atTop (Nat.ceil (Real.exp 1) + Nat.ceil (1 / ε) + 2)] with
      n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) :=
      (Real.le_log_iff_exp_le hn_pos).mpr
        ((Nat.le_ceil (Real.exp 1)).trans (by exact_mod_cast (by omega : _)))
    have hinv_le : 1 / ε ≤ (n : ℝ) :=
      (Nat.le_ceil (1 / ε)).trans (by exact_mod_cast (by omega : _))
    have h1 : 1 ≤ ε * (n : ℝ) := (div_le_iff₀' hε).mp hinv_le
    rw [Real.norm_of_nonneg zero_le_one, Real.norm_of_nonneg (by positivity)]
    nlinarith
  refine Asymptotics.IsBigO.trans_isLittleO ?_ (palXY_isLittleO_deg.add hone)
  refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
  have hle : ((circuitSyntacticDegrees (palXYCircuit ℚ n n)).card : ℝ) ≤
      (circuitSyntacticDegree (palXYCircuit ℚ n n) : ℝ) + 1 := by
    exact_mod_cast card_circuitSyntacticDegrees_le_succ (palXYCircuit ℚ n n)
  rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact hle

/-- Joint non-vacuity witness for **Corollary 8 / Theorem 2** on `n ↦ palXYCircuit ℚ n n` with
linear syntactic degree bound `α = 2`. -/
theorem witness_corollary_8 :
    ∃ (α : ℝ) (Ψ : (n : ℕ) → Circuit (arithSignature ℚ) (n + n) 1),
      0 < α ∧ (∀ᶠ n in atTop, ComputesPalXY (Ψ n) n) ∧
        (∀ᶠ n in atTop, (circuitSyntacticDegree (Ψ n) : ℝ) ≤ α * (n : ℝ)) ∧
        (∃ c : ℝ, 0 < c ∧
          (fun n : ℕ => (n : ℝ) ^ (1 + c)) =O[atTop] (fun n => ((Ψ n).size : ℝ))) := by
  refine ⟨2, fun n => palXYCircuit ℚ n n, by norm_num,
    Eventually.of_forall (fun n => computesPalXY_palXYCircuit ℚ n n), ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact_mod_cast circuitSyntacticDegree_palXYCircuit_le ℚ n n hn
  · refine corollary_8 (K := ℚ) (by norm_num : (0 : ℝ) < 2) _
      (Eventually.of_forall (fun n => computesPalXY_palXYCircuit ℚ n n)) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact_mod_cast circuitSyntacticDegree_palXYCircuit_le ℚ n n hn

/-- Joint non-vacuity witness for **Corollary 10 / Theorem 3** on `n ↦ palXYCircuit ℚ n n`. -/
theorem witness_corollary_10 :
    ∃ Ψ : (n : ℕ) → Circuit (arithSignature ℚ) (n + n) 1,
      (∀ᶠ n in atTop, ComputesPalXY (Ψ n) n) ∧
        ((fun n : ℕ => ((circuitSyntacticDegrees (Ψ n)).card : ℝ)) =o[atTop]
          (fun n : ℕ => (n : ℝ) * Real.log (n : ℝ))) ∧
        ((fun n : ℕ => (n : ℝ) * Real.log (n : ℝ)) =o[atTop] (fun n => ((Ψ n).size : ℝ))) :=
  ⟨fun n => palXYCircuit ℚ n n,
    Eventually.of_forall (fun n => computesPalXY_palXYCircuit ℚ n n),
    palXY_isLittleO_card,
    corollary_10 _ (Eventually.of_forall (fun n => computesPalXY_palXYCircuit ℚ n n))
      palXY_isLittleO_card⟩

/-- Joint non-vacuity witness for **Corollary 11 / Theorem 4** on `n ↦ palXYCircuit ℚ n n`. -/
theorem witness_corollary_11 :
    ∃ Ψ : (n : ℕ) → Circuit (arithSignature ℚ) (n + n) 1,
      (∀ᶠ n in atTop, ComputesPalXY (Ψ n) n) ∧
        ((fun n : ℕ => (circuitSyntacticDegree (Ψ n) : ℝ)) =o[atTop]
          (fun n : ℕ => (n : ℝ) * Real.log (n : ℝ))) ∧
        ((fun n : ℕ => (n : ℝ) * Real.log (n : ℝ)) =o[atTop] (fun n => ((Ψ n).size : ℝ))) :=
  ⟨fun n => palXYCircuit ℚ n n,
    Eventually.of_forall (fun n => computesPalXY_palXYCircuit ℚ n n),
    palXY_isLittleO_deg,
    corollary_11 _ (Eventually.of_forall (fun n => computesPalXY_palXYCircuit ℚ n n))
      palXY_isLittleO_deg⟩

/-- Concrete Section 5 witness: `osCircuit 2` (on `4` variables) simultaneously computes every
`OS_4^m` for `0 ≤ m ≤ 4`, has syntactic degree `4`, and size at most `720`. -/
theorem witness_osCircuit_2 :
    (osCircuit 2).size ≤ 720 ∧
      circuitSyntacticDegree (osCircuit 2) = 4 ∧
        ∀ m (hm : m ≤ 4),
          (osCircuit 2).noncommPolynomial ⟨4 - m, by omega⟩ = orderedSymmetric ℂ 4 m :=
  ⟨by simpa using size_osCircuit_le 2,
    by simpa using circuitSyntacticDegree_osCircuit 2,
    fun m hm => noncommPolynomial_osCircuit_eq_orderedSymmetric 2 m hm⟩

end NonVacuityWitnesses

end Papers.lipics_itcs_2026_115
