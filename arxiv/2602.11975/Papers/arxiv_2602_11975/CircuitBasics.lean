module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cornelius Brand, Radu Curticapean, Petteri
   Kaski, Baitian Li, Ian Orzel, Tim Seppelt, Jiaheng Wang, "Beyond Bilinear Complexity: What
   Works and What Breaks with Many Modes?", arXiv:2602.11975, https://arxiv.org/abs/2602.11975.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_11975.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-!
# Arithmetic Circuit Combinators, Essential-Variable Lower Bounds, and Fact B.2

This module develops the weighted-wire arithmetic circuit toolkit and proves foundational circuit
combinators, projection/equivalence monotonicity, essential-variable wire lower bounds, and
Fact B.2 (`fact:prod-res`), including both the exact `d ≥ 2` bound and the `d = 1` counterexample.

## Main definitions

* `ArithDAG`: multi-output topologically ordered weighted-wire arithmetic DAG.
* `ArithCircuit.composeInputs`: substitute circuit inputs by gates of a prefix DAG with exact
  wire count `D.size + C.size`.
* `ArithCircuit.substSimple`, `ArithCircuit.substScaled`: wire-count-preserving substitutions.
* `IsEssentialVar`: essential variables of a multivariate polynomial.

## Main results

* `circuitComplexity_le_of_isProjection`, `circuitComplexity_eq_of_isEquiv`: projection and
  equivalence invariance.
* `card_le_polyCircuitComplexity_of_essential`, `card_add_one_le_polyCircuitComplexity`: wire
  lower bounds from essential variables (giving `C(T_{K_2, n}) ≥ 2n + 1` for `n ≥ 2`).
* `card_le_circuitComplexity_of_isConcise`: conciseness lower bound `|X i| ≤ C(T)`.
* `isRestriction_of_kron_ne_zero`, `fact_prod_res_of_two_le`, `fact_prod_res_counterexample_d1`:
  Fact B.2 (`U ≤ U ⊗ V` and `C(U) ≤ C(U ⊗ V)` for `d ≥ 2`, with `d = 1` counterexample).
-/

public section

namespace Papers.arxiv_2602_11975

open scoped BigOperators
open Finset

/-! ### Basic gate helpers and circuit constructors -/

/-- Cast a gate's topological index bound along `i = j`. -/
@[expose] def ArithGate.cast {F σ : Type*} {i j : ℕ} (h : i = j) (g : ArithGate F σ i) :
    ArithGate F σ j :=
  h ▸ g

theorem ArithGate.wireCount_cast {F σ : Type*} {i j : ℕ} (h : i = j) (g : ArithGate F σ i) :
    (g.cast h).wireCount = g.wireCount := by
  subst h; rfl

/-- Shift wire indices of a gate by a constant offset `off`. -/
@[expose] def ArithGate.shift {F σ : Type*} (off : ℕ) {i : ℕ} :
    ArithGate F σ i → ArithGate F σ (off + i)
  | .input x => .input x
  | .const c => .const c
  | .add ws => .add (ws.map fun p => (⟨off + p.1.1, Nat.add_lt_add_left p.1.2 off⟩, p.2))
  | .mul ws => .mul (ws.map fun p => (⟨off + p.1.1, Nat.add_lt_add_left p.1.2 off⟩, p.2))

theorem ArithGate.wireCount_shift {F σ : Type*} (off : ℕ) {i : ℕ} (g : ArithGate F σ i) :
    (g.shift off).wireCount = g.wireCount := by
  cases g <;> simp [ArithGate.shift]

/-- A 1-gate, 0-wire circuit computing a constant `c : F`. -/
@[expose] def ArithCircuit.const {F σ : Type*} (c : F) : ArithCircuit F σ where
  numGates := 1
  gates _ := .const c
  output := 0

/-- A 1-gate, 0-wire circuit computing a variable `x : σ`. -/
@[expose] def ArithCircuit.var {F σ : Type*} (x : σ) : ArithCircuit F σ where
  numGates := 1
  gates _ := .input x
  output := 0

theorem ArithCircuit.size_const {F σ : Type*} (c : F) :
    (ArithCircuit.const (σ := σ) c).size = 0 := by
  simp [ArithCircuit.size_eq_sum, ArithCircuit.const]

theorem ArithCircuit.eval_const {F σ : Type*} [CommSemiring F] (c : F) :
    (ArithCircuit.const (σ := σ) c).eval = MvPolynomial.C c := by
  rw [ArithCircuit.eval_eq_evalGate]
  exact ArithCircuit.evalGate_const _ _ rfl

theorem ArithCircuit.size_var {F σ : Type*} (x : σ) :
    (ArithCircuit.var (F := F) x).size = 0 := by
  simp [ArithCircuit.size_eq_sum, ArithCircuit.var]

theorem ArithCircuit.eval_var {F σ : Type*} [CommSemiring F] (x : σ) :
    (ArithCircuit.var (F := F) x).eval = MvPolynomial.X x := by
  rw [ArithCircuit.eval_eq_evalGate]
  exact ArithCircuit.evalGate_input _ _ rfl

/-- Append a single new gate (with incoming wires pointing into `C`) as the new output of `C`. -/
@[expose] def ArithCircuit.appendGate {F σ : Type*} (C : ArithCircuit F σ)
    (g : ArithGate F σ C.numGates) : ArithCircuit F σ where
  numGates := C.numGates + 1
  gates i :=
    if h : i.1 < C.numGates then
      C.gates ⟨i.1, h⟩
    else
      g.cast (by omega)
  output := ⟨C.numGates, Nat.lt_succ_self _⟩

theorem ArithCircuit.size_appendGate {F σ : Type*} (C : ArithCircuit F σ)
    (g : ArithGate F σ C.numGates) :
    (C.appendGate g).size = C.size + g.wireCount := by
  change (∑ i : Fin (C.numGates + 1), ((C.appendGate g).gates i).wireCount) =
    C.size + g.wireCount
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [ArithCircuit.appendGate, i.2]
  · simp [ArithCircuit.appendGate, ArithGate.wireCount_cast]

theorem ArithCircuit.evalGate_appendGate_lt {F σ : Type*} [CommSemiring F]
    (C : ArithCircuit F σ) (g : ArithGate F σ C.numGates) (i : Fin C.numGates) :
    (C.appendGate g).evalGate ⟨i.1, Nat.lt_succ_of_lt i.2⟩ = C.evalGate i := by
  rcases i with ⟨n, hn⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hgate : (C.appendGate g).gates ⟨n, Nat.lt_succ_of_lt hn⟩ = C.gates ⟨n, hn⟩ := by
      simp [ArithCircuit.appendGate, hn]
    cases hg : C.gates ⟨n, hn⟩ with
    | input x =>
      rw [ArithCircuit.evalGate_input _ _ (hgate.trans hg), ArithCircuit.evalGate_input _ _ hg]
    | const c =>
      rw [ArithCircuit.evalGate_const _ _ (hgate.trans hg), ArithCircuit.evalGate_const _ _ hg]
    | add ws =>
      rw [ArithCircuit.evalGate_add _ _ (hgate.trans hg), ArithCircuit.evalGate_add _ _ hg]
      congr 1
      refine List.map_congr_left fun p _ => ?_
      exact congrArg (MvPolynomial.C p.2 * ·) (ih p.1.1 p.1.2 (Nat.lt_trans p.1.2 hn))
    | mul ws =>
      rw [ArithCircuit.evalGate_mul _ _ (hgate.trans hg), ArithCircuit.evalGate_mul _ _ hg]
      congr 1
      refine List.map_congr_left fun p _ => ?_
      exact congrArg (MvPolynomial.C p.2 * ·) (ih p.1.1 p.1.2 (Nat.lt_trans p.1.2 hn))

/-! ### Multi-output DAGs and input composition -/

/-- A multi-output DAG (a topologically ordered sequence of gates without a fixed output). -/
structure ArithDAG (F : Type*) (σ : Type*) where
  /-- Number of gates in the DAG. -/
  numGates : ℕ
  /-- Gate at index `i`. -/
  gates : ∀ i : Fin numGates, ArithGate F σ i.1

/-- Wire count of a multi-output DAG. -/
@[expose] def ArithDAG.size {F σ : Type*} (D : ArithDAG F σ) : ℕ :=
  ∑ i : Fin D.numGates, (D.gates i).wireCount

theorem ArithDAG.size_eq_sum {F σ : Type*} (D : ArithDAG F σ) :
    D.size = ∑ i : Fin D.numGates, (D.gates i).wireCount := rfl

/-- Evaluate gate `i` of a DAG as a formal polynomial. -/
@[expose] noncomputable def ArithDAG.evalGateAux {F σ : Type*} [CommSemiring F]
    (D : ArithDAG F σ) : ∀ (i : ℕ), i < D.numGates → MvPolynomial σ F
  | i, hi =>
    match D.gates ⟨i, hi⟩ with
    | .input x => MvPolynomial.X x
    | .const c => MvPolynomial.C c
    | .add ws =>
      (ws.map fun p => MvPolynomial.C p.2 * D.evalGateAux p.1.1 (Nat.lt_trans p.1.2 hi)).sum
    | .mul ws =>
      (ws.map fun p => MvPolynomial.C p.2 * D.evalGateAux p.1.1 (Nat.lt_trans p.1.2 hi)).prod
termination_by i => i

/-- Formal polynomial at gate `i` of `D`. -/
@[expose] noncomputable def ArithDAG.evalGate {F σ : Type*} [CommSemiring F]
    (D : ArithDAG F σ) (i : Fin D.numGates) : MvPolynomial σ F :=
  D.evalGateAux i.1 i.2

theorem ArithDAG.evalGate_input {F σ : Type*} [CommSemiring F]
    (D : ArithDAG F σ) (i : Fin D.numGates) {x : σ} (h : D.gates i = .input x) :
    D.evalGate i = MvPolynomial.X x := by
  unfold ArithDAG.evalGate ArithDAG.evalGateAux; rw [h]

theorem ArithDAG.evalGate_const {F σ : Type*} [CommSemiring F]
    (D : ArithDAG F σ) (i : Fin D.numGates) {c : F} (h : D.gates i = .const c) :
    D.evalGate i = MvPolynomial.C c := by
  unfold ArithDAG.evalGate ArithDAG.evalGateAux; rw [h]

theorem ArithDAG.evalGate_add {F σ : Type*} [CommSemiring F]
    (D : ArithDAG F σ) (i : Fin D.numGates) {ws : List (Fin i.1 × F)} (h : D.gates i = .add ws) :
    D.evalGate i =
      (ws.map fun p => MvPolynomial.C p.2 * D.evalGate ⟨p.1.1, Nat.lt_trans p.1.2 i.2⟩).sum := by
  unfold ArithDAG.evalGate; conv_lhs => unfold ArithDAG.evalGateAux
  rw [h]

theorem ArithDAG.evalGate_mul {F σ : Type*} [CommSemiring F]
    (D : ArithDAG F σ) (i : Fin D.numGates) {ws : List (Fin i.1 × F)} (h : D.gates i = .mul ws) :
    D.evalGate i =
      (ws.map fun p => MvPolynomial.C p.2 * D.evalGate ⟨p.1.1, Nat.lt_trans p.1.2 i.2⟩).prod := by
  unfold ArithDAG.evalGate; conv_lhs => unfold ArithDAG.evalGateAux
  rw [h]

/-- Turn a DAG with a designated output into a single-output circuit. -/
@[expose] def ArithDAG.toCircuit {F σ : Type*} (D : ArithDAG F σ) (out : Fin D.numGates) :
    ArithCircuit F σ where
  numGates := D.numGates
  gates := D.gates
  output := out

theorem ArithDAG.toCircuit_size {F σ : Type*} (D : ArithDAG F σ) (out : Fin D.numGates) :
    (D.toCircuit out).size = D.size := rfl

theorem ArithDAG.toCircuit_evalGate {F σ : Type*} [CommSemiring F] (D : ArithDAG F σ)
    (out i : Fin D.numGates) : (D.toCircuit out).evalGate i = D.evalGate i := by
  rcases i with ⟨n, hn⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases hg : D.gates ⟨n, hn⟩ with
    | input x =>
      have hg' : (D.toCircuit out).gates ⟨n, hn⟩ = .input x := hg
      exact (ArithCircuit.evalGate_input (D.toCircuit out) ⟨n, hn⟩ hg').trans
        (ArithDAG.evalGate_input D ⟨n, hn⟩ hg).symm
    | const c =>
      have hg' : (D.toCircuit out).gates ⟨n, hn⟩ = .const c := hg
      exact (ArithCircuit.evalGate_const (D.toCircuit out) ⟨n, hn⟩ hg').trans
        (ArithDAG.evalGate_const D ⟨n, hn⟩ hg).symm
    | add ws =>
      have hg' : (D.toCircuit out).gates ⟨n, hn⟩ = .add ws := hg
      refine (ArithCircuit.evalGate_add (D.toCircuit out) ⟨n, hn⟩ hg').trans ?_
      rw [ArithDAG.evalGate_add D ⟨n, hn⟩ hg]
      congr 1
      refine List.map_congr_left fun p _ =>
        congrArg (MvPolynomial.C p.2 * ·) (ih p.1.1 p.1.2 (Nat.lt_trans p.1.2 hn))
    | mul ws =>
      have hg' : (D.toCircuit out).gates ⟨n, hn⟩ = .mul ws := hg
      refine (ArithCircuit.evalGate_mul (D.toCircuit out) ⟨n, hn⟩ hg').trans ?_
      rw [ArithDAG.evalGate_mul D ⟨n, hn⟩ hg]
      congr 1
      refine List.map_congr_left fun p _ =>
        congrArg (MvPolynomial.C p.2 * ·) (ih p.1.1 p.1.2 (Nat.lt_trans p.1.2 hn))

theorem ArithDAG.toCircuit_eval {F σ : Type*} [CommSemiring F] (D : ArithDAG F σ)
    (out : Fin D.numGates) : (D.toCircuit out).eval = D.evalGate out :=
  D.toCircuit_evalGate out out

/-- Disjoint union of two DAGs: gates of `D₁` followed by shifted gates of `D₂`. -/
@[expose] def ArithDAG.append {F σ : Type*} (D₁ D₂ : ArithDAG F σ) : ArithDAG F σ where
  numGates := D₁.numGates + D₂.numGates
  gates i :=
    if h : i.1 < D₁.numGates then
      D₁.gates ⟨i.1, h⟩
    else
      ((D₂.gates ⟨i.1 - D₁.numGates, by have := i.2; omega⟩).shift D₁.numGates).cast
        (by dsimp; omega)

theorem ArithDAG.size_append {F σ : Type*} (D₁ D₂ : ArithDAG F σ) :
    (D₁.append D₂).size = D₁.size + D₂.size := by
  change (∑ i : Fin (D₁.numGates + D₂.numGates), ((D₁.append D₂).gates i).wireCount) =
    D₁.size + D₂.size
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [ArithDAG.append, i.2]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hnot : ¬ D₁.numGates + j.1 < D₁.numGates := by omega
    simp only [ArithDAG.append, Fin.val_natAdd, hnot, ↓reduceDIte, ArithGate.wireCount_cast,
      ArithGate.wireCount_shift]
    have hj : (⟨D₁.numGates + j.1 - D₁.numGates, by omega⟩ : Fin D₂.numGates) = j :=
      Fin.ext (Nat.add_sub_cancel_left _ _)
    exact congrArg (fun k : Fin D₂.numGates => (D₂.gates k).wireCount) hj

theorem ArithDAG.evalGate_append_left {F σ : Type*} [CommSemiring F]
    (D₁ D₂ : ArithDAG F σ) (i : Fin D₁.numGates) :
    (D₁.append D₂).evalGate ⟨i.1, Nat.lt_add_right D₂.numGates i.2⟩ = D₁.evalGate i := by
  rcases i with ⟨n, hn⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hgate : (D₁.append D₂).gates ⟨n, Nat.lt_add_right D₂.numGates hn⟩ = D₁.gates ⟨n, hn⟩ := by
      simp [ArithDAG.append, hn]
    cases hg : D₁.gates ⟨n, hn⟩ with
    | input x =>
      rw [ArithDAG.evalGate_input _ _ (hgate.trans hg), ArithDAG.evalGate_input _ _ hg]
    | const c =>
      rw [ArithDAG.evalGate_const _ _ (hgate.trans hg), ArithDAG.evalGate_const _ _ hg]
    | add ws =>
      rw [ArithDAG.evalGate_add _ _ (hgate.trans hg), ArithDAG.evalGate_add _ _ hg]
      congr 1
      refine List.map_congr_left fun p _ =>
        congrArg (MvPolynomial.C p.2 * ·) (ih p.1.1 p.1.2 (Nat.lt_trans p.1.2 hn))
    | mul ws =>
      rw [ArithDAG.evalGate_mul _ _ (hgate.trans hg), ArithDAG.evalGate_mul _ _ hg]
      congr 1
      refine List.map_congr_left fun p _ =>
        congrArg (MvPolynomial.C p.2 * ·) (ih p.1.1 p.1.2 (Nat.lt_trans p.1.2 hn))

theorem ArithDAG.evalGate_append_right {F σ : Type*} [CommSemiring F]
    (D₁ D₂ : ArithDAG F σ) (j : Fin D₂.numGates) :
    (D₁.append D₂).evalGate ⟨D₁.numGates + j.1, Nat.add_lt_add_left j.2 D₁.numGates⟩ =
      D₂.evalGate j := by
  rcases j with ⟨n, hn⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hgate : (D₁.append D₂).gates ⟨D₁.numGates + n, Nat.add_lt_add_left hn D₁.numGates⟩ =
        (D₂.gates ⟨n, hn⟩).shift D₁.numGates := by
      simp only [ArithDAG.append]
      have hnot : ¬ D₁.numGates + n < D₁.numGates := by omega
      simp only [hnot, ↓reduceDIte]
      have hEq : ∀ (j' : Fin D₂.numGates) (heq : D₁.numGates + j'.1 = D₁.numGates + n),
          j' = ⟨n, hn⟩ → ArithGate.cast heq ((D₂.gates j').shift D₁.numGates) =
            (D₂.gates ⟨n, hn⟩).shift D₁.numGates := by
        rintro _ _ rfl; rfl
      exact hEq _ _ (Fin.ext (Nat.add_sub_cancel_left _ _))
    cases hg : D₂.gates ⟨n, hn⟩ with
    | input x =>
      rw [hg] at hgate
      rw [ArithDAG.evalGate_input _ _ hgate, ArithDAG.evalGate_input _ _ hg]
    | const c =>
      rw [hg] at hgate
      rw [ArithDAG.evalGate_const _ _ hgate, ArithDAG.evalGate_const _ _ hg]
    | add ws =>
      rw [hg] at hgate
      rw [ArithDAG.evalGate_add _ _ hgate, ArithDAG.evalGate_add _ _ hg, List.map_map]
      congr 1
      refine List.map_congr_left fun p _ =>
        congrArg (MvPolynomial.C p.2 * ·) (ih p.1.1 p.1.2 (Nat.lt_trans p.1.2 hn))
    | mul ws =>
      rw [hg] at hgate
      rw [ArithDAG.evalGate_mul _ _ hgate, ArithDAG.evalGate_mul _ _ hg, List.map_map]
      congr 1
      refine List.map_congr_left fun p _ =>
        congrArg (MvPolynomial.C p.2 * ·) (ih p.1.1 p.1.2 (Nat.lt_trans p.1.2 hn))

/-- Helper gate constructor for `ArithCircuit.composeInputs`. -/
@[expose] def ArithCircuit.composeInputsGate {F σ τ : Type*} [Zero F] (D : ArithDAG F σ)
    (C : ArithCircuit F τ) (f : τ → Fin D.numGates ⊕ σ) (k : Fin C.numGates) :
    ArithGate F σ (D.numGates + k.1) :=
  let redirectLt : Fin k.1 → Fin (D.numGates + k.1) := fun p =>
    match C.gates ⟨p.1, Nat.lt_trans p.2 k.2⟩ with
    | .input y =>
      match f y with
      | .inl j => ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right _ _)⟩
      | .inr _ => ⟨D.numGates + p.1, Nat.add_lt_add_left p.2 D.numGates⟩
    | _ => ⟨D.numGates + p.1, Nat.add_lt_add_left p.2 D.numGates⟩
  match C.gates k with
  | .input y =>
    match f y with
    | .inl _ => .const (0 : F)
    | .inr x => .input x
  | .const c => .const c
  | .add ws => .add (ws.map fun p => (redirectLt p.1, p.2))
  | .mul ws => .mul (ws.map fun p => (redirectLt p.1, p.2))

private theorem ArithCircuit.wireCount_composeInputsGate {F σ τ : Type*} [Zero F]
    (D : ArithDAG F σ) (C : ArithCircuit F τ) (f : τ → Fin D.numGates ⊕ σ) (k : Fin C.numGates) :
    (ArithCircuit.composeInputsGate D C f k).wireCount = (C.gates k).wireCount := by
  unfold ArithCircuit.composeInputsGate
  cases C.gates k with
  | input y => cases hfy : f y <;> simp [hfy]
  | const _ => simp
  | add _ => simp
  | mul _ => simp

/-- Substitute input gates of `C` (on variables `τ`) with designated gates in a prefix DAG `D`
(on variables `σ`) or with variables in `σ`, with exact wire count `D.size + C.size`. -/
@[expose] def ArithCircuit.composeInputs {F σ τ : Type*} [Zero F] (D : ArithDAG F σ)
    (C : ArithCircuit F τ) (f : τ → Fin D.numGates ⊕ σ) : ArithCircuit F σ :=
  let redirect : Fin C.numGates → Fin (D.numGates + C.numGates) := fun k =>
    match C.gates k with
    | .input y =>
      match f y with
      | .inl j => ⟨j.1, Nat.lt_add_right C.numGates j.2⟩
      | .inr _ => ⟨D.numGates + k.1, Nat.add_lt_add_left k.2 D.numGates⟩
    | _ => ⟨D.numGates + k.1, Nat.add_lt_add_left k.2 D.numGates⟩
  { numGates := D.numGates + C.numGates
    gates := fun i =>
      if h : i.1 < D.numGates then
        D.gates ⟨i.1, h⟩
      else
        let k : Fin C.numGates := ⟨i.1 - D.numGates, by omega⟩
        (ArithCircuit.composeInputsGate D C f k).cast (by dsimp [k]; omega)
    output := redirect C.output }

theorem ArithCircuit.size_composeInputs {F σ τ : Type*} [Zero F]
    (D : ArithDAG F σ) (C : ArithCircuit F τ) (f : τ → Fin D.numGates ⊕ σ) :
    (C.composeInputs D f).size = D.size + C.size := by
  change (∑ i : Fin (D.numGates + C.numGates), ((C.composeInputs D f).gates i).wireCount) =
    D.size + C.size
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [ArithCircuit.composeInputs, i.2]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hnot : ¬ D.numGates + k.1 < D.numGates := by omega
    simp only [ArithCircuit.composeInputs, Fin.val_natAdd, hnot, ↓reduceDIte,
      ArithGate.wireCount_cast, ArithCircuit.wireCount_composeInputsGate]
    exact congrArg (fun j : Fin C.numGates => (C.gates j).wireCount)
      (Fin.ext (Nat.add_sub_cancel_left _ _))

theorem ArithCircuit.eval_composeInputs {F σ τ : Type*} [CommSemiring F]
    (D : ArithDAG F σ) (C : ArithCircuit F τ) (f : τ → Fin D.numGates ⊕ σ) :
    (C.composeInputs D f).eval =
      MvPolynomial.eval₂ MvPolynomial.C
        (fun y => Sum.elim D.evalGate MvPolynomial.X (f y)) C.eval := by
  let φ : MvPolynomial τ F →+* MvPolynomial σ F :=
    MvPolynomial.eval₂Hom MvPolynomial.C (fun y => Sum.elim D.evalGate MvPolynomial.X (f y))
  let C' := C.composeInputs D f
  have hD : ∀ (i : ℕ) (hi : i < D.numGates),
      C'.evalGate ⟨i, Nat.lt_add_right C.numGates hi⟩ = D.evalGate ⟨i, hi⟩ := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi
      have hgate : C'.gates ⟨i, Nat.lt_add_right C.numGates hi⟩ = D.gates ⟨i, hi⟩ := by
        simp [C', ArithCircuit.composeInputs, hi]
      cases hg : D.gates ⟨i, hi⟩ with
      | input x =>
        rw [ArithCircuit.evalGate_input _ _ (hgate.trans hg), ArithDAG.evalGate_input _ _ hg]
      | const c =>
        rw [ArithCircuit.evalGate_const _ _ (hgate.trans hg), ArithDAG.evalGate_const _ _ hg]
      | add ws =>
        rw [ArithCircuit.evalGate_add _ _ (hgate.trans hg), ArithDAG.evalGate_add _ _ hg]
        congr 1
        refine List.map_congr_left fun p _ =>
          congrArg (MvPolynomial.C p.2 * ·) (ih p.1.1 p.1.2 (Nat.lt_trans p.1.2 hi))
      | mul ws =>
        rw [ArithCircuit.evalGate_mul _ _ (hgate.trans hg), ArithDAG.evalGate_mul _ _ hg]
        congr 1
        refine List.map_congr_left fun p _ =>
          congrArg (MvPolynomial.C p.2 * ·) (ih p.1.1 p.1.2 (Nat.lt_trans p.1.2 hi))
  let red : Fin C.numGates → Fin (D.numGates + C.numGates) := fun k =>
    match C.gates k with
    | .input y =>
      match f y with
      | .inl j => ⟨j.1, Nat.lt_add_right C.numGates j.2⟩
      | .inr _ => ⟨D.numGates + k.1, Nat.add_lt_add_left k.2 D.numGates⟩
    | _ => ⟨D.numGates + k.1, Nat.add_lt_add_left k.2 D.numGates⟩
  have hC : ∀ (k : ℕ) (hk : k < C.numGates),
      C'.evalGate (red ⟨k, hk⟩) = φ (C.evalGate ⟨k, hk⟩) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      have hgate0 :
          C'.gates ⟨D.numGates + k, Nat.add_lt_add_left hk D.numGates⟩ =
            ArithCircuit.composeInputsGate D C f ⟨k, hk⟩ := by
        simp only [C', ArithCircuit.composeInputs]
        have hnot : ¬ D.numGates + k < D.numGates := by omega
        simp only [hnot, ↓reduceDIte]
        have hcast : ∀ (k₁ k₂ : Fin C.numGates) (_ : k₁ = k₂)
            (h' : D.numGates + k₁.1 = D.numGates + k₂.1),
            (ArithCircuit.composeInputsGate D C f k₁).cast h' =
              ArithCircuit.composeInputsGate D C f k₂ := by
          rintro k₁ _ rfl _; rfl
        exact hcast ⟨D.numGates + k - D.numGates, by omega⟩ ⟨k, hk⟩
          (Fin.ext (Nat.add_sub_cancel_left _ _)) (by dsimp; omega)
      cases hgk : C.gates ⟨k, hk⟩ with
      | input y =>
        rw [ArithCircuit.evalGate_input C ⟨k, hk⟩ hgk]
        simp only [φ, MvPolynomial.eval₂Hom_X', red, hgk]
        cases hfy : f y with
        | inl j => exact hD j.1 j.2
        | inr x =>
          simp only [ArithCircuit.composeInputsGate, hgk, hfy] at hgate0
          exact ArithCircuit.evalGate_input C' _ hgate0
      | const c =>
        rw [ArithCircuit.evalGate_const C ⟨k, hk⟩ hgk]
        simp only [φ, MvPolynomial.eval₂Hom_C, red, hgk]
        simp only [ArithCircuit.composeInputsGate, hgk] at hgate0
        exact ArithCircuit.evalGate_const C' _ hgate0
      | add ws =>
        rw [ArithCircuit.evalGate_add C ⟨k, hk⟩ hgk]
        simp only [ArithCircuit.composeInputsGate, hgk] at hgate0
        simp only [red, hgk]
        refine (ArithCircuit.evalGate_add C' ⟨D.numGates + k, Nat.add_lt_add_left hk D.numGates⟩
          hgate0).trans ?_
        rw [map_list_sum, List.map_map, List.map_map]
        congr 1
        refine List.map_congr_left fun p _ => ?_
        have hφC : ∀ a : F, φ (MvPolynomial.C a) = MvPolynomial.C a := fun a => by simp [φ]
        simp only [Function.comp_apply, map_mul, hφC]
        rw [← ih p.1.1 p.1.2 (Nat.lt_trans p.1.2 hk)]
        congr 1
        refine congrArg C'.evalGate (Fin.ext ?_)
        dsimp only [red]
        cases C.gates ⟨p.1.1, Nat.lt_trans p.1.2 hk⟩ with
        | input y => cases hfy : f y <;> simp [hfy]
        | const _ => rfl
        | add _ => rfl
        | mul _ => rfl
      | mul ws =>
        rw [ArithCircuit.evalGate_mul C ⟨k, hk⟩ hgk]
        simp only [ArithCircuit.composeInputsGate, hgk] at hgate0
        simp only [red, hgk]
        refine (ArithCircuit.evalGate_mul C' ⟨D.numGates + k, Nat.add_lt_add_left hk D.numGates⟩
          hgate0).trans ?_
        rw [map_list_prod, List.map_map, List.map_map]
        congr 1
        refine List.map_congr_left fun p _ => ?_
        have hφC : ∀ a : F, φ (MvPolynomial.C a) = MvPolynomial.C a := fun a => by simp [φ]
        simp only [Function.comp_apply, map_mul, hφC]
        rw [← ih p.1.1 p.1.2 (Nat.lt_trans p.1.2 hk)]
        congr 1
        refine congrArg C'.evalGate (Fin.ext ?_)
        dsimp only [red]
        cases C.gates ⟨p.1.1, Nat.lt_trans p.1.2 hk⟩ with
        | input y => cases hfy : f y <;> simp [hfy]
        | const _ => rfl
        | add _ => rfl
        | mul _ => rfl
  exact hC C.output.1 C.output.2

/-- Every multivariate polynomial is computed by some finite weighted-wire circuit. -/
theorem exists_arithCircuit_of_mvPolynomial {F σ : Type*} [CommSemiring F]
    (P : MvPolynomial σ F) : ∃ C : ArithCircuit F σ, C.eval = P := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨ArithCircuit.const a, ArithCircuit.eval_const a⟩
  | add p q hp hq =>
    rcases hp with ⟨Cp, rfl⟩
    rcases hq with ⟨Cq, rfl⟩
    let D₁ : ArithDAG F σ := ⟨Cp.numGates, Cp.gates⟩
    let D₂ : ArithDAG F σ := ⟨Cq.numGates, Cq.gates⟩
    let D := D₁.append D₂
    let base := D.toCircuit ⟨Cp.output.1, Nat.lt_add_right _ Cp.output.2⟩
    let ws : List (Fin base.numGates × F) :=
      [(⟨Cp.output.1, Nat.lt_add_right _ Cp.output.2⟩, 1),
       (⟨D₁.numGates + Cq.output.1, Nat.add_lt_add_left Cq.output.2 _⟩, 1)]
    let g : ArithGate F σ base.numGates := .add ws
    let C := base.appendGate g
    refine ⟨C, ?_⟩
    have hgOut : C.gates C.output = .add ws := by
      change (if h : base.numGates < base.numGates then base.gates ⟨base.numGates, h⟩
        else g.cast rfl) = .add ws
      rw [dite_eq_right_iff.mpr fun h => absurd h (Nat.lt_irrefl _)]
      rfl
    refine (ArithCircuit.evalGate_add C C.output hgOut).trans ?_
    have hsum :
        (ws.map fun (x : Fin base.numGates × F) => MvPolynomial.C x.2 *
            C.evalGate ⟨x.1.1, Nat.lt_trans x.1.2 C.output.2⟩).sum =
          C.evalGate ⟨Cp.output.1, Nat.lt_succ_of_lt (Nat.lt_add_right _ Cp.output.2)⟩ +
          C.evalGate ⟨D₁.numGates + Cq.output.1,
            Nat.lt_succ_of_lt (Nat.add_lt_add_left Cq.output.2 _)⟩ := by
      simp [ws]
    refine hsum.trans ?_
    have h1 := ArithCircuit.evalGate_appendGate_lt base g
      ⟨Cp.output.1, Nat.lt_add_right _ Cp.output.2⟩
    have h2 := ArithCircuit.evalGate_appendGate_lt base g
      ⟨D₁.numGates + Cq.output.1, Nat.add_lt_add_left Cq.output.2 _⟩
    rw [h1, h2]
    have h1' : base.evalGate ⟨Cp.output.1, Nat.lt_add_right _ Cp.output.2⟩ =
        D.evalGate ⟨Cp.output.1, Nat.lt_add_right _ Cp.output.2⟩ :=
      ArithDAG.toCircuit_evalGate D _ _
    have h2' : base.evalGate ⟨D₁.numGates + Cq.output.1, Nat.add_lt_add_left Cq.output.2 _⟩ =
        D.evalGate ⟨D₁.numGates + Cq.output.1, Nat.add_lt_add_left Cq.output.2 _⟩ :=
      ArithDAG.toCircuit_evalGate D _ _
    rw [h1', h2', ArithDAG.evalGate_append_left, ArithDAG.evalGate_append_right]
    exact congrArg₂ (· + ·) (ArithDAG.toCircuit_eval D₁ Cp.output).symm
      (ArithDAG.toCircuit_eval D₂ Cq.output).symm
  | mul_X p x hp =>
    rcases hp with ⟨Cp, rfl⟩
    let D₁ : ArithDAG F σ := ⟨Cp.numGates, Cp.gates⟩
    let D₂ : ArithDAG F σ := ⟨1, fun _ => .input x⟩
    let D := D₁.append D₂
    let base := D.toCircuit ⟨Cp.output.1, Nat.lt_add_right _ Cp.output.2⟩
    let ws : List (Fin base.numGates × F) :=
      [(⟨Cp.output.1, Nat.lt_add_right _ Cp.output.2⟩, 1),
       (⟨D₁.numGates + 0, Nat.add_lt_add_left Nat.zero_lt_one _⟩, 1)]
    let g : ArithGate F σ base.numGates := .mul ws
    let C := base.appendGate g
    refine ⟨C, ?_⟩
    have hgOut : C.gates C.output = .mul ws := by
      change (if h : base.numGates < base.numGates then base.gates ⟨base.numGates, h⟩
        else g.cast rfl) = .mul ws
      rw [dite_eq_right_iff.mpr fun h => absurd h (Nat.lt_irrefl _)]
      rfl
    refine (ArithCircuit.evalGate_mul C C.output hgOut).trans ?_
    have hprod :
        (ws.map fun (x : Fin base.numGates × F) => MvPolynomial.C x.2 *
            C.evalGate ⟨x.1.1, Nat.lt_trans x.1.2 C.output.2⟩).prod =
          C.evalGate ⟨Cp.output.1, Nat.lt_succ_of_lt (Nat.lt_add_right _ Cp.output.2)⟩ *
          C.evalGate ⟨D₁.numGates + 0,
            Nat.lt_succ_of_lt (Nat.add_lt_add_left Nat.zero_lt_one _)⟩ := by
      simp [ws]
    refine hprod.trans ?_
    have h1 := ArithCircuit.evalGate_appendGate_lt base g
      ⟨Cp.output.1, Nat.lt_add_right _ Cp.output.2⟩
    have h2 := ArithCircuit.evalGate_appendGate_lt base g
      ⟨D₁.numGates + 0, Nat.add_lt_add_left Nat.zero_lt_one _⟩
    rw [h1, h2]
    have h1' : base.evalGate ⟨Cp.output.1, Nat.lt_add_right _ Cp.output.2⟩ =
        D.evalGate ⟨Cp.output.1, Nat.lt_add_right _ Cp.output.2⟩ :=
      ArithDAG.toCircuit_evalGate D _ _
    have h2' : base.evalGate ⟨D₁.numGates + 0, Nat.add_lt_add_left Nat.zero_lt_one _⟩ =
        D.evalGate ⟨D₁.numGates + 0, Nat.add_lt_add_left Nat.zero_lt_one _⟩ :=
      ArithDAG.toCircuit_evalGate D _ _
    rw [h1', h2', ArithDAG.evalGate_append_left]
    have h2'' : D.evalGate ⟨D₁.numGates + 0, Nat.add_lt_add_left Nat.zero_lt_one _⟩ =
        D₂.evalGate ⟨0, Nat.zero_lt_one⟩ :=
      ArithDAG.evalGate_append_right D₁ D₂ ⟨0, Nat.zero_lt_one⟩
    rw [h2'']
    congr 1
    · exact (ArithDAG.toCircuit_eval D₁ Cp.output).symm
    · exact ArithDAG.evalGate_input D₂ ⟨0, Nat.zero_lt_one⟩ rfl

theorem exists_opt_arithCircuit {F σ : Type*} [CommSemiring F] (P : MvPolynomial σ F) :
    ∃ C : ArithCircuit F σ, C.eval = P ∧ C.size = polyCircuitComplexity P := by
  obtain ⟨C₀, hC₀⟩ := exists_arithCircuit_of_mvPolynomial P
  exact Nat.sInf_mem (⟨C₀.size, C₀, hC₀, rfl⟩ :
    {s : ℕ | ∃ C : ArithCircuit F σ, C.eval = P ∧ C.size = s}.Nonempty)

theorem polyCircuitComplexity_le_of_circuit {F σ : Type*} [CommSemiring F]
    {P : MvPolynomial σ F} (C : ArithCircuit F σ) (hC : C.eval = P) :
    polyCircuitComplexity P ≤ C.size :=
  Nat.sInf_le ⟨C, hC, rfl⟩

theorem circuitComplexity_le_of_circuit {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]
    {T : Tensor F X} (C : ArithCircuit F (Σ i, X i)) (hC : C.eval = T.toMvPolynomial) :
    circuitComplexity T ≤ C.size :=
  polyCircuitComplexity_le_of_circuit C hC

/-! ### Simple substitution and projection monotonicity -/

/-- Apply a simple substitution `sub : τ → F ⊕ σ` to the inputs of `C` with identical `size`. -/
@[expose] def ArithCircuit.substSimple {F σ τ : Type*} (C : ArithCircuit F τ)
    (sub : τ → F ⊕ σ) : ArithCircuit F σ where
  numGates := C.numGates
  gates i :=
    match C.gates i with
    | .input y => match sub y with | .inl c => .const c | .inr x => .input x
    | .const c => .const c
    | .add ws => .add ws
    | .mul ws => .mul ws
  output := C.output

theorem ArithCircuit.size_substSimple {F σ τ : Type*} (C : ArithCircuit F τ) (sub : τ → F ⊕ σ) :
    (C.substSimple sub).size = C.size := by
  simp only [ArithCircuit.size_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp [ArithCircuit.substSimple]
  cases C.gates i with
  | input y => cases hsy : sub y <;> simp [hsy]
  | const _ => rfl
  | add _ => rfl
  | mul _ => rfl

theorem ArithCircuit.eval_substSimple {F σ τ : Type*} [CommSemiring F]
    (C : ArithCircuit F τ) (sub : τ → F ⊕ σ) :
    (C.substSimple sub).eval =
      MvPolynomial.eval₂ MvPolynomial.C
        (fun y => Sum.elim MvPolynomial.C MvPolynomial.X (sub y)) C.eval := by
  let φ : MvPolynomial τ F →+* MvPolynomial σ F :=
    MvPolynomial.eval₂Hom MvPolynomial.C
      (fun y => Sum.elim MvPolynomial.C MvPolynomial.X (sub y))
  have h : ∀ (i : ℕ) (hi : i < C.numGates),
      (C.substSimple sub).evalGate ⟨i, hi⟩ = φ (C.evalGate ⟨i, hi⟩) := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi
      cases hg : C.gates ⟨i, hi⟩ with
      | input y =>
        rw [ArithCircuit.evalGate_input C _ hg]
        simp only [φ, MvPolynomial.eval₂Hom_X']
        cases hs : sub y with
        | inl c =>
          exact ArithCircuit.evalGate_const (C.substSimple sub) _
            (by dsimp [ArithCircuit.substSimple]; rw [hg]; dsimp only; rw [hs])
        | inr x =>
          exact ArithCircuit.evalGate_input (C.substSimple sub) _
            (by dsimp [ArithCircuit.substSimple]; rw [hg]; dsimp only; rw [hs])
      | const c =>
        have hg' : (C.substSimple sub).gates ⟨i, hi⟩ = .const c := by
          dsimp [ArithCircuit.substSimple]; rw [hg]
        rw [ArithCircuit.evalGate_const C _ hg, ArithCircuit.evalGate_const _ _ hg']
        simp [φ]
      | add ws =>
        have hg' : (C.substSimple sub).gates ⟨i, hi⟩ = .add ws := by
          dsimp [ArithCircuit.substSimple]; rw [hg]
        rw [ArithCircuit.evalGate_add C _ hg, ArithCircuit.evalGate_add _ _ hg',
          map_list_sum, List.map_map]
        congr 1
        refine List.map_congr_left fun p _ => ?_
        simp only [Function.comp_apply, map_mul, φ, MvPolynomial.eval₂Hom_C]
        rw [ih p.1.1 p.1.2 (Nat.lt_trans p.1.2 hi)]
      | mul ws =>
        have hg' : (C.substSimple sub).gates ⟨i, hi⟩ = .mul ws := by
          dsimp [ArithCircuit.substSimple]; rw [hg]
        rw [ArithCircuit.evalGate_mul C _ hg, ArithCircuit.evalGate_mul _ _ hg',
          map_list_prod, List.map_map]
        congr 1
        refine List.map_congr_left fun p _ => ?_
        simp only [Function.comp_apply, map_mul, φ, MvPolynomial.eval₂Hom_C]
        rw [ih p.1.1 p.1.2 (Nat.lt_trans p.1.2 hi)]
  exact h C.output.1 C.output.2

/-- Projection monotonicity: if `S ⪯_pro T`, then `C(S) ≤ C(T)`. -/
theorem circuitComplexity_le_of_isProjection {F : Type*} [CommSemiring F]
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {X : ι → Type*} {Y : κ → Type*} [∀ i, Fintype (X i)] [∀ j, Fintype (Y j)]
    {S : Tensor F X} {T : Tensor F Y} (h : IsProjection S T) :
    circuitComplexity S ≤ circuitComplexity T := by
  rcases h with ⟨σ, _, hEq⟩
  obtain ⟨C, hCe, hCs⟩ := exists_opt_arithCircuit T.toMvPolynomial
  have h1 : (C.substSimple σ).eval = S.toMvPolynomial := by
    rw [ArithCircuit.eval_substSimple, hCe]
    exact hEq
  calc circuitComplexity S
      ≤ (C.substSimple σ).size := circuitComplexity_le_of_circuit _ h1
    _ = C.size := ArithCircuit.size_substSimple C σ
    _ = circuitComplexity T := hCs

/-- Equivalence invariance: if `S ≅ T`, then `C(S) = C(T)`. -/
theorem circuitComplexity_eq_of_isEquiv {F : Type*} [CommSemiring F]
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {X : ι → Type*} {Y : κ → Type*} [∀ i, Fintype (X i)] [∀ j, Fintype (Y j)]
    {S : Tensor F X} {T : Tensor F Y} (h : IsEquiv S T) :
    circuitComplexity S = circuitComplexity T :=
  le_antisymm
    (circuitComplexity_le_of_isProjection h.isProjection)
    (circuitComplexity_le_of_isProjection h.symm.isProjection)

/-! ### Scaled variable substitution and Fact B.2 (`fact:prod-res`) -/

/-- Apply a scaled substitution `sub : τ → F ⊕ (F × σ)` by folding scalar factors into wire
weights, preserving `size` identically. -/
@[expose] def ArithCircuit.substScaled {F σ τ : Type*} [Mul F] (C : ArithCircuit F τ)
    (sub : τ → F ⊕ (F × σ)) : ArithCircuit F σ :=
  let wireWeight : ∀ (i : ℕ) (_ : i < C.numGates), (Fin i × F) → F :=
    fun _ hi p =>
      match C.gates ⟨p.1.1, Nat.lt_trans p.1.2 hi⟩ with
      | .input y => match sub y with | .inl _ => p.2 | .inr (a, _) => p.2 * a
      | _ => p.2
  { numGates := C.numGates
    gates := fun i =>
      match C.gates i with
      | .input y => match sub y with | .inl c => .const c | .inr (_, x) => .input x
      | .const c => .const c
      | .add ws => .add (ws.map fun p => (p.1, wireWeight i.1 i.2 p))
      | .mul ws => .mul (ws.map fun p => (p.1, wireWeight i.1 i.2 p))
    output := C.output }

theorem ArithCircuit.size_substScaled {F σ τ : Type*} [Mul F] (C : ArithCircuit F τ)
    (sub : τ → F ⊕ (F × σ)) : (C.substScaled sub).size = C.size := by
  simp only [ArithCircuit.size_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp [ArithCircuit.substScaled]
  cases C.gates i with
  | input y => cases hsy : sub y <;> simp [hsy]
  | const _ => rfl
  | add _ => simp
  | mul _ => simp

theorem ArithCircuit.evalGate_substScaled {F σ τ : Type*} [CommSemiring F]
    (C : ArithCircuit F τ) (sub : τ → F ⊕ (F × σ)) (i : Fin C.numGates)
    (hnotInput : ∀ y, C.gates i ≠ .input y) :
    (C.substScaled sub).evalGate i =
      MvPolynomial.eval₂ MvPolynomial.C
        (fun y => Sum.elim MvPolynomial.C (fun p => MvPolynomial.C p.1 * MvPolynomial.X p.2)
          (sub y)) (C.evalGate i) := by
  let φ : MvPolynomial τ F →+* MvPolynomial σ F :=
    MvPolynomial.eval₂Hom MvPolynomial.C
      (fun y => Sum.elim MvPolynomial.C (fun p => MvPolynomial.C p.1 * MvPolynomial.X p.2)
        (sub y))
  have hmain : ∀ (k : ℕ) (hk : k < C.numGates),
      (∀ y, C.gates ⟨k, hk⟩ ≠ .input y) →
      (C.substScaled sub).evalGate ⟨k, hk⟩ = φ (C.evalGate ⟨k, hk⟩) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk hni
      have hterm : ∀ (p : Fin k × F),
          MvPolynomial.C (match C.gates ⟨p.1.1, Nat.lt_trans p.1.2 hk⟩ with
            | .input y => match sub y with | .inl _ => p.2 | .inr (a, _) => p.2 * a
            | _ => p.2) * (C.substScaled sub).evalGate ⟨p.1.1, Nat.lt_trans p.1.2 hk⟩ =
          MvPolynomial.C p.2 * φ (C.evalGate ⟨p.1.1, Nat.lt_trans p.1.2 hk⟩) := by
        intro p
        dsimp only
        cases hgj : C.gates ⟨p.1.1, Nat.lt_trans p.1.2 hk⟩ with
        | input y =>
          rw [ArithCircuit.evalGate_input C _ hgj]
          simp only [φ, MvPolynomial.eval₂Hom_X']
          cases hsy : sub y with
          | inl c =>
            have hg' : (C.substScaled sub).gates ⟨p.1.1, Nat.lt_trans p.1.2 hk⟩ = .const c := by
              dsimp [ArithCircuit.substScaled]; rw [hgj]; dsimp only; rw [hsy]
            rw [ArithCircuit.evalGate_const (C.substScaled sub)
              ⟨p.1.1, Nat.lt_trans p.1.2 hk⟩ hg']
            rfl
          | inr ax =>
            rcases ax with ⟨a, x⟩
            have hg' : (C.substScaled sub).gates ⟨p.1.1, Nat.lt_trans p.1.2 hk⟩ = .input x := by
              dsimp [ArithCircuit.substScaled]; rw [hgj]; dsimp only; rw [hsy]
            rw [ArithCircuit.evalGate_input (C.substScaled sub)
              ⟨p.1.1, Nat.lt_trans p.1.2 hk⟩ hg', map_mul, mul_assoc]
            rfl
        | const c =>
          exact congrArg (MvPolynomial.C p.2 * ·)
            (ih p.1.1 p.1.2 (Nat.lt_trans p.1.2 hk) (by rw [hgj]; simp))
        | add ws =>
          exact congrArg (MvPolynomial.C p.2 * ·)
            (ih p.1.1 p.1.2 (Nat.lt_trans p.1.2 hk) (by rw [hgj]; simp))
        | mul ws =>
          exact congrArg (MvPolynomial.C p.2 * ·)
            (ih p.1.1 p.1.2 (Nat.lt_trans p.1.2 hk) (by rw [hgj]; simp))
      have hφC : ∀ a : F, φ (MvPolynomial.C a) = MvPolynomial.C a := fun a => by simp [φ]
      cases hgk : C.gates ⟨k, hk⟩ with
      | input y => exact absurd hgk (hni y)
      | const c =>
        have hg' : (C.substScaled sub).gates ⟨k, hk⟩ = .const c := by
          dsimp [ArithCircuit.substScaled]; rw [hgk]
        rw [ArithCircuit.evalGate_const C _ hgk, ArithCircuit.evalGate_const _ _ hg']
        exact (hφC c).symm
      | add ws =>
        have hg' : (C.substScaled sub).gates ⟨k, hk⟩ = .add (ws.map fun p => (p.1,
            match C.gates ⟨p.1.1, Nat.lt_trans p.1.2 hk⟩ with
            | .input y => match sub y with | .inl _ => p.2 | .inr (a, _) => p.2 * a
            | _ => p.2)) := by
          dsimp [ArithCircuit.substScaled]; rw [hgk]; rfl
        rw [ArithCircuit.evalGate_add C _ hgk, ArithCircuit.evalGate_add _ _ hg',
          map_list_sum, List.map_map, List.map_map]
        congr 1
        refine List.map_congr_left fun p _ => ?_
        simp only [Function.comp_apply, map_mul, hφC]
        exact hterm p
      | mul ws =>
        have hg' : (C.substScaled sub).gates ⟨k, hk⟩ = .mul (ws.map fun p => (p.1,
            match C.gates ⟨p.1.1, Nat.lt_trans p.1.2 hk⟩ with
            | .input y => match sub y with | .inl _ => p.2 | .inr (a, _) => p.2 * a
            | _ => p.2)) := by
          dsimp [ArithCircuit.substScaled]; rw [hgk]; rfl
        rw [ArithCircuit.evalGate_mul C _ hgk, ArithCircuit.evalGate_mul _ _ hg',
          map_list_prod, List.map_map, List.map_map]
        congr 1
        refine List.map_congr_left fun p _ => ?_
        simp only [Function.comp_apply, map_mul, hφC]
        exact hterm p
  exact hmain i.1 i.2 hnotInput

/-- Fact B.2 (restriction part): if `V ≠ 0` and `ι` is nonempty, then `U ≤ U ⊗ V` over any
field. -/
theorem isRestriction_of_kron_ne_zero {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    (U : Tensor F X) {V : Tensor F Y} (hV : V ≠ 0) :
    IsRestriction U (U.kron V) := by
  classical
  have hex : ∃ j₀ : (∀ i, Y i), V j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hV (funext hall)
  rcases hex with ⟨j₀, hj₀⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨fun i p x =>
      if i = i₀ then
        if p.1 = x ∧ p.2 = j₀ i then (V j₀)⁻¹ else 0
      else
        if p.1 = x ∧ p.2 = j₀ i then 1 else 0, ?_⟩
  funext idx
  simp only [Tensor.restrict_apply, Tensor.kron_apply]
  rw [Finset.sum_eq_single (fun i => (idx i, j₀ i))]
  · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hrest :
        (∏ i ∈ Finset.univ.erase i₀,
          if i = i₀ then if idx i = idx i ∧ j₀ i = j₀ i then (V j₀)⁻¹ else 0
          else if idx i = idx i ∧ j₀ i = j₀ i then (1 : F) else 0) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      simp [hne]
    rw [hrest, mul_one]
    simp only [↓reduceIte, and_self]
    rw [mul_assoc, mul_inv_cancel₀ hj₀, mul_one]
  · intro u _ hne
    have hex' : ∃ i, u i ≠ (idx i, j₀ i) := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    rcases hex' with ⟨i, hi⟩
    have hne' : ¬ ((u i).1 = idx i ∧ (u i).2 = j₀ i) := fun h =>
      hi (Prod.ext h.1 h.2)
    have hprod : (∏ k : ι,
        if k = i₀ then if (u k).1 = idx k ∧ (u k).2 = j₀ k then (V j₀)⁻¹ else 0
        else if (u k).1 = idx k ∧ (u k).2 = j₀ k then (1 : F) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by split_ifs <;> simp_all)
    rw [hprod, mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-! ### Essential-variable lower bounds -/

/-- A variable `x : σ` is essential in `P : MvPolynomial σ F` if setting `x ↦ 0` changes `P`. -/
@[expose] def IsEssentialVar {F σ : Type*} [CommSemiring F] [DecidableEq σ]
    (P : MvPolynomial σ F) (x : σ) : Prop :=
  MvPolynomial.aeval (fun y => if y = x then (0 : MvPolynomial σ F) else MvPolynomial.X y) P ≠ P

/-- If `x` does not appear as the label of any gate with an outgoing wire (nor as the output gate
itself), then setting `x ↦ 0` leaves `C.eval` unchanged. -/
theorem eval_eq_of_no_used_input {F σ : Type*} [CommSemiring F] [DecidableEq σ]
    (C : ArithCircuit F σ) (x : σ)
    (hOut : C.gates C.output ≠ .input x)
    (hWire : ∀ (i : Fin C.numGates) (ws : List (Fin i.1 × F)),
      (C.gates i = .add ws ∨ C.gates i = .mul ws) →
      ∀ p ∈ ws, C.gates ⟨p.1.1, Nat.lt_trans p.1.2 i.2⟩ ≠ .input x) :
    MvPolynomial.aeval (fun y => if y = x then (0 : MvPolynomial σ F) else MvPolynomial.X y)
      C.eval = C.eval := by
  let φ := MvPolynomial.aeval (R := F)
    (fun y => if y = x then (0 : MvPolynomial σ F) else MvPolynomial.X y)
  have h : ∀ (k : ℕ) (hk : k < C.numGates), C.gates ⟨k, hk⟩ ≠ .input x →
      φ (C.evalGate ⟨k, hk⟩) = C.evalGate ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk hne
      cases hg : C.gates ⟨k, hk⟩ with
      | input y =>
        have hyx : y ≠ x := fun heq => hne (by rw [hg, heq])
        rw [ArithCircuit.evalGate_input C _ hg]
        simp [φ, hyx]
      | const c =>
        rw [ArithCircuit.evalGate_const C _ hg]
        simp [φ]
      | add ws =>
        rw [ArithCircuit.evalGate_add C _ hg, map_list_sum, List.map_map]
        congr 1
        refine List.map_congr_left fun p hp => ?_
        simp only [Function.comp_apply, map_mul, φ, MvPolynomial.aeval_C,
          MvPolynomial.algebraMap_eq]
        rw [ih p.1.1 p.1.2 (Nat.lt_trans p.1.2 hk) (hWire ⟨k, hk⟩ ws (Or.inl hg) p hp)]
      | mul ws =>
        rw [ArithCircuit.evalGate_mul C _ hg, map_list_prod, List.map_map]
        congr 1
        refine List.map_congr_left fun p hp => ?_
        simp only [Function.comp_apply, map_mul, φ, MvPolynomial.aeval_C,
          MvPolynomial.algebraMap_eq]
        rw [ih p.1.1 p.1.2 (Nat.lt_trans p.1.2 hk) (hWire ⟨k, hk⟩ ws (Or.inr hg) p hp)]
  exact h C.output.1 C.output.2 hOut

theorem card_le_size_of_essential {F σ : Type*} [CommSemiring F] [DecidableEq σ]
    (C : ArithCircuit F σ) (S : Finset σ)
    (hEss : ∀ x ∈ S, IsEssentialVar C.eval x)
    (hOut : ∀ x ∈ S, C.gates C.output ≠ .input x) :
    S.card ≤ C.size := by
  classical
  let allWires : Fin C.numGates → List (Fin C.numGates) := fun i =>
    match C.gates i with
    | .input _ => []
    | .const _ => []
    | .add ws => ws.map fun p => ⟨p.1.1, Nat.lt_trans p.1.2 i.2⟩
    | .mul ws => ws.map fun p => ⟨p.1.1, Nat.lt_trans p.1.2 i.2⟩
  have hlen : ∀ i, (allWires i).length = (C.gates i).wireCount := by
    intro i; dsimp only [allWires]; cases C.gates i <;> simp
  let wireTargets : Finset (Fin C.numGates) :=
    Finset.univ.biUnion fun i => (allWires i).toFinset
  have hcard_le : wireTargets.card ≤ C.size := by
    calc wireTargets.card
        ≤ ∑ i : Fin C.numGates, (allWires i).toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ i : Fin C.numGates, (allWires i).length :=
          Finset.sum_le_sum fun i _ => List.toFinset_card_le _
      _ = C.size := by simp [ArithCircuit.size_eq_sum, hlen]
  have hexGate : ∀ x ∈ S, ∃ j ∈ wireTargets, C.gates j = .input x := by
    intro x hx
    by_contra hno
    push Not at hno
    have hEq := eval_eq_of_no_used_input C x (hOut x hx) fun i ws hgate p hp => by
      have hmem : (⟨p.1.1, Nat.lt_trans p.1.2 i.2⟩ : Fin C.numGates) ∈ wireTargets := by
        rw [Finset.mem_biUnion]
        refine ⟨i, Finset.mem_univ i, List.mem_toFinset.mpr ?_⟩
        rcases hgate with hadd | hmul
        · simp only [allWires, hadd, List.mem_map]; exact ⟨p, hp, rfl⟩
        · simp only [allWires, hmul, List.mem_map]; exact ⟨p, hp, rfl⟩
      exact hno _ hmem
    exact hEss x hx hEq
  let img : Finset (Fin C.numGates) := wireTargets.filter fun j =>
    ∃ x ∈ S, C.gates j = .input x
  have hS_le : S.card ≤ img.card := by
    choose g hg using fun (x : S) => hexGate x.1 x.2
    have hsub : S.attach.image g ⊆ img := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨x, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨(hg x).1, x.1, x.2, (hg x).2⟩
    have hinj : Function.Injective g := by
      intro x₁ x₂ hEq
      have h1 := (hg x₁).2
      have h2 := (hg x₂).2
      rw [hEq] at h1
      exact Subtype.ext (ArithGate.input.inj (h1.symm.trans h2))
    calc S.card = S.attach.card := Finset.card_attach.symm
      _ = (S.attach.image g).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ img.card := Finset.card_le_card hsub
  exact hS_le.trans ((Finset.card_filter_le _ _).trans hcard_le)

/-- If `P` has at least 2 essential variables, then `S.card ≤ polyCircuitComplexity P`. -/
theorem card_le_polyCircuitComplexity_of_essential {F σ : Type*} [CommSemiring F] [DecidableEq σ]
    {P : MvPolynomial σ F} (S : Finset σ) (h2 : 2 ≤ S.card)
    (hEss : ∀ x ∈ S, IsEssentialVar P x) :
    S.card ≤ polyCircuitComplexity P := by
  obtain ⟨C, hCe, hCs⟩ := exists_opt_arithCircuit P
  rw [← hCs]
  refine card_le_size_of_essential C S (fun x hx => hCe ▸ hEss x hx) fun x hx hOut => ?_
  obtain ⟨y, hy, hyx⟩ : ∃ y ∈ S, y ≠ x := by
    have hlt : 1 < S.card := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hlt
    by_cases hax : a = x
    · exact ⟨b, hb, fun hbx => hab (hax.trans hbx.symm)⟩
    · exact ⟨a, ha, hax⟩
  have hP : P = MvPolynomial.X x := hCe.symm.trans (ArithCircuit.evalGate_input C C.output hOut)
  have hnot := hEss y hy
  rw [hP, IsEssentialVar, MvPolynomial.aeval_X] at hnot
  have hne : x ≠ y := Ne.symm hyx
  simp only [hne, ↓reduceIte] at hnot
  exact hnot rfl

/-- Sharp wire lower bound for nonlinear, non-monomial polynomials (such as `T_{K_2, n}` for
`n ≥ 2`): if `P` has `S` essential variables, is not degree `≤ 1`, and is not a single monomial,
then `S.card + 1 ≤ polyCircuitComplexity P`. -/
theorem card_add_one_le_polyCircuitComplexity {F σ : Type*} [CommSemiring F] [DecidableEq σ]
    {P : MvPolynomial σ F} (S : Finset σ)
    (hEss : ∀ x ∈ S, IsEssentialVar P x)
    (hNotDeg1 : ¬ P.totalDegree ≤ 1)
    (hNotMono : ∀ (m : σ →₀ ℕ) (c : F), P ≠ MvPolynomial.monomial m c) :
    S.card + 1 ≤ polyCircuitComplexity P := by
  classical
  obtain ⟨C, hCe, hCs⟩ := exists_opt_arithCircuit P
  rw [← hCs]
  have hdegX : ∀ x : σ, (MvPolynomial.X x : MvPolynomial σ F).totalDegree ≤ 1 := fun x => by
    rw [MvPolynomial.X]
    exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
  have hOutNotInput : ∀ x, C.gates C.output ≠ .input x := by
    intro x hOut
    have hP : P = MvPolynomial.X x := hCe.symm.trans (ArithCircuit.evalGate_input C C.output hOut)
    exact hNotDeg1 (hP ▸ hdegX x)
  have hOutNotConst : ∀ c, C.gates C.output ≠ .const c := by
    intro c hOut
    have hP : P = MvPolynomial.C c := hCe.symm.trans (ArithCircuit.evalGate_const C C.output hOut)
    exact hNotDeg1 (hP ▸ by simp)
  let allWires : Fin C.numGates → List (Fin C.numGates) := fun i =>
    match C.gates i with
    | .input _ => []
    | .const _ => []
    | .add ws => ws.map fun p => ⟨p.1.1, Nat.lt_trans p.1.2 i.2⟩
    | .mul ws => ws.map fun p => ⟨p.1.1, Nat.lt_trans p.1.2 i.2⟩
  have hlen : ∀ i, (allWires i).length = (C.gates i).wireCount := by
    intro i; dsimp only [allWires]; cases C.gates i <;> simp
  let wireTargets : Finset (Fin C.numGates) :=
    Finset.univ.biUnion fun i => (allWires i).toFinset
  have hcard_le : wireTargets.card ≤ C.size := by
    calc wireTargets.card
        ≤ ∑ i : Fin C.numGates, (allWires i).toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ i : Fin C.numGates, (allWires i).length :=
          Finset.sum_le_sum fun i _ => List.toFinset_card_le _
      _ = C.size := by simp [ArithCircuit.size_eq_sum, hlen]
  let inputTargets : Finset (Fin C.numGates) := wireTargets.filter fun j =>
    ∃ x ∈ S, C.gates j = .input x
  have hS_le : S.card ≤ inputTargets.card := by
    have hexGate : ∀ x ∈ S, ∃ j ∈ wireTargets, C.gates j = .input x := by
      intro x hx
      by_contra hno
      push Not at hno
      have hEq := eval_eq_of_no_used_input C x (hOutNotInput x) fun i ws hgate p hp => by
        have hmem : (⟨p.1.1, Nat.lt_trans p.1.2 i.2⟩ : Fin C.numGates) ∈ wireTargets := by
          rw [Finset.mem_biUnion]
          refine ⟨i, Finset.mem_univ i, List.mem_toFinset.mpr ?_⟩
          rcases hgate with hadd | hmul
          · simp only [allWires, hadd, List.mem_map]; exact ⟨p, hp, rfl⟩
          · simp only [allWires, hmul, List.mem_map]; exact ⟨p, hp, rfl⟩
        exact hno _ hmem
      exact (hCe ▸ hEss x hx) hEq
    choose g hg using fun (x : S) => hexGate x.1 x.2
    have hsub : S.attach.image g ⊆ inputTargets := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨x, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨(hg x).1, x.1, x.2, (hg x).2⟩
    have hinj : Function.Injective g := by
      intro x₁ x₂ hEq
      have h1 := (hg x₁).2
      have h2 := (hg x₂).2
      rw [hEq] at h1
      exact Subtype.ext (ArithGate.input.inj (h1.symm.trans h2))
    calc S.card = S.attach.card := Finset.card_attach.symm
      _ = (S.attach.image g).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ inputTargets.card := Finset.card_le_card hsub
  have hexNonInput : ∃ j ∈ wireTargets, ∀ x, C.gates j ≠ .input x := by
    by_contra hAllIn
    push Not at hAllIn
    have hOutAllIn : ∀ (ws : List (Fin C.output.1 × F)),
        (C.gates C.output = .add ws ∨ C.gates C.output = .mul ws) →
        ∀ p ∈ ws, ∃ x, C.gates ⟨p.1.1, Nat.lt_trans p.1.2 C.output.2⟩ = .input x := by
      intro ws hgate p hp
      have hmem : (⟨p.1.1, Nat.lt_trans p.1.2 C.output.2⟩ : Fin C.numGates) ∈ wireTargets := by
        rw [Finset.mem_biUnion]
        refine ⟨C.output, Finset.mem_univ _, List.mem_toFinset.mpr ?_⟩
        rcases hgate with hadd | hmul
        · simp only [allWires, hadd, List.mem_map]; exact ⟨p, hp, rfl⟩
        · simp only [allWires, hmul, List.mem_map]; exact ⟨p, hp, rfl⟩
      exact hAllIn _ hmem
    cases hgo : C.gates C.output with
    | input x => exact hOutNotInput x hgo
    | const c => exact hOutNotConst c hgo
    | add ws =>
      have hdeg : (C.evalGate C.output).totalDegree ≤ 1 := by
        rw [ArithCircuit.evalGate_add C C.output hgo]
        have hlist : ∀ (l : List (Fin C.output.1 × F)),
            (∀ p ∈ l, ∃ x, C.gates ⟨p.1.1, Nat.lt_trans p.1.2 C.output.2⟩ = .input x) →
            ((l.map fun (p : Fin C.output.1 × F) => MvPolynomial.C p.2 *
                C.evalGate ⟨p.1.1, Nat.lt_trans p.1.2 C.output.2⟩).sum).totalDegree ≤ 1 := by
          intro l hl
          induction l with
          | nil => simp
          | cons p ps ih =>
            simp only [List.map_cons, List.sum_cons]
            refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (ih fun q hq =>
              hl q (List.mem_cons_of_mem p hq)))
            rcases hl p List.mem_cons_self with ⟨x, hx⟩
            rw [ArithCircuit.evalGate_input C _ hx]
            exact (MvPolynomial.totalDegree_mul _ _).trans (by simpa using hdegX x)
        exact hlist ws (hOutAllIn ws (Or.inl hgo))
      exact hNotDeg1 (hCe ▸ hdeg)
    | mul ws =>
      have hmono : ∃ m c, C.evalGate C.output = MvPolynomial.monomial m c := by
        rw [ArithCircuit.evalGate_mul C C.output hgo]
        have hlist : ∀ (l : List (Fin C.output.1 × F)),
            (∀ p ∈ l, ∃ x, C.gates ⟨p.1.1, Nat.lt_trans p.1.2 C.output.2⟩ = .input x) →
            ∃ m c, (l.map fun (p : Fin C.output.1 × F) => MvPolynomial.C p.2 *
                C.evalGate ⟨p.1.1, Nat.lt_trans p.1.2 C.output.2⟩).prod =
              MvPolynomial.monomial m c := by
          intro l hl
          induction l with
          | nil => exact ⟨0, 1, by simp [MvPolynomial.monomial_zero']⟩
          | cons p ps ih =>
            rcases ih (fun q hq => hl q (List.mem_cons_of_mem p hq)) with ⟨m, c, hps⟩
            rcases hl p List.mem_cons_self with ⟨x, hx⟩
            refine ⟨Finsupp.single x 1 + m, p.2 * c, ?_⟩
            simp only [List.map_cons, List.prod_cons, hps]
            rw [ArithCircuit.evalGate_input C _ hx, MvPolynomial.C_mul_X_eq_monomial,
              MvPolynomial.monomial_mul_monomial]
        exact hlist ws (hOutAllIn ws (Or.inr hgo))
      rcases hmono with ⟨m, c, hEq⟩
      exact hNotMono m c (hCe.symm.trans hEq)
  rcases hexNonInput with ⟨j₀, hj₀mem, hj₀not⟩
  have hj₀notIn : j₀ ∉ inputTargets := by
    intro hmem
    rcases (Finset.mem_filter.mp hmem).2 with ⟨x, _, hx⟩
    exact hj₀not x hx
  have hsub : insert j₀ inputTargets ⊆ wireTargets :=
    Finset.insert_subset_iff.mpr ⟨hj₀mem, Finset.filter_subset _ _⟩
  have hcard1 : inputTargets.card + 1 ≤ wireTargets.card := by
    rw [← Finset.card_insert_of_notMem hj₀notIn]
    exact Finset.card_le_card hsub
  omega

/-- Every mode index `x : X i` of a concise tensor `T` is an essential variable of
`T.toMvPolynomial`. -/
theorem isEssentialVar_of_isConcise {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {T : Tensor F X} (hT : T.IsConcise) (i : ι) (x : X i) :
    IsEssentialVar T.toMvPolynomial ⟨i, x⟩ := by
  have hne : T.flattening i x ≠ 0 := (hT i).ne_zero x
  have hex : ∃ rest : (∀ j : {j : ι // j ≠ i}, X j.1), T.flattening i x rest ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  rcases hex with ⟨rest, hrest⟩
  let idx : ∀ j, X j := fun j => if h : j = i then h ▸ x else rest ⟨j, h⟩
  have hTidx : T idx ≠ 0 := hrest
  have hidx_i : idx i = x := by simp [idx]
  intro hEq
  have hcoeff := congrArg (fun p : MvPolynomial (Σ k, X k) F =>
    p.coeff (setMultilinearMonomial idx)) hEq
  rw [Tensor.coeff_toMvPolynomial] at hcoeff
  let φ := MvPolynomial.aeval (R := F)
    (fun y : Σ k, X k => if y = ⟨i, x⟩ then (0 : MvPolynomial (Σ k, X k) F) else MvPolynomial.X y)
  have hlhs : (φ T.toMvPolynomial).coeff (setMultilinearMonomial idx) = 0 := by
    have hsum : φ T.toMvPolynomial =
        ∑ u : (∀ k, X k), MvPolynomial.C (T u) *
          ∏ k : ι, if (⟨k, u k⟩ : Σ k, X k) = ⟨i, x⟩ then 0 else MvPolynomial.X ⟨k, u k⟩ := by
      simp [φ, Tensor.toMvPolynomial_eq_sum, map_sum, map_mul, map_prod]
    rw [hsum]
    have hcoeff_sum :
        (∑ u : (∀ k, X k), MvPolynomial.C (T u) *
          ∏ k : ι, if (⟨k, u k⟩ : Σ k, X k) = (⟨i, x⟩ : Σ k, X k) then
            (0 : MvPolynomial (Σ k, X k) F)
            else MvPolynomial.X (⟨k, u k⟩ : Σ k, X k)).coeff (setMultilinearMonomial idx) =
        ∑ u : (∀ k, X k), (MvPolynomial.C (T u) *
          ∏ k : ι, if (⟨k, u k⟩ : Σ k, X k) = (⟨i, x⟩ : Σ k, X k) then
            (0 : MvPolynomial (Σ k, X k) F)
            else MvPolynomial.X (⟨k, u k⟩ : Σ k, X k)).coeff (setMultilinearMonomial idx) :=
      map_sum (MvPolynomial.coeffAddMonoidHom (setMultilinearMonomial idx)) _ _
    rw [hcoeff_sum]
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases hui : u i = x
    · have hzero :
          (∏ k : ι, if (⟨k, u k⟩ : Σ k, X k) = ⟨i, x⟩ then (0 : MvPolynomial (Σ k, X k) F)
            else MvPolynomial.X ⟨k, u k⟩) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hui])
      simp [hzero]
    · have hprod :
          (∏ k : ι, if (⟨k, u k⟩ : Σ k, X k) = ⟨i, x⟩ then (0 : MvPolynomial (Σ k, X k) F)
            else MvPolynomial.X ⟨k, u k⟩) =
          ∏ k : ι, (MvPolynomial.X ⟨k, u k⟩ : MvPolynomial (Σ k, X k) F) := by
        refine Finset.prod_congr rfl fun k _ => ?_
        have hne' : (⟨k, u k⟩ : Σ k, X k) ≠ ⟨i, x⟩ := by
          intro h
          have hk : k = i := congrArg Sigma.fst h
          subst hk
          exact hui (eq_of_heq (Sigma.mk.inj h).2)
        simp [hne']
      rw [hprod, prod_X_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
        MvPolynomial.coeff_monomial]
      have hne_u : u ≠ idx := fun h => hui (by rw [h, hidx_i])
      have hne_m : setMultilinearMonomial u ≠ setMultilinearMonomial idx :=
        fun h => hne_u (setMultilinearMonomial_injective h)
      simp [hne_m]
  exact hTidx (hcoeff.symm.trans hlhs)

/-- For a concise tensor `T`, if `|X i| ≥ 2` then `|X i| ≤ C(T)`. -/
theorem card_le_circuitComplexity_of_isConcise {F : Type*} [Field F] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]
    {T : Tensor F X} (hT : T.IsConcise) (i : ι) (h2 : 2 ≤ Fintype.card (X i)) :
    Fintype.card (X i) ≤ circuitComplexity T := by
  classical
  let S : Finset (Σ k, X k) := Finset.univ.image fun x : X i => ⟨i, x⟩
  have hScard : S.card = Fintype.card (X i) := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => eq_of_heq (Sigma.mk.inj h).2),
      Finset.card_univ]
  rw [← hScard]
  refine card_le_polyCircuitComplexity_of_essential S (hScard ▸ h2) fun v hv => ?_
  rcases Finset.mem_image.mp hv with ⟨x, _, rfl⟩
  exact isEssentialVar_of_isConcise hT i x

/-- Exact Fact B.2 for `d ≥ 2`: if `U, V` have `|ι| ≥ 2` modes and `V ≠ 0`, then
`C(U) ≤ C(U ⊗ V)`. -/
theorem fact_prod_res_of_two_le {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    (h2 : 2 ≤ Fintype.card ι) (U : Tensor F X) {V : Tensor F Y} (hV : V ≠ 0) :
    circuitComplexity U ≤ circuitComplexity (U.kron V) := by
  let _ : ∀ i, DecidableEq (Y i) := fun _ => Classical.decEq _
  let _ : DecidableEq (∀ i, Y i) := Classical.decEq _
  by_cases hU : U = 0
  · subst hU
    have h0 : circuitComplexity (0 : Tensor F X) = 0 := by
      refine Nat.eq_zero_of_le_zero ?_
      simpa [ArithCircuit.size_const] using
        circuitComplexity_le_of_circuit (T := (0 : Tensor F X)) (ArithCircuit.const 0)
          (by rw [ArithCircuit.eval_const, Tensor.toMvPolynomial_zero, map_zero])
    rw [h0]
    exact Nat.zero_le _
  obtain ⟨C, hCe, hCs⟩ := exists_opt_arithCircuit (U.kron V).toMvPolynomial
  have hexV : ∃ j₀ : (∀ i, Y i), V j₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hV (funext hall)
  rcases hexV with ⟨j₀, hj₀⟩
  have hexU : ∃ idx₀ : (∀ i, X i), U idx₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hU (funext hall)
  rcases hexU with ⟨idx₀, hidx₀⟩
  have hNonempty : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i₀⟩ := hNonempty
  let sub : (Σ i, X i × Y i) → F ⊕ (F × Σ i, X i) := fun v =>
    if v.2.2 = j₀ v.1 then
      if v.1 = i₀ then Sum.inr ((V j₀)⁻¹, ⟨v.1, v.2.1⟩)
      else Sum.inr (1, ⟨v.1, v.2.1⟩)
    else Sum.inl 0
  have hNotInput : ∀ y, C.gates C.output ≠ .input y := by
    let _ : DecidableEq (Σ i, X i × Y i) := Classical.decEq _
    intro y hOut
    have hP : (U.kron V).toMvPolynomial = MvPolynomial.X y :=
      hCe.symm.trans (ArithCircuit.evalGate_input C C.output hOut)
    let p₀ : ∀ i, X i × Y i := fun i => (idx₀ i, j₀ i)
    have hnz : (U.kron V) p₀ ≠ 0 := mul_ne_zero hidx₀ hj₀
    have hc := congrArg (fun p : MvPolynomial (Σ i, X i × Y i) F =>
      p.coeff (setMultilinearMonomial p₀)) hP
    rw [Tensor.coeff_toMvPolynomial, MvPolynomial.coeff_X] at hc
    have hne_deg : Finsupp.single y 1 ≠ setMultilinearMonomial p₀ := by
      intro hEq
      have hsum := congrArg (fun f : (Σ i, X i × Y i) →₀ ℕ => f.sum fun _ n => n) hEq
      have hlhs : (Finsupp.single y (1 : ℕ)).sum (fun _ n => n) = 1 := by simp
      have hrhs : (setMultilinearMonomial p₀).sum (fun _ n => n) = Fintype.card ι := by
        have h : ∀ s : Finset ι,
            (∑ i ∈ s, Finsupp.single (⟨i, p₀ i⟩ : Σ k, X k × Y k) (1 : ℕ)).sum (fun _ n => n) =
              s.card := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
              Finset.card_insert_of_notMem ha, ih]
            simp [add_comm]
        exact h Finset.univ
      rw [hlhs, hrhs] at hsum
      omega
    simp only [hne_deg, ↓reduceIte] at hc
    exact hnz hc
  have heval : (C.substScaled sub).eval = U.toMvPolynomial := by
    change (C.substScaled sub).evalGate C.output = U.toMvPolynomial
    rw [ArithCircuit.evalGate_substScaled C sub C.output hNotInput,
      ← ArithCircuit.eval_eq_evalGate, hCe, Tensor.toMvPolynomial_eq_sum, MvPolynomial.eval₂_sum]
    have hterm : ∀ u : (∀ i, X i × Y i),
        MvPolynomial.eval₂ MvPolynomial.C
          (fun y => Sum.elim MvPolynomial.C (fun p => MvPolynomial.C p.1 * MvPolynomial.X p.2)
            (sub y))
          (MvPolynomial.C ((U.kron V) u) * ∏ i : ι, MvPolynomial.X ⟨i, u i⟩) =
        if (fun i => (u i).2) = j₀ then
          MvPolynomial.C (U fun i => (u i).1) * ∏ i : ι, MvPolynomial.X ⟨i, (u i).1⟩
        else 0 := by
      intro u
      simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_prod, MvPolynomial.eval₂_C,
        MvPolynomial.eval₂_X]
      by_cases hu : (fun i => (u i).2) = j₀
      · simp only [hu, ↓reduceIte]
        have hprod :
            (∏ i : ι, Sum.elim MvPolynomial.C
              (fun p => MvPolynomial.C p.1 * MvPolynomial.X p.2) (sub ⟨i, u i⟩)) =
            MvPolynomial.C (V j₀)⁻¹ * ∏ i : ι, MvPolynomial.X ⟨i, (u i).1⟩ := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
            ← Finset.mul_prod_erase Finset.univ
              (fun i => (MvPolynomial.X (⟨i, (u i).1⟩ : Σ k, X k) : MvPolynomial (Σ k, X k) F))
              (Finset.mem_univ i₀)]
          have hi₀ : (u i₀).2 = j₀ i₀ := congrFun hu i₀
          simp only [sub, hi₀, ↓reduceIte, Sum.elim_inr, mul_assoc]
          congr 2
          refine Finset.prod_congr rfl fun i hi => ?_
          have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
          have hui : (u i).2 = j₀ i := congrFun hu i
          simp [hui, hne]
        rw [hprod, Tensor.kron_apply, hu]
        rw [← mul_assoc, ← map_mul, mul_assoc, mul_inv_cancel₀ hj₀, mul_one]
      · simp only [hu, ↓reduceIte]
        have hex' : ∃ i, (u i).2 ≠ j₀ i := by
          by_contra hall; push Not at hall; exact hu (funext hall)
        rcases hex' with ⟨i, hi⟩
        have hzero :
            (∏ k : ι, Sum.elim MvPolynomial.C
              (fun p => MvPolynomial.C p.1 * MvPolynomial.X p.2) (sub ⟨k, u k⟩)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [sub, hi])
        rw [hzero, mul_zero]
    refine (Finset.sum_congr rfl fun u _ => hterm u).trans ?_
    rw [← Finset.sum_filter, Tensor.toMvPolynomial_eq_sum]
    refine (Finset.sum_bij (fun x _ => fun i => (x i, j₀ i))
      (fun _ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      (fun x₁ _ x₂ _ h => funext fun i => congrArg Prod.fst (congrFun h i))
      (fun u hu => ⟨fun i => (u i).1, Finset.mem_univ _,
        funext fun i => Prod.ext rfl (congrFun (Finset.mem_filter.mp hu).2 i).symm⟩)
      (fun _ _ => rfl)).symm
  calc circuitComplexity U
      ≤ (C.substScaled sub).size := circuitComplexity_le_of_circuit _ heval
    _ = C.size := ArithCircuit.size_substScaled C sub
    _ = circuitComplexity (U.kron V) := hCs

/-- Counterexample to literal `C(U) ≤ C(U ⊗ V)` in Fact B.2 at `d = 1`:
over `ℚ`, `U = 2 x₁` and `V = (1/2) y₁` satisfy `V ≠ 0`, `C(U ⊗ V) = 0`, and `C(U) ≥ 1`. -/
theorem fact_prod_res_counterexample_d1 :
    ∃ (U V : UniformTensor ℚ 1 1), V ≠ 0 ∧
      circuitComplexity (U.kron V) < circuitComplexity U := by
  let U : UniformTensor ℚ 1 1 := fun _ => 2
  let V : UniformTensor ℚ 1 1 := fun _ => (1 / 2 : ℚ)
  refine ⟨U, V, ?_, ?_⟩
  · intro h0
    have := congrFun h0 (fun _ => 0)
    norm_num [V] at this
  · have hUV : circuitComplexity (U.kron V) = 0 := by
      refine Nat.eq_zero_of_le_zero ?_
      have hev : (ArithCircuit.var (F := ℚ) (⟨0, (0, 0)⟩ : Σ _ : Fin 1, Fin 1 × Fin 1)).eval =
          (U.kron V).toMvPolynomial := by
        rw [ArithCircuit.eval_var, Tensor.toMvPolynomial_eq_sum]
        have huniq : (Finset.univ : Finset (∀ _ : Fin 1, Fin 1 × Fin 1)) = {fun _ => (0, 0)} := by
          ext f
          simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          funext i; fin_cases i
          exact Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
        rw [huniq, Finset.sum_singleton]
        simp [Tensor.kron_apply, U, V]
      simpa [ArithCircuit.size_var] using circuitComplexity_le_of_circuit _ hev
    have hU : 1 ≤ circuitComplexity U := by
      obtain ⟨C, hCe, hCs⟩ := exists_opt_arithCircuit U.toMvPolynomial
      rw [circuitComplexity_eq, ← hCs]
      by_contra hlt
      have h0 : C.size = 0 := by omega
      have hgate0 : (C.gates C.output).wireCount = 0 := by
        have hle : (C.gates C.output).wireCount ≤ C.size := by
          simp only [ArithCircuit.size_eq_sum]
          exact Finset.single_le_sum (f := fun i : Fin C.numGates => (C.gates i).wireCount)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ C.output)
        omega
      have hU_poly : U.toMvPolynomial = MvPolynomial.C (2 : ℚ) * MvPolynomial.X ⟨0, 0⟩ := by
        rw [Tensor.toMvPolynomial_eq_sum]
        have huniq : (Finset.univ : Finset (∀ _ : Fin 1, Fin 1)) = {fun _ => 0} := by
          ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          funext i; fin_cases i; exact Subsingleton.elim _ _
        rw [huniq, Finset.sum_singleton]
        simp [U]
      have hcoeff : U.toMvPolynomial.coeff (Finsupp.single ⟨0, 0⟩ 1) = 2 := by
        rw [hU_poly, MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.coeff_monomial]
        simp
      cases hgo : C.gates C.output with
      | input x =>
        have hx : U.toMvPolynomial = MvPolynomial.X x :=
          hCe.symm.trans (ArithCircuit.evalGate_input C C.output hgo)
        rw [hx, MvPolynomial.coeff_X] at hcoeff
        split_ifs at hcoeff <;> norm_num at hcoeff
      | const c =>
        have hc : U.toMvPolynomial = MvPolynomial.C c :=
          hCe.symm.trans (ArithCircuit.evalGate_const C C.output hgo)
        rw [hc, MvPolynomial.coeff_C] at hcoeff
        split_ifs at hcoeff with h
        · exact Finsupp.single_ne_zero.mpr one_ne_zero h.symm
        · norm_num at hcoeff
      | add ws =>
        have hw : ws = [] :=
          List.eq_nil_of_length_eq_zero (by simpa [hgo] using hgate0)
        have hz : U.toMvPolynomial = 0 := by
          rw [← hCe, ArithCircuit.eval_eq_evalGate, ArithCircuit.evalGate_add C C.output hgo, hw]
          simp
        rw [hz] at hcoeff
        norm_num at hcoeff
      | mul ws =>
        have hw : ws = [] :=
          List.eq_nil_of_length_eq_zero (by simpa [hgo] using hgate0)
        have ho : U.toMvPolynomial = 1 := by
          rw [← hCe, ArithCircuit.eval_eq_evalGate, ArithCircuit.evalGate_mul C C.output hgo, hw]
          simp
        rw [ho, show (1 : MvPolynomial (Σ _ : Fin 1, Fin 1) ℚ) = MvPolynomial.C 1 from rfl,
          MvPolynomial.coeff_C] at hcoeff
        split_ifs at hcoeff with h
        · exact Finsupp.single_ne_zero.mpr one_ne_zero h.symm
        · norm_num at hcoeff
    omega

end Papers.arxiv_2602_11975
