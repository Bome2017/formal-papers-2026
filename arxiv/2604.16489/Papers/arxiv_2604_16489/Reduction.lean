module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuxin Zhao, Han Huang, Fangji Fu, Zhifeng
   Hao, "Generalizing Unit Commitment Problem Solving via SAT-based Decoupling",
   arXiv:2604.16489, https://arxiv.org/abs/2604.16489. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.CookLevin.Completeness
public import CslibFrontier.Logics.Propositional.CNF
public import Papers.arxiv_2604_16489.ComparisonCNF
public import Papers.arxiv_2604_16489.FixedPoint
public import Papers.arxiv_2604_16489.UCModel

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT NP-Completeness, Arithmetic Circuits, and UC Constraint CNF Encodings

This module formalizes the reduction building blocks of Section 4.1 (`main.tex:400-498`) of Zhao,
Huang, Fu, and Hao (`arXiv:2604.16489`):

1. **Cook's theorem (`main.tex:407`)**: recalls `Cslib.Complexity.CookLevin.SAT_npComplete` and
   `SAT_npHard` from `CslibFrontier` to establish that every decision problem in `NP` reduces in
   polynomial time to `SAT`.
2. **Clausal guarding and weak comparison (`X ≤ Y`)**: `guardCNF` and `compareLeCNF` (built on
   `compareGtDefsCNF`).
3. **Capacity-constraint CNF (`eq:UC-constraint-final-rule-3`–`5`, `main.tex:438-441`)**: direct
   clausal encoding of `(S = 1 ∨ P = 0) ∧ (S = 0 ∨ P_min ≤ P) ∧ (S = 0 ∨ P ≤ P_max)`.
4. **Arithmetic CNF circuits (`main.tex:452`)**: 1-bit full adder (`fullAdderCNF`), `L`-bit
   ripple-carry adder/subtractor (`rippleAdderCNF`), iterated vector sum (`sumVecCNF`), and
   Horner binary multiplier (`multiplierCNF`) with exact soundness and completeness.
5. **Temporal and ramping constraint CNFs (`eq:UC-4`, `eq:UC-5`, `eq:UC-7`, `eq:UCR-1`–`2`)**:
   zero-auxiliary clause encodings of minimum up/down times, cold-start threshold flag, and
   startup/shutdown indicator definitions.

## Main definitions

- `Papers.arxiv_2604_16489.guardCNF`, `compareLeCNF`, `compareLeCNFOn`: guarded clauses and
  weak binary comparison `X ≤ Y`.
- `Papers.arxiv_2604_16489.capacityConstraintCNF`: CNF realization of
  `eq:UC-constraint-final-rule-3`–`5`.
- `Papers.arxiv_2604_16489.fullAdderCNF`, `rippleAdderCNF`, `addExactCNF`, `multiplierCNF`:
  CNF encodings of fixed-point addition, subtraction, and multiplication.
- `Papers.arxiv_2604_16489.minUpTimeCNF`, `minDownTimeCNF`, `rampingIndicatorsCNF`: CNF
  encodings of temporal and startup/shutdown UC constraints.

## Main results

- `Papers.arxiv_2604_16489.sat_npComplete`, `sat_npHard`: Cook's theorem (`main.tex:407`)
  recalled from `CslibFrontier`.
- `Papers.arxiv_2604_16489.satisfiable_capacityConstraintCNF_iff`: exact equivalence of
  `capacityConstraintCNF` with the UC capacity constraint `eq:UC-2`.
- `Papers.arxiv_2604_16489.eval_rippleAdderCNF_arith`, `fixedPointNat_of_eval_addExactCNF`,
  `fixedPointNat_of_eval_subExactCNF`, and `satisfiable_multiplierCNF_iff`: exact arithmetic
  soundness and completeness.
- `Papers.arxiv_2604_16489.eval_minUpTimeCNF_iff`, `eval_minDownTimeCNF_iff`, and
  `eval_rampingIndicatorsCNF_iff`: exact equivalence of temporal and indicator CNFs with the
  algebraic UC constraints `eq:UC-4`, `eq:UC-5`, `eq:UCR-1`, and `eq:UCR-2`.
-/

public section

namespace Papers.arxiv_2604_16489

open Cslib.Logic.PL
open Cslib.Complexity

/-! ### Cook's theorem (`main.tex:407`) -/

/-- Cook's theorem (`main.tex:407`): `SAT` (on `Cslib.Logic.PL.CNF ℕ`) is `NP`-complete, recalled
directly from `CslibFrontier.Computability.Complexity.CookLevin.Completeness`. -/
theorem sat_npComplete : NPComplete encCNF SAT :=
  CookLevin.SAT_npComplete

/-- Every decision problem in `NP` admits a polynomial-time Karp reduction to `SAT`
(`main.tex:407`). -/
theorem sat_npHard : NPHard encCNF SAT :=
  CookLevin.SAT_npHard

/-! ### Basic clausal combinators: guarding, constants, equality, and muxing -/

/-- Guard every clause of `φ` with a disjunction literal `l`, encoding `l ∨ φ`. -/
def guardCNF {V : Type*} (l : Literal V) (φ : CNF V) : CNF V :=
  φ.map (l :: ·)

/-- `guardCNF l φ` evaluates to `true` iff `l` is `true` or `φ` evaluates to `true`. -/
theorem eval_guardCNF_iff {V : Type*} (σ : V → Bool) (l : Literal V) (φ : CNF V) :
    (guardCNF l φ).eval σ = true ↔ l.eval σ = true ∨ φ.eval σ = true := by
  unfold guardCNF
  rw [CNF.eval_map_eq_true_iff, CNF.eval_eq_true_iff]
  simp only [Clause.eval_cons, Bool.or_eq_true]
  by_cases hl : l.eval σ = true
  · simp [hl]
  · simp [hl]

/-- Unit clauses fixing a bit vector `x : Fin L → V` to a constant bit pattern
`c : Fin L → Bool`. -/
def fixBitsCNF {V : Type*} {L : ℕ} (x : Fin L → V) (c : Fin L → Bool) : CNF V :=
  (List.finRange L).map fun i => [(x i, c i)]

/-- `fixBitsCNF x c` holds iff `σ (x i) = c i` for every bit `i`. -/
theorem eval_fixBitsCNF_iff {V : Type*} {L : ℕ} (σ : V → Bool) (x : Fin L → V)
    (c : Fin L → Bool) :
    (fixBitsCNF x c).eval σ = true ↔ ∀ i : Fin L, σ (x i) = c i := by
  unfold fixBitsCNF
  rw [CNF.eval_map_eq_true_iff]
  simp [Clause.eval_cons, Clause.eval_nil, Literal.eval_mk, beq_iff_eq]

/-- Clauses fixing a bit vector `x` to all zeros (`0`). -/
def eqZeroCNF {V : Type*} {L : ℕ} (x : Fin L → V) : CNF V :=
  fixBitsCNF x (fun _ => false)

/-- `eqZeroCNF x` holds iff `fixedPointNat (fun i => σ (x i)) = 0`. -/
theorem eval_eqZeroCNF_iff {V : Type*} {L : ℕ} (σ : V → Bool) (x : Fin L → V) :
    (eqZeroCNF x).eval σ = true ↔ fixedPointNat (fun i => σ (x i)) = 0 := by
  rw [eqZeroCNF, eval_fixBitsCNF_iff, fixedPointNat_eq_zero_iff]

/-- 2-clause CNF asserting equivalence of two variables `a ↔ b`. -/
def eqVarCNF {V : Type*} (a b : V) : CNF V :=
  [[(a, false), (b, true)], [(a, true), (b, false)]]

/-- `eqVarCNF a b` holds iff `σ a = σ b`. -/
theorem eval_eqVarCNF_iff {V : Type*} (σ : V → Bool) (a b : V) :
    (eqVarCNF a b).eval σ = true ↔ σ a = σ b := by
  simp only [eqVarCNF, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
    Literal.eval_mk, Bool.and_true, Bool.or_false]
  cases σ a <;> cases σ b <;> decide

/-- CNF asserting bit-by-bit equality of two `L`-bit vectors `x` and `y`. -/
def eqBitsCNF {V : Type*} {L : ℕ} (x y : Fin L → V) : CNF V :=
  (List.finRange L).flatMap fun i => eqVarCNF (x i) (y i)

/-- `eqBitsCNF x y` holds iff `fixedPointNat x = fixedPointNat y`. -/
theorem eval_eqBitsCNF_iff {V : Type*} {L : ℕ} (σ : V → Bool) (x y : Fin L → V) :
    (eqBitsCNF x y).eval σ = true ↔
      fixedPointNat (fun i => σ (x i)) = fixedPointNat (fun i => σ (y i)) := by
  unfold eqBitsCNF
  rw [CNF.eval_flatMap_eq_true_iff]
  simp only [List.mem_finRange, forall_true_left, eval_eqVarCNF_iff]
  constructor
  · intro h
    have hf : (fun i => σ (x i)) = (fun i => σ (y i)) := funext h
    rw [hf]
  · intro h i
    have hf := fixedPointNat_injective h
    exact congrFun hf i

/-- CNF encoding `out = (if sel then x else 0)` bit-by-bit (`out_i ↔ sel ∧ x_i`). -/
def muxZeroCNF {V : Type*} {L : ℕ} (sel : V) (x out : Fin L → V) : CNF V :=
  (List.finRange L).flatMap fun i => andIffClauses (out i) (sel, true) (x i, true)

/-- `muxZeroCNF sel x out` holds iff `out` equals `x` when `sel = true` and `0` when
`sel = false`. -/
theorem eval_muxZeroCNF_iff {V : Type*} {L : ℕ} (σ : V → Bool) (sel : V) (x out : Fin L → V) :
    (muxZeroCNF sel x out).eval σ = true ↔
      ∀ i : Fin L, σ (out i) = (σ sel && σ (x i)) := by
  unfold muxZeroCNF
  rw [CNF.eval_flatMap_eq_true_iff]
  simp [eval_andIffClauses_iff, Literal.eval_mk]

/-- Arithmetic consequence of `muxZeroCNF`: `fixedPointNat out = if σ sel then fixedPointNat x
else 0`. -/
theorem fixedPointNat_of_eval_muxZeroCNF {V : Type*} {L : ℕ} {σ : V → Bool} {sel : V}
    {x out : Fin L → V} (h : (muxZeroCNF sel x out).eval σ = true) :
    fixedPointNat (fun i => σ (out i)) =
      if σ sel then fixedPointNat (fun i => σ (x i)) else 0 := by
  have hall := (eval_muxZeroCNF_iff σ sel x out).mp h
  cases hs : σ sel
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [fixedPointNat_eq_zero_iff]
    intro i
    simp [hall i, hs]
  · simp only [↓reduceIte]
    congr 1
    funext i
    simp [hall i, hs]

/-- CNF encoding `out = (if sel then c else 0)` for a constant bit vector `c : Fin L → Bool`. -/
def muxConstZeroCNF {V : Type*} {L : ℕ} (sel : V) (c : Fin L → Bool) (out : Fin L → V) : CNF V :=
  (List.finRange L).flatMap fun i =>
    if c i then eqVarCNF (out i) sel else [[(out i, false)]]

/-- Exact evaluation of `muxConstZeroCNF`. -/
theorem eval_muxConstZeroCNF_iff {V : Type*} {L : ℕ} (σ : V → Bool) (sel : V)
    (c : Fin L → Bool) (out : Fin L → V) :
    (muxConstZeroCNF sel c out).eval σ = true ↔
      ∀ i : Fin L, σ (out i) = (σ sel && c i) := by
  unfold muxConstZeroCNF
  rw [CNF.eval_flatMap_eq_true_iff]
  simp only [List.mem_finRange, forall_true_left]
  refine forall_congr' fun i => ?_
  cases hc : c i
  · simp [CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil, Literal.eval_mk]
  · simp [eval_eqVarCNF_iff]

/-- CNF encoding a 2-to-1 constant multiplexer `out = (if sel then cTrue else cFalse)`. -/
def muxConstTwoCNF {V : Type*} {L : ℕ} (sel : V) (cTrue cFalse : Fin L → Bool)
    (out : Fin L → V) : CNF V :=
  (List.finRange L).flatMap fun i =>
    match cTrue i, cFalse i with
    | true, true => [[(out i, true)]]
    | false, false => [[(out i, false)]]
    | true, false => eqVarCNF (out i) sel
    | false, true => [[(out i, false), (sel, false)], [(out i, true), (sel, true)]]

/-- Exact evaluation of `muxConstTwoCNF`. -/
theorem eval_muxConstTwoCNF_iff {V : Type*} {L : ℕ} (σ : V → Bool) (sel : V)
    (cTrue cFalse : Fin L → Bool) (out : Fin L → V) :
    (muxConstTwoCNF sel cTrue cFalse out).eval σ = true ↔
      ∀ i : Fin L, σ (out i) = if σ sel then cTrue i else cFalse i := by
  unfold muxConstTwoCNF
  rw [CNF.eval_flatMap_eq_true_iff]
  simp only [List.mem_finRange, forall_true_left]
  refine forall_congr' fun i => ?_
  cases ht : cTrue i <;> cases hf : cFalse i <;> cases hs : σ sel <;> cases ho : σ (out i) <;>
    simp [hs, ho, eqVarCNF, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons,
      Clause.eval_nil, Literal.eval_mk]

/-! ### Weak comparison CNF `X ≤ Y` and Capacity Constraint CNF (`main.tex:438-441`) -/

/-- Weak binary comparison CNF `X ≤ Y` built directly on `compareGtDefsCNF L` by forbidding every
`T_i` (`X ≤ Y ↔ ¬(X > Y)`). -/
def compareLeCNF (L : ℕ) : CNF (CompVar L) :=
  compareGtDefsCNF L ++ (List.finRange L).map fun i => [(.t i, false)]

/-- Relabeled weak binary comparison CNF `x ≤ y` embedded into an arbitrary variable type `V`. -/
def compareLeCNFOn {V : Type*} {L : ℕ} (x y t e : Fin L → V) : CNF V :=
  (compareLeCNF L).relabel fun
    | .x i => x i
    | .y i => y i
    | .t i => t i
    | .e i => e i

private theorem canonE_eq_true_iff {L : ℕ} (x y : Fin L → Bool) (i : Fin L) :
    canonE x y i = true ↔ ∀ j : Fin L, j ≤ i → x j = y j := by
  rcases i with ⟨k, hk⟩
  induction k with
  | zero =>
    rw [canonE_zero]
    simp only [beq_iff_eq]
    constructor
    · intro h j hj
      have hj0 : j = ⟨0, hk⟩ := Fin.ext (Nat.eq_zero_of_le_zero hj)
      subst hj0; exact h
    · intro h; exact h ⟨0, hk⟩ le_rfl
  | succ k ih =>
    rw [canonE_succ, Bool.and_eq_true, ih (Nat.lt_of_succ_lt hk), beq_iff_eq]
    constructor
    · rintro ⟨hpre, hcur⟩ j hj
      rcases Nat.lt_or_eq_of_le hj with hlt | heq
      · exact hpre j (Nat.lt_succ_iff.mp hlt)
      · have hjEq : j = ⟨k + 1, hk⟩ := Fin.ext heq
        subst hjEq; exact hcur
    · intro h
      exact ⟨fun j hj => h j (le_trans hj (Nat.le_succ k)), h ⟨k + 1, hk⟩ le_rfl⟩

private theorem canonT_eq_true_iff {L : ℕ} (x y : Fin L → Bool) (i : Fin L) :
    canonT x y i = true ↔ (x i = true ∧ y i = false) ∧ ∀ j : Fin L, j < i → x j = y j := by
  rcases i with ⟨k, hk⟩
  cases k with
  | zero =>
    rw [canonT_zero]
    simp only [Bool.and_eq_true, Bool.not_eq_true']
    constructor
    · intro h; exact ⟨h, fun j hj => (Nat.not_lt_zero j.val hj).elim⟩
    · intro h; exact h.1
  | succ k =>
    rw [canonT_succ, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', canonE_eq_true_iff]
    constructor
    · rintro ⟨hpre, hxy⟩
      exact ⟨hxy, fun j hj => hpre j (Nat.lt_succ_iff.mp hj)⟩
    · rintro ⟨hxy, hpre⟩
      exact ⟨fun j hj => hpre j (Nat.lt_succ_of_le hj), hxy⟩

/-- Exact evaluation of `compareLeCNF L`: holds iff auxiliaries match `canonT`/`canonE` and
`fixedPointNat (σ ∘ .x) ≤ fixedPointNat (σ ∘ .y)`. -/
theorem eval_compareLeCNF_iff {L : ℕ} (σ : CompVar L → Bool) :
    (compareLeCNF L).eval σ = true ↔
      (∀ i : Fin L,
        σ (.t i) = canonT (σ ∘ .x) (σ ∘ .y) i ∧
        σ (.e i) = canonE (σ ∘ .x) (σ ∘ .y) i) ∧
      fixedPointNat (σ ∘ .x) ≤ fixedPointNat (σ ∘ .y) := by
  unfold compareLeCNF
  rw [CNF.eval_append, Bool.and_eq_true, eval_compareGtDefsCNF_iff, CNF.eval_map_eq_true_iff]
  refine and_congr_right fun hdefs => ?_
  have hnotLt :
      fixedPointNat (σ ∘ .x) ≤ fixedPointNat (σ ∘ .y) ↔
      ¬ fixedPointNat (σ ∘ .y) < fixedPointNat (σ ∘ .x) := by omega
  rw [hnotLt, fixedPointNat_gt_iff_lexGt, lexGt_iff]
  simp only [List.mem_finRange, forall_true_left, Clause.eval_cons, Clause.eval_nil,
    Literal.eval_mk, Bool.or_false, beq_iff_eq]
  constructor
  · rintro hall ⟨i, hxy, hpre⟩
    have hf := hall i
    rw [(hdefs i).1] at hf
    have ht : canonT (σ ∘ .x) (σ ∘ .y) i = true :=
      (canonT_eq_true_iff (σ ∘ .x) (σ ∘ .y) i).mpr ⟨hxy, hpre⟩
    rw [ht] at hf
    cases hf
  · intro hno i
    rw [(hdefs i).1]
    cases ht : canonT (σ ∘ .x) (σ ∘ .y) i
    · rfl
    · exact absurd ⟨i, (canonT_eq_true_iff (σ ∘ .x) (σ ∘ .y) i).mp ht⟩ hno

/-- Exact evaluation of `compareLeCNFOn`. -/
theorem eval_compareLeCNFOn_iff {V : Type*} {L : ℕ} (x y t e : Fin L → V) (σ : V → Bool) :
    (compareLeCNFOn x y t e).eval σ = true ↔
      (∀ i : Fin L,
        σ (t i) = canonT (fun j => σ (x j)) (fun j => σ (y j)) i ∧
        σ (e i) = canonE (fun j => σ (x j)) (fun j => σ (y j)) i) ∧
      fixedPointNat (fun i => σ (x i)) ≤ fixedPointNat (fun i => σ (y i)) := by
  unfold compareLeCNFOn
  rw [CNF.eval_relabel, eval_compareLeCNF_iff]
  rfl

/-- Variable type for the standalone clausal capacity-constraint CNF encoding
(`eq:UC-constraint-final-rule-3`–`5`, `main.tex:438-441`). -/
inductive CapVar (L : ℕ) where
  /-- Binary commitment status `S_{i,t}`. -/
  | status
  /-- Output power bit `p_k` of `P_{i,t}`. -/
  | power (k : Fin L)
  /-- Auxiliary variables for the lower-bound comparison `P_i^{min} ≤ P_{i,t}`. -/
  | lowAux (cv : CompVar L)
  /-- Auxiliary variables for the upper-bound comparison `P_{i,t} ≤ P_i^{max}`. -/
  | highAux (cv : CompVar L)
  deriving DecidableEq, Repr

/-- Direct CNF encoding of Formulas `eq:UC-constraint-final-rule-3`–`5` (`main.tex:438-441`) for a
single unit-period pair `(S, P)` with fixed-point limits `pMinBits, pMaxBits : Fin L → Bool`:
1. `(S = 1) ∨ (P = 0)`
2. `(S = 0) ∨ (P^{min} ≤ P)`
3. `(S = 0) ∨ (P ≤ P^{max})`. -/
def capacityConstraintCNF {L : ℕ} (pMinBits pMaxBits : Fin L → Bool) : CNF (CapVar L) :=
  -- (18) (S = 1) ∨ (P = 0)
  guardCNF (.status, true) (eqZeroCNF CapVar.power) ++
  -- (19) (S = 0) ∨ (P_min ≤ P)
  guardCNF (.status, false)
    (fixBitsCNF (fun i => .lowAux (.x i)) pMinBits ++
      compareLeCNFOn (fun i => .lowAux (.x i)) CapVar.power
        (fun i => .lowAux (.t i)) (fun i => .lowAux (.e i))) ++
  -- (20) (S = 0) ∨ (P ≤ P_max)
  guardCNF (.status, false)
    (fixBitsCNF (fun i => .highAux (.y i)) pMaxBits ++
      compareLeCNFOn CapVar.power (fun i => .highAux (.y i))
        (fun i => .highAux (.t i)) (fun i => .highAux (.e i)))

/-- Exact soundness and completeness of `capacityConstraintCNF`
(`eq:UC-constraint-final-rule-3`–`5`, `main.tex:438-441`) with respect to the real fixed-point
capacity constraint `eq:UC-2`: `P_i^{min} S ≤ P ≤ P_i^{max} S`. -/
theorem satisfiable_capacityConstraintCNF_iff (n m : ℕ)
    (pMinBits pMaxBits : Fin (n + m) → Bool) (s : Bool) (p : Fin (n + m) → Bool) :
    (∃ σ : CapVar (n + m) → Bool,
      σ .status = s ∧ (∀ i, σ (.power i) = p i) ∧
      (capacityConstraintCNF pMinBits pMaxBits).eval σ = true) ↔
    (fixedPointVal n m pMinBits * boolVal s ≤ fixedPointVal n m p ∧
      fixedPointVal n m p ≤ fixedPointVal n m pMaxBits * boolVal s) := by
  constructor
  · rintro ⟨σ, hs, hp, hsat⟩
    unfold capacityConstraintCNF at hsat
    rw [CNF.eval_append, Bool.and_eq_true, CNF.eval_append, Bool.and_eq_true,
      eval_guardCNF_iff, eval_guardCNF_iff, eval_guardCNF_iff] at hsat
    have hpFun : (fun i => σ (.power i)) = p := funext hp
    rcases hsat with ⟨⟨h1, h2⟩, h3⟩
    cases s
    · simp only [Literal.eval_mk, hs, beq_iff_eq, Bool.false_eq_true, false_or,
        eval_eqZeroCNF_iff, hpFun] at h1
      have hval0 : fixedPointVal n m p = 0 := by rw [fixedPointVal_eq_div, h1]; simp
      simp [hval0]
    · simp only [Literal.eval_mk, hs, beq_iff_eq, Bool.true_eq_false, false_or, CNF.eval_append,
        Bool.and_eq_true, eval_fixBitsCNF_iff, eval_compareLeCNFOn_iff, hpFun] at h2 h3
      have hlow : fixedPointNat pMinBits ≤ fixedPointNat p := by
        have hx : (fun i => σ (.lowAux (.x i))) = pMinBits := funext h2.1
        simpa [hx] using h2.2.2
      have hhigh : fixedPointNat p ≤ fixedPointNat pMaxBits := by
        have hy : (fun i => σ (.highAux (.y i))) = pMaxBits := funext h3.1
        simpa [hy] using h3.2.2
      simp only [boolVal_true, mul_one, fixedPointVal_le_iff_nat]
      exact ⟨hlow, hhigh⟩
  · intro hcap
    let σ : CapVar (n + m) → Bool := fun
      | .status => s
      | .power i => p i
      | .lowAux (.x i) => pMinBits i
      | .lowAux (.y i) => p i
      | .lowAux (.t i) => canonT pMinBits p i
      | .lowAux (.e i) => canonE pMinBits p i
      | .highAux (.x i) => p i
      | .highAux (.y i) => pMaxBits i
      | .highAux (.t i) => canonT p pMaxBits i
      | .highAux (.e i) => canonE p pMaxBits i
    refine ⟨σ, rfl, fun _ => rfl, ?_⟩
    unfold capacityConstraintCNF
    rw [CNF.eval_append, Bool.and_eq_true, CNF.eval_append, Bool.and_eq_true,
      eval_guardCNF_iff, eval_guardCNF_iff, eval_guardCNF_iff]
    cases s
    · simp only [boolVal_false, mul_zero] at hcap
      have hp0 : fixedPointVal n m p = 0 := le_antisymm hcap.2 hcap.1
      have hnat0 : fixedPointNat p = 0 := by
        have := (fixedPointVal_eq_zero_iff n m p).mp hp0
        exact (fixedPointNat_eq_zero_iff p).mpr this
      refine ⟨⟨Or.inr ?_, Or.inl (by simp [σ, Literal.eval_mk])⟩,
        Or.inl (by simp [σ, Literal.eval_mk])⟩
      rw [eval_eqZeroCNF_iff]
      exact hnat0
    · simp only [boolVal_true, mul_one, fixedPointVal_le_iff_nat] at hcap
      refine ⟨⟨Or.inl (by simp [σ, Literal.eval_mk]), Or.inr ?_⟩, Or.inr ?_⟩
      · rw [CNF.eval_append, Bool.and_eq_true, eval_fixBitsCNF_iff, eval_compareLeCNFOn_iff]
        exact ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩, hcap.1⟩
      · rw [CNF.eval_append, Bool.and_eq_true, eval_fixBitsCNF_iff, eval_compareLeCNFOn_iff]
        exact ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩, hcap.2⟩

/-! ### Full-adder, ripple-carry adder/subtractor, and binary multiplier CNFs (`main.tex:452`) -/

/-- Natural-number value `{0, 1}` of a `Bool`. -/
@[expose] def bitNat (b : Bool) : ℕ :=
  if b then 1 else 0

@[simp] theorem bitNat_false : bitNat false = 0 := rfl

@[simp] theorem bitNat_true : bitNat true = 1 := rfl

/-- 1-bit full-adder sum output `a ⊕ b ⊕ cin`. -/
def fullAdderSum (a b cin : Bool) : Bool :=
  a ^^ b ^^ cin

/-- 1-bit full-adder carry output `(a ∧ b) ∨ (cin ∧ (a ⊕ b))`. -/
def fullAdderCarry (a b cin : Bool) : Bool :=
  (a && b) || (cin && (a ^^ b))

/-- Exact arithmetic identity of a 1-bit full adder: `a + b + cin = sum + 2 * cout`. -/
theorem bitNat_fullAdder (a b cin : Bool) :
    bitNat a + bitNat b + bitNat cin =
      bitNat (fullAdderSum a b cin) + 2 * bitNat (fullAdderCarry a b cin) := by
  cases a <;> cases b <;> cases cin <;> decide

/-- Exact 14-clause CNF encoding of a 1-bit full adder (`main.tex:452`, citing
`zhouOptimizingSATEncodings2017`): 8 clauses enforcing `sum = a ⊕ b ⊕ cin` and 6 clauses enforcing
`cout = maj(a, b, cin)`. -/
def fullAdderCNF {V : Type*} (a b cin sum cout : V) : CNF V :=
  [ -- sum = a ⊕ b ⊕ cin (8 clauses ruling out each invalid parity assignment)
    [(a, true), (b, true), (cin, true), (sum, false)],
    [(a, true), (b, true), (cin, false), (sum, true)],
    [(a, true), (b, false), (cin, true), (sum, true)],
    [(a, true), (b, false), (cin, false), (sum, false)],
    [(a, false), (b, true), (cin, true), (sum, true)],
    [(a, false), (b, true), (cin, false), (sum, false)],
    [(a, false), (b, false), (cin, true), (sum, false)],
    [(a, false), (b, false), (cin, false), (sum, true)],
    -- cout = maj(a, b, cin) (6 clauses)
    [(a, false), (b, false), (cout, true)],
    [(a, false), (cin, false), (cout, true)],
    [(b, false), (cin, false), (cout, true)],
    [(a, true), (b, true), (cout, false)],
    [(a, true), (cin, true), (cout, false)],
    [(b, true), (cin, true), (cout, false)] ]

/-- Exact evaluation characterization of `fullAdderCNF`. -/
theorem eval_fullAdderCNF_iff {V : Type*} (σ : V → Bool) (a b cin sum cout : V) :
    (fullAdderCNF a b cin sum cout).eval σ = true ↔
      σ sum = fullAdderSum (σ a) (σ b) (σ cin) ∧
      σ cout = fullAdderCarry (σ a) (σ b) (σ cin) := by
  simp only [fullAdderCNF, fullAdderSum, fullAdderCarry, CNF.eval_cons, CNF.eval_nil,
    Clause.eval_cons, Clause.eval_nil, Literal.eval_mk, Bool.and_true, Bool.or_false]
  cases σ a <;> cases σ b <;> cases σ cin <;> cases σ sum <;> cases σ cout <;> decide

/-- MSB-first `L`-bit ripple-carry adder CNF (`main.tex:452`): for carries `c : Fin (L + 1) → V`
(with `c ⟨L, _⟩` as carry-in and `c 0` as carry-out), chains `L` instances of `fullAdderCNF`. -/
def rippleAdderCNF {V : Type*} :
    {L : ℕ} → (x y s : Fin L → V) → (c : Fin (L + 1) → V) → CNF V
  | 0, _, _, _, _ => []
  | _ + 1, x, y, s, c =>
      fullAdderCNF (x 0) (y 0) (c 1) (s 0) (c 0) ++
        rippleAdderCNF (fun i => x i.succ) (fun i => y i.succ) (fun i => s i.succ)
          (fun i => c i.succ)

/-- Exact arithmetic soundness of `rippleAdderCNF`: every satisfying assignment satisfies
`fixedPointNat x + fixedPointNat y + bitNat (c_in) = fixedPointNat s + 2^L * bitNat (c_out)`. -/
theorem eval_rippleAdderCNF_arith {V : Type*} {L : ℕ} (σ : V → Bool)
    (x y s : Fin L → V) (c : Fin (L + 1) → V)
    (h : (rippleAdderCNF x y s c).eval σ = true) :
    fixedPointNat (fun i => σ (x i)) + fixedPointNat (fun i => σ (y i)) +
        bitNat (σ (c ⟨L, Nat.lt_succ_self L⟩)) =
      fixedPointNat (fun i => σ (s i)) + 2 ^ L * bitNat (σ (c 0)) := by
  induction L with
  | zero =>
    simp [fixedPointNat_zero_len]
  | succ L ih =>
    unfold rippleAdderCNF at h
    rw [CNF.eval_append, Bool.and_eq_true, eval_fullAdderCNF_iff] at h
    have htail := ih (fun i => x i.succ) (fun i => y i.succ) (fun i => s i.succ)
      (fun i => c i.succ) h.2
    have hmsb := bitNat_fullAdder (σ (x 0)) (σ (y 0)) (σ (c 1))
    rw [← h.1.1, ← h.1.2] at hmsb
    rw [fixedPointNat_succ (fun i => σ (x i)), fixedPointNat_succ (fun i => σ (y i)),
      fixedPointNat_succ (fun i => σ (s i))]
    have hx0 : (if σ (x 0) then 2 ^ L else 0) = 2 ^ L * bitNat (σ (x 0)) := by
      cases σ (x 0) <;> simp
    have hy0 : (if σ (y 0) then 2 ^ L else 0) = 2 ^ L * bitNat (σ (y 0)) := by
      cases σ (y 0) <;> simp
    have hs0 : (if σ (s 0) then 2 ^ L else 0) = 2 ^ L * bitNat (σ (s 0)) := by
      cases σ (s 0) <;> simp
    have hc1 : c (Fin.succ (0 : Fin (L + 1))) = c 1 := rfl
    have hcLast : c (Fin.succ ⟨L, Nat.lt_succ_self L⟩) = c ⟨L + 1, Nat.lt_succ_self (L + 1)⟩ := rfl
    rw [hc1, hcLast] at htail
    rw [hx0, hy0, hs0, pow_succ']
    have hmul :
        2 ^ L * bitNat (σ (x 0)) + 2 ^ L * bitNat (σ (y 0)) + 2 ^ L * bitNat (σ (c 1)) =
          2 ^ L * bitNat (σ (s 0)) + 2 * 2 ^ L * bitNat (σ (c 0)) := by
      have h := congrArg (2 ^ L * ·) hmsb
      linarith
    linarith

/-- Canonical ripple-carry sum and carry-out vectors given inputs `x, y : Fin L → Bool` and
carry-in `cin : Bool`. -/
def rippleAdderCarries : {L : ℕ} → (Fin L → Bool) → (Fin L → Bool) → Bool → Fin (L + 1) → Bool
  | 0, _, _, cin => fun _ => cin
  | _ + 1, x, y, cin =>
      let tailC := rippleAdderCarries (fun i => x i.succ) (fun i => y i.succ) cin
      Fin.cons (fullAdderCarry (x 0) (y 0) (tailC 0)) tailC

/-- Canonical sum bits produced by `rippleAdderCNF` for `(x, y, cin)`. -/
def rippleAdderSums {L : ℕ} (x y : Fin L → Bool) (cin : Bool) : Fin L → Bool :=
  fun i => fullAdderSum (x i) (y i) (rippleAdderCarries x y cin i.succ)

/-- Exact completeness of `rippleAdderCNF`: the canonical carries and sum bits satisfy
`rippleAdderCNF` and match `cin` at index `L`. -/
theorem eval_rippleAdderCNF_canon {V : Type*} {L : ℕ} (σ : V → Bool)
    (x y s : Fin L → V) (c : Fin (L + 1) → V) (cin : Bool)
    (hs : ∀ i : Fin L, σ (s i) = rippleAdderSums (fun j => σ (x j)) (fun j => σ (y j)) cin i)
    (hc : ∀ i : Fin (L + 1),
      σ (c i) = rippleAdderCarries (fun j => σ (x j)) (fun j => σ (y j)) cin i) :
    (rippleAdderCNF x y s c).eval σ = true := by
  induction L with
  | zero => simp [rippleAdderCNF, CNF.eval_nil]
  | succ L ih =>
    unfold rippleAdderCNF
    rw [CNF.eval_append, Bool.and_eq_true, eval_fullAdderCNF_iff]
    refine ⟨⟨?_, ?_⟩, ih _ _ _ _ (fun i => ?_) (fun i => ?_)⟩
    · rw [hs 0, hc 1]
      rfl
    · rw [hc 0, hc 1]
      rfl
    · rw [hs i.succ]
      rfl
    · rw [hc i.succ]
      rfl

/-- Canonical `rippleAdderCarries` equals `cin` at the least-significant carry-in position `L`. -/
theorem rippleAdderCarries_last {L : ℕ} (x y : Fin L → Bool) (cin : Bool) :
    rippleAdderCarries x y cin ⟨L, Nat.lt_succ_self L⟩ = cin := by
  induction L with
  | zero => rfl
  | succ L ih =>
    exact ih (fun i => x i.succ) (fun i => y i.succ)

/-- Overflow-free addition CNF `fixedPointNat x + fixedPointNat y = fixedPointNat s` (fixing
carry-in `c_L = false` and carry-out `c_0 = false`). -/
def addExactCNF {V : Type*} {L : ℕ} (x y s : Fin L → V) (c : Fin (L + 1) → V) : CNF V :=
  [[(c ⟨L, Nat.lt_succ_self L⟩, false)], [(c 0, false)]] ++ rippleAdderCNF x y s c

/-- Soundness of `addExactCNF`: every model satisfies `fixedPointNat x + fixedPointNat y =
fixedPointNat s`. -/
theorem fixedPointNat_of_eval_addExactCNF {V : Type*} {L : ℕ} {σ : V → Bool}
    {x y s : Fin L → V} {c : Fin (L + 1) → V}
    (h : (addExactCNF x y s c).eval σ = true) :
    fixedPointNat (fun i => σ (x i)) + fixedPointNat (fun i => σ (y i)) =
      fixedPointNat (fun i => σ (s i)) := by
  unfold addExactCNF at h
  rw [CNF.eval_append, Bool.and_eq_true, CNF.eval_cons, CNF.eval_cons, CNF.eval_nil,
    Clause.eval_cons, Clause.eval_cons, Clause.eval_nil, Literal.eval_mk, Literal.eval_mk,
    Bool.and_true, Bool.or_false, Bool.or_false, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
  have harith := eval_rippleAdderCNF_arith σ x y s c h.2
  rw [h.1.1, h.1.2] at harith
  simpa using harith

/-- Completeness of `addExactCNF` (for any overflow-free `x + y = s`): whenever `σ` assigns `x, y,
s` with `fixedPointNat x + fixedPointNat y = fixedPointNat s`, the canonical carries satisfy
`addExactCNF`. -/
theorem eval_addExactCNF_canon {V : Type*} {L : ℕ} {σ : V → Bool}
    {x y s : Fin L → V} {c : Fin (L + 1) → V}
    (hsum : fixedPointNat (fun i => σ (x i)) + fixedPointNat (fun i => σ (y i)) =
      fixedPointNat (fun i => σ (s i)))
    (hc : ∀ i : Fin (L + 1),
      σ (c i) = rippleAdderCarries (fun j => σ (x j)) (fun j => σ (y j)) false i) :
    (addExactCNF x y s c).eval σ = true := by
  let xv : Fin L → Bool := fun j => σ (x j)
  let yv : Fin L → Bool := fun j => σ (y j)
  let sv : Fin L → Bool := rippleAdderSums xv yv false
  let cv : Fin (L + 1) → Bool := rippleAdderCarries xv yv false
  let τ : Fin L ⊕ Fin L ⊕ Fin L ⊕ Fin (L + 1) → Bool := fun
    | .inl i => xv i
    | .inr (.inl i) => yv i
    | .inr (.inr (.inl i)) => sv i
    | .inr (.inr (.inr i)) => cv i
  have hripτ :
      (rippleAdderCNF (fun i => Sum.inl i) (fun i => Sum.inr (.inl i))
        (fun i => Sum.inr (.inr (.inl i))) (fun i => Sum.inr (.inr (.inr i)))).eval τ = true :=
    eval_rippleAdderCNF_canon τ _ _ _ _ false (fun _ => rfl) (fun _ => rfl)
  have harith := eval_rippleAdderCNF_arith τ _ _ _ _ hripτ
  have hlast : cv ⟨L, Nat.lt_succ_self L⟩ = false := rippleAdderCarries_last xv yv false
  change fixedPointNat xv + fixedPointNat yv + bitNat (cv ⟨L, Nat.lt_succ_self L⟩) =
    fixedPointNat sv + 2 ^ L * bitNat (cv 0) at harith
  rw [hlast, bitNat_false, add_zero] at harith
  have hlt : fixedPointNat xv + fixedPointNat yv < 2 ^ L := by
    rw [hsum]
    exact fixedPointNat_lt_two_pow _
  have hc0 : cv 0 = false := by
    cases h0 : cv 0
    · rfl
    · rw [h0, bitNat_true, mul_one] at harith
      omega
  rw [hc0, bitNat_false, mul_zero, add_zero] at harith
  have hsEq : (fun i => σ (s i)) = sv := fixedPointNat_injective (hsum.symm.trans harith)
  unfold addExactCNF
  rw [CNF.eval_append, Bool.and_eq_true, CNF.eval_cons, CNF.eval_cons, CNF.eval_nil,
    Clause.eval_cons, Clause.eval_cons, Clause.eval_nil, Literal.eval_mk, Literal.eval_mk,
    Bool.and_true, Bool.or_false, Bool.or_false, Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
  refine ⟨⟨by rw [hc]; exact hlast, by rw [hc]; exact hc0⟩, ?_⟩
  exact eval_rippleAdderCNF_canon σ x y s c false (fun i => congrFun hsEq i) hc

/-- Subtraction CNF `x - y = d` realized directly as overflow-free addition `y + d = x`
(`main.tex:452`). -/
def subExactCNF {V : Type*} {L : ℕ} (x y d : Fin L → V) (c : Fin (L + 1) → V) : CNF V :=
  addExactCNF y d x c

/-- Exact soundness of `subExactCNF`: `fixedPointNat y ≤ fixedPointNat x` and
`fixedPointNat d = fixedPointNat x - fixedPointNat y`. -/
theorem fixedPointNat_of_eval_subExactCNF {V : Type*} {L : ℕ} {σ : V → Bool}
    {x y d : Fin L → V} {c : Fin (L + 1) → V}
    (h : (subExactCNF x y d c).eval σ = true) :
    fixedPointNat (fun i => σ (y i)) ≤ fixedPointNat (fun i => σ (x i)) ∧
    fixedPointNat (fun i => σ (d i)) =
      fixedPointNat (fun i => σ (x i)) - fixedPointNat (fun i => σ (y i)) := by
  have hsum := fixedPointNat_of_eval_addExactCNF h
  omega

/-! ### Horner binary multiplier CNF (`main.tex:452`) -/

/-- Variable type for the standalone `L`-bit Horner binary multiplier CNF (`x * y = prod`). -/
inductive MulVar (L : ℕ) where
  /-- Left factor bit `x_i`. -/
  | x (i : Fin L)
  /-- Right factor bit `y_i`. -/
  | y (i : Fin L)
  /-- Accumulator `acc_k` after processing the `k` most significant bits of `y` (`0 ≤ k ≤ L`). -/
  | acc (k : Fin (L + 1)) (i : Fin L)
  /-- Doubled accumulator `2 * acc_k` at step `k < L`. -/
  | dbl (k : Fin L) (i : Fin L)
  /-- Carry bits for doubling `acc_k + acc_k = dbl_k`. -/
  | dblCarry (k : Fin L) (i : Fin (L + 1))
  /-- Masked partial product `if y_k then x else 0`. -/
  | masked (k : Fin L) (i : Fin L)
  /-- Carry bits for `dbl_k + masked_k = acc_{k+1}`. -/
  | addCarry (k : Fin L) (i : Fin (L + 1))
  deriving DecidableEq, Repr

/-- Standalone `L`-bit Horner binary multiplier CNF (`main.tex:452`):
initializes `acc_0 = 0`, and for each bit `k = 0, ..., L - 1` computes
`dbl_k = acc_k + acc_k`, `masked_k = if y_k then x else 0`, and `acc_{k+1} = dbl_k + masked_k`,
so `acc_L = x * y`. -/
def multiplierCNF (L : ℕ) : CNF (MulVar L) :=
  eqZeroCNF (fun i => .acc 0 i) ++
  (List.finRange L).flatMap fun k =>
    addExactCNF (fun i => .acc k.castSucc i) (fun i => .acc k.castSucc i)
      (fun i => .dbl k i) (fun i => .dblCarry k i) ++
    muxZeroCNF (.y k) MulVar.x (fun i => .masked k i) ++
    addExactCNF (fun i => .dbl k i) (fun i => .masked k i)
      (fun i => .acc k.succ i) (fun i => .addCarry k i)

/-- Prefix integer value of the `k` most significant bits of `y : Fin L → Bool` (`0 ≤ k ≤ L`). -/
private def msbPrefixNat {L : ℕ} (y : Fin L → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      2 * msbPrefixNat y k + if h : k < L then bitNat (y ⟨k, h⟩) else 0

private theorem msbPrefixNat_succ_split {L : ℕ} (y : Fin (L + 1) → Bool) (k : ℕ) (hk : k ≤ L) :
    msbPrefixNat y (k + 1) =
      2 ^ k * bitNat (y 0) + msbPrefixNat (fun i : Fin L => y i.succ) k := by
  induction k with
  | zero =>
    simp [msbPrefixNat]
  | succ k ih =>
    have hlt1 : k + 1 < L + 1 := by omega
    have hlt2 : k < L := by omega
    rw [msbPrefixNat, ih (Nat.le_of_succ_le hk)]
    simp only [hlt1, ↓reduceDIte]
    rw [msbPrefixNat]
    simp only [hlt2, ↓reduceDIte]
    have hy : y ⟨k + 1, hlt1⟩ = y (Fin.succ ⟨k, hlt2⟩) := rfl
    rw [hy, pow_succ']
    ring

private theorem msbPrefixNat_eq_fixedPointNat {L : ℕ} (y : Fin L → Bool) :
    msbPrefixNat y L = fixedPointNat y := by
  induction L with
  | zero => simp [msbPrefixNat, fixedPointNat_zero_len]
  | succ L ih =>
    rw [msbPrefixNat_succ_split y L le_rfl, ih, fixedPointNat_succ]
    cases y 0 <;> simp

private theorem msbPrefixNat_mono_le {L : ℕ} (y : Fin L → Bool) {k : ℕ} (hk : k ≤ L) :
    msbPrefixNat y k ≤ fixedPointNat y := by
  rw [← msbPrefixNat_eq_fixedPointNat y]
  suffices ∀ m : ℕ, k ≤ m → msbPrefixNat y k ≤ msbPrefixNat y m from this L hk
  intro m hkm
  induction m with
  | zero =>
    have : k = 0 := by omega
    subst this; exact le_rfl
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le hkm with hlt | rfl
    · have hprev := ih (Nat.lt_succ_iff.mp hlt)
      rw [msbPrefixNat]
      omega
    · exact le_rfl

/-- Exact soundness of `multiplierCNF L`: any satisfying assignment computes
`fixedPointNat (acc L) = fixedPointNat x * fixedPointNat y`. -/
theorem eval_multiplierCNF_sound {L : ℕ} {σ : MulVar L → Bool}
    (h : (multiplierCNF L).eval σ = true) :
    fixedPointNat (fun i => σ (.acc ⟨L, Nat.lt_succ_self L⟩ i)) =
      fixedPointNat (fun i => σ (.x i)) * fixedPointNat (fun i => σ (.y i)) := by
  unfold multiplierCNF at h
  rw [CNF.eval_append, Bool.and_eq_true, eval_eqZeroCNF_iff, CNF.eval_flatMap_eq_true_iff] at h
  rcases h with ⟨h0, hsteps⟩
  have hinv : ∀ (k : ℕ) (hk : k ≤ L),
      fixedPointNat (fun i => σ (.acc ⟨k, Nat.lt_succ_of_le hk⟩ i)) =
        fixedPointNat (fun i => σ (.x i)) * msbPrefixNat (fun i => σ (.y i)) k := by
    intro k hk
    induction k with
    | zero =>
      simp [msbPrefixNat, h0]
    | succ k ih =>
      have hkL : k < L := hk
      have hstep := hsteps ⟨k, hkL⟩ (List.mem_finRange _)
      rw [CNF.eval_append, Bool.and_eq_true, CNF.eval_append, Bool.and_eq_true] at hstep
      have hdbl := fixedPointNat_of_eval_addExactCNF hstep.1.1
      have hmask := fixedPointNat_of_eval_muxZeroCNF hstep.1.2
      have hadd := fixedPointNat_of_eval_addExactCNF hstep.2
      have hprev := ih (Nat.le_of_succ_le hk)
      have hpref :
          msbPrefixNat (fun i => σ (.y i)) (k + 1) =
            2 * msbPrefixNat (fun i => σ (.y i)) k + bitNat (σ (.y ⟨k, hkL⟩)) := by
        simp [msbPrefixNat, hkL]
      rw [hpref]
      have hmaskMul :
          (if σ (.y ⟨k, hkL⟩) = true then fixedPointNat (fun i => σ (.x i)) else 0) =
            fixedPointNat (fun i => σ (.x i)) * bitNat (σ (.y ⟨k, hkL⟩)) := by
        cases σ (.y ⟨k, hkL⟩) <;> simp
      have hcast : (⟨k, hkL⟩ : Fin L).castSucc = ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ :=
        rfl
      have hsucc : (⟨k, hkL⟩ : Fin L).succ = ⟨k + 1, Nat.lt_succ_of_le hk⟩ := rfl
      rw [hcast] at hdbl
      rw [hsucc] at hadd
      rw [← hadd, ← hdbl, hmask, hmaskMul, hprev]
      ring
  have hL := hinv L le_rfl
  rwa [msbPrefixNat_eq_fixedPointNat] at hL

/-- Exact soundness and completeness of `multiplierCNF L` (`main.tex:452`): for any `L`-bit vectors
`x, y, prod`, they extend to a model of `multiplierCNF L` iff
`fixedPointNat x * fixedPointNat y = fixedPointNat prod`. -/
theorem satisfiable_multiplierCNF_iff {L : ℕ} (x y prod : Fin L → Bool) :
    (∃ σ : MulVar L → Bool,
      (∀ i, σ (.x i) = x i) ∧ (∀ i, σ (.y i) = y i) ∧
      (∀ i, σ (.acc ⟨L, Nat.lt_succ_self L⟩ i) = prod i) ∧
      (multiplierCNF L).eval σ = true) ↔
    fixedPointNat x * fixedPointNat y = fixedPointNat prod := by
  constructor
  · rintro ⟨σ, hx, hy, hp, hsat⟩
    have h := eval_multiplierCNF_sound hsat
    have hfx : (fun i => σ (.x i)) = x := funext hx
    have hfy : (fun i => σ (.y i)) = y := funext hy
    have hfp : (fun i => σ (.acc ⟨L, Nat.lt_succ_self L⟩ i)) = prod := funext hp
    rw [hfx, hfy, hfp] at h
    exact h.symm
  · intro hmul
    have hbound : fixedPointNat x * fixedPointNat y < 2 ^ L := by
      rw [hmul]
      exact fixedPointNat_lt_two_pow prod
    let accVec : Fin (L + 1) → Fin L → Bool :=
      fun k => bitsOfNat L (fixedPointNat x * msbPrefixNat y k.val)
    let dblVec : Fin L → Fin L → Bool :=
      fun k => bitsOfNat L (2 * (fixedPointNat x * msbPrefixNat y k.val))
    let maskVec : Fin L → Fin L → Bool :=
      fun k i => y k && x i
    let σ : MulVar L → Bool := fun
      | .x i => x i
      | .y i => y i
      | .acc k i => accVec k i
      | .dbl k i => dblVec k i
      | .dblCarry k i => rippleAdderCarries (accVec k.castSucc) (accVec k.castSucc) false i
      | .masked k i => maskVec k i
      | .addCarry k i => rippleAdderCarries (dblVec k) (maskVec k) false i
    have haccLt : ∀ k : Fin (L + 1), fixedPointNat x * msbPrefixNat y k.val < 2 ^ L := by
      intro k
      have hle := Nat.mul_le_mul_left (fixedPointNat x)
        (msbPrefixNat_mono_le y (Nat.lt_succ_iff.mp k.isLt))
      exact lt_of_le_of_lt hle hbound
    have hdblLt : ∀ k : Fin L, 2 * (fixedPointNat x * msbPrefixNat y k.val) < 2 ^ L := by
      intro k
      have hnext := haccLt k.succ
      have hpref :
          msbPrefixNat y (k.val + 1) = 2 * msbPrefixNat y k.val + bitNat (y k) := by
        simp [msbPrefixNat, k.isLt]
      have hle : 2 * (fixedPointNat x * msbPrefixNat y k.val) ≤
          fixedPointNat x * msbPrefixNat y (k.val + 1) := by
        rw [hpref, Nat.mul_add]
        have hcomm : 2 * (fixedPointNat x * msbPrefixNat y k.val) =
            fixedPointNat x * (2 * msbPrefixNat y k.val) := by ring
        rw [hcomm]
        exact Nat.le_add_right _ _
      exact lt_of_le_of_lt hle hnext
    refine ⟨σ, fun _ => rfl, fun _ => rfl, fun i => ?_, ?_⟩
    · change accVec ⟨L, Nat.lt_succ_self L⟩ i = prod i
      simp only [accVec, msbPrefixNat_eq_fixedPointNat, hmul, bitsOfNat_fixedPointNat]
    · unfold multiplierCNF
      rw [CNF.eval_append, Bool.and_eq_true, eval_eqZeroCNF_iff, CNF.eval_flatMap_eq_true_iff]
      refine ⟨?_, fun k _ => ?_⟩
      · change fixedPointNat (accVec 0) = 0
        simp [accVec, msbPrefixNat, fixedPointNat_bitsOfNat (Nat.two_pow_pos L)]
      · rw [CNF.eval_append, Bool.and_eq_true, CNF.eval_append, Bool.and_eq_true]
        have haccNat : fixedPointNat (accVec k.castSucc) = fixedPointNat x * msbPrefixNat y k.val :=
          fixedPointNat_bitsOfNat (haccLt k.castSucc)
        have hdblNat : fixedPointNat (dblVec k) = 2 * (fixedPointNat x * msbPrefixNat y k.val) :=
          fixedPointNat_bitsOfNat (hdblLt k)
        have hmaskNat : fixedPointNat (maskVec k) = fixedPointNat x * bitNat (y k) := by
          cases hyk : y k
          · simp [maskVec, hyk]
          · simp [maskVec, hyk]
        have hnextNat :
            fixedPointNat (accVec k.succ) =
              fixedPointNat x * msbPrefixNat y (k.val + 1) :=
          fixedPointNat_bitsOfNat (haccLt k.succ)
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · refine eval_addExactCNF_canon ?_ (fun _ => rfl)
          change fixedPointNat (accVec k.castSucc) + fixedPointNat (accVec k.castSucc) =
            fixedPointNat (dblVec k)
          rw [haccNat, hdblNat]
          omega
        · rw [eval_muxZeroCNF_iff]
          intro i
          rfl
        · refine eval_addExactCNF_canon ?_ (fun _ => rfl)
          change fixedPointNat (dblVec k) + fixedPointNat (maskVec k) =
            fixedPointNat (accVec k.succ)
          rw [hdblNat, hmaskNat, hnextNat]
          have hpref :
              msbPrefixNat y (k.val + 1) = 2 * msbPrefixNat y k.val + bitNat (y k) := by
            simp [msbPrefixNat, k.isLt]
          rw [hpref]
          ring

/-! ### Temporal (`eq:UC-4`–`eq:UC-5`) and Ramping Indicator (`eq:UCR-1`–`eq:UCR-2`) CNFs -/

/-- Pure CNF encoding (zero auxiliary variables) of the minimum up-time constraint `eq:UC-4`
(`main.tex:201`) for a single unit `i` with status variables `s : Fin T → V`, minimum up time
`hOn`, and initial online duration `initOn`. -/
def unitMinUpTimeCNF {V : Type*} {T : ℕ} (s : Fin T → V) (hOn initOn : ℕ) : CNF V :=
  (List.finRange T).flatMap fun t =>
    if ht : t.val + 1 < T then
      let tNext : Fin T := ⟨t.val + 1, ht⟩
      let winClauses : CNF V :=
        (List.finRange (min (t.val + 1) hOn)).map fun d =>
          [(s t, false), (s tNext, true), (s ⟨t.val - d.val, by omega⟩, true)]
      let initClauses : CNF V :=
        if t.val + 1 < hOn ∧ initOn + (t.val + 1) < hOn then
          [[(s t, false), (s tNext, true)]]
        else []
      winClauses ++ initClauses
    else []

/-- Exact equivalence of `unitMinUpTimeCNF` with the operational minimum up-time condition
(`eq:UC-4`). -/
theorem eval_unitMinUpTimeCNF_iff {V : Type*} {T : ℕ} (σ : V → Bool) (s : Fin T → V)
    (hOn initOn : ℕ) :
    (unitMinUpTimeCNF s hOn initOn).eval σ = true ↔
      ∀ (k : ℕ) (hk : k + 1 < T),
        σ (s ⟨k, Nat.lt_of_succ_lt hk⟩) = true →
        σ (s ⟨k + 1, hk⟩) = false →
        hOn ≤ onlineDuration (fun t => σ (s t)) initOn ⟨k, Nat.lt_of_succ_lt hk⟩ := by
  unfold unitMinUpTimeCNF
  rw [CNF.eval_flatMap_eq_true_iff]
  constructor
  · intro h k hk hprev hnext
    have ht := h ⟨k, Nat.lt_of_succ_lt hk⟩ (List.mem_finRange _)
    simp only [hk, ↓reduceDIte, CNF.eval_append, Bool.and_eq_true, CNF.eval_map_eq_true_iff,
      List.mem_finRange, forall_true_left] at ht
    rw [le_onlineDuration_iff]
    dsimp only
    refine ⟨fun d hd => ?_, fun hlt => ?_⟩
    · have hcl := ht.1 ⟨d, hd⟩
      simp only [Clause.eval_cons, Clause.eval_nil, Literal.eval_mk, Bool.or_false,
        Bool.or_eq_true, beq_iff_eq, hprev, hnext] at hcl
      simpa using hcl
    · by_contra hnotle
      have hbad : k + 1 < hOn ∧ initOn + (k + 1) < hOn := ⟨hlt, by omega⟩
      have hcl := ht.2
      simp only [hbad, and_self, ↓reduceIte, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons,
        Clause.eval_nil, Literal.eval_mk, Bool.and_true, Bool.or_false, Bool.or_eq_true,
        beq_iff_eq, hprev, hnext] at hcl
      simp at hcl
  · intro h t _
    by_cases ht : t.val + 1 < T
    · simp only [ht, ↓reduceDIte, CNF.eval_append, Bool.and_eq_true, CNF.eval_map_eq_true_iff,
        List.mem_finRange, forall_true_left]
      cases hprev : σ (s t)
      · refine ⟨fun d => ?_, ?_⟩
        · simp [Clause.eval_cons, Clause.eval_nil, Literal.eval_mk, hprev]
        · split <;> simp [CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
            Literal.eval_mk, hprev]
      · cases hnext : σ (s ⟨t.val + 1, ht⟩)
        · have hdur := (le_onlineDuration_iff _ _ _ _).mp (h t.val ht hprev hnext)
          dsimp only at hdur
          refine ⟨fun d => ?_, ?_⟩
          · have hd := hdur.1 d.val d.isLt
            simp [Clause.eval_cons, Clause.eval_nil, Literal.eval_mk, hd]
          · split
            · rename_i hbad
              have := hdur.2 hbad.1
              omega
            · simp [CNF.eval_nil]
        · refine ⟨fun d => ?_, ?_⟩
          · simp [Clause.eval_cons, Clause.eval_nil, Literal.eval_mk, hnext]
          · split <;> simp [CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
              Literal.eval_mk, hnext]
    · simp [ht, CNF.eval_nil]

/-- Pure CNF encoding (zero auxiliary variables) of the minimum down-time constraint `eq:UC-5`
(`main.tex:202`) for a single unit `i`. -/
def unitMinDownTimeCNF {V : Type*} {T : ℕ} (s : Fin T → V) (hOff initOff : ℕ) : CNF V :=
  (List.finRange T).flatMap fun t =>
    if ht : t.val + 1 < T then
      let tNext : Fin T := ⟨t.val + 1, ht⟩
      let winClauses : CNF V :=
        (List.finRange (min (t.val + 1) hOff)).map fun d =>
          [(s t, true), (s tNext, false), (s ⟨t.val - d.val, by omega⟩, false)]
      let initClauses : CNF V :=
        if t.val + 1 < hOff ∧ initOff + (t.val + 1) < hOff then
          [[(s t, true), (s tNext, false)]]
        else []
      winClauses ++ initClauses
    else []

/-- Exact equivalence of `unitMinDownTimeCNF` with the operational minimum down-time condition
(`eq:UC-5`). -/
theorem eval_unitMinDownTimeCNF_iff {V : Type*} {T : ℕ} (σ : V → Bool) (s : Fin T → V)
    (hOff initOff : ℕ) :
    (unitMinDownTimeCNF s hOff initOff).eval σ = true ↔
      ∀ (k : ℕ) (hk : k + 1 < T),
        σ (s ⟨k, Nat.lt_of_succ_lt hk⟩) = false →
        σ (s ⟨k + 1, hk⟩) = true →
        hOff ≤ offlineDuration (fun t => σ (s t)) initOff ⟨k, Nat.lt_of_succ_lt hk⟩ := by
  unfold unitMinDownTimeCNF
  rw [CNF.eval_flatMap_eq_true_iff]
  constructor
  · intro h k hk hprev hnext
    have ht := h ⟨k, Nat.lt_of_succ_lt hk⟩ (List.mem_finRange _)
    simp only [hk, ↓reduceDIte, CNF.eval_append, Bool.and_eq_true, CNF.eval_map_eq_true_iff,
      List.mem_finRange, forall_true_left] at ht
    rw [le_offlineDuration_iff]
    dsimp only
    refine ⟨fun d hd => ?_, fun hlt => ?_⟩
    · have hcl := ht.1 ⟨d, hd⟩
      simp only [Clause.eval_cons, Clause.eval_nil, Literal.eval_mk, Bool.or_false,
        Bool.or_eq_true, beq_iff_eq, hprev, hnext] at hcl
      simpa using hcl
    · by_contra hnotle
      have hbad : k + 1 < hOff ∧ initOff + (k + 1) < hOff := ⟨hlt, by omega⟩
      have hcl := ht.2
      simp only [hbad, and_self, ↓reduceIte, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons,
        Clause.eval_nil, Literal.eval_mk, Bool.and_true, Bool.or_false, Bool.or_eq_true,
        beq_iff_eq, hprev, hnext] at hcl
      simp at hcl
  · intro h t _
    by_cases ht : t.val + 1 < T
    · simp only [ht, ↓reduceDIte, CNF.eval_append, Bool.and_eq_true, CNF.eval_map_eq_true_iff,
        List.mem_finRange, forall_true_left]
      cases hprev : σ (s t)
      · cases hnext : σ (s ⟨t.val + 1, ht⟩)
        · refine ⟨fun d => ?_, ?_⟩
          · simp [Clause.eval_cons, Clause.eval_nil, Literal.eval_mk, hnext]
          · split <;> simp [CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
              Literal.eval_mk, hnext]
        · have hdur := (le_offlineDuration_iff _ _ _ _).mp (h t.val ht hprev hnext)
          dsimp only at hdur
          refine ⟨fun d => ?_, ?_⟩
          · have hd := hdur.1 d.val d.isLt
            simp [Clause.eval_cons, Clause.eval_nil, Literal.eval_mk, hd]
          · split
            · rename_i hbad
              have := hdur.2 hbad.1
              omega
            · simp [CNF.eval_nil]
      · refine ⟨fun d => ?_, ?_⟩
        · simp [Clause.eval_cons, Clause.eval_nil, Literal.eval_mk, hprev]
        · split <;> simp [CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
            Literal.eval_mk, hprev]
    · simp [ht, CNF.eval_nil]

/-- Multi-unit CNF encoding of `MinUpTimeConstraint` (`eq:UC-4`) across all units `i : Fin N`. -/
def minUpTimeCNF {V : Type*} {N T : ℕ} (inst : UCInstance N T) (s : Fin N → Fin T → V) : CNF V :=
  (List.finRange N).flatMap fun i =>
    unitMinUpTimeCNF (s i) (inst.unit i).hOn (inst.unit i).initOn

/-- Multi-unit CNF encoding of `MinDownTimeConstraint` (`eq:UC-5`) across all units `i : Fin N`. -/
def minDownTimeCNF {V : Type*} {N T : ℕ} (inst : UCInstance N T) (s : Fin N → Fin T → V) :
    CNF V :=
  (List.finRange N).flatMap fun i =>
    unitMinDownTimeCNF (s i) (inst.unit i).hOff (inst.unit i).initOff

/-- Exact equivalence of `minUpTimeCNF` with `MinUpTimeConstraint` (`eq:UC-4`). -/
theorem eval_minUpTimeCNF_iff {V : Type*} {N T : ℕ} (σ : V → Bool) (inst : UCInstance N T)
    (s : Fin N → Fin T → V) (p : Fin N → Fin T → ℝ) :
    (minUpTimeCNF inst s).eval σ = true ↔
      MinUpTimeConstraint inst ⟨fun i t => σ (s i t), p⟩ := by
  rw [minUpTimeConstraint_iff]
  unfold minUpTimeCNF
  rw [CNF.eval_flatMap_eq_true_iff]
  simp only [List.mem_finRange, forall_true_left, eval_unitMinUpTimeCNF_iff]

/-- Exact equivalence of `minDownTimeCNF` with `MinDownTimeConstraint` (`eq:UC-5`). -/
theorem eval_minDownTimeCNF_iff {V : Type*} {N T : ℕ} (σ : V → Bool) (inst : UCInstance N T)
    (s : Fin N → Fin T → V) (p : Fin N → Fin T → ℝ) :
    (minDownTimeCNF inst s).eval σ = true ↔
      MinDownTimeConstraint inst ⟨fun i t => σ (s i t), p⟩ := by
  rw [minDownTimeConstraint_iff]
  unfold minDownTimeCNF
  rw [CNF.eval_flatMap_eq_true_iff]
  simp only [List.mem_finRange, forall_true_left, eval_unitMinDownTimeCNF_iff]

/-- CNF encoding of the startup/shutdown indicator constraints `eq:UCR-1`–`eq:UCR-2`
(`main.tex:233-234`): `y_{i,t} ↔ ¬S_{i,t-1} ∧ S_{i,t}` and `z_{i,t} ↔ S_{i,t-1} ∧ ¬S_{i,t}`. -/
def rampingIndicatorsCNF {V : Type*} {N T : ℕ} (s y z : Fin N → Fin T → V) : CNF V :=
  (List.finRange N).flatMap fun i =>
    (List.finRange T).flatMap fun t =>
      if ht : t.val + 1 < T then
        let tNext : Fin T := ⟨t.val + 1, ht⟩
        andIffClauses (y i tNext) (s i t, false) (s i tNext, true) ++
          andIffClauses (z i tNext) (s i t, true) (s i tNext, false)
      else []

/-- Exact equivalence of `rampingIndicatorsCNF` with the algebraic indicator constraints
`eq:UCR-1` and `eq:UCR-2`. -/
theorem eval_rampingIndicatorsCNF_iff {V : Type*} {N T : ℕ} (σ : V → Bool)
    (s y z : Fin N → Fin T → V) (p : Fin N → Fin T → ℝ) :
    (rampingIndicatorsCNF s y z).eval σ = true ↔
      RampingIndicatorEq ⟨fun i t => σ (s i t), p⟩ ⟨fun i t => σ (y i t), fun i t => σ (z i t)⟩ ∧
      RampingIndicatorExcl ⟨fun i t => σ (y i t), fun i t => σ (z i t)⟩ := by
  rw [ramping_indicators_unique_iff]
  unfold rampingIndicatorsCNF
  rw [CNF.eval_flatMap_eq_true_iff]
  simp only [List.mem_finRange, forall_true_left, CNF.eval_flatMap_eq_true_iff]
  constructor
  · intro h i k hk
    have ht := h i ⟨k, Nat.lt_of_succ_lt hk⟩
    simp only [hk, ↓reduceDIte, CNF.eval_append, Bool.and_eq_true, eval_andIffClauses_iff,
      Literal.eval_mk] at ht
    cases h1 : σ (s i ⟨k, Nat.lt_of_succ_lt hk⟩) <;>
      cases h2 : σ (s i ⟨k + 1, hk⟩) <;> simpa [h1, h2] using ht
  · intro h i t
    by_cases ht : t.val + 1 < T
    · simp only [ht, ↓reduceDIte, CNF.eval_append, Bool.and_eq_true, eval_andIffClauses_iff,
        Literal.eval_mk]
      have hi := h i t.val ht
      cases h1 : σ (s i ⟨t.val, Nat.lt_of_succ_lt ht⟩) <;>
        cases h2 : σ (s i ⟨t.val + 1, ht⟩) <;> simpa [h1, h2] using hi
    · simp [ht, CNF.eval_nil]

end Papers.arxiv_2604_16489
